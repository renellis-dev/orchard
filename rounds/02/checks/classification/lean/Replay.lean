import Lean.Replay

/- Fresh kernel check. No project module is in the starting environment. -/
open Lean

def modules : Array Name := #[`Table, `Endpoints, `Builders, `Discrete, `Kappa, `Concentration, `Witness, `Minimum]
def selected : Array Name := #[
  `Orchard.Agreement.mass_nonneg,
  `Orchard.Agreement.out_nonneg,
  `Orchard.Agreement.inc_nonneg,
  `Orchard.Agreement.err_nonneg,
  `Orchard.Agreement.total_in,
  `Orchard.Agreement.incident,
  `Orchard.Agreement.dot_upper,
  `Orchard.Agreement.dot_edge,
  `Orchard.Agreement.edge_dual,
  `Orchard.Agreement.dot_local,
  `Orchard.Agreement.dot_dual,
  `Orchard.Agreement.lower_few,
  `Orchard.Agreement.lower_many,
  `Orchard.Agreement.discrete,
  `Orchard.Agreement.lower_integer,
  `Orchard.Agreement.edge_ok,
  `Orchard.Agreement.edge_out,
  `Orchard.Agreement.edge_inc,
  `Orchard.Agreement.edge_err,
  `Orchard.Agreement.edge_dot,
  `Orchard.Agreement.sum_two,
  `Orchard.Agreement.sum_two_dot,
  `Orchard.Agreement.attain_two,
  `Orchard.Agreement.attain_few,
  `Orchard.Agreement.attain_many,
  `Orchard.Agreement.attain_split,
  `Orchard.Agreement.attain_upper,
  `Orchard.Agreement.pair_perm,
  `Orchard.Agreement.pricing,
  `Orchard.Agreement.discrete_optimal,
  `Orchard.Agreement.positive_denominator,
  `Orchard.Agreement.kappa_antitone,
  `Orchard.Agreement.kappa_floor,
  `Orchard.Agreement.odd_top,
  `Orchard.Agreement.even_top,
  `Orchard.Agreement.two_prefix,
  `Orchard.Agreement.changed_prefix,
  `Orchard.Agreement.stability_two,
  `Orchard.Agreement.unique_trace,
  `Orchard.Agreement.impossible52,
  `Orchard.Agreement.prior_checks,
  `Orchard.Agreement.witness53,
  `Orchard.Agreement.witness_printed,
  `Orchard.Agreement.row7_cast,
  `Orchard.Agreement.col7_cast,
  `Orchard.Agreement.parts7,
  `Orchard.Agreement.edits7_cast,
  `Orchard.Agreement.minimum53]

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let mut imports : Array Import := #[]
  let mut entries : Std.HashMap Name ConstantInfo := {}
  let mut ignored : Nat := 0
  for n in modules do
    let (file, _) ← readModuleData (← findOLean n)
    for imp in file.imports do
      if !modules.contains imp.module && !imports.any (fun x => x.module == imp.module) then
        imports := imports.push imp
    for ci in file.constants do
      if ci.isUnsafe || ci.isPartial then
        ignored := ignored + 1
        continue
      if let .axiomInfo _ := ci then throw <| IO.userError s!"axiom in {n}"
      if ci.getUsedConstantsAsSet.contains `sorryAx then throw <| IO.userError s!"incomplete {ci.name}"
      if let some x := entries[ci.name]? then
        unless x.type == ci.type do throw <| IO.userError s!"overlap at {ci.name}"
      entries := entries.insert ci.name ci
  let env ← importModules imports {}
  for n in modules do
    if env.header.moduleNames.contains n then throw <| IO.userError s!"preloaded {n}"
  for t in selected do
    unless !env.contains t && entries.contains t do throw <| IO.userError s!"bad selection {t}"
  let fresh ← Environment.replay entries env
  for (name,_) in entries do
    unless fresh.contains name do throw <| IO.userError s!"dropped {name}"
  for t in selected do
    unless fresh.contains t do throw <| IO.userError s!"missing {t}"
    IO.println s!"ok {t}"
  IO.println s!"PASS {modules.size} modules, {entries.size} declarations, {selected.size} selected, {ignored} unsafe or partial codegen entries omitted"
