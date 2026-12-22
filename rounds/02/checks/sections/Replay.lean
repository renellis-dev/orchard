import Lean.Replay

/- Fresh kernel check. No project module is in the starting environment. -/
open Lean

def modules : Array Name := #[`Count, `Bias, `Planes, `Defect, `Tails, `Sparse, `OrchardSections]
def selected : Array Name := #[
  `Orchard.capacity_gap,
  `Orchard.count_sections,
  `Orchard.section_two,
  `Orchard.small_fees,
  `Orchard.sparse_numeric,
  `Orchard.total_corr,
  `Orchard.cancel,
  `Orchard.bias_sq,
  `Orchard.signed_count,
  `Orchard.pair_rule,
  `Orchard.affine_pos,
  `Orchard.affine_half,
  `Orchard.quadratic_three_quarters,
  `Orchard.sub_orth,
  `Orchard.span_singular,
  `Orchard.ortho_dim,
  `Orchard.ortho_size,
  `Orchard.core_size,
  `Orchard.compatible_family,
  `Orchard.projection_perp,
  `Orchard.projection_split,
  `Orchard.one_negative,
  `Orchard.no_eighteen,
  `Orchard.difference_realized,
  `Orchard.tail_mem,
  `Orchard.rank_formula,
  `Orchard.centered_pair,
  `Orchard.same_head,
  `Orchard.radical_bound,
  `Orchard.middle_cap,
  `Orchard.middle_fees,
  `Orchard.assemble]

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
