import Cube
import Arithmetic
import Halving
import Recovery
import Peeling
import Gap
import Packing
import Collision
import Rhombus
import Stars
import Action
import TwoError
import LocalGroup
import StarTensor
import Rate
import RatInput
import Blocks
import Round
import Height
import Projections
import Chain
import Cycle
import Sharing
import Residues
import Tilt
import Colors
import LongCut
import LogBits
import Book
import FaceSum
import FaceAxis
import FaceSite
import FacePath
import FaceOrder
import FaceScale

/- Report kernel dependencies of every local lemma and theorem. -/

-- Cube
#print axioms Orchard.binary_unique
#print axioms Orchard.collision_codim
#print axioms Orchard.collision_annihilated

-- Arithmetic
#print axioms Orchard.cutoff
#print axioms Orchard.bounded_sum
#print axioms Orchard.annihilate
#print axioms Orchard.difference_height

-- Halving
#print axioms Orchard.act_rank
#print axioms Orchard.act_mul
#print axioms Orchard.excess_sup_inf
#print axioms Orchard.score_sup_inf
#print axioms Orchard.score_act
#print axioms Orchard.invariant_max
#print axioms Orchard.halving
#print axioms Orchard.empty_intersection

-- Recovery
#print axioms Orchard.stack_inverse
#print axioms Orchard.recover

-- Peeling
#print axioms Orchard.sum_rank
#print axioms Orchard.remove_one
#print axioms Orchard.peeling
#print axioms Orchard.joint_threshold

-- Gap
#print axioms Orchard.strict_gap
#print axioms Orchard.optimized_gap
#print axioms Orchard.energy_gap
#print axioms Orchard.energy_max
#print axioms Orchard.energy_equality
#print axioms Orchard.energy_interior
#print axioms Orchard.exact_witness
#print axioms Orchard.equal_endpoints
#print axioms Orchard.improved_example

-- Packing
#print axioms Orchard.take_load
#print axioms Orchard.pack_loads
#print axioms Orchard.replicated_packing
#print axioms Orchard.half_survive
#print axioms Orchard.choose_hash
#print axioms Orchard.integer_entropy_tests

-- Collision
#print axioms Orchard.sparse_deficit
#print axioms Orchard.exclude_remainder
#print axioms Orchard.short_segment_cost
#print axioms Orchard.forced_jump
#print axioms Orchard.six_patterns
#print axioms Orchard.two_bits
#print axioms Orchard.uniform_strict
#print axioms Orchard.ten_bit_constants

-- Rhombus
#print axioms Orchard.aspect_bound
#print axioms Orchard.diamond_weights
#print axioms Orchard.equal_variance
#print axioms Orchard.ray_defect
#print axioms Orchard.area_loss
#print axioms Orchard.extension_constants

-- Stars
#print axioms Orchard.boxPair_bound
#print axioms Orchard.boxPair_extend
#print axioms Orchard.box_injective
#print axioms Orchard.box_rank
#print axioms Orchard.box_fraction
#print axioms Orchard.identity_fraction

-- Action
#print axioms Orchard.Cover.excess_sup_inf
#print axioms Orchard.Cover.score_sup_inf
#print axioms Orchard.Cover.score_act
#print axioms Orchard.Cover.invariant_max
#print axioms Orchard.Cover.shrink
#print axioms Orchard.Cover.half_batch
#print axioms Orchard.Cover.batches
#print axioms Orchard.Cover.matrix_recovery

-- TwoError
#print axioms Orchard.Cover.separate
#print axioms Orchard.Cover.irreducible
#print axioms Orchard.Cover.span_in_range
#print axioms Orchard.Cover.two_error_recovery

-- LocalGroup
#print axioms Orchard.Cover.sg_sq
#print axioms Orchard.Cover.group_finite
#print axioms Orchard.Cover.can_move
#print axioms Orchard.Cover.can_separate
#print axioms Orchard.Cover.star_recovery

-- StarTensor
#print axioms Orchard.Cover.height_images
#print axioms Orchard.Cover.eval_permuted
#print axioms Orchard.Cover.image_column
#print axioms Orchard.Cover.star_tensor
#print axioms Orchard.Cover.exponential_recovery_div
#print axioms Orchard.Cover.exponential_recovery

-- Rate
#print axioms Orchard.Cover.linear_slack
#print axioms Orchard.Cover.integral_ceiling
#print axioms Orchard.Cover.list_height
#print axioms Orchard.Cover.grouped_size
#print axioms Orchard.Cover.star_rate_div
#print axioms Orchard.Cover.star_rate
#print axioms Orchard.Cover.star_preorder

-- RatInput
#print axioms Orchard.Cover.integerize
#print axioms Orchard.Cover.clear_qpow
#print axioms Orchard.Cover.clear_qimage
#print axioms Orchard.Cover.clear_exact
#print axioms Orchard.Cover.clear_modular
#print axioms Orchard.Cover.qstar_rate

-- Blocks
#print axioms Orchard.Cover.raise_bound
#print axioms Orchard.Cover.bound_entries
#print axioms Orchard.Cover.clear_block
#print axioms Orchard.Cover.join_injective
#print axioms Orchard.Cover.word_sum
#print axioms Orchard.Cover.coeff_append
#print axioms Orchard.Cover.bounded_product
#print axioms Orchard.Cover.append_blocks
#print axioms Orchard.Cover.uniform_block

-- Round
#print axioms Orchard.Cover.round_scalar
#print axioms Orchard.Cover.scalar_size
#print axioms Orchard.Cover.scaled_entry
#print axioms Orchard.Cover.rescale_sum
#print axioms Orchard.Cover.normalized_sum
#print axioms Orchard.Cover.round_block
#print axioms Orchard.Cover.qstar_round
#print axioms Orchard.Cover.rational_star_rate_iff
#print axioms Orchard.Cover.rational_star_preorder_iff

-- Height
#print axioms Orchard.Height.orthogonal
#print axioms Orchard.Height.coefficient_window
#print axioms Orchard.Height.sphere
#print axioms Orchard.Height.constant_tuples

-- Projections
#print axioms Orchard.Projection.flat_margin
#print axioms Orchard.Projection.pair_cost
#print axioms Orchard.Projection.two_orientations
#print axioms Orchard.Projection.insert_entropy
#print axioms Orchard.Projection.expand_margin
#print axioms Orchard.Projection.complete_in_y
#print axioms Orchard.Projection.small_polynomial
#print axioms Orchard.Projection.angular_positive
#print axioms Orchard.Projection.projection_obstruction
#print axioms Orchard.Projection.limiting_cosines
#print axioms Orchard.Projection.angle_coordinates
#print axioms Orchard.Projection.length_coordinates

-- Chain
#print axioms Orchard.Path.extrema_exists
#print axioms Orchard.Path.predecessor_max
#print axioms Orchard.Path.cross
#print axioms Orchard.Path.split_term
#print axioms Orchard.Path.layer_sum
#print axioms Orchard.Path.layer_cost
#print axioms Orchard.Path.legal_step
#print axioms Orchard.Path.replacement
#print axioms Orchard.Path.path_total

-- Cycle
#print axioms Orchard.Cycle.cells
#print axioms Orchard.Cycle.cell_product
#print axioms Orchard.Cycle.flip_inverse
#print axioms Orchard.Cycle.rank_test
#print axioms Orchard.Cycle.row_mem
#print axioms Orchard.Cycle.many_rows
#print axioms Orchard.Cycle.rectangle
#print axioms Orchard.Cycle.edge_same
#print axioms Orchard.Cycle.edge_joint
#print axioms Orchard.Cycle.one_column
#print axioms Orchard.Cycle.inside_block
#print axioms Orchard.Cycle.cycle_never_one

-- Sharing
#print axioms Orchard.Sharing.new_diff
#print axioms Orchard.Sharing.old_diff
#print axioms Orchard.Sharing.square_filter
#print axioms Orchard.Sharing.sharing_iff
#print axioms Orchard.Sharing.offset

-- Residues
#print axioms Orchard.Residues.translate
#print axioms Orchard.Residues.shift
#print axioms Orchard.Residues.divides_half
#print axioms Orchard.Residues.horizontal
#print axioms Orchard.Residues.projection
#print axioms Orchard.Residues.four_moduli

-- Tilt
#print axioms Orchard.Tilt.rescale
#print axioms Orchard.Tilt.half_coordinates
#print axioms Orchard.Tilt.root_square
#print axioms Orchard.Tilt.loss_nonneg
#print axioms Orchard.Tilt.one_orientation
#print axioms Orchard.Tilt.obstruction
#print axioms Orchard.Tilt.sqrt_interpolate
#print axioms Orchard.Tilt.price_interpolate
#print axioms Orchard.Tilt.interpolation_strict
#print axioms Orchard.Tilt.weight_cancel
#print axioms Orchard.Tilt.interval_obstruction

-- Colors
#print axioms Orchard.Colors.collision_count
#print axioms Orchard.Colors.cost_sum
#print axioms Orchard.Colors.good_coloring
#print axioms Orchard.Colors.two_decoders

-- LongCut
#print axioms Orchard.LongCut.masses_sum
#print axioms Orchard.LongCut.entropy_product
#print axioms Orchard.LongCut.hypergeom
#print axioms Orchard.LongCut.binomial_root
#print axioms Orchard.LongCut.gain_step
#print axioms Orchard.LongCut.combine
#print axioms Orchard.LongCut.recurse
#print axioms Orchard.LongCut.endpoint
#print axioms Orchard.LongCut.two_positions
#print axioms Orchard.LongCut.long_sides

-- LogBits
#print axioms Orchard.LogBits.div_log
#print axioms Orchard.LogBits.word_lower
#print axioms Orchard.LogBits.ratio
#print axioms Orchard.LogBits.lower
#print axioms Orchard.LogBits.upper
#print axioms Orchard.LogBits.exact_power
#print axioms Orchard.LogBits.root_counts
#print axioms Orchard.LogBits.short_bound

-- Book
#print axioms Orchard.Book.rho_pos
#print axioms Orchard.Book.rho_sq
#print axioms Orchard.Book.p_neg
#print axioms Orchard.Book.threshold
#print axioms Orchard.Book.rho_deriv
#print axioms Orchard.Book.profile_deriv
#print axioms Orchard.Book.rho_abs
#print axioms Orchard.Book.profile_infty
#print axioms Orchard.Book.end_bound
#print axioms Orchard.Book.profile_zero
#print axioms Orchard.Book.book_bound
#print axioms Orchard.Book.margin
#print axioms Orchard.Book.question_10_1

-- FaceSum
#print axioms Orchard.Faces.reverse_window
#print axioms Orchard.Faces.middle_share
#print axioms Orchard.Faces.leave_two
#print axioms Orchard.Faces.one_half
#print axioms Orchard.Faces.all_deletions

-- FaceAxis
#print axioms Orchard.Faces.phi_pos
#print axioms Orchard.Faces.phi_sq
#print axioms Orchard.Faces.err_pos
#print axioms Orchard.Faces.err_tangent
#print axioms Orchard.Faces.quadratic_chord
#print axioms Orchard.Faces.err_line
#print axioms Orchard.Faces.err_total
#print axioms Orchard.Faces.err_narrow
#print axioms Orchard.Faces.diameter_errors

-- FaceSite
#print axioms Orchard.Faces.choose_y
#print axioms Orchard.Faces.tangent_square
#print axioms Orchard.Faces.gate_square
#print axioms Orchard.Faces.inner_square
#print axioms Orchard.Faces.pick_window
#print axioms Orchard.Faces.aux_c
#print axioms Orchard.Faces.one_position

-- FacePath
#print axioms Orchard.Faces.reflected
#print axioms Orchard.Faces.gate_flip
#print axioms Orchard.Faces.toward
#print axioms Orchard.Faces.phi_sym
#print axioms Orchard.Faces.build_gate
#print axioms Orchard.Faces.position_gate

-- FaceOrder
#print axioms Orchard.Faces.take_lowest
#print axioms Orchard.Faces.ordered_split
#print axioms Orchard.Faces.coord_zero
#print axioms Orchard.Faces.coord_end
#print axioms Orchard.Faces.large_diameter

-- FaceScale
#print axioms Orchard.Faces.height_from_wires
#print axioms Orchard.Faces.midpoint_sides
#print axioms Orchard.Faces.midpoint_site
#print axioms Orchard.Faces.common_center
#print axioms Orchard.Faces.short_diameter
#print axioms Orchard.Faces.middle_diameter
#print axioms Orchard.Faces.in_segment
#print axioms Orchard.Faces.projected_profiles
#print axioms Orchard.Faces.overlapping
