module

public import Proofs.shift_measure_integrability
public import Proofs.distance_zero_relation
public import Proofs.ultraproduct_normed_lattice
import Proofs.valuation_inf_decomposition

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
universe u

namespace step_function_structure_entropy_decomposition_determinant
variable {L : Type*} [valued_complete_lattice L]
open normed_smul_metric_space
theorem eval_sup_inf_subadditive (x : step_function_structure_entropy_decomposition_determinant L) (S T : L) :
    inner_product_form (is_unit_of_is_unit_submodule S) x + inner_product_form (is_unit_of_is_unit_submodule T) x ≤ inner_product_form (is_unit_of_is_unit_submodule (S ⊔ T)) x + inner_product_form (is_unit_of_is_unit_submodule (S ⊓ T)) x := dual_step_coupling_integrals.eval_sup_inf_subadditive x S T
theorem eval_as_supremum (z x : step_function_structure_entropy_decomposition_determinant L) : inner_product_form z x = degree_integral_orthogonal_pair_lattice_steps (fun S => inner_product_form (is_unit_of_is_unit_submodule S) x) z := dual_step_coupling_integrals.eval_as_supremum z x
theorem inner_top_eq (x : step_function_structure_entropy_decomposition_determinant L) : inner_product_form (is_unit_of_is_unit_submodule ⊤) x = x.step_mean := by rw [step_fun_top_equals_const_one, pairing_const_left, one_mul]
theorem eval_lipschitz_bound_orthogonal_pair_lattice_steps_2 (S T : L) (x : step_function_structure_entropy_decomposition_determinant L) :
    |inner_product_form (is_unit_of_is_unit_submodule S) x - inner_product_form (is_unit_of_is_unit_submodule T) x| ≤ norm_from_origin x * √(valued_lattice.join_meet_val_diff S T) := dual_step_coupling_integrals.eval_lipschitz_bound_orthogonal_pair_lattice_steps_2 S T x
theorem valuation_monotone_in_argument (S : L) {x y : step_function_structure_entropy_decomposition_determinant L} (h : x ≤ y) : inner_product_form (is_unit_of_is_unit_submodule S) x ≤ inner_product_form (is_unit_of_is_unit_submodule S) y := dual_step_coupling_integrals.valuation_monotone_in_argument S h
theorem average_monotone {x y : step_function_structure_entropy_decomposition_determinant L} (h : x ≤ y) : x.step_mean ≤ y.step_mean := by simpa [inner_top_eq] using valuation_monotone_in_argument ⊤ h
theorem le_antisymm_via_norm {x y : step_function_structure_entropy_decomposition_determinant L} (h : x ≤ y) (hm : y.step_mean ≤ x.step_mean) : x = y := dual_step_coupling_integrals.le_antisymm_via_norm h hm
theorem step_optimality_condition (x : step_function_structure_entropy_decomposition_determinant L) (a : ℝ) (S : L) :
    inner_product_form (is_unit_of_is_unit_submodule S) x - a * val S ≤ inner_product_form (is_unit_of_is_unit_submodule (x.step a)) x - a * val (x.step a) ∧
    (inner_product_form (is_unit_of_is_unit_submodule (x.step a)) x - a * val (x.step a) ≤ inner_product_form (is_unit_of_is_unit_submodule S) x - a * val S → S ≤ x.step a) := dual_step_coupling_integrals.step_optimality_condition x a S

theorem is_orthogonal_pair.symm {x x' : step_function_structure_entropy_decomposition_determinant L} (h : is_orthogonal_pair x x') : is_orthogonal_pair x' x := (add2_comm _ _).trans h
theorem is_orthogonal_pair.smul {x x' : step_function_structure_entropy_decomposition_determinant L} (h : is_orthogonal_pair x x') (a : ℝ≥0) : is_orthogonal_pair (a • x) (a • x') := dist_zero_scalar_mul h a
theorem is_orthogonal_pair.C_measure_equals {x x' : step_function_structure_entropy_decomposition_determinant L} (h : is_orthogonal_pair x x') : x'.C_measure_equals = x.C_measure_equals.map Neg.neg := dual_step_coupling_integrals.dual_step_map_neg h
theorem is_orthogonal_pair.step_mean {x x' : step_function_structure_entropy_decomposition_determinant L} (h : is_orthogonal_pair x x') : x'.step_mean = -x.step_mean := dual_step_coupling_integrals.dual_value_negation h
theorem is_orthogonal_pair.ker_range_is_compl {x x' : step_function_structure_entropy_decomposition_determinant L} (h : is_orthogonal_pair x x') {a : ℝ} (ha : x.C_measure_equals {a} = 0) :
    IsCompl (x.step a) (x'.step (-a)) := dual_step_coupling_integrals.dual_step_complement_point h ha
theorem is_orthogonal_pair.neg_relation_step_sup_compl {x x' : step_function_structure_entropy_decomposition_determinant L} (h : is_orthogonal_pair x x') (a : ℝ) :
    IsCompl (x.step a) (⨆ b ∈ Set.Ioi (-a), x'.step b) := dual_step_coupling_integrals.dual_step_complement_sup h a
theorem dual_of_dense_complement {x x' : step_function_structure_entropy_decomposition_determinant L} {D : Set ℝ} (hD : Dense D)
    (h : ∀ a ∈ D, IsCompl (x.step a) (x'.step (-a))) : is_orthogonal_pair x x' := dual_step_coupling_integrals.dual_of_dense_complement hD h
theorem is_orthogonal_pair.comp {x x' : step_function_structure_entropy_decomposition_determinant L} (h : is_orthogonal_pair x x') (φ : ℝ → ℝ) (hφ : chain_threshold_structure φ) (hφ' : chain_threshold_structure fun a => -φ (-a)) :
    is_orthogonal_pair (comp φ hφ x) (comp _ hφ' x') := dual_step_coupling_integrals.dual_preserved_under_comp h φ hφ hφ'
theorem is_orthogonal_pair.mirror_inner_product_nonpos {x x' : step_function_structure_entropy_decomposition_determinant L} (h : is_orthogonal_pair x x') (z : step_function_structure_entropy_decomposition_determinant L) : inner_product_form z x + inner_product_form z x' ≤ 0 := dist_zero_pairing_nonpos h z
theorem is_orthogonal_pair.step_decomposition_iff {x x' : step_function_structure_entropy_decomposition_determinant L} (h : is_orthogonal_pair x x') (z : step_function_structure_entropy_decomposition_determinant L) : is_fixed_by_group_element x x' z ↔ inner_product_form z x + inner_product_form z x' = 0 :=
  dual_step_coupling_integrals.step_decomposition_iff h z
theorem is_orthogonal_pair.mirror_eq_alternate_char {x x' : step_function_structure_entropy_decomposition_determinant L} (h : is_orthogonal_pair x x') {z : step_function_structure_entropy_decomposition_determinant L} : is_fixed_by_group_element x x' z ↔ sieve_parameter_conditions x x' z := h.step_decomposition_iff z
theorem is_orthogonal_pair.stab_iff_stabilizes_all_pi {x x' : step_function_structure_entropy_decomposition_determinant L} (h : is_orthogonal_pair x x') (S : L) : is_orthogonal_at_level x x' S ↔
    ∀ a, x.C_measure_equals {a} = 0 → S = (S ⊓ x.step a) ⊔ (S ⊓ x'.step (-a)) := dual_step_coupling_integrals.stab_iff_stabilizes_all_pi h S
theorem is_orthogonal_at_level.symm {x x' : step_function_structure_entropy_decomposition_determinant L} {S : L} (h : is_orthogonal_at_level x x' S) : is_orthogonal_at_level x' x S := (add_comm _ _).trans h
theorem is_fixed_by_group_element.symm {x x' z : step_function_structure_entropy_decomposition_determinant L} (h : is_fixed_by_group_element x x' z) : is_fixed_by_group_element x' x z := fun a => (h a).symm
theorem is_orthogonal_pair.mirror_set_closure_properties {x x' : step_function_structure_entropy_decomposition_determinant L} (h : is_orthogonal_pair x x') : is_orthogonal_at_level x x' ⊥ ∧ is_orthogonal_at_level x x' ⊤ ∧
    SupClosed {S | is_orthogonal_at_level x x' S} ∧ InfClosed {S | is_orthogonal_at_level x x' S} ∧
    valued_lattice.norm_of_finset {S | is_orthogonal_at_level x x' S} ⊆ {S | is_orthogonal_at_level x x' S} := dual_step_coupling_integrals.mirror_set_closure_properties h
theorem is_orthogonal_pair.mirror_comp_preserves_set {x x' : step_function_structure_entropy_decomposition_determinant L} (h : is_orthogonal_pair x x') (φ : ℝ → ℝ) (hφ : chain_threshold_structure φ) (hφ' : chain_threshold_structure fun a => -φ (-a))
    {S : L} (hS : is_orthogonal_at_level x x' S) : is_orthogonal_at_level (step_function_structure_entropy_decomposition_determinant.comp φ hφ x) (step_function_structure_entropy_decomposition_determinant.comp _ hφ' x') S := dual_step_coupling_integrals.mirror_comp_preserves_set h φ hφ hφ' hS
section Shift
variable {n n' x y z : step_function_structure_entropy_decomposition_determinant L} (h : is_orthogonal_pair n n')
include h
theorem is_orthogonal_pair.mirror_point_n : is_fixed_by_group_element n n' n := h.mirror_eq_alternate_char.2 (zero_mem_congruence_set h)
theorem is_orthogonal_pair.mirror_point_n_prime : is_fixed_by_group_element n n' n' := h.symm.mirror_point_n.symm
theorem is_orthogonal_pair.mirror_const (c : ℝ) : is_fixed_by_group_element n n' (const c) :=
  (h.step_decomposition_iff _).2 (by rw [pairing_const_left, pairing_const_left, h.step_mean]; ring)
theorem is_orthogonal_pair.mirror_smul_x (hx : is_fixed_by_group_element n n' x) (a : ℝ≥0) : is_fixed_by_group_element n n' (a • x) :=
  h.mirror_eq_alternate_char.2 ((h.mirror_eq_alternate_char.1 hx).smul a)
theorem is_orthogonal_pair.mirror_add (hx : is_fixed_by_group_element n n' x) (hy : is_fixed_by_group_element n n' y) : is_fixed_by_group_element n n' (x ⊞₂ y) :=
  h.mirror_eq_alternate_char.2 (sieve_parameter_conditions.box h (h.mirror_eq_alternate_char.1 hx) (h.mirror_eq_alternate_char.1 hy))
theorem is_orthogonal_pair.mirror_set_is_sublattice : katet_metric_space.closed_convex_nonempty {z | is_fixed_by_group_element n n' z} := by
  simpa only [h.mirror_eq_alternate_char] using congruence_set_compact h
theorem is_orthogonal_pair.mirror_smul_pair (hx : is_fixed_by_group_element n n' x) (a : ℝ≥0) : is_fixed_by_group_element (a • n) (a • n') x :=
  (h.smul a).mirror_eq_alternate_char.2 ((h.mirror_eq_alternate_char.1 hx).B_smul_left a)
theorem is_orthogonal_pair.add_right_inv (hx : is_fixed_by_group_element n n' x) : x ⊞₂ n ⊞₂ n' = x := sieve_parameter_conditions.relation_descend h (h.mirror_eq_alternate_char.1 hx)
theorem is_orthogonal_pair.norm_add_distrib (hx : is_fixed_by_group_element n n' x) (hy : is_fixed_by_group_element n n' y) : inner_product_form n (x ⊞₂ y) = inner_product_form n x + inner_product_form n y :=
  sieve_parameter_conditions.norm_add_distrib h (h.mirror_eq_alternate_char.1 hx) (h.mirror_eq_alternate_char.1 hy)
theorem is_orthogonal_pair.inner_add_le_right (hx : is_fixed_by_group_element n n' x) (hz : is_fixed_by_group_element n n' z) : inner_product_form z (x ⊞₂ n) = inner_product_form z x + inner_product_form z n :=
  sieve_parameter_conditions.inner_add_le_right h (h.mirror_eq_alternate_char.1 hx) (h.mirror_eq_alternate_char.1 hz)
theorem is_orthogonal_pair.shift_isometry (hx : is_fixed_by_group_element n n' x) (hy : is_fixed_by_group_element n n' y) : dist (x ⊞₂ n) (y ⊞₂ n) = dist x y :=
  sieve_parameter_conditions.shift_isometry h (h.mirror_eq_alternate_char.1 hx) (h.mirror_eq_alternate_char.1 hy)
theorem is_orthogonal_pair.add_assoc_under_relation (hx : is_fixed_by_group_element n n' x) (hy : is_fixed_by_group_element n n' y) : x ⊞₂ y ⊞₂ n = x ⊞₂ (y ⊞₂ n) :=
  sieve_parameter_conditions.shift_assoc h (h.mirror_eq_alternate_char.1 hx) (h.mirror_eq_alternate_char.1 hy)
end Shift
theorem is_orthogonal_pair.relation_descend {x x' z z' : step_function_structure_entropy_decomposition_determinant L} (h : is_orthogonal_pair x x') (hz : is_fixed_by_group_element x x' z) (hz' : is_fixed_by_group_element x x' z')
    (e : z ⊞₂ x = z' ⊞₂ x) : z = z' := by rw [← h.add_right_inv hz, e, h.add_right_inv hz']

section h_section_17
variable {L' : Type*} [valued_complete_lattice L'] (f : L →o L') (frame_derivative_formula : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤)
theorem f_preserves_dist_and (x y : step_function_structure_entropy_decomposition_determinant L) :
    inner_product_form x y ≤ inner_product_form (ball_map f frame_derivative_formula ht x) (ball_map f frame_derivative_formula ht y) ∧ norm_from_origin (ball_map f frame_derivative_formula ht x) = norm_from_origin x := dual_step_coupling_integrals.f_preserves_dist_and f frame_derivative_formula ht x y
theorem projection_smul (t : ℝ≥0) (x : step_function_structure_entropy_decomposition_determinant L) : ball_map f frame_derivative_formula ht (t • x) = t • ball_map f frame_derivative_formula ht x := map_commutes_with_orthogonal_pair_lattice_steps_3 f frame_derivative_formula ht t x
theorem projection_zero : ball_map f frame_derivative_formula ht 0 = 0 := map_const_is_const f frame_derivative_formula ht 0
theorem projection_lipschitz_one : LipschitzWith 1 (ball_map f frame_derivative_formula ht) := by
  refine LipschitzWith.mk_one fun x y => (sq_le_sq₀ dist_nonneg dist_nonneg).1 ?_
  have := (f_preserves_dist_and f frame_derivative_formula ht x y).1
  rw [dist_sq_formula_geodesic_square_embedding, dist_sq_formula_geodesic_square_embedding, (f_preserves_dist_and f frame_derivative_formula ht x y).2, (f_preserves_dist_and f frame_derivative_formula ht y x).2]
  linarith
theorem norm_preserving_implies_dist_preserving {x y : step_function_structure_entropy_decomposition_determinant L} (h : inner_product_form (ball_map f frame_derivative_formula ht x) (ball_map f frame_derivative_formula ht y) = inner_product_form x y) :
    dist (ball_map f frame_derivative_formula ht x) (ball_map f frame_derivative_formula ht y) = dist x y := by
  refine (sq_eq_sq₀ dist_nonneg dist_nonneg).1 ?_
  rw [dist_sq_formula_geodesic_square_embedding, dist_sq_formula_geodesic_square_embedding, (f_preserves_dist_and f frame_derivative_formula ht x y).2, (f_preserves_dist_and f frame_derivative_formula ht y x).2, h]
theorem dist_preserving_implies_add_hom {x y : step_function_structure_entropy_decomposition_determinant L} (h : dist (ball_map f frame_derivative_formula ht x) (ball_map f frame_derivative_formula ht y) = dist x y) :
    ball_map f frame_derivative_formula ht (x ⊞₂ y) = ball_map f frame_derivative_formula ht x ⊞₂ ball_map f frame_derivative_formula ht y :=
  isometry_preserves_midpoint (projection_lipschitz_one f frame_derivative_formula ht) (projection_smul f frame_derivative_formula ht) h
theorem norm_preserving_implies_add_hom (x y : step_function_structure_entropy_decomposition_determinant L) (h : inner_product_form (ball_map f frame_derivative_formula ht x) (ball_map f frame_derivative_formula ht y) = inner_product_form x y) :
    ball_map f frame_derivative_formula ht (x ⊞₂ y) = ball_map f frame_derivative_formula ht x ⊞₂ ball_map f frame_derivative_formula ht y :=
  dist_preserving_implies_add_hom f frame_derivative_formula ht (norm_preserving_implies_dist_preserving f frame_derivative_formula ht h)
theorem eq_when_dist_reversed {x y : step_function_structure_entropy_decomposition_determinant L} (h : inner_product_form (ball_map f frame_derivative_formula ht x) (ball_map f frame_derivative_formula ht y) ≤ inner_product_form x y) :
    joint_step_measure (ball_map f frame_derivative_formula ht x) (ball_map f frame_derivative_formula ht y) = joint_step_measure x y := dual_step_coupling_integrals.eq_when_dist_reversed f frame_derivative_formula ht h
theorem is_orthogonal_pair.ball_map {x x' : step_function_structure_entropy_decomposition_determinant L} (h : is_orthogonal_pair x x') (e : dist (ball_map f frame_derivative_formula ht x) (ball_map f frame_derivative_formula ht x') = dist x x') :
    is_orthogonal_pair (ball_map f frame_derivative_formula ht x) (ball_map f frame_derivative_formula ht x') := by
  rw [is_orthogonal_pair, ← dist_preserving_implies_add_hom f frame_derivative_formula ht e, h, projection_zero]
variable (hi : ∀ a b, f (a ⊓ b) = f a ⊓ f b)
include hi
theorem projection_is_isometry : Isometry (ball_map f frame_derivative_formula ht) := .of_dist_eq (map_preserves_distance_orthogonal_pair_lattice_steps_2 f frame_derivative_formula ht hi)
theorem dist_eq_under_map (x y : step_function_structure_entropy_decomposition_determinant L) : joint_step_measure (ball_map f frame_derivative_formula ht x) (ball_map f frame_derivative_formula ht y) = joint_step_measure x y :=
  pair_measure_unique _ _ fun a b => by rw [pair_measure_quadrant_formula, map_step_eq_apply, map_step_eq_apply, ← hi, frame_derivative_formula]
theorem inner_eq_under_map (x y : step_function_structure_entropy_decomposition_determinant L) : inner_product_form (ball_map f frame_derivative_formula ht x) (ball_map f frame_derivative_formula ht y) = inner_product_form x y :=
  inner_preserved_by_isometry_normed_cone_structure (projection_is_isometry f frame_derivative_formula ht hi) (projection_zero f frame_derivative_formula ht) x y
theorem map_preserves_addition_orthogonal_pair_lattice_steps (x y : step_function_structure_entropy_decomposition_determinant L) : ball_map f frame_derivative_formula ht (x ⊞₂ y) = ball_map f frame_derivative_formula ht x ⊞₂ ball_map f frame_derivative_formula ht y :=
  dist_preserving_implies_add_hom f frame_derivative_formula ht (map_preserves_distance_orthogonal_pair_lattice_steps_2 f frame_derivative_formula ht hi x y)
theorem range_char : Set.range (ball_map f frame_derivative_formula ht) = {y | ∀ a, y.step a ∈ Set.range f} := dual_step_coupling_integrals.range_char f frame_derivative_formula ht hi
end h_section_17
theorem dist_lipschitz_sqrt_C {L' : Type*} [valued_complete_lattice L'] (f : L →o L') (C : ℝ) (frame_derivative_formula ht hb) (x y : step_function_structure_entropy_decomposition_determinant L) :
    dist (map_step_lipschitz f C frame_derivative_formula ht hb x) (map_step_lipschitz f C frame_derivative_formula ht hb y) ≤ √C * dist x y := dual_step_coupling_integrals.dist_lipschitz_sqrt_C f C frame_derivative_formula ht hb x y

instance (S : L) : Fact (⊥ ≤ S) := ⟨bot_le⟩
instance (S : L) : Fact (S ≤ ⊤) := ⟨le_top⟩
theorem interval_map_lipschitz_one_orthogonal_pair_lattice_steps_2 (b a : L) [Fact (b ≤ a)] : LipschitzWith 1 (residue_map_abbrev b a) :=
  .mk_one fun x y => (dist_lipschitz_sqrt_C (matrix_mod_hom b a) 1 _ _ _ x y).trans_eq (by simp)
theorem val_apply_subtraction (b a : L) [Fact (b ≤ a)] (x : step_function_structure_entropy_decomposition_determinant L) : (residue_map_abbrev b a x).step_mean = inner_product_form (is_unit_of_is_unit_submodule a) x - inner_product_form (is_unit_of_is_unit_submodule b) x := dual_step_coupling_integrals.val_apply_subtraction x
theorem integral_max_inequality {x y : step_function_structure_entropy_decomposition_determinant L} (h : ∀ a, 0 ≤ inner_product_form (is_unit_of_is_unit_submodule (x.step a)) y) (c : ℝ) :
    ∫ a, max (a - c) 0 ∂x.C_measure_equals ≤ ∫ a, max (a - c) 0 ∂(x ⊞₂ y).C_measure_equals := dual_step_coupling_integrals.integral_max_inequality h c
end step_function_structure_entropy_decomposition_determinant

end entropy_decomposition_determinant
