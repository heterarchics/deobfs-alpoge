module

public import Proofs.joint_measure_shifts
public import Proofs.antipodal_normed_cone
public import Proofs.ultraproduct_lattice_limit
import Proofs.inf_subtraction_identity

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
universe u

namespace step_function_structure_entropy_decomposition_determinant
variable {L : Type*} [valued_complete_lattice L]
open normed_smul_metric_space
theorem submodular_inequality_dual_step_coupling_integrals (x : step_function_structure_entropy_decomposition_determinant L) (S T : L) :
    fin_sum_inclusion (lift_equiv S) x + fin_sum_inclusion (lift_equiv T) x ≤ fin_sum_inclusion (lift_equiv (S ⊔ T)) x + fin_sum_inclusion (lift_equiv (S ⊓ T)) x :=
  dual_step_coupling_integrals.submodular_inequality_dual_step_coupling_integrals x S T
theorem eval_as_sup_over_principal_ideals (z x : step_function_structure_entropy_decomposition_determinant L) : fin_sum_inclusion z x = degree_integral_orthogonal_pair_lattice_steps (fun S => fin_sum_inclusion (lift_equiv S) x) z :=
  dual_step_coupling_integrals.eval_as_sup_over_principal_ideals z x
theorem eval_top_equals_norm (x : step_function_structure_entropy_decomposition_determinant L) : fin_sum_inclusion (lift_equiv ⊤) x = x.step_mean := dual_step_coupling_integrals.eval_top_equals_norm x
theorem lipschitz_bound_dual_step_coupling_integrals (S T : L) (x : step_function_structure_entropy_decomposition_determinant L) :
    |fin_sum_inclusion (lift_equiv S) x - fin_sum_inclusion (lift_equiv T) x| ≤ p_adic_norm_formula x * √(valued_lattice.D1_lt_d S T) :=
  dual_step_coupling_integrals.lipschitz_bound_dual_step_coupling_integrals S T x
theorem monotone_in_order (S : L) {x y : step_function_structure_entropy_decomposition_determinant L} (h : x ≤ y) : fin_sum_inclusion (lift_equiv S) x ≤ fin_sum_inclusion (lift_equiv S) y :=
  dual_step_coupling_integrals.monotone_in_order S h
theorem avg_monotone {x y : step_function_structure_entropy_decomposition_determinant L} (h : x ≤ y) : x.step_mean ≤ y.step_mean := by
  rw [← eval_top_equals_norm, ← eval_top_equals_norm]
  exact monotone_in_order ⊤ h
theorem antisymmetry_with {x y : step_function_structure_entropy_decomposition_determinant L} (h : x ≤ y) (hm : y.step_mean ≤ x.step_mean) : x = y :=
  dual_step_coupling_integrals.antisymmetry_with h hm
theorem step_characterization (x : step_function_structure_entropy_decomposition_determinant L) (a : ℝ) (S : L) :
    fin_sum_inclusion (lift_equiv S) x - a * val S ≤ fin_sum_inclusion (lift_equiv (x.step a)) x - a * val (x.step a) ∧
    (fin_sum_inclusion (lift_equiv (x.step a)) x - a * val (x.step a) ≤ fin_sum_inclusion (lift_equiv S) x - a * val S → S ≤ x.step a) :=
  dual_step_coupling_integrals.step_characterization x a S

theorem is_orthogonal_pair.symm {x x' : step_function_structure_entropy_decomposition_determinant L} (h : is_orthogonal_pair x x') : is_orthogonal_pair x' x :=
  show x' ⊞₂ x = 0 from (op_commutativity x' x).trans h
theorem is_orthogonal_pair.smul {x x' : step_function_structure_entropy_decomposition_determinant L} (h : is_orthogonal_pair x x') (a : ℝ≥0) : is_orthogonal_pair (a • x) (a • x') :=
  show a • x ⊞₂ a • x' = 0 from antipodal_smul h a
theorem is_orthogonal_pair.measure_m_equals_opaque_constant {x x' : step_function_structure_entropy_decomposition_determinant L} (h : is_orthogonal_pair x x') : x'.measure_m_equals_opaque_constant = x.measure_m_equals_opaque_constant.map Neg.neg :=
  dual_step_coupling_integrals.dual_step_map_neg h
theorem is_orthogonal_pair.step_mean {x x' : step_function_structure_entropy_decomposition_determinant L} (h : is_orthogonal_pair x x') : x'.step_mean = -x.step_mean := dual_step_coupling_integrals.antisymmetric_measure_negation h
theorem is_orthogonal_pair.is_compl {x x' : step_function_structure_entropy_decomposition_determinant L} (h : is_orthogonal_pair x x') {a : ℝ} (ha : x.measure_m_equals_opaque_constant {a} = 0) :
    IsCompl (x.step a) (x'.step (-a)) := dual_step_coupling_integrals.zero_point_measure_implies_complementary_steps h ha
theorem is_orthogonal_pair.neg_relation_step_sup_compl {x x' : step_function_structure_entropy_decomposition_determinant L} (h : is_orthogonal_pair x x') (a : ℝ) :
    IsCompl (x.step a) (⨆ b ∈ Set.Ioi (-a), x'.step b) := dual_step_coupling_integrals.complementary_step_and_sup_over_open_interval h a
theorem neg_relation_dense_criterion {x x' : step_function_structure_entropy_decomposition_determinant L} {D : Set ℝ} (hD : Dense D)
    (h : ∀ a ∈ D, IsCompl (x.step a) (x'.step (-a))) : is_orthogonal_pair x x' := dual_step_coupling_integrals.neg_relation_dense_criterion hD h
theorem is_orthogonal_pair.comp {x x' : step_function_structure_entropy_decomposition_determinant L} (h : is_orthogonal_pair x x') (φ : ℝ → ℝ) (hφ : chain_threshold_structure φ)
    (hφ' : chain_threshold_structure fun a => -φ (-a)) :
    is_orthogonal_pair (comp φ hφ x) (comp _ hφ' x') := dual_step_coupling_integrals.relation_preserved_under_composition_dual_step_coupling_integrals h φ hφ hφ'
theorem is_orthogonal_pair.determinant_increases_distance {x x' : step_function_structure_entropy_decomposition_determinant L} (h : is_orthogonal_pair x x') (z : step_function_structure_entropy_decomposition_determinant L) : fin_sum_inclusion z x + fin_sum_inclusion z x' ≤ 0 :=
  antipodal_inner_product_nonpos h z
theorem is_orthogonal_pair.bilinear_form_tau_equivalence {x x' : step_function_structure_entropy_decomposition_determinant L} (h : is_orthogonal_pair x x') (z : step_function_structure_entropy_decomposition_determinant L) :
    good_matrix_predicate x x' z ↔ fin_sum_inclusion z x + fin_sum_inclusion z x' = 0 :=
  dual_step_coupling_integrals.bilinear_form_tau_equivalence h z
theorem is_orthogonal_pair.witness_equivalence_under_condition {x x' : step_function_structure_entropy_decomposition_determinant L} (h : is_orthogonal_pair x x') {z : step_function_structure_entropy_decomposition_determinant L} : good_matrix_predicate x x' z ↔ valid_params_probabilistic_independence_bounds x x' z :=
  h.bilinear_form_tau_equivalence z
theorem is_orthogonal_pair.equality_characterization {x x' : step_function_structure_entropy_decomposition_determinant L} (h : is_orthogonal_pair x x') (S : L) : is_orthogonal_at_level x x' S ↔
    ∀ a, x.measure_m_equals_opaque_constant {a} = 0 → S = (S ⊓ x.step a) ⊔ (S ⊓ x'.step (-a)) := dual_step_coupling_integrals.equality_characterization h S
theorem is_orthogonal_at_level.symm {x x' : step_function_structure_entropy_decomposition_determinant L} {S : L} (h : is_orthogonal_at_level x x' S) : is_orthogonal_at_level x' x S :=
  show fin_sum_inclusion (lift_equiv S) x' + fin_sum_inclusion (lift_equiv S) x = 0 from (add_comm _ _).trans h
theorem good_matrix_predicate.symm {x x' z : step_function_structure_entropy_decomposition_determinant L} (h : good_matrix_predicate x x' z) : good_matrix_predicate x' x z := fun a => (h a).symm
theorem is_orthogonal_pair.sublattice_structure {x x' : step_function_structure_entropy_decomposition_determinant L} (h : is_orthogonal_pair x x') : is_orthogonal_at_level x x' ⊥ ∧ is_orthogonal_at_level x x' ⊤ ∧
    SupClosed {S | is_orthogonal_at_level x x' S} ∧ InfClosed {S | is_orthogonal_at_level x x' S} ∧
    valued_lattice.definable_x {S | is_orthogonal_at_level x x' S} ⊆ {S | is_orthogonal_at_level x x' S} := dual_step_coupling_integrals.sublattice_structure h
theorem is_orthogonal_pair.invariant_under_reparametrization {x x' : step_function_structure_entropy_decomposition_determinant L} (h : is_orthogonal_pair x x') (φ : ℝ → ℝ) (hφ : chain_threshold_structure φ)
    (hφ' : chain_threshold_structure fun a => -φ (-a)) {S : L} (hS : is_orthogonal_at_level x x' S) :
    is_orthogonal_at_level (step_function_structure_entropy_decomposition_determinant.comp φ hφ x) (step_function_structure_entropy_decomposition_determinant.comp _ hφ' x') S :=
  dual_step_coupling_integrals.invariant_under_reparametrization h φ hφ hφ' hS
section Shift
variable {n n' x y z : step_function_structure_entropy_decomposition_determinant L} (h : is_orthogonal_pair n n')
include h
theorem is_orthogonal_pair.mirror_point_n : good_matrix_predicate n n' n := h.witness_equivalence_under_condition.2 (zero_mem_congruence_set_proved h)
theorem is_orthogonal_pair.between_self : good_matrix_predicate n n' n' := h.witness_equivalence_under_condition.2 (zero_mem_congruence_set_proved h.symm).symm
theorem is_orthogonal_pair.between_const (c : ℝ) : good_matrix_predicate n n' (const c) := by
  refine (h.bilinear_form_tau_equivalence _).2 ?_
  rw [pairing_const_left, pairing_const_left, h.step_mean]
  ring
theorem is_orthogonal_pair.mirror_smul_x (hx : good_matrix_predicate n n' x) (a : ℝ≥0) : good_matrix_predicate n n' (a • x) :=
  h.witness_equivalence_under_condition.2 ((h.witness_equivalence_under_condition.1 hx).smul a)
theorem is_orthogonal_pair.between_add_closed (hx : good_matrix_predicate n n' x) (hy : good_matrix_predicate n n' y) : good_matrix_predicate n n' (x ⊞₂ y) :=
  h.witness_equivalence_under_condition.2 ((h.witness_equivalence_under_condition.1 hx).box h (h.witness_equivalence_under_condition.1 hy))
theorem is_orthogonal_pair.halfspace_nonempty : katet_metric_space.closed_convex_nonempty {z | good_matrix_predicate n n' z} := by
  rw [show {z | good_matrix_predicate n n' z} = {z | valid_params_probabilistic_independence_bounds n n' z} from Set.ext fun _ => h.witness_equivalence_under_condition]
  exact relation_set_is_compact h
theorem is_orthogonal_pair.mirror_smul_pair (hx : good_matrix_predicate n n' x) (a : ℝ≥0) : good_matrix_predicate (a • n) (a • n') x :=
  (h.smul a).witness_equivalence_under_condition.2 ((h.witness_equivalence_under_condition.1 hx).relation_smul_left a)
theorem is_orthogonal_pair.between_add_n_identity (hx : good_matrix_predicate n n' x) : x ⊞₂ n ⊞₂ n' = x :=
  (h.witness_equivalence_under_condition.1 hx).of_stab h
theorem is_orthogonal_pair.bilinear_addition_formula (hx : good_matrix_predicate n n' x) (hy : good_matrix_predicate n n' y) : fin_sum_inclusion n (x ⊞₂ y) = fin_sum_inclusion n x + fin_sum_inclusion n y :=
  (h.witness_equivalence_under_condition.1 hx).bilinear_addition_formula h (h.witness_equivalence_under_condition.1 hy)
theorem is_orthogonal_pair.additive_pairing (hx : good_matrix_predicate n n' x) (hz : good_matrix_predicate n n' z) : fin_sum_inclusion z (x ⊞₂ n) = fin_sum_inclusion z x + fin_sum_inclusion z n :=
  (h.witness_equivalence_under_condition.1 hx).additive_pairing h (h.witness_equivalence_under_condition.1 hz)
theorem is_orthogonal_pair.shift_preserves_distance_orthogonal_shift_algebra (hx : good_matrix_predicate n n' x) (hy : good_matrix_predicate n n' y) : dist (x ⊞₂ n) (y ⊞₂ n) = dist x y :=
  (h.witness_equivalence_under_condition.1 hx).shift_preserves_distance_orthogonal_shift_algebra h (h.witness_equivalence_under_condition.1 hy)
theorem is_orthogonal_pair.smooth_add_assoc (hx : good_matrix_predicate n n' x) (hy : good_matrix_predicate n n' y) : x ⊞₂ y ⊞₂ n = x ⊞₂ (y ⊞₂ n) :=
  (h.witness_equivalence_under_condition.1 hx).shift_associativity h (h.witness_equivalence_under_condition.1 hy)
end Shift
theorem is_orthogonal_pair.of_stab {x x' z z' : step_function_structure_entropy_decomposition_determinant L} (h : is_orthogonal_pair x x') (hz : good_matrix_predicate x x' z) (hz' : good_matrix_predicate x x' z')
    (e : z ⊞₂ x = z' ⊞₂ x) : z = z' :=
  calc z = z ⊞₂ x ⊞₂ x' := (h.between_add_n_identity hz).symm
    _ = z' ⊞₂ x ⊞₂ x' := by rw [e]
    _ = z' := h.between_add_n_identity hz'

section h_section_33
variable {L' : Type*} [valued_complete_lattice L'] (f : L →o L') (boolean_component_weight : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤)
theorem map_distance_and_norm_preserved (x y : step_function_structure_entropy_decomposition_determinant L) :
    fin_sum_inclusion x y ≤ fin_sum_inclusion (map_step_function f boolean_component_weight ht x) (map_step_function f boolean_component_weight ht y) ∧ p_adic_norm_formula (map_step_function f boolean_component_weight ht x) = p_adic_norm_formula x :=
  dual_step_coupling_integrals.map_distance_and_norm_preserved f boolean_component_weight ht x y
theorem map_smul_orthogonal_pair_lattice_steps (t : ℝ≥0) (x : step_function_structure_entropy_decomposition_determinant L) : map_step_function f boolean_component_weight ht (t • x) = t • map_step_function f boolean_component_weight ht x := by
  rw [smul_eq_smul_def, smul_eq_smul_def, f_commutes_with_scaling]
theorem map_zero_orthogonal_pair_lattice_steps : map_step_function f boolean_component_weight ht 0 = 0 := by
  simp only [zero_eq_const_zero, f_preserves_const]
theorem map_lipschitz_one : LipschitzWith 1 (map_step_function f boolean_component_weight ht) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  obtain ⟨hxy, hx⟩ := map_distance_and_norm_preserved f boolean_component_weight ht x y
  have hy := (map_distance_and_norm_preserved f boolean_component_weight ht y x).2
  rw [NNReal.coe_one, one_mul]
  refine le_of_pow_le_pow_left₀ two_ne_zero dist_nonneg ?_
  rw [dist_sq_expansion_normed_cone_structure, dist_sq_expansion_normed_cone_structure, hx, hy]
  linarith
theorem norm_eq_implies_dist_eq {x y : step_function_structure_entropy_decomposition_determinant L} (h : fin_sum_inclusion (map_step_function f boolean_component_weight ht x) (map_step_function f boolean_component_weight ht y) = fin_sum_inclusion x y) :
    dist (map_step_function f boolean_component_weight ht x) (map_step_function f boolean_component_weight ht y) = dist x y := by
  have hx := (map_distance_and_norm_preserved f boolean_component_weight ht x y).2
  have hy := (map_distance_and_norm_preserved f boolean_component_weight ht y x).2
  refine (sq_eq_sq₀ dist_nonneg dist_nonneg).1 ?_
  rw [dist_sq_expansion_normed_cone_structure, dist_sq_expansion_normed_cone_structure, hx, hy, h]
theorem dist_eq_implies_midpoint {x y : step_function_structure_entropy_decomposition_determinant L}
    (h : dist (map_step_function f boolean_component_weight ht x) (map_step_function f boolean_component_weight ht y) = dist x y) :
    map_step_function f boolean_component_weight ht (x ⊞₂ y) = map_step_function f boolean_component_weight ht x ⊞₂ map_step_function f boolean_component_weight ht y :=
  isometry_preserves_midpoint_sum (map_lipschitz_one f boolean_component_weight ht) (map_smul_orthogonal_pair_lattice_steps f boolean_component_weight ht) h
theorem norm_preserving_implies_add_hom (x y : step_function_structure_entropy_decomposition_determinant L) (h : fin_sum_inclusion (map_step_function f boolean_component_weight ht x) (map_step_function f boolean_component_weight ht y) = fin_sum_inclusion x y) :
    map_step_function f boolean_component_weight ht (x ⊞₂ y) = map_step_function f boolean_component_weight ht x ⊞₂ map_step_function f boolean_component_weight ht y :=
  dist_eq_implies_midpoint f boolean_component_weight ht (norm_eq_implies_dist_eq f boolean_component_weight ht h)
theorem norm_le_implies_eq {x y : step_function_structure_entropy_decomposition_determinant L} (h : fin_sum_inclusion (map_step_function f boolean_component_weight ht x) (map_step_function f boolean_component_weight ht y) ≤ fin_sum_inclusion x y) :
    joint_step_measure (map_step_function f boolean_component_weight ht x) (map_step_function f boolean_component_weight ht y) = joint_step_measure x y :=
  dual_step_coupling_integrals.norm_le_implies_eq f boolean_component_weight ht h
theorem is_orthogonal_pair.map_step_function {x x' : step_function_structure_entropy_decomposition_determinant L} (h : is_orthogonal_pair x x')
    (e : dist (map_step_function f boolean_component_weight ht x) (map_step_function f boolean_component_weight ht x') = dist x x') :
    is_orthogonal_pair (map_step_function f boolean_component_weight ht x) (map_step_function f boolean_component_weight ht x') := by
  show step_function_structure_entropy_decomposition_determinant.map_step_function f boolean_component_weight ht x ⊞₂ step_function_structure_entropy_decomposition_determinant.map_step_function f boolean_component_weight ht x' = 0
  rw [← dist_eq_implies_midpoint f boolean_component_weight ht e, show x ⊞₂ x' = 0 from h, map_zero_orthogonal_pair_lattice_steps]
variable (hi : ∀ a b, f (a ⊓ b) = f a ⊓ f b)
include hi
theorem map_is_isometry_orthogonal_pair_lattice_steps : Isometry (map_step_function f boolean_component_weight ht) :=
  Isometry.of_dist_eq fun x y => map_preserves_distance_orthogonal_pair_lattice_steps_3 f boolean_component_weight ht hi x y
theorem inner_eq_under_map (x y : step_function_structure_entropy_decomposition_determinant L) : fin_sum_inclusion (map_step_function f boolean_component_weight ht x) (map_step_function f boolean_component_weight ht y) = fin_sum_inclusion x y :=
  inner_isometry_preserved (map_is_isometry_orthogonal_pair_lattice_steps f boolean_component_weight ht hi) (map_zero_orthogonal_pair_lattice_steps f boolean_component_weight ht) x y
theorem gauge_preserved (x y : step_function_structure_entropy_decomposition_determinant L) : joint_step_measure (map_step_function f boolean_component_weight ht x) (map_step_function f boolean_component_weight ht y) = joint_step_measure x y :=
  norm_le_implies_eq f boolean_component_weight ht (inner_eq_under_map f boolean_component_weight ht hi x y).le
theorem midpoint_commutes_unconditionally (x y : step_function_structure_entropy_decomposition_determinant L) :
    map_step_function f boolean_component_weight ht (x ⊞₂ y) = map_step_function f boolean_component_weight ht x ⊞₂ map_step_function f boolean_component_weight ht y :=
  dist_eq_implies_midpoint f boolean_component_weight ht (map_preserves_distance_orthogonal_pair_lattice_steps_3 f boolean_component_weight ht hi x y)
theorem range_characterization_dual_step_coupling_integrals : Set.range (map_step_function f boolean_component_weight ht) = {y | ∀ a, y.step a ∈ Set.range f} :=
  dual_step_coupling_integrals.range_characterization_dual_step_coupling_integrals f boolean_component_weight ht hi
end h_section_33
theorem dist_lipschitz_sqrt {L' : Type*} [valued_complete_lattice L'] (f : L →o L') (C : ℝ) (boolean_component_weight ht hb) (x y : step_function_structure_entropy_decomposition_determinant L) :
    dist (lipschitz_map_step_function f C boolean_component_weight ht hb x) (lipschitz_map_step_function f C boolean_component_weight ht hb y) ≤ √C * dist x y :=
  dual_step_coupling_integrals.dist_lipschitz_sqrt f C boolean_component_weight ht hb x y

instance (S : L) : Fact (⊥ ≤ S) := ⟨bot_le⟩
instance (S : L) : Fact (S ≤ ⊤) := ⟨le_top⟩
theorem interval_map_lipschitz_one_orthogonal_pair_lattice_steps_3 (b a : L) [Fact (b ≤ a)] : LipschitzWith 1 (lift_zmod_equidistribution_approximation b a) :=
  LipschitzWith.of_dist_le_mul fun x y =>
    (dist_lipschitz_sqrt (matrix_mod_hom b a) 1 (interval_map_lipschitz b a) _ _ x y).trans (by simp)
theorem val_apply_subtraction (b a : L) [Fact (b ≤ a)] (x : step_function_structure_entropy_decomposition_determinant L) :
    (lift_zmod_equidistribution_approximation b a x).step_mean = fin_sum_inclusion (lift_equiv a) x - fin_sum_inclusion (lift_equiv b) x :=
  dual_step_coupling_integrals.val_apply_subtraction x
theorem integral_inequality_midpoint {x y : step_function_structure_entropy_decomposition_determinant L} (h : ∀ a, 0 ≤ fin_sum_inclusion (lift_equiv (x.step a)) y) (c : ℝ) :
    ∫ a, max (a - c) 0 ∂x.measure_m_equals_opaque_constant ≤ ∫ a, max (a - c) 0 ∂(x ⊞₂ y).measure_m_equals_opaque_constant :=
  dual_step_coupling_integrals.integral_inequality_midpoint h c
end step_function_structure_entropy_decomposition_determinant

end entropy_decomposition_determinant
