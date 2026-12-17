module

public import Proofs.probabilistic_covering_selection
public import Proofs.height_decomposition_norm
public import Proofs.admissible_group_action
import Proofs.projective_line_sum_identities
import Proofs.moller_interpolation

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace entropy_decomposition_determinant.measure_minkowski_constructions

section h_proof_section
open entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space
variable {K : Type} [Field K] [Infinite K] {M : finite_strict_complete_distance.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p]
  [PerfectRing K p]

theorem energy_decomposition_inequality_measure_minkowski_constructions (hM : M.lift_sum_formula = 1) (N N' : Finset (OnePoint K)) (hd : Disjoint N N')
    (h3 : 3 ≤ N'.card) (a r q : OnePoint K → filtration_structure_filtration_weight_decomposition M)
    (h0 : ∀ v, (a v).step_mean = 0 ∧ (r v).step_mean = 0 ∧ (q v).step_mean = 0) (ξ : ℝ≥0)
    (hξ : (N'.card : ℝ) - 2 ≤ ξ) (s : OnePoint K) :
    ∑ v ∈ N, (normed_smul_metric_space.p_adic_norm_formula (limit_of_frobenius_twists p N' q s) ^ 2 / ξ -
        dist (a v) (ξ⁻¹ • limit_of_frobenius_twists p N' q v) * normed_smul_metric_space.p_adic_norm_formula (limit_of_frobenius_twists p N' q s) +
        ∑ t ∈ N', normed_smul_metric_space.fin_sum_inclusion (q t) (r v)) -
      normed_smul_metric_space.p_adic_norm_formula (limit_of_frobenius_twists p N' q s) * (∑ t ∈ N', normed_smul_metric_space.p_adic_norm_formula (q t) - normed_smul_metric_space.p_adic_norm_formula (limit_of_frobenius_twists p N' q s)) ≤
    normed_smul_metric_space.fin_sum_inclusion (limit_of_frobenius_twists p N (fun v => a v ⊞₂ r v) s) (limit_of_frobenius_twists p N' q s) := by
  have hg := limit_satisfies_property p N' q
  have xi_ne_zero : ξ ≠ 0 := by
    rintro rfl
    rw [NNReal.coe_zero] at hξ
    linarith [show (3 : ℝ) ≤ N'.card by exact_mod_cast h3]
  have node : ∀ v ∈ N, p_adic_norm_formula (omega_comap p N' q) ^ 2 / ξ -
      dist (a v) (ξ⁻¹ • limit_of_frobenius_twists p N' q v) * p_adic_norm_formula (omega_comap p N' q) + ∑ t ∈ N', fin_sum_inclusion (q t) (r v) ≤
      matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.derivation_image v (a v ⊞₂ r v) (omega_comap p N' q) := by
    intro v boolean_component_weight
    have c1 := ratio_bound_for_exterior_point p N' q (by omega) (Finset.disjoint_left.1 hd boolean_component_weight) ξ hξ xi_ne_zero (omega_comap p N' q)
    have main_result_step_three := hg.le (matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.ring_hom_agreement_on_vanishing_elements _ (r v)) (by simp [matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.martingale_integrable, matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.principal_norm_zero])
    rw [norm_sq_eq_sq_norm] at c1
    rw [matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.energy_of_embedded] at main_result_step_three
    rw [dist_comm (a v)]
    linarith [matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.sup_norm_lipschitz_z (omega_comap p N' q) v (ξ⁻¹ • limit_of_frobenius_twists p N' q v) (a v),
      matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.height_subadditivity_limit (omega_comap p N' q) v (a v) (r v)]
  have e := hg.eq
  rw [matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.filtered_ring_structure_witt_verschiebung_filtration] at e
  have dg : ∑ t ∈ N', matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.derivation_image t (q t) (omega_comap p N' q) ≤ ∑ t ∈ N', p_adic_norm_formula (q t) * p_adic_norm_formula (omega_comap p N' q) :=
    Finset.sum_le_sum fun t _ => (matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.sup_norm_upper_bound _ t _).trans
      ((le_abs_self _).trans (by simpa [matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.evaluation_preserves_invariant_martingale_evaluation_projection_properties_3] using inner_le_norm_mul_norm_normed_cone_structure_3 (q t) (matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.box_sum_over_finite_set _ t)))
  have deg := (limit_satisfies_property p N fun v => a v ⊞₂ r v).le _ hg.fin
  have fib := matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.inner_product_monotone_under_evaluation (omega_comap p N' q) (omega_comap p N fun v => a v ⊞₂ r v) s
  rw [matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.filtered_ring_structure_witt_verschiebung_filtration] at deg
  rw [limit_component_identity, limit_component_identity] at fib
  rw [← Finset.sum_mul] at dg
  rw [← circumcenter_eq_via_one_point p N' q s]
  nlinarith [Finset.sum_le_sum node, hermitian_trace_form_symmetric (limit_of_frobenius_twists p N (fun v => a v ⊞₂ r v) s) (limit_of_frobenius_twists p N' q s)]
open Classical in
theorem three_point_cocycle_distance_bound (hM : M.lift_sum_formula = 1) (s t u : OnePoint K) (hst : s ≠ t) (transcendence_basis_implies_intermediate_field_generation : s ≠ u)
    (htu : t ≠ u) (z : OnePoint K → filtration_structure_filtration_weight_decomposition M) : normed_smul_metric_space.p_adic_norm_formula (limit_of_frobenius_twists p {s, t, u} z s) ^ 2 ≤
      normed_smul_metric_space.fin_sum_inclusion (z s) (limit_of_frobenius_twists p {s, t, u} z s) + normed_smul_metric_space.fin_sum_inclusion (z t ⊞₂ z u) (limit_of_frobenius_twists p {s, t, u} z s) := by
  have H := limit_satisfies_property p {s, t, u} z
  have e := H.eq
  have h3 := matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.inner_product_monotone_under_evaluation (omega_comap p {s, t, u} z) (matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.ring_hom_agreement_on_vanishing_elements _ (z t ⊞₂ z u)) s
  rw [matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.filtered_ring_structure_witt_verschiebung_filtration, Finset.sum_insert (by simp [hst, transcendence_basis_implies_intermediate_field_generation]), Finset.sum_pair htu] at e
  rw [matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.principal_projection_identity, limit_component_identity] at h3
  rw [← circumcenter_eq_via_one_point p {s, t, u} z s, ← e]
  linarith [triangle_inequality_circumradius_bound p htu (z t) (z u) H.fin, hermitian_trace_form_symmetric (z t ⊞₂ z u) (limit_of_frobenius_twists p {s, t, u} z s),
    limit_component_identity p {s, t, u} z s ▸ matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.sup_norm_upper_bound (omega_comap p {s, t, u} z) s (z s)]
open Classical in
noncomputable def three_way_shifted_sum (x y z : filtration_structure_filtration_weight_decomposition M) : filtration_structure_filtration_weight_decomposition M :=
  limit_of_frobenius_twists p {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty}
    (fun v => if v = (0 : K) then x else if v = (1 : K) then y else z) OnePoint.infty

theorem trilinear_form_symmetry_xy (x y z : filtration_structure_filtration_weight_decomposition M) : normed_smul_metric_space.p_adic_norm_formula (three_way_shifted_sum p x y z) = normed_smul_metric_space.p_adic_norm_formula (three_way_shifted_sum p y x z) := by
  exact teichmuller_eval_continuity.moller_swap_zero_one (by simp) (by simp) (by simp) _
theorem trilinear_form_symmetry_yz (x y z : filtration_structure_filtration_weight_decomposition M) : normed_smul_metric_space.p_adic_norm_formula (three_way_shifted_sum p x y z) = normed_smul_metric_space.p_adic_norm_formula (three_way_shifted_sum p x z y) := by
  exact teichmuller_eval_continuity.moller_swap_zero_inf_one (by simp) (by simp) (by simp) _
end h_proof_section

open entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space in
theorem four_point_trilinear_inequality {K : Type} [Field K] [Infinite K] [CharP K 2] [PerfectRing K 2]
    {M : finite_strict_complete_distance.{0} K} (hM : M.lift_sum_formula = 1) (z : Fin 4 → Fin 4 → filtration_structure_filtration_weight_decomposition M) (hz : ∀ i j, z i j = z j i) :
    normed_smul_metric_space.p_adic_norm_formula (three_way_shifted_sum 2 (z 0 1) (z 0 2) (z 0 3)) ^ 2 + normed_smul_metric_space.p_adic_norm_formula (three_way_shifted_sum 2 (z 1 0) (z 1 2) (z 1 3)) ^ 2 +
      normed_smul_metric_space.p_adic_norm_formula (three_way_shifted_sum 2 (z 2 0) (z 2 1) (z 2 3)) ^ 2 +
      normed_smul_metric_space.p_adic_norm_formula (three_way_shifted_sum 2 (z 3 0) (z 3 1) (z 3 2)) ^ 2 +
      (normed_smul_metric_space.p_adic_norm_formula (z 0 1 ⊞₂ z 2 3) ^ 2 + normed_smul_metric_space.p_adic_norm_formula (z 0 2 ⊞₂ z 1 3) ^ 2 +
        normed_smul_metric_space.p_adic_norm_formula (z 0 3 ⊞₂ z 1 2) ^ 2) -
      2 * (normed_smul_metric_space.p_adic_norm_formula (z 0 1) ^ 2 + normed_smul_metric_space.p_adic_norm_formula (z 0 2) ^ 2 + normed_smul_metric_space.p_adic_norm_formula (z 0 3) ^ 2 +
        normed_smul_metric_space.p_adic_norm_formula (z 1 2) ^ 2 + normed_smul_metric_space.p_adic_norm_formula (z 1 3) ^ 2 + normed_smul_metric_space.p_adic_norm_formula (z 2 3) ^ 2) ≤
    normed_smul_metric_space.p_adic_norm_formula (three_way_shifted_sum 2 (z 0 1 ⊞₂ z 2 3) (z 0 2 ⊞₂ z 1 3) (z 0 3 ⊞₂ z 1 2)) ^ 2 := by
  letI := ZMod.algebra K 2
  classical
  have key := teichmuller_eval_continuity.ternary_operator_quadratic_inequality (K := K) (M := M) (three_way_shifted_sum 2) (fun x y u =>
    ⟨_, by simp, by simp, by simp, rfl⟩) fun j b =>
      if j = OnePoint.infty then (if b = 0 then z 0 3 else z 1 2)
      else if j = ((0 : ZMod 2) : OnePoint (ZMod 2)) then (if b = 0 then z 0 1 else z 2 3)
      else (if b = 0 then z 0 2 else z 1 3)
  have s2 : ∀ g : ZMod 2 → ℝ, ∑ b, g b = g 0 + g 1 := fun g => Fin.sum_univ_two g
  simp only [teichmuller_eval_continuity.one_point_sum_split, s2, zero_add, add_zero,
    show (1 : ZMod 2) + 1 = 0 by decide] at key
  simp [show (1 : ZMod 2) ≠ 0 by decide] at key
  rw [trilinear_form_symmetry_yz 2 (z 0 1) (z 1 3), trilinear_form_symmetry_xy 2 (z 2 3) (z 1 3),
    trilinear_form_symmetry_yz 2 (z 1 3) (z 2 3), trilinear_form_symmetry_xy 2 (z 1 3) (z 0 3),
    trilinear_form_symmetry_xy 2 (z 2 3) (z 0 2), trilinear_form_symmetry_yz 2 (z 0 2) (z 2 3)] at key
  rw [hz 1 0, hz 2 0, hz 2 1, hz 3 0, hz 3 1, hz 3 2]
  linarith
end entropy_decomposition_determinant.measure_minkowski_constructions
