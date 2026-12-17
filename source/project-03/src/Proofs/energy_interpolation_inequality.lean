module

public import Proofs.fiber_parallel_measure
public import Proofs.degree_norm_inequality
public import Proofs.admissible_group_action
import Proofs.onepoint_zmod_evaluation
import Proofs.projective_line_three_points

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace entropy_decomposition_determinant.measure_minkowski_constructions

section h_proof_section
open entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space
variable {K : Type} [Field K] [Infinite K] {M : finite_strict_complete_distance.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

theorem energy_inequality_with_auxiliary (hM : M.top_val = 1) (N N' : Finset (OnePoint K)) (hd : Disjoint N N') (h3 : 3 ≤ N'.card)
    (a r q : OnePoint K → weight_support_and_adic_conditions M) (h0 : ∀ v, (a v).step_mean = 0 ∧ (r v).step_mean = 0 ∧ (q v).step_mean = 0) (ξ : ℝ≥0)
    (hξ : (N'.card : ℝ) - 2 ≤ ξ) (s : OnePoint K) :
    ∑ v ∈ N, (normed_smul_metric_space.norm_from_origin (limit_of_frobenius_twists p N' q s) ^ 2 / ξ - dist (a v) (ξ⁻¹ • limit_of_frobenius_twists p N' q v) * normed_smul_metric_space.norm_from_origin (limit_of_frobenius_twists p N' q s) +
        ∑ t ∈ N', normed_smul_metric_space.inner_product_form (q t) (r v)) -
      normed_smul_metric_space.norm_from_origin (limit_of_frobenius_twists p N' q s) * (∑ t ∈ N', normed_smul_metric_space.norm_from_origin (q t) - normed_smul_metric_space.norm_from_origin (limit_of_frobenius_twists p N' q s)) ≤
    normed_smul_metric_space.inner_product_form (limit_of_frobenius_twists p N (fun v => a v ⊞₂ r v) s) (limit_of_frobenius_twists p N' q s) := by
  have hg := satisfies_admissibility p N' q
  have hh := satisfies_admissibility p N fun v => a v ⊞₂ r v
  have h_g3_fixed : (3 : ℝ) ≤ N'.card := by exact_mod_cast h3
  have xi_ne_zero : ξ ≠ 0 := by rintro rfl; simp at hξ; linarith
  have h₁ := hh.le _ hg.fin
  have h₂ := matrix_step_filtration_foundations.transcendental_extension_transcendental_valuation_approximation_2.inner_product_monotone_under_evaluation (limit_under_at_top_construction p N' q) (limit_under_at_top_construction p N fun v => a v ⊞₂ r v) s
  rw [eval_at_point_probabilistic_independence_bounds, eval_at_point_probabilistic_independence_bounds] at h₂
  have comm : ∀ {X : Type} [MetricSpace X] [normed_smul_metric_space X] (x y : X), normed_smul_metric_space.inner_product_form x y = normed_smul_metric_space.inner_product_form y x := fun x y => by
    unfold normed_smul_metric_space.inner_product_form; rw [dist_comm]; ring
  have self : ∀ x : linear_recurrence_and_polynomial_bounds p M, normed_smul_metric_space.inner_product_form x x = normed_smul_metric_space.norm_from_origin x ^ 2 := fun x => by unfold normed_smul_metric_space.inner_product_form; simp
  rw [← invariant_under_point]
  have main_theorem_assembly_3 : (limit_under_at_top_construction p N' q).sup_value ≤ normed_smul_metric_space.norm_from_origin (limit_under_at_top_construction p N' q) * (∑ t ∈ N', normed_smul_metric_space.norm_from_origin (q t) - normed_smul_metric_space.norm_from_origin (limit_under_at_top_construction p N' q)) := by
    have e := hg.eq
    have : ∑ t ∈ N', matrix_step_filtration_foundations.transcendental_extension_transcendental_valuation_approximation_2.congruence_bound t (q t) (limit_under_at_top_construction p N' q) ≤ ∑ t ∈ N', normed_smul_metric_space.norm_from_origin (limit_under_at_top_construction p N' q) * normed_smul_metric_space.norm_from_origin (q t) :=
      Finset.sum_le_sum fun t _ => by
        have := matrix_step_filtration_foundations.transcendental_extension_transcendental_valuation_approximation_2.difference_bound_sqrt (limit_under_at_top_construction p N' q) t (q t) 0
        rw [matrix_step_filtration_foundations.transcendental_extension_transcendental_valuation_approximation_2.zero_element_evaluation_continuity_lipschitz] at this
        unfold normed_smul_metric_space.norm_from_origin at *
        linarith
    unfold matrix_step_filtration_foundations.transcendental_extension_transcendental_valuation_approximation_2.filtered_ring_structure_witt_verschiebung_filtration at e
    rw [← Finset.mul_sum] at this
    nlinarith
  have boolean_component_weight : ∀ v ∈ N, normed_smul_metric_space.norm_from_origin (limit_under_at_top_construction p N' q) ^ 2 / ξ - dist (a v) (ξ⁻¹ • limit_of_frobenius_twists p N' q v) * normed_smul_metric_space.norm_from_origin (limit_under_at_top_construction p N' q) +
      ∑ t ∈ N', normed_smul_metric_space.inner_product_form (q t) (r v) ≤ matrix_step_filtration_foundations.transcendental_extension_transcendental_valuation_approximation_2.congruence_bound v (a v ⊞₂ r v) (limit_under_at_top_construction p N' q) := fun v boolean_component_weight => by
    have c₁ := ratio_bound_for_exterior_point p N' q (by omega) (Finset.disjoint_left.1 hd boolean_component_weight) ξ hξ xi_ne_zero (limit_under_at_top_construction p N' q)
    have c₂ := matrix_step_filtration_foundations.transcendental_extension_transcendental_valuation_approximation_2.difference_bound_sqrt (limit_under_at_top_construction p N' q) v (ξ⁻¹ • limit_of_frobenius_twists p N' q v) (a v)
    have c₃ := matrix_step_filtration_foundations.transcendental_extension_transcendental_valuation_approximation_2.additive_inequality (limit_under_at_top_construction p N' q) v (a v) (r v)
    have c₄ := hg.le (matrix_step_filtration_foundations.transcendental_extension_transcendental_valuation_approximation_2.card_le_pow_self _ (r v)) (by unfold matrix_step_filtration_foundations.transcendental_extension_transcendental_valuation_approximation_2.martingale_integrable; rw [matrix_step_filtration_foundations.transcendental_extension_transcendental_valuation_approximation_2.lift_vanishing_invariant]; simp)
    rw [matrix_step_filtration_foundations.transcendental_extension_transcendental_valuation_approximation_2.quadratic_form_eval_on_basis] at c₄
    rw [self] at c₁
    rw [dist_comm] at c₂
    linarith
  have hs := Finset.sum_le_sum boolean_component_weight
  unfold matrix_step_filtration_foundations.transcendental_extension_transcendental_valuation_approximation_2.filtered_ring_structure_witt_verschiebung_filtration at h₁
  rw [comm (limit_of_frobenius_twists p N _ s)]
  linarith

open Classical in
theorem lagrange_norm_inequality (hM : M.top_val = 1) (s t u : OnePoint K) (hst : s ≠ t) (transcendence_basis_implies_intermediate_field_generation : s ≠ u) (htu : t ≠ u)
    (z : OnePoint K → weight_support_and_adic_conditions M) : normed_smul_metric_space.norm_from_origin (limit_of_frobenius_twists p {s, t, u} z s) ^ 2 ≤
      normed_smul_metric_space.inner_product_form (z s) (limit_of_frobenius_twists p {s, t, u} z s) + normed_smul_metric_space.inner_product_form (z t ⊞₂ z u) (limit_of_frobenius_twists p {s, t, u} z s) := by
  have hh := satisfies_admissibility p {s, t, u} z
  have e := hh.eq
  unfold matrix_step_filtration_foundations.transcendental_extension_transcendental_valuation_approximation_2.filtered_ring_structure_witt_verschiebung_filtration at e
  rw [Finset.sum_insert (by simp [hst, transcendence_basis_implies_intermediate_field_generation]), Finset.sum_pair htu] at e
  have h₁ := matrix_step_filtration_foundations.transcendental_extension_transcendental_valuation_approximation_2.evaluation_upper_bound_via_lattice_projection (limit_under_at_top_construction p {s, t, u} z) s (z s)
  have h₂ := triangle_inequality_bound_probabilistic_independence_bounds p htu (z t) (z u) hh.fin
  have h₃ := matrix_step_filtration_foundations.transcendental_extension_transcendental_valuation_approximation_2.inner_product_monotone_under_evaluation (limit_under_at_top_construction p {s, t, u} z) (matrix_step_filtration_foundations.transcendental_extension_transcendental_valuation_approximation_2.card_le_pow_self _ (z t ⊞₂ z u)) s
  rw [matrix_step_filtration_foundations.transcendental_extension_transcendental_valuation_approximation_2.eval_of_lift, eval_at_point_probabilistic_independence_bounds] at h₃
  rw [eval_at_point_probabilistic_independence_bounds] at h₁
  have comm : normed_smul_metric_space.inner_product_form (limit_of_frobenius_twists p {s, t, u} z s) (z t ⊞₂ z u) = normed_smul_metric_space.inner_product_form (z t ⊞₂ z u) (limit_of_frobenius_twists p {s, t, u} z s) := by
    unfold normed_smul_metric_space.inner_product_form; rw [dist_comm]; ring
  rw [← invariant_under_point]
  linarith

open Classical in
noncomputable def triangular_map (x y z : weight_support_and_adic_conditions M) : weight_support_and_adic_conditions M :=
  limit_of_frobenius_twists p {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty}
    (fun v => if v = (0 : K) then x else if v = (1 : K) then y else z) OnePoint.infty

theorem interpolation_symmetry_xy (x y z : weight_support_and_adic_conditions M) : normed_smul_metric_space.norm_from_origin (triangular_map p x y z) = normed_smul_metric_space.norm_from_origin (triangular_map p y x z) :=
  teichmuller_eval_continuity.swap_zero_one_equality (by simp) (by simp) (by simp) _
theorem interpolation_symmetry_yz (x y z : weight_support_and_adic_conditions M) : normed_smul_metric_space.norm_from_origin (triangular_map p x y z) = normed_smul_metric_space.norm_from_origin (triangular_map p x z y) :=
  teichmuller_eval_continuity.cyclic_permutation_equality (by simp) (by simp) (by simp) _
end h_proof_section

open entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space in
theorem quadratic_form_inequality_char2 {K : Type} [Field K] [Infinite K] [CharP K 2] [PerfectRing K 2] {M : finite_strict_complete_distance.{0} K} (hM : M.top_val = 1)
    (z : Fin 4 → Fin 4 → weight_support_and_adic_conditions M) (hz : ∀ i j, z i j = z j i) :
    normed_smul_metric_space.norm_from_origin (triangular_map 2 (z 0 1) (z 0 2) (z 0 3)) ^ 2 + normed_smul_metric_space.norm_from_origin (triangular_map 2 (z 1 0) (z 1 2) (z 1 3)) ^ 2 +
      normed_smul_metric_space.norm_from_origin (triangular_map 2 (z 2 0) (z 2 1) (z 2 3)) ^ 2 + normed_smul_metric_space.norm_from_origin (triangular_map 2 (z 3 0) (z 3 1) (z 3 2)) ^ 2 +
      (normed_smul_metric_space.norm_from_origin (z 0 1 ⊞₂ z 2 3) ^ 2 + normed_smul_metric_space.norm_from_origin (z 0 2 ⊞₂ z 1 3) ^ 2 + normed_smul_metric_space.norm_from_origin (z 0 3 ⊞₂ z 1 2) ^ 2) -
      2 * (normed_smul_metric_space.norm_from_origin (z 0 1) ^ 2 + normed_smul_metric_space.norm_from_origin (z 0 2) ^ 2 + normed_smul_metric_space.norm_from_origin (z 0 3) ^ 2 + normed_smul_metric_space.norm_from_origin (z 1 2) ^ 2 +
        normed_smul_metric_space.norm_from_origin (z 1 3) ^ 2 + normed_smul_metric_space.norm_from_origin (z 2 3) ^ 2) ≤
    normed_smul_metric_space.norm_from_origin (triangular_map 2 (z 0 1 ⊞₂ z 2 3) (z 0 2 ⊞₂ z 1 3) (z 0 3 ⊞₂ z 1 2)) ^ 2 := by
  let _ : Algebra (ZMod 2) K := ZMod.algebra K 2
  let ℓ : OnePoint (ZMod 2) → ZMod 2 → weight_support_and_adic_conditions M := fun j a => j.elim (if a = 0 then z 0 3 else z 1 2) fun s =>
    if s = 0 then (if a = 0 then z 0 1 else z 2 3) else if a = 0 then z 0 2 else z 1 3
  have count := teichmuller_eval_continuity.main_sum_of_squares_inequality (triangular_map 2) (fun x y u => ⟨_, by simp, by simp, by simp, rfl⟩) ℓ
  have sum : ∀ g : ZMod 2 → ℝ, ∑ a, g a = g 0 + g 1 := Fin.sum_univ_two
  have two : (1 + 1 : ZMod 2) = 0 := rfl
  simp only [teichmuller_eval_continuity.sum_split_onepoint_zmod, sum, ℓ, OnePoint.elim_infty, OnePoint.elim_some, two, add_zero, zero_add, one_ne_zero,
    ↓reduceIte] at count
  rw [hz 1 0, hz 2 0, hz 2 1, hz 3 0, hz 3 1, hz 3 2, interpolation_symmetry_yz 2 (z 0 1) (z 1 2), interpolation_symmetry_yz 2 (z 0 2),
    interpolation_symmetry_xy 2 (z 0 2) (z 2 3), interpolation_symmetry_xy 2 (z 0 3), interpolation_symmetry_yz 2 (z 1 3), interpolation_symmetry_xy 2 (z 1 3)]
  linarith

end entropy_decomposition_determinant.measure_minkowski_constructions
