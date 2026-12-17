module

public import Proofs.admissible_valuation_limit

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.adelic_transcendence_setup
open normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
variable {M : finite_strict_complete_distance.{0} K}

theorem norm_eq_of_inequality {X : Type*} [MetricSpace X] [normed_smul_metric_space X] {x y : X} (h : hermitian_norm x ^ 2 + hermitian_norm y ^ 2 ≤ 2 * inner_product_def x y) :
    x = y := by
  have h₁ := dist_sq_formula_geodesic_square_embedding x y
  have h₂ : dist x y ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h₂)

theorem norm_inequality_bound_collinear_betweenness_and_frame_decomposition {X : Type*} [MetricSpace X] [normed_smul_metric_space X] (x y : X) : 2 * inner_product_def x y ≤ hermitian_norm x ^ 2 + hermitian_norm y ^ 2 := by
  have h₁ := dist_sq_formula_geodesic_square_embedding x y
  nlinarith [sq_nonneg (dist x y)]

theorem lagrange_interpolation_evaluation [DecidableEq (OnePoint K)] {a b c : OnePoint K} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {y : OnePoint K → bounded_height_hom_structure M} (hn : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (y a) (y b)) (hz : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (y a) (y b) (y c)) (s : OnePoint K) :
    limit_of_frobenius_twists p {a, b, c} y s = y c := by
  have embed_extended_into_augmented : sieve_parameter_conditions (y a) (y b) (y c) := (hn.step_decomposition_iff _).1 hz
  have hn' : y b ⊞₂ y a = 0 := by rw [add2_comm]; exact hn
  let y₀ : OnePoint K → bounded_height_hom_structure M := fun v => if v = a then 0 else y v
  let α : OnePoint K → ℝ≥0 := fun v => if v = a then 1 else 0
  have hy : ∀ v, y v = y₀ v ⊞₂ α v • y a := fun v => by
    by_cases ratio_le_sum_cross : v = a <;> simp [y₀, α, ratio_le_sum_cross]
  have hk : ∀ v ∈ ({a, b, c} : Finset (OnePoint K)), step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (y a) (y b) (y₀ v) := fun v ratio_le_sum_cross => by
    rw [hn.step_decomposition_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton] at ratio_le_sum_cross
    rcases ratio_le_sum_cross with rfl | rfl | rfl
    · simp [y₀]
    · simpa [y₀, hab.symm, sieve_parameter_conditions] using (zero_mem_congruence_set hn').symm
    · simpa [y₀, hac.symm, sieve_parameter_conditions] using embed_extended_into_augmented
  have hsum : ∑ v ∈ ({a, b, c} : Finset (OnePoint K)), α v = 1 := by simp [α]
  have hsub : limit_of_frobenius_twists p {a, b, c} y₀ s = limit_of_frobenius_twists p {b, c} y₀ s :=
    extend_finset_zero p y₀ s (Finset.subset_insert _ _) fun v ratio_le_sum_cross hv' => by
      rcases Finset.mem_insert.1 ratio_le_sum_cross with rfl | ratio_le_sum_cross
      · simp [y₀]
      · exact absurd ratio_le_sum_cross hv'
  rw [congr_valuation_probabilistic_independence_bounds p _ y _ s fun v _ => hy v, shift_linearity_of_construction p _ y₀ s hn hk α, hsum, one_smul, hsub,
    agg_pair_eq_binary_op p y₀ s hbc]
  simp only [y₀, hab.symm, hac.symm, ite_false]
  rw [add2_comm (y b)]
  exact sieve_parameter_conditions.map_gl_mul_inv hn' embed_extended_into_augmented.symm

theorem lagrange_decomposition_existence [DecidableEq (OnePoint K)] {a b c : OnePoint K} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (x y z : bounded_height_hom_structure M) : ∃ l : OnePoint K → bounded_height_hom_structure M, l a = x ∧ l b = y ∧ l c = z ∧ ∀ ξ : linear_recurrence_and_polynomial_bounds p M,
      martingale_type_via_monotone_linear_growth.filtered_ring_structure_witt_verschiebung_filtration {a, b, c} l ξ = martingale_type_via_monotone_linear_growth.congruence_bound a x ξ + martingale_type_via_monotone_linear_growth.congruence_bound b y ξ + martingale_type_via_monotone_linear_growth.congruence_bound c z ξ - ξ.bound_sum_involving_T6 := by
  let l : OnePoint K → bounded_height_hom_structure M := fun v => if v = a then x else if v = b then y else z
  have la : l a = x := by simp [l]
  have lb : l b = y := by simp [l, hab.symm]
  have lc : l c = z := by simp [l, hac.symm, hbc.symm]
  refine ⟨l, la, lb, lc, fun ξ => ?_⟩
  rw [martingale_type_via_monotone_linear_growth.filtered_ring_structure_witt_verschiebung_filtration, Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc, la, lb, lc, add_assoc]

theorem lagrange_norm_inequality {a b c : OnePoint K} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) {n n' z : bounded_height_hom_structure M}
    (hn : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair n n') (hz : sieve_parameter_conditions n n' z) {ξ : linear_recurrence_and_polynomial_bounds p M} (hξ : ξ.martingale_integrable) :
    martingale_type_via_monotone_linear_growth.congruence_bound a n ξ + martingale_type_via_monotone_linear_growth.congruence_bound b n' ξ + martingale_type_via_monotone_linear_growth.congruence_bound c z ξ - ξ.bound_sum_involving_T6 ≤ inner_product_def ξ (martingale_type_via_monotone_linear_growth.const_nat_is_pred _ z) := by
  classical
  obtain ⟨l, la, lb, lc, hl⟩ := lagrange_decomposition_existence (p := p) hab hac hbc n n' z
  have hh : omega_comap p {a, b, c} l = martingale_type_via_monotone_linear_growth.const_nat_is_pred _ z := martingale_type_via_monotone_linear_growth.map_injective_martingale_evaluation_projection_properties _ _ fun s => by
    rw [eval_at_point_probabilistic_independence_bounds, martingale_type_via_monotone_linear_growth.eval_of_lift, lagrange_interpolation_evaluation hab hac hbc (by rwa [la, lb]) (by rwa [la, lb, lc, hn.step_decomposition_iff]), lc]
  have h := (satisfies_admissibility p {a, b, c} l).le ξ hξ
  rwa [hh, hl] at h

theorem triangle_inequality_distance_collinear_betweenness_and_frame_decomposition (u : bounded_height_hom_structure M) : (martingale_type_via_monotone_linear_growth.const_nat_is_pred (chain_threshold_structure.iterated_frobenius K p) u).martingale_integrable := by simp [martingale_type_via_monotone_linear_growth.martingale_integrable, martingale_type_via_monotone_linear_growth.lift_vanishing_invariant]

theorem three_point_distance_bound {a b c : OnePoint K} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (x y z u : bounded_height_hom_structure M) {ξ : linear_recurrence_and_polynomial_bounds p M}
    (hξ : ξ.martingale_integrable) : martingale_type_via_monotone_linear_growth.congruence_bound a x ξ + martingale_type_via_monotone_linear_growth.congruence_bound b y ξ + martingale_type_via_monotone_linear_growth.congruence_bound c z ξ - ξ.bound_sum_involving_T6 + (inner_product_def x u + inner_product_def y u + inner_product_def z u) ≤
      martingale_type_via_monotone_linear_growth.congruence_bound a x (ξ ⊞₂ martingale_type_via_monotone_linear_growth.const_nat_is_pred _ u) + martingale_type_via_monotone_linear_growth.congruence_bound b y (ξ ⊞₂ martingale_type_via_monotone_linear_growth.const_nat_is_pred _ u) + martingale_type_via_monotone_linear_growth.congruence_bound c z (ξ ⊞₂ martingale_type_via_monotone_linear_growth.const_nat_is_pred _ u) -
        martingale_type_via_monotone_linear_growth.bound_sum_involving_T6 (ξ ⊞₂ martingale_type_via_monotone_linear_growth.const_nat_is_pred _ u) := by
  classical
  obtain ⟨l, -, -, -, hl⟩ := lagrange_decomposition_existence (p := p) hab hac hbc x y z
  have h := martingale_type_via_monotone_linear_growth.finite_height_sup_additivity_prop {a, b, c} l hξ (triangle_inequality_distance_collinear_betweenness_and_frame_decomposition u)
  simpa only [hl, martingale_type_via_monotone_linear_growth.lipschitz_extension_on_trivial_submodule, martingale_type_via_monotone_linear_growth.bound_sum_involving_T6, martingale_type_via_monotone_linear_growth.lift_vanishing_invariant, ENNReal.toReal_zero, sub_zero] using h

theorem two_point_distance_upper_bound {a b : OnePoint K} (hab : a ≠ b) {n n' : bounded_height_hom_structure M} (hn : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair n n') {ξ : linear_recurrence_and_polynomial_bounds p M}
    (hξ : ξ.martingale_integrable) : martingale_type_via_monotone_linear_growth.congruence_bound a n ξ + martingale_type_via_monotone_linear_growth.congruence_bound b n' ξ ≤ ξ.bound_sum_involving_T6 := by
  have h := triangle_inequality_bound_probabilistic_independence_bounds p hab n n' hξ
  rw [show n ⊞₂ n' = 0 from hn, ← normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_2 (0 : bounded_height_hom_structure M), martingale_type_via_monotone_linear_growth.lift_commutes_with_smul, normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_2, inner_zero_left_normed_cone_structure_2] at h
  linarith

theorem distance_cauchy_schwarz_bound (s : OnePoint K) (z : bounded_height_hom_structure M) (ξ : linear_recurrence_and_polynomial_bounds p M) : 2 * martingale_type_via_monotone_linear_growth.congruence_bound s z ξ ≤ hermitian_norm z ^ 2 + hermitian_norm ξ ^ 2 := by
  have h₁ := martingale_type_via_monotone_linear_growth.evaluation_upper_bound_via_lattice_projection ξ s z
  have h₂ := norm_inequality_bound_collinear_betweenness_and_frame_decomposition z (ξ.ef s)
  rw [martingale_type_via_monotone_linear_growth.evaluation_preserves_invariant_martingale_evaluation_projection_properties_3] at h₂
  linarith

theorem distance_equality_implies_projection {s : OnePoint K} {z : bounded_height_hom_structure M} {ξ : linear_recurrence_and_polynomial_bounds p M} (h : hermitian_norm z ^ 2 + hermitian_norm ξ ^ 2 ≤ 2 * martingale_type_via_monotone_linear_growth.congruence_bound s z ξ) :
    ξ.ef s = z := by
  have h₁ := martingale_type_via_monotone_linear_growth.evaluation_upper_bound_via_lattice_projection ξ s z
  exact (norm_eq_of_inequality (by rw [martingale_type_via_monotone_linear_growth.evaluation_preserves_invariant_martingale_evaluation_projection_properties_3]; linarith)).symm

structure Frame (η : linear_recurrence_and_polynomial_bounds p M) (a b c : OnePoint K) (n n' y : bounded_height_hom_structure M) : Prop where
  a_anticommutes_with_b : a ≠ b
  ac : a ≠ c
  span_2 : b ≠ c
  H_dominates_image : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair n n'
  fin : η.martingale_integrable
  dg : η.bound_sum_involving_T6 ≤ martingale_type_via_monotone_linear_growth.congruence_bound a n η + martingale_type_via_monotone_linear_growth.congruence_bound b n' η
  full : hermitian_norm y ^ 2 + hermitian_norm η ^ 2 ≤ 2 * martingale_type_via_monotone_linear_growth.congruence_bound c y η

namespace Frame
variable {η : linear_recurrence_and_polynomial_bounds p M} {a b c : OnePoint K} {n n' y z : bounded_height_hom_structure M}

theorem distance_approximation (h : Frame η a b c n n' y) (hz : sieve_parameter_conditions n n' z) {ε : ℝ≥0} (hε : 0 < ε) :
    inner_product_def y z ≤ inner_product_def η (martingale_type_via_monotone_linear_growth.const_nat_is_pred _ z) + ε * hermitian_norm z ^ 2 / 2 := by
  have h₁ := lagrange_norm_inequality h.a_anticommutes_with_b h.ac h.span_2 h.H_dominates_image (hz.smul ε) h.fin
  rw [martingale_type_via_monotone_linear_growth.lift_commutes_with_smul, bregman_smul_right] at h₁
  have h₂ := martingale_type_via_monotone_linear_growth.difference_bound_sqrt η c y (ε • z)
  have h₃ := dist_sq_formula_geodesic_square_embedding y (ε • z)
  rw [bregman_smul_right, gauss_valuation_smul] at h₃
  have h₄ : hermitian_norm y = hermitian_norm η := by rw [← distance_equality_implies_projection h.full, martingale_type_via_monotone_linear_growth.evaluation_preserves_invariant_martingale_evaluation_projection_properties_3]
  have h₅ := sq_nonneg (dist y (ε • z) - hermitian_norm η)
  have hε' : (0 : ℝ) < ε := hε
  have h₆ : ε * inner_product_def y z ≤ ε * (inner_product_def η (martingale_type_via_monotone_linear_growth.const_nat_is_pred _ z) + ε * hermitian_norm z ^ 2 / 2) := by
    have h₇ := h.full
    rw [h₄] at h₃ h₇
    nlinarith [h.dg]
  exact le_of_mul_le_mul_left h₆ hε'

theorem distance_equality (h : Frame η a b c n n' y) (hz : sieve_parameter_conditions n n' z) : inner_product_def η (martingale_type_via_monotone_linear_growth.const_nat_is_pred _ z) = inner_product_def y z := by
  refine le_antisymm ?_ (le_of_forall_pos_le_add fun δ hδ => ?_)
  · simpa only [martingale_type_via_monotone_linear_growth.eval_of_lift, distance_equality_implies_projection h.full] using martingale_type_via_monotone_linear_growth.inner_product_monotone_under_evaluation η (martingale_type_via_monotone_linear_growth.const_nat_is_pred _ z) c
  · have hpos : 0 < δ / (hermitian_norm z ^ 2 + 1) := by positivity
    have h₁ : inner_product_def y z ≤ inner_product_def η (martingale_type_via_monotone_linear_growth.const_nat_is_pred _ z) + δ / (hermitian_norm z ^ 2 + 1) * hermitian_norm z ^ 2 / 2 :=
      h.distance_approximation hz (ε := ⟨_, hpos.le⟩) hpos
    have h₂ : δ / (hermitian_norm z ^ 2 + 1) * hermitian_norm z ^ 2 ≤ δ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    linarith

theorem frame_evaluation_at_Z (h : Frame η a b c n n' y) (hz : sieve_parameter_conditions n n' z) :
    martingale_type_via_monotone_linear_growth.congruence_bound a z η = martingale_type_via_monotone_linear_growth.congruence_bound a n η + inner_product_def y (z ⊞₂ n') := by
  have hn' : n' ⊞₂ n = 0 := by rw [add2_comm]; exact h.H_dominates_image
  have hk : sieve_parameter_conditions n n' (z ⊞₂ n') := hz.box h.H_dominates_image (zero_mem_congruence_set hn').symm
  have h₁ := martingale_type_via_monotone_linear_growth.additive_inequality η a n (z ⊞₂ n')
  rw [add2_comm n, sieve_parameter_conditions.map_gl_mul_inv hn' hz.symm, dist_symm_normed_cone_structure, h.distance_equality hk] at h₁
  have h₂ := triangle_inequality_bound_probabilistic_independence_bounds p h.a_anticommutes_with_b z n' h.fin
  rw [h.distance_equality hk] at h₂
  linarith [h.dg]
end Frame

end entropy_decomposition_determinant.probabilistic_independence_bounds.adelic_transcendence_setup
