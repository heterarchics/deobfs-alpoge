module

public import Proofs.separated_equal_norm

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.combined_element_construction
open normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations
variable {K : Type} [Field K] [Infinite K] {M : finite_strict_complete_distance.{0} K} {p : ℕ} [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable {N : Finset (OnePoint K)} {x y z₀ : OnePoint K → weight_support_and_adic_conditions M} {d m : ℝ} {φ w η : linear_recurrence_and_polynomial_bounds p M}

theorem pairing_bound_from_distance_and_norm {s : OnePoint K} {z z' : weight_support_and_adic_conditions M} {ξ : linear_recurrence_and_polynomial_bounds p M}
    (h : dist z z' ^ 2 + norm_from_origin ξ ^ 2 ≤ 2 * (transcendental_extension_transcendental_valuation_approximation_2.congruence_bound s z' ξ - transcendental_extension_transcendental_valuation_approximation_2.congruence_bound s z ξ)) (η : linear_recurrence_and_polynomial_bounds p M) :
    inner_product_form ξ η ≤ transcendental_extension_transcendental_valuation_approximation_2.congruence_bound s z' η - transcendental_extension_transcendental_valuation_approximation_2.congruence_bound s z η := by
  simpa [Real.sqrt_eq_zero_of_nonpos (sub_nonpos.2 h)] using transcendental_extension_transcendental_valuation_approximation_2.eval_triangle_inequality_martingale_evaluation_projection_properties ξ η s z z'

theorem degree_nonpositive_at_zero_norm_combined_element_construction_2 (h₀ : norm_from_origin (limit_under_at_top_construction p N z₀) = 0) (hη : η.martingale_integrable) : transcendental_extension_transcendental_valuation_approximation_2.filtered_ring_structure_witt_verschiebung_filtration N z₀ η ≤ 0 := by
  simpa [norm_eq_zero_iff_normed_cone_structure.1 h₀] using (satisfies_admissibility p N z₀).le η hη

theorem degree_as_sum_over_places_combined_element_construction_2 (N : Finset (OnePoint K)) (x y : OnePoint K → weight_support_and_adic_conditions M) (η : linear_recurrence_and_polynomial_bounds p M) :
    transcendental_extension_transcendental_valuation_approximation_2.filtered_ring_structure_witt_verschiebung_filtration N x η - transcendental_extension_transcendental_valuation_approximation_2.filtered_ring_structure_witt_verschiebung_filtration N y η = ∑ v ∈ N, (transcendental_extension_transcendental_valuation_approximation_2.congruence_bound v (x v) η - transcendental_extension_transcendental_valuation_approximation_2.congruence_bound v (y v) η) := by
  rw [Finset.sum_sub_distrib, transcendental_extension_transcendental_valuation_approximation_2.filtered_ring_structure_witt_verschiebung_filtration, transcendental_extension_transcendental_valuation_approximation_2.filtered_ring_structure_witt_verschiebung_filtration]
  ring

theorem local_height_lower_bound_combined_element_construction (hw : dual_vector_structure N y m w) {v} (boolean_component_weight : v ∈ N) (z : weight_support_and_adic_conditions M) :
    m ^ 2 - dist (y v) z * m ≤ transcendental_extension_transcendental_valuation_approximation_2.congruence_bound v z w := by
  have := transcendental_extension_transcendental_valuation_approximation_2.difference_bound_sqrt w v (y v) z
  rw [hw.con v boolean_component_weight, hw.norm] at this
  linarith
theorem scaling_inequality_for_local_height (hw : dual_vector_structure N y m w) {v} (boolean_component_weight : v ∈ N) (hn : norm_from_origin (y v) = m) {θ : ℝ≥0} (hθ : θ ≤ 1)
    (η : linear_recurrence_and_polynomial_bounds p M) : θ * inner_product_form w η ≤ transcendental_extension_transcendental_valuation_approximation_2.congruence_bound v (θ • y v) η := by
  have h_theta_4 : (θ : ℝ) ≤ 1 := hθ
  have hd : dist (y v) (θ • y v) = (1 - θ) * m := by
    have := dist_smul_eq 1 θ (y v)
    rwa [one_smul, NNReal.coe_one, abs_of_nonneg (by linarith), ← norm_from_origin, hn] at this
  have h₁ := mul_le_mul_of_nonneg_left (hd ▸ local_height_lower_bound_combined_element_construction hw boolean_component_weight (θ • y v)) θ.coe_nonneg
  have h₂ := pairing_bound_from_distance_and_norm (s := v) (z := 0) (z' := θ • y v) (ξ := θ • w) (by
    rw [dist_comm, ← norm_from_origin, norm_smul_normed_cone_structure, norm_smul_normed_cone_structure, hn, hw.norm, transcendental_extension_transcendental_valuation_approximation_2.zero_element_evaluation_continuity_lipschitz, transcendental_extension_transcendental_valuation_approximation_2.eval_smul_martingale_evaluation_projection_properties]
    nlinarith) η
  rwa [bregman_smul_left, transcendental_extension_transcendental_valuation_approximation_2.zero_element_evaluation_continuity_lipschitz, sub_zero] at h₂

structure balanced_configuration (N : Finset (OnePoint K)) (z₀ x : OnePoint K → weight_support_and_adic_conditions M) (d : ℝ) (φ : linear_recurrence_and_polynomial_bounds p M) : Prop where
  semiabelian_iff_covered_by_twist : norm_from_origin (limit_under_at_top_construction p N z₀) = 0
  tail_span : ∀ v ∈ N, dist (z₀ v) (x v) = d
  fin : φ.martingale_integrable
  norm : norm_from_origin φ = d
  deg : transcendental_extension_transcendental_valuation_approximation_2.filtered_ring_structure_witt_verschiebung_filtration N z₀ φ = 0
  slope : ∀ v ∈ N, transcendental_extension_transcendental_valuation_approximation_2.congruence_bound v (x v) φ - transcendental_extension_transcendental_valuation_approximation_2.congruence_bound v (z₀ v) φ = d ^ 2

theorem existence_of_balanced_configuration (hN : 0 < N.card) (h₀ : norm_from_origin (limit_under_at_top_construction p N z₀) = 0) (hd : ∀ v ∈ N, dist (z₀ v) (x v) = d)
    (hS : norm_from_origin (limit_under_at_top_construction p N x) = N.card * d) : ∃ φ : linear_recurrence_and_polynomial_bounds p M, balanced_configuration N z₀ x d φ := by
  have hk : (N.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have H := satisfies_admissibility p N x
  set φ := (N.card : ℝ≥0)⁻¹ • limit_under_at_top_construction p N x with hφ
  have fin : φ.martingale_integrable := H.fin.smul _
  have norm : norm_from_origin φ = d := by
    rw [hφ, norm_smul_normed_cone_structure, hS]
    push_cast
    field_simp
  have top : transcendental_extension_transcendental_valuation_approximation_2.filtered_ring_structure_witt_verschiebung_filtration N x φ = N.card * d ^ 2 := by
    rw [hφ, transcendental_extension_transcendental_valuation_approximation_2.quadratic_form_homogeneity, H.eq, hS]
    push_cast
    field_simp
  have le : ∀ v ∈ N, transcendental_extension_transcendental_valuation_approximation_2.congruence_bound v (x v) φ - transcendental_extension_transcendental_valuation_approximation_2.congruence_bound v (z₀ v) φ ≤ d ^ 2 := fun v boolean_component_weight => by
    simpa only [dist_comm (x v), hd v boolean_component_weight, norm, ← pow_two] using transcendental_extension_transcendental_valuation_approximation_2.difference_bound_sqrt φ v (x v) (z₀ v)
  have sum := Finset.sum_le_sum le
  have low := degree_nonpositive_at_zero_norm_combined_element_construction_2 h₀ fin
  have diff := degree_as_sum_over_places_combined_element_construction_2 N x z₀ φ
  have const : ∑ _v ∈ N, d ^ 2 = N.card * d ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
  exact ⟨φ, h₀, hd, fin, norm, by linarith, (Finset.sum_eq_sum_iff_of_le le).1 (by linarith)⟩

namespace balanced_configuration
variable (h : balanced_configuration N z₀ x d φ)
include h

theorem upper_set {v} (boolean_component_weight : v ∈ N) (η : linear_recurrence_and_polynomial_bounds p M) : inner_product_form φ η ≤ transcendental_extension_transcendental_valuation_approximation_2.congruence_bound v (x v) η - transcendental_extension_transcendental_valuation_approximation_2.congruence_bound v (z₀ v) η :=
  pairing_bound_from_distance_and_norm (by rw [h.tail_span v boolean_component_weight, h.norm, h.slope v boolean_component_weight, two_mul]) η

theorem interpolation_in_balanced_config {θ : ℝ≥0} (hθ : θ ≤ 1) : limit_under_at_top_construction p N (fun v => mem_range_iff_scalar_condition (z₀ v) (x v) θ) = (N.card * θ) • φ := by
  have mem : (θ : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨θ.2, hθ⟩
  have H := satisfies_admissibility p N fun v => mem_range_iff_scalar_condition (z₀ v) (x v) θ
  have norm := H.tree_dist_le_step_dist (satisfies_admissibility p N z₀)
  rw [norm_eq_zero_iff_normed_cone_structure.1 h.semiabelian_iff_covered_by_twist, ← norm_from_origin, Finset.sum_congr rfl (g := fun _ => θ * d) fun v boolean_component_weight => by
    rw [dist_comm, geodesic_dist_from_start _ _ mem, h.tail_span v boolean_component_weight], Finset.sum_const, nsmul_eq_mul] at norm
  have deg := degree_as_sum_over_places_combined_element_construction_2 N (fun v => mem_range_iff_scalar_condition (z₀ v) (x v) θ) z₀ φ
  have sum_val_inf := Finset.sum_le_sum (s := N) (f := fun _ => θ * d ^ 2)
    (g := fun v => transcendental_extension_transcendental_valuation_approximation_2.congruence_bound v (mem_range_iff_scalar_condition (z₀ v) (x v) θ) φ - transcendental_extension_transcendental_valuation_approximation_2.congruence_bound v (z₀ v) φ) fun v boolean_component_weight => by
      have := transcendental_extension_transcendental_valuation_approximation_2.is_matrix_step_filtration_foundations φ v (z₀ v) (x v) θ mem
      rw [← h.slope v boolean_component_weight]
      linarith
  rw [← deg, h.deg, sub_zero, Finset.sum_const, nsmul_eq_mul] at sum_val_inf
  refine (H.coatom_maximality (h.fin.smul _) ?_).symm
  rw [transcendental_extension_transcendental_valuation_approximation_2.quadratic_form_homogeneity, norm_smul_normed_cone_structure, h.norm]
  push_cast
  have h₁ := mul_le_mul_of_nonneg_left sum_val_inf (show 0 ≤ (N.card : ℝ) * θ by positivity)
  have h₂ := pow_le_pow_left₀ (norm_nonneg_normed_cone_structure_2 _) norm 2
  nlinarith

theorem scaled_distance_bound_with_theta (hN : 0 < N.card) (hw : dual_vector_structure N y m w) {α r : ℝ} (hα : 0 < α) (hk : N.card * α = N.card - 2)
    (hy : ∀ v ∈ N, dist (y v) (z₀ v) = α * m) (hr : ∀ v ∈ N, dist (y v) (x v) ^ 2 = r) {θ : ℝ≥0}
    (h0 : 0 < θ) (hθ : θ ≤ 1) : α ^ 2 * m ^ 2 + d ^ 2 - r ≤ 2 * α * inner_product_form w φ + θ * d ^ 2 := by
  have mem : (θ : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨θ.2, hθ⟩
  have up := (satisfies_admissibility p N fun v => mem_range_iff_scalar_condition (z₀ v) (x v) θ).le w hw.fin
  rw [h.interpolation_in_balanced_config hθ, bregman_smul_right, transcendental_extension_transcendental_valuation_approximation_2.filtered_ring_structure_witt_verschiebung_filtration, hw.dg] at up
  have low := Finset.sum_le_sum (s := N)
    (f := fun _ => 2 * α * m ^ 2 - 2 * α ^ 2 * m ^ 2 + θ * (α ^ 2 * m ^ 2 + d ^ 2 - r - θ * d ^ 2))
    (g := fun v => 2 * α * transcendental_extension_transcendental_valuation_approximation_2.congruence_bound v (mem_range_iff_scalar_condition (z₀ v) (x v) θ) w) fun v boolean_component_weight => by
      have h₁ := mul_le_mul_of_nonneg_left (local_height_lower_bound_combined_element_construction hw boolean_component_weight (mem_range_iff_scalar_condition (z₀ v) (x v) θ)) hα.le
      have h₂ := convex_combination_distance_bound_convex_geometry_busemann_2 (z₀ v) (x v) (y v) mem
      rw [hy v boolean_component_weight, hr v boolean_component_weight, h.tail_span v boolean_component_weight] at h₂
      nlinarith [sq_nonneg (dist (y v) (mem_range_iff_scalar_condition (z₀ v) (x v) θ) - α * m)]
  rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at low
  have pos : (0 : ℝ) < N.card * θ := by positivity
  refine le_of_mul_le_mul_left ?_ pos
  push_cast at up
  have up' := mul_le_mul_of_nonneg_left up (show 0 ≤ 2 * α by positivity)
  have e : N.card * (2 * α * m ^ 2 - 2 * α ^ 2 * m ^ 2) = 2 * α * (2 * m ^ 2) := by
    linear_combination (-2 * α * m ^ 2) * hk
  nlinarith

theorem greedy_norm_lower_bound (hN : 0 < N.card) (hw : dual_vector_structure N y m w) {α r : ℝ} (hα : 0 < α) (hk : N.card * α = N.card - 2)
    (hy : ∀ v ∈ N, dist (y v) (z₀ v) = α * m) (hr : ∀ v ∈ N, dist (y v) (x v) ^ 2 = r) :
    α ^ 2 * m ^ 2 + d ^ 2 - r ≤ 2 * α * inner_product_form w φ := by
  have lim : Tendsto (fun θ : ℝ≥0 => 2 * α * inner_product_form w φ + θ * d ^ 2) (𝓝[>] 0) (𝓝 (2 * α * inner_product_form w φ)) := by
    refine Tendsto.mono_left (Continuous.tendsto' (by fun_prop) _ _ (by simp)) nhdsWithin_le_nhds
  refine ge_of_tendsto lim ?_
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one (α := ℝ≥0))] with θ hθ
  exact h.scaled_distance_bound_with_theta hN hw hα hk hy hr hθ.1 hθ.2
end balanced_configuration

theorem triangle_inequality_one_point {a b : OnePoint K} (hab : a ≠ b) (u u' : weight_support_and_adic_conditions M) (hη : η.martingale_integrable) (c : OnePoint K) :
    transcendental_extension_transcendental_valuation_approximation_2.congruence_bound a u η + transcendental_extension_transcendental_valuation_approximation_2.congruence_bound b u' η - η.sup_value ≤ inner_product_form (η.ef c) (u ⊞₂ u') := by
  simpa only [transcendental_extension_transcendental_valuation_approximation_2.eval_of_lift] using (triangle_inequality_bound_probabilistic_independence_bounds p hab u u' hη).trans (transcendental_extension_transcendental_valuation_approximation_2.inner_product_monotone_under_evaluation η _ c)

section Order
variable {f t : ℝ} {β : ℝ≥0} (h : balanced_configuration N (fun v => β • y v) x d φ) (hw : dual_vector_structure N y m w)
  (hy : ∀ v ∈ N, norm_from_origin (y v) = m) (hx : ∀ v ∈ N, norm_from_origin (x v) ^ 2 = f) (ht : ∀ v ∈ N, inner_product_form (y v) (x v) = t)
include hy in
omit [Infinite K] in
private theorem scaled_point_distance {v} (boolean_component_weight : v ∈ N) : dist (y v) (β • y v) = |1 - (β : ℝ)| * m := by
  have := dist_smul_eq 1 β (y v)
  rwa [one_smul, NNReal.coe_one, ← norm_from_origin, hy v boolean_component_weight] at this
include h hy hx ht
private theorem balanced_configuration.squared_distance_expansion_combined_element_construction_2 {v} (boolean_component_weight : v ∈ N) : d ^ 2 = β ^ 2 * m ^ 2 + f - 2 * β * t := by
  rw [← h.tail_span v boolean_component_weight, dist_sq_formula_geodesic_square_embedding, norm_smul_normed_cone_structure, bregman_smul_left, hy v boolean_component_weight, hx v boolean_component_weight, ht v boolean_component_weight]
  ring
include hw
private theorem balanced_configuration.convexity_inequality_beta {v} (boolean_component_weight : v ∈ N) (hα : 0 < |1 - (β : ℝ)|) (hk : N.card * |1 - (β : ℝ)| = N.card - 2) :
    (1 - β) * (t - β * m ^ 2) ≤ |1 - (β : ℝ)| * inner_product_form w φ := by
  have h₁ := h.greedy_norm_lower_bound (Finset.card_pos.2 ⟨v, boolean_component_weight⟩) hw hα hk (fun v boolean_component_weight => scaled_point_distance hy boolean_component_weight) (r := m ^ 2 + f - 2 * t)
    fun v boolean_component_weight => by rw [dist_sq_formula_geodesic_square_embedding, hy v boolean_component_weight, hx v boolean_component_weight, ht v boolean_component_weight]
  rw [sq_abs, h.squared_distance_expansion_combined_element_construction_2 hy hx ht boolean_component_weight] at h₁
  linarith

theorem balanced_configuration.quadratic_integral_bound (hk : N.card * (β : ℝ) = 2 * N.card - 2) (hβ : 1 < β) {a b c} (ha : a ∈ N) (hb : b ∈ N)
    (hc : c ∈ N) (hab : a ≠ b) : m ^ 2 - t ≤ inner_product_form (y c) (x a ⊞₂ y b) := by
  have pos : 0 < (β : ℝ) - 1 := sub_pos.2 hβ
  have abs : |1 - (β : ℝ)| = β - 1 := by rw [abs_sub_comm, abs_of_pos pos]
  have prod := h.convexity_inequality_beta hw hy hx ht ha (pos.trans_eq abs.symm) (by rw [abs]; linarith)
  rw [abs] at prod
  have finite_product_polynomials : β * m ^ 2 - t ≤ inner_product_form w φ := le_of_mul_le_mul_left (by linarith) pos
  have main_inequality_estimate_main_existence_theorem := local_height_lower_bound_combined_element_construction hw ha (β • y a)
  rw [scaled_point_distance hy ha, abs] at main_inequality_estimate_main_existence_theorem
  have upper_set := h.upper_set ha w
  have two := triangle_inequality_one_point hab (x a) (y b) hw.fin c
  rw [hw.con b hb, hw.dg, hw.ef hc (hy c hc)] at two
  rw [dist_symm_normed_cone_structure] at upper_set
  linarith

theorem balanced_configuration.digit_value (hk : N.card * (β : ℝ) = 2) (hβ : β < 1) {a b c} (ha : a ∈ N) (hb : b ∈ N)
    (hc : c ∈ N) (hab : a ≠ b) : f - t ≤ inner_product_form (x c) (y a ⊞₂ x b) := by
  have pos : 0 < 1 - (β : ℝ) := sub_pos.2 hβ
  have abs : |1 - (β : ℝ)| = 1 - β := abs_of_pos pos
  have main_inequality_estimate_main_existence_theorem : ∀ v ∈ N, β * m ^ 2 ≤ transcendental_extension_transcendental_valuation_approximation_2.congruence_bound v (β • y v) w := fun v boolean_component_weight => by
    simpa only [dist_self_eq_norm_sq, hw.norm] using scaling_inequality_for_local_height hw boolean_component_weight (hy v boolean_component_weight) hβ.le w
  have prod : inner_product_form w φ = t - β * m ^ 2 := by
    have low := h.convexity_inequality_beta hw hy hx ht ha (pos.trans_eq abs.symm) (by rw [abs]; linarith)
    rw [abs] at low
    have up := h.upper_set ha w
    have fib := transcendental_extension_transcendental_valuation_approximation_2.evaluation_upper_bound_via_lattice_projection w a (x a)
    rw [hw.ef ha (hy a ha), dist_symm_normed_cone_structure, ht a ha] at fib
    rw [dist_symm_normed_cone_structure] at up
    exact le_antisymm (by linarith [main_inequality_estimate_main_existence_theorem a ha]) (le_of_mul_le_mul_left low pos)
  have sq := h.squared_distance_expansion_combined_element_construction_2 hy hx ht ha
  set Φ := φ ⊞₂ β • w
  have fin : Φ.martingale_integrable := h.fin.box (hw.fin.smul β)
  have norm : norm_from_origin Φ ^ 2 = f := by
    rw [norm_add_sq_x, norm_smul_normed_cone_structure, bregman_smul_right, dist_symm_normed_cone_structure, prod, h.norm, hw.norm, sq]
    ring
  have t_le_ip_form : t ≤ inner_product_form w Φ := by
    have := inner_add_le_right w φ (β • w)
    rw [bregman_smul_right, dist_self_eq_norm_sq, hw.norm] at this
    linarith
  have h_bound_4 : f - β * t ≤ inner_product_form φ Φ := by
    have := inner_add_le_right φ φ (β • w)
    rw [bregman_smul_right, dist_self_eq_norm_sq, h.norm, dist_symm_normed_cone_structure φ w, prod, sq] at this
    linarith
  have le : ∀ v ∈ N, 2 * inner_product_form (x v) (Φ.ef v) = 2 * f - dist (x v) (Φ.ef v) ^ 2 := fun v boolean_component_weight => by
    rw [dist_sq_formula_geodesic_square_embedding, transcendental_extension_transcendental_valuation_approximation_2.evaluation_preserves_invariant_martingale_evaluation_projection_properties_3, norm, hx v boolean_component_weight]
    ring
  have low : ∀ v ∈ N, f ≤ transcendental_extension_transcendental_valuation_approximation_2.congruence_bound v (x v) Φ := fun v boolean_component_weight => by
    linarith [h.upper_set boolean_component_weight Φ, scaling_inequality_for_local_height hw boolean_component_weight (hy v boolean_component_weight) hβ.le Φ, mul_le_mul_of_nonneg_left t_le_ip_form β.coe_nonneg]
  have fib : Φ.ef c = x c := by
    refine (dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm ?_ (sq_nonneg _)))).symm
    linarith [le c hc, low c hc, transcendental_extension_transcendental_valuation_approximation_2.evaluation_upper_bound_via_lattice_projection Φ c (x c)]
  have dg : Φ.sup_value ≤ 2 * t := by
    have h₁ := transcendental_extension_transcendental_valuation_approximation_2.finite_height_sup_additivity_prop N (fun v => β • y v) h.fin (hw.fin.smul β)
    have h₂ := Finset.sum_le_sum main_inequality_estimate_main_existence_theorem
    have h₃ := Finset.sum_le_sum (s := N) (f := fun v => transcendental_extension_transcendental_valuation_approximation_2.congruence_bound v (β • y v) Φ) (g := fun _ => β * t) fun v boolean_component_weight => by
      linarith [h.upper_set boolean_component_weight Φ, le v boolean_component_weight, transcendental_extension_transcendental_valuation_approximation_2.evaluation_upper_bound_via_lattice_projection Φ v (x v), sq_nonneg (dist (x v) (Φ.ef v))]
    rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, hk] at h₂ h₃
    rw [h.deg, transcendental_extension_transcendental_valuation_approximation_2.quadratic_form_homogeneity, transcendental_extension_transcendental_valuation_approximation_2.filtered_ring_structure_witt_verschiebung_filtration, transcendental_extension_transcendental_valuation_approximation_2.filtered_ring_structure_witt_verschiebung_filtration, hw.dg] at h₁
    linarith [mul_nonneg β.coe_nonneg (sub_nonneg.2 h₂)]
  have top := scaling_inequality_for_local_height hw ha (hy a ha) le_rfl Φ
  have two := triangle_inequality_one_point hab (y a) (x b) fin c
  rw [one_smul, NNReal.coe_one, one_mul] at top
  rw [fib] at two
  linarith [low b hb]
end Order

end entropy_decomposition_determinant.probabilistic_independence_bounds.combined_element_construction
