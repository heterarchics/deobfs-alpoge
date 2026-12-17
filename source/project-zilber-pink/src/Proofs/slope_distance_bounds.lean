module

public import Proofs.pairwise_separated_norms

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.combined_element_construction
open normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations
variable {K : Type} [Field K] [Infinite K] {M : finite_strict_complete_distance.{0} K} {p : ℕ} [Fact p.Prime] [CharP K p]
  [PerfectRing K p]
variable {N : Finset (OnePoint K)} {x y z₀ : OnePoint K → filtration_structure_filtration_weight_decomposition M} {d m : ℝ} {φ w η : linear_recurrence_and_polynomial_bounds p M}

theorem slope_inequality_from_distance {s : OnePoint K} {z z' : filtration_structure_filtration_weight_decomposition M} {ξ : linear_recurrence_and_polynomial_bounds p M}
    (h : dist z z' ^ 2 + p_adic_norm_formula ξ ^ 2 ≤ 2 * (martingale_type_via_monotone_linear_growth.derivation_image s z' ξ - martingale_type_via_monotone_linear_growth.derivation_image s z ξ)) (η : linear_recurrence_and_polynomial_bounds p M) :
    fin_sum_inclusion ξ η ≤ martingale_type_via_monotone_linear_growth.derivation_image s z' η - martingale_type_via_monotone_linear_growth.derivation_image s z η := by
  have e : √(dist z z' ^ 2 + p_adic_norm_formula ξ ^ 2 - 2 * (martingale_type_via_monotone_linear_growth.derivation_image s z' ξ - martingale_type_via_monotone_linear_growth.derivation_image s z ξ)) = 0 :=
    Real.sqrt_eq_zero'.2 (by linarith)
  simpa [e] using martingale_type_via_monotone_linear_growth.eval_triangle_inequality_martingale_evaluation_projection_properties ξ η s z z'

theorem nonpositive_on (h₀ : p_adic_norm_formula (omega_comap p N z₀) = 0) (hη : η.martingale_integrable) : martingale_type_via_monotone_linear_growth.filtered_ring_structure_witt_verschiebung_filtration N z₀ η ≤ 0 := by
  have := normed_smul_metric_space.inner_le_norm_mul_norm_normed_cone_structure_3 η (omega_comap p N z₀)
  rw [h₀, mul_zero] at this
  linarith [(limit_satisfies_property p N z₀).le η hη, le_abs_self (fin_sum_inclusion η (omega_comap p N z₀))]

theorem degree_as_sum_over_places_combined_element_construction_3 (N : Finset (OnePoint K)) (x y : OnePoint K → filtration_structure_filtration_weight_decomposition M) (η : linear_recurrence_and_polynomial_bounds p M) :
    martingale_type_via_monotone_linear_growth.filtered_ring_structure_witt_verschiebung_filtration N x η - martingale_type_via_monotone_linear_growth.filtered_ring_structure_witt_verschiebung_filtration N y η = ∑ v ∈ N, (martingale_type_via_monotone_linear_growth.derivation_image v (x v) η - martingale_type_via_monotone_linear_growth.derivation_image v (y v) η) := by
  rw [martingale_type_via_monotone_linear_growth.filtered_ring_structure_witt_verschiebung_filtration, martingale_type_via_monotone_linear_growth.filtered_ring_structure_witt_verschiebung_filtration, Finset.sum_sub_distrib]
  ring

theorem slope_lower_bound_from_weight (hw : extremal_vector_structure N y m w) {v} (boolean_component_weight : v ∈ N) (z : filtration_structure_filtration_weight_decomposition M) :
    m ^ 2 - dist (y v) z * m ≤ martingale_type_via_monotone_linear_growth.derivation_image v z w := by
  have := martingale_type_via_monotone_linear_growth.sup_norm_lipschitz_z w v (y v) z
  rw [hw.con v boolean_component_weight, hw.norm] at this
  linarith

theorem slope_scaling_inequality (hw : extremal_vector_structure N y m w) {v} (boolean_component_weight : v ∈ N) (hn : p_adic_norm_formula (y v) = m) {θ : ℝ≥0}
    (hθ : θ ≤ 1) (η : linear_recurrence_and_polynomial_bounds p M) : θ * fin_sum_inclusion w η ≤ martingale_type_via_monotone_linear_growth.derivation_image v (θ • y v) η := by
  have hc := martingale_type_via_monotone_linear_growth.sup_norm_continuous w v 0 (y v) θ ⟨θ.coe_nonneg, hθ⟩
  simp only [normed_smul_metric_space.geodesic_eq_op _ _ ⟨θ.coe_nonneg, hθ⟩, normed_smul_metric_space.smul_zero_eq_zero_normed_cone_structure_3, normed_smul_metric_space.midpoint_zero_left,
    Real.toNNReal_coe, martingale_type_via_monotone_linear_growth.eval_at_zero_is_zero_evaluation_continuity_lipschitz, hw.con v boolean_component_weight, mul_zero, zero_add] at hc
  have := slope_inequality_from_distance (s := v) (z := 0) (z' := θ • y v) (ξ := θ • w) (by
    rw [dist_comm, show dist (θ • y v) 0 = θ * m from (normed_smul_metric_space.norm_smul_nnreal θ (y v)).trans (by rw [hn]),
      normed_smul_metric_space.norm_smul_nnreal, hw.norm,
      martingale_type_via_monotone_linear_growth.eval_smul_martingale_evaluation_projection_properties, martingale_type_via_monotone_linear_growth.eval_smul_martingale_evaluation_projection_properties, martingale_type_via_monotone_linear_growth.eval_at_zero_is_zero_evaluation_continuity_lipschitz]
    nlinarith [mul_le_mul_of_nonneg_left hc θ.2]) η
  rwa [normed_smul_metric_space.inner_smul_left_nnreal, martingale_type_via_monotone_linear_growth.eval_at_zero_is_zero_evaluation_continuity_lipschitz, sub_zero] at this

structure equal_distance_configuration (N : Finset (OnePoint K)) (z₀ x : OnePoint K → filtration_structure_filtration_weight_decomposition M) (d : ℝ) (φ : linear_recurrence_and_polynomial_bounds p M) :
    Prop where
  aeval_intertwining : p_adic_norm_formula (omega_comap p N z₀) = 0
  tail_span : ∀ v ∈ N, dist (z₀ v) (x v) = d
  fin : φ.martingale_integrable
  norm : p_adic_norm_formula φ = d
  deg : martingale_type_via_monotone_linear_growth.filtered_ring_structure_witt_verschiebung_filtration N z₀ φ = 0
  slope : ∀ v ∈ N, martingale_type_via_monotone_linear_growth.derivation_image v (x v) φ - martingale_type_via_monotone_linear_growth.derivation_image v (z₀ v) φ = d ^ 2

theorem equal_distance_existence (hN : 0 < N.card) (h₀ : p_adic_norm_formula (omega_comap p N z₀) = 0)
    (hd : ∀ v ∈ N, dist (z₀ v) (x v) = d) (hS : p_adic_norm_formula (omega_comap p N x) = N.card * d) :
    ∃ φ : linear_recurrence_and_polynomial_bounds p M, equal_distance_configuration N z₀ x d φ := by
  have hk : (0 : ℝ) < N.card := by exact_mod_cast hN
  have H := limit_satisfies_property p N x
  set φ := ((N.card : ℝ≥0)⁻¹) • omega_comap p N x with hφ
  have hn : p_adic_norm_formula φ = d := by rw [hφ, normed_smul_metric_space.norm_smul_nnreal, hS]; push_cast; field_simp
  have hx : martingale_type_via_monotone_linear_growth.filtered_ring_structure_witt_verschiebung_filtration N x φ = N.card * d ^ 2 := by
    rw [hφ, martingale_type_via_monotone_linear_growth.energy_smul, H.eq, hS]; push_cast; field_simp
  have hle : ∀ v ∈ N, martingale_type_via_monotone_linear_growth.derivation_image v (x v) φ - martingale_type_via_monotone_linear_growth.derivation_image v (z₀ v) φ ≤ d ^ 2 := fun v boolean_component_weight => by
    have := martingale_type_via_monotone_linear_growth.sup_norm_lipschitz_z φ v (x v) (z₀ v)
    rwa [dist_comm, hd v boolean_component_weight, hn, ← sq] at this
  have e := degree_as_sum_over_places_combined_element_construction_3 N x z₀ φ
  have h0 := nonpositive_on h₀ (H.fin.smul ((N.card : ℝ≥0)⁻¹))
  have hs := Finset.sum_le_sum hle
  rw [Finset.sum_const, nsmul_eq_mul] at hs
  refine ⟨φ, h₀, hd, H.fin.smul _, hn, by linarith, (Finset.sum_eq_sum_iff_of_le hle).1 ?_⟩
  rw [Finset.sum_const, nsmul_eq_mul]
  linarith

namespace equal_distance_configuration
variable (h : equal_distance_configuration N z₀ x d φ)
include h

theorem zero_t {v} (boolean_component_weight : v ∈ N) (η : linear_recurrence_and_polynomial_bounds p M) :
    fin_sum_inclusion φ η ≤ martingale_type_via_monotone_linear_growth.derivation_image v (x v) η - martingale_type_via_monotone_linear_growth.derivation_image v (z₀ v) η :=
  slope_inequality_from_distance (by rw [h.tail_span v boolean_component_weight, h.norm, h.slope v boolean_component_weight]; linarith) η

private theorem cost_of_constrained_map_eq_scaled_phi {z : OnePoint K → filtration_structure_filtration_weight_decomposition M} {θ : ℝ≥0} (hz : ∀ v ∈ N, dist (z v) (z₀ v) ≤ θ * d ∧
    θ * d ^ 2 ≤ martingale_type_via_monotone_linear_growth.derivation_image v (z v) φ - martingale_type_via_monotone_linear_growth.derivation_image v (z₀ v) φ) : omega_comap p N z = (N.card * θ) • φ := by
  have H := limit_satisfies_property p N z
  have hn := normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 (omega_comap p N z)
  have hk : (0 : ℝ) ≤ N.card * θ := by positivity
  have s1 := Finset.sum_le_sum fun v boolean_component_weight => (martingale_type_via_monotone_linear_growth.sup_norm_lipschitz_z (omega_comap p N z) v (z v) (z₀ v)).trans
    (mul_le_mul_of_nonneg_right (hz v boolean_component_weight).1 hn)
  have s2 := Finset.sum_le_sum fun v boolean_component_weight => (hz v boolean_component_weight).2
  rw [Finset.sum_const, nsmul_eq_mul] at s1 s2
  have ha : p_adic_norm_formula (omega_comap p N z) ≤ N.card * θ * d := by
    nlinarith [H.eq, mul_nonneg hk (h.norm ▸ normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 φ), degree_as_sum_over_places_combined_element_construction_3 N z z₀ (omega_comap p N z),
      nonpositive_on h.aeval_intertwining H.fin]
  refine (H.antitone_eq_of_le (h.fin.smul _) ?_).symm
  rw [martingale_type_via_monotone_linear_growth.energy_smul, normed_smul_metric_space.norm_smul_nnreal, h.norm]
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left (show N.card * (θ * d ^ 2) ≤ martingale_type_via_monotone_linear_growth.filtered_ring_structure_witt_verschiebung_filtration N z φ by
    linarith [h.deg, degree_as_sum_over_places_combined_element_construction_3 N z z₀ φ]) hk, pow_le_pow_left₀ hn ha 2]

theorem cost_of_interpolated_map_eq_scaled_phi {θ : ℝ≥0} (hθ : θ ≤ 1) :
    omega_comap p N (fun v => to_transfer_data (z₀ v) (x v) θ) = (N.card * θ) • φ := by
  refine h.cost_of_constrained_map_eq_scaled_phi fun v boolean_component_weight => ⟨?_, ?_⟩
  · have := convex_combination_distance_bound_convex_geometry_busemann_2 (z₀ v) (x v) (z₀ v) ⟨θ.coe_nonneg, hθ⟩
    rw [dist_self, h.tail_span v boolean_component_weight] at this
    rw [dist_comm]
    exact (pow_le_pow_iff_left₀ dist_nonneg
      (mul_nonneg θ.coe_nonneg (h.norm ▸ normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 φ)) two_ne_zero).1 (by linarith)
  · have := martingale_type_via_monotone_linear_growth.sup_norm_continuous φ v (z₀ v) (x v) θ ⟨θ.coe_nonneg, hθ⟩
    have e : (θ : ℝ) * (martingale_type_via_monotone_linear_growth.derivation_image v (x v) φ - martingale_type_via_monotone_linear_growth.derivation_image v (z₀ v) φ) = θ * d ^ 2 := by
      rw [h.slope v boolean_component_weight]
    simp only at this
    linarith

theorem metric_inequality_with_theta_term (hN : 0 < N.card) (hw : extremal_vector_structure N y m w) {α r : ℝ} (hα : 0 < α)
    (hk : N.card * α = N.card - 2) (hy : ∀ v ∈ N, dist (y v) (z₀ v) = α * m)
    (hr : ∀ v ∈ N, dist (y v) (x v) ^ 2 = r) {θ : ℝ≥0} (h0 : 0 < θ) (hθ : θ ≤ 1) :
    α ^ 2 * m ^ 2 + d ^ 2 - r ≤ 2 * α * fin_sum_inclusion w φ + θ * d ^ 2 := by
  have H := (limit_satisfies_property p N fun v => to_transfer_data (z₀ v) (x v) θ).le w hw.fin
  rw [h.cost_of_interpolated_map_eq_scaled_phi hθ, normed_smul_metric_space.inner_smul_right_normed_cone_structure, martingale_type_via_monotone_linear_growth.filtered_ring_structure_witt_verschiebung_filtration, hw.dg] at H
  push_cast at H
  have s : ∀ v ∈ N, θ * (α ^ 2 * m ^ 2 - r + (1 - θ) * d ^ 2) / 2 + α * m ^ 2 - α ^ 2 * m ^ 2
      ≤ α * martingale_type_via_monotone_linear_growth.derivation_image v (to_transfer_data (z₀ v) (x v) θ) w := fun v boolean_component_weight => by
    have h1 := convex_combination_distance_bound_convex_geometry_busemann_2 (z₀ v) (x v) (y v) ⟨θ.coe_nonneg, hθ⟩
    rw [hy v boolean_component_weight, hr v boolean_component_weight, h.tail_span v boolean_component_weight] at h1
    nlinarith [slope_lower_bound_from_weight hw boolean_component_weight (to_transfer_data (z₀ v) (x v) θ),
      sq_nonneg (α * m - dist (y v) (to_transfer_data (z₀ v) (x v) θ))]
  have := Finset.sum_le_sum s
  rw [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at this
  refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < N.card * θ)
  linarith [mul_le_mul_of_nonneg_left H hα.le, congrArg (· * (α * m ^ 2)) hk]

theorem metric_inequality_base_case (hN : 0 < N.card) (hw : extremal_vector_structure N y m w) {α r : ℝ} (hα : 0 < α)
    (hk : N.card * α = N.card - 2) (hy : ∀ v ∈ N, dist (y v) (z₀ v) = α * m)
    (hr : ∀ v ∈ N, dist (y v) (x v) ^ 2 = r) : α ^ 2 * m ^ 2 + d ^ 2 - r ≤ 2 * α * fin_sum_inclusion w φ := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have e : ((ε / (ε + d ^ 2)).toNNReal : ℝ) = ε / (ε + d ^ 2) :=
    Real.coe_toNNReal _ (by positivity)
  have := h.metric_inequality_with_theta_term hN hw hα hk hy hr (θ := (ε / (ε + d ^ 2)).toNNReal)
    (Real.toNNReal_pos.2 (by positivity))
    (by rw [← NNReal.coe_le_coe, e, NNReal.coe_one, div_le_one (by positivity)]; nlinarith)
  rw [e, div_mul_eq_mul_div] at this
  linarith [(div_le_iff₀ (by positivity)).2 (by nlinarith : ε * d ^ 2 ≤ ε * (ε + d ^ 2))]

end equal_distance_configuration

theorem energy_subadditivity_bound {a b : OnePoint K} (hab : a ≠ b) (u u' : filtration_structure_filtration_weight_decomposition M) (hη : η.martingale_integrable)
    (c : OnePoint K) : martingale_type_via_monotone_linear_growth.derivation_image a u η + martingale_type_via_monotone_linear_growth.derivation_image b u' η - η.digit_weighted_with_piecewise_gamma ≤ fin_sum_inclusion (η.box_sum_over_finite_set c) (u ⊞₂ u') := by
  have := martingale_type_via_monotone_linear_growth.inner_product_monotone_under_evaluation η (martingale_type_via_monotone_linear_growth.ring_hom_agreement_on_vanishing_elements _ (u ⊞₂ u')) c
  rw [martingale_type_via_monotone_linear_growth.principal_projection_identity] at this
  linarith [triangle_inequality_circumradius_bound p hab u u' hη]

section Order
variable {f t : ℝ} {β : ℝ≥0} (h : equal_distance_configuration N (fun v => β • y v) x d φ) (hw : extremal_vector_structure N y m w)
  (hy : ∀ v ∈ N, p_adic_norm_formula (y v) = m) (hx : ∀ v ∈ N, p_adic_norm_formula (x v) ^ 2 = f)
  (ht : ∀ v ∈ N, fin_sum_inclusion (y v) (x v) = t)
include hy in
omit [Infinite K] in
private theorem scaled_point_distance_identity {v} (boolean_component_weight : v ∈ N) : dist (y v) (β • y v) = |1 - (β : ℝ)| * m := by
  have := normed_smul_metric_space.dist_smul_eq 1 β (y v)
  rw [one_smul, NNReal.coe_one] at this
  rw [this]
  exact congrArg (|1 - (β : ℝ)| * ·) (hy v boolean_component_weight)

include h hy hx ht
private theorem equal_distance_configuration.squared_distance_expansion_combined_element_construction_3 {v} (boolean_component_weight : v ∈ N) : d ^ 2 = β ^ 2 * m ^ 2 + f - 2 * β * t := by
  have := normed_smul_metric_space.dist_sq_expansion_normed_cone_structure (β • y v) (x v)
  rw [show dist (β • y v) (x v) = d from h.tail_span v boolean_component_weight, normed_smul_metric_space.norm_smul_nnreal, normed_smul_metric_space.inner_smul_left_nnreal, hy v boolean_component_weight,
    hx v boolean_component_weight, ht v boolean_component_weight] at this
  linarith

include hw
private theorem equal_distance_configuration.scalar_inequality_with_s {v} (boolean_component_weight : v ∈ N) {s : ℝ} (hs : 0 < s) (hk : N.card * s = N.card - 2)
    (he : |1 - (β : ℝ)| = s) : (1 - β) * (t - β * m ^ 2) ≤ s * fin_sum_inclusion w φ := by
  have := h.metric_inequality_base_case (Finset.card_pos.2 ⟨v, boolean_component_weight⟩) hw hs hk (fun _ => he ▸ scaled_point_distance_identity hy)
    fun u hu => by rw [normed_smul_metric_space.dist_sq_expansion_normed_cone_structure, hy u hu, hx u hu, ht u hu]
  subst he
  rw [sq_abs] at this
  linarith [h.squared_distance_expansion_combined_element_construction_3 hy hx ht boolean_component_weight]

theorem equal_distance_configuration.indicator_energy_bound (hk : N.card * (β : ℝ) = 2 * N.card - 2) (hβ : 1 < β) {a b c} (ha : a ∈ N)
    (hb : b ∈ N) (hc : c ∈ N) (hab : a ≠ b) : m ^ 2 - t ≤ fin_sum_inclusion (y c) (x a ⊞₂ y b) := by
  have hβ' : (1 : ℝ) < β := by exact_mod_cast hβ
  have e : |1 - (β : ℝ)| = β - 1 := by rw [abs_sub_comm]; exact abs_of_pos (by linarith)
  have hip := h.scalar_inequality_with_s hw hy hx ht ha (by linarith) (by linarith) e
  have hca := slope_lower_bound_from_weight hw ha (β • y a)
  rw [scaled_point_distance_identity hy ha, e] at hca
  have h3 := energy_subadditivity_bound hab (x a) (y b) hw.fin c
  rw [hw.box_sum_over_finite_set hc (hy c hc), hw.con b hb, hw.dg] at h3
  linarith [h.zero_t ha w, normed_smul_metric_space.hermitian_trace_form_symmetric φ w,
    le_of_mul_le_mul_left (by linarith : (β - 1) * (β * m ^ 2 - t) ≤ (β - 1) * fin_sum_inclusion w φ)
      (sub_pos.2 hβ')]

theorem equal_distance_configuration.approximation_bound_with_error (hk : N.card * (β : ℝ) = 2) (hβ : β < 1) {a b c} (ha : a ∈ N) (hb : b ∈ N)
    (hc : c ∈ N) (hab : a ≠ b) : f - t ≤ fin_sum_inclusion (x c) (y a ⊞₂ x b) := by
  have hβ' : (β : ℝ) < 1 := by exact_mod_cast hβ
  have hip := h.scalar_inequality_with_s hw hy hx ht ha (by linarith) (by linarith) (abs_of_pos (by linarith))
  have hww : fin_sum_inclusion w w = m ^ 2 := by rw [normed_smul_metric_space.norm_sq_eq_sq_norm, hw.norm]
  have hs := slope_scaling_inequality hw ha (hy a ha) hβ.le w
  have hf := martingale_type_via_monotone_linear_growth.sup_norm_upper_bound w a (x a)
  rw [hww] at hs
  rw [hw.box_sum_over_finite_set ha (hy a ha), normed_smul_metric_space.hermitian_trace_form_symmetric, ht a ha] at hf
  have hφw : fin_sum_inclusion φ w = t - β * m ^ 2 := le_antisymm (by linarith [h.zero_t ha w])
    (by rw [normed_smul_metric_space.hermitian_trace_form_symmetric]; exact le_of_mul_le_mul_left hip (sub_pos.2 hβ'))
  have hΦ : p_adic_norm_formula (φ ⊞₂ β • w) ^ 2 = f := by
    rw [normed_smul_metric_space.norm_sq_expansion, normed_smul_metric_space.norm_smul_nnreal, h.norm, hw.norm, normed_smul_metric_space.inner_smul_right_normed_cone_structure, hφw,
      h.squared_distance_expansion_combined_element_construction_3 hy hx ht ha]
    ring
  have h_scaled_in_phi := normed_smul_metric_space.additive_pairing w φ (β • w)
  have inner_add_le := normed_smul_metric_space.additive_pairing φ φ (β • w)
  rw [normed_smul_metric_space.inner_smul_right_normed_cone_structure, hww] at h_scaled_in_phi
  rw [normed_smul_metric_space.inner_smul_right_normed_cone_structure, normed_smul_metric_space.norm_sq_eq_sq_norm, h.norm, hφw, h.squared_distance_expansion_combined_element_construction_3 hy hx ht ha] at inner_add_le
  have t_le_inner_prod : t ≤ fin_sum_inclusion w (φ ⊞₂ β • w) := by linarith [normed_smul_metric_space.hermitian_trace_form_symmetric φ w]
  have hcon : ∀ v ∈ N, f ≤ martingale_type_via_monotone_linear_growth.derivation_image v (x v) (φ ⊞₂ β • w) := fun v boolean_component_weight => by
    linarith [h.zero_t boolean_component_weight (φ ⊞₂ β • w), slope_scaling_inequality hw boolean_component_weight (hy v boolean_component_weight) hβ.le (φ ⊞₂ β • w),
      mul_le_mul_of_nonneg_left t_le_inner_prod β.coe_nonneg]
  have last_component_5 : ∀ v ∈ N, (φ ⊞₂ β • w).box_sum_over_finite_set v = x v := fun v boolean_component_weight => by
    have h1 := martingale_type_via_monotone_linear_growth.sup_norm_upper_bound (φ ⊞₂ β • w) v (x v)
    have h2 := normed_smul_metric_space.dist_sq_expansion_normed_cone_structure ((φ ⊞₂ β • w).box_sum_over_finite_set v) (x v)
    rw [martingale_type_via_monotone_linear_growth.evaluation_preserves_invariant_martingale_evaluation_projection_properties_3, hx v boolean_component_weight, hΦ, normed_smul_metric_space.hermitian_trace_form_symmetric] at h2
    exact dist_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1
      (le_antisymm (by linarith [hcon v boolean_component_weight]) (sq_nonneg _)))
  have s1 : ∑ v ∈ N, (β : ℝ) * m ^ 2 ≤ ∑ v ∈ N, martingale_type_via_monotone_linear_growth.derivation_image v (β • y v) w :=
    Finset.sum_le_sum fun v boolean_component_weight => hww ▸ slope_scaling_inequality hw boolean_component_weight (hy v boolean_component_weight) hβ.le w
  have s2 : ∑ v ∈ N, martingale_type_via_monotone_linear_growth.derivation_image v (β • y v) (φ ⊞₂ β • w) ≤ ∑ v ∈ N, (β : ℝ) * t :=
    Finset.sum_le_sum fun v boolean_component_weight => by
      have := martingale_type_via_monotone_linear_growth.sup_norm_upper_bound (φ ⊞₂ β • w) v (x v)
      rw [last_component_5 v boolean_component_weight, normed_smul_metric_space.norm_sq_eq_sq_norm, hx v boolean_component_weight] at this
      linarith [h.zero_t boolean_component_weight (φ ⊞₂ β • w)]
  rw [Finset.sum_const, nsmul_eq_mul] at s1 s2
  have hD := martingale_type_via_monotone_linear_growth.superadditive N (fun v => β • y v) h.fin (hw.fin.smul β)
  rw [martingale_type_via_monotone_linear_growth.energy_smul, h.deg] at hD
  simp only [martingale_type_via_monotone_linear_growth.filtered_ring_structure_witt_verschiebung_filtration, hw.dg] at hD
  have h3 := energy_subadditivity_bound hab (y a) (x b) (h.fin.box (hw.fin.smul β)) c
  have h4 := slope_scaling_inequality hw ha (hy a ha) le_rfl (φ ⊞₂ β • w)
  rw [last_component_5 c hc] at h3
  rw [one_smul, NNReal.coe_one, one_mul] at h4
  have h_denominator_bound : 0 ≤ ∑ v ∈ N, martingale_type_via_monotone_linear_growth.derivation_image v (β • y v) w - 2 * m ^ 2 := by
    linarith [congrArg (· * m ^ 2) hk]
  linarith [hcon b hb, mul_nonneg β.coe_nonneg h_denominator_bound, congrArg (· * t) hk]

end Order

end entropy_decomposition_determinant.probabilistic_independence_bounds.combined_element_construction
