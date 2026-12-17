module

public import Proofs.diophantine_approximation_stability
public import Proofs.distance_squared_bound_3
public import Proofs.product_splitting_norm
public import Proofs.weight_subadditivity
public import Proofs.cardinality_automorphism_bounds
public import Proofs.crt_gauss_sum_equiv
public import Proofs.modular_combination_biject
public import Proofs.crt_lift_approximation

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

namespace crt_combining_and_approximation_framework

theorem close_points_bound {X : Type*} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] {x₁ x₂ y₁ y₂ Φ R : X}
    {g Z T M K : ℝ} (one_point_weighted_sum_probabilistic_independence_bounds : 100 ≤ Z) (hK : 1 ≤ K) (hM : 1 ≤ M) (analytic_approx : (K ^ 2 * Z ^ 4) ^ 2 ≤ T)
    (iterated_tower_bounds_2 : K ^ 2 * Z ^ 4 * M * Z ^ 2 ≤ T) (hg : g ≤ Z ^ 3) (hn₁ : norm_from_origin y₁ ^ 2 ≤ g + T⁻¹)
    (hn₂ : norm_from_origin y₂ ^ 2 ≤ g + T⁻¹) (hΦ : dist Φ R ≤ √g + (K ^ 2 * Z ^ 4)⁻¹)
    (hi₁ : g - (K ^ 2 * Z ^ 4)⁻¹ ≤ inner_product_form Φ x₁) (hi₂ : g - (K ^ 2 * Z ^ 4)⁻¹ ≤ inner_product_form Φ x₂)
    (hd₁ : dist x₁ y₁ ≤ (T ^ 2)⁻¹) (hd₂ : dist x₂ y₂ ≤ (T ^ 2)⁻¹) (hR : norm_from_origin R ≤ M * (Z * T))
    (hS : inner_product_form R (y₁ ⊞₂ y₂) ≤ norm_from_origin (y₁ ⊞₂ y₂) * (K ^ 2 * Z ^ 4)⁻¹) : dist y₁ y₂ ≤ K⁻¹ := by
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = K ^ 2 * Z ^ 4 := ⟨_, rfl⟩
  rw [← hW] at analytic_approx iterated_tower_bounds_2 hΦ hi₁ hi₂ hS
  have jac_det_field : 1 ≤ Z := by linarith
  have iterate_height_growth : 100 ≤ Z ^ 4 := one_point_weighted_sum_probabilistic_independence_bounds.trans (le_self_pow₀ jac_det_field (by norm_num))
  have hK2 : 1 ≤ K ^ 2 := one_le_pow₀ hK
  have h_100_le_w : 100 ≤ W := by
    rw [hW]
    have := mul_le_mul hK2 iterate_height_growth (by norm_num) (by linarith)
    linarith
  have w_pos : 0 < W := by linarith
  have h_t_pos_2 : 0 < T := lt_of_lt_of_le (pow_pos w_pos 2) analytic_approx
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = W⁻¹ := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = T⁻¹ := ⟨_, rfl⟩
  rw [← hw] at hΦ hi₁ hi₂ hS
  rw [← ht] at hn₁ hn₂
  have hw0 : 0 < w := by rw [hw]; exact inv_pos.2 w_pos
  have exists_lift_with_decomposition : w ≤ 1 / 100 := by
    rw [hw, one_div]
    exact inv_anti₀ (by norm_num) h_100_le_w
  have height_of_finite_family_nonneg : 0 < t := by rw [ht]; exact inv_pos.2 h_t_pos_2
  have h_const_apply : t ≤ w ^ 2 := by
    rw [ht, hw, inv_pow]
    exact inv_anti₀ (pow_pos w_pos 2) analytic_approx
  have hww : w ^ 2 ≤ w / 100 := by
    have := mul_le_mul_of_nonneg_left exists_lift_with_decomposition hw0.le
    rw [sq]
    linarith
  have not_in_iterated_tower : M * Z ^ 2 * t ≤ w := by
    rw [ht, hw, ← div_eq_mul_inv, div_le_iff₀ h_t_pos_2, ← div_eq_inv_mul, le_div_iff₀ w_pos]
    linarith
  have h_tendsto_2 : T * t = 1 := by rw [ht]; exact mul_inv_cancel₀ h_t_pos_2.ne'
  have modular_difference_expression_derivative : (T ^ 2)⁻¹ = t ^ 2 := by rw [ht, inv_pow]
  rw [modular_difference_expression_derivative] at hd₁ hd₂
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = √g := ⟨_, rfl⟩
  rw [← hs] at hΦ
  have hs0 : 0 ≤ s := by rw [hs]; exact Real.sqrt_nonneg _
  have evaluation_property : s ≤ Z ^ 2 := by
    have im_lower_bound_relaxation : Z ^ 3 ≤ Z ^ 4 := pow_le_pow_right₀ jac_det_field (by norm_num)
    calc s = √g := hs
      _ ≤ √((Z ^ 2) ^ 2) := Real.sqrt_le_sqrt (by linarith [show (Z ^ 2) ^ 2 = Z ^ 4 by ring])
      _ = Z ^ 2 := Real.sqrt_sq (by positivity)
  have hgs : g ≤ s ^ 2 ∧ s ^ 2 ≤ g + t := by
    rcases le_or_gt 0 g with hg0 | hg0
    · rw [hs, Real.sq_sqrt hg0]
      exact ⟨le_rfl, by linarith⟩
    · rw [hs, Real.sqrt_eq_zero_of_nonpos hg0.le]
      have := sq_nonneg (norm_from_origin y₁)
      constructor <;> norm_num <;> linarith
  have hy : ∀ y : X, norm_from_origin y ^ 2 ≤ g + t → norm_from_origin y ≤ s + w := by
    intro y hy
    by_contra h
    push_neg at h
    have h1 := mul_self_lt_mul_self (add_nonneg hs0 hw0.le) h
    have h2 : (s + w) * (s + w) = s ^ 2 + w ^ 2 + 2 * (s * w) := by ring
    have h3 : norm_from_origin y * norm_from_origin y = norm_from_origin y ^ 2 := by ring
    have h4 := mul_nonneg hs0 hw0.le
    linarith [hgs.1]
  have hq : ∀ x y : X, inner_product_form Φ x - (dist Φ R + norm_from_origin R) * dist x y ≤ inner_product_form Φ y := by
    intro x y
    have q := inner_mixed_difference_bound Φ R x y
    have a := cross_inner_product_approx R x y
    have e : (dist Φ R + norm_from_origin R) * dist x y = dist Φ R * dist x y + norm_from_origin R * dist x y := by ring
    linarith [le_abs_self (inner_product_form R x - inner_product_form R y)]
  have h_sum_bound_3 : ∀ x y : X, dist x y ≤ t ^ 2 → (dist Φ R + norm_from_origin R) * dist x y ≤ 2 * w := by
    intro x y hxy
    have h0 := dist_nonneg (x := x) (y := y)
    have r_nonneg := norm_nonneg_normed_cone_structure_3 R
    have hb : 0 ≤ Z ^ 2 + 1 + M * (Z * T) :=
      add_nonneg (by positivity) (mul_nonneg (by linarith) (mul_nonneg (by linarith) h_t_pos_2.le))
    have h1 : (dist Φ R + norm_from_origin R) * dist x y ≤ (Z ^ 2 + 1 + M * (Z * T)) * t ^ 2 :=
      mul_le_mul (by linarith) hxy h0 hb
    have h2 : (Z ^ 2 + 1 + M * (Z * T)) * t ^ 2 = (Z ^ 2 + 1) * t * t + M * Z * (T * t) * t := by ring
    rw [h_tendsto_2, mul_one] at h2
    have h5 : Z ^ 2 * t ≤ M * Z ^ 2 * t := by
      have := mul_le_mul_of_nonneg_right hM (mul_nonneg (sq_nonneg Z) height_of_finite_family_nonneg.le)
      linarith
    have reduction_coordinate_height_dichotomy : (Z ^ 2 + 1) * t = Z ^ 2 * t + t := by ring
    have h3 : (Z ^ 2 + 1) * t ≤ 1 := by linarith
    have h7 := mul_le_mul_of_nonneg_right h3 height_of_finite_family_nonneg.le
    have hp : 0 ≤ M * Z * t := mul_nonneg (mul_nonneg (by linarith) (by linarith)) height_of_finite_family_nonneg.le
    have z_sub_x_ne_zero := mul_le_mul_of_nonneg_left one_point_weighted_sum_probabilistic_independence_bounds hp
    have h_sub_ne_zero : M * Z * t * Z = M * Z ^ 2 * t := by ring
    linarith
  have hy₁ := hy y₁ hn₁
  have hy₂ := hy y₂ hn₂
  have hq_applied := hq x₁ y₁
  have hq_applied_2 := hq x₂ y₂
  have he₁ := h_sum_bound_3 x₁ y₁ hd₁
  have he₂ := h_sum_bound_3 x₂ y₂ hd₂
  have corollary_Q := norm_nonneg_normed_cone_structure_3 (y₁ ⊞₂ y₂)
  have hS' := mul_le_mul_of_nonneg_left (show w ≤ 4 * w by linarith) corollary_Q
  have key := dist_squared_bound_via_epsilon (x₁ := y₁) (x₂ := y₂) (Φ := Φ) (R := R) (s := s) (ε := 4 * w) hs0
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith [hgs.2]) (by linarith [hgs.2])
    (by linarith)
  have hfin : 8 * (4 * w) * (3 * s + 2 * (4 * w) + 1) ≤ (K⁻¹) ^ 2 := by
    have hZ2 : 10000 ≤ Z ^ 2 := by
      have := mul_le_mul one_point_weighted_sum_probabilistic_independence_bounds one_point_weighted_sum_probabilistic_independence_bounds (by norm_num) (by linarith)
      rw [sq]
      linarith
    have hA : 3 * s + 2 * (4 * w) + 1 ≤ 4 * Z ^ 2 := by linarith
    have h1 := mul_le_mul_of_nonneg_left hA (by linarith : (0 : ℝ) ≤ 8 * (4 * w))
    have hz : 128 * Z ^ 2 * (Z ^ 4)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (pow_pos (by linarith) 4)]
      have := mul_le_mul_of_nonneg_right (show (128 : ℝ) ≤ Z ^ 2 by linarith) (sq_nonneg Z)
      linarith [show Z ^ 4 = Z ^ 2 * Z ^ 2 by ring]
    have h2 : 128 * Z ^ 2 * w ≤ (K⁻¹) ^ 2 := by
      rw [hw, hW, inv_pow]
      calc 128 * Z ^ 2 * (K ^ 2 * Z ^ 4)⁻¹ = (K ^ 2)⁻¹ * (128 * Z ^ 2 * (Z ^ 4)⁻¹) := by
            rw [mul_inv]; ring
        _ ≤ (K ^ 2)⁻¹ * 1 := mul_le_mul_of_nonneg_left hz (by positivity)
        _ = (K ^ 2)⁻¹ := mul_one _
    have e : 8 * (4 * w) * (4 * Z ^ 2) = 128 * Z ^ 2 * w := by ring
    linarith
  exact (pow_le_pow_iff_left₀ dist_nonneg (inv_nonneg.2 (by linarith)) two_ne_zero).1 (key.trans hfin)

end crt_combining_and_approximation_framework

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem main_contradiction_theorem : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ (m r : ℕ) (a : bounded_measurable_function L) {ν : Type} [Fintype ν] [DecidableEq ν] (b : ν → bounded_measurable_function L) (q : ν → ℕ)
      [∀ i, NeZero (q i)] (is_bounded_element_bounded_integer_matrix_constructions : ∀ i, product_finite_type → vec_mod_q E.w.D (q i)) (Ê : product_finite_type → vec_mod_q E.w.D (E.P ^ r))
      (H₁ H₂ : product_finite_type → vec_mod_q E.w.D (E.complement_power r)) (A₁ A₂ : product_finite_type → vec_mod_q E.w.D E.top) (Φ : E.S.R.F),
      (Fintype.card ν : ℝ) ≤ E.Z ^ κ → 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → bounded_measurable_function.is_pull_family E.g m a →
      (r : ℝ) ≤ E.Z ^ 3 → (∀ i, E.parameter_size_constraints_complexity_degree_bounds m (b i) (q i)) →
      uniform_random_variable (fun ω => (Ê ω, H₁ ω, H₂ ω, fun i => is_bounded_element_bounded_integer_matrix_constructions i ω)) → uniform_random_variable A₁ → uniform_random_variable A₂ →
      probability_x (fun ω => E.w.twisted_module_map 1 A₁ ω ≠ E.w.twisted_module_map 1 Ê ω + ((E.P ^ r : ℕ) : 𝓞 L) * E.w.twisted_module_map 1 H₁ ω) ≤ E.sc.τ / 4 →
      probability_x (fun ω => E.w.twisted_module_map 1 A₂ ω ≠ E.w.twisted_module_map 1 Ê ω + ((E.P ^ r : ℕ) : 𝓞 L) * E.w.twisted_module_map 1 H₂ ω) ≤ E.sc.τ / 4 →
      dist Φ (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 b q is_bounded_element_bounded_integer_matrix_constructions)) ≤ Real.sqrt (automorphism_family_distance m a a) + (E.Z ^ k')⁻¹ →
      automorphism_family_distance m a a - (E.Z ^ k')⁻¹ ≤ inner_product_form Φ (E.eval_S a E.top A₁) →
      automorphism_family_distance m a a - (E.Z ^ k')⁻¹ ≤ inner_product_form Φ (E.eval_S a E.top A₂) →
      E.approximation_property_diophantine_approximation_main_10 m r (E.Z ^ k)⁻¹ a := by
  intro κ k
  obtain ⟨c₁, hS⟩ := crt_combining_and_approximation_framework.main_counting_bound_crt_combining_and_approximation_framework (L := L) κ (2 * k + 4)
  obtain ⟨c₂, hN⟩ := crt_combining_and_approximation_framework.single_var_weight_sq_bound (L := L)
  obtain ⟨c₃, h_family_bound⟩ := crt_combining_and_approximation_framework.multi_var_weight_bound (L := L)
  obtain ⟨c₄, hG⟩ := crt_combining_and_approximation_framework.exists_cubic_bound_on_automorphism_distance (L := L)
  obtain ⟨h_witness_20, hF⟩ := crt_combining_and_approximation_framework.existence_of_threshold_c_top (L := L)
  obtain ⟨c₆, hA⟩ := crt_combining_and_approximation_framework.approximation_error_bound_crt_combining_and_approximation_framework (L := L)
  obtain ⟨c7_nonneg, h_has_fderiv_2⟩ := crt_combining_and_approximation_framework.absorption_crt_combining_and_approximation_framework (L := L)
  obtain ⟨h_c, hUp⟩ := crt_combining_and_approximation_framework.preservation_triple (L := L)
  obtain ⟨lam_times_minkowski_nonneg, extension_defect⟩ := crt_combining_and_approximation_framework.preservation_pair (L := L)
  obtain ⟨h_gap_exceeds, h_nonzero_3⟩ := crt_combining_and_approximation_framework.indep_add_mem (L := L)
  obtain ⟨approximation_2, hT⟩ := crt_combining_and_approximation_framework.main_approximation_existence_crt_combining_and_approximation_framework (L := L)
  refine ⟨2 * k + 4, c₁ + c₂ + c₃ + c₄ + h_witness_20 + c₆ + c7_nonneg + h_c + lam_times_minkowski_nonneg + h_gap_exceeds + approximation_2 + (4 * k + κ + 20), ?_⟩
  intro E hE m r a ν _ _ b q _ is_bounded_element_bounded_integer_matrix_constructions Ê H₁ H₂ A₁ A₂ Φ hν hm1 witt_map_eq hmn ha hr hb hU hA₁ hA₂ hp₁ hp₂ hΦ hi₁ hi₂
  have ok : ∀ c' : ℕ, c' ≤ c₁ + c₂ + c₃ + c₄ + h_witness_20 + c₆ + c7_nonneg + h_c + lam_times_minkowski_nonneg + h_gap_exceeds + approximation_2 + (4 * k + κ + 20) →
      E.valid_encoding_structure_conditional_midpoint_protocol c' := fun c' h => main_structure_spectral_character_approximation.valid_encoding_structure_conditional_midpoint_protocol.mono h hE
  obtain ⟨hU', h_cubic, projection_property, approximation_bound_6, hUX⟩ := crt_combining_and_approximation_framework.projections hU
  have h_good_regime : E.parameter_size_constraints_complexity_degree_bounds m a E.top := hF E (ok _ (by omega)) m a hm1 hmn witt_map_eq ha
  have hu₁ := extension_defect E (ok _ (by omega)) r Ê H₁ hr projection_property
  have hu₂ := extension_defect E (ok _ (by omega)) r Ê H₂ hr approximation_bound_6
  have h_exists_14 := hA E (ok _ (by omega)) m r a Ê H₁ A₁ h_good_regime hr projection_property hA₁ hp₁
  have h_lift_bound := hA E (ok _ (by omega)) m r a Ê H₂ A₂ h_good_regime hr approximation_bound_6 hA₂ hp₂
  have hn₁ := hN E (ok _ (by omega)) m E.top a (E.lift_mod_n r Ê H₁ E.top) h_good_regime hu₁
  have hn₂ := hN E (ok _ (by omega)) m E.top a (E.lift_mod_n r Ê H₂ E.top) h_good_regime hu₂
  have hfix := h_nonzero_3 E (ok _ (by omega)) m r a Ê H₁ H₂ h_good_regime hr h_cubic
  have h_norm_bound_13 := hS E (ok _ (by omega)) m b q is_bounded_element_bounded_integer_matrix_constructions (fun ω => (Ê ω, H₁ ω, H₂ ω)) _ hν hb hU' hfix
  have hnR := h_family_bound E (ok _ (by omega)) m b q is_bounded_element_bounded_integer_matrix_constructions hb hUX
  have gram_det_result := hG E (ok _ (by omega)) m a ha witt_map_eq
  have one_point_weighted_sum_probabilistic_independence_bounds : 100 ≤ E.Z := E.lower_bound_z
  have jac_det_field : 1 ≤ E.Z := by linarith
  have h_degree_le_n : E.Z ^ (4 * k + κ + 20) ≤ E.sc.T := (ok _ (by omega)).2.1
  have monic_mapped : (E.Z ^ k) ^ 2 * E.Z ^ 4 = E.Z ^ (2 * k + 4) := by ring
  have analytic_approx : ((E.Z ^ k) ^ 2 * E.Z ^ 4) ^ 2 ≤ E.sc.T := by
    rw [monic_mapped, ← pow_mul]
    exact (pow_le_pow_right₀ jac_det_field (by omega)).trans h_degree_le_n
  have iterated_tower_bounds_2 : (E.Z ^ k) ^ 2 * E.Z ^ 4 * E.Z ^ κ * E.Z ^ 2 ≤ E.sc.T := by
    rw [monic_mapped, ← pow_add, ← pow_add]
    exact (pow_le_pow_right₀ jac_det_field (by omega)).trans h_degree_le_n
  have hR : norm_from_origin (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 b q is_bounded_element_bounded_integer_matrix_constructions)) ≤ E.Z ^ κ * (E.Z * E.sc.T) :=
    hnR.trans (mul_le_mul_of_nonneg_right hν (mul_nonneg (by linarith) (le_trans (pow_nonneg (by linarith) _) h_degree_le_n)))
  rw [← monic_mapped] at hΦ hi₁ hi₂ h_norm_bound_13
  have h_approx_bound_11 := crt_combining_and_approximation_framework.close_points_bound one_point_weighted_sum_probabilistic_independence_bounds (one_le_pow₀ jac_det_field) (one_le_pow₀ jac_det_field) analytic_approx iterated_tower_bounds_2 gram_det_result hn₁ hn₂
    hΦ hi₁ hi₂ h_exists_14 h_lift_bound hR h_norm_bound_13
  have h_lift_preserves_pair := hUp E (ok _ (by omega)) r Ê H₁ H₂ hr h_cubic
  refine hT E (ok _ (by omega)) m r _ a h_good_regime (E.lift_mod_n r Ê H₁ E.top) H₂ h_lift_preserves_pair ?_
  rw [h_has_fderiv_2 E (ok _ (by omega)) r Ê H₁ H₂ hr]
  exact h_approx_bound_11

end spectral_character_approximation.main_structure_spectral_character_approximation

end
