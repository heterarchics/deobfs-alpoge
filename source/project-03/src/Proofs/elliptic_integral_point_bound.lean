module
public import Proofs.integral_point_height_bounds
public import Proofs.iterate_growth_bounds

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.Integral
open NumberField Height Module Polynomial diophantine_approximation_height_bounds bounded_height_framework.V.algebraic_independence_bounding valuation_height_bounds_3.matrix_filtration_data valuation_height_bounds_3.heights_valuations_kahler

theorem elliptic_curve_integral_point_bound (filtration_shift_parameters : point_height_inequality) (sum : small_height_point_existence) {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G)
    (facts : discriminant_and_height_bound G) (fibre : degree_constrained_height_bound G) (d H : ℕ) {K : Type} [Field K] [NumberField K]
    (a b c : K) (S : Set K) (T : Set (K × K)) (W : ℝ) (hd : finrank ℚ K ≤ d) (hc : c ≠ 0) (h_card_mul_le : ht c ≤ H)
    (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) (hS : IntermediateField.adjoin ℚ S = ⊤) (hW : 0 ≤ W)
    (h_holomorphic_inv : ∀ z ∈ S, ht z ≤ 10100 * (1 + W) + H) (hab : ht a + ht b ≤ 10100 * (1 + W))
    (hT : ∀ p ∈ T, p.2 ^ 2 = p.1 ^ 3 + a * p.1 + b ∧ W ≤ normalized_log_height_integral_point_heights a b p.1 ∧ ∀ w : FinitePlace K, w 6 = 1 →
      w c = 1 → w a ≤ 1 → w b ≤ 1 → w (4 * a ^ 3 + 27 * b ^ 2) = 1 → w p.1 ≤ 1) :
    T.encard ≤ integral_bound_function G d H := by
  obtain ⟨hmono, approx_comap_prop⟩ := hG
  obtain ⟨hdisc, h_disc⟩ := facts K
  set k : ℕ := 40400 * (G d + 1) with hk
  set g : ℕ := 10 ^ 4 * (k + 1) with hg
  set B : ℕ := 25 + 6 * H + 4 * G g with hB
  set hensel_lift_main : ℕ := G d * (1 + 10100 * (1 + B) + H) with h_sum_le_height
  set box : ℕ := 100 * (1 + 10100 * (1 + B) + (10100 * (1 + B) + H + 2 * hensel_lift_main + 2 * G g + 10)) with height_product_bound_height_invariance_and_dependence
  have hbound : integral_bound_function G d H = 2 * G g + 20 + G (d + box) ^ 2 := rfl
  rw [hbound]
  set d' := finrank ℚ K
  set D : ℝ := Real.log |(discr K : ℝ)|
  have alternative_bound_from_bundle_holds : ∀ x : K, 0 ≤ ht x := fun x => div_nonneg (zero_le_logHeight₁ x) (Nat.cast_nonneg _)
  have hD0 : 0 ≤ D := by
    apply Real.log_nonneg
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  have d_hyp : d < G d := by
    have h1 : d + 2 ≤ (d + 2) ^ (d + 2) := Nat.le_self_pow (by omega) _
    have h2 := approx_comap_prop d
    omega
  have h_k_le_g : k ≤ g := by
    have h4 : (10 : ℕ) ^ 4 = 10000 := by norm_num
    rw [hg, h4]
    omega
  have hQ : d' ≤ g := by omega
  have h_differentiable_at : (0 : ℝ) ≤ G d := Nat.cast_nonneg _
  have nonneg_cast : (0 : ℝ) ≤ G g := Nat.cast_nonneg _
  have h_alg_indep_apply : (0 : ℝ) ≤ H := Nat.cast_nonneg _
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg _
  have h_k_le_d : (k : ℝ) + 1 = 40400 * ((G d : ℝ) + 1) + 1 := by rw [hk]; push_cast; ring
  have h_g_le_n_3 : (g : ℝ) + 1 = 10 ^ 4 * ((k : ℝ) + 1) + 1 := by rw [hg]; push_cast; ring
  have h_cast_le_4 : ((G d' : ℕ) : ℝ) ≤ G d := Nat.cast_le.mpr (hmono hd)
  have h_log_height_nonneg_4 : (0 : ℝ) ≤ 10100 * (1 + W) + H := by positivity
  have hDX : D ≤ G d * (1 + (10100 * (1 + W) + H)) :=
    (hdisc S _ hS h_log_height_nonneg_4 h_holomorphic_inv).trans (mul_le_mul_of_nonneg_right h_cast_le_4 (by linarith))
  have h_one_le_t_pow : ∀ p ∈ T, p.2 ^ 2 = p.1 ^ 3 + a * p.1 + b ∧ ∀ w : FinitePlace K, w 6 = 1 → w c = 1 → w a ≤ 1 →
      w b ≤ 1 → w (4 * a ^ 3 + 27 * b ^ 2) = 1 → w p.1 ≤ 1 := fun p hp => ⟨(hT p hp).1, (hT p hp).2.2⟩
  have h_card_avoidance : ∀ T' ⊆ T, ((2 * G g + 20 : ℕ) : ℕ∞) < T'.encard → ∃ p ∈ T', normalized_log_height_integral_point_heights a b p.1 ≤
      (ht a + ht b + ht c) / ((k : ℝ) + 1) + 2 * max 0 (D / ((g : ℝ) + 1) + G g) + 10 :=
    fun T' hsub hlt => sum G (fun e f => f ≤ e) (fun e _ L => L / (e + 1) + G e) fibre k K a b c T' hQ hc hΔ
      (fun p hp => h_one_le_t_pow p (hsub hp)) hlt
  clear_value box hensel_lift_main B g k D
  rcases le_or_gt T.encard ((2 * G g + 20 : ℕ) : ℕ∞) with h1 | h1
  · exact h1.trans (Nat.cast_le.mpr (Nat.le_add_right _ _))
  obtain ⟨p, hp, hwp⟩ := h_card_avoidance T subset_rfl h1
  have implies_sum_bounds : W ≤ normalized_log_height_integral_point_heights a b p.1 := (hT p hp).2.1
  have h_lower_bound_21 : (40400 : ℝ) ≤ (k : ℝ) + 1 := by rw [h_k_le_d]; nlinarith
  have from_membership : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith
  have hA1 : (ht a + ht b + ht c) / ((k : ℝ) + 1) ≤ (1 + W) / 4 + H := by
    rw [div_le_iff₀ (by linarith)]
    have e1 : (1 + W) / 4 * 40400 ≤ (1 + W) / 4 * ((k : ℝ) + 1) := mul_le_mul_of_nonneg_left h_lower_bound_21 (by linarith)
    have e2 : (H : ℝ) * 1 ≤ H * ((k : ℝ) + 1) := mul_le_mul_of_nonneg_left from_membership h_alg_indep_apply
    nlinarith
  have h_growth_2 : 404000000 * ((G d : ℝ) + 1) ≤ (g : ℝ) + 1 := by rw [h_g_le_n_3, h_k_le_d]; nlinarith
  have hA2 : D / ((g : ℝ) + 1) ≤ (1 + W) / 8 + 1 + H := by
    rw [div_le_iff₀ (by linarith)]
    have e1 : ((1 + W) / 8 + 1 + H) * (404000000 * ((G d : ℝ) + 1)) ≤ ((1 + W) / 8 + 1 + H) * ((g : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left h_growth_2 (by linarith)
    nlinarith [mul_nonneg h_differentiable_at hW, mul_nonneg h_differentiable_at h_alg_indep_apply]
  have hmax : max 0 (D / ((g : ℝ) + 1) + G g) ≤ (1 + W) / 8 + 1 + H + G g :=
    max_le (by linarith) (by linarith)
  have h_b_le_c_n : ((B : ℕ) : ℝ) = 25 + 6 * H + 4 * G g := by rw [hB]; push_cast; ring
  have coeff_sum_bounded : W ≤ B := by rw [h_b_le_c_n]; linarith
  have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg _
  have h_theta_eq_2 : ((hensel_lift_main : ℕ) : ℝ) = G d * (1 + 10100 * (1 + (B : ℝ)) + H) := by rw [h_sum_le_height]; push_cast; ring
  have h_le_bound : D ≤ hensel_lift_main := by
    rw [h_theta_eq_2]
    refine hDX.trans (mul_le_mul_of_nonneg_left ?_ h_differentiable_at)
    linarith
  have h_ht_sum_bound : ht a + ht b ≤ 10100 * (1 + (B : ℝ)) := hab.trans (by linarith)
  set B₂ : ℝ := 10100 * (1 + (B : ℝ)) + H + 2 * hensel_lift_main + 2 * G g + 10 with hB₂
  set T₂ : Set (K × K) := {q ∈ T | B₂ < normalized_log_height_integral_point_heights a b q.1}
  have t_card_le : T₂.encard ≤ ((2 * G g + 20 : ℕ) : ℕ∞) := by
    by_contra hlt
    obtain ⟨q, hq, hwq⟩ := h_card_avoidance T₂ (fun q hq => hq.1) (not_le.mp hlt)
    have e1 : (ht a + ht b + ht c) / ((k : ℝ) + 1) ≤ ht a + ht b + ht c :=
      div_le_self (by linarith [alternative_bound_from_bundle_holds a, alternative_bound_from_bundle_holds b, alternative_bound_from_bundle_holds c]) from_membership
    have e2 : D / ((g : ℝ) + 1) ≤ D := div_le_self hD0 (by linarith)
    have eval_rename_sum_inr_eq_aeval_map : max 0 (D / ((g : ℝ) + 1) + G g) ≤ hensel_lift_main + G g := max_le (by positivity) (by linarith)
    have bounded_rational_projection_from_linear_map := hq.2
    linarith
  have h_box_eq : ((box : ℕ) : ℝ) = 100 * (1 + 10100 * (1 + (B : ℝ)) + B₂) := by
    rw [height_product_bound_height_invariance_and_dependence, hB₂]; push_cast; ring
  set index_type_sum_product : Set K := {x | ht x ≤ ((box : ℕ) : ℝ)}
  have hsub : T ⊆ T₂ ∪ index_type_sum_product ×ˢ index_type_sum_product := by
    intro q hq
    by_cases h_det_norm_lower_bound : B₂ < normalized_log_height_integral_point_heights a b q.1
    · exact Or.inl ⟨hq, h_det_norm_lower_bound⟩
    · have hle := not_lt.mp h_det_norm_lower_bound
      have h2 := (filtration_shift_parameters K a b q.1 q.2 (hT q hq).1 hΔ).1
      have h3 : ht q.1 + ht q.2 ≤ ((box : ℕ) : ℝ) := by rw [h_box_eq]; linarith
      have height_zero_one_bound := alternative_bound_from_bundle_holds q.1
      have h_height_bound_23 := alternative_bound_from_bundle_holds q.2
      exact Or.inr ⟨show ht q.1 ≤ ((box : ℕ) : ℝ) by linarith, show ht q.2 ≤ ((box : ℕ) : ℝ) by linarith⟩
  have h_encard_bound_6 : index_type_sum_product.encard ≤ G (d + box) :=
    (h_disc box).trans (Nat.cast_le.mpr (hmono (by omega)))
  calc T.encard ≤ T₂.encard + (index_type_sum_product ×ˢ index_type_sum_product).encard := (Set.encard_mono hsub).trans (Set.encard_union_le _ _)
    _ ≤ ((2 * G g + 20 : ℕ) : ℕ∞) + (G (d + box) : ℕ∞) * G (d + box) := by
      rw [Set.encard_prod]
      gcongr
    _ = _ := by push_cast; ring

end valuation_height_bounds_3.Integral
