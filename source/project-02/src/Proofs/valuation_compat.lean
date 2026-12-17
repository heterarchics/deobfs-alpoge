import Proofs.valuation_composition_2
import Proofs.place_norm_bounds

noncomputable section

open MvPolynomial bounded_height_framework.V bounded_height_framework.V.extended_scheme_height_properties NumberField Module Height

namespace bounded_height_framework.schneider_transcendence_height.transcendence_basis_valuation_composition

open bounded_height_framework.schneider_transcendence_height.valuation_ring_hom_properties

section height_valuation_transfer

variable {k K F E : Type} [Field k] [Field K] [Algebra k K] [Field F] [Algebra k F] [Field E]

theorem aeval_quotient_valuation_compatibility {M : ℕ} (s : pointed_stalk_hom K F) (hk : ∀ a : k, s.val (algebraMap k K a) = algebraMap k F a)
    (x : Fin (M + 1) → K) (y : Fin (M + 1) → F) (hx : ∀ i, x i ∈ s.A ∧ y i = y 0 * s.val (x i)) (hy0 : y 0 ≠ 0)
    {b : Fin (M + 1)} (hb : (x b)⁻¹ ∈ s.A) {Q : MvPolynomial (Fin (M + 1)) k} {n : ℕ} (hQ : Q.IsHomogeneous n) :
    aeval x Q / x b ^ n ∈ s.A ∧ aeval y Q / y b ^ n = s.val (aeval x Q / x b ^ n) := by
  obtain ⟨hm, frame_derivative_formula⟩ := comp_valuation_aeval_homogeneous s hk x y hx hQ
  have hinv : (x b ^ n)⁻¹ ∈ s.A := by
    rw [← inv_pow]
    exact pow_mem hb n
  refine ⟨by rw [div_eq_mul_inv]; exact mul_mem hm hinv, ?_⟩
  have hyb : y b ^ n = y 0 ^ n * s.val (x b) ^ n := by rw [(hx b).2, mul_pow]
  rw [embedding_commutes_with_rational_function s hm (pow_mem (hx b).1 n) hinv, ring_hom_preserves_pow_discriminant_height_main s (hx b).1, frame_derivative_formula, hyb, mul_div_mul_left _ _ (pow_ne_zero n hy0)]

theorem valuation_subring_membership_implies_adjoin_membership {π : pointed_stalk_hom F E} (hπ : dominates_or_invertible π) (w : AbsoluteValue E ℝ) (O : ValuationSubring F)
    (hO : ∀ a ∈ π.A, (a ∈ O ↔ w (π.val a) ≤ 1) ∧ (O.valuation a < 1 ↔ w (π.val a) < 1)) {a : F} (ha : a ∈ O) :
    a ∈ π.A := by
  by_contra hna
  rcases hπ a with h | ⟨h1, h2⟩
  · exact hna h
  have ha0 : a ≠ 0 := fun h0 => hna (h0 ▸ zero_mem _)
  have hlt : O.valuation a⁻¹ < 1 := (hO a⁻¹ h1).2.2 (by rw [h2, map_zero]; exact zero_lt_one)
  have hle : O.valuation a ≤ 1 := (O.valuation_le_one_iff a).2 ha
  have house_one_le_one_house_function_and_theta_polynomials : O.valuation a * O.valuation a⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ ha0, map_one]
  have H_product_rule : O.valuation a * O.valuation a⁻¹ < 1 := (mul_le_of_le_one_left' hle).trans_lt hlt
  rw [house_one_le_one_house_function_and_theta_polynomials] at H_product_rule
  exact lt_irrefl _ H_product_rule

variable [NumberField E]

theorem valuation_bound_composition (index_to_variable : valuation_order_nonnegativity) {Y : auxiliary_polynomial_system_height_bound_transcendence k K} (Δ : delta_structure Y) (s : pointed_stalk_hom K F) {π : pointed_stalk_hom F E}
    (hπ : dominates_or_invertible π) (y : Fin (Y.M + 1) → F) (T : Finset F)
    (hk : ∀ a : k, s.val (algebraMap k K a) = algebraMap k F a)
    (hy : ∀ i, Y.x i ∈ s.A ∧ y i = y 0 * s.val (Y.x i)) (hy0 : y 0 ≠ 0) (inv_in_set_2 : ∀ i, (Y.x i)⁻¹ ∈ s.A)
    (hT : ∀ c ∈ T, c ∈ π.A) (hc : Δ.valuation_subring_condition_schneider_transcendence_height T y)
    (w : FinitePlace E) (hw : ∀ c ∈ T, w (π.val c) ≤ 1) : Δ.degree_preservation_with_transcendental (comp π s) w := by
  intro j b l hl hx hr he hlt
  obtain ⟨O, hO⟩ := index_to_variable F E π w.1 (fun a c => w.add_le a c)
  have hsub : ∀ a ∈ O, a ∈ π.A := fun a ha => valuation_subring_membership_implies_adjoin_membership hπ w.1 O hO ha
  have val_le_one_imp_mem : ∀ a ∈ π.A, w (π.val a) ≤ 1 → a ∈ O := fun a ha h => (hO a ha).1.2 h
  have h_w_bound : ∀ a ∈ O, w (π.val a) ≤ 1 := fun a ha => (hO a (hsub a ha)).1.1 ha
  have h_valuation_bound_8 : ∀ a, O.valuation a < 1 → w (π.val a) < 1 := fun a ha =>
    (hO a (hsub a ((O.valuation_le_one_iff a).1 ha.le))).2.1 ha
  have hxb := hy b
  have h_val_nonzero_6 : s.val (Y.x b) ≠ 0 := ring_hom_invertible_nonzero s hxb.1 (inv_in_set_2 b) (Y.x_ne b)
  have hyb : y b ≠ 0 := by
    rw [hxb.2]
    exact mul_ne_zero hy0 h_val_nonzero_6
  have h_ratio_in_oval : ∀ i, y i / y b ∈ O := fun i => by
    obtain ⟨hm, h_bound_67⟩ := hx i
    have complex_sign_to_zmod2 : y i / y b = s.val (Y.x i / Y.x b) := by
      rw [embedding_commutes_with_rational_function s (hy i).1 hxb.1 (inv_in_set_2 b), (hy i).2, hxb.2, mul_div_mul_left _ _ hy0]
    rw [complex_sign_to_zmod2]
    exact val_le_one_imp_mem _ (comp_domain_mem_iff.1 hm).2 (by rwa [comp_val_apply] at h_bound_67)
  have hE : ∀ l', aeval Y.x (Δ.eqn j l') / Y.x b ^ Δ.deg j ∈ s.A ∧
      aeval y (Δ.eqn j l') / y b ^ Δ.deg j = s.val (aeval Y.x (Δ.eqn j l') / Y.x b ^ Δ.deg j) := fun l' =>
    aeval_quotient_valuation_compatibility s hk Y.x y hy hy0 (inv_in_set_2 b) (Δ.homogeneous j l')
  obtain ⟨transcendence_linear_dependence_from_unique_derivation, h_mem_iff_witness⟩ := comp_domain_mem_iff.1 he
  rw [comp_val_apply] at hlt ⊢
  have hvu : O.valuation (s.val (aeval Y.x (Δ.eqn j l) / Y.x b ^ Δ.deg j)) < 1 := (hO _ h_mem_iff_witness).2.2 hlt
  have h_j_bound_5 : ∀ l', O.valuation (aeval y (Δ.eqn j l') / y b ^ Δ.deg j) < 1 := by
    intro l'
    obtain ⟨hrm, hrw⟩ := hr l'
    obtain ⟨hr1, norm_inv_two_real_le_one⟩ := comp_domain_mem_iff.1 hrm
    have h_inv_two_real_le_one := val_le_one_imp_mem _ norm_inv_two_real_le_one (by rwa [comp_val_apply] at hrw)
    have heq : aeval Y.x (Δ.eqn j l') / Y.x b ^ Δ.deg j =
        aeval Y.x (Δ.eqn j l') / aeval Y.x (Δ.eqn j l) * (aeval Y.x (Δ.eqn j l) / Y.x b ^ Δ.deg j) := by
      rw [div_mul_div_cancel₀ hl]
    rw [(hE l').2, heq, valuation_val_mul s hr1 transcendence_linear_dependence_from_unique_derivation, map_mul]
    exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 h_inv_two_real_le_one)).trans_lt hvu
  rcases hc O (fun c h_case => val_le_one_imp_mem c (hT c h_case) (hw c h_case)) j b hyb h_ratio_in_oval with ⟨l', hl'⟩ | ⟨x', h_x_prime_exists, h_x_exists_3⟩
  · exact absurd hl' (not_le.2 (h_j_bound_5 l'))
  have h_applied_3 := h_x_exists_3 l
  rw [(hE l).2] at h_applied_3
  set u := s.val (aeval Y.x (Δ.eqn j l) / Y.x b ^ Δ.deg j) with hu_def
  have h_pos_zero_two := Δ.system_positive_at_index
  have h_val_pow_lt_one : O.valuation x' ^ Δ.level < 1 := pow_lt_one₀ zero_le h_x_prime_exists h_pos_zero_two.ne'
  rcases Nat.eq_zero_or_pos (Δ.weight j) with hw0 | h_ne_zero_8
  · rw [hw0, pow_zero] at h_applied_3
    exact absurd h_applied_3 (not_le.2 h_val_pow_lt_one)
  have h_x_in_o : x' ∈ O := (O.valuation_le_one_iff x').1 h_x_prime_exists.le
  have h_sub_instance := hsub x' h_x_in_o
  have hwx' := finite_place_small_value_bound_valuation_ring_hom_properties_7 w (h_valuation_bound_8 x' h_x_prime_exists)
  have key : w (π.val u) ^ Δ.weight j ≤ w (π.val x') ^ Δ.level := by
    by_cases hx0 : x' = 0
    · have cons_le_sum_pairs : O.valuation u = 0 := by
        rw [hx0, map_zero, zero_pow h_pos_zero_two.ne'] at h_applied_3
        exact (pow_eq_zero_iff h_ne_zero_8.ne').1 (le_antisymm h_applied_3 zero_le)
      rw [(Valuation.zero_iff _).1 cons_le_sum_pairs, val_at_zero_is_zero, map_zero, zero_pow h_ne_zero_8.ne']
      exact pow_nonneg (apply_nonneg w _) _
    have h_x_prime_pow_ne_zero : x' ^ Δ.level ≠ 0 := pow_ne_zero _ hx0
    have h_ratio_in_o_2 : u ^ Δ.weight j / x' ^ Δ.level ∈ O := by
      rw [← O.valuation_le_one_iff, map_div₀, map_pow, map_pow]
      exact div_le_one_of_le₀ h_applied_3 zero_le
    have hq := hsub _ h_ratio_in_o_2
    calc w (π.val u) ^ Δ.weight j = w (π.val (u ^ Δ.weight j)) := by rw [ring_hom_preserves_pow_discriminant_height_main π h_mem_iff_witness, map_pow]
      _ = w (π.val (u ^ Δ.weight j / x' ^ Δ.level)) * w (π.val x') ^ Δ.level := by
          conv_lhs => rw [← div_mul_cancel₀ (u ^ Δ.weight j) h_x_prime_pow_ne_zero]
          rw [valuation_val_mul π hq (pow_mem h_sub_instance _), ring_hom_preserves_pow_discriminant_height_main π h_sub_instance, map_mul, map_pow]
      _ ≤ 1 * w (π.val x') ^ Δ.level :=
          mul_le_mul_of_nonneg_right (h_w_bound _ h_ratio_in_o_2) (pow_nonneg (apply_nonneg w _) _)
      _ = _ := one_mul _
  have hN : (0 : ℝ) < Ideal.absNorm w.maximalIdeal.asIdeal := lt_trans zero_lt_one (finite_place_abs_norm_gt_one w)
  calc w (π.val u) ^ Δ.weight j * (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ^ Δ.level ≤
        ((Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹) ^ Δ.level *
          (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ^ Δ.level :=
        mul_le_mul_of_nonneg_right (key.trans (pow_le_pow_left₀ (apply_nonneg w _) hwx' _)) (by positivity)
    _ = 1 := by rw [← mul_pow, inv_mul_cancel₀ hN.ne', one_pow]

end height_valuation_transfer

end bounded_height_framework.schneider_transcendence_height.transcendence_basis_valuation_composition
