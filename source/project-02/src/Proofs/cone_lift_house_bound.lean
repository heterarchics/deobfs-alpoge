import Proofs.valuation_ring_extension_2

noncomputable section

open MvPolynomial bounded_height_framework.V bounded_height_framework.V.extended_scheme_height_properties NumberField
open bounded_height_framework.schneider_transcendence_height.valuation_ring_hom_properties bounded_height_framework.schneider_transcendence_height.transcendence_basis_valuation_composition

namespace bounded_height_framework.height_valuation_transfer

theorem cone_lift_house_bound_main : reduction_data_structure_linear_recurrence_and_polynomial_bounds := by
  classical
  intro L K _ _ _ X Δ F N _ _ _ _ s π y T w hc hC hπ h_ih_result_5 hT
  obtain ⟨existence_special_eigenvector, a, ha, h_extra_44⟩ := hC
  intro j b l hl hx hr he hlt
  dsimp only [delta_structure.repackage_diophantine_tuple] at hl hr he hlt ⊢
  obtain ⟨O, hO⟩ := schneider_transcendence_height.main_result_212 F N π w.1 (fun a c => w.add_le a c)
  have hsub : ∀ a ∈ O, a ∈ π.A := fun a ha => valuation_subring_membership_implies_adjoin_membership hπ w.1 O hO ha
  have val_le_one_imp_mem : ∀ a ∈ π.A, w (π.val a) ≤ 1 → a ∈ O := fun a ha h => (hO a ha).1.2 h
  have h_w_bound : ∀ a ∈ O, w (π.val a) ≤ 1 := fun a ha => (hO a (hsub a ha)).1.1 ha
  have h_valuation_bound_8 : ∀ a, O.valuation a < 1 → w (π.val a) < 1 := fun a ha =>
    (hO a (hsub a ((O.valuation_le_one_iff a).1 ha.le))).2.1 ha
  have hyb : y b ≠ 0 := hc.map_ne_zero_2 existence_special_eigenvector.1 b fun i => (comp_domain_mem_iff.1 (hx i).1).1
  have h_ratio_in_oval : ∀ i, y i / y b ∈ O := fun i => by
    obtain ⟨hm, h_bound_67⟩ := hx i
    rw [← (hc.val_of_x i b hyb).2]
    exact val_le_one_imp_mem _ (comp_domain_mem_iff.1 hm).2 (by rwa [comp_val_apply] at h_bound_67)
  have hE : ∀ l', aeval X.x (Δ.eqn j l') / X.x b ^ Δ.deg j ∈ s.A ∧
      s.val (aeval X.x (Δ.eqn j l') / X.x b ^ Δ.deg j) = a j l' / y b ^ Δ.deg j := fun l' =>
    hc.valuation_extension_poly_over_power (Δ.homogeneous j l') b hyb (h_ih_result_5 j l') (ha j l')
  obtain ⟨transcendence_linear_dependence_from_unique_derivation, h_mem_iff_witness⟩ := comp_domain_mem_iff.1 he
  rw [comp_val_apply] at hlt ⊢
  have hvu : O.valuation (s.val (aeval X.x (Δ.eqn j l) / X.x b ^ Δ.deg j)) < 1 := (hO _ h_mem_iff_witness).2.2 hlt
  have h_j_bound_5 : ∀ l', O.valuation (a j l' / y b ^ Δ.deg j) < 1 := by
    intro l'
    obtain ⟨hrm, hrw⟩ := hr l'
    obtain ⟨hr1, norm_inv_two_real_le_one⟩ := comp_domain_mem_iff.1 hrm
    have h_inv_two_real_le_one := val_le_one_imp_mem _ norm_inv_two_real_le_one (by rwa [comp_val_apply] at hrw)
    have heq : aeval X.x (Δ.eqn j l') / X.x b ^ Δ.deg j =
        aeval X.x (Δ.eqn j l') / aeval X.x (Δ.eqn j l) * (aeval X.x (Δ.eqn j l) / X.x b ^ Δ.deg j) := by
      rw [div_mul_div_cancel₀ hl]
    rw [← (hE l').2, heq, valuation_val_mul s hr1 transcendence_linear_dependence_from_unique_derivation, map_mul]
    exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 h_inv_two_real_le_one)).trans_lt hvu
  rcases h_extra_44 O (fun c h_case => val_le_one_imp_mem c (hT c h_case).1 (hT c h_case).2) j b hyb h_ratio_in_oval with
    ⟨l', hl'⟩ | ⟨x', h_x_prime_exists, h_x_exists_3⟩
  · exact absurd hl' (not_le.2 (h_j_bound_5 l'))
  have h_applied_3 := h_x_exists_3 l
  rw [← (hE l).2] at h_applied_3
  set u := s.val (aeval X.x (Δ.eqn j l) / X.x b ^ Δ.deg j) with hu_def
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

end bounded_height_framework.height_valuation_transfer
