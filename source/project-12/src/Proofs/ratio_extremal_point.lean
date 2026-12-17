import Proofs.valuation_sign_approximation
import Proofs.valuation_power_bound
import Proofs.derivation_valuation
import Proofs.ordered_group_inequalities

noncomputable section
namespace bounded_height_framework.valuation_derivation_core
open Classical bounded_height_framework.derivation_valuation_complex bounded_height_framework.valuation_derivation_framework

theorem half_pow_eq_pow_of_mul (q : ℝ) (n m : ℕ) (h : q * n = m) : pair_lift_map q ^ n = (1 / 2) ^ m := by
  rw [pair_lift_map, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), neg_mul, h, Real.rpow_neg (by norm_num),
    Real.rpow_natCast, one_div, inv_pow]

theorem ratio_well_defined : h_permutation_agree.ratio_well_defined_under_hypotheses := by
  intro K F _ _ _ _ _ _ D a ζ B C X L i h2 hζ hD hC hS hM hB ideal_containment_hyp hN hR h_module_ext h_c_le_t formally_smooth hcyc
  haveI : CharZero F := (RingHom.charZero_iff (algebraMap K F).injective).1 inferInstance
  have h_zeta_ne_zero : (algebraMap K F ζ) ^ 8 = -1 := by rw [← map_pow, hζ, map_neg, map_one]
  have h_zeta_norm : ‖ζ‖ = 1 := by
    have e := congrArg norm hζ
    rw [norm_pow, norm_neg, norm_one] at e
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg ζ) (by norm_num)).1 e
  have z0 : ζ ≠ 0 := fun z => by rw [z, norm_zero] at h_zeta_norm; exact zero_ne_one h_zeta_norm
  obtain ⟨p, q, ε, p0, q0, ε0, h_n_le_pow, e0, e1, ratio_bilinear_derivation_difference⟩ : ∃ (p q : Fin 4) (ε : K), p ≠ 0 ∧ q ≠ 0 ∧ ε ≠ 0 ∧
      ‖ε‖ = 1 ∧ valuation_family_main_theorem.flat_case_split (algebraMap K F ζ) i a 0 = a 0 ∧
      valuation_family_main_theorem.flat_case_split (algebraMap K F ζ) i a 1 = algebraMap K F ε * a p ∧
      valuation_family_main_theorem.flat_case_split (algebraMap K F ζ) i a 3 = algebraMap K F ε * a q := by
    fin_cases i
    · exact ⟨1, 3, 1, by decide, by decide, one_ne_zero, norm_one, rfl, by simp [valuation_family_main_theorem.flat_case_split], by simp [valuation_family_main_theorem.flat_case_split]⟩
    · exact ⟨2, 3, 1, by decide, by decide, one_ne_zero, norm_one, rfl, by simp [valuation_family_main_theorem.flat_case_split], by simp [valuation_family_main_theorem.flat_case_split]⟩
    · exact ⟨3, 1, ζ, by decide, by decide, z0, h_zeta_norm, rfl, by simp [valuation_family_main_theorem.flat_case_split], by simp [valuation_family_main_theorem.flat_case_split]⟩
  set b := valuation_family_main_theorem.flat_case_split (algebraMap K F ζ) i a with hb
  have valuation_sub_le_valuation_derivation_core : valuation_family_main_theorem.sub_equiv_inductive D b := by
    have h := (h_module_ext K F D (C.S C.root).base_valuation (C.S C.root).δ0 a (algebraMap K F ζ) (by simpa using (C.S C.root).small)
      (C.S C.root).alpha_idempotent_on_projection h_zeta_ne_zero hS (i, false)).1
    simpa [valuation_family_main_theorem.permuted_b, valuation_family_main_theorem.conditional_swap] using h
  have and_of_pred : ∀ j, a j ≠ 0 := hS.ne
  have h_alg_map_ne_zero_4 : algebraMap K F ε ≠ 0 := (map_ne_zero _).2 ε0
  have dist_u1_n1 : b 1 / b 3 = a p * (a q)⁻¹ := by rw [e1, ratio_bilinear_derivation_difference, mul_div_mul_left _ _ h_alg_map_ne_zero_4, div_eq_mul_inv]
  obtain ⟨u, hu, hu0⟩ := valuation_sign_and_approximation.existence_of_small_valuation hD (valuation_sub_le_valuation_derivation_core.ne 3) (valuation_sub_le_valuation_derivation_core.coprime_quadruple_derivative_nonzero 0 3 (by decide))
  have valuation_of_nonzero_ne_zero : ∀ (v : Valuation F Γ) j, v (a j) ≠ 0 := fun v j => (Valuation.ne_zero_iff v).2 (and_of_pred j)
  have witt_vec_eq_test : u (algebraMap K F ε) = 1 := valuation_sign_and_approximation.valuation_lt_one_and_ne_zero hu ε0
  have h_u_lt : u (a 0) < u (a q) := by
    have h := mul_lt_mul_right_valuation_derivation_core hu0 ((Valuation.ne_zero_iff u).2 (valuation_sub_le_valuation_derivation_core.ne 3))
    rw [← map_mul, div_mul_cancel₀ _ (valuation_sub_le_valuation_derivation_core.ne 3), one_mul, e0, ratio_bilinear_derivation_difference, map_mul, witt_vec_eq_test, one_mul] at h
    exact h
  have hq : u (a q) = norm_sup u a := (max_eq_right h_u_lt.le).symm.trans (hM u hu 0 q q0.symm)
  have hp : u (a p) = norm_sup u a := by
    have h := hM u hu 0 p p0.symm
    rcases le_total (u (a 0)) (u (a p)) with z | z
    · rwa [max_eq_right z] at h
    · rw [max_eq_left z] at h; exact absurd (h.trans hq.symm) h_u_lt.ne
  have ratio_eq_one : u (a p * (a q)⁻¹) = 1 := by
    rw [map_mul, map_inv₀, hp, ← hq, mul_inv_cancel₀ (valuation_of_nonzero_ne_zero u q)]
  have h_u_strict_lt : u (a 0) < u (a p) := hp ▸ hq ▸ h_u_lt
  have unit_ratio_gt_one : ∀ j, u (a 0) < u (a j) → 1 < u (a j * (a 0)⁻¹) := fun j h => by
    have := mul_lt_mul_right_valuation_derivation_core h (inv_ne_zero (valuation_of_nonzero_ne_zero u 0))
    rwa [mul_inv_cancel₀ (valuation_of_nonzero_ne_zero u 0), ← map_inv₀, ← map_mul] at this
  obtain ⟨c, huc⟩ := valuation_sign_and_approximation.modular_count_bound hC hu (div_ne_zero (valuation_sub_le_valuation_derivation_core.ne 0) (valuation_sub_le_valuation_derivation_core.ne 3)) hu0 ratio_eq_one.le
  have c0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero, sub_zero, ratio_eq_one] at huc
    exact lt_irrefl _ huc
  have h_teichmuller_lift : ∀ j, a j ∈ B := fun j => hB ⟨j, j, Or.inl rfl⟩
  obtain ⟨x, d, main_conjunction_third_group_holds⟩ := ideal_containment_hyp.marks u hu (by
    rcases lt_or_ge (u (a 0)) 1 with z | z
    · exact ⟨a 0, h_teichmuller_lift 0, (valuation_sign_and_approximation.positive_below_one hu (and_of_pred 0) z).ne'⟩
    · exact ⟨a q, h_teichmuller_lift q, (valuation_sign_and_approximation.negative_above_one hu (and_of_pred q) (z.trans_lt h_u_lt)).ne⟩)
  set w := (C.S x).w d with hw
  have ha : ∀ j, a j ∈ valuation_family_main_theorem.test_list D ((C.S x).δ d) a (algebraMap K F ζ) := fun j => by
    first
    | exact List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_ofFn.2 ⟨j, rfl⟩)))
    | simp [valuation_family_main_theorem.test_list]
  have mem : ∀ j k, a j * (a k)⁻¹ ∈ valuation_family_main_theorem.closure_set D ((C.S x).δ d) a (algebraMap K F ζ) := fun j k =>
    valuation_sign_and_approximation.ratio_of_list_elements_in_set (by norm_num) (ha j) (ha k)
  have omega_matrix_def : w (a p * (a q)⁻¹) = w (algebraMap K F c) := (main_conjunction_third_group_holds.1 _ (mem p q)).2 c c0 huc
  have log_base_ratio : ∀ j, u (a 0) < u (a j) → w (a 0) < w (a j) := fun j h => by
    have h1 : 1 < w (a j * (a 0)⁻¹) := lt_of_not_ge fun z => (not_le.2 (unit_ratio_gt_one j h)) ((main_conjunction_third_group_holds.1 _ (mem j 0)).1 z)
    have := mul_lt_mul_right_valuation_derivation_core h1 (valuation_of_nonzero_ne_zero w 0)
    rwa [one_mul, map_mul, map_inv₀, inv_mul_cancel_right₀ (valuation_of_nonzero_ne_zero w 0)] at this
  have h_eps_maps_to_one : w (algebraMap K F ε) = 1 := by
    rw [hw, derivation_valuation_eq_base (C.S x) d ((C.S x).const d ε)]
    refine le_antisymm ?_ ?_
    · simpa using ((hN x) ε 1).2 (by rw [h_n_le_pow, norm_one])
    · simpa using ((hN x) 1 ε).2 (by rw [h_n_le_pow, norm_one])
  have height_zero_one_bound : w (b 0) < w (b 1) := by rw [e0, e1, map_mul, h_eps_maps_to_one, one_mul]; exact log_base_ratio p h_u_strict_lt
  have sum_ne_zero : w (b 0) < w (b 3) := by rw [e0, ratio_bilinear_derivation_difference, map_mul, h_eps_maps_to_one, one_mul]; exact log_base_ratio q h_u_lt
  have between_points_inequality : w 2 = (C.S x).base_valuation 2 := by
    rw [hw]; exact derivation_valuation_eq_base (C.S x) d (by have h := (C.S x).const d 2; rwa [map_ofNat] at h)
  have w_le_a_w : w 2 < 1 := by rw [between_points_inequality]; simpa using (C.S x).small
  have morphism_evaluation_at_points : valuation_family_main_theorem.exists_transformed_bound D w ((C.S x).δ d) b X := ((formally_smooth x).1.2.2.2 d).1
  have hL : w 2 * valuation_family_main_theorem.transition_coefficient_ratio D w b ^ 2 ≤ X := by rw [between_points_inequality, hw, (formally_smooth x).2.2.1 d]; exact hcyc x
  obtain ⟨f1, f2⟩ := valuation_ordering_and_power_bound w_le_a_w valuation_sub_le_valuation_derivation_core height_zero_one_bound sum_ne_zero morphism_evaluation_at_points hL
  have w_b3_ne_zero : w (b 3) ≠ 0 := (Valuation.ne_zero_iff w).2 (valuation_sub_le_valuation_derivation_core.ne 3)
  have w_b1_eq_w_c_times_w_b3 : w (b 1) = w (algebraMap K F c) * w (b 3) := by
    rw [← omega_matrix_def, e1, ratio_bilinear_derivation_difference, map_mul, map_mul, map_mul, h_eps_maps_to_one, one_mul, one_mul, map_inv₀, inv_mul_cancel_right₀ (valuation_of_nonzero_ne_zero w q)]
  have parameter_method_main_application : w (algebraMap K F c) < 1 := mul_lt_cancel_right_valuation_derivation_core (by rw [one_mul, ← w_b1_eq_w_c_times_w_b3]; exact f1)
  have parameter_method_second_application : w 2 ≤ w (algebraMap K F c) ^ 4 := by
    refine mul_le_cancel_left (c := w (b 3) ^ 4) ?_ (pow_ne_zero 4 w_b3_ne_zero)
    calc w (b 3) ^ 4 * w 2 = w 2 * w (b 3) ^ 4 := mul_comm _ _
      _ ≤ w (b 1) ^ 4 := f2
      _ = w (b 3) ^ 4 * w (algebraMap K F c) ^ 4 := by rw [w_b1_eq_w_c_times_w_b3, mul_pow, mul_comm]
  have wι : w (algebraMap K F c) = (C.S x).base_valuation (algebraMap K F c) := by
    rw [hw]; exact derivation_valuation_eq_base (C.S x) d ((C.S x).const d c)
  have h_norm_lt_one : ‖c‖ < 1 := by
    by_contra z
    push_neg at z
    have := ((hN x) 1 c).2 (by rwa [norm_one])
    simp only [map_one] at this
    rw [← wι] at this
    exact (lt_irrefl _ (parameter_method_main_application.trans_le this))
  have h_norm_le_pow : ‖(2 : K)‖ ≤ ‖c ^ 4‖ := ((hN x) 2 (c ^ 4)).1 (by
    rw [map_ofNat, ← between_points_inequality, map_pow, map_pow, ← wι]; exact parameter_method_second_application)
  rw [h2, norm_pow] at h_norm_le_pow
  have scalar_multiple_decomposition_lemma : pair_lift_map (1 / 4) ^ 4 = 1 / 2 := by rw [half_pow_eq_pow_of_mul (1 / 4) 4 1 (by norm_num), pow_one]
  refine ⟨u, c, hu, hu0, by show u (b 1 / b 3 - algebraMap K F c) < 1; rw [dist_u1_n1]; exact huc, le_of_pow_le_pow_left₀ (by norm_num) (norm_nonneg c) (scalar_multiple_decomposition_lemma ▸ h_norm_le_pow),
    h_norm_lt_one.le⟩

end bounded_height_framework.valuation_derivation_core
