import Proofs.flat_approximation
import Proofs.diophantine_ideal_norm
import Proofs.minkowski_bound_hypotheses
import Proofs.log_norm_house_bounds
import Proofs.height_log_valuation_sum
import Proofs.height_log_norm_identity

open scoped BigOperators nonZeroDivisors
noncomputable section
namespace bounded_height_framework.Flat.paired_orthogonality
open NumberField height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski Module IsDedekindDomain

namespace infinite_place_bounds

variable {F : Type} [Field F] [NumberField F]

theorem flat_element_nonzero : different_radical_ideal F ≠ ⊥ := by
  have hD : differentIdeal ℤ (𝓞 F) ≠ ⊥ := differentIdeal_ne_bot
  have hR : (differentIdeal ℤ (𝓞 F)).radical ≠ ⊥ := fun h => hD (le_bot_iff.1 (h ▸ Ideal.le_radical))
  intro h
  rcases Ideal.mul_eq_bot.1 h with h | h
  · exact hD h
  · exact hR h

theorem log_absnorm_bound :
    Real.log (Ideal.absNorm (different_radical_ideal F)) ≤ 2 * (finrank ℚ F * normalized_log_discriminant_algebraic_number_theory_minkowski F) := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h_clearable_product : Ideal.absNorm (differentIdeal ℤ (𝓞 F)) = (discr F).natAbs :=
    NumberField.absNorm_differentIdeal (K := F) (𝒪 := 𝓞 F)
  have discriminant_pos : 0 < Ideal.absNorm (differentIdeal ℤ (𝓞 F)) := by
    rw [h_clearable_product]; exact Int.natAbs_pos.2 (discr_ne_zero F)
  have hR : Ideal.absNorm (differentIdeal ℤ (𝓞 F)).radical ≤ Ideal.absNorm (differentIdeal ℤ (𝓞 F)) :=
    Nat.le_of_dvd discriminant_pos (Ideal.absNorm_dvd_absNorm_of_le Ideal.le_radical)
  have h_r_nonneg : 0 < Ideal.absNorm (differentIdeal ℤ (𝓞 F)).radical :=
    Nat.pos_of_ne_zero (by
      rw [Ne, Ideal.absNorm_eq_zero_iff]
      exact fun h => (differentIdeal_ne_bot (A := ℤ) (B := 𝓞 F)) (le_bot_iff.1 (h ▸ Ideal.le_radical)))
  have nonvanishing_log_representation : Real.log (Ideal.absNorm (differentIdeal ℤ (𝓞 F))) = finrank ℚ F * normalized_log_discriminant_algebraic_number_theory_minkowski F := by
    rw [normalized_log_discriminant_algebraic_number_theory_minkowski, h_clearable_product, Nat.cast_natAbs, Int.cast_abs, mul_div_cancel₀ _ hd.ne']
  unfold different_radical_ideal
  rw [map_mul, Nat.cast_mul, Real.log_mul (by exact_mod_cast discriminant_pos.ne') (by exact_mod_cast h_r_nonneg.ne'), nonvanishing_log_representation]
  have : Real.log (Ideal.absNorm (differentIdeal ℤ (𝓞 F)).radical) ≤ finrank ℚ F * normalized_log_discriminant_algebraic_number_theory_minkowski F := by
    rw [← nonvanishing_log_representation]
    exact Real.log_le_log (by exact_mod_cast h_r_nonneg) (by exact_mod_cast hR)
  linarith

end infinite_place_bounds


open infinite_place_bounds bounded_height_framework.algebraic_number_theory_minkowski.quotient_etale_pderiv_vanishing.matrix_step_function_data_structure.ideal_span_norm_properties bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_4.filtration_height_bounds.injective_mapping_existence in
theorem bounded_approximation_to_existence : flat_prop_bounded_approx_implies_main_existence := by
  intro hB F _ _ x hx0 hx1
  have hP : bounded_height_framework.height_bound_framework.auxiliary_height_bound_with_finite_set := bounded_height_framework.height_bound_framework.trivial_identity_placeholder_2 bounded_height_framework.F.height_log_norm_identity_main
  obtain ⟨log_disc_le_degree_const, d_pow_ineq, -⟩ := bounded_height_framework.algebraic_number_theory_minkowski.quotient_etale_pderiv_vanishing.matrix_step_function_data_structure.minkowski_hypotheses_hold F
  obtain ⟨p, q, zero_character_bounded_denominator, hx⟩ := IsFractionRing.div_surjective (A := 𝓞 F) x
  have hq : q ≠ 0 := nonZeroDivisors.ne_zero zero_character_bounded_denominator
  have hxe : x = (p : F) / q := hx.symm
  subst hxe
  have lie_basis_def : (q : F) ≠ 0 := by exact_mod_cast hq
  have uniformizer_prop : (p : F) ≠ 0 := by
    intro h; apply hx0; rw [h, zero_div]
  have q_sub_p_ne_zero : (q : F) - p ≠ 0 := by
    intro h; apply hx1; rw [sub_eq_zero] at h; rw [h, div_self uniformizer_prop]
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hμ : 0 < approximation_constant F := by linarith
  have h_approx_bound_16 : 0 ≤ diophantine_approximation_height_bounds.ht ((p : F) / q) := by unfold diophantine_approximation_height_bounds.ht; positivity
  have bilinear_form_sub_left : 0 ≤ m3_bound_coefficient 2 F := by unfold m3_bound_coefficient; positivity
  have m_pos_x : ∀ w : InfinitePlace F, 0 < max (w (p : F)) (w (q : F)) := fun w =>
    lt_max_of_lt_right (w.pos_iff.2 lie_basis_def)
  have h_lift_preserves_pair := hP F p q hq
  have hm : (∑ w : InfinitePlace F, (w.mult : ℝ)) = finrank ℚ F := by exact_mod_cast InfinitePlace.sum_mult_eq
  obtain ⟨N, card_def_2⟩ : ∃ N : InfinitePlace F → ℝ, N = fun w => Real.exp (diophantine_approximation_height_bounds.ht ((p : F) / q) + m3_bound_coefficient 2 F - 2 -
      Real.log (approximation_constant F) - Real.log (max (w (p : F)) (w (q : F)))) := ⟨_, rfl⟩
  have hNM : ∀ w, approximation_constant F * N w * max (w (p : F)) (w (q : F)) =
      Real.exp (diophantine_approximation_height_bounds.ht ((p : F) / q) + m3_bound_coefficient 2 F - 2) := by
    intro w
    rw [card_def_2]; dsimp only
    rw [Real.exp_sub (diophantine_approximation_height_bounds.ht ((p : F) / q) + m3_bound_coefficient 2 F - 2 - Real.log (approximation_constant F)),
      Real.exp_sub (diophantine_approximation_height_bounds.ht ((p : F) / q) + m3_bound_coefficient 2 F - 2), Real.exp_log hμ, Real.exp_log (m_pos_x w)]
    have := (m_pos_x w).ne'
    field_simp
  have H_product_rule : ∏ w, N w ^ w.mult = Real.exp (finrank ℚ F * (m3_bound_coefficient 2 F - 2 - Real.log (approximation_constant F))) *
      ((Ideal.absNorm (Ideal.span {p, q}) : ℕ) : ℝ)⁻¹ := by
    rw [card_def_2]
    calc ∏ w : InfinitePlace F, Real.exp (diophantine_approximation_height_bounds.ht ((p : F) / q) + m3_bound_coefficient 2 F - 2 -
          Real.log (approximation_constant F) - Real.log (max (w (p : F)) (w (q : F)))) ^ w.mult
        = ∏ w : InfinitePlace F, Real.exp ((w.mult : ℝ) * (diophantine_approximation_height_bounds.ht ((p : F) / q) + m3_bound_coefficient 2 F - 2 -
          Real.log (approximation_constant F) - Real.log (max (w (p : F)) (w (q : F))))) :=
          Finset.prod_congr rfl fun w _ => (Real.exp_nat_mul _ _).symm
      _ = Real.exp (∑ w : InfinitePlace F, (w.mult : ℝ) * (diophantine_approximation_height_bounds.ht ((p : F) / q) + m3_bound_coefficient 2 F - 2 -
          Real.log (approximation_constant F) - Real.log (max (w (p : F)) (w (q : F))))) := (Real.exp_sum _ _).symm
      _ = Real.exp (finrank ℚ F * (m3_bound_coefficient 2 F - 2 - Real.log (approximation_constant F)) -
            Real.log ((Ideal.absNorm (Ideal.span {p, q}) : ℕ) : ℝ)) := by
          congr 1
          simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, hm]
          linarith
      _ = _ := by rw [Real.exp_sub, Real.exp_log (absnorm_principal_ideal_pos hq), div_eq_mul_inv]
  have nonempty_set : (Ideal.span {p, q} : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 := span_two_elements_fractional_nonzero hq
  have j_nonzero : (Ideal.span {p, q} : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * (different_radical_ideal F : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 :=
    mul_ne_zero (inv_ne_zero nonempty_set) (FractionalIdeal.coeIdeal_ne_zero.2 flat_element_nonzero)
  have hnorm : ((FractionalIdeal.absNorm ((Ideal.span {p, q} : FractionalIdeal (𝓞 F)⁰ F)⁻¹ *
      (different_radical_ideal F : FractionalIdeal (𝓞 F)⁰ F)) : ℚ) : ℝ) ≤ ∏ w, N w ^ w.mult := by
    rw [H_product_rule, map_mul, Rat.cast_mul, abs_norm_inverse_eq_abs_norm_span_inv, FractionalIdeal.coeIdeal_absNorm, Rat.cast_natCast]
    have hpos : (0 : ℝ) < Ideal.absNorm (different_radical_ideal F) := by
      exact_mod_cast Nat.pos_of_ne_zero (by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact flat_element_nonzero)
    have h_log_disc_identity : Real.log (approximation_constant F) = Real.log 2 + 2 * Real.log (finrank ℚ F) + normalized_log_discriminant_algebraic_number_theory_minkowski F := by
      unfold approximation_constant
      rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul (by norm_num) (by positivity),
        Real.log_pow, Real.log_exp]
      push_cast; ring
    have linear_le_tower : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
    have h_log_nonneg_16 : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg (by exact_mod_cast Module.finrank_pos)
    have key : 2 * normalized_log_discriminant_algebraic_number_theory_minkowski F ≤ m3_bound_coefficient 2 F - 2 - Real.log (approximation_constant F) := by
      rw [h_log_disc_identity]; unfold m3_bound_coefficient; push_cast
      nlinarith [sq_nonneg (Real.log (finrank ℚ F))]
    have hle : ((Ideal.absNorm (different_radical_ideal F) : ℕ) : ℝ) ≤
        Real.exp (finrank ℚ F * (m3_bound_coefficient 2 F - 2 - Real.log (approximation_constant F))) := by
      rw [← Real.exp_log hpos]
      refine Real.exp_le_exp.2 (le_trans log_absnorm_bound ?_)
      nlinarith [mul_le_mul_of_nonneg_left key hd.le]
    exact (mul_comm _ _).trans_le (mul_le_mul_of_nonneg_right hle (inv_nonneg.2 (Nat.cast_nonneg _)))
  obtain ⟨u, hu, hw⟩ := hB F _ N j_nonzero (fun w => by rw [card_def_2]; exact Real.exp_pos _) hnorm
  have h_smooth_perturbation : (Ideal.span {p, q} : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * (different_radical_ideal F : FractionalIdeal (𝓞 F)⁰ F) *
      (Ideal.span {p, q} : FractionalIdeal (𝓞 F)⁰ F) = (different_radical_ideal F : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [mul_right_comm, inv_mul_cancel₀ nonempty_set, one_mul]
  have image_in_v : ∀ y : 𝓞 F, y ∈ Ideal.span {p, q} → u * y ∈ (different_radical_ideal F : FractionalIdeal (𝓞 F)⁰ F) := by
    intro y hy
    rw [← h_smooth_perturbation]
    exact FractionalIdeal.mul_mem_mul hu ((FractionalIdeal.mem_coeIdeal _).2 ⟨y, hy, rfl⟩)
  obtain ⟨a, h_a_le_l, ha⟩ := (FractionalIdeal.mem_coeIdeal _).1 (image_in_v p (Ideal.subset_span (by simp)))
  obtain ⟨c, supported_by_k, hc⟩ := (FractionalIdeal.mem_coeIdeal _).1 (image_in_v q (Ideal.subset_span (by simp)))
  have ha' : (a : F) = u * p := ha
  have hc' : (c : F) = u * q := hc
  obtain ⟨w₀⟩ : Nonempty (InfinitePlace F) := inferInstance
  have h_pos_n : ∀ w, 0 < N w := fun w => by rw [card_def_2]; exact Real.exp_pos _
  have hu0 : u ≠ 0 := by
    intro h0
    have := (hw w₀).1
    rw [h0, map_zero] at this
    nlinarith [h_pos_n w₀]
  have hU : ∀ w : InfinitePlace F, Real.exp (diophantine_approximation_height_bounds.ht ((p : F) / q) + m3_bound_coefficient 2 F - 2) ≤
      w u * max (w (p : F)) (w (q : F)) ∧ w u * max (w (p : F)) (w (q : F)) ≤
      3 * Real.exp (diophantine_approximation_height_bounds.ht ((p : F) / q) + m3_bound_coefficient 2 F - 2) := by
    intro w
    rw [← hNM w]
    exact ⟨mul_le_mul_of_nonneg_right (hw w).1 (m_pos_x w).le,
      by nlinarith [mul_le_mul_of_nonneg_right (hw w).2 (m_pos_x w).le]⟩
  have hwa : ∀ w : InfinitePlace F, w (a : F) = w u * w (p : F) := fun w => by rw [ha', map_mul]
  have hwc : ∀ w : InfinitePlace F, w (c : F) = w u * w (q : F) := fun w => by rw [hc', map_mul]
  have max_eval_eq : ∀ w : InfinitePlace F, max (w (a : F)) (w (c : F)) = w u * max (w (p : F)) (w (q : F)) :=
    fun w => by rw [hwa, hwc, mul_max_of_nonneg _ _ (apply_nonneg w u)]
  have place_valuation_bound : ∀ w : InfinitePlace F, w (a : F) ≤ 3 * Real.exp (diophantine_approximation_height_bounds.ht ((p : F) / q) + m3_bound_coefficient 2 F - 2) :=
    fun w => le_trans (by rw [← max_eval_eq]; exact le_max_left _ _) (hU w).2
  have h_place_bound_6 : ∀ w : InfinitePlace F, w (c : F) ≤ 3 * Real.exp (diophantine_approximation_height_bounds.ht ((p : F) / q) + m3_bound_coefficient 2 F - 2) :=
    fun w => le_trans (by rw [← max_eval_eq]; exact le_max_right _ _) (hU w).2
  have cast_sub_eq : ((c - a : 𝓞 F) : F) = (c : F) - a := by push_cast; ring
  have hwb : ∀ w : InfinitePlace F, w ((c - a : 𝓞 F) : F) ≤ w (c : F) + w (a : F) := by
    intro w
    rw [cast_sub_eq, sub_eq_add_neg]
    calc w ((c : F) + -(a : F)) ≤ w (c : F) + w (-(a : F)) := AbsoluteValue.add_le _ _ _
      _ = w (c : F) + w (a : F) := congrArg (w (c : F) + ·) (AbsoluteValue.map_neg w.1 (a : F))
  have hca : ∀ w : InfinitePlace F, w (c : F) ≤ w (a : F) + w ((c - a : 𝓞 F) : F) := by
    intro w
    have : (c : F) = (a : F) + ((c - a : 𝓞 F) : F) := by rw [cast_sub_eq]; ring
    calc w (c : F) = w ((a : F) + ((c - a : 𝓞 F) : F)) := by rw [← this]
      _ ≤ _ := AbsoluteValue.add_le _ _ _
  have h_siegel_exists : 0 ≤ diophantine_approximation_height_bounds.ht ((p : F) / q) + m3_bound_coefficient 2 F := by linarith
  have he : Real.exp (diophantine_approximation_height_bounds.ht ((p : F) / q) + m3_bound_coefficient 2 F) =
      Real.exp (diophantine_approximation_height_bounds.ht ((p : F) / q) + m3_bound_coefficient 2 F - 2) * (Real.exp 1 * Real.exp 1) := by
    rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  have he1 := Real.exp_one_gt_d9
  have h_e_eq_zero := Real.exp_pos (diophantine_approximation_height_bounds.ht ((p : F) / q) + m3_bound_coefficient 2 F - 2)
  have reduction_coordinate_height_dichotomy : 6 * Real.exp (diophantine_approximation_height_bounds.ht ((p : F) / q) + m3_bound_coefficient 2 F - 2) ≤
      Real.exp (diophantine_approximation_height_bounds.ht ((p : F) / q) + m3_bound_coefficient 2 F) := by
    have h_exp_lower_bound_2 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) he1
    have h_iterate_bound_11 : (6 : ℝ) ≤ Real.exp 1 * Real.exp 1 := by nlinarith [h_exp_lower_bound_2]
    rw [he, mul_comm 6]; exact mul_le_mul_of_nonneg_left h_iterate_bound_11 h_e_eq_zero.le
  have hlh : ∀ z : 𝓞 F, (∀ w : InfinitePlace F, w (z : F) ≤ 6 * Real.exp (diophantine_approximation_height_bounds.ht ((p : F) / q) + m3_bound_coefficient 2 F - 2)) →
      log_house z ≤ diophantine_approximation_height_bounds.ht ((p : F) / q) + m3_bound_coefficient 2 F := by
    intro z hz
    have := house_bound_lift_growth (Real.one_le_exp h_siegel_exists) (house_bound_by_placewise_bound fun w => (hz w).trans reduction_coordinate_height_dichotomy)
    rwa [Real.log_exp] at this
  have hac : a + (c - a) = c := add_sub_cancel a c
  refine ⟨a, c - a, ⟨?_, ?_⟩, ⟨h_a_le_l, Ideal.sub_mem _ supported_by_k h_a_le_l⟩, ⟨?_, ?_, ?_, ?_⟩, fun w => ?_⟩
  · rw [hac, hc', ha']
    field_simp
  · rw [hac]
    intro h
    have h' : ((a * (c - a) * c : 𝓞 F) : F) = 0 := by rw [h]; rfl
    have kernel_nonzero : u * p * (u * (q - p)) * (u * q) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero hu0 uniformizer_prop) (mul_ne_zero hu0 q_sub_p_ne_zero)) (mul_ne_zero hu0 lie_basis_def)
    apply kernel_nonzero
    rw [← h']
    push_cast
    simp only [ha, hc, ha', hc']
    ring
  · exact hlh a fun w => by linarith [place_valuation_bound w]
  · exact hlh (c - a) fun w => by linarith [hwb w, place_valuation_bound w, h_place_bound_6 w]
  · rw [hac]; exact hlh c fun w => by linarith [h_place_bound_6 w]
  · linarith
  · have hE : Real.exp (diophantine_approximation_height_bounds.ht ((p : F) / q) + m3_bound_coefficient 2 F - 3) * 2 ≤
        Real.exp (diophantine_approximation_height_bounds.ht ((p : F) / q) + m3_bound_coefficient 2 F - 2) := by
      have : Real.exp (diophantine_approximation_height_bounds.ht ((p : F) / q) + m3_bound_coefficient 2 F - 2) =
          Real.exp (diophantine_approximation_height_bounds.ht ((p : F) / q) + m3_bound_coefficient 2 F - 3) * Real.exp 1 := by
        rw [← Real.exp_add]; ring_nf
      rw [this]
      nlinarith [Real.exp_pos (diophantine_approximation_height_bounds.ht ((p : F) / q) + m3_bound_coefficient 2 F - 3)]
    by_contra hlt
    push_neg at hlt
    have h1 := (max_lt_iff.1 hlt).1
    have h2 := (max_lt_iff.1 hlt).2
    have h3 := hca w
    have h4 := (hU w).1
    rw [← max_eval_eq] at h4
    rcases le_max_iff.1 h4 with h5 | h5 <;> linarith

end bounded_height_framework.Flat.paired_orthogonality
