import Proofs.minkowski_lattice_construction

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open NumberField Module

section approximation_condition_weighted_triple_approximation
variable (F : Type) [Field F] [NumberField F]

private lemma discriminant_abs_at_least_one_flat_main_constructions : (1 : ℝ) ≤ |(discr F : ℝ)| := by
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs (discr_ne_zero F)

private lemma house_degree_nonneg : 0 ≤ normalized_log_discriminant_algebraic_number_theory_minkowski F :=
  div_nonneg (Real.log_nonneg (discriminant_abs_at_least_one_flat_main_constructions F)) (Nat.cast_nonneg _)

private lemma minkowski_constant_formula :
    Real.exp (log_three_times_bound_plus_house F) = 6 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (2 * normalized_log_discriminant_algebraic_number_theory_minkowski F) := by
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.mpr finrank_pos
  unfold log_three_times_bound_plus_house approximation_constant
  rw [Real.exp_add, Real.exp_log (by positivity),
    show 2 * normalized_log_discriminant_algebraic_number_theory_minkowski F = normalized_log_discriminant_algebraic_number_theory_minkowski F + normalized_log_discriminant_algebraic_number_theory_minkowski F by ring, Real.exp_add]
  ring

private lemma at_least_one_algebraic_number_theory_minkowski : 1 ≤ log_three_times_bound_plus_house F := by
  have hd : (1 : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 :=
    one_le_pow₀ (Nat.one_le_cast.mpr finrank_pos)
  have he : 1 ≤ Real.exp (2 * normalized_log_discriminant_algebraic_number_theory_minkowski F) :=
    Real.one_le_exp (by linarith [house_degree_nonneg F])
  have reduction_coordinate_height_dichotomy : (6 : ℝ) ≤ Real.exp (log_three_times_bound_plus_house F) := by
    rw [minkowski_constant_formula]
    nlinarith
  by_contra h
  have := Real.exp_lt_exp.mpr (lt_of_not_ge h)
  linarith [Real.exp_one_lt_d9]

private lemma dual_prop_three_at_least_two : 2 ≤ bit_decode F := by
  unfold bit_decode; omega

private lemma house_zero_root_height_bounds_3_3 : house ((0 : 𝓞 F) : F) = 0 := by
  simp [house]

end approximation_condition_weighted_triple_approximation

section Bounds

private lemma cubic_bound_polynomial_inequality {m n r g : ℕ} (hm : m + 1 ≤ n) (hr : r ≤ 9 * g) (hg : 2 ≤ g) :
    30 * (m + 1) ^ 3 * (r + g) ≤ (100 * n * g) ^ (n + 3) := by
  have h1 : (m + 1) ^ 3 ≤ n ^ 3 := Nat.pow_le_pow_left hm 3
  have h5 : g ≤ g ^ 3 := Nat.le_self_pow (by norm_num) g
  have hpos : 1 ≤ 100 * n * g := by nlinarith
  calc 30 * (m + 1) ^ 3 * (r + g) ≤ 30 * n ^ 3 * (10 * g) := by gcongr; omega
    _ = 300 * (n ^ 3 * g) := by ring
    _ ≤ 1000000 * (n ^ 3 * g ^ 3) := Nat.mul_le_mul (by norm_num) (Nat.mul_le_mul_left _ h5)
    _ = (100 * n * g) ^ 3 := by ring
    _ ≤ (100 * n * g) ^ (n + 3) := Nat.pow_le_pow_right hpos (by omega)

private lemma real_cubic_bound_inequality {m n : ℕ} {g X : ℝ} (hm : m + 1 ≤ n) (hX : 0 ≤ X) :
    200 * ((m + 1 : ℕ) : ℝ) ^ 3 * (2 * 10 ^ 6 * g ^ 2 * X) ≤ 10 ^ 12 * (n : ℝ) ^ 6 * g ^ 2 * X := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have h1 : ((m + 1 : ℕ) : ℝ) ^ 3 ≤ (n : ℝ) ^ 6 :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hm) 3).trans
      (pow_le_pow_right₀ hn' (by norm_num))
  have hY : 0 ≤ g ^ 2 * X := by positivity
  have h2 := mul_le_mul_of_nonneg_right h1 hY
  have h3 : 0 ≤ (n : ℝ) ^ 6 * (g ^ 2 * X) := by positivity
  nlinarith

private lemma linear_bound_with_n_factor {ℓ r : ℝ} {n : ℕ} {g X : ℝ} (hn : 1 ≤ n) (hX : 0 ≤ X)
    (h : ℓ * r ≤ 2 * 10 ^ 6 * g ^ 2 * X) :
    ℓ * (r * (4 * n)) ≤ 10 ^ 12 * (n : ℝ) ^ 6 * g ^ 2 * X := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (n : ℝ) ≤ (n : ℝ) ^ 6 := le_self_pow₀ hn' (by norm_num)
  have hY : 0 ≤ g ^ 2 * X := by positivity
  have h2 := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ 4 * n)
  have h3 := mul_le_mul_of_nonneg_right h1 hY
  have h4 : 0 ≤ (n : ℝ) ^ 6 * (g ^ 2 * X) := by positivity
  nlinarith

end Bounds

section Lifts
variable {F : Type} [Field F] [NumberField F]

private lemma norm_mono_x {r k k' : ℕ} {ℓ B B' : ℝ} {P : MvPolynomial (Fin r) ℤ} (hk : k ≤ k')
    (hB : B ≤ B') (h : bounded_degree_coeff_condition ℓ k P B) : bounded_degree_coeff_condition ℓ k' P B' :=
  ⟨fun i => (h.1 i).trans hk, fun μ => (h.2 μ).trans hB⟩

private lemma truncation_agreement_implies_height_bound {r m : ℕ} (ℓ : ℝ) (x : 𝓞 F) {η : MvPolynomial (Fin r) (𝓞 F)}
    (h : polynomial_truncation_agreement m η (MvPolynomial.C x)) : coefficient_height_bound_algebraic_number_theory_minkowski_2 ℓ m η (house (x : F)) := by
  intro μ hμ
  rw [h μ hμ, MvPolynomial.coeff_C]
  split_ifs with h0
  · subst h0
    simp
  · rw [house_zero_root_height_bounds_3_3, zero_mul]
    exact house_nonneg _

private lemma aeval_adjoin_surjective (hN : polynomial_evaluation_bounds_2) {r : ℕ} {s : Fin r → 𝓞 F} {ℓ Λ : ℝ}
    (hP : good_frame_structure_algebraic_number_theory_minkowski s ℓ Λ) :
    Function.Surjective (fun P : MvPolynomial (Fin r) ℤ => MvPolynomial.aeval s P) := by
  intro x
  obtain ⟨c, hc, -⟩ := hP.build_covering_data.lift x
  obtain ⟨P, -, hPc⟩ := (hN F r 0 0 0 s ℓ (∑ J, |(c J : ℝ)| * Real.exp (ℓ * J.card)) 0
    hP.house_bound_by_infinite_places_place_valuation_product_bounds).2.2 c fun J =>
      Finset.single_le_sum (f := fun J => |(c J : ℝ)| * Real.exp (ℓ * J.card))
        (fun J _ => by positivity) (Finset.mem_univ J)
  exact ⟨P, hPc.trans hc⟩

end Lifts

theorem main_implication_chain_theorem_algebraic_number_theory_minkowski : main_implication_chain_algebraic_number_theory_minkowski_5 := by
  unfold main_implication_chain_algebraic_number_theory_minkowski_5 main_existence_statement_algebraic_number_theory_minkowski_2
  intro h_remainder_25 h_valuation_norm_2 h_tower_param h_varpi F _ _ n K hn
  have h0 : house (((0 : 𝓞 F) : 𝓞 F) : F) ≤ Real.exp (3 * log_three_times_bound_plus_house F) := by
    rw [house_zero_root_height_bounds_3_3]
    exact (Real.exp_pos _).le
  obtain ⟨r, s, i₁, i₂, v, ℓ, hr, -, -, hoff, hP⟩ := h_remainder_25 F K 0 h0
  have hg := dual_prop_three_at_least_two F
  have hX : 0 ≤ log_three_times_bound_plus_house F + Real.log ((K : ℝ) + 1) := by
    have := at_least_one_algebraic_number_theory_minkowski F
    have : 0 ≤ Real.log ((K : ℝ) + 1) :=
      Real.log_nonneg (by linarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K)])
    linarith
  have hsurj := aeval_adjoin_surjective h_valuation_norm_2 hP
  refine ⟨⟨r * (4 * n), ?_, fun j => s (finProdFinEquiv.symm j).1, ℓ, fun j => hP.house_bound_by_infinite_places_place_valuation_product_bounds _, ?_,
    fun j u hu => hoff _ u hu, fun m hm => Classical.choice ?_⟩⟩
  · calc r * (4 * n) ≤ 9 * bit_decode F * (4 * n) := Nat.mul_le_mul_right _ hr
      _ ≤ 40 * n * bit_decode F := by nlinarith
  · refine ⟨hP.size.1, ?_⟩
    unfold threshold_T
    push_cast
    exact linear_bound_with_n_factor hn hX hP.size.2.1
  · have hm' : m + 1 ≤ n := hm
    refine h_varpi F r (m + 1) (4 * n) s ℓ _ _ (Nat.succ_pos m) (by omega) fun x hx => ?_
    obtain ⟨P, hPx⟩ := hx r s hsurj
    have left_kernel_of_one_minus_eps : polynomial_truncation_agreement (m + 1) (polynomial_evaluation_shift s P) (MvPolynomial.C x) := hPx
    obtain ⟨P', h_lift_result_8, valuation_bound_6⟩ :=
      h_tower_param F r (m + 1) s ℓ _ (house (x : F)) hP (house_nonneg _) P (truncation_agreement_implies_height_bound ℓ x left_kernel_of_one_minus_eps)
    refine ⟨P', fun μ hμ => (h_lift_result_8 μ hμ).trans (left_kernel_of_one_minus_eps μ hμ), norm_mono_x (by omega) ?_ valuation_bound_6⟩
    have hT : 30 * ((m + 1 : ℕ) : ℝ) ^ 3 * ((r : ℝ) + bit_decode F) ≤ threshold_H F n := by
      unfold threshold_H
      exact_mod_cast cubic_bound_polynomial_inequality hm' hr hg
    have hH : 200 * ((m + 1 : ℕ) : ℝ) ^ 3 *
        (2 * 10 ^ 6 * (bit_decode F : ℝ) ^ 2 * (log_three_times_bound_plus_house F + Real.log ((K : ℝ) + 1))) ≤
          threshold_T F n K := by
      unfold threshold_T
      exact real_cubic_bound_inequality hm' hX
    exact add_le_add (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hT) (house_nonneg _))
      (Real.exp_le_exp.mpr hH)

end bounded_height_framework.algebraic_number_theory_minkowski
