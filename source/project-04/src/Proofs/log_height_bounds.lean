import Mathlib
import Proofs.ten_var_poly_valuation
import Proofs.place_height_bounds

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture.X.log_height_valuation_transfer

open MvPolynomial NumberField IsDedekindDomain elliptic_torsion_conjecture.G elliptic_torsion_conjecture.E Height

noncomputable section

theorem sum_log_inverse_bounded_by_log_height (F : Type) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F)))
    (b : F) : ∑ w ∈ S, Real.log (Core.adic_abv_on_spectrum w b)⁻¹ ≤ Height.logHeight₁ b := by
  have h := elliptic_torsion_conjecture.G.finite_place_sum_le_log_height_height_bounds_and_derivations_2 F (S.map FinitePlace.equivHeightOneSpectrum.symm.toEmbedding) b
  rw [Finset.sum_map] at h
  refine le_of_eq_of_le (Finset.sum_congr rfl fun w _ => ?_) h
  simp [Core.adic_abv_on_spectrum, FinitePlace.equivHeightOneSpectrum_symm_apply, FinitePlace.norm_embedding]

theorem power_comparison_log_height (F : Type) [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)) (b t : F)
    (T : ℕ) (hT : 1 ≤ T) (hb : b ≠ 0) (h : Core.adic_abv_on_spectrum w b ≤ Core.adic_abv_on_spectrum w t ^ T) :
    (T : ℝ) * Real.log (Core.adic_abv_on_spectrum w t)⁻¹ ≤ Real.log (Core.adic_abv_on_spectrum w b)⁻¹ := by
  have corollary_Q : 0 < Core.adic_abv_on_spectrum w b := AbsoluteValue.pos _ hb
  have height_of_finite_family_nonneg : 0 < Core.adic_abv_on_spectrum w t := by
    by_contra hc
    have h0 : Core.adic_abv_on_spectrum w t = 0 := le_antisymm (not_lt.mp hc) (AbsoluteValue.nonneg _ _)
    rw [h0, zero_pow (by omega)] at h
    linarith
  rw [Real.log_inv, Real.log_inv, mul_neg, neg_le_neg_iff, ← Real.log_pow]
  exact Real.log_le_log corollary_Q h


theorem core_decomposition {F : Type} [Field F] (y q : Fin 5 → F) :
    Core.concat_five_vectors y q = extend_with_one (append_five y q) ∘ finSuccEquiv 10 := by
  funext k
  fin_cases k <;> rfl

theorem log_height_linear_polynomial_bound (F : Type) [Field F] [NumberField F] (x ξ : Fin 10 → F)
    (L : Fin 10 → MvPolynomial (Fin 10) ℤ) (B : ℕ) (hB : 1 ≤ B) (hL : ∀ i, (L i).totalDegree ≤ 1)
    (hN : ∀ i, mv_polynomial_l1_norm_height_bounds_and_derivations (L i) ≤ B) (hξ : ∀ i, ξ i = aeval x (L i)) :
    logHeight (extend_with_one ξ) ≤ logHeight (extend_with_one x) + (Module.finrank ℚ F : ℝ) * Real.log B := by
  have hB' : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have h_all_places : ∀ v : InfinitePlace F,
      (⨆ o, v (extend_with_one ξ o)) ≤ (B : ℝ) * ⨆ o, v (extend_with_one x o) := by
    intro v
    have hM := height_and_place_bounds.sup_product_ge_one (fun z => v z) (map_one v) x
    refine height_and_place_bounds.sup_product_le_if_terms_le (fun z => v z) (map_one v) ξ _
      (one_le_mul_of_one_le_of_one_le hB' hM) (fun i => ?_)
    show v (ξ i) ≤ _
    rw [hξ i]
    calc v (aeval x (L i)) ≤ (mv_polynomial_l1_norm_height_bounds_and_derivations (L i) : ℝ) * (⨆ o, v (extend_with_one x o)) ^ (L i).totalDegree :=
          height_and_place_bounds.aeval_bound_with_coefficient_norm v.val (fun z => (height_and_place_bounds.infinite_place_rational_value v z).le) x _ hM
            (fun i => height_and_place_bounds.sup_product_ge_single_term (fun z => v z) x i) (L i)
      _ ≤ (B : ℝ) * (⨆ o, v (extend_with_one x o)) ^ 1 := by
          gcongr
          · exact_mod_cast hN i
          · exact hL i
      _ = _ := by rw [pow_one]
  have h_extend_bound : ∀ v : FinitePlace F, (⨆ o, v (extend_with_one ξ o)) ≤ ⨆ o, v (extend_with_one x o) := by
    intro v
    have hM := height_and_place_bounds.sup_product_ge_one (fun z => v z) (map_one v) x
    refine height_and_place_bounds.sup_product_le_if_terms_le (fun z => v z) (map_one v) ξ _ hM (fun i => ?_)
    show v (ξ i) ≤ _
    rw [hξ i]
    calc v (aeval x (L i)) ≤ (⨆ o, v (extend_with_one x o)) ^ (L i).totalDegree :=
          height_and_place_bounds.aeval_bound_nonarchimedean v.val (height_and_place_bounds.finite_place_nonarchimedean_height_and_place_bounds_3 v) (fun z => height_and_place_bounds.finite_place_int_le_one_height_and_place_bounds_3 v z) x _ hM
            (fun i => height_and_place_bounds.sup_product_ge_single_term (fun z => v z) x i) (L i)
      _ ≤ (⨆ o, v (extend_with_one x o)) ^ 1 := pow_le_pow_right₀ hM (hL i)
      _ = _ := pow_one _
  have b_pos_2 : (0 : ℝ) < B := by linarith
  have log_bound : mulHeight (extend_with_one ξ) ≤ (B : ℝ) ^ Module.finrank ℚ F * mulHeight (extend_with_one x) := by
    rw [NumberField.mulHeight_eq (height_and_place_bounds.product_nonzero_height_and_place_bounds_3 ξ),
      NumberField.mulHeight_eq (height_and_place_bounds.product_nonzero_height_and_place_bounds_3 x)]
    have hA : ∏ v : InfinitePlace F, (⨆ o, v (extend_with_one ξ o)) ^ v.mult ≤
        (B : ℝ) ^ Module.finrank ℚ F * ∏ v : InfinitePlace F, (⨆ o, v (extend_with_one x o)) ^ v.mult := by
      calc _ ≤ ∏ v : InfinitePlace F, ((B : ℝ) * ⨆ o, v (extend_with_one x o)) ^ v.mult := by
            apply Finset.prod_le_prod₀
            · intro v _
              exact pow_nonneg (zero_le_one.trans (height_and_place_bounds.sup_product_ge_one (fun z => v z) (map_one v) ξ)) _
            · intro v _
              exact pow_le_pow_left₀
                (zero_le_one.trans (height_and_place_bounds.sup_product_ge_one (fun z => v z) (map_one v) ξ)) (h_all_places v) _
        _ = _ := by
            simp_rw [mul_pow]
            rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
    have hF : ∏ᶠ v : FinitePlace F, (⨆ o, v (extend_with_one ξ o)) ≤ ∏ᶠ v : FinitePlace F, (⨆ o, v (extend_with_one x o)) :=
      height_and_place_bounds.finsupp_prod_le_of_pointwise_le (fun v => height_and_place_bounds.sup_product_ge_one (fun z => v z) (map_one v) ξ)
        h_extend_bound (height_and_place_bounds.finite_place_sup_product_has_finite_mul_support x)
    have h0 : 0 ≤ ∏ᶠ v : FinitePlace F, (⨆ o, v (extend_with_one ξ o)) :=
      finprod_nonneg (fun v => zero_le_one.trans (height_and_place_bounds.sup_product_ge_one (fun z => v z) (map_one v) ξ))
    have h1 : 0 ≤ (B : ℝ) ^ Module.finrank ℚ F * ∏ v : InfinitePlace F, (⨆ o, v (extend_with_one x o)) ^ v.mult :=
      mul_nonneg (pow_nonneg b_pos_2.le _) (Finset.prod_nonneg fun v _ =>
        pow_nonneg (zero_le_one.trans (height_and_place_bounds.sup_product_ge_one (fun z => v z) (map_one v) x)) _)
    calc _ ≤ _ := mul_le_mul hA hF h0 h1
      _ = _ := by ring
  rw [logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight]
  calc Real.log (mulHeight (extend_with_one ξ))
      ≤ Real.log ((B : ℝ) ^ Module.finrank ℚ F * mulHeight (extend_with_one x)) :=
        Real.log_le_log (mulHeight_pos _) log_bound
    _ = _ := by
        rw [Real.log_mul (pow_pos b_pos_2 _).ne' (mulHeight_pos _).ne', Real.log_pow]
        ring

theorem homogeneous_degree_one_bound (P : MvPolynomial (Fin 10) ℤ) (h : P.IsHomogeneous 1) :
    P.totalDegree ≤ 1 := by
  by_cases hP : P = 0
  · simp [hP]
  · exact (h.totalDegree hP).le

theorem log_two_pow_n_le_n (n : ℕ) : Real.log ((2 ^ n : ℕ) : ℝ) ≤ n := by
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

end

end elliptic_torsion_conjecture.X.log_height_valuation_transfer

namespace elliptic_torsion_conjecture.X

open MvPolynomial NumberField IsDedekindDomain elliptic_torsion_conjecture.G elliptic_torsion_conjecture.E Height

theorem height_sum_bound_established : height_sum_bound_valuation_height_main := by
  intro F _ _ y q ξ δ lam mu hLP is_homogeneous_4 K norm_quotient_bound T' is_fourier_type S hK1 h_symplectic_hypothesis hD0 hT' total_coeff_degree hc_quotient kernel_nonzero hS
  have finrank_pos_4 : (0 : ℝ) < (Module.finrank ℚ F : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have analytic_approx : 1 ≤ T' := by
    rw [hT']
    exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have h_nonzero_6 : is_fourier_type ≠ 0 := by
    rintro rfl
    exact kernel_nonzero (by simp)
  have h1 : (T' : ℝ) * ∑ w ∈ S, Real.log (Core.adic_abv_on_spectrum w (q 0 - y 0))⁻¹ ≤
      Height.logHeight₁ (aeval ξ is_fourier_type) := by
    rw [Finset.mul_sum]
    exact (Finset.sum_le_sum fun w hw => log_height_valuation_transfer.power_comparison_log_height F w _ _ T' analytic_approx kernel_nonzero (hS w hw)).trans
      (log_height_valuation_transfer.sum_log_inverse_bounded_by_log_height F S _)
  have h2 := elliptic_torsion_conjecture.G.height_bound_polynomial_evaluation_height_bounds_and_derivations_2 F (Fin 10) is_fourier_type ξ
  have hnorm : Real.log (mv_polynomial_l1_norm_height_bounds_and_derivations is_fourier_type) ≤ (V_sum δ : ℝ) := by
    have h_coeff_eq_10 := height_and_place_bounds.coeff_norm_ge_one is_fourier_type h_nonzero_6
    calc Real.log (mv_polynomial_l1_norm_height_bounds_and_derivations is_fourier_type) ≤ Real.log ((2 ^ V_sum δ : ℕ) : ℝ) :=
          Real.log_le_log (by linarith) (by exact_mod_cast hc_quotient.2)
      _ ≤ _ := log_height_valuation_transfer.log_two_pow_n_le_n _
  have hξ : ∀ i, ξ i = aeval (append_five y q) (mu i) := by
    intro i
    have h := congrArg (aeval ξ) (hLP.2.2.1 i)
    rw [aeval_X, aeval_bind₁] at h
    rw [show (fun j => aeval ξ (lam j)) = append_five y q from funext is_homogeneous_4] at h
    exact h.symm
  have h3 := log_height_valuation_transfer.log_height_linear_polynomial_bound F (append_five y q) ξ mu (2 ^ (δ ^ 2)) Nat.one_le_two_pow
    (fun i => log_height_valuation_transfer.homogeneous_degree_one_bound _ (hLP.2.1 i).1) (fun i => (hLP.2.1 i).2) hξ
  have fatou_component : Height.logHeight (Core.concat_five_vectors y q) = Height.logHeight (extend_with_one (append_five y q)) := by
    rw [log_height_valuation_transfer.core_decomposition, logHeight_comp_equiv]
  have hδ1 : 1 ≤ δ := le_trans hK1 h_symplectic_hypothesis
  have h_log_le_2 : Real.log ((2 ^ (δ ^ 2) : ℕ) : ℝ) ≤ (V_sum δ : ℝ) := by
    refine (log_height_valuation_transfer.log_two_pow_n_le_n _).trans ?_
    have : δ ^ 2 ≤ V_sum δ := by
      unfold V_sum
      exact Nat.pow_le_pow_right hδ1 (by omega)
    exact_mod_cast this
  have h_log_height_3 := logHeight_nonneg (extend_with_one ξ)
  have degree_bound_4 : (is_fourier_type.totalDegree : ℝ) ≤ norm_quotient_bound := by exact_mod_cast total_coeff_degree
  set combined_index_type_admissible_pair_data_bundle := ∑ w ∈ S, Real.log (Core.adic_abv_on_spectrum w (q 0 - y 0))⁻¹ with hI0
  set H := Height.logHeight (Core.concat_five_vectors y q) with hH
  set d := (Module.finrank ℚ F : ℝ) with hd
  set theta_value := (V_sum δ : ℝ) with hΘ
  set hx := logHeight (extend_with_one ξ) with hhx
  set sum_type_with_bool_pair := Real.log ((2 ^ (δ ^ 2) : ℕ) : ℝ) with h_good_structure_bound
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK1
  have norm_quotient_ge_one : (1 : ℝ) ≤ norm_quotient_bound := by exact_mod_cast hD0
  have h_t_eq_k_times_bound : (T' : ℝ) = K * norm_quotient_bound := by rw [hT']; push_cast; ring
  have h_cast_nonneg_2 : 0 ≤ theta_value := Nat.cast_nonneg _
  have e1 : (is_fourier_type.totalDegree : ℝ) * hx ≤ norm_quotient_bound * hx := mul_le_mul_of_nonneg_right degree_bound_4 h_log_height_3
  have e2 : (norm_quotient_bound : ℝ) * hx ≤ norm_quotient_bound * (H + d * theta_value) := by
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    have : d * sum_type_with_bool_pair ≤ d * theta_value := mul_le_mul_of_nonneg_left h_log_le_2 finrank_pos_4.le
    linarith
  have eval_rename_sum_inr_eq_aeval_map : d * Real.log (mv_polynomial_l1_norm_height_bounds_and_derivations is_fourier_type) ≤ d * theta_value := mul_le_mul_of_nonneg_left hnorm finrank_pos_4.le
  have key : (K : ℝ) * norm_quotient_bound * combined_index_type_admissible_pair_data_bundle ≤ norm_quotient_bound * H + norm_quotient_bound * (d * theta_value) + d * theta_value := by
    rw [← h_t_eq_k_times_bound]
    linarith
  have bounded_rational_projection_with_lifting_main_implication_chains : (norm_quotient_bound : ℝ) * (d * theta_value) ≤ K * norm_quotient_bound * (d * theta_value) := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    nlinarith
  have main_implication_chain_main_implication_chains_2 : d * theta_value ≤ K * norm_quotient_bound * (d * theta_value) := by
    have : (1 : ℝ) ≤ K * norm_quotient_bound := by nlinarith
    nlinarith [mul_nonneg finrank_pos_4.le h_cast_nonneg_2]
  rw [← Finset.sum_div]
  have hK0 : (0 : ℝ) < K := by linarith
  have h_norm_pos_4 : (0 : ℝ) < norm_quotient_bound := by linarith
  have hdiff : combined_index_type_admissible_pair_data_bundle / d - (H / d / K + 2 * theta_value) =
      (K * norm_quotient_bound * combined_index_type_admissible_pair_data_bundle - (norm_quotient_bound * H + 2 * (K * norm_quotient_bound * (d * theta_value)))) / (d * K * norm_quotient_bound) := by
    field_simp
  have : (K * norm_quotient_bound * combined_index_type_admissible_pair_data_bundle - (norm_quotient_bound * H + 2 * (K * norm_quotient_bound * (d * theta_value)))) / (d * K * norm_quotient_bound) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  linarith

end elliptic_torsion_conjecture.X
