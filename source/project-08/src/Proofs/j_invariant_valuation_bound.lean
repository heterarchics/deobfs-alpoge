module
public import Proofs.modular_form_height_bound
public import Proofs.valuation_prime_factorization

@[expose] public section

noncomputable section

namespace bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois

open diophantine_approximation_height_bounds valuation_height_bounds_4 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups ModularForm Classical

namespace j_invariant_height_bound

variable {F : Type} [Field F] [NumberField F]

theorem partial_choice_extension {K : Type} [Field K] (σ : K →+* ℂ) :
    ∃ ι : AlgebraicClosure K →+* ℂ, ∀ a, ι (algebraMap K _ a) = σ a := by
  let _ := σ.toAlgebra
  exact ⟨(IsAlgClosed.lift : AlgebraicClosure K →ₐ[K] ℂ).toRingHom,
    fun a ↦ (IsAlgClosed.lift : AlgebraicClosure K →ₐ[K] ℂ).commutes a⟩

theorem discriminant_identity_under_embedding (W : WeierstrassCurve F) (φ : F →+* ℂ) :
    1728 * φ W.Δ = φ W.c₄ ^ 3 - φ W.c₆ ^ 2 := by
  have h := congrArg φ W.c_relation
  simpa [map_ofNat] using h

theorem c4_cubed_ne_c6_squared_when_nonsingular (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) (φ : F →+* ℂ) :
    φ W.c₄ ^ 3 ≠ φ W.c₆ ^ 2 := by
  intro h
  have h1 := discriminant_identity_under_embedding W φ
  rw [h, sub_self, mul_eq_zero] at h1
  rcases h1 with h1 | h1
  · norm_num at h1
  · exact hΔ ((map_eq_zero φ).1 h1)

theorem j_invariant_nonzero_under_embedding (W : WeierstrassCurve F) (φ : F →+* ℂ) :
    φ (j_invariant_variant W) = 1728 * φ W.c₄ ^ 3 / (φ W.c₄ ^ 3 - φ W.c₆ ^ 2) := by
  rw [← discriminant_identity_under_embedding, j_invariant_variant, map_div₀, map_pow, mul_div_mul_left _ _ (by norm_num : (1728 : ℂ) ≠ 0)]

theorem j_times_discriminant_equals_e4_cubed_j_invariant_height_bound (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) (φ : F →+* ℂ) (τ : ℍ)
    (μ : ℂ) (hM : is_scaled_eisenstein_pair (φ W.c₄) (φ W.c₆) τ μ) :
    φ (j_invariant_variant W) * ModularForm.discriminant τ = ModularForm.E₄ τ ^ 3 := by
  obtain ⟨hμ, h4, reduction_coordinate_height_dichotomy⟩ := hM
  have hD : φ W.Δ = μ ^ 12 * ModularForm.discriminant τ := by
    have h1 := discriminant_identity_under_embedding W φ
    rw [h4, reduction_coordinate_height_dichotomy, ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq] at *
    linear_combination h1 / 1728
  have delta_ne_zero_5 : φ W.Δ ≠ 0 := (map_ne_zero φ).2 hΔ
  have hd : ModularForm.discriminant τ ≠ 0 := by
    intro h; rw [h, mul_zero] at hD; exact delta_ne_zero_5 hD
  rw [j_invariant_variant, map_div₀, map_pow, hD, h4]
  field_simp

theorem height_one_spectrum_prime_bound_valuation_height_bounds_5_3 (w : HeightOneSpectrum (𝓞 F)) {p : ℕ} (hp : p.Prime)
    (boolean_component_weight : w.valuation F (p : F) < 1) : local_deficiency w (p : F) ≤ finrank ℚ F := by
  rw [bounded_height_framework.elliptic_curve_height_bounds_2.diophantine_approximation_main_7.valuation_equals_ramification_index_instance F w p hp boolean_component_weight]
  have := bounded_height_framework.elliptic_curve_height_bounds_2.diophantine_approximation_main_7.valuation_prime_factorization.valuation_lt_one_implies_lies_over w hp boolean_component_weight
  have : Fact p.Prime := ⟨hp⟩
  have : (Ideal.span {(p : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by exact_mod_cast hp.ne_zero)).mpr (Nat.prime_iff_prime_int.mp hp)
  let _ : Fintype ((Ideal.span {(p : ℤ)}).primesOver (𝓞 F)) := Fintype.ofFinite _
  have hsum := Ideal.sum_ramification_inertia_eq_finrank (Ideal.span {(p : ℤ)}) (𝓞 F)
  rw [NumberField.RingOfIntegers.rank] at hsum
  have hle : w.asIdeal.ramificationIdx ℤ * w.asIdeal.inertiaDeg ℤ ≤ finrank ℚ F := by
    rw [← hsum]
    exact Finset.single_le_sum (f := fun P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 F) ↦
      P.1.ramificationIdx ℤ * P.1.inertiaDeg ℤ) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ (⟨w.asIdeal, w.isPrime, inferInstance⟩ : (Ideal.span {(p : ℤ)}).primesOver (𝓞 F)))
  have hf : 0 < w.asIdeal.inertiaDeg ℤ := Ideal.inertiaDeg_pos _ ℤ
  have : w.asIdeal.ramificationIdx ℤ ≤ finrank ℚ F := le_trans (Nat.le_mul_of_pos_right _ hf) hle
  exact_mod_cast this

theorem finite_place_bound_on_special_elements {x : F} (h : ∀ w : HeightOneSpectrum (𝓞 F), w.valuation F x ≤ 1)
    (v : FinitePlace F) : v x ≤ 1 := by
  rw [← FinitePlace.mk_maximalIdeal v, FinitePlace.mk_apply, FinitePlace.norm_embedding,
    HeightOneSpectrum.adicAbv_def]
  exact_mod_cast (WithZeroMulInt.toNNReal_le_one_iff (HeightOneSpectrum.one_lt_absNorm_nnreal _)).2 (h _)

theorem no_large_prime_with_high_j_valuation (h_intro_param_7 : height_inequality_weierstrass) (W : WeierstrassCurve F) {p : ℕ}
    (w : HeightOneSpectrum (𝓞 F)) (hΔ : W.Δ ≠ 0) (hp : p.Prime) (h_pow_le_pow_7 : 20 ≤ p)
    (hd : 2 * finrank ℚ F + 1 < p) (hN : supersingular_reduction_condition W p)
    (hj : 1 < w.valuation F (j_invariant_variant W)) (boolean_component_weight : w.valuation F (p : F) ≠ 1) : False := by
  have hle : w.valuation F (p : F) ≤ 1 := by
    simpa using w.valuation_le_one (K := F) (p : 𝓞 F)
  have hlt := lt_of_le_of_ne hle boolean_component_weight
  have h1 := h_intro_param_7 F W p w hΔ hp h_pow_le_pow_7 hd hN hlt
  have h2 := height_one_spectrum_prime_bound_valuation_height_bounds_5_3 w hp hlt
  have h3 : local_deficiency w (j_invariant_variant W) ≤ -1 := by
    have h0 : w.valuation F (j_invariant_variant W) ≠ 0 := ne_of_gt (lt_trans zero_lt_one hj)
    have h4 := (WithZero.log_lt_log one_ne_zero h0).2 hj
    rw [WithZero.log_one] at h4
    unfold local_deficiency
    omega
  have hp2 : (20 : ℤ) ≤ p := by exact_mod_cast h_pow_le_pow_7
  have hd' : 2 * (finrank ℚ F : ℤ) + 1 < p := by exact_mod_cast hd
  have hP : (0 : ℤ) ≤ (p : ℤ) ^ 2 - 1 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h3 hP]

theorem ht_monotone_in_diameter {x : F} {M : ℝ} (hfin : ∀ w : HeightOneSpectrum (𝓞 F), w.valuation F x ≤ 1)
    (hinf : ∀ σ : F →+* ℂ, log (max 1 ‖σ x‖) ≤ M) : ht x ≤ M := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hf : ∑ᶠ v : FinitePlace F, log⁺ (v x) = 0 :=
    finsum_eq_zero_of_forall_eq_zero fun v ↦ (posLog_eq_zero_iff _).2 (by
      rw [abs_of_nonneg (apply_nonneg _ _)]; exact finite_place_bound_on_special_elements hfin v)
  have hi : ∑ v : InfinitePlace F, (v.mult : ℝ) * log⁺ (v x) ≤
      ∑ v : InfinitePlace F, (v.mult : ℝ) * M := by
    refine Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    rw [posLog_eq_log_max_one (apply_nonneg _ _), ← InfinitePlace.norm_embedding_eq]
    exact hinf _
  have hsum : ∑ v : InfinitePlace F, (v.mult : ℝ) * M = finrank ℚ F * M := by
    rw [← Finset.sum_mul, ← InfinitePlace.sum_mult_eq]
    push_cast
    rfl
  unfold ht
  rw [NumberField.logHeight₁_eq, hf, add_zero, div_le_iff₀ hd, mul_comm]
  exact hi.trans hsum.le

private def power_of_two_definition (m : ℕ) : ℕ := 2 ^ m

private theorem two_pow_sixteen_le_f_of_m (m : ℕ) (h : 16 ≤ m) : (2 : ℕ) ^ 16 ≤ power_of_two_definition m :=
  Nat.pow_le_pow_right (by norm_num) h

theorem two_pow_sixteen_le_security_parameter : (2 : ℕ) ^ 16 ≤ security_parameter_bound := two_pow_sixteen_le_f_of_m (2 ^ 160) (by norm_num)

theorem log_p_lower_bound_j_invariant_height_bound {p : ℕ} (hp : security_parameter_bound ≤ p) : 8 ≤ log p := by
  have pow_k_eq_16 : (2 : ℝ) ^ 16 ≤ p := by
    exact_mod_cast two_pow_sixteen_le_security_parameter.trans hp
  have h := Real.log_le_log (by positivity) pow_k_eq_16
  rw [Real.log_pow] at h
  have := Real.log_two_gt_d9
  push_cast at h
  linarith

theorem p_at_least_twenty {p : ℕ} (hp : security_parameter_bound ≤ p) : 20 ≤ p := by
  have := two_pow_sixteen_le_security_parameter
  omega

theorem entropy_correction_power_bound {L : ℝ} (hL : 8 ≤ L) : 7 * L ^ 20 + 100 ≤ L ^ 21 := by
  have h1 : (100 : ℝ) ≤ L ^ 20 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hL 20)
  have h2 : 8 * L ^ 20 ≤ L * L ^ 20 := mul_le_mul_of_nonneg_right hL (by positivity)
  have h3 : L ^ 21 = L * L ^ 20 := by ring
  linarith

theorem rho_neg_one_squared_is_one {p : ℕ} [Fact p.Prime] (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) :
    ρ (-1) * ρ (-1) = 1 := by
  rw [← map_mul]; simp

theorem rep_commutes_scalar_mult {p : ℕ} [Fact p.Prime] (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (g : SL(2, ZMod p)) (φ : (Fin 3 → ZMod p) → ℂ) (c : ℂ) (x : Fin 3 → ZMod p) :
    weil_tensor_action ρ g (fun y ↦ φ y * c) x = weil_tensor_action ρ g φ x * c := by
  simp only [weil_tensor_action, Finset.sum_mul, mul_assoc]

theorem operator_neg_one_fixes_transformed_function {p n s k : ℕ} [Fact p.Prime] (hMod : theta_series_modular_transformation_valuation_height_bounds_5) {κ : (Fin 3 → ℤ) → ℤ}
    {ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ} (h_pow_le_pow_7 : 20 ≤ p) (hT : is_admissible_triple_valuation_height_bounds_5 p n s k)
    (hS : is_valid_theta_kernel n κ) (hW : is_valid_weil_representation ρ) (τ : ℍ) :
    weil_tensor_action ρ (-1) (theta_series_mod_p κ τ) = theta_series_mod_p κ τ := by
  have hk : Even k := by
    rcases hT.2.2 with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;> decide
  funext x
  have h := (hMod p n s k κ ρ h_pow_le_pow_7 hT hS hW).1 (-1) τ x
  have hη : ModularForm.eta τ ^ s ≠ 0 := pow_ne_zero _ (ModularForm.eta_ne_zero τ.2)
  have hl : ((fun τ ↦ eta_power_theta_series κ s τ x) ∣[(k : ℤ)] (-1 : SL(2, ℤ))) τ = eta_power_theta_series κ s τ x := by
    have hd : denom (SpecialLinearGroup.toGL (-1 : SL(2, ℤ))) (τ : ℂ) = -1 := by
      simp [denom, SpecialLinearGroup.toGL]
    have hz : (-1 : ℂ) ^ (-(k : ℤ)) = 1 := by
      rw [_root_.zpow_neg, zpow_natCast, hk.neg_one_pow, inv_one]
    rw [ModularForm.SL_slash_apply, hd, ModularGroup.SL_neg_smul, one_smul, hz, mul_one]
  have hm : SpecialLinearGroup.map (Int.castRingHom (ZMod p)) (-1 : SL(2, ℤ)) = -1 := by
    ext i j; simp
  rw [hl, hm] at h
  have h' := rep_commutes_scalar_mult ρ (-1) (theta_series_mod_p κ τ) (ModularForm.eta τ ^ s) x
  have h'' : theta_series_mod_p κ τ x * ModularForm.eta τ ^ s =
      weil_tensor_action ρ (-1) (theta_series_mod_p κ τ) x * ModularForm.eta τ ^ s := by
    rw [← h']; exact h
  exact (mul_right_cancel₀ hη h'').symm

end j_invariant_height_bound

open j_invariant_height_bound in
theorem main_height_bound_or_modular_congruence : j_invariant_height_bound := by
  intro evaluate_at_onepoint h_intro_param_7 hc_quotient hMod height_product_bound F _ _ W p n s k _ κ ρ hΔ h_height_error_eq hd hN hT hS hW
  have h_pow_le_pow_7 := p_at_least_twenty h_height_error_eq
  have hp : p.Prime := Fact.out
  by_cases degree_bound_eq_2 : ∃ w : HeightOneSpectrum (𝓞 F), 1 < w.valuation F (j_invariant_variant W)
  · obtain ⟨w, hw⟩ := degree_bound_eq_2
    by_cases boolean_component_weight : w.valuation F (p : F) = 1
    · right
      obtain ⟨ι, -⟩ := partial_choice_extension (Classical.arbitrary (InfinitePlace F)).embedding
      obtain ⟨τ, μ, hτ, hM, -, -⟩ := hMod (ι (algebraMap F _ W.c₄)) (ι (algebraMap F _ W.c₆))
        (c4_cubed_ne_c6_squared_when_nonsingular W hΔ (ι.comp (algebraMap F _)))
      exact ⟨ι, τ, μ, hτ, hM, fun J left_kernel_of_one_minus_eps ↦ evaluate_at_onepoint p n s k κ ρ J F (ι.comp (algebraMap F _)) (j_invariant_variant W) τ w
        h_height_error_eq hT hS hW left_kernel_of_one_minus_eps (j_times_discriminant_equals_e4_cubed_j_invariant_height_bound W hΔ (ι.comp (algebraMap F _)) τ μ hM) hw boolean_component_weight⟩
    · exact (no_large_prime_with_high_j_valuation h_intro_param_7 W w hΔ hp h_pow_le_pow_7 hd hN hw boolean_component_weight).elim
  · push Not at degree_bound_eq_2
    by_cases h_j_bound_2 : ∀ σ : F →+* ℂ, log (max 1 ‖σ (j_invariant_variant W)‖) ≤ 7 * log p ^ 20 + 100
    · exact Or.inl ((ht_monotone_in_diameter degree_bound_eq_2 h_j_bound_2).trans (entropy_correction_power_bound (log_p_lower_bound_j_invariant_height_bound h_height_error_eq)))
    · right
      push Not at h_j_bound_2
      obtain ⟨σ, hσ⟩ := h_j_bound_2
      obtain ⟨ι, hι⟩ := partial_choice_extension σ
      obtain ⟨τ, μ, hτ, hM, -, nonvanishing_log_representation⟩ := hMod (σ W.c₄) (σ W.c₆) (c4_cubed_ne_c6_squared_when_nonsingular W hΔ σ)
      rw [← j_invariant_nonzero_under_embedding] at nonvanishing_log_representation
      have hasFDeriv_im_of_hasDerivAt : log p ^ 20 ≤ τ.im := by linarith
      refine ⟨ι, τ, μ, hτ, by rw [hι, hι]; exact hM, fun J left_kernel_of_one_minus_eps ↦ ?_⟩
      exact hc_quotient p n κ ρ J τ h_height_error_eq hT.1 hS hW (rho_neg_one_squared_is_one ρ) (operator_neg_one_fixes_transformed_function height_product_bound h_pow_le_pow_7 hT hS hW τ)
        left_kernel_of_one_minus_eps hτ hasFDeriv_im_of_hasDerivAt

end bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois
