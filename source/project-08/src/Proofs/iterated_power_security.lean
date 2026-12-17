module
public import Proofs.torsion_modular_construction

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups ModularForm

private lemma existence_n_s_k (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) :
    ∃ n s k, is_admissible_triple_valuation_height_bounds_5 p n s k ∧ k = if p % 3 = 2 then 2 else 10 := by
  have h3 : p % 3 = 1 ∨ p % 3 = 2 := by
    have : p % 3 ≠ 0 := by
      intro h
      have := (Nat.Prime.eq_one_or_self_of_dvd hp 3 (Nat.dvd_of_mod_eq_zero h))
      omega
    omega
  have h2 : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · omega
    · exact h
  obtain ⟨n, hn, z_sub_x_ne_zero⟩ : ∃ n, (n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19) ∧ 8 ∣ n + p := by
    have : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
    rcases this with h | h | h | h
    · exact ⟨7, by omega, by omega⟩
    · exact ⟨13, by omega, by omega⟩
    · exact ⟨19, by omega, by omega⟩
    · exact ⟨1, by omega, by omega⟩
  rcases h3 with h | h
  · exact ⟨n, 17, 10, ⟨hn, z_sub_x_ne_zero, Or.inr ⟨h, rfl, rfl⟩⟩, by simp [h]⟩
  · exact ⟨n, 1, 2, ⟨hn, z_sub_x_ne_zero, Or.inl ⟨h, rfl, rfl⟩⟩, by simp [h]⟩

private lemma extend_ring_hom_to_algebraic_closure {F : Type} [Field F] (φ : F →+* ℂ) :
    ∃ ι : AlgebraicClosure F →+* ℂ, ∀ x, ι (algebraMap F _ x) = φ x := by
  let _ : Algebra F ℂ := φ.toAlgebra
  refine ⟨(IsAlgClosed.lift : AlgebraicClosure F →ₐ[F] ℂ).toRingHom, fun x => ?_⟩
  exact (IsAlgClosed.lift : AlgebraicClosure F →ₐ[F] ℂ).commutes x

private lemma j_invariant_nonzero_under_embedding {F : Type} [Field F] (W : WeierstrassCurve F) (φ : F →+* ℂ) (hΔ : W.Δ ≠ 0) :
    φ W.c₄ ^ 3 ≠ φ W.c₆ ^ 2 ∧
      φ (j_invariant_variant W) = 1728 * φ W.c₄ ^ 3 / (φ W.c₄ ^ 3 - φ W.c₆ ^ 2) := by
  have hrel : 1728 * W.Δ = W.c₄ ^ 3 - W.c₆ ^ 2 := W.c_relation
  have h_alg_extension_eq : 1728 * φ W.Δ = φ W.c₄ ^ 3 - φ W.c₆ ^ 2 := by
    have := congrArg φ hrel
    simp only [map_mul, map_sub, map_pow, map_ofNat] at this
    exact this
  have hD : φ W.Δ ≠ 0 := (map_ne_zero φ).mpr hΔ
  have kernel_nonzero : φ W.c₄ ^ 3 - φ W.c₆ ^ 2 ≠ 0 := by
    rw [← h_alg_extension_eq]; exact mul_ne_zero (by norm_num) hD
  refine ⟨fun h => kernel_nonzero (by rw [h, sub_self]), ?_⟩
  rw [← h_alg_extension_eq, j_invariant_variant, map_div₀, map_pow]
  field_simp

private lemma quadratic_factorization_roots {r u v : ℂ} (h : r ^ 2 - (u + v) * r + u * v = 0) :
    r = u ∨ r = v := by
  have : (r - u) * (r - v) = 0 := by linear_combination h
  rcases mul_eq_zero.mp this with h | h
  · exact Or.inl (sub_eq_zero.mp h)
  · exact Or.inr (sub_eq_zero.mp h)

private def tower_double_exp_valuation_height_bounds_5 (k : ℕ) : ℕ := 2 ^ 2 ^ k

private lemma security_parameter_equals_iterated_power_160 : security_parameter_bound = tower_double_exp_valuation_height_bounds_5 160 := rfl

private lemma iterated_power_of_two_lower_bound_valuation_height_bounds_5_3 (k : ℕ) (hk : 3 ≤ k) : 20 ≤ tower_double_exp_valuation_height_bounds_5 k := by
  unfold tower_double_exp_valuation_height_bounds_5
  have h1 : 2 ^ 3 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have h2 : 2 ^ 2 ^ 3 ≤ 2 ^ 2 ^ k := Nat.pow_le_pow_right (by norm_num) h1
  calc 20 ≤ 2 ^ 2 ^ 3 := by norm_num
    _ ≤ 2 ^ 2 ^ k := h2

private lemma prime_ge_twenty {p : ℕ} (h : security_parameter_bound ≤ p) : 20 ≤ p := by
  rw [security_parameter_equals_iterated_power_160] at h
  have := iterated_power_of_two_lower_bound_valuation_height_bounds_5_3 160 (by norm_num)
  omega

private lemma log_power_bound_for_p_ge_20 {p : ℕ} (h : 20 ≤ p) : (100 : ℝ) ≤ log p ^ 20 := by
  have h2 : (2 : ℝ) ≤ log p := by
    have pow_k_eq_16 : log (16 : ℝ) ≤ log p :=
      Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 16 ≤ p))
    have : log (16 : ℝ) = 4 * log 2 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
    have := Real.log_two_gt_d9
    linarith
  calc (100 : ℝ) ≤ 2 ^ 20 := by norm_num
    _ ≤ log p ^ 20 := pow_le_pow_left₀ (by norm_num) h2 20

private lemma neg_one_fixes_theta (alt_path_symplectic : theta_series_modular_transformation_valuation_height_bounds_5) (p n s k : ℕ) [Fact p.Prime]
    (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (h_pow_le_pow_7 : 20 ≤ p)
    (entropy_bound_fn : is_admissible_triple_valuation_height_bounds_5 p n s k) (hκ : is_valid_theta_kernel n κ) (hρ : is_valid_weil_representation ρ) (τ : ℍ) :
    weil_tensor_action ρ (-1) (theta_series_mod_p κ τ) = theta_series_mod_p κ τ := by
  have hk : Even k := by
    rcases entropy_bound_fn.2.2 with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;> decide
  have hT := (alt_path_symplectic p n s k κ ρ h_pow_le_pow_7 entropy_bound_fn hκ hρ).1 (-1) τ
  have is_unit_preserved_under_ring_map : SpecialLinearGroup.map (Int.castRingHom (ZMod p)) (-1 : SL(2, ℤ)) = -1 := by
    simp
  have inv_log_sq_bound : ModularForm.eta (τ : ℂ) ^ s ≠ 0 := pow_ne_zero _ (ModularForm.eta_ne_zero τ.im_pos)
  funext x
  have h := hT x
  rw [is_unit_preserved_under_ring_map, ModularForm.SL_slash_apply] at h
  have aeval_homogeneous_scaling_span_integrality_transcendence : ((-1 : SL(2, ℤ)) • τ) = τ := by
    rw [show (-1 : SL(2, ℤ)) = -(1 : SL(2, ℤ)) by rfl, ModularGroup.SL_neg_smul, one_smul]
  have hden : UpperHalfPlane.denom ((-1 : SL(2, ℤ)) : GL (Fin 2) ℝ) τ = -1 := by
    simp [UpperHalfPlane.denom]
  rw [aeval_homogeneous_scaling_span_integrality_transcendence, hden] at h
  have house_pow_le_pow_house : ((-1 : ℂ)) ^ (-(k : ℤ)) = 1 := by
    rw [_root_.zpow_neg, Even.neg_one_zpow (by exact_mod_cast hk), inv_one]
  rw [house_pow_le_pow_house, mul_one] at h
  have h_linear_map_3 : weil_tensor_action ρ (-1) (eta_power_theta_series κ s τ) x =
      weil_tensor_action ρ (-1) (theta_series_mod_p κ τ) x * ModularForm.eta (τ : ℂ) ^ s := by
    simp only [weil_tensor_action, eta_power_theta_series, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => by ring
  rw [h_linear_map_3, eta_power_theta_series] at h
  exact (mul_right_cancel₀ inv_log_sq_bound h).symm

theorem main_theorem_valuation_height_bounds_5_4 : full_hypotheses_bundle_for_main_theorem := by
  intro computable_bound log_bounded alt_path_symplectic h_extra_45 h_intro_24 h_intro_9 evaluate_at_onepoint h_intro_param_7 hc_quotient h_transfer_property h_intro_var_21 h_roth_theorem F _ _ W p T hΔ hp h_height_error_eq
    hd add_order_eq_n hnot dg_deg_bot_eq
  have : Fact p.Prime := ⟨hp⟩
  have h_pow_le_pow_7 : 20 ≤ p := prime_ge_twenty h_height_error_eq
  have h5 : 5 ≤ p := by omega
  obtain ⟨n, s, k, entropy_bound_fn, hk⟩ := existence_n_s_k p hp h5
  have hn := entropy_bound_fn.1
  obtain ⟨κ, hκ⟩ := computable_bound n hn
  obtain ⟨ρ, hρ⟩ := log_bounded p h5
  have wronskian_vanishing_membership : independent_p_torsion_pair W p T := ⟨add_order_eq_n, hnot, dg_deg_bot_eq⟩
  obtain ⟨x, y, hxy⟩ := h_intro_24 F W p T hΔ hp h5 wronskian_vanishing_membership
  rcases h_intro_9 F W p n s k κ ρ T hΔ h_height_error_eq entropy_bound_fn hκ hρ wronskian_vanishing_membership with hθ | house_zero_eq_zero_house_function_and_theta_polynomials
  · right
    rw [← hk]
    exact hθ
  left
  have place : ∀ φ : F →+* ℂ, ∃ (τ : ℍ) (μ : ℂ) (J : Matrix (Fin 2) (Fin 2) (ZMod p))
      (a b : Fin 2 → ZMod p) (c : ZMod p), τ ∈ ModularGroup.fd ∧ is_scaled_eisenstein_pair (φ W.c₄) (φ W.c₆) τ μ ∧
      log (max 1 ‖φ (j_invariant_variant W)‖) ≤ 7 * τ.im + 100 ∧ c ≠ 0 ∧ a ≠ 0 ∧ b ≠ 0 ∧ a ᵥ* J = c • a ∧
      b ᵥ* J = -c • b ∧ φ x = discriminant_ratio_valuation_height_bounds_5 τ a + discriminant_ratio_valuation_height_bounds_5 τ b ∧ φ y = discriminant_ratio_valuation_height_bounds_5 τ a * discriminant_ratio_valuation_height_bounds_5 τ b ∧
      orbit_sum_weil_action ρ J (theta_series_mod_p κ τ) = 0 := by
    intro φ
    obtain ⟨ι, hι⟩ := extend_ring_hom_to_algebraic_closure φ
    obtain ⟨kernel_nonzero, hj⟩ := j_invariant_nonzero_under_embedding W φ hΔ
    obtain ⟨τ, μ, hfd, infimum_related_value, -, nonvanishing_log_representation⟩ := h_extra_45 (φ W.c₄) (φ W.c₆) kernel_nonzero
    have h_j_related : is_scaled_eisenstein_pair (ι (algebraMap F _ W.c₄)) (ι (algebraMap F _ W.c₆)) τ μ := by
      rw [hι, hι]; exact infimum_related_value
    obtain ⟨J, a, b, c, hc, ha, hb, haJ, h_left_kernel_3, hra, computable_bound_existence_established, hs0⟩ := house_zero_eq_zero_house_function_and_theta_polynomials ι τ μ h_j_related
    refine ⟨τ, μ, J, a, b, c, hfd, infimum_related_value, by rw [hj]; exact nonvanishing_log_representation, hc, ha, hb, haJ, h_left_kernel_3, ?_, ?_, hs0⟩
    · rw [← hι, hxy.1, map_add, hra, computable_bound_existence_established]
    · rw [← hι, hxy.2, map_mul, hra, computable_bound_existence_established]
  apply h_roth_theorem F W p T x y hΔ hp h_height_error_eq wronskian_vanishing_membership hxy
  · rintro w hw hwp ⟨hx, hy⟩
    obtain ⟨φ⟩ := (inferInstance : Nonempty (F →+* ℂ))
    obtain ⟨τ, μ, J, a, b, c, -, infimum_related_value, -, hc, ha, hb, haJ, h_left_kernel_3, hsx, hsy, hs0⟩ := place φ
    exact evaluate_at_onepoint p n s k κ ρ J a b c F W φ τ μ x y w h_height_error_eq entropy_bound_fn hκ hρ hΔ hc ha hb haJ h_left_kernel_3 infimum_related_value hsx hsy
      hw hwp hx hy hs0
  · intro w hw hwp
    exact h_intro_param_7 F W p T x y w hΔ hp h_pow_le_pow_7 hd wronskian_vanishing_membership hxy hw hwp
  · intro φ r hr
    obtain ⟨τ, μ, J, a, b, c, hfd, infimum_related_value, -, hc, ha, hb, -, -, hsx, hsy, -⟩ := place φ
    obtain ⟨kernel_nonzero, hj⟩ := j_invariant_nonzero_under_embedding W φ hΔ
    rw [hsx, hsy] at hr
    rw [hj]
    rcases quadratic_factorization_roots hr with rfl | rfl
    · exact h_intro_var_21 p τ _ _ μ _ h5 hfd infimum_related_value kernel_nonzero ha
    · exact h_intro_var_21 p τ _ _ μ _ h5 hfd infimum_related_value kernel_nonzero hb
  · intro φ
    obtain ⟨τ, μ, J, a, b, c, hfd, infimum_related_value, nonvanishing_log_representation, hc, ha, hb, haJ, h_left_kernel_3, hsx, hsy, hs0⟩ := place φ
    obtain ⟨kernel_nonzero, hj⟩ := j_invariant_nonzero_under_embedding W φ hΔ
    by_cases hy : log p ^ 20 ≤ τ.im
    · right
      by_cases ha0 : a 0 = 0
      · refine ⟨discriminant_ratio_valuation_height_bounds_5 τ a, by rw [hsx, hsy]; ring, ?_⟩
        have hl : discriminant_ratio_valuation_height_bounds_5 τ a = discriminant_ratio_valuation_height_bounds_5 τ (![0, 1] : Fin 2 → ZMod p) := by
          simp [discriminant_ratio_valuation_height_bounds_5, ha0]
        rw [hl, hj]
        exact h_transfer_property p τ _ _ μ h5 hfd infimum_related_value kernel_nonzero
      by_cases corollary_Q : b 0 = 0
      · refine ⟨discriminant_ratio_valuation_height_bounds_5 τ b, by rw [hsx, hsy]; ring, ?_⟩
        have hl : discriminant_ratio_valuation_height_bounds_5 τ b = discriminant_ratio_valuation_height_bounds_5 τ (![0, 1] : Fin 2 → ZMod p) := by
          simp [discriminant_ratio_valuation_height_bounds_5, corollary_Q]
        rw [hl, hj]
        exact h_transfer_property p τ _ _ μ h5 hfd infimum_related_value kernel_nonzero
      have hneg : ρ (-1) * ρ (-1) = 1 := by rw [← map_mul]; simp
      exact absurd hs0 (hc_quotient p n κ ρ J a b c τ h_height_error_eq hn hκ hρ hneg
        (neg_one_fixes_theta alt_path_symplectic p n s k κ ρ h_pow_le_pow_7 entropy_bound_fn hκ hρ τ) hc ha hb haJ h_left_kernel_3 ha0 corollary_Q hfd hy)
    · left
      push Not at hy
      have := log_power_bound_for_p_ge_20 h_pow_le_pow_7
      linarith

end valuation_height_bounds_4
