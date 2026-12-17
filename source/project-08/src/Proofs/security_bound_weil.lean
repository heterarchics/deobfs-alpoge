module
public import Proofs.modular_form_height_bound

@[expose] public section

namespace bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois

open diophantine_approximation_height_bounds valuation_height_bounds_4 NumberField Real Module UpperHalfPlane
open scoped MatrixGroups ModularForm Classical

namespace security_parameter_bounds

private def power_of_two_definition (m : ℕ) : ℕ := 2 ^ m

private lemma two_pow_m_ge_twenty (m : ℕ) (h : 5 ≤ m) : 20 ≤ power_of_two_definition m :=
  (by norm_num : 20 ≤ 2 ^ 5).trans (Nat.pow_le_pow_right (by norm_num) h)

private lemma security_bound_ge_twenty : 20 ≤ security_parameter_bound := two_pow_m_ge_twenty (2 ^ 160) (by norm_num)

private lemma exists_n_congruent_mod_8 {p : ℕ} (hp : p % 2 = 1) :
    ∃ n : ℕ, (n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19) ∧ 8 ∣ n + p := by
  rcases (by omega : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7) with h | h | h | h
  · exact ⟨7, by omega, by omega⟩
  · exact ⟨13, by omega, by omega⟩
  · exact ⟨19, by omega, by omega⟩
  · exact ⟨1, by omega, by omega⟩

private lemma orbit_sum_weil_action_linear_in_third_argument {p : ℕ} [Fact p.Prime] (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (φ : (Fin 3 → ZMod p) → ℂ) (c : ℂ) (x : Fin 3 → ZMod p) :
    orbit_sum_weil_action ρ J (fun y => φ y * c) x = orbit_sum_weil_action ρ J φ x * c := by
  simp only [orbit_sum_weil_action, weil_tensor_action, Finset.sum_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun y _ => ?_
  ring

end security_parameter_bounds

open security_parameter_bounds in
theorem full_hypothesis_chain_for_final_result_main : security_parameter_bounds := by
  intro h_frobenius_2 h_weight_le_submodule h_intro_var2 h_intro_var_35 h_intro_var_39 hypothesis_f h_intro_22 h_intro_44 h_intro_var_8 h_extra_46 computable_bound log_bounded hMod hInt twisted_period_equiv h_extra_45
    l_prime_exists term_olvbzp h_intro_param_7 h_param_16 F _ _ W p hΔ hp h_height_error_eq total_coeff_degree hN
  have : Fact p.Prime := ⟨hp⟩
  have h_pow_le_pow_7 : 20 ≤ p := security_bound_ge_twenty.trans h_height_error_eq
  have hodd : p % 2 = 1 := by
    rcases Nat.even_or_odd p with he | ho
    · rcases hp.eq_one_or_self_of_dvd 2 (even_iff_two_dvd.mp he) with h' | h' <;> omega
    · exact Nat.odd_iff.mp ho
  have h3 : p % 3 ≠ 0 := by
    intro h
    rcases hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h) with h' | h' <;> omega
  obtain ⟨n, hn, h_eight_m_sq⟩ := exists_n_congruent_mod_8 hodd
  set k : ℕ := if p % 3 = 2 then 2 else 10 with hk
  set s : ℕ := if p % 3 = 2 then 1 else 17 with hs
  have hType : is_admissible_triple_valuation_height_bounds_5 p n s k := by
    refine ⟨hn, h_eight_m_sq, ?_⟩
    by_cases h : p % 3 = 2
    · exact Or.inl ⟨h, by simp [hs, h], by simp [hk, h]⟩
    · exact Or.inr ⟨by omega, by simp [hs, h], by simp [hk, h]⟩
  obtain ⟨κ, hκ⟩ := computable_bound n hn
  obtain ⟨ρ, hρ⟩ := log_bounded p (by omega)
  rcases h_frobenius_2 term_olvbzp h_intro_param_7 h_param_16 h_extra_45 hMod F W p n s k κ ρ hΔ h_height_error_eq total_coeff_degree hN hType hκ hρ with
    h_j_bound_2 | ⟨ι, τ, μ, -, hμ, kernel_nonzero⟩
  · exact Or.inl h_j_bound_2
  right
  obtain ⟨J, L, _, _, _, alg_map_to_complex, z, hcyc, left_kernel_of_one_minus_eps, h_step, hz⟩ :=
    h_weight_le_submodule l_prime_exists F W p n s k κ ρ ι τ μ hΔ h_pow_le_pow_7 hType hκ hρ hμ hN
  have hypothesis_name : modular_form_congruence_condition W p s k κ ρ J z := by
    refine ⟨alg_map_to_complex, τ, μ, ?_, hz⟩
    rw [h_step, h_step]
    exact hμ
  obtain ⟨x, hx⟩ : ∃ x, orbit_sum_weil_action ρ J (theta_series_mod_p κ τ) x ≠ 0 := by
    by_contra h
    push Not at h
    exact kernel_nonzero J left_kernel_of_one_minus_eps (funext h)
  have hzx : z x ≠ 0 := by
    intro h0
    have h1 := hz x
    rw [h0, map_zero] at h1
    have h2 : orbit_sum_weil_action ρ J (eta_power_theta_series κ s τ) x = orbit_sum_weil_action ρ J (theta_series_mod_p κ τ) x * ModularForm.eta τ ^ s :=
      orbit_sum_weil_action_linear_in_third_argument ρ J _ _ x
    rw [h2] at h1
    exact mul_ne_zero (pow_ne_zero _ hμ.1) (mul_ne_zero hx (pow_ne_zero _ (ModularForm.eta_ne_zero τ.2)))
      h1.symm
  have evaluate_at_onepoint := h_intro_var2 hInt (h_intro_var_39 hMod (hypothesis_f hMod))
  have limit_of_frobenius_twists := h_intro_var_35 hMod twisted_period_equiv h_extra_45 (hypothesis_f hMod) h_intro_22 h_intro_44 h_intro_var_8 h_extra_46
  exact ⟨L, inferInstance, inferInstance, inferInstance, z x, hcyc, hzx,
    fun w => evaluate_at_onepoint F W p n s k κ ρ J L z hΔ h_pow_le_pow_7 hType hκ hρ hcyc hypothesis_name w x,
    fun σ => limit_of_frobenius_twists F W p n s k κ ρ J L z hΔ h_height_error_eq hType hκ hρ hypothesis_name σ x⟩

end bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois
