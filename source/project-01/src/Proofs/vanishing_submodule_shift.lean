import Mathlib
import Proofs.analytic_closure_props

set_option autoImplicit false
namespace bilinear_form_shift_operator

private def vanishing_submodule_bilinear_form_shift_operator {ι : Type} (r : ℕ) (f : Fin r → (ι → ℝ) → ℂ) (L : AddSubgroup (ι → ℤ))
    (ω : ι → ℤ) (n : ℕ) : Submodule ℂ (Fin r → ℂ) where
  carrier := {ξ | ∀ j : ℤ, ∀ a ∈ L, ∑ i, ξ i * f i (((j : ℝ) / 2 ^ n) • evaluate_over_D ω + evaluate_over_D a) = 0}
  add_mem' := by
    intro ξ ζ hξ hζ j a ha
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, hξ j a ha,
      hζ j a ha, add_zero]
  zero_mem' := by
    intro j a ha
    simp
  smul_mem' := by
    intro c ξ hξ j a ha
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum,
      hξ j a ha, mul_zero]

private lemma vanishing_submodule_antitone {ι : Type} (r : ℕ) (f : Fin r → (ι → ℝ) → ℂ)
    (L : AddSubgroup (ι → ℤ)) (ω : ι → ℤ) (n : ℕ) :
    vanishing_submodule_bilinear_form_shift_operator r f L ω (n + 1) ≤ vanishing_submodule_bilinear_form_shift_operator r f L ω n := by
  intro ξ hξ j a ha
  have h := hξ (2 * j) a ha
  have existence_special_eigenvector : ((2 * j : ℤ) : ℝ) / 2 ^ (n + 1) = (j : ℝ) / 2 ^ n := by
    push_cast
    rw [pow_succ]
    field_simp
  rw [existence_special_eigenvector] at h
  exact h

theorem composite_implication_bilinear_form_shift_operator : index_type_main → etale_subring_valuation → small_height_null_vector := by
  intro hA1 ideal_to_etale ι _ _ E J r f L N ω W hN hL hf hW hξ
  set V := vanishing_submodule_bilinear_form_shift_operator r f L ω
  have hanti : Antitone V := antitone_nat_of_succ_le (vanishing_submodule_antitone r f L ω)
  have kernel_nonzero : ∀ n, V n ≠ ⊥ := by
    intro n h
    obtain ⟨ξ, xi_ne_zero, h_xi_pow_eq_one⟩ := hξ n
    have hmem : ξ ∈ V n := h_xi_pow_eq_one
    rw [h, Submodule.mem_bot] at hmem
    exact xi_ne_zero hmem
  obtain ⟨n₀, hn₀⟩ : ∃ n₀, ∀ n, Module.finrank ℂ (V n₀) ≤ Module.finrank ℂ (V n) := by
    obtain ⟨n₀, h⟩ := Nat.sInf_mem (Set.range_nonempty fun n => Module.finrank ℂ (V n))
    refine ⟨n₀, fun n => ?_⟩
    have h' : Module.finrank ℂ (V n₀) = _ := h
    rw [h']
    exact Nat.sInf_le ⟨n, rfl⟩
  have cubic_diophantine_bound_for_helper_fn : ∀ n, V n₀ ≤ V n := by
    intro n
    have hmax : V (max n n₀) = V n₀ :=
      Submodule.eq_of_le_of_finrank_le (hanti (le_max_right n n₀)) (hn₀ _)
    exact hmax ▸ hanti (le_max_left n n₀)
  obtain ⟨ξ, h_kernel_nonzero_3, xi_ne_zero⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (kernel_nonzero n₀)
  obtain ⟨W', hW', house_zero_eq_zero_house_function_and_theta_polynomials⟩ := ideal_to_etale ι E J (fun p => ∑ i, ξ i * f i p) L N ω hN hL
    ((hA1 ι E J).2.2 r ξ f hf) (fun n j a ha => cubic_diophantine_bound_for_helper_fn n h_kernel_nonzero_3 j a ha)
  exact ⟨ξ, xi_ne_zero, fun x hx => house_zero_eq_zero_house_function_and_theta_polynomials x (hW.2 hW' hx)⟩

end bilinear_form_shift_operator
