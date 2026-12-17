module
public import Proofs.cusp_form_integral_decay

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

noncomputable def modular_action_difference (Φ : ℍ → ℂ) (γ : SL(2, ℤ)) (τ : ℍ) : ℂ := Φ (γ • τ) - Φ τ

theorem gamma0_subgroup_divisibility {M N : ℕ} (h : M ∣ N) : Gamma0 N ≤ Gamma0 M := by
  intro γ hγ
  rw [Gamma0_mem] at hγ ⊢
  simpa using congrArg (ZMod.castHom h (ZMod M)) hγ

theorem gamma1_subgroup_divisibility {M N : ℕ} (h : M ∣ N) : Gamma1 N ≤ Gamma1 M := by
  intro γ hγ
  rw [Gamma1_mem] at hγ ⊢
  obtain ⟨h1, h2, h3⟩ := hγ
  refine ⟨?_, ?_, ?_⟩
  · have h_coeff_eq_8 := congrArg (ZMod.castHom h (ZMod M)) h1
    rwa [map_intCast, map_one] at h_coeff_eq_8
  · have h2' := congrArg (ZMod.castHom h (ZMod M)) h2
    rwa [map_intCast, map_one] at h2'
  · simpa using congrArg (ZMod.castHom h (ZMod M)) h3

theorem period_additivity_on_product {Φ : ℍ → ℂ} {Γ : Subgroup SL(2, ℤ)}
    (hΦ : ∀ γ ∈ Γ, ∀ τ τ' : ℍ, modular_action_difference Φ γ τ = modular_action_difference Φ γ τ') {γ₁ : SL(2, ℤ)} (h₁ : γ₁ ∈ Γ)
    (γ₂ : SL(2, ℤ)) (τ : ℍ) : modular_action_difference Φ (γ₁ * γ₂) τ = modular_action_difference Φ γ₁ τ + modular_action_difference Φ γ₂ τ := by
  have h := hΦ γ₁ h₁ (γ₂ • τ) τ
  simp only [modular_action_difference, mul_smul] at h ⊢
  linear_combination h

theorem period_power_homomorphism {Φ : ℍ → ℂ} {Γ : Subgroup SL(2, ℤ)}
    (hΦ : ∀ γ ∈ Γ, ∀ τ τ' : ℍ, modular_action_difference Φ γ τ = modular_action_difference Φ γ τ') {γ : SL(2, ℤ)} (hγ : γ ∈ Γ) (n : ℤ)
    (τ : ℍ) : modular_action_difference Φ (γ ^ n) τ = n * modular_action_difference Φ γ τ := by
  have hinv : modular_action_difference Φ γ⁻¹ τ = -modular_action_difference Φ γ τ := by
    have h := period_additivity_on_product hΦ hγ γ⁻¹ τ
    rw [mul_inv_cancel, show modular_action_difference Φ 1 τ = 0 by simp [modular_action_difference]] at h
    linear_combination -h
  induction n using Int.induction_on with
  | zero => simp [modular_action_difference]
  | succ k ih =>
    rw [zpow_add_one, period_additivity_on_product hΦ (zpow_mem hγ _), ih]
    push_cast
    ring
  | pred k ih =>
    rw [zpow_sub_one, period_additivity_on_product hΦ (zpow_mem hγ _), ih, hinv]
    push_cast
    ring

theorem period_sum_in_subgroup {Φ : ℍ → ℂ} {Γ H : Subgroup SL(2, ℤ)} (hH : H ≤ Γ)
    (hΦ : ∀ γ ∈ Γ, ∀ τ τ' : ℍ, modular_action_difference Φ γ τ = modular_action_difference Φ γ τ') {ι : Type*} (s : Finset ι)
    (g : ι → SL(2, ℤ)) (hg : ∀ i ∈ s, g i ∈ H) :
    ∃ g' ∈ H, ∀ τ : ℍ, modular_action_difference Φ g' τ = ∑ i ∈ s, modular_action_difference Φ (g i) τ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_mem H, fun τ => by simp [modular_action_difference]⟩
  | @insert i s hi ih =>
    obtain ⟨g', hg', hτ⟩ := ih fun j hj => hg j (Finset.mem_insert_of_mem hj)
    have hgi := hg i (Finset.mem_insert_self i s)
    refine ⟨g i * g', mul_mem hgi hg', fun τ => ?_⟩
    rw [period_additivity_on_product hΦ (hH hgi), hτ, Finset.sum_insert hi]

end valuation_height_bounds_4
