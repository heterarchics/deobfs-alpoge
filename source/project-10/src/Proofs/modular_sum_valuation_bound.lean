module
public import Proofs.modular_period_subgroups
public import Proofs.modular_transform_shift

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

theorem modular_sum_decomposition_valuation_height_bounds_5 {Φ : ℍ → ℂ} {M N h : ℕ} (hh : 0 < h) (hMN : M ∣ N)
    (hΦ : ∀ γ ∈ Gamma0 M, ∀ τ τ' : ℍ, modular_action_difference Φ γ τ = modular_action_difference Φ γ τ') {γ : SL(2, ℤ)}
    (hγ : γ ∈ Gamma0 N) (ρ : Equiv.Perm (Fin h)) (δ : Fin h → SL(2, ℤ))
    (hδ : ∀ i, δ i * γ⁻¹ ∈ Gamma1 N ∧
      !![1, ((i : ℕ) : ℤ); 0, (h : ℤ)] * (γ : Matrix (Fin 2) (Fin 2) ℤ) =
        (δ i : Matrix (Fin 2) (Fin 2) ℤ) * !![1, ((ρ i : ℕ) : ℤ); 0, (h : ℤ)]) :
    ∃ g ∈ Gamma1 M, ∀ τ : ℍ,
      ∑ i ∈ Finset.range h, Φ (modular_transform_shift_divide h i (γ • τ)) - ∑ i ∈ Finset.range h, Φ (modular_transform_shift_divide h i τ) =
        h * modular_action_difference Φ γ τ + modular_action_difference Φ g τ := by
  have h_gamma_exists : Gamma1 N ≤ Gamma1 M := gamma1_subgroup_divisibility hMN
  have h_conj_product : Gamma0 N ≤ Gamma0 M := gamma0_subgroup_divisibility hMN
  have hg : ∀ i ∈ (Finset.univ : Finset (Fin h)), δ i * γ⁻¹ ∈ Gamma1 M := fun i _ => h_gamma_exists (hδ i).1
  obtain ⟨g, h_vec_mul_zero_2, h_mem_graded_ideal⟩ :=
    period_sum_in_subgroup (Gamma1_in_Gamma0 M) hΦ Finset.univ (fun i => δ i * γ⁻¹) hg
  refine ⟨g, h_vec_mul_zero_2, fun τ => ?_⟩
  have key : ∀ i : Fin h, Φ (modular_transform_shift_divide h i (γ • τ)) =
      Φ (modular_transform_shift_divide h (ρ i) τ) + modular_action_difference Φ (δ i * γ⁻¹) τ + modular_action_difference Φ γ τ := by
    intro i
    have hgi : δ i * γ⁻¹ ∈ Gamma0 M := Gamma1_in_Gamma0 M (hg i (Finset.mem_univ i))
    rw [modular_transform_equivariance hh (hδ i).2 τ]
    have h1 := period_additivity_on_product hΦ hgi γ (modular_transform_shift_divide h (ρ i) τ)
    rw [inv_mul_cancel_right, hΦ _ hgi (modular_transform_shift_divide h (ρ i) τ) τ,
      hΦ _ (h_conj_product hγ) (modular_transform_shift_divide h (ρ i) τ) τ] at h1
    simp only [modular_action_difference] at h1 ⊢
    linear_combination h1
  have hsum : ∑ i ∈ Finset.range h, Φ (modular_transform_shift_divide h i (γ • τ)) =
      ∑ i : Fin h, Φ (modular_transform_shift_divide h i (γ • τ)) :=
    (Fin.sum_univ_eq_sum_range (fun i => Φ (modular_transform_shift_divide h i (γ • τ))) h).symm
  have hsum' : ∑ i ∈ Finset.range h, Φ (modular_transform_shift_divide h i τ) = ∑ i : Fin h, Φ (modular_transform_shift_divide h (ρ i) τ) := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => Φ (modular_transform_shift_divide h i τ)) h]
    exact (Equiv.sum_comp ρ (fun i : Fin h => Φ (modular_transform_shift_divide h i τ))).symm
  rw [hsum, hsum', h_mem_graded_ideal τ]
  simp only [key, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  ring

end valuation_height_bounds_4
