module
public import Proofs.gaussian_theta_transitivity

@[expose] public section

namespace bounded_height_framework.gaussian_theta_transformations

open Matrix

theorem main_theorem_five_gaussian_theta_transformations : main_theorem_5_2 := by
  intro hB hE h_inj_result hInj left_kernel_of_one_minus_eps g
  obtain ⟨K, hK, h_k_exists_3⟩ := hE g
  refine ⟨K, hK, fun M hM eval_homogeneous_division_equivalence τ τ' hτ hτ' log_height_div => ?_⟩
  have h2 : 2 ∣ M := dvd_trans ⟨K, rfl⟩ eval_homogeneous_division_equivalence
  have hKM : K ∣ M := dvd_trans ⟨2, by ring⟩ eval_homogeneous_division_equivalence
  have bound_helper := fun p q => hB g 2 M τ τ' p q hM h2 hτ.1 hτ'.1 log_height_div
  obtain ⟨R, b, hF'⟩ := h_inj_result g τ τ' hτ hτ' (h_k_exists_3 M hM hKM τ τ' hτ hτ' bound_helper)
  have almost_every : ∀ p q, ∃ p' q' : Fin g → ℤ, R *ᵥ combined_index_map τ M p q + b =
      combined_index_map τ' M p q + ((2 : ℕ) : ℂ) • shift_vector τ' p' q' := by
    intro p q
    obtain ⟨κ₁, hκ₁, e₁⟩ := hF' (combined_index_map τ M p q)
    obtain ⟨κ₂, hκ₂, e₂⟩ := bound_helper p q
    rw [Nat.cast_ofNat]
    refine hInj g τ' _ _ hτ' ⟨κ₁ / κ₂, div_ne_zero hκ₁ hκ₂, ?_⟩
    rw [e₁, e₂, smul_smul, div_mul_cancel₀ _ hκ₂]
  exact left_kernel_of_one_minus_eps g M τ τ' R b hM h2 hτ hτ' hF' almost_every

end bounded_height_framework.gaussian_theta_transformations
