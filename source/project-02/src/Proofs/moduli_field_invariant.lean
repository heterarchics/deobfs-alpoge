import Proofs.shimura_variety_field_data

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation

variable (Ω F : Type) [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F]

def galois_invariant_subfield : Subfield F where
  carrier := {f | ∀ (j : F ≃+* F) (σ : Ω ≃ₐ[ℂ] Ω), (∀ c, j (algebraMap Ω F c) = algebraMap Ω F (σ c)) → j f = f}
  mul_mem' ha hb j σ h := by rw [map_mul, ha j σ h, hb j σ h]
  add_mem' ha hb j σ h := by rw [map_add, ha j σ h, hb j σ h]
  one_mem' j _ _ := map_one j
  zero_mem' j _ _ := map_zero j
  neg_mem' ha j σ h := by rw [map_neg, ha j σ h]
  inv_mem' a ha j σ h := by rw [map_inv₀, ha j σ h]

def tensor_extension_data (g n : ℕ) (K : Type) [Field K] [Algebra ℂ K] : Prop :=
  ∃ (i : finite_set_of_pullbacks Ω F →ₐ[ℂ] K) (p : Fin n → galois_invariant_subfield Ω F →+* K),
    (∀ l (μ : finite_set_of_pullbacks Ω F) (f : galois_invariant_subfield Ω F), f.1 = algebraMap Ω F μ.1 → p l f = i μ) ∧
    IntermediateField.adjoin ℂ (Set.range i ∪ ⋃ l, Set.range (p l)) = ⊤ ∧ Algebra.trdeg ℂ K = (3 * g - 3 + n : ℕ)

def moduli_field_extension_hypothesis : Prop := ∀ g ≥ 3, ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F], good_hypothesis Ω F g →
  (∀ σ : Ω ≃ₐ[ℂ] Ω, (∀ μ ∈ finite_set_of_pullbacks Ω F, σ μ = μ) ↔
    ∃ j : F ≃+* F, ∀ c, j (algebraMap Ω F c) = algebraMap Ω F (σ c)) ∧
  (∀ j : F ≃ₐ[Ω] F, j = 1) ∧ (∀ c, algebraMap Ω F c ∈ galois_invariant_subfield Ω F ↔ c ∈ finite_set_of_pullbacks Ω F) ∧
  IntermediateField.adjoin Ω (galois_invariant_subfield Ω F : Set F) = ⊤ ∧
  ∀ n, ∃ (K : Type) (_ : Field K) (_ : Algebra ℂ K), tensor_extension_data Ω F g n K

end bounded_height_framework.reduced_basis_valuation
