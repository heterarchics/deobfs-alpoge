module
public import Proofs.modified_derivative_jacobian

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.diophantine_approximation_bounds.entropy_method_data.sub_equiv_mapped_inductive.bounded_solvability_iteration
open MvPolynomial bounded_height_framework_2.V bounded_height_framework_2.V.primcodable_structure bounded_height_framework_2.V.four_distinct_indices
open Fintype (card)

def bounded_parametric_solution {γ ι : Type} (P : ∀ (S : Type) [Field S] [CharZero S], (γ → S) → (ι → S) → Prop) (b : ℕ) : Prop :=
  ∃ (α κ : Type) (_ : Fintype α) (_ : Fintype κ) (Y : κ → MvPolynomial (γ ⊕ ι ⊕ α) ℤ), card α ≤ b ∧
    (∀ i, bounded_height_number_field_conditions b (Y i)) ∧ ∀ (S : Type) [Field S] [CharZero S] (c : γ → S) (u : ι → S),
      P S c u ↔ ∃ w : α → S, ∀ i, aeval (Sum.elim c (Sum.elim u w)) (Y i) = 0

abbrev variable_index_type_bounded_solvability_iteration (γ σ : Type) [Fintype σ] (s r n : ℕ) : Type :=
  (Fin (card σ) × γ) ⊕ (Fin (card σ) × (Fin s → σ ⊕ Fin r) × (σ ⊕ Fin r) × Fin n × ((Fin s → σ ⊕ Fin r) → Fin (n + 1)))
    ⊕ Fin s ⊕ Unit

section Decode
variable {γ σ S : Type} [Fintype σ] [DecidableEq σ] [CommRing S] {s r n : ℕ} (u : variable_index_type_bounded_solvability_iteration γ σ s r n → S)

def base_variable_extraction : Fin (card σ) → γ → S := fun b k => u (.inl (b, k))

def polynomial_family_construction : Fin (card σ) → (Fin s → σ ⊕ Fin r) → σ ⊕ Fin r → Fin n → MvPolynomial (Fin s → σ ⊕ Fin r) S :=
  fun b I l k => ∑ m ∈ Finset.univ.filter (fun m : (Fin s → σ ⊕ Fin r) → Fin (n + 1) => ∑ i, (m i : ℕ) ≤ n),
    monomial (Finsupp.equivFunOnFinite.symm fun i => (m i : ℕ)) (u (.inr (.inl (b, I, l, k, m))))

def evaluate_at_element : Fin s → S := fun j => u (.inr (.inr (.inl j)))

def nonarchimedean_abs_val_pow : S := u (.inr (.inr (.inr ())))
end Decode

section Clause
variable {γ σ S S' : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] [Field S] [Field S'] [Algebra S S'] {s r r' : ℕ}
  (𝒮 : structure_submodule_embedding_data γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ)

def solution_witness_condition (c : γ → S) (n : ℕ) (z : Fin r' → γ → S)
    (q : Fin r' → (Fin s → σ ⊕ Fin r) → σ ⊕ Fin r → Fin n → MvPolynomial (Fin s → σ ⊕ Fin r) S) (t : Fin s → S')
    (ϑ : S') : Prop :=
  let c' := algebraMap S S' ∘ c
  ∀ b, 𝒮.pderivative_vanishing_condition ρ c' t ϑ (algebraMap S S' ∘ z b) ∧ ∀ I y, 𝒮.det_update_col_def c' t ϑ I ≠ 0 →
    let v := 𝒮.partial_derivative_log_ratio c' t ϑ (Sum.elim (algebraMap S S' ∘ z b) y)
    (∀ j, v (I j) = 0) → ∀ l, v l ^ n +
      ∑ k, aeval (fun I' => 𝒮.det_update_col_def c' t ϑ I' / 𝒮.det_update_col_def c' t ϑ I) (q b I l k) * v l ^ (k : ℕ) = 0
end Clause

def universal_solution_property {γ σ S : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] [Field S] {s r r' : ℕ} (𝒮 : structure_submodule_embedding_data γ s (σ ⊕ Fin r))
    (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (c : γ → S) (n : ℕ) (z : Fin r' → γ → S)
    (q : Fin r' → (Fin s → σ ⊕ Fin r) → σ ⊕ Fin r → Fin n → MvPolynomial (Fin s → σ ⊕ Fin r) S) : Prop :=
  ∀ (S' : Type) [Field S'] [Algebra S S'] (t : Fin s → S') (ϑ : S'), 𝒮.analytic_extension_into_cone (algebraMap S S' ∘ c) t ϑ →
    solution_witness_condition 𝒮 ρ c n z q t ϑ

end bounded_height_framework_2.diophantine_approximation_bounds.entropy_method_data.sub_equiv_mapped_inductive.bounded_solvability_iteration
