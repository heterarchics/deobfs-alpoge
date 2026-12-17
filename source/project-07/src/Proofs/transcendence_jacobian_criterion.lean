module
public import Proofs.field_extension_transfer

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.Field.transcendence_data_diophantine_approximation_framework_2
open MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.algebraic_independence_bounding.Field
open Fintype (card)

def field_variable_set {σ : Type} (ν : Type) (S : galois_descent_data_galois_descent_heights σ) : Finset (S.γ ⊕ (σ ⊕ ν)) :=
  S.U.disjSum (S.T.map Function.Embedding.inl)

def field_variable_rename_map {σ ν : Type} (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (S : galois_descent_data_galois_descent_heights σ) :
    S.γ ⊕ (σ ⊕ ν) → MvPolynomial (S.γ ⊕ (σ ⊕ ν)) ℤ :=
  Sum.elim (fun j => rename Sum.inl (S.H j))
    (Sum.elim (fun i => rename (Sum.elim Sum.inl (Sum.inr ∘ Sum.inl)) (S.R i)) fun k => rename Sum.inr (ρ k))

def field_jacobian_nonvanishing_implies_transcendence_transcendence_criterion_and_jacobian_3 : Prop := ∀ (σ ν F : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field F]
  (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (S : galois_descent_data_galois_descent_heights σ) (x : σ ⊕ ν → F) (c : S.γ → F), (∀ i, aeval x (ρ i) = 0) →
  (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).det ≠ 0 → S.extended_graph_type c (x ∘ .inl) →
    jacobian_nondegeneracy_algebraic_independence_bounding (field_variable_set ν S) (field_variable_rename_map ρ S) (Sum.elim c x)

def field_specialization_existence : Prop := cramer_derivation_jacobian → jacobian_determinant_nonvanishing → ∀ (σ ν F : Type) [Fintype σ] [DecidableEq σ] [Fintype ν]
  [DecidableEq ν] [Field F] [CharZero F] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (S : galois_descent_data_galois_descent_heights σ) (x : σ ⊕ ν → F)
  (c : S.γ → F), jacobian_nondegeneracy_algebraic_independence_bounding (field_variable_set ν S) (field_variable_rename_map ρ S) (Sum.elim c x) → jacobian_nondegeneracy_algebraic_independence_bounding S.U S.H c →
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (w : S.γ ⊕ (σ ⊕ ν) → K), gen w = ⊤ ∧
      val_in_adjoin w (Sum.elim c x) ∧ AlgebraicIndependent ℚ (S.combined_evaluation_algebraic_independence_bounding (w ∘ .inl) (w ∘ .inr ∘ .inl)) ∧
      jacobian_nondegeneracy_algebraic_independence_bounding (field_variable_set ν S) (field_variable_rename_map ρ S) w ∧ jacobian_nondegeneracy_algebraic_independence_bounding S.U S.H (w ∘ .inl) ∧ ∀ i, aeval (w ∘ .inr) (ρ i) = 0

def field_degree_bound_transcendence_transcendence_criterion_and_jacobian_3 : Prop := ∀ (G : ℕ → ℕ), size_bound_class.coordinate_complexity_bound G → ∀ (g : ℕ) (σ ν K : Type) [Fintype σ] [DecidableEq σ]
  [Fintype ν] [DecidableEq ν] [Field K] [CharZero K] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (S : galois_descent_data_galois_descent_heights σ)
  (w : S.γ ⊕ (σ ⊕ ν) → K), card (σ ⊕ ν) ≤ g → (∀ i, main_estimates_and_descent g (ρ i)) → S.size_bound_class g →
  jacobian_nondegeneracy_algebraic_independence_bounding (field_variable_set ν S) (field_variable_rename_map ρ S) w → jacobian_nondegeneracy_algebraic_independence_bounding S.U S.H (w ∘ .inl) →
    (∀ j, bounded_dependence_with_constant (G (2 * g)) (fun u : S.U => w (.inl u)) (w (.inl j))) ∧
      ∀ l, bounded_dependence_with_constant (G (2 * g)) (S.combined_evaluation_algebraic_independence_bounding (w ∘ .inl) (w ∘ .inr ∘ .inl)) (w l)

def transcendence_basis_criterion_transcendence_criterion_and_jacobian : Prop := ∀ (K : Type) [Field K] [CharZero K] (γ υ τ : Type) [Fintype γ]
  [Fintype υ] [Fintype τ] (c : γ → K) (u : υ → K) (t : τ → K), AlgebraicIndependent ℚ (Sum.elim u t) →
  (∀ k, u k ∈ gen c) → (∀ j, IsAlgebraic (gen u) (c j)) → (∀ x : K, IsAlgebraic (gen (Sum.elim u t)) x) →
    IsTranscendenceBasis (gen c) t

def field_main_existence_theorem : Prop := dual_derivations_exist_diophantine_approximation_framework_2 → transcendence_basis_criterion_transcendence_criterion_and_jacobian → ∀ (g g₀ : ℕ) (σ ν K : Type) [Fintype σ]
  [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field K] [CharZero K] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ)
  (S : galois_descent_data_galois_descent_heights σ) (w : S.γ ⊕ (σ ⊕ ν) → K), card (σ ⊕ ν) ≤ g → card S.γ ≤ g → 5 * g ≤ g₀ → gen w = ⊤ →
  AlgebraicIndependent ℚ (S.combined_evaluation_algebraic_independence_bounding (w ∘ .inl) (w ∘ .inr ∘ .inl)) →
  (∀ j, bounded_dependence_with_constant g₀ (fun u : S.U => w (.inl u)) (w (.inl j))) →
  (∀ l, bounded_dependence_with_constant g₀ (S.combined_evaluation_algebraic_independence_bounding (w ∘ .inl) (w ∘ .inr ∘ .inl)) (w l)) → (∀ i, aeval (w ∘ .inr) (ρ i) = 0) →
    ∃ (X : transcendence_data_diophantine_approximation_framework_2) (c' : S.γ → X.K) (x' : σ ⊕ ν → X.K) (T : Fin X.s ≃ S.T), (∀ i, X.T i = x' (.inl (T i))) ∧
      basis_structure g₀ X (S.combined_evaluation_algebraic_independence_bounding c' (x' ∘ .inl)) c' x' ∧
      (∀ f : MvPolynomial (S.γ ⊕ (σ ⊕ ν)) ℤ, aeval (Sum.elim c' x') f = 0 → aeval w f = 0) ∧
      ∀ i, aeval x' (ρ i) = 0

end bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.Field.transcendence_data_diophantine_approximation_framework_2
