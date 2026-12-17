import Proofs.transcendence_valuation_cover
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace height_chain_conjectures.frame_data_structures
open MvPolynomial IntermediateField Matrix reduction_valuation_roth
noncomputable section

variable {k ι τ Ω : Type} [Field k] [Fintype ι] [DecidableEq ι] [Field Ω] [Algebra k Ω]

structure homogeneous_injective_system (d : ℕ) (F : ι → MvPolynomial ι k) : Prop where
  two : 2 ≤ d
  hom : ∀ i, (F i).IsHomogeneous d
  factorial_from_nonvanishing : ∀ y : ι → k, (∀ i, eval y (F i) = 0) → y = 0
def term_app (F : ι → MvPolynomial ι k) (y : ι → k) : ι → k := fun i => eval y (F i)
def closure_under_ops_analytic_closure_operations (k₀ : Subfield k) (P : MvPolynomial τ k) : Prop := ∀ α, P.coeff α ∈ k₀
def algebraically_closed_in_subfield (k₀ : Subfield k) : Prop := ∀ c : k, IsAlgebraic k₀ c → c ∈ k₀
def reducible_to_good_system (k₀ : Subfield k) (d : ℕ) (F : ι → MvPolynomial ι k) : Prop := ∃ (g : Matrix ι ι k) (G : ι → MvPolynomial ι k),
  g.det ≠ 0 ∧ homogeneous_injective_system d G ∧ (∀ i, closure_under_ops_analytic_closure_operations k₀ (G i)) ∧ ∀ y, term_app F (g *ᵥ y) = g *ᵥ term_app G y
def torus_embedding_data (k₀ : Subfield k) (w : τ → Ω) : Prop := ∀ P Q : MvPolynomial τ k, aeval w P = 0 → aeval w Q ≠ 0 →
  ∃ a : τ → k, (∀ i, a i ∈ k₀) ∧ eval a P = 0 ∧ eval a Q ≠ 0
structure Lift (F : ι → MvPolynomial ι k) (x : ι → Ω) (φ : Ω →ₐ[k] Ω) : Prop where
  ind : AlgebraicIndependent k x
  alg : ∀ a : Ω, IsAlgebraic (adjoin k (Set.range x)) a
  app : ∀ i, φ (x i) = aeval x (F i)
def good_matrix_predicate (k : Type) [Field k] [Algebra k Ω] (v : τ → Ω) (ψ : Ω → Ω) : Prop := ∀ i, ∃ (j : τ) (c : k), ψ (v i) = c • v j

def valuation_span_membership : Prop := ∀ (k ι : Type) [Field k] [IsAlgClosed k] [Fintype ι] (d : ℕ) (F : ι → MvPolynomial ι k), homogeneous_injective_system d F →
  ∀ q : MvPolynomial ι k, q ≠ 0 → ∃ y a b, b < a ∧ (term_app F)^[a] y = (term_app F)^[b] y ∧ eval y q ≠ 0
def derivative_integral_vanishing : Prop := ∀ (k ι τ Ω : Type) [Field k] [IsAlgClosed k] [CharZero k] [Fintype ι] [DecidableEq ι] [Nontrivial ι] [Field Ω]
  [IsAlgClosed Ω] [Algebra k Ω] (k₀ : Subfield k) (d : ℕ) (F : ι → MvPolynomial ι k) (x : ι → Ω) (φ : Ω →ₐ[k] Ω) (v : τ → Ω),
  algebraically_closed_in_subfield k₀ → homogeneous_injective_system d F → Lift F x φ → (∀ r ∈ ratio_in_field x, IsAlgebraic (adjoin k (Set.range v)) r) → torus_embedding_data k₀ (Sum.elim v (φ ∘ v)) →
  reducible_to_good_system k₀ d F
def godel_class_exists : Prop := ∀ (k ι τ Ω : Type) [Field k] [IsAlgClosed k] [CharZero k] [Fintype ι] [DecidableEq ι] [Nontrivial ι] [Field Ω]
  [IsAlgClosed Ω] [Algebra k Ω] (k₀ : Subfield k) (d : ℕ) (F : ι → MvPolynomial ι k) (x : ι → Ω) (φ : Ω →ₐ[k] Ω) (v : τ → Ω),
  algebraically_closed_in_subfield k₀ → homogeneous_injective_system d F → Lift F x φ → (∀ r ∈ ratio_in_field x, IsAlgebraic (adjoin k (Set.range v)) r) → torus_embedding_data k₀ v → good_matrix_predicate k v φ →
  sqrt_eight_lambda_eta k (Set.range v) ≤ 2 → (∃ s : Fin 3 → τ, (∀ i, v (s i) ≠ 0) ∧ ∀ (n : Fin 3 → ℤ) (c : k),
    ∏ i, v (s i) ^ n i = algebraMap k Ω c → n = 0) →
  reducible_to_good_system k₀ d F ∨ ∃ u ∈ adjoin k (Set.range v), Transcendental k u ∧ IsAlgebraic k⟮u⟯ (φ u) ∧ ∀ (ψ : Ω ≃+* Ω) (h_iso_2 : k ≃+* k),
    (∀ c, ψ (algebraMap k Ω c) = algebraMap k Ω (h_iso_2 c)) → good_matrix_predicate k v ψ → IsAlgebraic k⟮u⟯ (ψ u)
def existence_of_Hodge_point : Prop := ∀ (k ι : Type) [Field k] [IsAlgClosed k] [CharZero k] [Fintype ι] (k₀ : Subfield k) (q : MvPolynomial ι k),
  algebraically_closed_in_subfield k₀ → Prime q → ((∃ r, r ≠ 0 ∧ closure_under_ops_analytic_closure_operations k₀ r ∧ q ∣ r) ∨ ∃ d F, homogeneous_injective_system d F ∧ (∀ i, closure_under_ops_analytic_closure_operations k₀ (F i)) ∧ q ∣ bind₁ F q) →
  ∃ c : k, c ≠ 0 ∧ closure_under_ops_analytic_closure_operations k₀ (c • q)
def iterate_property_transfer : Prop := ∀ (k ι : Type) [Field k] [IsAlgClosed k] [CharZero k] [Fintype ι] [DecidableEq ι] (k₀ : Subfield k)
  (d e l : ℕ) (F G : ι → MvPolynomial ι k), algebraically_closed_in_subfield k₀ → homogeneous_injective_system d F → 0 < l → term_app G = (term_app F)^[l] → reducible_to_good_system k₀ e G → reducible_to_good_system k₀ d F

end
end height_chain_conjectures.frame_data_structures
