module
public import Proofs.height_bound_descent
public import Proofs.transcendence_jacobian_criterion

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.algebraic_independence_transfer_2
open diophantine_approximation_height_bounds NumberField MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_framework_2 bounded_height_framework.V.height_bound_framework_2.recursive_height_bound_chain
open Fintype (card)

open Classical in
def constraint_polynomial_algebraic_independence_transfer_2 (X : filtration_data_structure_submodule_filtration_floor_decomposition) {τ : Type} (S : galois_descent_data_galois_descent_heights (Fin X.s ⊕ τ)) (a : Fin X.m → S.γ) :
    S.γ ⊕ τ → MvPolynomial ((Fin X.m ⊕ Fin X.s) ⊕ (S.γ ⊕ τ)) ℤ :=
  Sum.elim
    (fun j => if h : ∃ k, a k = j then MvPolynomial.X (.inr (.inl j)) - MvPolynomial.X (.inl (.inl h.choose))
      else if j ∈ S.U then 0 else rename (fun l => Sum.inr (Sum.inl l)) (S.H j))
    (fun t => if (Sum.inr t : Fin X.s ⊕ τ) ∈ S.T then 0 else
      rename (Sum.elim (fun l => Sum.inr (Sum.inl l)) (Sum.elim (fun i => Sum.inl (Sum.inr i)) fun t' => Sum.inr (Sum.inr t')))
        (S.R (.inr t)))

open Classical in
def free_variable_finset (X : filtration_data_structure_submodule_filtration_floor_decomposition) {τ : Type} [Fintype τ] (S : galois_descent_data_galois_descent_heights (Fin X.s ⊕ τ)) (a : Fin X.m → S.γ) : Finset (S.γ ⊕ τ) :=
  (S.U.filter fun j => ∀ k, a k ≠ j).disjSum (Finset.univ.filter fun t => (Sum.inr t : Fin X.s ⊕ τ) ∈ S.T)

def extend_gamma_to_field (X : filtration_data_structure_submodule_filtration_floor_decomposition) {τ : Type} (S : galois_descent_data_galois_descent_heights (Fin X.s ⊕ τ)) {K' : Type} [Field K'] [Algebra X.K K']
    (x' : S.γ ⊕ τ → K') : X.γ ⊕ S.γ → K' :=
  Sum.elim (algebraMap X.K K' ∘ X.c) fun j => x' (.inl j)

def restrict_to_U {σ τ : Type} (S : galois_descent_data_galois_descent_heights σ) {K' : Type} (x' : S.γ ⊕ τ → K') : S.U → K' := fun j => x' (.inl j)

def restrict_to_T (X : filtration_data_structure_submodule_filtration_floor_decomposition) {τ : Type} (S : galois_descent_data_galois_descent_heights (Fin X.s ⊕ τ)) {K' : Type} [Field K'] [Algebra X.K K']
    (x' : S.γ ⊕ τ → K') : S.T → K' := fun i => Sum.elim (algebraMap X.K K' ∘ X.T) (x' ∘ .inr) i

def restrict_to_U_or_T (X : filtration_data_structure_submodule_filtration_floor_decomposition) {τ : Type} (S : galois_descent_data_galois_descent_heights (Fin X.s ⊕ τ)) {K' : Type} [Field K'] [Algebra X.K K']
    (x' : S.γ ⊕ τ → K') : S.U ⊕ S.T → K' :=
  Sum.elim (restrict_to_U S x') (restrict_to_T X S x')

def pderiv_substitution : Prop := ∀ (X : filtration_data_structure_submodule_filtration_floor_decomposition) (τ : Type) [Fintype τ] (ω : τ → ℚ) (S : galois_descent_data_galois_descent_heights (Fin X.s ⊕ τ)) (c : S.γ → ℚ)
  (a : Fin X.m ↪ S.γ), S.extended_graph_type c (Sum.elim (X.z.val ∘ X.T) ω) → (∀ i, Sum.inl i ∈ S.T) →
  (∀ k, a k ∈ S.U ∧ c (a k) = X.z.val (X.c (X.j k))) →
    jacobian_nondegeneracy_algebraic_independence_bounding (free_variable_finset X S a) (fun i => subst (X.z.val ∘ X.y) (constraint_polynomial_algebraic_independence_transfer_2 X S a i)) (Sum.elim c ω)

def subfield_closure_full : Prop := ∀ (X : filtration_data_structure_submodule_filtration_floor_decomposition) (g : ℕ), X.bounded_complexity_framework g → Subfield.closure (X.z.A : Set X.K) = ⊤

def main_transcendence_implication_algebraic_independence_transfer_2 : Prop := Field.jacobian_determinant_nonvanishing → ∀ (G : ℕ → ℕ), bounded_complexity_framework.coordinate_complexity_bound G → ∀ (X : filtration_data_structure_submodule_filtration_floor_decomposition) (g : ℕ) (τ : Type)
  [Fintype τ] (ω : τ → ℚ) (S : galois_descent_data_galois_descent_heights (Fin X.s ⊕ τ)) (c : S.γ → ℚ) (a : Fin X.m ↪ S.γ) (K' : Type) [Field K']
  [CharZero K'] [Algebra X.K K'] (x' : S.γ ⊕ τ → K') (z' : valuation_data_diophantine_approximation_framework_2 K' ℚ), X.s + card τ ≤ 2 * g → S.bounded_complexity_framework g →
  S.extended_graph_type c (Sum.elim (X.z.val ∘ X.T) ω) → (∀ i, Sum.inl i ∈ S.T) →
  (∀ k, a k ∈ S.U ∧ c (a k) = X.z.val (X.c (X.j k))) →
  (∀ f ∈ X.z.A, algebraMap X.K K' f ∈ z'.A ∧ z'.val (algebraMap X.K K' f) = X.z.val f) →
  (∀ i, x' i ∈ z'.A ∧ z'.val (x' i) = Sum.elim c ω i) →
  (∀ i ∉ free_variable_finset X S a, aeval (Sum.elim (algebraMap X.K K' ∘ X.y) x') (constraint_polynomial_algebraic_independence_transfer_2 X S a i) = 0) →
    (∀ j, bounded_dependence_with_constant (G (3 * g)) (restrict_to_U S x') (x' (.inl j))) ∧ ∀ l, bounded_dependence_with_constant (G (3 * g)) (restrict_to_U_or_T X S x') (x' l)

def algebraic_independence_transfer_algebraic_independence_transfer_2 : Prop := ∀ (X : filtration_data_structure_submodule_filtration_floor_decomposition) (g : ℕ) (τ : Type) [Fintype τ] (S : galois_descent_data_galois_descent_heights (Fin X.s ⊕ τ))
  (a : Fin X.m ↪ S.γ) (K' : Type) [Field K'] [CharZero K'] [Algebra X.K K'] (x' : S.γ ⊕ τ → K'), X.bounded_complexity_framework g →
  (∀ i, Sum.inl i ∈ S.T) → (∀ k, a k ∈ S.U) →
  (∀ i ∉ free_variable_finset X S a, aeval (Sum.elim (algebraMap X.K K' ∘ X.y) x') (constraint_polynomial_algebraic_independence_transfer_2 X S a i) = 0) →
  AlgebraicIndependent X.K (fun t : free_variable_finset X S a => x' t) → AlgebraicIndependent ℚ (restrict_to_U_or_T X S x')

def algebraic_generators_property : Prop := ∀ (X : filtration_data_structure_submodule_filtration_floor_decomposition) (g : ℕ), X.bounded_complexity_framework g → ∀ k, IsAlgebraic (gen (X.c ∘ X.j)) (X.c k)

def kernel_intermediate_field_2 : Prop := ∀ (K K' ι : Type) [Field K] [Field K'] [CharZero K'] [Algebra K K'] (x : ι → K'),
  IntermediateField.adjoin K (Set.range x) = ⊤ → ∀ u : Derivation ℚ K' K', (∀ f, u (algebraMap K K' f) = 0) →
    (∀ i, u (x i) = 0) → u = 0

def finite_set_domain_bound_properties : Prop := ∀ (g g' : ℕ) (τ τ' K K' : Type) [CommRing K] [CommRing K'] (φ : K →+* K') (e : τ → τ')
  (y : τ → K) (y' : τ' → K') (x : K), Function.Injective e → (∀ t, y' (e t) = φ (y t)) → g ≤ g' →
    bounded_dependence_with_constant g y x → bounded_dependence_with_constant g' y' (φ x)

def algebraicity_preservation_2 : Prop := Field.transcendence_data_diophantine_approximation_framework_2.transcendence_basis_criterion_transcendence_criterion_and_jacobian → algebraic_independence_transfer_algebraic_independence_transfer_2 → algebraic_generators_property →
  finite_set_domain_bound_properties → ∀ (X : filtration_data_structure_submodule_filtration_floor_decomposition) (g e : ℕ) (τ : Type) [Fintype τ] (S : galois_descent_data_galois_descent_heights (Fin X.s ⊕ τ)) (a : Fin X.m ↪ S.γ)
  (K' : Type) [Field K'] [CharZero K'] [Algebra X.K K'] (x' : S.γ ⊕ τ → K'), X.bounded_complexity_framework g → (∀ i, Sum.inl i ∈ S.T) →
  (∀ k, a k ∈ S.U) →
  (∀ i ∉ free_variable_finset X S a, aeval (Sum.elim (algebraMap X.K K' ∘ X.y) x') (constraint_polynomial_algebraic_independence_transfer_2 X S a i) = 0) →
  AlgebraicIndependent X.K (fun t : free_variable_finset X S a => x' t) → IntermediateField.adjoin X.K (Set.range x') = ⊤ →
  (∀ j, bounded_dependence_with_constant e (restrict_to_U S x') (x' (.inl j))) → (∀ l, bounded_dependence_with_constant e (restrict_to_U_or_T X S x') (x' l)) →
    IsTranscendenceBasis (gen (extend_gamma_to_field X S x')) (restrict_to_T X S x')

def transcendence_data_construction : Prop := dual_exists → algebraic_independence_transfer_algebraic_independence_transfer_2 → kernel_intermediate_field_2 → finite_set_domain_bound_properties → ∀ (X : filtration_data_structure_submodule_filtration_floor_decomposition)
  (g e : ℕ) (τ : Type) [Fintype τ] (ω : τ → ℚ) (S : galois_descent_data_galois_descent_heights (Fin X.s ⊕ τ)) (c : S.γ → ℚ) (a : Fin X.m ↪ S.γ)
  (K' : Type) [Field K'] [CharZero K'] [Algebra X.K K'] (x' : S.γ ⊕ τ → K') (z' : valuation_data_diophantine_approximation_framework_2 K' ℚ), X.bounded_complexity_framework g →
  card τ ≤ g → S.bounded_complexity_framework g → 8 * g ≤ e → (∀ i, Sum.inl i ∈ S.T) → (∀ k, a k ∈ S.U ∧ c (a k) = X.z.val (X.c (X.j k))) →
  has_denominator_outside_prime z' → (∀ f ∈ X.z.A, algebraMap X.K K' f ∈ z'.A ∧ z'.val (algebraMap X.K K' f) = X.z.val f) →
  (∀ i, x' i ∈ z'.A ∧ z'.val (x' i) = Sum.elim c ω i) →
  (∀ i ∉ free_variable_finset X S a, aeval (Sum.elim (algebraMap X.K K' ∘ X.y) x') (constraint_polynomial_algebraic_independence_transfer_2 X S a i) = 0) →
  AlgebraicIndependent X.K (fun t : free_variable_finset X S a => x' t) → IntermediateField.adjoin X.K (Set.range x') = ⊤ →
  (∀ l, bounded_dependence_with_constant e (restrict_to_U_or_T X S x') (x' l)) → IsTranscendenceBasis (gen (extend_gamma_to_field X S x')) (restrict_to_T X S x') →
    ∃ (X' : filtration_data_structure_submodule_filtration_floor_decomposition) (ε : filtration_data_structure_submodule_filtration_floor_decomposition.structure_embedding X X'), ε.structure_embedding_faithful ω ∧ X'.bounded_complexity_framework e ∧
      (∀ k', (∃ k, X'.z.val (X'.c k') = X.z.val (X.c k)) ∨ ∃ k, X'.z.val (X'.c k') = c k) ∧
      (∀ (h : ℕ) (J : ℝ), X.height_bound_embedding_conditions_and_enumeration h J → (∀ t, ht (ω t) ≤ h * J) → X'.height_bound_embedding_conditions_and_enumeration h J) ∧
      ∀ e' r, X'.local_approximation e' r → has_small_degree_annihilator e' (S.combined_evaluation_algebraic_independence_bounding c (Sum.elim (X.z.val ∘ X.T) ω)) ∨
        height_bound_exists_diophantine_approximation_framework_2 e' r fun i : S.T => Sum.elim (X.z.val ∘ X.T) ω i

end bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.algebraic_independence_transfer_2
