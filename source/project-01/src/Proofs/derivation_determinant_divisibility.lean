import Proofs.jacobian_invariant_hypersurface

set_option autoImplicit false
noncomputable section
namespace GT
open MvPolynomial special_subvariety_dynamical_conjectures arc_relation_property

section triple_from_pair
variable (k K : Type) [Field k] [Field K] [Algebra k K]
variable {k K} in
def analytic_extension_into_cone {n : ℕ} (D : Fin n → Derivation k K K) (m : ℕ) (g : K) : Prop :=
  ∀ O : ValuationSubring K, IsDiscreteValuationRing O → (∀ c : k, algebraMap k K c ∈ O) →
    ∃ (a : O) (u : Fin n → O), g = a * (Matrix.of fun i j => D i (u j)).det ^ m
def transcendence_basis_derivation_property : Prop := (⊤ : IntermediateField k K).FG ∧
  ∃ (n : ℕ) (z : Fin n → K) (D : Fin n → Derivation k K K) (m : ℕ) (g : K), IsTranscendenceBasis k z ∧
    (Matrix.of fun i j => D i (z j)) = 1 ∧ 0 < m ∧ g ≠ 0 ∧ analytic_extension_into_cone D m g ∧ ∀ i, analytic_extension_into_cone D m (g * z i)
end triple_from_pair

section generic_point_set
variable {Ω : Type} [Field Ω] {N d n : ℕ}
def equiv_valuation_padic_valuation_properties (x y : Fin (N + 1) → Ω) : Prop := ∃ c : Ω, c ≠ 0 ∧ x = c • y
abbrev valuation_ring_structure (N d n : ℕ) (Ω : Type) : Type := FiniteDimAlgebraicClosure N d ⊕ Fin n × Fin (N + 1) → Ω
def valuation_ring_structure.f (p : valuation_ring_structure N d n Ω) : FiniteDimAlgebraicClosure N d → Ω := fun i => p (.inl i)
def valuation_ring_structure.γ (p : valuation_ring_structure N d n Ω) (v : Fin n) : Fin (N + 1) → Ω := fun i => p (.inr (v, i))
def generic_point_set (N d : ℕ) (Ω : Type) [Field Ω] (Φ : Fin n → Fin n) : Set (valuation_ring_structure N d n Ω) :=
  {p | p.f ∈ weighted_family N d Ω ∧ (∀ v, p.γ v ≠ 0) ∧ (∀ v w, equiv_valuation_padic_valuation_properties (p.γ v) (p.γ w) → v = w) ∧ ∀ v, equiv_valuation_padic_valuation_properties (primrec_fst_of_tuple p.f (p.γ v)) (p.γ (Φ v))}
def equiv_of_same_kernel (Φ : Fin n → Fin n) : Subgroup (Equiv.Perm (Fin n)) := Subgroup.closure {α | ∀ v, α (Φ v) = Φ (α v)}
def structure_sigma_decomposition_and_lattice (A : Subgroup (Equiv.Perm (Fin n))) (p q : valuation_ring_structure N d n Ω) : Prop :=
  ∃ α ∈ A, ∃ g : (Fin (N + 1) → Ω) ≃ₗ[Ω] (Fin (N + 1) → Ω),
    (∀ x, primrec_fst_of_tuple q.f (g x) = g (primrec_fst_of_tuple p.f x)) ∧ ∀ v, equiv_valuation_padic_valuation_properties (q.γ v) (g (p.γ (α v)))
variable (k : Type) [Field k] [Algebra k Ω]
def fixed_field_of_equivariance (A : Subgroup (Equiv.Perm (Fin n))) (p : valuation_ring_structure N d n Ω) : IntermediateField k Ω :=
  IntermediateField.fixedField (Subgroup.closure {σ : Ω ≃ₐ[k] Ω | structure_sigma_decomposition_and_lattice A p (σ ∘ p)})
def good_hypothesis (Φ : Fin n → Fin n) (p : valuation_ring_structure N d n Ω) : Prop :=
  p ∈ generic_point_set N d Ω Φ ∧ ∀ P, aeval p P = 0 ↔ ∀ q ∈ generic_point_set N d k Φ, eval q P = 0
def valid_induction_hypothesis (C μ : ℕ) (f : FiniteDimAlgebraicClosure N d → Ω) : Prop :=
  ∀ (n : ℕ) (Φ : Fin n → Fin n), ∀ A ≤ equiv_of_same_kernel Φ, C ≤ {v : Fin n | (MulAction.orbit A v).ncard ≤ μ}.ncard →
    ∀ p ∈ generic_point_set N d Ω Φ, p.f = f → ∀ K ≤ fixed_field_of_equivariance k A p, K.relfinrank (fixed_field_of_equivariance k A p) ∈ Set.Icc 1 μ → transcendence_basis_derivation_property k K
end generic_point_set

def holds_free_lattice_evaluation (p : ∀ (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω], Prop) : Prop :=
  ∀ (k Ω : Type) [Field k] [IsAlgClosed k] [CharZero k] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω], p k Ω

def main_existence_conjecture_gt : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (N d n : ℕ) (Φ : Fin n → Fin n), 1 ≤ N → 2 ≤ d →
  (generic_point_set N d k Φ).Nonempty → is_prime_variety (generic_point_set N d k Φ) (generic_point_set N d k Φ) ∧
    ∃ (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω) (_ : Algebra k Ω) (p : valuation_ring_structure N d n Ω), good_hypothesis k Φ p ∧ AlgebraicIndependent k p.f
def transcendence_degree_formula_gt : Prop := ∀ N d, 1 ≤ N → 2 ≤ d → ∃ C, holds_free_lattice_evaluation fun k Ω _ _ _ => ∀ n ≥ C, ∀ (Φ : Fin n → Fin n) (p : valuation_ring_structure N d n Ω),
  good_hypothesis k Φ p → transcendence_basis_derivation_property k (fixed_field_of_equivariance k ⊥ p) ∧ Algebra.trdeg k (fixed_field_of_equivariance k ⊥ p) + (N + 1) ^ 2 = Fintype.card (FiniteDimAlgebraicClosure N d)
def non_finitely_generated_existence : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (N d C : ℕ), 1 ≤ N → 2 ≤ d →
  ∃ n ≥ C, ∃ (Φ : Fin n → Fin n) (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω) (_ : Algebra k Ω) (p : valuation_ring_structure N d n Ω),
    good_hypothesis k Φ p ∧ (fixed_field_of_equivariance k (equiv_of_same_kernel Φ) p).FG ∧ ¬ transcendence_basis_derivation_property k (fixed_field_of_equivariance k (equiv_of_same_kernel Φ) p)
def main_multivariable_approximation : Prop := ∀ N d μ, 1 ≤ N → 2 ≤ d → ∃ (C : ℕ) (Ψ : MvPolynomial (FiniteDimAlgebraicClosure N d) ℤ), Ψ ≠ 0 ∧
  holds_free_lattice_evaluation fun k Ω _ _ _ => ∀ f : FiniteDimAlgebraicClosure N d → Ω, aeval f Ψ ≠ 0 → valid_induction_hypothesis k C μ f
def conditional_complexity_bound : Prop := ∀ d μ, 2 ≤ d → ∃ C, holds_free_lattice_evaluation fun k Ω _ _ _ => ∀ f : FiniteDimAlgebraicClosure 1 d → Ω, ¬ homogeneous_squarefree_condition f → valid_induction_hypothesis k C μ f
def main_theorems_and_valuation_conditions : Prop := ∀ d μ, 2 ≤ d → ∃ C, holds_free_lattice_evaluation fun k Ω _ _ _ => ∀ f : FiniteDimAlgebraicClosure 1 d → Ω, valid_induction_hypothesis k C μ f
def squarefree_transcendental_property : Prop := holds_free_lattice_evaluation fun k Ω _ _ _ => ∀ (q : Polynomial k) (x y : Ω), Squarefree q → Transcendental k x →
  y ^ 2 = Polynomial.aeval x q → (transcendence_basis_derivation_property k (IntermediateField.adjoin k {x, y}) ↔ 5 ≤ q.natDegree)

def field_galois_approximation : Prop := main_existence_conjecture_gt ∧ transcendence_degree_formula_gt ∧ non_finitely_generated_existence ∧ main_multivariable_approximation ∧ conditional_complexity_bound

end GT
