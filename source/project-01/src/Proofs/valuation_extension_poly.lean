import Proofs.valuation_adjoin_automorphism
import Proofs.valuation_quotient_extension

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace reduction_valuation_roth
open MvPolynomial IntermediateField bounded_height_and_index
noncomputable section
variable {k Ω ι : Type} [Field k] [Field Ω] [Algebra k Ω]

def main_construction_polynomial_degree_height_tower {σ : Type} (P : MvPolynomial σ Ω) (A : Set Ω) : Prop := ∀ α, P.coeff α ∈ A
def coeffs_union_of_finset (G : Finset (MvPolynomial ι Ω)) : Set Ω := {a | ∃ g ∈ G, ∃ α, a = g.coeff α}
def is_integral_multiple (G : Finset (MvPolynomial ι Ω)) (J : Set (MvPolynomial ι Ω)) : Prop := ∀ A : Subring Ω, coeffs_union_of_finset G ⊆ A →
  ∀ P ∈ J, main_construction_polynomial_degree_height_tower P A → ∃ a : MvPolynomial ι Ω → MvPolynomial ι Ω, (∀ g, main_construction_polynomial_degree_height_tower (a g) A) ∧ P = ∑ g ∈ G, a g * g
def tau_stabilizes_intermediate_field (τ : Ω ≃ₐ[k] Ω) (E : IntermediateField k Ω) : Prop := ∀ a, τ a ∈ E ↔ a ∈ E
def equiv_structure (k : Type) [Field k] [Algebra k Ω] (x : ι → Ω) (V O : ValuationSubring Ω) : Prop :=
  ∀ a, IsIntegral (m_theorem k x) a → V.valuation a < 1 → O.valuation a < 1
def valuation_extension_with_polynomial_data (E : IntermediateField k Ω) (O V : ValuationSubring Ω) (x : ι → Ω) (m : ℕ) : Prop :=
  (∀ a ∈ E, a ∈ V ↔ a ∈ O) ∧ (∀ j, x j ∈ V) ∧ ∃ w : Fin m → MvPolynomial ι k, valuation_congruence_condition_reduction_valuation_roth V E fun a => aeval x (w a)
def morphism_data_spectral_diophantine_framework (E : IntermediateField k Ω) (O : ValuationSubring Ω) (x : ι → Ω) (m : ℕ) (h : MvPolynomial ι k) : Prop :=
  ∃ V, valuation_extension_with_polynomial_data E O V x m ∧ V.valuation (aeval x h) = 1
def power_of_char_maps_into_field (E : IntermediateField k Ω) (a : Ω) : Prop := ∃ r : ℕ, a ^ ringExpChar k ^ r ∈ E
def orbit_set_is_closed (E : IntermediateField k Ω) : IntermediateField k Ω := (algebraicClosure E Ω).restrictScalars k
theorem mem_algebraic_closure_iff_is_algebraic_reduction_valuation_roth {E : IntermediateField k Ω} {a : Ω} : a ∈ orbit_set_is_closed E ↔ IsAlgebraic E a := by
  unfold orbit_set_is_closed; rw [mem_restrictScalars]; exact mem_algebraicClosure_iff

structure epsilon_function_data (R : Type) [CommRing R] where
  φ : R →+* R
  I : Ideal R
  ε : ℕ → Ideal R → ℕ
  dim : Ideal R → ℕ
  B : ℕ
  N : ℕ
  maps : I ≤ I.comap φ
  zero : ∀ D : Ideal R, D.IsPrime → I ≤ D → ε 0 D = 1
  add : ∀ (a b : ℕ) (D : Ideal R), D.IsPrime → I ≤ D → ε (a + b) D = ε a D * ε b ((Ideal.comap φ)^[a] D)
  pos : ∀ (a : ℕ) (D : Ideal R), D.IsPrime → I ≤ D → 0 < ε a D
  le : ∀ (a : ℕ) (D : Ideal R), D.IsPrime → I ≤ D → ε a D ≤ B ^ a
  mono : ∀ (a : ℕ) (D D' : Ideal R), D.IsPrime → D'.IsPrime → I ≤ D → D ≤ D' → ε a D ≤ ε a D'
  normalized_domain_open : ∀ (a : ℕ) (D : Ideal R), D.IsPrime → I ≤ D →
    ∃ ρ ∉ D, ∀ D' : Ideal R, D'.IsPrime → D ≤ D' → ρ ∉ D' → ε a D' = ε a D
  dim_le : ∀ D : Ideal R, D.IsPrime → I ≤ D → dim D ≤ N
  prime_dim_preserved : ∀ D : Ideal R, D.IsPrime → I ≤ D → dim (D.comap φ) = dim D
  strict_subset_increases_dim : ∀ D D' : Ideal R, D.IsPrime → D'.IsPrime → I ≤ D → D < D' → dim D' < dim D

namespace geometric_setup_reduction_valuation_roth
variable (S : geometric_setup_reduction_valuation_roth k)
def polynomial_data_structure (Ω : Type) [Field Ω] [Algebra k Ω] : Prop := ∀ x : S.ι → Ω, S.field_data x → Algebra.IsAlgebraic (S.subfield_gen x) Ω
def implies_loc (l : ℕ) (D : Ideal S.R) : ℕ := sInf {e | S.Loc l D e}
def domain_conditions : Set (Ideal S.R) := S.push '' {c | S.is_good_prime c ∧ S.not_locally_trivial c}
def galois_group_of_sequence (y : ℤ → S.ι → Ω) : Subgroup (Ω ≃ₐ[k] Ω) := Subgroup.closure {σ | S.compatible_shift_sequences y fun b => σ ∘ y b}
def extended_phi (y : ℤ → S.ι → Ω) : IntermediateField k Ω := fixedField (S.galois_group_of_sequence y)
def relation_data_fast_growing_bounds_algebraic (y : ℤ → S.ι → Ω) : IntermediateField k Ω := orbit_set_is_closed (S.extended_phi y)
structure analytic_set_structure (y : ℤ → S.ι → Ω) (G : Finset (MvPolynomial S.ι Ω)) : Prop where
  mem : coeffs_union_of_finset G ⊆ S.extended_phi y
  zero : ∀ g ∈ G, eval (y 0) g = 0
  fix : ∀ τ : Ω ≃ₐ[k] Ω, ∀ g ∈ G, (∀ σ ∈ S.galois_group_of_sequence y, eval (σ ∘ y 0) (MvPolynomial.map (τ : Ω →+* Ω) g) = 0) →
    ∀ α, τ (g.coeff α) = g.coeff α
  div : is_integral_multiple G {P | main_construction_polynomial_degree_height_tower P (S.extended_phi y) ∧ eval (y 0) P = 0}
def auxiliary_pair_conditions (y : ℤ → S.ι → Ω) (D : Ideal S.R) : Prop := ∃ O : ValuationSubring Ω, valuation_ideal_condition O (y 0) D ∧ ∀ a ∈ S.relation_data_fast_growing_bounds_algebraic y, a ∈ O
def equivalence_class_with_valuation_membership (E : IntermediateField k Ω) (O : ValuationSubring Ω) (x : S.ι → Ω) : Set (S.ι → Ω) :=
  {x' | witt_ideal E x' = witt_ideal E x ∧ ∃ l, x' ∈ S.of_target O l x}
end geometric_setup_reduction_valuation_roth

end
end reduction_valuation_roth
