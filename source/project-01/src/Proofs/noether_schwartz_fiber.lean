module
public import Proofs.auxiliary_height_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.option_elimination_reduction
open MvPolynomial diophantine_approximation_height_bounds bounded_height_framework_2.V.primcodable_structure
open Fintype (card)

def auxiliary_natural_bound (M g : ℕ) : ℕ := (M + 2) * (g + 1) ^ (M + 2)

def aux_bound_exp (M g : ℕ) : ℕ := (g + M + 3) ^ (4 * (M + 2) ^ 3)

def iterated_aux_bound (M g : ℕ) : ℕ := aux_bound_exp (M + 1) (aux_bound_exp M g)

def noether_lemma_statement : Prop := ∀ (K A ι : Type) [Field K] [Infinite K] [CommRing A] [IsDomain A] [Algebra K A] [Finite ι]
  (z : ι → A), Algebra.adjoin K (Set.range z) = ⊤ → ∃ (n : ℕ) (ψ : Fin n → A), AlgebraicIndependent K ψ ∧
    (∀ i, ψ i ∈ Submodule.span K (Set.range z)) ∧ Algebra.IsIntegral (Algebra.adjoin K (Set.range ψ)) A

def schwartz_lemma_statement : Prop := ∀ (K ι : Type) [Field K] [Fintype ι] (g : ℕ) (f : Option ι → MvPolynomial ι K), 0 < g →
  (∀ o, (f o).totalDegree ≤ g) → ∃ W : MvPolynomial (Option ι) K, W ≠ 0 ∧
    W.totalDegree ≤ (card ι + 1) * g ^ card ι ∧ aeval f W = 0

def hilbert_nullstellensatz_statement : Prop := ∀ (K ι κ : Type) [Field K] [Infinite K] [Fintype ι] [Fintype κ] (g : ℕ)
  (f : κ → MvPolynomial ι K), (∀ i, (f i).totalDegree ≤ g) → (∀ y : ι → AlgebraicClosure K, ∃ i, aeval y (f i) ≠ 0) →
    ∃ h : κ → MvPolynomial ι K, (∀ i, (h i).totalDegree ≤ auxiliary_natural_bound (card ι) g) ∧ ∑ i, h i * f i = 1

def fiber_nonempty_noether_lemma_and_nullstellensatz {γ ι κ Ω : Type} [Field Ω] (Y : κ → MvPolynomial (γ ⊕ ι) ℤ) (c : γ → Ω) : Prop :=
  ∃ y : ι → Ω, ∀ i, aeval (Sum.elim c y) (Y i) = 0

def uniform_fiber_transfer : Prop := ∀ (γ ι κ Ω : Type) [Fintype ι] [Fintype κ] [Field Ω] [CharZero Ω] [IsAlgClosed Ω] (M g : ℕ)
  (Y : κ → MvPolynomial (γ ⊕ ι) ℤ) (c : γ → Ω), card ι ≤ M → (∀ i, bounded_height_number_field_conditions g (Y i)) →
    ∃ (μ : MvPolynomial γ ℤ) (R : Finset (MvPolynomial γ ℤ)), bounded_height_number_field_conditions (aux_bound_exp M g - 1) μ ∧ aeval c μ ≠ 0 ∧
      (∀ r ∈ R, bounded_height_number_field_conditions (aux_bound_exp M g) r ∧ aeval c r = 0) ∧
      ∀ (Ω' : Type) [Field Ω'] [CharZero Ω'] [IsAlgClosed Ω'] (c' : γ → Ω'), aeval c' μ ≠ 0 → (∀ r ∈ R, aeval c' r = 0) →
        (fiber_nonempty_noether_lemma_and_nullstellensatz Y c' ↔ fiber_nonempty_noether_lemma_and_nullstellensatz Y c)

def diophantine_vanishing : Prop := ∀ (γ ι κ F : Type) [Fintype γ] [Fintype ι] [Fintype κ] [Field F] [NumberField F] (M g : ℕ)
  (Y : κ → MvPolynomial (γ ⊕ ι) ℤ) (c : γ → F), card ι ≤ M → (∀ i, bounded_height_number_field_conditions g (Y i)) →
  fiber_nonempty_noether_lemma_and_nullstellensatz Y (algebraMap F (AlgebraicClosure F) ∘ c) → ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra F E)
    (y : ι → E), Module.finrank F E ≤ aux_bound_exp M g ^ M ∧ (∀ l, ht (y l) ≤ aux_bound_exp M g ^ 3 * (1 + ∑ j, ht (c j))) ∧
      ∀ i, aeval (Sum.elim (algebraMap F E ∘ c) y) (Y i) = 0

def transcendence_height_bounds : Prop := ∀ (σ γ ι κ κ' : Type) [Fintype γ] [Fintype ι] [Fintype κ] [Fintype κ'] (M g : ℕ)
  (V : κ' → MvPolynomial (σ ⊕ γ) ℤ) (Y : κ → MvPolynomial (γ ⊕ ι) ℤ), card γ ≤ M → card ι ≤ M →
  (∀ i, bounded_height_number_field_conditions g (V i)) → (∀ i, bounded_height_number_field_conditions g (Y i)) →
  (∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] (t : σ → Ω) (c : γ → Ω), AlgebraicIndependent ℚ t →
    (∀ i, aeval (Sum.elim t c) (V i) = 0) → fiber_nonempty_noether_lemma_and_nullstellensatz Y c) →
  ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] (t : σ → Ω) (c : γ → Ω), (∀ i, aeval (Sum.elim t c) (V i) = 0) →
    has_small_degree_annihilator (iterated_aux_bound M g) t ∨ fiber_nonempty_noether_lemma_and_nullstellensatz Y c

def implication_chain_base : Prop := noether_lemma_statement → schwartz_lemma_statement → hilbert_nullstellensatz_statement
def implication_nullstellensatz_to_transfer : Prop := hilbert_nullstellensatz_statement → uniform_fiber_transfer
def implication_transfer_to_number_field : Prop := uniform_fiber_transfer → diophantine_vanishing
def lift_preservation_implies_sieve : Prop := uniform_fiber_transfer → transcendence_height_bounds

end bounded_height_framework_2.option_elimination_reduction
