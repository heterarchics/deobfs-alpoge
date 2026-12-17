import Proofs.effective_ideal_finiteness
import Proofs.jacobian_valuation_model

noncomputable section

open MvPolynomial IntermediateField ideal_saturation_main_theorems.bounded_degree_ideal_equigenericity ideal_saturation_main_theorems.effective_ideal_finiteness

namespace ideal_saturation_main_theorems.finite_bertini_kolmogorov

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n m : ℕ}

def transcendence_basis_jacobian_condition (O : ValuationSubring K) (u : Fin n → K) (i : Fin n) (D : Fin n → Derivation k K K) : Prop :=
  IsTranscendenceBasis k u ∧ (Matrix.of fun a b => D a (u b)) = 1 ∧ (∀ a, O.valuation a < 1 ↔ a / u i ∈ O) ∧
    ∀ P : MvPolynomial (Fin n) k, P ≠ 0 → i ∉ P.vars → O.valuation (aeval u P) = 1

variable (k) in
def derivation_sum_valuation_bound (μ : ValuationSubring K → ℕ) (z : Fin n → K) (π : (Fin m → Fin n) → K) : Prop :=
  ∀ O u i (D : Fin n → Derivation k K K), transcendence_basis_jacobian_condition O u i D → ∀ (I : Fin m → Fin n) (c : ℕ),
    c = (Finset.univ.filter fun s => I s = i).card → (∑ J, π J * ∏ s, D (I s) (z (J s))) * u i ^ (c - c ⌈/⌉ μ O) ∈ O

variable (k) in
def periodicity_data (μ : ValuationSubring K → ℕ) (z : Fin n → K) (M : ℕ) (g : K) : Prop :=
  ∀ O u i (D : Fin n → Derivation k K K), transcendence_basis_jacobian_condition O u i D →
    g * (Matrix.of fun a b => D a (z b)).det ^ M * u i ^ (M - M ⌈/⌉ μ O) ∈ O

def main_valuation_theorem_finite_bertini_kolmogorov : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra (AlgebraicClosure ℚ) k] [Algebra k K] (n m q : ℕ)
  (z : Fin n → K) (y : Fin q → K) (μ : ValuationSubring K → ℕ) (π : (Fin m → Fin n) → K),
  (⊤ : IntermediateField (AlgebraicClosure ℚ) k).FG → adjoin k (Set.range y) = ⊤ → IsTranscendenceBasis k z →
  (∀ O, (∀ i, y i ∈ O) → μ O = 1) → {O | ¬ (∀ i, y i ∈ O) ∧ μ O ≠ 0}.Finite → π ≠ 0 → derivation_sum_valuation_bound k μ z π →
  (∀ a, derivation_sum_valuation_bound k μ z (z a • π)) → ∃ M > 0, ∃ g ≠ 0, periodicity_data k μ z M g ∧ ∀ a, periodicity_data k μ z M (g * z a)

def Base : Prop := ∀ (N n d : ℕ) (K : Type) [Field K] [CharZero K] (A : Subalgebra ℚ K) [IsFractionRing A K]
  (I : Ideal (MvPolynomial (Fin N) A)), A.FG → good_ideal_structure_2.good_ideal_structure n I →
  (∀ f, f ∈ I ↔ truncation_cone_approximation (Ideal.span {g | g ∈ I ∧ g.IsHomogeneous d}) f) →
  (∀ (R : Type) [Field R] [Algebra K R] (x : Fin N → R), good_point_bounded_degree_ideal_equigenericity (I.map (map (algebraMap A K))) x →
    GT.transcendence_basis_derivation_property K R) → ∃ (p M : ℕ) (τ : Fin p → K) (f : K) (χ : MvPolynomial (Fin (n + 1)) K),
    AlgebraicIndependent ℚ τ ∧ f ≠ 0 ∧ χ ≠ 0 ∧ (∀ α, χ.coeff α ∈ adjoin ℚ (Set.range τ)) ∧
    (∃ (R : Type) (_ : Field R) (_ : Algebra (AlgebraicClosure K) R) (x : Fin N → R) (t : Fin (n + 1) → R),
      good_point_bounded_degree_ideal_equigenericity (I.map (map (algebraMap A (AlgebraicClosure K)))) x ∧ adjoin (AlgebraicClosure K) (Set.range t) = ⊤ ∧
        aeval t (map (algebraMap K (AlgebraicClosure K)) χ) = 0) ∧
    ∀ O : ValuationSubring K, (∀ c : ℚ, (c : K) ∈ O) → ∃ ρ, derivation_frame_existence.Frame ℚ O {z | (A : Set K) ⊆ O → O.valuation z = 1} τ ρ ∧
      f * ρ ^ M ∈ O ∧ ∀ a, f * τ a * ρ ^ M ∈ O

def theta_algebraicity_bound_property : Prop := ∃ G : ℕ → ℕ, Computable G ∧ ∀ a b, 0 < a → bounded_support_step a b fun N d r => (2 * r) ^ G (N + d + a + b)

end ideal_saturation_main_theorems.finite_bertini_kolmogorov
