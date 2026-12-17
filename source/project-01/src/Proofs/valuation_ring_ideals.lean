import Proofs.effective_ideal_finiteness
import Proofs.bertini_kolmogorov_ideals

noncomputable section

open MvPolynomial NumberField IsDedekindDomain Module derivation_frame_existence.computable_ideal_enumeration ideal_saturation_main_theorems.bounded_degree_ideal_equigenericity ideal_saturation_main_theorems.effective_ideal_finiteness

namespace ideal_saturation_main_theorems.valuation_ring_ideal_equivalence

variable {N N' : ℕ} (K : Type) {R : Type} [Field K] [Field R] [Algebra K R]

def modular_action_structure (x : Fin N → R) (O : ValuationSubring R) : Set R := {a | ∃ (f g : MvPolynomial (Fin N) K) (m : ℕ) (l : Fin N),
  f.IsHomogeneous m ∧ g.IsHomogeneous m ∧ x l ≠ 0 ∧ (∀ j, x j / x l ∈ O) ∧ O.valuation (aeval x g / x l ^ m) = 1 ∧
    a = aeval x f / aeval x g}

def equivalent_valuation_sets (x : Fin N → R) (x' : Fin N' → R) : Prop :=
  ∀ O : ValuationSubring R, (∀ c, algebraMap K R c ∈ O) → modular_action_structure K x O = modular_action_structure K x' O

def transcendence_basis_derivations_condition (n : ℕ) (x : Fin N → R) (ψ : Fin N' → R) : Prop := ∃ (z : Fin n → R) (D : Fin n → Derivation K R R) (m : ℕ),
  IsTranscendenceBasis K z ∧ (Matrix.of fun i j => D i (z j)) = 1 ∧ 0 < m ∧ (∀ i, GT.analytic_extension_into_cone D m (ψ i)) ∧
    ∀ O : ValuationSubring R, (∀ c, algebraMap K R c ∈ O) → ∃ i, ∀ u : Fin n → R, (∀ j, u j ∈ modular_action_structure K x O) →
      O.valuation (Matrix.of fun i j => D i (u j)).det ^ m ≤ O.valuation (ψ i)

variable {K}

def isomorphic_divisor_classes (I J : Ideal (MvPolynomial (Fin N) K)) : Prop := ∃ (R : Type) (_ : Field R) (_ : Algebra K R)
  (x x' : Fin N → R), good_point_bounded_degree_ideal_equigenericity I x ∧ good_point_bounded_degree_ideal_equigenericity J x' ∧ equivalent_valuation_sets K x x'

def ideal_property_n_d (n d : ℕ) (I : Ideal (MvPolynomial (Fin N) K)) : Prop :=
  good_ideal_structure_2.good_ideal_structure n I ∧ (∀ f, f ∈ I ↔ truncation_cone_approximation (Ideal.span {g | g ∈ I ∧ g.IsHomogeneous d}) f) ∧
    ∀ (R : Type) [Field R] [Algebra K R] (x : Fin N → R), good_point_bounded_degree_ideal_equigenericity I x →
      ∃ (r : ℕ) (ψ : Fin r → R), transcendence_basis_derivations_condition K n x ψ ∧ equivalent_valuation_sets K x ψ

def is_quadratic_degree_bound (d : ℕ) (I : Ideal (MvPolynomial (Fin N) K)) : Prop := well_behaved_ideal_effective_ideal_finiteness 2 d I ∧
  ∀ (R : Type) [Field R] [Algebra K R] (x : Fin N → R), good_point_bounded_degree_ideal_equigenericity I x → ∃ (r : ℕ) (ψ : Fin r → R), transcendence_basis_derivations_condition K 2 x ψ

def is_special_submodule (n d : ℕ) (I : Ideal (MvPolynomial (Fin N) K)) : Prop :=
  ideal_property_n_d n d I ∨ n = 2 ∧ is_quadratic_degree_bound d I

def noetherian_fiberwise_analysis : Prop := ∃ G : ℕ → ℕ, Computable G ∧ ∀ (N n d : ℕ) (K : Type) [Field K] [NumberField K]
  (S : Finset (HeightOneSpectrum (𝓞 K))), ∃ T : Finset (Ideal (MvPolynomial (Fin N) K)),
    (T.card : ℝ) ≤ Real.exp (G (N + d + finrank ℚ K) * computable_cond S) ∧
      ∀ I, is_special_submodule n d I → generic_position_outside_finite_set n S I → ∃ J ∈ T, isomorphic_divisor_classes I J

def bounded_generation : Prop := ∀ (N n d : ℕ) (K : Type) [Field K] [CharZero K] (T : Finset K), (⊤ : IntermediateField ℚ K).FG →
  ∃ s : Finset (Ideal (MvPolynomial (Fin N) K)), ∀ I, is_special_submodule n d I →
    (∀ O : ValuationSubring K, (∀ t ∈ T, t ∈ O) → good_ideal_structure_2.good_ideal_up_to_gal n O I) → ∃ J ∈ s, isomorphic_divisor_classes I J

def height_spectrum_approximation_condition : Prop := ∀ (N n d a b : ℕ) (K : Type) [Field K] [CharZero K] (I : Ideal (MvPolynomial (Fin N) K)),
  0 < a → 0 < b → entropy_axioms_full n d a b I → ideal_property_n_d n d I

end ideal_saturation_main_theorems.valuation_ring_ideal_equivalence
