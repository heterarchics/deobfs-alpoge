import Proofs.good_ideal_enumeration
import Proofs.derivation_determinant_divisibility

noncomputable section

open MvPolynomial NumberField IsDedekindDomain Module derivation_frame_existence.computable_ideal_enumeration ideal_saturation_main_theorems.good_ideal_structure_2

namespace ideal_saturation_main_theorems.bounded_degree_ideal_equigenericity

variable {N : ℕ} {K : Type} [Field K]

def good_point_bounded_degree_ideal_equigenericity (I : Ideal (MvPolynomial (Fin N) K)) {R : Type} [Field R] [Algebra K R] (x : Fin N → R) : Prop :=
  (∀ (f : MvPolynomial (Fin N) K) (m : ℕ), f.IsHomogeneous m → (f ∈ I ↔ aeval x f = 0)) ∧
    IntermediateField.adjoin K {w | ∃ i j, w = x i / x j} = ⊤

def bounded_degree_ideal (n d : ℕ) [NumberField K] (S : Finset (HeightOneSpectrum (𝓞 K))) (I : Ideal (MvPolynomial (Fin N) K)) : Prop :=
  good_ideal_structure n I ∧ (∀ f, f ∈ I ↔ truncation_cone_approximation (Ideal.span {g | g ∈ I ∧ g.IsHomogeneous d}) f) ∧
    (∀ (R : Type) [Field R] [Algebra K R] (x : Fin N → R), good_point_bounded_degree_ideal_equigenericity I x → GT.transcendence_basis_derivation_property K R) ∧
      ∀ v ∉ S, good_ideal_up_to_gal n (v.valuation K).valuationSubring I

def equigeneric_ideals (L : Type) [Field L] [Algebra K L] (I J : Ideal (MvPolynomial (Fin N) K)) : Prop :=
  ∃ (R : Type) (_ : Field R) (_ : Algebra L R) (x x' : Fin N → R), good_point_bounded_degree_ideal_equigenericity (I.map (map (algebraMap K L))) x ∧
    good_point_bounded_degree_ideal_equigenericity (J.map (map (algebraMap K L))) x'

def height_bound_theorem : Prop := ∀ N n d r : ℕ, ∃ c : ℕ, ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K = r →
  ∀ (S : Finset (HeightOneSpectrum (𝓞 K))) (I : Ideal (MvPolynomial (Fin N) K)), bounded_degree_ideal n d S I →
    ∃ (L R : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L) (_ : Field R) (_ : Algebra L R) (x : Fin N → R)
      (t : Fin (n + 1) → R) (χ : MvPolynomial (Fin (n + 1)) L), finrank ℚ L ≤ c ∧
      good_point_bounded_degree_ideal_equigenericity (I.map (map (algebraMap K L))) x ∧ IntermediateField.adjoin L (Set.range t) = ⊤ ∧ χ ≠ 0 ∧
      aeval t χ = 0 ∧ χ.totalDegree ≤ c ∧ ∀ α, Height.logHeight₁ (χ.coeff α) ≤ c * computable_cond S

def algebraic_elements_in_bottom : Prop := ∀ (N n d : ℕ) (K : Type) [Field K] [NumberField K] (S : Finset (HeightOneSpectrum (𝓞 K))),
  ∃ T : Finset (Ideal (MvPolynomial (Fin N) K)), ∀ I, bounded_degree_ideal n d S I → ∃ J ∈ T, equigeneric_ideals (AlgebraicClosure K) I J

def computable_enumeration_number_fields : Prop := ∀ (N n d : ℕ) (K : Type) [Field K] [NumberField K] (S : Finset (HeightOneSpectrum (𝓞 K))),
  ∃ T : Finset (Ideal (MvPolynomial (Fin N) K)), ∀ I, bounded_degree_ideal n d S I → ∃ J ∈ T, equigeneric_ideals K I J

end ideal_saturation_main_theorems.bounded_degree_ideal_equigenericity
