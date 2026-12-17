import Proofs.equigeneric_ideal_classes

noncomputable section

open MvPolynomial NumberField IsDedekindDomain Module derivation_frame_existence.computable_ideal_enumeration ideal_saturation_main_theorems.bounded_degree_ideal_equigenericity

namespace ideal_saturation_main_theorems.global_computable_selection_property

def reduction_axioms : Prop := ∃ G : ℕ → ℕ, Computable G ∧ ∀ (N n d : ℕ) (K : Type) [Field K] [NumberField K]
  (S : Finset (HeightOneSpectrum (𝓞 K))) (κ : ℕ), κ = G (N + d + finrank ℚ K) →
  (∀ I : Ideal (MvPolynomial (Fin N) K), bounded_degree_ideal n d S I → ∃ (L R : Type) (_ : Field L) (_ : NumberField L)
    (_ : Algebra K L) (_ : Field R) (_ : Algebra L R) (x : Fin N → R) (t : Fin (n + 1) → R)
    (χ : MvPolynomial (Fin (n + 1)) K), finrank ℚ L ≤ κ ∧ good_point_bounded_degree_ideal_equigenericity (I.map (map (algebraMap K L))) x ∧
      IntermediateField.adjoin L (Set.range t) = ⊤ ∧ χ ≠ 0 ∧ aeval t (map (algebraMap K L) χ) = 0 ∧ χ.totalDegree ≤ κ ∧
        ∀ α, Height.logHeight₁ (χ.coeff α) ≤ κ * computable_cond S) ∧
  ∃ T : Finset (Ideal (MvPolynomial (Fin N) K)), (T.card : ℝ) ≤ Real.exp (κ * computable_cond S) ∧
    ∀ I, bounded_degree_ideal n d S I → ∃ J ∈ T, equigeneric_ideals K I J

def height_spectrum_approximation_condition : Prop := ∀ (N n d a b : ℕ) (K : Type) [Field K] [NumberField K] (S : Finset (HeightOneSpectrum (𝓞 K)))
  (I : Ideal (MvPolynomial (Fin N) K)), 0 < a → 0 < b → entropy_axioms_full n d a b I →
    (∀ v ∉ S, well_behaved_after_move n d a b (v.valuation K).valuationSubring I) → bounded_degree_ideal n d S I

end ideal_saturation_main_theorems.global_computable_selection_property
