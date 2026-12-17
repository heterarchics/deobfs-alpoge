import Proofs.valuation_ring_ideals

noncomputable section

open MvPolynomial NumberField IsDedekindDomain Module derivation_frame_existence.computable_ideal_enumeration ideal_saturation_main_theorems.bounded_degree_ideal_equigenericity ideal_saturation_main_theorems.effective_ideal_finiteness ideal_saturation_main_theorems.valuation_ring_ideal_equivalence

namespace ideal_saturation_main_theorems.computable_height_bound

def effective_bounded_finiteness : Prop := ∃ G : ℕ → ℕ, Computable G ∧ ∀ (N n d : ℕ) (K : Type) [Field K] [NumberField K]
  (S : Finset (HeightOneSpectrum (𝓞 K))) (κ : ℕ), κ = (2 * finrank ℚ K) ^ G (N + d) →
  (∀ I : Ideal (MvPolynomial (Fin N) K), well_behaved_ideal_effective_ideal_finiteness n d I → generic_position_outside_finite_set n S I → ∃ (L R : Type) (_ : Field L)
    (_ : NumberField L) (_ : Algebra K L) (_ : Field R) (_ : Algebra L R) (x : Fin N → R) (t : Fin (n + 1) → R)
    (χ : MvPolynomial (Fin (n + 1)) K), finrank ℚ L ≤ κ ∧ good_point_bounded_degree_ideal_equigenericity (I.map (map (algebraMap K L))) x ∧
      IntermediateField.adjoin L (Set.range t) = ⊤ ∧ χ ≠ 0 ∧ aeval t (map (algebraMap K L) χ) = 0 ∧ χ.totalDegree ≤ κ ∧
        ∀ α, Height.logHeight₁ (χ.coeff α) ≤ κ * computable_cond S) ∧
  (∃ T : Finset (Ideal (MvPolynomial (Fin N) K)), (T.card : ℝ) ≤ Real.exp (κ * computable_cond S) ∧
    ∀ I, well_behaved_ideal_effective_ideal_finiteness n d I → generic_position_outside_finite_set n S I → ∃ J ∈ T, equigeneric_ideals K I J) ∧
  ∃ T : Finset (Ideal (MvPolynomial (Fin N) K)), (T.card : ℝ) ≤ Real.exp (κ * computable_cond S) ∧
    ∀ I, is_special_submodule n d I → generic_position_outside_finite_set n S I → ∃ J ∈ T, isomorphic_divisor_classes I J

end ideal_saturation_main_theorems.computable_height_bound
