import Proofs.good_reduction_height

noncomputable section

open MvPolynomial NumberField IsDedekindDomain Module

namespace derivation_frame_existence.computable_ideal_enumeration

def computable_cond {K : Type} [Field K] [NumberField K] (S : Finset (HeightOneSpectrum (𝓞 K))) : ℝ :=
  1 + ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal) + Real.log |(discr K : ℝ)|

def computable_height_bound_exists_computable_height_bounds_4 : Prop := ∃ G : ℕ → ℕ, Computable G ∧ ∀ (n d : ℕ), 3 ≤ d → ∀ (K : Type) [Field K] [NumberField K]
  (S : Finset (HeightOneSpectrum (𝓞 K))) (F : MvPolynomial (Fin n) ((S : Set (HeightOneSpectrum (𝓞 K))).integer K)),
  F.IsHomogeneous d → nondegenerate_polynomial F → ∃ g : GL (Fin n) K, ∀ α,
    Height.logHeight₁ ((subst g.val (map (algebraMap _ K) F)).coeff α) ≤ (2 * finrank ℚ K) ^ G (n + d) * computable_cond S

def computable_integer_coefficient_bound_exists_computable_height_bounds_4 : Prop := ∃ G : ℕ → ℕ, Computable G ∧ ∀ (n d : ℕ), 3 ≤ d → ∀ (F : MvPolynomial (Fin n) ℤ) (D : ℤ),
  F.IsHomogeneous d → D ≠ 0 → (∀ i, ∃ N : ℕ, (D : MvPolynomial (Fin n) ℤ) * X i ^ N ∈
    Ideal.span (insert F (Set.range fun j => pderiv j F))) →
    ∃ g : GL (Fin n) ℤ, ∀ α, |(subst g.val F).coeff α| ≤ (2 * |D|) ^ G (n + d)

def height_bound_theorem : Prop := ∃ G : ℕ → ℕ, Computable G ∧ ∀ (n d : ℕ), 3 ≤ d → ∀ (K : Type) [Field K] [NumberField K]
  (S : Finset (HeightOneSpectrum (𝓞 K))) (F : MvPolynomial (Fin n) K), F.IsHomogeneous d →
  (∀ v ∉ S, field_galois_approximation.well_behaved_after_move v F) → ∃ (a : Kˣ) (g : GL (Fin n) K), ∀ α,
    Height.logHeight₁ ((C (a : K) * subst g.val F).coeff α) ≤ (2 * finrank ℚ K) ^ G (n + d) * computable_cond S

def noetherian_fiberwise_analysis : Prop := ∃ G : ℕ → ℕ, Computable G ∧ ∀ (n d : ℕ), 3 ≤ d → ∀ (K : Type) [Field K] [NumberField K]
  (S : Finset (HeightOneSpectrum (𝓞 K))), ∃ T : Finset (MvPolynomial (Fin n) K),
  (T.card : ℝ) ≤ Real.exp ((2 * finrank ℚ K) ^ G (n + d) * computable_cond S) ∧ ∀ F : MvPolynomial (Fin n) K, F.IsHomogeneous d →
    (∀ v ∉ S, field_galois_approximation.well_behaved_after_move v F) → ∃ (a : Kˣ) (g : GL (Fin n) K), C (a : K) * subst g.val F ∈ T

def integral_finite_representative_set : Prop := ∃ G : ℕ → ℕ, Computable G ∧ ∀ (n d : ℕ), 3 ≤ d → ∀ (K : Type) [Field K] [NumberField K]
  (S : Finset (HeightOneSpectrum (𝓞 K))),
  ∃ T : Finset (MvPolynomial (Fin n) ((S : Set (HeightOneSpectrum (𝓞 K))).integer K)),
    (T.card : ℝ) ≤ Real.exp ((2 * finrank ℚ K) ^ G (n + d) * computable_cond S) ∧ ∀ F, F.IsHomogeneous d → nondegenerate_polynomial F →
      ∃ F₀ ∈ T, ∃ g : GL (Fin n) ((S : Set (HeightOneSpectrum (𝓞 K))).integer K), F = subst g.val F₀

def hypothesis_bundle_A : Prop := ∀ (n d : ℕ), 3 ≤ d → ∀ (K : Type) [Field K] [NumberField K] (S : Set (HeightOneSpectrum (𝓞 K))),
  S.Finite → ∀ D : S.integer K, D ≠ 0 → ∃ T : Set (MvPolynomial (Fin n) (S.integer K)), T.Finite ∧
    ∀ F : MvPolynomial (Fin n) (S.integer K), F.IsHomogeneous d →
      (∀ i, ∃ N : ℕ, D • (X i : MvPolynomial (Fin n) (S.integer K)) ^ N ∈
        Ideal.span (insert F (Set.range fun j => pderiv j F))) →
      ∃ F₀ ∈ T, ∃ g : GL (Fin n) (S.integer K), F = subst g.val F₀

end derivation_frame_existence.computable_ideal_enumeration
