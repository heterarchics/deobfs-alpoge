import Proofs.effective_nullstellensatz_bound

noncomputable section

open MvPolynomial NumberField IsDedekindDomain Module derivation_frame_existence.computable_ideal_enumeration ideal_saturation_main_theorems.bounded_degree_ideal_equigenericity

namespace ideal_saturation_main_theorems.effective_ideal_finiteness

variable {N : ℕ}

def smooth_homogeneous {A : Type} [CommRing A] (n : ℕ) (I : Ideal (MvPolynomial (Fin N) A)) : Prop :=
  ∀ (k : Type) [Field k] (φ : A →+* k) (x : Fin N → k), x ≠ 0 → (∀ f ∈ I, eval₂ φ x f = 0) →
    ∃ w : Fin (n + 1) → Fin N → k, LinearIndependent k w ∧
      (Submodule.span k (Set.range w) : Set (Fin N → k)) = base_to_add_hom I φ x

def generic_position_outside_finite_set {K : Type} [Field K] [NumberField K] (n : ℕ) (S : Finset (HeightOneSpectrum (𝓞 K)))
    (I : Ideal (MvPolynomial (Fin N) K)) : Prop :=
  ∀ v ∉ S, ∃ g : GL (Fin N) K, smooth_homogeneous n ((move g I).comap (map (v.valuation K).valuationSubring.subtype))

def bounded_support_step (a b : ℕ) (c : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ (N n d : ℕ) (K : Type) [Field K] [NumberField K]
  (S : Finset (HeightOneSpectrum (𝓞 K))), ∃ T : Finset (Ideal (MvPolynomial (Fin N) K)),
    (T.card : ℝ) ≤ Real.exp (c N d (finrank ℚ K) * computable_cond S) ∧
    (∀ J ∈ T, ∃ G : Set (MvPolynomial (Fin N) K), (∀ f, f ∈ J ↔ truncation_cone_approximation (Ideal.span G) f) ∧ ∀ f ∈ G,
      f.totalDegree ≤ c N d (finrank ℚ K) ∧ ∀ α, Height.logHeight₁ (f.coeff α) ≤ c N d (finrank ℚ K) * computable_cond S) ∧
    ∀ I : Ideal (MvPolynomial (Fin N) K), entropy_axioms_full n d a b I → linear_generation_condition I → generic_position_outside_finite_set n S I →
      ∃ g : GL (Fin N) K, move g I ∈ T

def computable_ideal_bound_exists_computable_ideal_enumeration : Prop := ∃ G : ℕ → ℕ, Computable G ∧ ∀ a, 0 < a → bounded_support_step a 0 fun N d r => (2 * r) ^ G (N + d + a)

def computable_ideal_bound_two_params : Prop := ∃ G : ℕ → ℕ, Computable G ∧ ∀ a b, 0 < a → 0 < b → bounded_support_step a b fun N d r => G (N + d + a + b + r)

def well_behaved_ideal_effective_ideal_finiteness {K : Type} [Field K] (n d : ℕ) (I : Ideal (MvPolynomial (Fin N) K)) : Prop :=
  good_ideal_structure_2.good_ideal_structure n I ∧ (∀ f, f ∈ I ↔ truncation_cone_approximation (Ideal.span {g | g ∈ I ∧ g.IsHomogeneous d}) f) ∧
    ∀ (R : Type) [Field R] [Algebra K R] (x : Fin N → R), good_point_bounded_degree_ideal_equigenericity I x → GT.transcendence_basis_derivation_property K R

def effective_bounded_finiteness : Prop := ∃ G : ℕ → ℕ, Computable G ∧ ∀ (N n d : ℕ) (K : Type) [Field K] [NumberField K]
  (S : Finset (HeightOneSpectrum (𝓞 K))) (κ : ℕ), κ = G (N + d + finrank ℚ K) →
  (∀ I : Ideal (MvPolynomial (Fin N) K), well_behaved_ideal_effective_ideal_finiteness n d I → generic_position_outside_finite_set n S I → ∃ (L R : Type) (_ : Field L)
    (_ : NumberField L) (_ : Algebra K L) (_ : Field R) (_ : Algebra L R) (x : Fin N → R) (t : Fin (n + 1) → R)
    (χ : MvPolynomial (Fin (n + 1)) K), finrank ℚ L ≤ κ ∧ good_point_bounded_degree_ideal_equigenericity (I.map (map (algebraMap K L))) x ∧
      IntermediateField.adjoin L (Set.range t) = ⊤ ∧ χ ≠ 0 ∧ aeval t (map (algebraMap K L) χ) = 0 ∧ χ.totalDegree ≤ κ ∧
        ∀ α, Height.logHeight₁ (χ.coeff α) ≤ κ * computable_cond S) ∧
  ∃ T : Finset (Ideal (MvPolynomial (Fin N) K)), (T.card : ℝ) ≤ Real.exp (κ * computable_cond S) ∧
    ∀ I, well_behaved_ideal_effective_ideal_finiteness n d I → generic_position_outside_finite_set n S I → ∃ J ∈ T, equigeneric_ideals K I J

end ideal_saturation_main_theorems.effective_ideal_finiteness
