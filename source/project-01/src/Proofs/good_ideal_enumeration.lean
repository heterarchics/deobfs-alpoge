import Proofs.computable_ideal_enumeration_3

noncomputable section

open MvPolynomial NumberField IsDedekindDomain Module derivation_frame_existence.computable_ideal_enumeration

namespace ideal_saturation_main_theorems.good_ideal_structure_2

variable {N : ℕ} {A : Type} [CommRing A]

structure good_ideal_structure (n : ℕ) (I : Ideal (MvPolynomial (Fin N) A)) : Prop where
  integral : ∀ (k : Type) [Field k] (φ : A →+* k), ∃ P : Ideal (MvPolynomial (Fin N) k), P.IsPrime ∧
    (∀ f, f ∈ P ↔ truncation_cone_approximation (I.map (map φ)) f) ∧ ∀ f ∈ P, f.IsHomogeneous 1 → f = 0
  smooth : ∀ (k : Type) [Field k] (φ : A →+* k) (x : Fin N → k), x ≠ 0 → (∀ f ∈ I, eval₂ φ x f = 0) →
    ∃ w : Fin (n + 1) → Fin N → k, LinearIndependent k w ∧
      (Submodule.span k (Set.range w) : Set (Fin N → k)) = base_to_add_hom I φ x

def good_ideal_up_to_gal (n : ℕ) {K : Type} [Field K] (O : ValuationSubring K) (I : Ideal (MvPolynomial (Fin N) K)) : Prop :=
  ∃ g : GL (Fin N) K, good_ideal_structure n ((move g I).comap (map O.subtype))

def bounded_support_step (a b : ℕ) (c : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ (N n d : ℕ) (K : Type) [Field K] [NumberField K]
  (S : Finset (HeightOneSpectrum (𝓞 K))), ∃ T : Finset (Ideal (MvPolynomial (Fin N) K)),
    (T.card : ℝ) ≤ Real.exp (c N d (finrank ℚ K) * computable_cond S) ∧
    (∀ J ∈ T, ∃ G : Set (MvPolynomial (Fin N) K), (∀ f, f ∈ J ↔ truncation_cone_approximation (Ideal.span G) f) ∧ ∀ f ∈ G,
      f.totalDegree ≤ c N d (finrank ℚ K) ∧ ∀ α, Height.logHeight₁ (f.coeff α) ≤ c N d (finrank ℚ K) * computable_cond S) ∧
    ∀ I : Ideal (MvPolynomial (Fin N) K), entropy_axioms_full n d a b I → linear_generation_condition I →
      (∀ v ∉ S, good_ideal_up_to_gal n (v.valuation K).valuationSubring I) → ∃ g : GL (Fin N) K, move g I ∈ T

def computable_ideal_bound_exists_computable_ideal_enumeration : Prop := ∃ G : ℕ → ℕ, Computable G ∧ ∀ a, 0 < a → bounded_support_step a 0 fun N d r => (2 * r) ^ G (N + d + a)

def computable_ideal_bound_two_params : Prop := ∃ G : ℕ → ℕ, Computable G ∧ ∀ a b, 0 < a → 0 < b → bounded_support_step a b fun N d r => G (N + d + a + b + r)

end ideal_saturation_main_theorems.good_ideal_structure_2
