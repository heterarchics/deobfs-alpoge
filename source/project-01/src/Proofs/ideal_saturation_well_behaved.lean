import Proofs.nondegenerate_polynomial_bound

noncomputable section

open MvPolynomial NumberField IsDedekindDomain

namespace ideal_saturation_main_theorems

variable {N : ℕ} {A : Type} [CommRing A]

def truncation_cone_approximation (I : Ideal (MvPolynomial (Fin N) A)) (f : MvPolynomial (Fin N) A) : Prop := ∀ l, ∃ e : ℕ, X l ^ e * f ∈ I

def base_to_add_hom (I : Ideal (MvPolynomial (Fin N) A)) {k : Type} [Field k] (φ : A →+* k) (x : Fin N → k) : Set (Fin N → k) :=
  {w | ∀ f ∈ I, ∑ i, eval₂ φ x (pderiv i f) * w i = 0}

def exists_good_kahler_form (n a b e : ℕ) (I : Ideal (MvPolynomial (Fin N) A))
    (γ : Fin N → (Fin a → Fin (n + 1) → Fin N) → MvPolynomial (Fin N) A) : Prop :=
  (∀ l S, (γ l S).IsHomogeneous (e + a * (n + 1) + b)) ∧
    ∀ (k : Type) [Field k] (φ : A →+* k) (x : Fin N → k), x ≠ 0 → (∀ f ∈ I, eval₂ φ x f = 0) →
      ∃ (w : Fin (n + 1) → Fin N → k) (c : k), LinearIndependent k w ∧
        (Submodule.span k (Set.range w) : Set (Fin N → k)) = base_to_add_hom I φ x ∧ c ≠ 0 ∧
        ∀ l S, eval₂ φ x (γ l S) = c * x l ^ e * ∏ t, (Matrix.of fun i j => w i (S t j)).det

structure entropy_axioms_full (n d a b : ℕ) (I : Ideal (MvPolynomial (Fin N) A)) : Prop where
  cut : ∀ f, f ∈ I ↔ truncation_cone_approximation (Ideal.span {g | g ∈ I ∧ g.IsHomogeneous d}) f
  integral : ∀ (k : Type) [Field k] (φ : A →+* k), ∃ P : Ideal (MvPolynomial (Fin N) k), P.IsPrime ∧
    (∀ f, f ∈ P ↔ truncation_cone_approximation (I.map (map φ)) f) ∧ ∀ f ∈ P, f.IsHomogeneous 1 → f = 0
  canonical : ∃ e γ, exists_good_kahler_form n a b e I γ

def linear_generation_condition (I : Ideal (MvPolynomial (Fin N) A)) : Prop := ∀ (e : ℕ) (g : Fin N → MvPolynomial (Fin N) A),
  (∀ l, (g l).IsHomogeneous (e + 1)) → (∀ l l', X l' ^ e * g l - X l ^ e * g l' ∈ I) →
    ∃ f : MvPolynomial (Fin N) A, f.IsHomogeneous 1 ∧ ∀ l, g l - X l ^ e * f ∈ I

def move (g : GL (Fin N) A) (I : Ideal (MvPolynomial (Fin N) A)) : Ideal (MvPolynomial (Fin N) A) :=
  Ideal.span (derivation_frame_existence.subst g.val '' I)

def well_behaved_after_move (n d a b : ℕ) {K : Type} [Field K] (O : ValuationSubring K) (I : Ideal (MvPolynomial (Fin N) K)) :
    Prop := ∃ g : GL (Fin N) K, entropy_axioms_full n d a b ((move g I).comap (map O.subtype))

def computable_enumeration_number_fields (a b : ℕ) : Prop := ∀ (N n d : ℕ) (K : Type) [Field K] [NumberField K]
  (S : Finset (HeightOneSpectrum (𝓞 K))), ∃ T : Finset (Ideal (MvPolynomial (Fin N) K)),
    ∀ I : Ideal (MvPolynomial (Fin N) K), entropy_axioms_full n d a b I → linear_generation_condition I →
      (∀ v ∉ S, well_behaved_after_move n d a b (v.valuation K).valuationSubring I) → ∃ g : GL (Fin N) K, move g I ∈ T

def height_bound_theorem (a b : ℕ) : Prop := ∀ N n d r : ℕ, ∃ c : ℝ, ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = r →
  ∀ (S : Finset (HeightOneSpectrum (𝓞 K))) (I : Ideal (MvPolynomial (Fin N) K)), entropy_axioms_full n d a b I →
    linear_generation_condition I → (∀ v ∉ S, well_behaved_after_move n d a b (v.valuation K).valuationSubring I) →
      ∃ (g : GL (Fin N) K) (G : Set (MvPolynomial (Fin N) K)), (∀ f, f ∈ move g I ↔ truncation_cone_approximation (Ideal.span G) f) ∧
        ∀ f ∈ G, f.IsHomogeneous d ∧ ∀ α, Height.logHeight₁ (f.coeff α) ≤
          c * (1 + ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal) + Real.log |(discr K : ℝ)|)

def main_result_a1_b0 : Prop := computable_enumeration_number_fields 1 0 ∧ height_bound_theorem 1 0

def computable_ideal_bound_exists_computable_ideal_enumeration : Prop := ∀ a, 0 < a → computable_enumeration_number_fields a 0 ∧ height_bound_theorem a 0

def computable_ideal_bound_two_params : Prop := ∀ a b, 0 < a → 0 < b → computable_enumeration_number_fields a b ∧ height_bound_theorem a b

end ideal_saturation_main_theorems
