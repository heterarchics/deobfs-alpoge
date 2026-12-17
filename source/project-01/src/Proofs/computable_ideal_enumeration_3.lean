import Proofs.ideal_saturation_well_behaved
import Proofs.computable_height_representatives

noncomputable section

open MvPolynomial NumberField IsDedekindDomain Module derivation_frame_existence.computable_ideal_enumeration

namespace ideal_saturation_main_theorems.computable_ideal_enumeration

def bounded_support_step (a b : ℕ) (c : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ (N n d : ℕ) (K : Type) [Field K] [NumberField K]
  (S : Finset (HeightOneSpectrum (𝓞 K))), ∃ T : Finset (Ideal (MvPolynomial (Fin N) K)),
    (T.card : ℝ) ≤ Real.exp (c N d (finrank ℚ K) * computable_cond S) ∧
    (∀ J ∈ T, ∃ G : Set (MvPolynomial (Fin N) K), (∀ f, f ∈ J ↔ truncation_cone_approximation (Ideal.span G) f) ∧
      ∀ f ∈ G, f.IsHomogeneous d ∧ ∀ α, Height.logHeight₁ (f.coeff α) ≤ c N d (finrank ℚ K) * computable_cond S) ∧
    ∀ I : Ideal (MvPolynomial (Fin N) K), entropy_axioms_full n d a b I → linear_generation_condition I →
      (∀ v ∉ S, well_behaved_after_move n d a b (v.valuation K).valuationSubring I) → ∃ g : GL (Fin N) K, move g I ∈ T

def computable_ideal_bound_exists_computable_ideal_enumeration : Prop := ∃ G : ℕ → ℕ, Computable G ∧ ∀ a, 0 < a → bounded_support_step a 0 fun N d r => (2 * r) ^ G (N + d + a)

def computable_ideal_bound_two_params : Prop := ∃ G : ℕ → ℕ, Computable G ∧ ∀ a b, 0 < a → 0 < b → bounded_support_step a b fun N d r => G (N + d + a + b + r)

end ideal_saturation_main_theorems.computable_ideal_enumeration
