import Mathlib

namespace ring_automorphism_lifting.K

open MvPolynomial

def katznelson_vanishing_condition {A Ω J : Type} [CommRing A] [Field Ω] {ι : J → Type} (e : A →+* Ω)
    (S : Finset (MvPolynomial (Σ j, ι j) A)) (P : ∀ j, ι j → Ω) : Prop :=
  ∀ c : J → Ω, ∀ m ∈ S, eval₂ e (fun x => c x.1 * P x.1 x.2) m = 0

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

structure Cone {ι : Type} [Fintype ι] (U : Set E) (f : E → ι → ℂ) : Prop where
  isOpen : IsOpen U
  conn : IsPreconnected U
  cone_eval_polynomial_analytic : AnalyticOnNhd ℂ f U
  ne : ∀ u ∈ U, f u ≠ 0
  q_bounded_closed_is_compact : ∃ K, IsCompact K ∧ K ⊆ U ∧ ∀ u ∈ U, ∃ k ∈ K, ∃ c : ℂ, f u = c • f k
  derivative_injectivity : ∀ u ∈ U, ∀ (t : E) (c : ℂ), fderiv ℂ f u t = c • f u → t = 0

structure multi_cone_structure {J : Type} {ι : J → Type} [∀ j, Fintype (ι j)] (U : Set E)
    (f : ∀ j, E → ι j → ℂ) : Prop where
  isOpen : IsOpen U
  conn : IsPreconnected U
  cone_eval_polynomial_analytic : ∀ j, AnalyticOnNhd ℂ (f j) U
  ne : ∀ u ∈ U, ∀ j, f j u ≠ 0
  q_bounded_closed_is_compact : ∃ K, IsCompact K ∧ K ⊆ U ∧ ∀ u ∈ U, ∃ k ∈ K, ∀ j, ∃ c : ℂ, f j u = c • f j k
  derivative_injectivity : ∀ u ∈ U, ∀ t : E, (∀ j, ∃ c : ℂ, fderiv ℂ (f j) u t = c • f j u) → t = 0

end ring_automorphism_lifting.K
