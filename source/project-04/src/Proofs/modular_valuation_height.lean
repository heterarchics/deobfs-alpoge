module
public import Proofs.galois_torsion_weierstrass
public import Proofs.weierstrass_eisenstein_invariants

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical NNReal

noncomputable def special_point_in_upper_half_plane (c : ℕ) : ℍ :=
  if c = 0 then UpperHalfPlane.mk (-1 / 2 + ((√3 / 2 : ℝ) : ℂ) * Complex.I) (by simp)
  else UpperHalfPlane.I

def index_select_by_c (c : ℕ) : Fin 3 := if c = 0 then 2 else 1

def valuation_from_height_spectrum {L : Type} [Field L] [NumberField L] (ι : L →+* ℂ) (w : HeightOneSpectrum (𝓞 L))
    (K : Subfield ℂ) (hK : ∀ x : L, ι x ∈ K) (v' : Valuation K ℝ≥0) : Prop :=
  ∀ x : L, x ≠ 0 → v' ⟨ι x, hK x⟩ = (2 : ℝ≥0) ^ (-valuation_log_at w x)

def modular_values_in_subfield (K : Subfield ℂ) (p c : ℕ) : Prop :=
  ∀ (γ : SL(2, ℤ)) (k : Fin 3) (a b : Fin 2 → ZMod p),
    scaled_weierstrass_triple k p a (γ • special_point_in_upper_half_plane c) ∈ K ∧ eta_quotient_ratio p a b (γ • special_point_in_upper_half_plane c) ∈ K

def valuation_closeness_condition {L : Type} [Field L] [NumberField L] (ι : L →+* ℂ) (w : HeightOneSpectrum (𝓞 L))
    (p : ℕ) (k : Fin 3) (τ τ₀ : ℍ) (g : SL(2, ℤ)) (K : Subfield ℂ) (v' : Valuation K ℝ≥0) : Prop :=
  ∀ a : Fin 2 → ZMod p, a ≠ 0 → ∃ (h₁ : scaled_weierstrass_triple k p a τ ∈ K) (h₂ : scaled_weierstrass_triple k p a (g • τ₀) ∈ K),
    v' ⟨_, h₂⟩ ≤ 1 ∧ v' (⟨_, h₁⟩ - ⟨_, h₂⟩) < 1

end valuation_height_bounds_4
