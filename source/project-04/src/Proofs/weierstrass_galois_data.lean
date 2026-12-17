module
public import Proofs.torsion_bound_weierstrass

@[expose] public section

namespace valuation_height_bounds_4.entropy_structure

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

def modular_function_k_component {K : Type} [Field K] (k : Fin 3) (c₄ c₆ b₂ x : K) : K :=
  match k with
  | 0 => c₄ * c₆ * (x + b₂ / 12) / ((c₄ ^ 3 - c₆ ^ 2) / 1728)
  | 1 => c₄ ^ 2 * (x + b₂ / 12) ^ 2 / ((c₄ ^ 3 - c₆ ^ 2) / 1728)
  | 2 => c₆ * (x + b₂ / 12) ^ 3 / ((c₄ ^ 3 - c₆ ^ 2) / 1728)

theorem modular_function_k_component_ring_hom {K K' : Type} [Field K] [Field K'] (f : K →+* K') (k : Fin 3) (c₄ c₆ b₂ x : K) :
    f (modular_function_k_component k c₄ c₆ b₂ x) = modular_function_k_component k (f c₄) (f c₆) (f b₂) (f x) := by
  fin_cases k <;> simp [modular_function_k_component, map_div₀, map_ofNat]

variable {p : ℕ} [Fact p.Prime]

theorem eisenstein_series_zero_index_vanishes (k : Fin 3) (τ : ℍ) : scaled_weierstrass_triple k p 0 τ = 0 := by
  fin_cases k <;> simp [scaled_weierstrass_triple, weierstrass_p_at_lattice_point, combined_index_map, PeriodPair.weierstrassP_zero]

def theta_transform_condition (σ : ℂ ≃+* ℂ) (τ₁ τ₂ : ℍ) (S : Matrix (Fin 2) (Fin 2) (ZMod p)) : Prop :=
  ∀ k v, σ (scaled_weierstrass_triple k p v τ₁) = scaled_weierstrass_triple k p (S.mulVec v) τ₂

def conj_condition (σ : ℂ ≃+* ℂ) (τ₁ τ₂ : ℍ) (S : Matrix (Fin 2) (Fin 2) (ZMod p)) : Prop :=
  σ (std_add_char_zmod p) = std_add_char_zmod p ^ S.det.val ∧ theta_transform_condition σ τ₁ τ₂ S

structure WeierstrassCurveGaloisData {F : Type} [Field F] (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime] (L : Type)
    [Field L] [NumberField L] where
  ι : L →+* ℂ
  ζ : L
  τ : (F →+* L) → ℍ
  ξ : (F →+* L) → Fin 3 → (Fin 2 → ZMod p) → L
  S : (L ≃ₐ[ℚ] L) → (F →+* L) → Matrix (Fin 2) (Fin 2) (ZMod p)
  exists_galois_extension_containing_all_shift_preimages : IsGalois ℚ L
  embeds : Nonempty (F →+* L)
  root : ι ζ = std_add_char_zmod p
  invariant : ∀ a, ι (a (W.c₄ ^ 3 / W.Δ)) = modular_j_invariant_ratio (τ a)
  eq_scaled_weierstrass : ∀ a k v, ι (ξ a k v) = scaled_weierstrass_triple k p v (τ a)
  basis : ∀ a, ∃ e : (Fin 2 → ZMod p) →+ (W.map (ι.comp a)).toAffine.Point, Function.Injective e ∧
    (∀ T, p • T = 0 → T ∈ e.range) ∧ ∀ k v, v ≠ 0 →
      scaled_weierstrass_triple k p v (τ a) = modular_function_k_component k (ι (a W.c₄)) (ι (a W.c₆)) (ι (a W.b₂)) ((e v).xRep 0)
  conj : ∀ (s : L ≃ₐ[ℚ] L) a, ∃ σ : ℂ ≃+* ℂ, (∀ x, σ (ι x) = ι (s x)) ∧
    conj_condition σ (τ a) (τ ((s : L →+* L).comp a)) (S s a)

end valuation_height_bounds_4.entropy_structure
