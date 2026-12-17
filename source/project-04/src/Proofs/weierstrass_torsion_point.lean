module
public import Proofs.weierstrass_galois_data
import Proofs.modular_construction_holds
import Proofs.period_pair_torsion_points
import Proofs.lattice_scaling_invariants

@[expose] public section

namespace valuation_height_bounds_4.entropy_structure

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

theorem weierstrass_torsion_point {F : Type} [Field F] (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) (σ : F →+* ℂ)
    (p : ℕ) [Fact p.Prime] : ∃ (τ : ℍ) (e : (Fin 2 → ZMod p) →+ (W.map σ).toAffine.Point),
      modular_j_invariant_ratio τ = σ (W.c₄ ^ 3 / W.Δ) ∧ Function.Injective e ∧ (∀ T, p • T = 0 → T ∈ e.range) ∧
      ∀ k v, v ≠ 0 → scaled_weierstrass_triple k p v τ = modular_function_k_component k (σ W.c₄) (σ W.c₆) (σ W.b₂) ((e v).xRep 0) := by
  have hV : (W.map σ).Δ ≠ 0 := by
    rw [WeierstrassCurve.map_Δ]
    exact (map_ne_zero σ).2 hΔ
  obtain ⟨Λ, e, ⟨hg₂, hg₃⟩, hasFDeriv_im_of_hasDerivAt, he, hr, hx⟩ :=
    p_torsion_injection_weierstrass existence_of_period_pair_valuation_height_bounds_5_3 weierstrass_parametrization_surjective_holds (W.map σ) hV p
  let τ : ℍ := ⟨Λ.ω₁ / Λ.ω₂, hasFDeriv_im_of_hasDerivAt⟩
  have hd : σ W.Δ = (σ W.c₄ ^ 3 - σ W.c₆ ^ 2) / 1728 := by
    rw [eq_div_iff (by norm_num), mul_comm]
    simpa only [map_mul, map_sub, map_pow, map_ofNat] using congrArg σ W.c_relation
  refine ⟨τ, e, ?_, he, hr, fun k v fatou_component => ?_⟩
  · rw [j_invariant_formula_valuation_height_bounds_5_2 j_invariant_six_properties_conjunction.2.2.2.1 Λ τ rfl, hg₂, hg₃, WeierstrassCurve.map_c₄,
      WeierstrassCurve.map_c₆, map_div₀, map_pow, hd]
    ring
  · obtain ⟨h₀, h₁, h₂⟩ := modular_function_formulas p Λ τ rfl v
    have hP : Λ.weierstrassP (scaled_lattice_point p Λ v) = (e v).xRep 0 + σ W.b₂ / 12 := by
      rw [hx v fatou_component, WeierstrassCurve.map_b₂]
      ring
    fin_cases k
    · change scaled_weierstrass_triple 0 p v τ = modular_function_k_component 0 _ _ _ _
      rw [h₀, hP, hg₂, hg₃]
      simp only [modular_function_k_component, WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆]
      ring
    · change scaled_weierstrass_triple 1 p v τ = modular_function_k_component 1 _ _ _ _
      rw [h₁, hP, hg₂, hg₃]
      simp only [modular_function_k_component, WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆]
      ring
    · change scaled_weierstrass_triple 2 p v τ = modular_function_k_component 2 _ _ _ _
      rw [h₂, hP, hg₂, hg₃]
      simp only [modular_function_k_component, WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆]
      ring

end valuation_height_bounds_4.entropy_structure
