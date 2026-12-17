import Proofs.hahn_series_algebra

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.discriminant_fiber_algebra
open integral_covering_and_lifting

theorem torsion_bound_galois_module (hL : padic_integrality) {g k : ℕ} {R : Type} [CommRing R] {C : step_function_structure_matrix_step_filtration_foundations R g} {φ : R⸨X⸩} (hC : C.good_hypotheses)
    (hk : 0 < k) (hφ : φ ∈ C.ring) (hm : leading_term_at_k k φ) : ∃ (χ : R[X]) (I : (Fin k → R⸨X⸩) → R[X]), χ.Monic ∧
    ∀ (ρ : R →+* ℂ) (φ' : (C.map ρ).ring) (b e : Fin k → (C.map ρ).ring) (M : Matrix (Fin k) (Fin k) ℂ[X]),
      φ'.1 = φ.map ρ → dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3 φ' b → (∀ a, (e a).1 = (C.map ρ).f (2 * g + a)) →
      (∀ a, e a = ∑ a', aeval φ' (M a a') * b a') → ∃ c ≠ (0 : ℂ), M.det = Polynomial.C c * χ.map ρ ∧
        ∀ (h : Fin k → R⸨X⸩) (h' : Fin k → (C.map ρ).ring) (N : Matrix (Fin k) (Fin k) ℂ[X]), (∀ a, h a ∈ C.ring) →
          (∀ a, (h' a).1 = (h a).map ρ) → (∀ a, h' a = ∑ a', aeval φ' (N a a') * b a') →
            N.det = Polynomial.C c * (I h).map ρ := by
  obtain ⟨χ, hχ, hq, hM⟩ := hL g k R C φ hC hk hφ hm
  choose! q hq using hq
  refine ⟨χ, fun h => (Matrix.of fun a => q (h a)).det /ₘ χ ^ (k - 1), hχ, fun ρ φ' b e M hφ' hb he h_orth_nilp => ?_⟩
  obtain ⟨-, c, hc, det_bound_divisibility⟩ := hM ρ φ' b M hφ' hb fun a => by
    rw [← he a, h_orth_nilp a, AddSubmonoidClass.coe_finsetSum]
    simp only [Subalgebra.coe_mul, aeval_coe_eq]
  refine ⟨c, hc, det_bound_divisibility, fun h h' N hh hh' hN => ?_⟩
  set Q : Matrix (Fin k) (Fin k) ℂ[X] := (Matrix.of fun a => q (h a)).map (mapRingHom ρ) with hQ
  have h1 : ∀ a, aeval φ' (χ.map ρ) * h' a = ∑ a', aeval φ' (Q a a') * e a' := fun a => Subtype.ext <| by
    have := congrArg (map_data ρ) (hq (h a) (hh a))
    simp only [map_mul, map_sum, hahn_series_map_ring_hom_aeval] at this
    rw [AddSubmonoidClass.coe_finsetSum]
    simp only [Subalgebra.coe_mul, aeval_coe_eq, hφ', hh', he]
    exact this
  have h2 : χ.map ρ • N = Q * M := by
    ext1 a a'
    refine congrFun ((hb (aeval φ' (χ.map ρ) * h' a)).unique (y₁ := (χ.map ρ • N) a) (y₂ := (Q * M) a) ?_ ?_) a'
    · simp only [hN a, Finset.mul_sum, Matrix.smul_apply, smul_eq_mul, map_mul, mul_assoc]
    · simp only [h1 a, h_orth_nilp, Finset.mul_sum, Matrix.mul_apply, map_sum, map_mul, Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm
  have h3 : Q.det = (χ.map ρ) ^ (k - 1) * (Polynomial.C c⁻¹ * N.det) := by
    have h4 := congrArg Matrix.det h2
    rw [Matrix.det_smul, Matrix.det_mul, det_bound_divisibility, Fintype.card_fin, ← pow_sub_one_mul hk.ne'] at h4
    refine mul_left_cancel₀ (mul_ne_zero (C_ne_zero.2 hc) (hχ.map ρ).ne_zero) ?_
    have h5 : Polynomial.C c * Polynomial.C c⁻¹ = 1 := by rw [← C_mul, mul_inv_cancel₀ hc, C_1]
    linear_combination -h4 - χ.map ρ * χ.map ρ ^ (k - 1) * N.det * h5
  rw [map_divByMonic ρ (hχ.pow _), Polynomial.map_pow, ← coe_mapRingHom, RingHom.map_det, RingHom.mapMatrix_apply, ← hQ,
    h3, coe_mapRingHom, mul_divByMonic_cancel_left _ ((hχ.map ρ).pow _), ← mul_assoc, ← C_mul, mul_inv_cancel₀ hc, C_1,
    one_mul]

end bounded_height_framework.height_bound_conjectures_2.discriminant_fiber_algebra
