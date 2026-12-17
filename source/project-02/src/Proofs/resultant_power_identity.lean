import Proofs.fiber_discriminant_polynomial

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.discriminant_fiber_algebra
open integral_covering_and_lifting

theorem resultant_power_identity {R : Type} [CommRing R] {k : ℕ} {S : Subalgebra R R⸨X⸩} {φ : R⸨X⸩} {h : Fin k → R⸨X⸩}
    {χ : R[X]} (hk : 0 < k) (hh : ∀ a, h a ∈ S)
    (hχ : ∀ y ∈ S, ∃ q : Fin k → R[X], aeval φ χ * y = ∑ a, aeval φ (q a) * h a) :
    ∃ G : R[X], ∀ (ρ : R →+* ℂ) (A : Subalgebra ℂ ℂ⸨X⸩) (φ' : A) (h' : Fin k → A), φ'.1 = φ.map ρ →
      (∀ a, (h' a).1 = (h a).map ρ) → ∀ T, (adjoin_element_of_sequence φ' T).ncard = k → vandermonde_moment_matrix φ' h' T ≠ 0 →
        (G.map ρ).eval T = (χ.map ρ).eval T ^ k * vandermonde_moment_matrix φ' h' T := by
  choose q hq using hχ
  let N : Fin k → Fin k → Matrix (Fin k) (Fin k) R[X] := fun a a' =>
    Matrix.of fun l => q _ (S.mul_mem (S.mul_mem (hh a) (hh a')) (hh l))
  refine ⟨(Matrix.of fun a a' => (N a a').trace).det, fun ρ A φ' h' hφ hh' T hT hg => ?_⟩
  have key : ∀ a a', ((N a a').trace.map ρ).eval T =
      (χ.map ρ).eval T * ∑ᶠ x ∈ adjoin_element_of_sequence φ' T, x (h' a) * x (h' a') := fun a a' => by
    have hN : ∀ l, aeval φ' (χ.map ρ) * (h' a * h' a') * h' l =
        ∑ l', aeval φ' (((N a a').map (Polynomial.map ρ)) l l') * h' l' := fun l => Subtype.ext <| by
      have e := congrArg (map_data ρ) (hq _ (S.mul_mem (S.mul_mem (hh a) (hh a')) (hh l)))
      simp only [map_mul, map_sum, hahn_series_map_ring_hom_aeval] at e
      simp only [Subalgebra.coe_mul, AddSubmonoidClass.coe_finsetSum, aeval_coe_eq, hφ, hh', ← hahn_series_map_ring_hom_apply_hahn_series_integralize]
      rw [mul_assoc]
      exact e
    have e := trace_eval_sum_eq_matrix_trace hk hT hg hN
    rw [mul_finsum_mem, show (N a a').trace.map ρ = ((N a a').map (Polynomial.map ρ)).trace from
      Polynomial.map_sum ρ _ _, ← e]
    refine finsum_mem_congr rfl fun x hx => ?_
    rw [map_mul, map_mul, alg_hom_aeval_eval_discriminant_fiber_algebra, show x φ' = T from hx]
  have e : (Matrix.of fun a a' => (N a a').trace).map ((evalRingHom T).comp (mapRingHom ρ)) =
      (χ.map ρ).eval T • Matrix.of fun a a' => ∑ᶠ x ∈ adjoin_element_of_sequence φ' T, x (h' a) * x (h' a') :=
    Matrix.ext fun a a' => key a a'
  have e' := ((evalRingHom T).comp (mapRingHom ρ)).map_det (Matrix.of fun a a' => (N a a').trace)
  rw [RingHom.mapMatrix_apply, e, Matrix.det_smul, Fintype.card_fin] at e'
  exact e'

end bounded_height_framework.height_bound_conjectures_2.discriminant_fiber_algebra
