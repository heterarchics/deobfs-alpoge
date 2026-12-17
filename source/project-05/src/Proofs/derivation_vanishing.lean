module
public import Proofs.mv_poly_ideal_decomposition

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main
open MvPolynomial bounded_height_framework.effective_nullstellensatz_projective

theorem combined_hypothesis_implies_vanishing : formal_derivative_evaluation := by
  intro hC _ S hΛ K _ _ o ζ hgen ι ρ₁ _ h_ih_result_5 L _ _ x y b hxy hxb hyb c hc
  let Ω := AlgebraicClosure L
  let h_ring_hom_2 : S.E →ₐ[S.k] Ω := IsAlgClosed.lift
  letI : Algebra S.E Ω := h_ring_hom_2.toRingHom.toAlgebra
  haveI : IsScalarTower S.k S.E Ω := IsScalarTower.of_algebraMap_eq fun c => (h_ring_hom_2.commutes c).symm
  have hm : ∀ (u : Fin (S.r + 1) → L) (p : MvPolynomial (Fin (S.r + 1)) S.k),
      aeval (fun m => algebraMap L Ω (u m)) p = algebraMap L Ω (aeval u p) := fun u p =>
    tensor_product_transcendence_degree.aeval_alg_hom_commute (IsScalarTower.toAlgHom S.k L Ω) u p
  have hxy' : trivial_square_zero_spec ρ₁ (fun m => algebraMap L Ω (x m)) (fun m => algebraMap L Ω (y m)) := by
    refine ⟨fun h => hxy.1 (funext fun m => (algebraMap L Ω).injective (by simpa using congrFun h m)),
      fun i => ⟨by rw [hm, (hxy.2 i).1, map_zero], ?_⟩⟩
    simp only [hm, ← map_mul, ← map_sum, (hxy.2 i).2, map_zero]
  have key := formal_derivative_evaluation.derivation_sum_vanishing S hC hgen h_ih_result_5 (hΛ b) c hc hxy'
    (by simp [hxb]) (by simp [hyb])
  apply (algebraMap L Ω).injective
  rw [map_zero, ← key, map_sum]
  simp only [map_mul, hm]

end valuation_height_bounds_4.derivation_height_main
