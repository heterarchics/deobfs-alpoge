import Proofs.block_decompose_clm
set_option autoImplicit false

noncomputable section
open Filter Topology Complex
open Matrix hiding vec
open scoped ContDiff ComplexOrder
namespace ideal_saturation_main_theorems.spectral_sl2_analytic
open product_manifold_block_decomposition in
theorem theorem_spectral_sl2_analytic : extended_hypotheses_spectral_sl2_analytic_3 → product_cover_compatibility := fun _ n r X Y π hp => by
  have pair_chartAt : ∀ y, is_pi_partial_homeomorph π (fun i => chartAt (E n) (π y i)) (chartAt (E (r * n)) y) := hp.pair_chartAt
  refine ⟨fun c => ⟨⟨_, mk_pi_is_pi π c⟩, fun c' h hc => ⟨c_prime_is_valid pair_chartAt h hc, fun y hy w => ?_⟩⟩,
    fun ν => ⟨fun y => main_existence_theorem_homogeneous_approximation_4 fun i => ν (π y i), fun c c' W y h hl => ?_, fun a ha y w => ?_⟩⟩
  · rw [(c_prime_projection_decomposition pair_chartAt h hc hy).1, (c_prime_projection_decomposition pair_chartAt h hc hy).2]
    exact ⟨rfl, rfl⟩
  · replace h : is_pi_partial_homeomorph π c c' := h
    have hc := fun i => (hl i).1
    have hy := h.mem_2.2 fun i => (hl i).2.1
    refine ⟨c_prime_is_valid pair_chartAt h hc, hy, (h.ev hy fun i => (hl i).2.2).mono ?_⟩
    rintro _ ⟨x, hx, rfl, q⟩
    have e : pullback_endomorphism (fun y => main_existence_theorem_homogeneous_approximation_4 fun i => ν (π y i)) c' (c' x) = main_existence_theorem_homogeneous_approximation_4 fun i => pullback_endomorphism ν (c i) (c i (π x i)) := by
      unfold pullback_endomorphism
      rw [(c_prime_projection_decomposition pair_chartAt h hc hx).1, (c_prime_projection_decomposition pair_chartAt h hc hx).2, c'.left_inv hx, block_diagonal_clm_comp, block_diagonal_clm_comp]
      exact congrArg main_existence_theorem_homogeneous_approximation_4 (funext fun i => by rw [(c i).left_inv (h.mem_2.1 hx i)])
    rw [e]
    simp only [← h.at hx] at q ⊢
    refine ⟨block_map_cont_diff fun i => (q i).1, ?_⟩
    have f := (block_map_has_fderiv (𝕜 := ℝ) fun i => (q i).1.differentiableAt (by simp)).fderiv
    refine Eq.trans ?_ (congrArg P_monotone_decreasing f).symm
    rw [block_diagonal_clm_restriction, block_diagonal_clm_restriction, funext fun i => (q i).2]
  · rw [hp.g, hp.g, block_diagonal_clm_restriction, block_diagonal_clm_apply, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by rw [block_decompose_left_inverse]; exact ha _ _
end ideal_saturation_main_theorems.spectral_sl2_analytic
