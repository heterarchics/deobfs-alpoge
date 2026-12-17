module
public import Mathlib

@[expose] public section

noncomputable section

namespace bounded_height_framework.ring_localization_derivation

theorem nonvanishing_set_is_connected {N : Type*} [Fintype N] {δ : MvPolynomial N ℂ} (hδ : δ ≠ 0) :
    IsConnected {w : N → ℂ | MvPolynomial.eval w δ ≠ 0} := by
  classical
  have kernel_nonzero : {w : N → ℂ | MvPolynomial.eval w δ ≠ 0}.Nonempty := by
    by_contra h
    apply hδ
    apply MvPolynomial.funext
    intro x
    simp only [Set.not_nonempty_iff_eq_empty, Set.eq_empty_iff_forall_notMem, Set.mem_ofPred_eq,
      not_not] at h
    simp [h x]
  refine IsPathConnected.isConnected (isPathConnected_iff.2 ⟨kernel_nonzero, fun u hu v boolean_component_weight => ?_⟩)
  set L : ℂ → N → ℂ := fun s => u + s • (v - u) with hL
  set g : N → Polynomial ℂ := fun i => Polynomial.C (u i) + Polynomial.X * Polynomial.C (v i - u i)
  set q : Polynomial ℂ := MvPolynomial.aeval g δ
  have hq : ∀ s : ℂ, q.eval s = MvPolynomial.eval (L s) δ := by
    intro s
    have h : (Polynomial.evalRingHom s).comp (MvPolynomial.aeval g).toRingHom =
        MvPolynomial.eval (L s) := by
      apply MvPolynomial.ringHom_ext
      · intro r
        simp
      · intro i
        simp [g, L]
    exact DFunLike.congr_fun h δ
  have zero_character_bounded_denominator : q ≠ 0 := by
    intro h0
    apply hu
    have := hq 0
    simpa [h0, L] using this.symm
  have one_point_weighted_sum_probabilistic_independence_bounds : ({s : ℂ | q.IsRoot s}).Countable := (Polynomial.finite_setOfPred_isRoot zero_character_bounded_denominator).countable
  have hrank : 1 < Module.rank ℝ ℂ := by simp [Complex.rank_real_complex]
  have hpc := one_point_weighted_sum_probabilistic_independence_bounds.isPathConnected_compl_of_one_lt_rank hrank
  have h0 : (0 : ℂ) ∈ {s : ℂ | q.IsRoot s}ᶜ := by
    simpa [Polynomial.IsRoot, hq, L] using hu
  have h1 : (1 : ℂ) ∈ {s : ℂ | q.IsRoot s}ᶜ := by
    simpa [Polynomial.IsRoot, hq, L] using boolean_component_weight
  have left_kernel_of_one_minus_eps := (hpc.joinedIn 0 h0 1 h1).map (f := L) (by fun_prop)
  have l_pos : L 0 = u := by simp [L]
  have complexification_tensor_lift_2 : L 1 = v := by simp [L]
  rw [l_pos, complexification_tensor_lift_2] at left_kernel_of_one_minus_eps
  refine left_kernel_of_one_minus_eps.mono ?_
  rintro _ ⟨s, hs, rfl⟩
  simpa [Polynomial.IsRoot, hq] using hs

end bounded_height_framework.ring_localization_derivation
