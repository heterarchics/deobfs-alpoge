module

public import Proofs.frobenius_det_vanishing

@[expose] public section

namespace bounded_height_framework.gaussian_theta_transformations.descent_data_frobenius_lifting

theorem rank_bound_determinant_vanishing_placeholder : rank_bound_implies_det_vanishing := by
  intro g n n' r ι B S R K J L _ _ _ _ _ _ _ 𝒟 μ hrank z γ
  have one_mem : (1 : K) ∈ 𝒟.degree_submodule n := fun c => by
    simpa using pow_mem (𝒟.in_O c) n
  have not_indep_x : ¬LinearIndependent R (fun k => Option.elim k ⟨1, one_mem⟩ z) := fun h => by
    have := h.cardinal_le_rank.trans hrank
    simp at this
  obtain ⟨c, hc, k, hk⟩ := Fintype.not_linearIndependent_iff.mp not_indep_x
  have moller_column_decomposition : 𝒟.derivation_map_descent_data_morphisms_pole_submodules ⟨1, one_mem⟩ = 0 := by
    ext a
    simp [geometric_setup_linear_recurrence_and_polynomial_bounds.derivation_map_descent_data_morphisms_pole_submodules]
  have hsum : ∑ j, c (some j) • 𝒟.derivation_map_descent_data_morphisms_pole_submodules (z j) = 0 := by
    have := congrArg 𝒟.derivation_map_descent_data_morphisms_pole_submodules hc
    simp only [Fintype.sum_option, Option.elim, map_add, map_smul, map_sum, moller_column_decomposition, smul_zero,
      zero_add, map_zero] at this
    exact this
  have kernel_nonzero : (fun j => c (some j)) ≠ 0 := by
    intro h0
    have k_nonneg : ∀ j, c (some j) = 0 := fun j => congrFun h0 j
    have hnone : c none = 0 := by
      apply 𝒟.injective
      have := congrArg Subtype.val hc
      simpa [Fintype.sum_option, k_nonneg, Algebra.smul_def] using this
    rcases k with _ | j
    · exact hk hnone
    · exact hk (k_nonneg j)
  refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨_, kernel_nonzero, ?_⟩
  ext i
  simpa [Matrix.mulVec, dotProduct, mul_comm, map_sum] using congrArg (μ.form (γ i)) hsum

end bounded_height_framework.gaussian_theta_transformations.descent_data_frobenius_lifting
