import Proofs.canonical_commutation_relations
set_option autoImplicit false

noncomputable section
open Filter Topology
open scoped InnerProductSpace
namespace derivation_frame_existence.spectral_sl2_analytic
namespace lie_adjoint_and_bilinear_forms
variable {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S] (h : cone_polynomial_data S)

theorem h_is_idempotent (u : S) : h.H (h.H u) = h.H u := by
  have e : h.H * (h.H + (h.D * h.D' + h.D' * h.D) * h.G) = h.H * 1 := by rw [h.split]
  rw [mul_add, ← mul_assoc, mul_add, ← mul_assoc, ← mul_assoc, h.HD, h.h_d_prime_zero, zero_mul, zero_mul, add_zero, zero_mul, add_zero, mul_one] at e
  exact LinearMap.congr_fun e u

theorem le (u : S) : ‖h.H u‖ ≤ ‖u‖ := by
  have a := norm_inner_le_norm (𝕜 := ℂ) u (h.H (h.H u))
  rw [← h.weight_split_5, ← inner_self_re_eq_norm, inner_self_eq_norm_mul_norm, h_is_idempotent] at a
  rcases (norm_nonneg (h.H u)).eq_or_lt with z | z
  · rw [← z]; exact norm_nonneg u
  · exact le_of_mul_le_mul_right a z
end lie_adjoint_and_bilinear_forms

theorem iteration_term_properties_implies_perturbation_solvability : witt_vector_bounded_forms → perturbation_solvability := by
  intro pointwise_eq_of_set_family S _ _ h h₁ P P' x x' A A' δ N
  have := h₁.fin
  refine ⟨?_, fun u u1 u0 => ?_⟩
  · have ex : ∀ β, ∃ w ∈ (LinearMap.range h₁.H : Set S), eight_fold_decomposition h h₁ A (h.H β) w := fun β =>
      cauchySeq_tendsto_of_isComplete (LinearMap.range h₁.H).complete_of_finiteDimensional (fun n => ⟨_, rfl⟩)
        (cauchySeq_of_le_geometric δ ‖h.H β‖ (by linarith [N.small]) fun n => by
          have b := ((pointwise_eq_of_set_family S h h₁ P P' x x' A A' δ N _ (lie_adjoint_and_bilinear_forms.h_is_idempotent h β)).1 n).2.2.2
          rw [dist_comm, dist_eq_norm, ← map_sub, Finset.sum_range_succ, add_sub_cancel_left, mul_comm]
          refine (lie_adjoint_and_bilinear_forms.le h₁ _).trans (le_trans ?_ b)
          rw [inv_fun_decode, add_assoc]
          exact le_add_of_nonneg_right (by positivity))
    choose w period_matrix_col0 period_matrix_col1 using ex
    refine ⟨linearMapOfTendsto (l := atTop) w (fun n => h₁.H ∘ₗ (∑ k ∈ Finset.range n, h.term A k) ∘ₗ h.H) (tendsto_pi_nhds.2 fun β => ?_), fun β hβ => ⟨?_, ?_⟩⟩
    · simp only [LinearMap.comp_apply, LinearMap.sum_apply]
      exact period_matrix_col1 β
    · have := period_matrix_col1 β
      rwa [hβ] at this
    · obtain ⟨v, ratio_le_sum_cross⟩ := period_matrix_col0 β
      show h₁.H (w β) = w β
      rw [← ratio_le_sum_cross, lie_adjoint_and_bilinear_forms.h_is_idempotent]
  have d : h.D u + A u = 0 := by
    have := LinearMap.congr_fun h₁.d_h_eq_zero u
    rwa [Module.End.mul_apply, u1, N.divided_power_deriv_eq_coeff_mul] at this
  have d' : h.D' u + A' u = 0 := by
    have := LinearMap.congr_fun h₁.h_d_prime_h_eq_zero u
    rwa [Module.End.mul_apply, u1, N.perturbation_eq] at this
  have g := h.distance_p1X_2L u
  have b := N.bound u
  have b' := N.bound' u
  rw [u0, sub_zero] at g
  rw [eq_neg_of_add_eq_zero_right d, norm_neg] at b
  rw [eq_neg_of_add_eq_zero_right d', norm_neg] at b'
  have p : 0 ≤ inv_fun_decode h.D h.D' u := by rw [inv_fun_decode]; positivity
  have q := mul_le_mul_of_nonneg_right N.small p
  rw [inv_fun_decode] at *
  exact norm_le_zero_iff.1 (by linarith [norm_nonneg (h.D u), norm_nonneg (h.D' u)])
end derivation_frame_existence.spectral_sl2_analytic
