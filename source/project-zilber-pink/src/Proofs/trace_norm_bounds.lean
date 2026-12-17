import Proofs.analytic_lie_extension

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra
open Matrix Complex matrix_quadratic_form_bounds Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial

namespace N
theorem dimension_inequality_submodule (G : composite_prop_bundle) (l : symplectic_orbit_axioms_bundle) {M : ℕ} {𝔲 : Sub r} (D : cell_lifting_data g r M 𝔲) {𝔨 : Lie (g + r)} {p p' : triplet_structure (g + r)}
    (h : compatible_tau_lie 𝔨 p) (hp' : p' ∈ extended_siegel_domain g r) (h1 : shifted_set 𝔨 p ⊆ D.closure_transfer_across_spans p') (h2 : product_height (combined_lie_algebra 𝔲 p') p' = product_height (combined_lie_algebra 𝔲 p) p) :
    idempotent_trace_decomposition 𝔨 p ≤ idempotent_trace_decomposition (combined_lie_algebra 𝔲 p) p := by
  have : Countable (matrix_over (g + r) ℤ) := inferInstanceAs (Countable (_ → _ → ℤ))
  have m := fun T hT => (((l.orbit_stabilizer_axioms_2 g r).2.2 T hT).2.2.2.2.2 𝔲 D.symm).1
  have t := fun γ : star_preserves_lie_bracket g r M => ((approx_trace_zero G l (bounded_element_satisfies_condition l γ.2) (subalgebra_action_compatibility G l (bounded_element_satisfies_condition l γ.2) 𝔲 hp')).2.2 p' hp').2
  obtain ⟨U, Φ, Ξ, ⟨⟨a1, a2, a3, -, a_le_t_minus_invR_times_J_with_Q⟩, ackermann_bound_by_A, -, -, -, -⟩⟩ := l.chart_existence g r 𝔨 p h
  obtain ⟨_, ⟨γ, rfl⟩, bound_iterated⟩ := l.analytic_range_containment_2 g r _ U Φ (Set.range fun γ : star_preserves_lie_bracket g r M => shifted_set (combined_lie_algebra 𝔲 (multiplicative_action_instance γ.1.1 p')) (multiplicative_action_instance γ.1.1 p')) a1
    (a2.isConnected ⟨0, a3⟩) ackermann_bound_by_A (Set.countable_range _) (Set.forall_mem_range.2 fun γ => ⟨_, _, ((t γ).1 (m _ hp')).top_divides_y0 l, rfl⟩)
    (a_le_t_minus_invR_times_J_with_Q.le.trans fun _ a => a.1) ⟨0, a3, eventually_of_mem (a1.mem_nhds a3) fun w hw =>
      (h1 (a_le_t_minus_invR_times_J_with_Q.le ⟨w, hw, rfl⟩)).elim fun γ ⟨a, T, b, c⟩ => ⟨_, ⟨⟨γ, a⟩, rfl⟩, (t ⟨γ, a⟩).2.1.le ⟨T, b, c.symm⟩⟩⟩
  rw [a_le_t_minus_invR_times_J_with_Q] at bound_iterated
  have k_leq_R_bound := (t γ).1 (m _ hp')
  have card_le_two_pow_T := k_leq_R_bound.kernel_membership_iff_stability.1 (bound_iterated (y_in _ h.1))
  have block_matrix_assembly := ((l.orbit_topology g r _ _ (card_le_two_pow_T.top_divides_y0 l)).2.2.2.1 _ ((m _ h.1).top_divides_y0 l)).2.2.2.1.2 (((k_leq_R_bound.rank_formula_two_times_dim l card_le_two_pow_T).trans
    ((t γ).2.2.trans h2)).trans_le (lie_ideal_monotone (le_inf (sup_le (card_le_two_pow_T.point_stabilizer_le_submodule l) le_sup_right) le_rfl) p))
  exact (Submodule.eq_of_le_of_finrank_le (centralizer_monotone inf_le_left p) (weight_meet_inequality l h ((m _ h.1).top_divides_y0 l)
    (bound_iterated.trans ((k_leq_R_bound.equivalence_of_members card_le_two_pow_T).ge.trans block_matrix_assembly)))).ge.trans (centralizer_monotone inf_le_right p)

theorem constant_on_unit_ball {n : ℕ} {T : ℂ → triplet_structure n} (h : smooth_decay_condition (matrix_eq_entrywise T)) {s : triplet_structure n}
    (h1 : ∀ t ∈ ball (0 : ℂ) 1, ∃ γ : multiplicative_submultiplicative n, multiplicative_action_instance γ.1 s = T t) : ∀ t ∈ ball (0 : ℂ) 1, T t = T 0 := fun t ht =>
  have : Countable (matrix_over n ℤ) := inferInstanceAs (Countable (_ → _ → ℤ))
  Matrix.ext fun i j => (Set.countable_range fun γ : multiplicative_submultiplicative n => multiplicative_action_instance γ.1 s i j).isTotallyDisconnected _
    (Set.image_subset_iff.2 fun t ht => (h1 t ht).imp fun _ e => congrFun (congrFun e i) j)
    ((convex_ball _ _).isPreconnected.image _ (h (i, j)).continuousOn) ⟨t, ht, rfl⟩ ⟨0, mem_ball_self one_pos, rfl⟩

theorem trace_sum_identity {n : ℕ} (L : matrix_over n ℤ) (Δ : triplet_structure n) :
    ∑ j : grid_pair n, (L (.inr j.2) (.inl j.1) : ℂ) * eval_grid_pair Δ j = (toC (omega_is_good L) * fromBlocks 0 Δ 0 0).trace := by
  rw [Fintype.sum_prod_type_right]
  simp [Matrix.trace, Matrix.mul_apply, toC, omega_is_good, eval_grid_pair]
theorem iterate_subset_prev {n : ℕ} {L : matrix_over n ℤ} {Y : matrix_over n ℂ} {a b : ℝ} (h : ∀ i j, |(L i j : ℝ)| ≤ a) (h' : ∀ i j, ‖Y i j‖ ≤ b) :
    ‖(toC (omega_is_good L) * Y).trace‖ ≤ (n + n) * ((n + n) * (a * b)) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  refine le_of_le_of_eq (norm_sum_le_of_le _ fun i _ => norm_sum_le_of_le _ (n := fun _ => a * b) fun j _ => ?_) (by simp)
  rw [norm_mul]
  exact mul_le_mul (by simpa [toC, omega_is_good] using h i j) (h' j i) (norm_nonneg _) ((abs_nonneg _).trans (h i j))

end N
end theta_series_lie_algebra
