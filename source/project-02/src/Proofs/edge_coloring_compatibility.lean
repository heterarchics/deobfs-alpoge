import Proofs.composite_algebraic_frame

namespace bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.valid_partition_main_estimates_and_descent
open _root_.bounded_height_framework.height_bound_conjectures_2.Order group_cocycle_and_valuation_axioms root_continuation_monodromy Filter Topology
open cocycle_weight_difference (reduced_hypotheses_structure)

variable {k d n : ℕ}

private lemma edge_coloring_reduction (hG : reduced_hypotheses_structure) {V : Type} [DecidableEq V] [Fintype V]
    {j : Fin (d + 2) ↪o Fin (d + n + 2)} {ε : Fin (d + 2) → Sym2 V} {ε' : Fin (d + n + 2) → Sym2 V}
    (hε : derivation_extension_property_derivation_valuation_extension j ε ε') (h : transitivity_property ε') : transitivity_property ε := by
  obtain ⟨π, σ, -, -, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat, frame_derivative_formula⟩ := hG.erase d (d + n) V j ε ε' hε
  intro v w
  obtain ⟨m, hm⟩ := h v w
  refine ⟨m, ?_⟩
  have hu : π (involution_of_finset .univ) = involution_of_finset .univ := by
    rw [nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat]
    congr 1
    ext i
    simp
  rw [← hm, ← ((frame_derivative_formula v).1 (involution_of_finset .univ ^ m)).1, map_pow, hu]

theorem composite_properties_implies_column_compatibility : cond_a_f_g_l_implies_p := by
  intro hC hG hE hN k d n Q u L a β v hu h_k_g_snd hcusp
  obtain ⟨O, hO, hOu⟩ := hN k d n Q (u 0) L a β h_k_g_snd
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ᶠ s in 𝓝 (0 : ℂ), u s ∈ O := hu.eventually hO
  by_cases hpc : integral_data.separation_condition_fiber_polynomial_separation (fun s => (u s).1)
  ·
    have hi : ∃ i, (u 0).1.is_normalized_x ((u 0).2 i).1 := by
      by_contra kernel_nonzero
      push Not at kernel_nonzero
      exact hcusp ⟨hpc, kernel_nonzero⟩
    obtain ⟨i, hi⟩ := hi
    filter_upwards [homogeneous_form_eval_diophantine_approximation_main_2] with s hs w col hw hcol
    by_contra hoff
    push Not at hoff
    have h_generic := hG.column_monotonicity d (d + n) (Fin k) (Q.j w) (Q.ε w.def_X) (Q.ε' w) (Q.extend w) col v
      (edge_coloring_reduction hG (Q.extend w) ((hE k d n Q).2 w).1) (((hE k d n Q).2 w).2.1 v).1 hcol.1
      (fun l t => hoff l t)
    have hm : Q.m w i ∉ Set.range (Q.j w) := (Q.cover w (Q.m w i)).2 ⟨i, rfl⟩
    obtain ⟨x, hx⟩ := h_generic.2 (Q.m w i) hm
    obtain ⟨-, hβ, hnorm⟩ := (hOu w (hw ▸ hs)).2 col hcol
    exact hx ((hnorm _ (hcol.2 _).1).1 (hβ i ▸ hi) x)
  ·
    have h_swap_eq_sum := hC.h_filtration_member k d Q.tomain_prop_structure (fun s => (u s).1) L a β v
      (continuous_fst.continuousAt.comp hu) h_k_g_snd.1 hpc
    filter_upwards [homogeneous_form_eval_diophantine_approximation_main_2, h_swap_eq_sum] with s hs h_twisted w col hw hcol
    by_contra hoff
    push Not at hoff
    have h_generic := hG.column_monotonicity d (d + n) (Fin k) (Q.j w) (Q.ε w.def_X) (Q.ε' w) (Q.extend w) col v
      (edge_coloring_reduction hG (Q.extend w) ((hE k d n Q).2 w).1) (((hE k d n Q).2 w).2.1 v).1 hcol.1
      (fun l t => hoff l t)
    obtain ⟨l, t, hlt⟩ := h_twisted w.def_X (col ∘ Q.j w) (by rw [← hw]; rfl) ((hOu w (hw ▸ hs)).2 col hcol).1
    exact h_generic.1 l t hlt

end bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.valid_partition_main_estimates_and_descent
