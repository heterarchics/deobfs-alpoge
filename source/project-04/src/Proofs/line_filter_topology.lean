import Proofs.slice_polynomial_eval

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate
open main_multivariable_approximation (complex_vector_main_multivariable_approximation squared_norm_sum_main_multivariable_approximation)

namespace delta_transform_and_line_filter

theorem frequently_line_meets_open_set (n : ℕ) (O : Set (complex_vector_main_multivariable_approximation (n + 1))) (hO : IsOpen O) (kernel_nonzero : O.Nonempty) :
    ∃ᶠ L in random_matrix_product_filter n, ∃ s : ℂ, L.1 + s • L.2 ∈ O := by
  induction n with
  | zero =>
    obtain ⟨ξ, hξ⟩ := kernel_nonzero
    refine frequently_pure.2 ⟨ξ 0, ?_⟩
    convert hξ using 1
    funext j
    simp [Fin.fin_one_eq_zero j]
  | succ n ih =>
    obtain ⟨ξ, hξ⟩ := kernel_nonzero
    have hA : IsOpen {a : complex_vector_main_multivariable_approximation (n + 2) | unit_graph_submodule a (Fin.tail ξ) ∈ O} :=
      hO.preimage (cons_polynomial_eval_differentiable_second _).continuous
    have hpos : volume {a : complex_vector_main_multivariable_approximation (n + 2) | unit_graph_submodule a (Fin.tail ξ) ∈ O} ≠ 0 :=
      (hA.measure_pos _ ⟨Pi.single 0 (ξ 0), by rwa [mem_ofPred_eq, cons_polynomial_eval_single_zero_recovers]⟩).ne'
    intro h
    simp only [random_matrix_product_filter, eventually_bind, eventually_map] at h
    obtain ⟨a, ha, h⟩ := ((frequently_ae_mem_iff.2 hpos).and_eventually h).exists
    refine ih (unit_graph_submodule a ⁻¹' O) (hO.preimage (cons_polynomial_eval_differentiable_first a).continuous) ⟨_, ha⟩ (h.mono ?_)
    rintro L hL ⟨s, hs⟩
    rw [mem_preimage, cons_polynomial_eval_additive_second] at hs
    exact hL ⟨s, hs⟩

theorem line_filter_nebot (n : ℕ) : (random_matrix_product_filter n).NeBot :=
  frequently_true_iff_neBot _ |>.1 ((frequently_line_meets_open_set n univ isOpen_univ univ_nonempty).mono fun _ _ => trivial)

theorem eventually_line_last_coord_normalized (n : ℕ) : ∀ᶠ L in random_matrix_product_filter n, L.1 (Fin.last n) = 0 ∧ L.2 (Fin.last n) = 1 := by
  induction n with
  | zero => exact eventually_pure.2 ⟨rfl, rfl⟩
  | succ n ih =>
    simp only [random_matrix_product_filter, eventually_bind, eventually_map]
    refine Eventually.of_forall fun a => ih.mono fun L hL => ?_
    simpa only [← Fin.succ_last, Fin.cons_succ] using hL

end delta_transform_and_line_filter

end bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate
