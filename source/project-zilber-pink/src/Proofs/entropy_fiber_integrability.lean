module

public import Proofs.path_support_pairing_algebra
import Proofs.nonempty_solution_fiber
import Proofs.matrix_transform_equiv
import Proofs.exponential_integral_convergence

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber
open MeasureTheory
variable {r : finite_generation_bound (path_x Nat_index_type) (path_x Nat_index_type)} {σ κ : Type} [Fintype σ] [DecidableEq σ] [Fintype κ]

theorem integrability_and_integral_formula_indexed_norm_entropy_fiber_3 (h : compatible_relation r) {ρ : relation_data_indexed_norm_entropy_fiber r} (m : step_readability_data ρ) {I : Finset Nat_index_type}
    (A : indexed_extension_data r I) (s : zeta_measure_structure Nat_index_type σ κ) (hs : s.is_basis_x (is_valid_indexed_element I)) {a : ℝ} (ha : 0 < a) :
    IntegrableOn
      (fun β => Real.exp (a * β) * finite_strict_complete_distance.theta_log_map (weighted_sup_of_submodules s.v fun i => (m.F (s.x i)).step (β - s.β i)))
      Set.univ ∧
    norm_eval_with_scaling r s a = ∫ β, a * Real.exp (a * β) *
      finite_strict_complete_distance.theta_log_map (weighted_sup_of_submodules s.v fun i => (m.F (s.x i)).step (β - s.β i)) := by
  obtain ⟨ρ'⟩ := matrix_norm_structure_indexed_norm_entropy_fiber.nonempty_solution_set_indexed_norm_entropy_fiber A.r
  have hx : ∀ i, is_valid_indexed_element I (s.x i) := hs.1
  obtain ⟨hi, boolean_component_weight⟩ := mixed_sub_approximation_convergence.eq_sum_products ρ' (s.v.map (↑)) s.β h hx ha
  simp only [mixed_sub_approximation_convergence.step_function_compatibility m ρ' s.v hx]
  refine ⟨integrableOn_univ.2 ?_, ?_⟩
  · simpa [← mul_assoc, ha.ne'] using hi.const_mul a⁻¹
  · rw [norm_eval_with_scaling, ← A.agree (fun _ : σ => (⟨path_x.integrable_zero_2, 0⟩ : Tag (path_x Nat_index_type)))
      (fun i => ⟨supported_smul (s.x i) a, a * s.β i⟩) _ (fun _ => constant_is_step_function I) fun i => (hx i).supported_smul a]
    exact boolean_component_weight

theorem tendsto_log_expression_indexed_norm_entropy_fiber_3 (h : compatible_relation r) {ρ : relation_data_indexed_norm_entropy_fiber r} (m : step_readability_data ρ) {I : Finset Nat_index_type}
    (A : indexed_extension_data r I) (s : zeta_measure_structure Nat_index_type σ κ) (hs : s.is_basis_x (is_valid_indexed_element I)) :
    Tendsto (fun L : ℕ => (Fintype.card σ : ℝ) *
        (L * (Real.log (norm_eval_with_scaling r s (1 / L)) - Real.log (Fintype.card σ))))
      atTop (𝓝 (integrated_step_function m.F s)) := by
  set f := fun β => finite_strict_complete_distance.theta_log_map (weighted_sup_of_submodules s.v fun i => (m.F (s.x i)).step (β - s.β i)) with hf
  have anti : Antitone f := fun b b' hb => finite_strict_complete_distance.rank_monotone_in_naturals <| iSup_mono fun i =>
    matroid_structure_entropy_decomposition_determinant_4.Sub.image_monotone_subset _ ((m.F _).anti (by linarith))
  have top : finite_strict_complete_distance.theta_log_map (⊤ : m.W.N.Sub σ) = Fintype.card σ := by rw [finite_strict_complete_distance.rank_top_formula, h.lift_sum_formula m, mul_one]
  have shift (x : m.W.N.F) (t : ℝ) :
      IntegrableOn (fun β => m.W.N.lift_sum_formula - finite_strict_complete_distance.theta_log_map (x.step (β - t))) (Set.Iio 0) := by
    have := ((mixed_sub_approximation_convergence.integrable_on_step_function x (-t)).integrable_indicator
      measurableSet_Iio).comp_sub_right t
    refine (integrable_indicator_iff measurableSet_Iio).1
      (this.congr (Eventually.of_forall fun β => ?_))
    simp only [Set.indicator, Set.mem_Iio, sub_lt_iff_lt_add, neg_add_cancel]
    split_ifs <;> rfl
  choose e he using hs.2
  have low : IntegrableOn (fun β => (Fintype.card σ : ℝ) - f β) (Set.Iio 0) := by
    refine Integrable.mono'
      (integrable_finsetSum univ fun j _ => shift (m.F (s.x (e j))) (s.β (e j)))
      (measurable_const.sub anti.measurable).aestronglyMeasurable (Eventually.of_forall fun β => ?_)
    rw [Real.norm_of_nonneg (sub_nonneg.2 (top ▸ finite_strict_complete_distance.rank_monotone_in_naturals le_top)), ← top]
    exact mixed_sub_approximation_convergence.rank_bound_via_identity_columns s.v _ e he
  convert mixed_sub_approximation_convergence.log_of_moment_generating_function_limit anti.measurable (fun β => finite_strict_complete_distance.rank_nonneg_matrix_rank_submodule _)
    (fun β => top ▸ finite_strict_complete_distance.rank_monotone_in_naturals le_top) (fun a ha => (integrability_and_integral_formula_indexed_norm_entropy_fiber_3 h m A s hs ha).imp_left
      integrableOn_univ.1) low using 2
  simp only [integrated_step_function, Finite.of_fintype, dite_true, hf]
  congr!

end entropy_decomposition_determinant.indexed_norm_entropy_fiber
