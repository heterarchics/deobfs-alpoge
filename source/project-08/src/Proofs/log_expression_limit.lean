module

public import Proofs.supported_path_algebra
import Proofs.norm_entropy_fiber_nonempty
import Proofs.step_function_identity
import Proofs.exp_step_integral_limits

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber
open MeasureTheory
variable {r : tagged_rmk (path_x Nat_index_type) (path_x Nat_index_type)} {σ κ : Type} [Fintype σ] [DecidableEq σ] [Fintype κ]

theorem integrability_and_integral_formula_indexed_norm_entropy_fiber_2 (h : compatible_relation r) {ρ : relation_data_indexed_norm_entropy_fiber r} (m : step_readability_data ρ) {I : Finset Nat_index_type} (A : indexed_extension_data r I)
    (s : zeta_function_structure Nat_index_type σ κ) (hs : s.valid_basis_conditions (is_valid_indexed_element I)) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun β => Real.exp (a * β) * finite_strict_complete_distance.log_cubed_bound (weighted_sup_of_submodules s.v fun i => (m.F (s.x i)).step (β - s.β i)))
      Set.univ ∧
    norm_eval_with_scaling r s a = ∫ β, a * Real.exp (a * β) * finite_strict_complete_distance.log_cubed_bound (weighted_sup_of_submodules s.v fun i => (m.F (s.x i)).step (β - s.β i)) := by
  obtain ⟨ρ'⟩ := A.r.nonempty_indexed_norm_entropy_fiber
  obtain ⟨hi, e⟩ := mixed_sub_approximation_convergence.coloring_product_expansion ρ' (s.v.map (↑)) s.β h hs.1 ha
  simp only [mixed_sub_approximation_convergence.step_function_identity_mixed_sub_approximation_convergence m ρ' s.v hs.1]
  refine ⟨integrableOn_univ.2 ((hi.const_mul a⁻¹).congr (.of_forall fun β => ?_)), Eq.trans ?_ e⟩
  · simp only [← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]
  · exact congrArg NNReal.toReal (A.agree _ (fun i => ⟨truncated_shift (s.x i) a, a * s.β i⟩) _ (fun _ => zero_step_function I)
      fun i => (hs.1 i).truncated_shift a).symm

theorem tendsto_log_expression_indexed_norm_entropy_fiber_2 (h : compatible_relation r) {ρ : relation_data_indexed_norm_entropy_fiber r} (m : step_readability_data ρ) {I : Finset Nat_index_type} (A : indexed_extension_data r I)
    (s : zeta_function_structure Nat_index_type σ κ) (hs : s.valid_basis_conditions (is_valid_indexed_element I)) :
    Tendsto (fun L : ℕ => (Fintype.card σ : ℝ) * (L * (Real.log (norm_eval_with_scaling r s (1 / L)) - Real.log (Fintype.card σ))))
      atTop (𝓝 (integrated_step_function m.F s)) := by
  set f := fun β => finite_strict_complete_distance.log_cubed_bound (weighted_sup_of_submodules s.v fun i => (m.F (s.x i)).step (β - s.β i)) with hf
  have deg : integrated_step_function m.F s = ∫ β, (f β - if β < 0 then (Fintype.card σ : ℝ) else 0) := by
    rw [integrated_step_function, dite_eq_left (Finite.of_fintype σ), Subsingleton.elim (Fintype.ofFinite σ) ‹_›]
  have top : finite_strict_complete_distance.log_cubed_bound (⊤ : m.W.N.Sub σ) = Fintype.card σ := by rw [finite_strict_complete_distance.val_top_formula, h.top_val m, mul_one]
  have anti : Antitone f := fun β β' hβ =>
    finite_strict_complete_distance.rank_mono_2 (iSup_mono fun i => mixed_sub_approximation_convergence.valuation_mono_sub _ ((m.F (s.x i)).anti (sub_le_sub_right hβ _)))
  have le : ∀ β, f β ≤ Fintype.card σ := fun β => top ▸ finite_strict_complete_distance.rank_mono_2 le_top
  choose e he using hs.2
  rw [deg]
  refine mixed_sub_approximation_convergence.tendsto_log_mgf_difference anti.measurable (fun _ => finite_strict_complete_distance.rank_nonneg_matrix_rank_submodule _) le
    (fun a ha => (integrability_and_integral_formula_indexed_norm_entropy_fiber_2 h m A s hs ha).imp_left integrableOn_univ.1) ?_
  have tail : ∀ j, IntegrableOn (fun β => m.W.N.top_val - finite_strict_complete_distance.log_cubed_bound ((m.F (s.x (e j))).step (β - s.β (e j))))
      (Set.Iio 0) := fun j => by
    have := (mixed_sub_approximation_convergence.integrable_on_step_minus_val (m.F (s.x (e j))) (-s.β (e j))).integrable_indicator measurableSet_Iio
    refine (integrable_indicator_iff measurableSet_Iio).1 ((this.comp_sub_right (s.β (e j))).congr
      (.of_forall fun β => ?_))
    simp only [Set.indicator, Set.mem_Iio, sub_lt_iff_lt_add, neg_add_cancel]
    rfl
  refine (integrable_finsetSum univ fun j _ => tail j).mono' (measurable_const.sub anti.measurable).aestronglyMeasurable
    (.of_forall fun β => ?_)
  rw [Real.norm_of_nonneg (sub_nonneg.2 (le β)), ← top]
  exact mixed_sub_approximation_convergence.rank_bound_via_matrix_identity s.v _ e he

end entropy_decomposition_determinant.indexed_norm_entropy_fiber
