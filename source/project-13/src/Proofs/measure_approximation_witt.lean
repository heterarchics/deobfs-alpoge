import Proofs.witt_vector_functional_properties
import Proofs.lattice_val_measure
import Proofs.cone_module_map_preservation

open Filter Topology MeasureTheory Set
open scoped NNReal
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.pair_nonvanishing_indexed_family
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.module_map_teichmuller (sub_equiv_mapped_inductive witt_congruence_pair map_field_element)

namespace measure_scalar_approximation

private theorem measure_icci_tendsto (μ : Measure ℝ) [IsFiniteMeasure μ] (a : ℝ) :
    Tendsto (fun k : ℕ => μ.real (Ici (a - 1 / ((k : ℝ) + 1)))) atTop (𝓝 (μ.real (Ici a))) := by
  have anti : Antitone fun k : ℕ => Ici (a - 1 / ((k : ℝ) + 1)) := by
    intro k k' hk
    refine Ici_subset_Ici.2 (sub_le_sub_left ?_ a)
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
  have inter : (⋂ k : ℕ, Ici (a - 1 / ((k : ℝ) + 1))) = Ici a := by
    ext t
    simp only [mem_iInter, mem_Ici]
    refine ⟨fun h => le_of_not_gt fun lt => ?_, fun h k => (sub_le_self a (by positivity)).trans h⟩
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 lt)
    linarith [h k]
  have lim := tendsto_measure_iInter_atTop (μ := μ)
      (fun _ => measurableSet_Ici.nullMeasurableSet) anti
    ⟨0, measure_ne_top _ _⟩
  rw [inter] at lim
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp lim

private theorem measure_uniqueness_by_approximation {L : Type} [valued_complete_lattice L] {y : step_function_structure_entropy_decomposition_determinant L} {G : Measure ℝ} [IsFiniteMeasure G]
    (h : ∀ δ > 0, ∃ x : step_function_structure_entropy_decomposition_determinant L, x.C_measure_equals = G ∧ witt_congruence_pair x y δ) : y.C_measure_equals = G := by
  have pos : ∀ k : ℕ, (0 : ℝ) < 1 / ((k : ℝ) + 1) := fun k => by positivity
  refine step_function_structure_entropy_decomposition_determinant.unique_by_step y fun a => le_antisymm ?_ ?_
  · rw [← step_function_structure_entropy_decomposition_determinant.real_icI_eq_val_step]
    refine ge_of_tendsto' (measure_icci_tendsto y.C_measure_equals a) fun k => ?_
    obtain ⟨x, hx, of_target⟩ := h _ (pos k)
    rw [← hx, step_function_structure_entropy_decomposition_determinant.real_icI_eq_val_step, step_function_structure_entropy_decomposition_determinant.real_icI_eq_val_step]
    exact step_function_structure_entropy_decomposition_determinant.val_monotone_modular_lattice_metric_2 (of_target.1 a)
  · refine ge_of_tendsto' (measure_icci_tendsto G a) fun k => ?_
    obtain ⟨x, hx, of_target⟩ := h _ (pos k)
    rw [← hx, step_function_structure_entropy_decomposition_determinant.real_icI_eq_val_step]
    exact step_function_structure_entropy_decomposition_determinant.val_monotone_modular_lattice_metric_2 (of_target.2 a)

private theorem scalar_uniqueness_by_approximation {L : Type} [valued_complete_lattice L] {y : step_function_structure_entropy_decomposition_determinant L} {s : ℝ}
    (h : ∀ δ > 0, ∃ x : step_function_structure_entropy_decomposition_determinant L, norm_from_origin x = s ∧ witt_congruence_pair x y δ) : norm_from_origin y = s := by
  refine eq_of_forall_dist_le fun ε hε => ?_
  have root : (0 : ℝ) < √(top_val L) + 1 := by positivity
  obtain ⟨x, hx, of_target⟩ := h (ε / (√(top_val L) + 1)) (div_pos hε root)
  have close : dist x y ≤ ε / (√(top_val L) + 1) * √(top_val L) :=
    step_function_structure_entropy_decomposition_determinant.dist_bound_via_shift (div_pos hε root).le (fun a => of_target.1 a) fun a => of_target.2 a
  have small : ε / (√(top_val L) + 1) * √(top_val L) ≤ ε := by
    rw [div_mul_eq_mul_div, div_le_iff₀ root]
    nlinarith [Real.sqrt_nonneg (top_val L)]
  rw [Real.dist_eq, ← hx, normed_smul_metric_space.norm_from_origin, normed_smul_metric_space.norm_from_origin]
  exact (abs_dist_sub_le y x 0).trans ((dist_comm y x ▸ close).trans small)

private theorem identity_matrix_nonvanishing {p : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ] [DecidableEq σ] :
    matrix_submodule_retraction (1 : Matrix σ σ (witt_vector_over_Zp p)) := by
  have prodLift_x : (fun α l => ((1 : Matrix σ σ (witt_vector_over_Zp p)) α l).coeff 0) = fun α =>
      Pi.basisFun (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) σ α := by
    ext α l
    by_cases e : α = l <;> simp [Matrix.one_apply, e, eq_comm]
  unfold matrix_submodule_retraction
  rw [prodLift_x]
  exact (Pi.basisFun (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) σ).linearIndependent

end measure_scalar_approximation

open measure_scalar_approximation in
theorem witt_vector_main_result_instance_witt_vector_teichmuller_main_properties : measure_scalar_approximation := by
  intro _ p _ _ W n ζ ξ κ _ _ hex h_sum_filter pred_trace A σ _ _ _ Z w a morphism_evaluation_at_points hw
  classical
  obtain ⟨E, hE, box_extension_bound⟩ := pred_trace (I := Unit) (τ := fun _ => σ) Z w (fun _ => 1) (fun _ => a) morphism_evaluation_at_points hw
    fun _ => identity_matrix_nonvanishing
  have base := h_sum_filter.base E a hE
  have of_target : ∀ δ > 0, ∃ x : W.M.F, (x.C_measure_equals = (ζ E a).C_measure_equals ∧ norm_from_origin x = norm_from_origin (ζ E a)) ∧
      witt_congruence_pair x (ξ Z w a) δ := by
    intro δ hδ
    obtain ⟨Φ, Ψ, hΦ, hΨ, -, h⟩ := box_extension_bound δ hδ
    refine ⟨map_field_element hΦ (ζ E a), ⟨finite_strict_complete_distance.map_preserves_first_component _ _ _, module_map_teichmuller.map_preserves_module_map_teichmuller_2 _ _ _⟩, ?_⟩
    simpa only [base, Matrix.one_mul] using h ()
  have hn := hex.normal E a hE
  unfold module_map_teichmuller.sub_equiv_mapped_inductive at hn ⊢
  rw [measure_uniqueness_by_approximation fun δ hδ => (of_target δ hδ).imp fun _ h => ⟨h.1.1, h.2⟩,
    scalar_uniqueness_by_approximation fun δ hδ => (of_target δ hδ).imp fun _ h => ⟨h.1.2, h.2⟩]
  exact hn
