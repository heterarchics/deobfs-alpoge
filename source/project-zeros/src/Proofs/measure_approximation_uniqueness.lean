module

public import Proofs.witt_vector_teichmuller_axioms
public import Proofs.lattice_valuation_measure
public import Proofs.teichmuller_cone_preservation
public import Proofs.normed_lattice_inner_product
public import Proofs.cotorsion_add_identities
public import Proofs.sup_convolution_approximation
public import Proofs.normed_cone_structure_2
public import Proofs.probabilistic_independence
public import Proofs.cone_isometry_preservation

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal
noncomputable section
namespace spectral_character_approximation.witt_vector_p_adic_framework.witt_vector_fundamentals.witt_vector_teichmuller_main_properties
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space spectral_character_approximation.witt_vector_p_adic_framework
open entropy_decomposition_determinant.module_map_teichmuller (sub_equiv_mapped_inductive corner_distance_structure transported_element)

namespace measure_scalar_approximation

private theorem call_option_price_tendsto (μ : Measure ℝ) [IsFiniteMeasure μ] (a : ℝ) :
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
  have lim := tendsto_measure_iInter_atTop (μ := μ) (fun _ => measurableSet_Ici.nullMeasurableSet) anti
    ⟨0, measure_ne_top _ _⟩
  rw [inter] at lim
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp lim

private theorem measure_uniqueness_by_approximation {L : Type} [valued_complete_lattice L] {y : step_function_structure_entropy_decomposition_determinant L} {G : Measure ℝ} [IsFiniteMeasure G]
    (h : ∀ δ > 0, ∃ x : step_function_structure_entropy_decomposition_determinant L, x.pushforward_measure = G ∧ corner_distance_structure x y δ) : y.pushforward_measure = G := by
  have pos : ∀ k : ℕ, (0 : ℝ) < 1 / ((k : ℝ) + 1) := fun k => by positivity
  refine step_function_structure_entropy_decomposition_determinant.marginal_measure_uniqueness y fun a => le_antisymm ?_ ?_
  · rw [← step_function_structure_entropy_decomposition_determinant.real_icI_eq_val_step]
    refine ge_of_tendsto' (call_option_price_tendsto y.pushforward_measure a) fun k => ?_
    obtain ⟨x, hx, Z_satisfies_relation⟩ := h _ (pos k)
    rw [← hx, step_function_structure_entropy_decomposition_determinant.real_icI_eq_val_step, step_function_structure_entropy_decomposition_determinant.real_icI_eq_val_step]
    exact step_function_structure_entropy_decomposition_determinant.val_monotone_orthogonal_pair_lattice_steps_3 (Z_satisfies_relation.1 a)
  · refine ge_of_tendsto' (call_option_price_tendsto G a) fun k => ?_
    obtain ⟨x, hx, Z_satisfies_relation⟩ := h _ (pos k)
    rw [← hx, step_function_structure_entropy_decomposition_determinant.real_icI_eq_val_step]
    exact step_function_structure_entropy_decomposition_determinant.val_monotone_orthogonal_pair_lattice_steps_3 (Z_satisfies_relation.2 a)

private theorem scalar_uniqueness_by_approximation {L : Type} [valued_complete_lattice L] {y : step_function_structure_entropy_decomposition_determinant L} {s : ℝ}
    (h : ∀ δ > 0, ∃ x : step_function_structure_entropy_decomposition_determinant L, norm_from_origin x = s ∧ corner_distance_structure x y δ) : norm_from_origin y = s := by
  refine eq_of_forall_dist_le fun ε hε => ?_
  have root : (0 : ℝ) < √(top_val L) + 1 := by positivity
  obtain ⟨x, hx, Z_satisfies_relation⟩ := h (ε / (√(top_val L) + 1)) (div_pos hε root)
  have close : dist x y ≤ ε / (√(top_val L) + 1) * √(top_val L) :=
    step_function_structure_entropy_decomposition_determinant.mutual_approx_bound (div_pos hε root).le (fun a => Z_satisfies_relation.1 a) fun a => Z_satisfies_relation.2 a
  have small : ε / (√(top_val L) + 1) * √(top_val L) ≤ ε := by
    rw [div_mul_eq_mul_div, div_le_iff₀ root]
    nlinarith [Real.sqrt_nonneg (top_val L)]
  rw [Real.dist_eq, ← hx, normed_smul_metric_space.norm_from_origin, normed_smul_metric_space.norm_from_origin]
  exact (abs_dist_sub_le y x 0).trans ((dist_comm y x ▸ close).trans small)

private theorem identity_matrix_is_dual_frame {p : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ] [DecidableEq σ] :
    matrix_linear_independent (1 : Matrix σ σ (witt_vector_over_Zp p)) := by
  have diagonal_product : (fun α l => ((1 : Matrix σ σ (witt_vector_over_Zp p)) α l).coeff 0) = fun α => Pi.basisFun (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) σ α := by
    ext α l
    by_cases e : α = l <;> simp [Matrix.one_apply, e, eq_comm]
  unfold matrix_linear_independent
  rw [diagonal_product]
  exact (Pi.basisFun (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) σ).linearIndependent

end measure_scalar_approximation

open measure_scalar_approximation in
theorem witt_vector_additive_property_main : measure_scalar_approximation := by
  intro _ p _ _ W n ζ ξ κ _ _ hex h_sum_filter pred_trace A σ _ _ _ Z w a one_point_weighted_sum_probabilistic_independence_bounds hw
  classical
  obtain ⟨E, hE, box_extension_bound⟩ := pred_trace (I := Unit) (τ := fun _ => σ) Z w (fun _ => 1) (fun _ => a) one_point_weighted_sum_probabilistic_independence_bounds hw
    fun _ => identity_matrix_is_dual_frame
  have base := h_sum_filter.base E a hE
  have Z_satisfies_relation : ∀ δ > 0, ∃ x : W.M.F, (x.pushforward_measure = (ζ E a).pushforward_measure ∧ norm_from_origin x = norm_from_origin (ζ E a)) ∧ corner_distance_structure x (ξ Z w a) δ := by
    intro δ hδ
    obtain ⟨Φ, Ψ, hΦ, hΨ, -, h⟩ := box_extension_bound δ hδ
    refine ⟨transported_element hΦ (ζ E a), ⟨finite_strict_complete_distance.map_preserves_matroid_filtration_valuation_4 _ _ _, module_map_teichmuller.norm_preserved_under_map_module_map_teichmuller _ _ _⟩, ?_⟩
    simpa only [base, Matrix.one_mul] using h ()
  have hn := hex.normal E a hE
  unfold module_map_teichmuller.sub_equiv_mapped_inductive at hn ⊢
  rw [measure_uniqueness_by_approximation fun δ hδ => (Z_satisfies_relation δ hδ).imp fun _ h => ⟨h.1.1, h.2⟩,
    scalar_uniqueness_by_approximation fun δ hδ => (Z_satisfies_relation δ hδ).imp fun _ h => ⟨h.1.2, h.2⟩]
  exact hn
