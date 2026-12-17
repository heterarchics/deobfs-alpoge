module

public import Proofs.local_degree_function

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
namespace matrix_step_filtration_foundations
namespace height_function_weighted_sum_integrability
open martingale_type_via_monotone_linear_growth
variable {K : Type} [Field K] [Infinite K] {Λ : chain_threshold_structure K} {M : finite_strict_complete_distance.{0} K}
variable (N : Finset (OnePoint K)) (z : OnePoint K → M.F) {ξ η : martingale_type_via_monotone_linear_growth Λ M}

structure finite_dg_structure (ξ : martingale_type_via_monotone_linear_growth Λ M) : Prop where
  fin : (Set.range ξ.step).Finite
  dg : ∀ a, (ξ.step a).bound_sum_involving_T6 ≠ ∞

theorem finite_dg_structure.finite_height_eq_integral_step (h : finite_dg_structure ξ) : ξ.matrix_entries_are_polynomials_of_bounded_degree = ENNReal.ofReal (∫ a, (ξ.step a).bound_sum_involving_T6.toReal) := by
  rw [ofReal_integral_eq_lintegral_ofReal
    (step_function_structure_entropy_decomposition_determinant.step_function_integrable_orthogonal_pair_lattice_steps_2 h.fin (fun x => x.bound_sum_involving_T6.toReal) (by simp [degree_component_bot_eq_zero]) (by simp [degree_component_top_eq_zero]))
    (.of_forall fun _ => ENNReal.toReal_nonneg)]
  simp only [ENNReal.ofReal_toReal (h.dg _), matrix_entries_are_polynomials_of_bounded_degree]

theorem finite_dg_structure.finite_height_is_prop (h : finite_dg_structure ξ) : ξ.martingale_integrable := h.finite_height_eq_integral_step.trans_ne ENNReal.ofReal_ne_top

theorem finite_dg_structure.height_eq_eval_map (h : finite_dg_structure ξ) : filtered_ring_structure_witt_verschiebung_filtration N z ξ = step_function_structure_entropy_decomposition_determinant.degree_integral_orthogonal_pair_lattice_steps (degree_function_def_height_function_weighted_sum_integrability N z) ξ := by
  have bot : (iteration_data.bound_sum_involving_T6 (⊥ : iteration_data Λ M)).toReal = 0 := by simp [degree_component_bot_eq_zero]
  have top : (iteration_data.bound_sum_involving_T6 (⊤ : iteration_data Λ M)).toReal = 0 := by simp [degree_component_top_eq_zero]
  unfold degree_function_def_height_function_weighted_sum_integrability
  rw [step_function_structure_entropy_decomposition_determinant.integral_sub_orthogonal_pair_lattice_steps_2 h.fin (by simp [local_degree_bot_eq_zero]) bot, step_function_structure_entropy_decomposition_determinant.integral_finset_sum_orthogonal_pair_lattice_steps_2 h.fin N fun v => local_degree_bot_eq_zero v (z v),
    step_function_structure_entropy_decomposition_determinant.integral_eq_lebesgue_integral h.fin bot top, filtered_ring_structure_witt_verschiebung_filtration, martingale_type_via_monotone_linear_growth.bound_sum_involving_T6, h.finite_height_eq_integral_step,
    ENNReal.toReal_ofReal (integral_nonneg fun _ => ENNReal.toReal_nonneg)]
  rfl

theorem finite_height_of_finite_val {x : iteration_data Λ M} (hx : x.bound_sum_involving_T6 ≠ ∞) : finite_dg_structure (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule x) where
  fin := (Set.toFinite {⊤, x, ⊥}).subset (Set.range_subset_iff.2 fun a => by rw [step_function_structure_entropy_decomposition_determinant.indicator_step_eq_ite]; split_ifs <;> simp)
  dg a := by
    rw [step_function_structure_entropy_decomposition_determinant.indicator_step_eq_ite]
    split_ifs <;> simp [degree_component_top_eq_zero, degree_component_bot_eq_zero, hx]

theorem height_of_finite_val_eq_linear {x : iteration_data Λ M} (hx : x.bound_sum_involving_T6 ≠ ∞) : filtered_ring_structure_witt_verschiebung_filtration N z (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule x) = degree_function_def_height_function_weighted_sum_integrability N z x := by
  rw [(finite_height_of_finite_val hx).height_eq_eval_map, step_function_structure_entropy_decomposition_determinant.integral_of_bottom_zero_eq_eval (degree_function_bot_eq_zero N z)]

theorem finite_height_of_approx (c : step_function_structure_matrix_step_filtration_foundations M) (f : ℕ) : finite_dg_structure (c.martingale_from_chain Λ f) where
  fin := Set.Finite.of_finite_image (f := Subtype.val) ((c.fin.image (·.at Λ f)).subset (by
    rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
    exact ⟨_, ⟨a, rfl⟩, rfl⟩)) Subtype.val_injective.injOn
  dg a := gen_val_ne_infty f _ (c.deg a)

def finite_value_sublattice (Λ : chain_threshold_structure K) (M : finite_strict_complete_distance.{0} K) : Sublattice (iteration_data Λ M) where
  carrier := {x | x.bound_sum_involving_T6 ≠ ∞}
  supClosed' _ hx _ hy := (sup_inf_val_ne_infty hx hy).1
  infClosed' _ hx _ hy := (sup_inf_val_ne_infty hx hy).2

theorem finite_dg_structure.box (h : finite_dg_structure ξ) (h' : finite_dg_structure η) :
    finite_dg_structure (ξ ⊞₂ η) ∧ filtered_ring_structure_witt_verschiebung_filtration N z ξ + filtered_ring_structure_witt_verschiebung_filtration N z η ≤ filtered_ring_structure_witt_verschiebung_filtration N z (ξ ⊞₂ η) := by
  obtain ⟨le, mem⟩ := step_function_structure_entropy_decomposition_determinant.deg_sum_sublattice_bound (degree_function_def_height_function_weighted_sum_integrability N z) (finite_value_sublattice Λ M) (degree_function_bot_eq_zero N z)
    (fun _ hx _ hy => submodular_v2 N z hx hy) h.fin h'.fin h.dg h'.dg
  have simple : finite_dg_structure (ξ ⊞₂ η) := ⟨step_function_structure_entropy_decomposition_determinant.add_preserves_finite_range h.fin h'.fin, mem⟩
  exact ⟨simple, by rwa [h.height_eq_eval_map, h'.height_eq_eval_map, simple.height_eq_eval_map]⟩

theorem finite_dg_structure.map_gen_x {M' : finite_strict_complete_distance.{0} K} (d : finite_strict_complete_distance.submodule_morphism M M') (h : finite_dg_structure ξ) :
    finite_dg_structure (ξ.map_gen_x d) ∧ filtered_ring_structure_witt_verschiebung_filtration N z ξ ≤ filtered_ring_structure_witt_verschiebung_filtration N (fun v => d.to_module_map (z v)) (ξ.map_gen_x d) := by
  have simple : finite_dg_structure (ξ.map_gen_x d) :=
    ⟨step_function_structure_entropy_decomposition_determinant.integral_finite_step_preserved _ _ _ h.fin, fun a => ne_top_of_le_ne_top (h.dg a) (iteration_data.valuation_of_d_map_le_self d _)⟩
  refine ⟨simple, ?_⟩
  rw [h.height_eq_eval_map, simple.height_eq_eval_map, martingale_type_via_monotone_linear_growth.map_gen_x, step_function_structure_entropy_decomposition_determinant.integral_map_compat]
  refine step_function_structure_entropy_decomposition_determinant.integral_monotonicity_orthogonal_pair_lattice_steps h.fin (degree_function_bot_eq_zero N z) ?_ ?_ fun a => monotone_under_map_v2 N z d (h.dg a)
  · rw [step_function_structure_entropy_decomposition_determinant.map_bot_is_bot_orthogonal_pair_lattice_steps _ (iteration_data.chosen_map_preserves_val d), degree_function_bot_eq_zero]
  · simp only [iteration_data.chosen_map_sends_top_to_top, degree_function_top_eq_sum, finite_strict_complete_distance.submodule_morphism.to_module_map, step_function_structure_entropy_decomposition_determinant.map_mean_preserved]

theorem height_sum_continuous : Continuous fun ξ : martingale_type_via_monotone_linear_growth Λ M => ∑ v ∈ N, congruence_bound v (z v) ξ :=
  continuous_finsetSum N fun v _ => (LipschitzWith.of_le_add_mul' (hermitian_norm (z v))
    fun ξ η => sub_le_iff_le_add'.1 (lipschitz_bound_evaluation_continuity_lipschitz ξ η v (z v))).continuous

theorem height_limit_lower_bound {x : ℕ → martingale_type_via_monotone_linear_growth Λ M} {low : ℕ → ℝ} {c : ℝ} (hx : Tendsto x atTop (𝓝 ξ))
    (fin : ∀ n, (x n).martingale_integrable) (hc : Tendsto low atTop (𝓝 c)) (le : ∀ n, low n ≤ filtered_ring_structure_witt_verschiebung_filtration N z (x n)) :
    ξ.martingale_integrable ∧ c ≤ filtered_ring_structure_witt_verschiebung_filtration N z ξ := by
  have lim := (((height_sum_continuous N z).tendsto ξ).comp hx).sub hc
  have val_le_from_approximation : ∀ n, (x n).matrix_entries_are_polynomials_of_bounded_degree.toReal ≤ ∑ v ∈ N, congruence_bound v (z v) (x n) - low n := fun n => le_sub_comm.1 (le n)
  have nonneg : ∀ n, 0 ≤ ∑ v ∈ N, congruence_bound v (z v) (x n) - low n := fun n => ENNReal.toReal_nonneg.trans (val_le_from_approximation n)
  have bound : ξ.matrix_entries_are_polynomials_of_bounded_degree ≤ ENNReal.ofReal (∑ v ∈ N, congruence_bound v (z v) ξ - c) := by
    rw [← (ENNReal.tendsto_ofReal lim).liminf_eq]
    exact (ξ.liminf_lower_semi_continuous x hx).trans (liminf_le_liminf (.of_forall fun n =>
      (ENNReal.le_ofReal_iff_toReal_le (fin n) (nonneg n)).2 (val_le_from_approximation n)))
  exact ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top bound,
    le_sub_comm.1 (ENNReal.toReal_le_of_le_ofReal (ge_of_tendsto' lim nonneg) bound)⟩

def height_lower_approx (Λ : chain_threshold_structure K) (N : Finset (OnePoint K)) (z : OnePoint K → M.F) (f : ℕ) (c : step_function_structure_matrix_step_filtration_foundations M) : ℝ :=
  ∑ v ∈ N, congruence_bound v (z v) (c.martingale_from_chain Λ f) - c.bound_sum_involving_T6 / Λ.Q f

theorem height_lower_approx_le_height (f : ℕ) (c : step_function_structure_matrix_step_filtration_foundations M) : height_lower_approx Λ N z f c ≤ filtered_ring_structure_witt_verschiebung_filtration N z (c.martingale_from_chain Λ f) :=
  sub_le_sub_left (c.transformed_element_satisfies_properties f).2 _

theorem height_approx_sequence_exists (h : ξ.martingale_integrable) : ∃ (f : ℕ → ℕ) (c : ℕ → step_function_structure_matrix_step_filtration_foundations M) (low : ℕ → ℝ),
    Tendsto (fun n => (c n).martingale_from_chain Λ (f n)) atTop (𝓝 ξ) ∧ Tendsto low atTop (𝓝 (filtered_ring_structure_witt_verschiebung_filtration N z ξ)) ∧
      ∀ n, low n ≤ height_lower_approx Λ N z (f n) (c n) := by
  choose f _ c of_target main_theorem_assembly_3 using fun n : ℕ => ξ.approximation_preserving_height_bound h (Nat.one_div_pos_of_nat (n := n)) 0
  have lim : Tendsto (fun n => (c n).martingale_from_chain Λ (f n)) atTop (𝓝 ξ) := tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero (fun _ => dist_nonneg) (fun n => dist_comm ξ _ ▸ of_target n) tendsto_one_div_add_atTop_nhds_zero_nat)
  refine ⟨f, c, _, lim, ?_, fun n => sub_le_sub_left (main_theorem_assembly_3 n) _⟩
  simpa only [add_zero, Function.comp_apply, filtered_ring_structure_witt_verschiebung_filtration] using (((height_sum_continuous N z).tendsto ξ).comp lim).sub
    (tendsto_one_div_add_atTop_nhds_zero_nat.const_add ξ.bound_sum_involving_T6)

theorem finite_height_sup_additivity_prop (h : ξ.martingale_integrable) (h' : η.martingale_integrable) : martingale_integrable (ξ ⊞₂ η) ∧ filtered_ring_structure_witt_verschiebung_filtration N z ξ + filtered_ring_structure_witt_verschiebung_filtration N z η ≤ filtered_ring_structure_witt_verschiebung_filtration N z (ξ ⊞₂ η) := by
  obtain ⟨f, c, low, lim, ideal_restriction_norm_bound, le⟩ := height_approx_sequence_exists N z h
  obtain ⟨f', c', ring_hom_vanishing_coefficient, lim', low_bound_apply, le'⟩ := height_approx_sequence_exists N z h'
  have box := fun n => (finite_height_of_approx (Λ := Λ) (c n) (f n)).box N z (finite_height_of_approx (c' n) (f' n))
  exact height_limit_lower_bound N z ((infop_continuous.tendsto (ξ, η)).comp (lim.prodMk_nhds lim'))
    (fun n => (box n).1.finite_height_is_prop) (ideal_restriction_norm_bound.add low_bound_apply) fun n =>
      (add_le_add ((le n).trans (height_lower_approx_le_height N z _ _)) ((le' n).trans (height_lower_approx_le_height N z _ _))).trans (box n).2

theorem finite_height_map_ineq_prop {M' : finite_strict_complete_distance.{0} K} (d : finite_strict_complete_distance.submodule_morphism M M') (h : ξ.martingale_integrable) :
    (ξ.map_gen_x d).martingale_integrable ∧ filtered_ring_structure_witt_verschiebung_filtration N z ξ ≤ filtered_ring_structure_witt_verschiebung_filtration N (fun v => d.to_module_map (z v)) (ξ.map_gen_x d) := by
  obtain ⟨f, c, low, lim, ideal_restriction_norm_bound, le⟩ := height_approx_sequence_exists N z h
  have subring_of_pairs := fun n => (finite_height_of_approx (Λ := Λ) (c n) (f n)).map_gen_x N z d
  exact height_limit_lower_bound N _ (((step_function_structure_entropy_decomposition_determinant.projection_lipschitz_one _ _ _).continuous.tendsto ξ).comp lim)
    (fun n => (subring_of_pairs n).1.finite_height_is_prop) ideal_restriction_norm_bound fun n => ((le n).trans (height_lower_approx_le_height N z _ _)).trans (subring_of_pairs n).2

end height_function_weighted_sum_integrability
end matrix_step_filtration_foundations
end entropy_decomposition_determinant
