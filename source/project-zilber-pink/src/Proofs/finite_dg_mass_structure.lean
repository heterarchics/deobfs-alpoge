module
public import Proofs.lattice_degree_function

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
  dg : ∀ a, (ξ.step a).digit_weighted_with_piecewise_gamma ≠ ∞

theorem finite_dg_structure.mass_eq_integral_step (h : finite_dg_structure ξ) : ξ.cyclic_vector_property_cartan_subalgebra_spectral = ENNReal.ofReal (∫ a, (ξ.step a).digit_weighted_with_piecewise_gamma.toReal) := by
  have hi : Integrable fun a => (ξ.step a).digit_weighted_with_piecewise_gamma.toReal :=
    step_function_structure_entropy_decomposition_determinant.step_function_character_composition_integrable h.fin (fun S : transfer_structure_embedding_tower_proportionality Λ M => S.digit_weighted_with_piecewise_gamma.toReal) (by simp [bottom_generator_is_zero]) (by simp [top_generator_is_zero])
  rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => ENNReal.toReal_nonneg)]
  exact lintegral_congr fun a => (ENNReal.ofReal_toReal (h.dg a)).symm

theorem finite_dg_structure.property_2 (h : finite_dg_structure ξ) : ξ.martingale_integrable :=
  h.mass_eq_integral_step.trans_ne ENNReal.ofReal_ne_top

theorem finite_dg_structure.counting_function_identity (h : finite_dg_structure ξ) : filtered_ring_structure_witt_verschiebung_filtration N z ξ = step_function_structure_entropy_decomposition_determinant.degree_integral_orthogonal_pair_lattice_steps (degree_function_def_height_function_weighted_sum_integrability N z) ξ := by
  unfold degree_function_def_height_function_weighted_sum_integrability
  rw [step_function_structure_entropy_decomposition_determinant.integral_sub_orthogonal_pair_lattice_steps_3 h.fin (by simp [local_degree_bot_eq_zero]) (by simp [bottom_generator_is_zero]), step_function_structure_entropy_decomposition_determinant.integral_finset_sum_orthogonal_pair_lattice_steps_3 h.fin N fun v => local_degree_bot_eq_zero v (z v),
    step_function_structure_entropy_decomposition_determinant.integral_eq_integral_step h.fin (by simp [bottom_generator_is_zero]) (by simp [top_generator_is_zero]), filtered_ring_structure_witt_verschiebung_filtration, martingale_type_via_monotone_linear_growth.digit_weighted_with_piecewise_gamma, h.mass_eq_integral_step,
    ENNReal.toReal_ofReal (integral_nonneg fun _ => ENNReal.toReal_nonneg)]
  rfl

theorem of_finite_mass {x : transfer_structure_embedding_tower_proportionality Λ M} (hx : x.digit_weighted_with_piecewise_gamma ≠ ∞) : finite_dg_structure (step_function_structure_entropy_decomposition_determinant.lift_equiv x) where
  fin := (Set.toFinite {⊤, x, ⊥}).subset (Set.range_subset_iff.2 fun a => by
    rw [step_function_structure_entropy_decomposition_determinant.indicator_step_value]; split_ifs <;> simp)
  dg a := by rw [step_function_structure_entropy_decomposition_determinant.indicator_step_value]; split_ifs <;> simp [top_generator_is_zero, bottom_generator_is_zero, hx]

theorem height_of_finite_val_eq_linear {x : transfer_structure_embedding_tower_proportionality Λ M} (hx : x.digit_weighted_with_piecewise_gamma ≠ ∞) : filtered_ring_structure_witt_verschiebung_filtration N z (step_function_structure_entropy_decomposition_determinant.lift_equiv x) = degree_function_def_height_function_weighted_sum_integrability N z x := by
  rw [(of_finite_mass hx).counting_function_identity, step_function_structure_entropy_decomposition_determinant.step_integral_eq_f (degree_function_bot_eq_zero N z)]

theorem of_constant_process (c : step_function_structure_matrix_step_filtration_foundations M) (f : ℕ) : finite_dg_structure (c.martingale_from_chain Λ f) := by
  classical
  refine ⟨(c.fin.image fun b => if h : b.bdd_above_condition then transfer_structure_embedding_tower_proportionality.gen Λ f b h else ⊥).subset ?_,
    fun a => gen_val_ne_infty f (c.step a) (c.deg a)⟩
  exact Set.range_subset_iff.2 fun a => ⟨c.step a, ⟨a, rfl⟩, by simp [c.deg a]; rfl⟩

def finite_value_sublattice (Λ : chain_threshold_structure K) (M : finite_strict_complete_distance.{0} K) : Sublattice (transfer_structure_embedding_tower_proportionality Λ M) where
  carrier := {x | x.digit_weighted_with_piecewise_gamma ≠ ∞}
  supClosed' _ hx _ hy := (sup_inf_val_ne_infty hx hy).1
  infClosed' _ hx _ hy := (sup_inf_val_ne_infty hx hy).2

theorem finite_dg_structure.box (h : finite_dg_structure ξ) (h' : finite_dg_structure η) :
    finite_dg_structure (ξ ⊞₂ η) ∧ filtered_ring_structure_witt_verschiebung_filtration N z ξ + filtered_ring_structure_witt_verschiebung_filtration N z η ≤ filtered_ring_structure_witt_verschiebung_filtration N z (ξ ⊞₂ η) := by
  obtain ⟨le, mem⟩ := step_function_structure_entropy_decomposition_determinant.sublattice_degree_subadditivity (degree_function_def_height_function_weighted_sum_integrability N z) (finite_value_sublattice Λ M) (degree_function_bot_eq_zero N z)
    (fun _ ha _ hb => height_submodularity_repeat N z ha hb) h.fin h'.fin h.dg h'.dg
  have hb : finite_dg_structure (ξ ⊞₂ η) := ⟨step_function_structure_entropy_decomposition_determinant.step_range_finite_of_addition h.fin h'.fin, mem⟩
  rw [h.counting_function_identity, h'.counting_function_identity, hb.counting_function_identity]
  exact ⟨hb, le⟩

theorem finite_dg_structure.map_gen_x {M' : finite_strict_complete_distance.{0} K} (d : finite_strict_complete_distance.chain_transfer_class M M') (h : finite_dg_structure ξ) :
    finite_dg_structure (ξ.map_gen_x d) ∧ filtered_ring_structure_witt_verschiebung_filtration N z ξ ≤ filtered_ring_structure_witt_verschiebung_filtration N (fun v => d.to_module_map (z v)) (ξ.map_gen_x d) := by
  have hb : finite_dg_structure (ξ.map_gen_x d) := ⟨step_function_structure_entropy_decomposition_determinant.step_range_finite_preserved _ _ _ h.fin,
    fun a => ne_top_of_le_ne_top (h.dg a) (transfer_structure_embedding_tower_proportionality.valuation_of_transform_le_original d _)⟩
  rw [h.counting_function_identity, hb.counting_function_identity, martingale_type_via_monotone_linear_growth.map_gen_x, step_function_structure_entropy_decomposition_determinant.step_integral_map_commute]
  refine ⟨hb, step_function_structure_entropy_decomposition_determinant.integral_mono_orthogonal_pair_lattice_steps h.fin (degree_function_bot_eq_zero N z) ?_ ?_ fun a => height_monotone_under_morphism_repeat N z d (h.dg a)⟩
  · rw [step_function_structure_entropy_decomposition_determinant.f_maps_bot_to_bot_orthogonal_pair_lattice_steps _ (transfer_structure_embedding_tower_proportionality.preserves_val_complete_lattice_valuation_rank d), degree_function_bot_eq_zero]
  · simp only [transfer_structure_embedding_tower_proportionality.maps_top_to_top, degree_function_top_eq_sum, finite_strict_complete_distance.chain_transfer_class.determinant_preserves_second_component]

theorem continuous_sum_eval : Continuous fun ξ : martingale_type_via_monotone_linear_growth Λ M => ∑ v ∈ N, derivation_image v (z v) ξ :=
  continuous_finsetSum N fun v _ => (LipschitzWith.of_le_add_mul' (p_adic_norm_formula (z v)) fun ξ η => by
    linarith [eval_lipschitz_bound_evaluation_continuity_lipschitz ξ η v (z v)]).continuous

theorem limit_preserves_property_and_bound {x : ℕ → martingale_type_via_monotone_linear_growth Λ M} {low : ℕ → ℝ} {c : ℝ} (hx : Tendsto x atTop (𝓝 ξ))
    (fin : ∀ n, (x n).martingale_integrable) (hc : Tendsto low atTop (𝓝 c)) (le : ∀ n, low n ≤ filtered_ring_structure_witt_verschiebung_filtration N z (x n)) :
    ξ.martingale_integrable ∧ c ≤ filtered_ring_structure_witt_verschiebung_filtration N z ξ := by
  have boolean_component_weight := (((continuous_sum_eval N z).tendsto ξ).comp hx).sub hc
  have extract_witness_from_existential_bounded_field_degree_framework : ∀ n, (x n).digit_weighted_with_piecewise_gamma ≤ ∑ v ∈ N, derivation_image v (z v) (x n) - low n := fun n => le_sub_comm.1 (le n)
  have h0 := ge_of_tendsto' boolean_component_weight fun n => ENNReal.toReal_nonneg.trans (extract_witness_from_existential_bounded_field_degree_framework n)
  have lim : ξ.cyclic_vector_property_cartan_subalgebra_spectral ≤ ENNReal.ofReal (∑ v ∈ N, derivation_image v (z v) ξ - c) := by
    refine (liminf_lower_semi_continuity ξ x hx).trans ((liminf_le_liminf (Eventually.of_forall fun n => ?_)).trans_eq
      ((ENNReal.tendsto_ofReal boolean_component_weight).liminf_eq))
    rw [← ENNReal.ofReal_toReal (fin n)]
    exact ENNReal.ofReal_le_ofReal (extract_witness_from_existential_bounded_field_degree_framework n)
  exact ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top lim, le_sub_comm.1 (ENNReal.toReal_le_of_le_ofReal h0 lim)⟩

def height_lower_approx (Λ : chain_threshold_structure K) (N : Finset (OnePoint K)) (z : OnePoint K → M.F) (f : ℕ) (c : step_function_structure_matrix_step_filtration_foundations M) : ℝ :=
  ∑ v ∈ N, derivation_image v (z v) (c.martingale_from_chain Λ f) - c.digit_weighted_with_piecewise_gamma / Λ.Q f

theorem le_shift_height_function_weighted_sum_integrability (f : ℕ) (c : step_function_structure_matrix_step_filtration_foundations M) : height_lower_approx Λ N z f c ≤ filtered_ring_structure_witt_verschiebung_filtration N z (c.martingale_from_chain Λ f) :=
  sub_le_sub_left (step_function_structure_matrix_step_filtration_foundations.constructed_map_properties c f).2 _

theorem approximation_by_shifted_elements (h : ξ.martingale_integrable) : ∃ (f : ℕ → ℕ) (c : ℕ → step_function_structure_matrix_step_filtration_foundations M) (low : ℕ → ℝ),
    Tendsto (fun n => (c n).martingale_from_chain Λ (f n)) atTop (𝓝 ξ) ∧ Tendsto low atTop (𝓝 (filtered_ring_structure_witt_verschiebung_filtration N z ξ)) ∧
      ∀ n, low n ≤ height_lower_approx Λ N z (f n) (c n) := by
  choose f _hf c hc using fun n : ℕ => approximation_preserving_height_bound ξ h (Nat.one_div_pos_of_nat (n := n) (α := ℝ)) 0
  have hξ := tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero (fun _ => dist_nonneg) (fun n => (dist_comm _ _).trans_le (hc n).1) tendsto_one_div_add_atTop_nhds_zero_nat)
  have hl := ((((continuous_sum_eval N z).tendsto ξ).comp hξ).sub_const ξ.digit_weighted_with_piecewise_gamma).sub
    tendsto_one_div_add_atTop_nhds_zero_nat
  rw [sub_zero] at hl
  refine ⟨f, c, _, hξ, hl, fun n => ?_⟩
  dsimp [height_lower_approx]
  linarith [(hc n).2]

theorem superadditive (h : ξ.martingale_integrable) (h' : η.martingale_integrable) : martingale_integrable (ξ ⊞₂ η) ∧ filtered_ring_structure_witt_verschiebung_filtration N z ξ + filtered_ring_structure_witt_verschiebung_filtration N z η ≤ filtered_ring_structure_witt_verschiebung_filtration N z (ξ ⊞₂ η) := by
  obtain ⟨f, c, low, hc, hl, hle⟩ := approximation_by_shifted_elements N z h
  obtain ⟨f', c', ring_hom_vanishing_coefficient, hc', hl', hle'⟩ := approximation_by_shifted_elements N z h'
  have key := fun n => (of_constant_process (Λ := Λ) (c n) (f n)).box N z (of_constant_process (c' n) (f' n))
  refine limit_preserves_property_and_bound N z (tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
    (fun n => shift_preserves_distance_orthogonal_shift_algebra _ _ _ _) (by simpa using ((tendsto_iff_dist_tendsto_zero.1 hc).add
      (tendsto_iff_dist_tendsto_zero.1 hc'))))) (fun n => (key n).1.property_2) (hl.add hl') fun n => ?_
  exact (add_le_add ((hle n).trans (le_shift_height_function_weighted_sum_integrability N z _ _)) ((hle' n).trans (le_shift_height_function_weighted_sum_integrability N z _ _))).trans (key n).2

theorem quadratic_form_monotone_map_bound {M' : finite_strict_complete_distance.{0} K} (d : finite_strict_complete_distance.chain_transfer_class M M') (h : ξ.martingale_integrable) :
    (ξ.map_gen_x d).martingale_integrable ∧ filtered_ring_structure_witt_verschiebung_filtration N z ξ ≤ filtered_ring_structure_witt_verschiebung_filtration N (fun v => d.to_module_map (z v)) (ξ.map_gen_x d) := by
  obtain ⟨f, c, low, hc, hl, hle⟩ := approximation_by_shifted_elements N z h
  have key := fun n => (of_constant_process (Λ := Λ) (c n) (f n)).map_gen_x N z d
  refine limit_preserves_property_and_bound N _
    (((step_function_structure_entropy_decomposition_determinant.map_lipschitz_one (transfer_structure_embedding_tower_proportionality.map_gen_x d) (transfer_structure_embedding_tower_proportionality.preserves_val_complete_lattice_valuation_rank d) (transfer_structure_embedding_tower_proportionality.maps_top_to_top d)).continuous.tendsto ξ).comp hc)
    (fun n => (key n).1.property_2) hl fun n => (hle n).trans ((le_shift_height_function_weighted_sum_integrability N z _ _).trans (key n).2)

end height_function_weighted_sum_integrability
end matrix_step_filtration_foundations
end entropy_decomposition_determinant
