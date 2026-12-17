module
public import Proofs.lattice_valuation_hom

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
namespace matrix_step_filtration_foundations
variable {K : Type} [Field K] [Infinite K] {Λ : chain_threshold_structure K} {M : finite_strict_complete_distance.{0} K}

abbrev martingale_type_via_monotone_linear_growth (Λ : chain_threshold_structure K) (M : finite_strict_complete_distance.{0} K) := step_function_structure_entropy_decomposition_determinant (transfer_structure_embedding_tower_proportionality Λ M)

namespace martingale_type_via_monotone_linear_growth
def box_sum_over_finite_set (ξ : martingale_type_via_monotone_linear_growth Λ M) (s : OnePoint K) : M.F := step_function_structure_entropy_decomposition_determinant.map_step_function (transfer_structure_embedding_tower_proportionality.ev s) (transfer_structure_embedding_tower_proportionality.elem_val_eq s) (transfer_structure_embedding_tower_proportionality.top_eval_is_top_complete_lattice_valuation_rank_3 s) ξ
theorem val_embed_sub_unit (S : M.Sub Unit) : val (transfer_structure_embedding_tower_proportionality.ring_hom_agreement_on_vanishing_elements Λ S) = val S :=
  (transfer_structure_embedding_tower_proportionality.elem_val_eq OnePoint.infty (transfer_structure_embedding_tower_proportionality.ring_hom_agreement_on_vanishing_elements Λ S)).symm
def ring_hom_agreement_on_vanishing_elements (Λ : chain_threshold_structure K) (z : M.F) : martingale_type_via_monotone_linear_growth Λ M :=
  step_function_structure_entropy_decomposition_determinant.map_step_function (⟨transfer_structure_embedding_tower_proportionality.ring_hom_agreement_on_vanishing_elements Λ, OrderHomClass.mono (transfer_structure_embedding_tower_proportionality.unit_submodule_bounded_lattice_hom Λ M)⟩ : M.Sub Unit →o transfer_structure_embedding_tower_proportionality Λ M) val_embed_sub_unit transfer_structure_embedding_tower_proportionality.map_sub_top_eq_top z
def derivation_image (s : OnePoint K) (z : M.F) (ξ : martingale_type_via_monotone_linear_growth Λ M) : ℝ := step_function_structure_entropy_decomposition_determinant.degree_integral_orthogonal_pair_lattice_steps (transfer_structure_embedding_tower_proportionality.derivation_image s z) ξ
def cyclic_vector_property_cartan_subalgebra_spectral (ξ : martingale_type_via_monotone_linear_growth Λ M) : ℝ≥0∞ := ∫⁻ a, transfer_structure_embedding_tower_proportionality.digit_weighted_with_piecewise_gamma (ξ.step a)
def martingale_integrable (ξ : martingale_type_via_monotone_linear_growth Λ M) : Prop := ξ.cyclic_vector_property_cartan_subalgebra_spectral ≠ ∞
def digit_weighted_with_piecewise_gamma (ξ : martingale_type_via_monotone_linear_growth Λ M) : ℝ := ξ.cyclic_vector_property_cartan_subalgebra_spectral.toReal
def filtered_ring_structure_witt_verschiebung_filtration (N : Finset (OnePoint K)) (z : OnePoint K → M.F) (ξ : martingale_type_via_monotone_linear_growth Λ M) : ℝ := ∑ v ∈ N, derivation_image v (z v) ξ - ξ.digit_weighted_with_piecewise_gamma
def hom {N : finite_strict_complete_distance.{0} K} (φ : M.tomatroid_structure_entropy_decomposition_determinant_4.Hom N.tomatroid_structure_entropy_decomposition_determinant_4)
    (hφ : ∀ A : M.Sub Unit, finite_strict_complete_distance.theta_log_map (M := N) (φ.app Unit A) = finite_strict_complete_distance.theta_log_map A) (ξ : martingale_type_via_monotone_linear_growth Λ M) : martingale_type_via_monotone_linear_growth Λ N :=
  step_function_structure_entropy_decomposition_determinant.map_step_function (transfer_structure_embedding_tower_proportionality.hom φ hφ) (transfer_structure_embedding_tower_proportionality.integral_elem_maps_into_valuation_subring φ hφ) (transfer_structure_embedding_tower_proportionality.hom_preserves_top φ hφ) ξ
def gamma_order_equiv [DecidableEq K] (γ : GL (Fin 2) K) (ξ : martingale_type_via_monotone_linear_growth Λ M) : martingale_type_via_monotone_linear_growth Λ M :=
  step_function_structure_entropy_decomposition_determinant.map_step_function (transfer_structure_embedding_tower_proportionality.gamma_order_equiv γ).toOrderEmbedding.toOrderHom (transfer_structure_embedding_tower_proportionality.gamma_equiv_preserves_val γ) (transfer_structure_embedding_tower_proportionality.gamma_order_equiv γ).map_top ξ
def main_conclusion_under_induction (ξ : martingale_type_via_monotone_linear_growth Λ M) : martingale_type_via_monotone_linear_growth Λ M := step_function_structure_entropy_decomposition_determinant.map_step_function transfer_structure_embedding_tower_proportionality.main_conclusion_under_induction.toOrderEmbedding.toOrderHom transfer_structure_embedding_tower_proportionality.up_one_equiv_preserves_val transfer_structure_embedding_tower_proportionality.main_conclusion_under_induction.map_top ξ
def map_gen_x {N : finite_strict_complete_distance.{0} K} (d : finite_strict_complete_distance.chain_transfer_class M N) (ξ : martingale_type_via_monotone_linear_growth Λ M) : martingale_type_via_monotone_linear_growth Λ N :=
  step_function_structure_entropy_decomposition_determinant.map_step_function (transfer_structure_embedding_tower_proportionality.map_gen_x d) (transfer_structure_embedding_tower_proportionality.preserves_val_complete_lattice_valuation_rank d) (transfer_structure_embedding_tower_proportionality.maps_top_to_top d) ξ
end martingale_type_via_monotone_linear_growth
theorem step_function_structure_matrix_step_filtration_foundations.gen_step_degree_property (c : step_function_structure_matrix_step_filtration_foundations M) (Λ : chain_threshold_structure K) (f : ℕ) : step_function_props fun a => transfer_structure_embedding_tower_proportionality.gen Λ f (c.step a) (c.deg a) := by
  have ring_hom_agreement_on_vanishing_elements : ∀ S (h : (integral_element_structure.const S : integral_element_structure M).bdd_above_condition), transfer_structure_embedding_tower_proportionality.gen Λ f _ h = transfer_structure_embedding_tower_proportionality.ring_hom_agreement_on_vanishing_elements Λ S := fun S _ =>
    transfer_structure_embedding_tower_proportionality.ext fun _ => integral_element_structure.const_eq_set S _
  let F : integral_element_structure M → transfer_structure_embedding_tower_proportionality Λ M := fun x => ⨆ (y : integral_element_structure M) (hy : y.bdd_above_condition) (_ : y ≤ x), transfer_structure_embedding_tower_proportionality.gen Λ f y hy
  have hF : ∀ x hx, F x = transfer_structure_embedding_tower_proportionality.gen Λ f x hx := fun x hx => le_antisymm
    (iSup_le fun _ => iSup_le fun _ => iSup_le fun h s => integral_element_structure.monotone_in_height_filtration_winding_number_lattice h _)
    (le_iSup_of_le x (le_iSup_of_le hx (le_iSup_of_le le_rfl le_rfl)))
  convert c.monotone_map_preserves_step F
    (fun x y hxy => iSup_mono fun _ => iSup_mono fun _ => iSup_mono' fun h => ⟨h.trans hxy, le_rfl⟩)
    (by rw [hF (integral_element_structure.const ⊤) (c.low.choose_spec ▸ c.deg _), ring_hom_agreement_on_vanishing_elements, transfer_structure_embedding_tower_proportionality.map_sub_top_eq_top])
    (by rw [hF (integral_element_structure.const ⊥) (c.high.choose_spec ▸ c.deg _), ring_hom_agreement_on_vanishing_elements, transfer_structure_embedding_tower_proportionality.map_sub_bot_eq_bot]) using 2 with a
  exact (hF _ (c.deg a)).symm
def step_function_structure_matrix_step_filtration_foundations.martingale_from_chain (c : step_function_structure_matrix_step_filtration_foundations M) (Λ : chain_threshold_structure K) (f : ℕ) : martingale_type_via_monotone_linear_growth Λ M := (c.gen_step_degree_property Λ f).to_module_map

end matrix_step_filtration_foundations
end entropy_decomposition_determinant
