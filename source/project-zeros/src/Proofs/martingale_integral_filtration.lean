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

abbrev martingale_type_via_monotone_linear_growth (Λ : chain_threshold_structure K) (M : finite_strict_complete_distance.{0} K) := step_function_structure_entropy_decomposition_determinant (type_c Λ M)

namespace martingale_type_via_monotone_linear_growth
def support_pair (ξ : martingale_type_via_monotone_linear_growth Λ M) (s : OnePoint K) : M.F := step_function_structure_entropy_decomposition_determinant.map_step_function (type_c.ev s) (type_c.elem_val_eq s) (type_c.top_eval_is_top_complete_lattice_valuation_rank_3 s) ξ
theorem val_embed_sub_unit (S : M.Sub Unit) : val (type_c.c_of_sub_eval Λ S) = val S :=
  (type_c.elem_val_eq OnePoint.infty (type_c.c_of_sub_eval Λ S)).symm
def c_of_sub_eval (Λ : chain_threshold_structure K) (z : M.F) : martingale_type_via_monotone_linear_growth Λ M :=
  step_function_structure_entropy_decomposition_determinant.map_step_function (⟨type_c.c_of_sub_eval Λ, OrderHomClass.mono (type_c.unit_submodule_bounded_lattice_hom Λ M)⟩ : M.Sub Unit →o type_c Λ M) val_embed_sub_unit type_c.map_sub_top_eq_top z
def lipschitz_extension (s : OnePoint K) (z : M.F) (ξ : martingale_type_via_monotone_linear_growth Λ M) : ℝ := step_function_structure_entropy_decomposition_determinant.degree_integral_orthogonal_pair_lattice_steps (type_c.lipschitz_extension s z) ξ
def residual_half_max (ξ : martingale_type_via_monotone_linear_growth Λ M) : ℝ≥0∞ := ∫⁻ a, type_c.sup_value (ξ.step a)
def martingale_integrable (ξ : martingale_type_via_monotone_linear_growth Λ M) : Prop := ξ.residual_half_max ≠ ∞
def sup_value (ξ : martingale_type_via_monotone_linear_growth Λ M) : ℝ := ξ.residual_half_max.toReal
def divisibility_relation (N : Finset (OnePoint K)) (z : OnePoint K → M.F) (ξ : martingale_type_via_monotone_linear_growth Λ M) : ℝ := ∑ v ∈ N, lipschitz_extension v (z v) ξ - ξ.sup_value
def hom {N : finite_strict_complete_distance.{0} K} (φ : M.tomatroid_structure_entropy_decomposition_determinant_4.Hom N.tomatroid_structure_entropy_decomposition_determinant_4)
    (hφ : ∀ A : M.Sub Unit, finite_strict_complete_distance.is_pow_of_succ (M := N) (φ.app Unit A) = finite_strict_complete_distance.is_pow_of_succ A) (ξ : martingale_type_via_monotone_linear_growth Λ M) : martingale_type_via_monotone_linear_growth Λ N :=
  step_function_structure_entropy_decomposition_determinant.map_step_function (type_c.hom φ hφ) (type_c.hom_preserves_val_complete_lattice_valuation_rank_3 φ hφ) (type_c.hom_preserves_top φ hφ) ξ
def gamma_order_equiv [DecidableEq K] (γ : GL (Fin 2) K) (ξ : martingale_type_via_monotone_linear_growth Λ M) : martingale_type_via_monotone_linear_growth Λ M :=
  step_function_structure_entropy_decomposition_determinant.map_step_function (type_c.gamma_order_equiv γ).toOrderEmbedding.toOrderHom (type_c.gamma_equiv_preserves_val γ) (type_c.gamma_order_equiv γ).map_top ξ
def up_one_order_equiv (ξ : martingale_type_via_monotone_linear_growth Λ M) : martingale_type_via_monotone_linear_growth Λ M := step_function_structure_entropy_decomposition_determinant.map_step_function type_c.up_one_order_equiv.toOrderEmbedding.toOrderHom type_c.up_one_equiv_preserves_val type_c.up_one_order_equiv.map_top ξ
def map_gen_x {N : finite_strict_complete_distance.{0} K} (d : finite_strict_complete_distance.chain_transfer_class M N) (ξ : martingale_type_via_monotone_linear_growth Λ M) : martingale_type_via_monotone_linear_growth Λ N :=
  step_function_structure_entropy_decomposition_determinant.map_step_function (type_c.map_gen_x d) (type_c.preserves_val_complete_lattice_valuation_rank d) (type_c.maps_top_to_top d) ξ
end martingale_type_via_monotone_linear_growth
theorem step_function_structure_matrix_step_filtration_foundations.gen_step_degree_property (c : step_function_structure_matrix_step_filtration_foundations M) (Λ : chain_threshold_structure K) (f : ℕ) : step_function_props fun a => type_c.gen Λ f (c.step a) (c.deg a) := by
  have c_of_sub_eval : ∀ S (h : (integral_element_structure.const S : integral_element_structure M).bdd_above_condition), type_c.gen Λ f _ h = type_c.c_of_sub_eval Λ S := fun S _ =>
    type_c.ext fun _ => integral_element_structure.const_eq_set S _
  let F : integral_element_structure M → type_c Λ M := fun x => ⨆ (y : integral_element_structure M) (hy : y.bdd_above_condition) (_ : y ≤ x), type_c.gen Λ f y hy
  have hF : ∀ x hx, F x = type_c.gen Λ f x hx := fun x hx => le_antisymm
    (iSup_le fun _ => iSup_le fun _ => iSup_le fun h s => integral_element_structure.monotone_in_height_filtration_winding_number_lattice h _)
    (le_iSup_of_le x (le_iSup_of_le hx (le_iSup_of_le le_rfl le_rfl)))
  convert c.monotone_map_preserves_step F
    (fun x y hxy => iSup_mono fun _ => iSup_mono fun _ => iSup_mono' fun h => ⟨h.trans hxy, le_rfl⟩)
    (by rw [hF (integral_element_structure.const ⊤) (c.low.choose_spec ▸ c.deg _), c_of_sub_eval, type_c.map_sub_top_eq_top])
    (by rw [hF (integral_element_structure.const ⊥) (c.high.choose_spec ▸ c.deg _), c_of_sub_eval, type_c.map_sub_bot_eq_bot]) using 2 with a
  exact (hF _ (c.deg a)).symm
def step_function_structure_matrix_step_filtration_foundations.martingale_from_chain (c : step_function_structure_matrix_step_filtration_foundations M) (Λ : chain_threshold_structure K) (f : ℕ) : martingale_type_via_monotone_linear_growth Λ M := (c.gen_step_degree_property Λ f).to_module_map

end matrix_step_filtration_foundations
end entropy_decomposition_determinant
