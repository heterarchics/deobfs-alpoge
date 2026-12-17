module

public import Proofs.affine_fiber_count_bounds
public import Proofs.size_index_type_instances
import Proofs.nonempty_solution_fiber
import Proofs.gaussian_measure_transforms

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber
open ProbabilityTheory MeasureTheory
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def softplus_gaussian_expectation (σ β β' : ℝ) : ℝ := ∫ z, Real.exp (max (σ * z + β) β') ∂gaussianReal 0 1

def gaussian_tail_probability_indexed_norm_entropy_fiber (σ b : ℝ) : ℝ := (gaussianReal 0 1).real {z | b ≤ σ * z}

namespace gaussian_convexity_structure
variable {r : finite_generation_bound E E} (h : gaussian_convexity_structure r) (ρ : relation_data_indexed_norm_entropy_fiber r)
include h

theorem rel_single_vector (e : E) (b : ℝ) :
    ρ.M.rel (ρ.index_var e b ⟨0, 0⟩) (ρ.K ⟨0, 0⟩) = ENNReal.ofReal (gaussian_tail_probability_indexed_norm_entropy_fiber ‖e‖ b) := by
  obtain ⟨W⟩ := gaussian_measure_step_approximation.nonempty_gaussian_measure_step_approximation h ρ
  rw [← gaussian_measure_step_approximation.eq_rel_ENNReal h ρ, ← gaussian_measure_step_approximation.real_on_Ici_equals h W,
    gaussian_measure_step_approximation.gaussian_is_scaled_standard h W, gaussian_tail_probability_indexed_norm_entropy_fiber, measureReal_def, measureReal_def,
    Measure.map_apply (by fun_prop) measurableSet_Ici]
  rfl

theorem rel_two_vectors_infimum (ξ η : E) {p q s : ℝ} (hp : p ^ 2 = ‖ξ‖ ^ 2) (hq : p * q = inner ℝ ξ η)
    (hs : q ^ 2 + s ^ 2 = ‖η‖ ^ 2) (a b : ℝ) :
    ρ.M.rel (ρ.index_var ξ a ⟨0, 0⟩ ⊓ ρ.index_var η b ⟨0, 0⟩) (ρ.K ⟨0, 0⟩) =
      ENNReal.ofReal (bivariate_gaussian_probability p q s a b) := by
  obtain ⟨W⟩ := gaussian_measure_step_approximation.nonempty_gaussian_measure_step_approximation h ρ
  have hξ := gaussian_measure_step_approximation.lower_bound_K ρ ξ a ⟨0, 0⟩
  have hη := gaussian_measure_step_approximation.lower_bound_K ρ η b ⟨0, 0⟩
  have hfin := ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨gaussian_measure_step_approximation.rel_finite h ρ ξ a 0,
    gaussian_measure_step_approximation.rel_finite h ρ η b 0⟩) (gaussian_measure_step_approximation.rel_modular_identity_submodule_relation_properties hξ hη ▸ le_add_self)
  rw [← ENNReal.ofReal_toReal hfin, ← gaussian_measure_step_approximation.read_val_eq_rel_toReal W (le_inf hξ hη)
    (inf_le_left.trans (gaussian_measure_step_approximation.fiber_count_zero_upper_bound ρ ξ a 0)),
    ← gaussian_measure_step_approximation.gaussian_step_infimum h W, ← step_function_structure_entropy_decomposition_determinant.joint_cdf_quadrant_formula,
    gaussian_measure_step_approximation.gaussian_product_decomposition_identity h W ξ η hp hq hs,
    gaussian_triangular_measure, bivariate_gaussian_probability, measureReal_def, measureReal_def,
    Measure.map_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici)]
  rfl

theorem kernel_swap_bool_unit (ξ : E) (β β' : ℝ) :
    r.ones_matrix (fun _ : Unit => ⟨0, 0⟩) (fun o : Bool => if o then ⟨ξ, β⟩ else ⟨0, β'⟩) =
      softplus_gaussian_expectation ‖ξ‖ β β' := by
  obtain ⟨ρ'⟩ := matrix_norm_structure_indexed_norm_entropy_fiber.nonempty_solution_set_indexed_norm_entropy_fiber r
  obtain ⟨W⟩ := gaussian_measure_step_approximation.nonempty_gaussian_measure_step_approximation h ρ'
  have key := ρ'.rel_high_low_eq_n (fun o : Bool => if o then (⟨ξ, β⟩ : Tag E) else ⟨0, β'⟩)
    (fun _ : Unit => (⟨0, 0⟩ : Tag E))
  simp only [relation_data_indexed_norm_entropy_fiber.high, relation_data_indexed_norm_entropy_fiber.low, Fintype.univ_bool, univ_unique, sup_insert, sup_singleton,
    inf_singleton, Function.comp_apply, ite_true, Bool.false_eq_true, ite_false,
    gaussian_measure_step_approximation.rel_U_join_U_K_zero_integral h W, gaussian_measure_step_approximation.gaussian_is_scaled_standard h W] at key
  rw [lintegral_map (by fun_prop) (by fun_prop)] at key
  rw [softplus_gaussian_expectation, integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => (Real.exp_pos _).le)
    (by fun_prop), key, ENNReal.toReal_ofReal (by unfold matrix_norm_structure_indexed_norm_entropy_fiber.ones_matrix; positivity)]

theorem kernel_swap_unit_bool (ζ : E) (β β' : ℝ) :
    r.ones_matrix (fun o : Bool => if o then ⟨ζ, -β⟩ else ⟨0, -β'⟩) (fun _ : Unit => ⟨0, 0⟩) =
      softplus_gaussian_expectation ‖ζ‖ β β' := by
  rw [← h.swap_parity_below_bound.kernel_swap_bool_unit ζ β β', matrix_norm_structure_indexed_norm_entropy_fiber.ones_matrix, matrix_norm_structure_indexed_norm_entropy_fiber.ones_matrix]
  erw [matrix_norm_structure_indexed_norm_entropy_fiber.rmk_dual_spec]
  congr 2 <;> funext o <;> first | rfl | (cases o <;> simp [Tag.neg_2])

end gaussian_convexity_structure
end entropy_decomposition_determinant.indexed_norm_entropy_fiber
