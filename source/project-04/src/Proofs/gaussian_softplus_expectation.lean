module

public import Proofs.affine_fiber_count_bounds
public import Proofs.size_index_type_instances
import Proofs.norm_entropy_fiber_nonempty
import Proofs.gaussian_measure_scaling

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber
open ProbabilityTheory MeasureTheory
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def softplus_gaussian_expectation (σ β β' : ℝ) : ℝ := ∫ z, Real.exp (max (σ * z + β) β') ∂gaussianReal 0 1

def gaussian_tail_probability_indexed_norm_entropy_fiber (σ b : ℝ) : ℝ := (gaussianReal 0 1).real {z | b ≤ σ * z}

namespace gaussian_space_structure
variable {r : finite_gen_and_algebraic_trivial E E} (h : gaussian_space_structure r) (ρ : relation_data_indexed_norm_entropy_fiber r)
include h

theorem rel_measure_single_element (e : E) (b : ℝ) :
    ρ.M.rel (ρ.color_indicator e b ⟨0, 0⟩) (ρ.K ⟨0, 0⟩) = ENNReal.ofReal (gaussian_tail_probability_indexed_norm_entropy_fiber ‖e‖ b) := by
  obtain ⟨W⟩ := gaussian_measure_step_approximation.gaussian_measure_type_nonempty h ρ
  rw [← gaussian_measure_step_approximation.rel_measure_of_real_eq h, ← gaussian_measure_step_approximation.real_Ici_equals h W, gaussian_measure_step_approximation.gaussian_marginal_is_scaled_standard,
    map_measureReal_apply (by fun_prop) measurableSet_Ici]
  rfl

theorem rel_measure_two_element_gram_schmidt (ξ η : E) {p q s : ℝ} (hp : p ^ 2 = ‖ξ‖ ^ 2) (hq : p * q = inner ℝ ξ η)
    (hs : q ^ 2 + s ^ 2 = ‖η‖ ^ 2) (a b : ℝ) :
    ρ.M.rel (ρ.color_indicator ξ a ⟨0, 0⟩ ⊓ ρ.color_indicator η b ⟨0, 0⟩) (ρ.K ⟨0, 0⟩) = ENNReal.ofReal (bivariate_gaussian_probability p q s a b) := by
  obtain ⟨W⟩ := gaussian_measure_step_approximation.gaussian_measure_type_nonempty h ρ
  have corner := step_function_structure_entropy_decomposition_determinant.pair_measure_quadrant_formula (gaussian_measure_step_approximation.step_three h W ξ) (gaussian_measure_step_approximation.step_three h W η) a b
  rw [gaussian_measure_step_approximation.gaussian_kernel_decomposition h W ξ η hp hq hs, gaussian_measure_step_approximation.gaussian_step_infimum_formula, gaussian_measure_step_approximation.read_val_equals_rel_toReal W
      (le_inf (gaussian_measure_step_approximation.lower_bound_gaussian_measure_step_approximation ρ _ _ _) (gaussian_measure_step_approximation.lower_bound_gaussian_measure_step_approximation ρ _ _ _)) (inf_le_left.trans (gaussian_measure_step_approximation.fiber_count_zero_upper_bound ρ _ _ _)),
    gaussian_triangular_measure, map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici)] at corner
  rw [← ENNReal.ofReal_toReal (ne_top_of_le_ne_top (gaussian_measure_step_approximation.rel_finite h ρ ξ a 0)
    (ρ.M.rel_mono_left_modular_lattice_metric_2 inf_le_left _)), ← corner]
  rfl

theorem forward_formula (ξ : E) (β β' : ℝ) :
    r.ones_matrix (fun _ : Unit => ⟨0, 0⟩) (fun o : Bool => if o then ⟨ξ, β⟩ else ⟨0, β'⟩) = softplus_gaussian_expectation ‖ξ‖ β β' := by
  obtain ⟨ρ⟩ := r.nonempty_indexed_norm_entropy_fiber
  obtain ⟨W⟩ := gaussian_measure_step_approximation.gaussian_measure_type_nonempty h ρ
  have len := ρ.rel_high_low_eq (fun o : Bool => if o then ⟨ξ, β⟩ else ⟨0, β'⟩) fun _ : Unit => ⟨0, 0⟩
  have high : ρ.high (fun o : Bool => if o then ⟨ξ, β⟩ else ⟨0, β'⟩) = ρ.U ⟨ξ, β⟩ ⊔ ρ.U ⟨0, β'⟩ := by
    simp [relation_data_indexed_norm_entropy_fiber.high]
  have low : ρ.low (fun _ : Unit => ⟨0, 0⟩) = ρ.K ⟨0, 0⟩ := by simp [relation_data_indexed_norm_entropy_fiber.low]
  rw [high, low, gaussian_measure_step_approximation.rel_max_exp_integral h W, gaussian_measure_step_approximation.gaussian_marginal_is_scaled_standard, lintegral_map (by fun_prop) (by fun_prop)] at len
  rw [softplus_gaussian_expectation, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => (Real.exp_pos _).le) (by fun_prop), len]
  exact (ENNReal.toReal_ofReal (NNReal.coe_nonneg _)).symm

theorem reverse_formula (ζ : E) (β β' : ℝ) :
    r.ones_matrix (fun o : Bool => if o then ⟨ζ, -β⟩ else ⟨0, -β'⟩) (fun _ : Unit => ⟨0, 0⟩) = softplus_gaussian_expectation ‖ζ‖ β β' := by
  rw [← h.rmk_dual.forward_formula]
  refine congrArg NNReal.toReal (Eq.trans ?_ (r.rmk_dual_spec _ _ _).symm)
  congr 1
  · funext o
    cases o <;> rfl
  · funext _
    simp [Tag.rel_neg_x]

end gaussian_space_structure
end entropy_decomposition_determinant.indexed_norm_entropy_fiber
