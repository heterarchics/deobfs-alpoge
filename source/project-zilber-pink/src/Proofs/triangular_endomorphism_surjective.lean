import Proofs.bounded_set_implication_chain
import Proofs.q_power_monotonicity_2

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.sieve_parameter_context
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework.E.structure_lt_m bounded_height_framework.E.global_zeta_properties
open bounded_height_framework.G (partition_block seminorm_structure)

section Frame
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {N : ℕ}

def triangular_add_endomorphism (u c : ι → ZMod N) : (seminorm_structure dep → ZMod N) →+ (seminorm_structure dep → ZMod N) where
  toFun v := fun
    | (β, false) => v (β, false) + c (G.partition_block.b_matrix_equality_from_gamma β) * v (β, true)
    | (β, true) => u (G.partition_block.b_matrix_equality_from_gamma β) * v (β, true)
  map_zero' := by
    funext α; rcases α with ⟨β, _ | _⟩ <;> simp
  map_add' v w := by
    funext α; rcases α with ⟨β, _ | _⟩ <;> simp <;> ring

theorem triangular_map_surjective_main_implication_chain_2 (u c : ι → ZMod N) (hu : ∀ l, IsUnit (u l)) :
    Function.Surjective (triangular_add_endomorphism (dep := dep) u c) := by
  intro w
  let x : partition_block dep → ZMod N := fun β => ((hu (G.partition_block.b_matrix_equality_from_gamma β)).unit⁻¹ : (ZMod N)ˣ) * w (β, true)
  refine ⟨fun
    | (β, false) => w (β, false) - c (G.partition_block.b_matrix_equality_from_gamma β) * x β
    | (β, true) => x β, ?_⟩
  funext α
  rcases α with ⟨β, _ | _⟩
  · show w (β, false) - c (G.partition_block.b_matrix_equality_from_gamma β) * x β + c (G.partition_block.b_matrix_equality_from_gamma β) * x β = w (β, false)
    ring
  · show u (G.partition_block.b_matrix_equality_from_gamma β) * (((hu (G.partition_block.b_matrix_equality_from_gamma β)).unit⁻¹ : (ZMod N)ˣ) * w (β, true)) = w (β, true)
    have h := Units.mul_inv_cancel_left (hu (G.partition_block.b_matrix_equality_from_gamma β)).unit (w (β, true))
    rw [IsUnit.unit_spec] at h
    exact h

theorem iterate_equals_triangular_map (q : ℕ) (algebraic_structure_data_centralizer_adjoin_approximation : ι → ℕ) (z : ι → ℤ) (E : seminorm_structure dep → saturation_set → ZMod N) (ω : saturation_set) :
    (fun α => modified_evaluation_map q algebraic_structure_data_centralizer_adjoin_approximation z E α ω) =
      triangular_add_endomorphism (fun l => (q : ZMod N) ^ algebraic_structure_data_centralizer_adjoin_approximation l) (fun l => (z l : ZMod N)) (fun α => E α ω) := by
  funext α; rcases α with ⟨β, _ | _⟩ <;> rfl

theorem main_result_87 : condition_f_frame_to_modular_transform := by
  intro _ ι _ _ dep N q _ algebraic_structure_data_centralizer_adjoin_approximation z E hq
  refine ⟨fun hE => ?_, fun y hy => ?_⟩
  · have hs := triangular_map_surjective_main_implication_chain_2 (dep := dep) (fun l => (q : ZMod N) ^ algebraic_structure_data_centralizer_adjoin_approximation l) (fun l => (z l : ZMod N))
      (fun l => hq.pow _)
    have := hE.comp (probabilistic_independence_bounds.surjective_add_hom_is_measurable _ hs)
    convert this using 1
    funext ω
    exact iterate_equals_triangular_map q algebraic_structure_data_centralizer_adjoin_approximation z E ω
  · funext α
    rcases α with ⟨β, _ | _⟩
    · funext ω
      show E (β, false) ω + ((0 : ι → ℤ) (G.partition_block.b_matrix_equality_from_gamma β) : ZMod N) * E (β, true) ω +
          y (G.partition_block.b_matrix_equality_from_gamma β) * ((q : ZMod N) ^ algebraic_structure_data_centralizer_adjoin_approximation (G.partition_block.b_matrix_equality_from_gamma β) * E (β, true) ω) =
        E (β, false) ω + (z (G.partition_block.b_matrix_equality_from_gamma β) : ZMod N) * E (β, true) ω
      rw [← hy]; simp; ring
    · rfl

end Frame

end bounded_height_framework.E.sieve_parameter_context
