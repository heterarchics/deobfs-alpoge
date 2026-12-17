import Proofs.bounded_set_implication_chain
import Proofs.q_power_monotonicity

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.scale_params
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework.E.homogeneous_eval_membership_relation bounded_height_framework.E.global_zeta_properties
open bounded_height_framework.G (partition_block solution_structure_valuation_derivation_core)

section Frame
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {N : ℕ}

def triangular_add_endomorphism (u c : ι → ZMod N) : (solution_structure_valuation_derivation_core dep → ZMod N) →+ (solution_structure_valuation_derivation_core dep → ZMod N) where
  toFun v := fun
    | (β, false) => v (β, false) + c (G.partition_block.fst_2 β) * v (β, true)
    | (β, true) => u (G.partition_block.fst_2 β) * v (β, true)
  map_zero' := by
    funext α; rcases α with ⟨β, _ | _⟩ <;> simp
  map_add' v w := by
    funext α; rcases α with ⟨β, _ | _⟩ <;> simp <;> ring

theorem triangular_map_surjective_main_implication_chain_2 (u c : ι → ZMod N) (hu : ∀ l, IsUnit (u l)) :
    Function.Surjective (triangular_add_endomorphism (dep := dep) u c) := by
  intro w
  let x : partition_block dep → ZMod N := fun β => ((hu (G.partition_block.fst_2 β)).unit⁻¹ : (ZMod N)ˣ) * w (β, true)
  refine ⟨fun
    | (β, false) => w (β, false) - c (G.partition_block.fst_2 β) * x β
    | (β, true) => x β, ?_⟩
  funext α
  rcases α with ⟨β, _ | _⟩
  · show w (β, false) - c (G.partition_block.fst_2 β) * x β + c (G.partition_block.fst_2 β) * x β = w (β, false)
    ring
  · show u (G.partition_block.fst_2 β) * (((hu (G.partition_block.fst_2 β)).unit⁻¹ : (ZMod N)ˣ) * w (β, true)) = w (β, true)
    have h := Units.mul_inv_cancel_left (hu (G.partition_block.fst_2 β)).unit (w (β, true))
    rw [IsUnit.unit_spec] at h
    exact h

theorem iterate_equals_triangular_map (q : ℕ) (algebraic_structure_data_centralizer_adjoin_approximation : ι → ℕ) (z : ι → ℤ) (E : solution_structure_valuation_derivation_core dep → product_finite_type → ZMod N) (ω : product_finite_type) :
    (fun α => modified_evaluation_map q algebraic_structure_data_centralizer_adjoin_approximation z E α ω) =
      triangular_add_endomorphism (fun l => (q : ZMod N) ^ algebraic_structure_data_centralizer_adjoin_approximation l) (fun l => (z l : ZMod N)) (fun α => E α ω) := by
  funext α; rcases α with ⟨β, _ | _⟩ <;> rfl

theorem modular_transform_property_from_frame_conditions : implication_single_hypothesis_b := by
  intro _ ι _ _ dep N q _ algebraic_structure_data_centralizer_adjoin_approximation z E hq
  refine ⟨fun hE => ?_, fun y hy => ?_⟩
  · have hs := triangular_map_surjective_main_implication_chain_2 (dep := dep) (fun l => (q : ZMod N) ^ algebraic_structure_data_centralizer_adjoin_approximation l) (fun l => (z l : ZMod N))
      (fun l => hq.pow _)
    have := hE.comp (probabilistic_independence_bounds.surj_hom_preserves_independence _ hs)
    convert this using 1
    funext ω
    exact iterate_equals_triangular_map q algebraic_structure_data_centralizer_adjoin_approximation z E ω
  · funext α
    rcases α with ⟨β, _ | _⟩
    · funext ω
      show E (β, false) ω + ((0 : ι → ℤ) (G.partition_block.fst_2 β) : ZMod N) * E (β, true) ω +
          y (G.partition_block.fst_2 β) * ((q : ZMod N) ^ algebraic_structure_data_centralizer_adjoin_approximation (G.partition_block.fst_2 β) * E (β, true) ω) =
        E (β, false) ω + (z (G.partition_block.fst_2 β) : ZMod N) * E (β, true) ω
      rw [← hy]; simp; ring
    · rfl

end Frame

end bounded_height_framework.E.scale_params
