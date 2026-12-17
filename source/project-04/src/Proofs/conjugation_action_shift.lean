import Proofs.bounded_set_implication_chain
import Proofs.q_power_monotonicity
import Proofs.triangular_endomorphism_surjective

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.ultrafilter_limit_structure_reduction_valuation_roth
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework.E.homogeneous_eval_membership_relation bounded_height_framework.E.compatible_shift_sequences
open bounded_height_framework.G (partition_block dimension_parameters)

theorem conjugation_action_identity_main_implication_chain_2 {Γ : Type} (g h : exists_renaming_subgroup) (X : product_finite_type → Γ) : loc_rename (g * h * g⁻¹) (loc_rename g X) = loc_rename g (loc_rename h X) := by
  funext ω
  show X (g.1.symm ((g * h * g⁻¹).1.symm ω)) = X (h.1.symm (g.1.symm ω))
  congr 1
  rw [Equiv.symm_apply_eq, Equiv.symm_apply_eq]
  simp [Equiv.Perm.mul_apply, Equiv.Perm.inv_def]

theorem prop_a_implies_localization_shift_property : implication_single_hypothesis_a := by
  intro trivial_opaque_structure_instance A d n ι _ _ S dep F z g y e p p' m hloc hoff h_approx_cond_2
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h_component, witness_p, h_instance, -⟩ := trivial_opaque_structure_instance.var
  obtain ⟨B, hB, hP⟩ := h_approx_cond_2
  refine ⟨B, hB, fun P h_meromorphic_entries theta_in_nonunits E hE => ?_⟩
  have h_witt_in_filter := h_component _ (transformed_process g F) (G.derivation_wronskian_property_transfer dep z F) _ p p' (witness_p _ F E p hE hloc g) hoff
  let Φ := triangular_add_endomorphism (dep := dep) (N := (P : ℕ) ^ n) (fun _ => 1) (fun l => ((-z l : ℤ) : ZMod ((P : ℕ) ^ n)))
  have hΦ : Function.Surjective Φ := triangular_map_surjective_main_implication_chain_2 _ _ fun _ => isUnit_one
  have hcast : ∀ ω, Φ (fun α => ((G.derivation_wronskian_property_transfer dep z F α ω : ℤ) : ZMod ((P : ℕ) ^ n))) =
      fun α => ((F α ω : ℤ) : ZMod ((P : ℕ) ^ n)) := by
    intro ω
    funext α
    rcases α with ⟨β, _ | _⟩
    · show (((F (β, false) + z (G.partition_block.fst_2 β) • F (β, true)) ω : ℤ) : ZMod ((P : ℕ) ^ n)) +
          ((-z (G.partition_block.fst_2 β) : ℤ) : ZMod ((P : ℕ) ^ n)) * ((F (β, true) ω : ℤ) : ZMod ((P : ℕ) ^ n)) =
        ((F (β, false) ω : ℤ) : ZMod ((P : ℕ) ^ n))
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      ring
    · show (1 : ZMod ((P : ℕ) ^ n)) * ((F (β, true) ω : ℤ) : ZMod ((P : ℕ) ^ n)) = ((F (β, true) ω : ℤ) : ZMod ((P : ℕ) ^ n))
      exact one_mul _
  obtain ⟨w, hw, hd⟩ := hP P h_meromorphic_entries theta_in_nonunits _ (h_instance _ (G.derivation_wronskian_property_transfer dep z F) (fun α => loc_rename g (E α)) (p + p') F Φ h_witt_in_filter hΦ hcast)
  refine ⟨g⁻¹ • w, fun h hh => ?_, ?_⟩
  · have hk : (g * h * g⁻¹) • w = w := by
      refine hw _ fun β => ?_
      funext ω
      show Φ (fun α => loc_rename g (E α) ((g * h * g⁻¹).1.symm ω)) β = Φ (fun α => loc_rename g (E α) ω) β
      refine congrArg (fun v => Φ v β) (funext fun α => ?_)
      exact congrFun ((conjugation_action_identity_main_implication_chain_2 g h (E α)).trans (congrArg (loc_rename g) (hh α))) ω
    rw [← mul_smul, show h * g⁻¹ = g⁻¹ * (g * h * g⁻¹) by group, mul_smul, hk]
  · rw [show A.res_functorial_map P (g⁻¹ • y) = g⁻¹ • A.res_functorial_map P y from adelic_structure.equivariant_under_to P g⁻¹ y, _root_.dist_smul]
    exact hd

end bounded_height_framework.E.ultrafilter_limit_structure_reduction_valuation_roth
