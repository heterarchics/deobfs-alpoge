import Proofs.cone_iterate_frames
import Proofs.cone_fundamental_theorem
import Proofs.main_bundle
import Proofs.ackermann_height_bound
import Proofs.computable_iterated_composition
import Proofs.injective_embedding_height
import Proofs.lift_height_bound
import Proofs.valuation_ring_lifting
import Proofs.combined_bounds_final_main
import Proofs.valuation_subring_transcendence_3
import Proofs.poly_height_transcendence

namespace bounded_height_framework.transcendence_height_bounds

open V.algebraic_independence_bounding height_bound_conjectures_2 height_bound_conjectures_2.reduction_axioms

theorem eleven_fold_iterate_satisfies_approximation {G₀ G : ℕ → ℕ} (h₀ : good_function_structure_probabilistic_independence_bounds G) (h_subfield_le : ∀ b, G₀ b ≤ G b) (v : height_bound_valuation_framework.height_bound_mL_over_d_variant G₀) :
    lift_chain_structure (iterated_99_composition^[11] G) fun H => main_height_inequality_transcendence_height_bounds_2 H ∧ parametric_height_inequality H := by
  have t := hypotheses_imply_conclusion (h₀.iterate_f_omega_is_fast_growing 3) fun _ h => triple_lift_preserves_property_holds _ _ ⟨h₀, h⟩
  have le := fun b => ((h_subfield_le b).trans (h₀.iterate_f_omega_monotone 0 3 b)).trans ((h₀.iterate_f_omega_is_fast_growing 3).G_le_f_omega b)
  have h_iterate_expand : ∀ f : (ℕ → ℕ) → ℕ → ℕ, f^[11] G = f (f (f (f (f (f (f (f (f^[3] G)))))))) := fun _ => rfl
  rw [h_iterate_expand]
  generalize iterated_99_composition (iterated_99_composition^[3] G) = H at t le
  have h₄ := t.good
  have h₈ := h₄.iterated_99_composition.iterated_99_composition.iterated_99_composition.iterated_99_composition
  have up := fun b => (((h₄.G_le_f_omega b).trans (h₄.iterated_99_composition.G_le_f_omega b)).trans (h₄.iterated_99_composition.iterated_99_composition.G_le_f_omega b)).trans
    (h₄.iterated_99_composition.iterated_99_composition.iterated_99_composition.G_le_f_omega b)
  have small := Cone.cone_iterate_bound t reduction_axioms.seq_elem Cone.seq_elem
  have f_is_additive := (((t.f_is_additive.next h₄).next h₄.iterated_99_composition).next h₄.iterated_99_composition.iterated_99_composition).next h₄.iterated_99_composition.iterated_99_composition.iterated_99_composition
  generalize iterated_99_composition (iterated_99_composition (iterated_99_composition (iterated_99_composition H))) = K at h₈ up small f_is_additive
  have pointwise_sum_lift := h₈.lift_induction_step 0 fun _ h => height_bound_from_lift_instance G₀ _ _ (fun b => (le b).trans (up b)) h (f_is_additive.at h₈ 0) v
  have joint_filter := h₈.lift_induction_step 1 fun _ h => lifting_implies_power_lifting_transcendence_height_bounds_2_2 _ _ h (f_is_additive.at h₈ 1) (small.at h₈ 1)
  have holds_quadratic_form_packing_bounds := (h₈.lift_induction_step 2 fun _ h => combined_bounds_implies_final_main _ _ h (pointwise_sum_lift.at h₈ 2) (joint_filter.at h₈ 2)).next h₈
  have h₉ := h₈.iterated_99_composition
  have h_witness_at_zero := (f_is_additive.next h₈).at h₉ 0
  have tr := h₉.iterated_99_composition.lift_induction_step 0 fun _ h => final_target_from_all_transcendence_height_bounds_2_2 _ _ _ h₉ h h_witness_at_zero
    (inst_transcendence_height_bounds_2 _ _ (opaque_prop_chain_3_instance t.lift t.etale t.dual t.ext _ h₉ h_witness_at_zero)) (holds_quadratic_form_packing_bounds.at h₉ 0)
  exact fun H' h => ⟨((holds_quadratic_form_packing_bounds.next h₉).next h₉.iterated_99_composition) H' h, (tr.next h₉.iterated_99_composition) H' h⟩

theorem multinomial_color_sum : equal_sums_powers_main := by
  have eq : const = iterated_99_composition^[11] height_bound_valuation_framework.iterated_triple_composition_b := by
    rw [const, height_bound_valuation_framework.iterated_triple_composition_b, V.height_bound_framework_2.iterated_ackermann_composition, ← Function.iterate_add_apply,
      ← Function.iterate_add_apply]
  have all : ∀ G : ℕ → ℕ, Computable G → ∀ i, Computable (iterated_99_composition^[i] G) := fun G hG i => by
    induction i with
    | zero => exact hG
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact computability_preservation_result _ ih
  have h := eleven_fold_iterate_satisfies_approximation (G := height_bound_valuation_framework.iterated_triple_composition_b) (diophantine_approximation_bounds.reduction_axioms.iterated_operator_height_bounds.def_convergent_sequence_b_holds.1.iterate_f_omega_is_fast_growing 3) (fun _ => le_rfl)
    height_bound_valuation_framework.multinomial_color_sum.2.2.1
  rw [equal_sums_powers_main, eq]
  exact ⟨all _ height_bound_valuation_framework.multinomial_color_sum.2.1 11, h _ fun _ => le_rfl⟩

end bounded_height_framework.transcendence_height_bounds
