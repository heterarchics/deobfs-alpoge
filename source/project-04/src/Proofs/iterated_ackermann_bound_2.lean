import Proofs.iterated_property_transfer
import Proofs.iterated_ackermann_bound

namespace bounded_height_framework.V.height_bound_framework_2
open bounded_height_framework.E bounded_height_framework.V.algebraic_independence_bounding

def iterated_triple_composition_b : ℕ → ℕ := iterated_99_composition^[9] fun b => ack (4 * b + 21) (b + 5)

theorem computability_of_iterated_ack (h : computability_preservation_algebraic_independence_bounding) : Computable iterated_triple_composition_b := by
  have h₀ : Computable fun b => ack (4 * b + 21) (b + 5) := computable₂_ack.comp
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 4) Primrec.id) (Primrec.const 21)).to_comp
    (Primrec.nat_add.comp Primrec.id (Primrec.const 5)).to_comp
  have all : ∀ i, Computable (iterated_99_composition^[i] fun b => ack (4 * b + 21) (b + 5)) := fun i => by
    induction i with
    | zero => exact h₀
    | succ i ih => rw [Function.iterate_succ_apply']; exact h _ ih
  exact all 9

theorem iterated_ack_lower_bound_inequality (b : ℕ) : iterate_lift_bounded (iterated_99_composition^[4] (iterated_99_composition^[4] (tower_bound_function_algebraic_independence_bounding e_base_sequence combined_degree_bound_bounded_height_framework))) b ≤ ack (4 * b + 21) (b + 5) := by
  rw [iterate_lift_bounded, ← Function.iterate_add_apply, ← Function.iterate_add_apply]
  refine ((iterate_iterate_ack_bound tower_bound_bounded_by_iterated_ack4 _ b).trans (iterate_ack_bound_algebraic_independence_bounding _ 5 b)).trans (ack_le_ack ?_ ?_) <;> omega

theorem iterated_ack_pairwise_property (k : verification_structure_A) (s : verification_structure_B) (t : verification_structure_C) (base : tower_bound_monotonicity_2) (boundary_divisor_structure_holds : property_transfer_statement)
    (bound_with_fin_indices : finite_type_bound_property e_base_sequence) (pass : oracle_property combined_degree_bound_bounded_height_framework) : pairwise_property iterated_triple_composition_b := by
  obtain ⟨h₀, hc⟩ := base e_base_sequence combined_degree_bound_bounded_height_framework bound_with_fin_indices pass
  have nine : ∀ {α : Type} (f : α → α) x, f^[9] x = f (f^[3 + 1] (f^[3 + 1] x)) := fun _ _ => rfl
  have hA := iterated_ack_lower_bound_inequality
  have mono : Monotone fun b => ack (4 * b + 21) (b + 5) := fun _ _ h => ack_le_ack (by omega) (by omega)
  rw [iterated_triple_composition_b, nine]
  generalize tower_bound_function_algebraic_independence_bounding e_base_sequence combined_degree_bound_bounded_height_framework = G at h₀ hc hA
  have compact_in_large_ball : lift_chain_structure (iterated_99_composition^[4] G) boundary_divisor_structure := fun _ h => boundary_divisor_structure_holds _ _ ⟨h₀, h⟩ hc
  have loc := iterated_property_transfer k s (h₀.iterate_f_omega_is_fast_growing 4) (local_property_base_case compact_in_large_ball)
  have h₈ := (h₀.iterate_f_omega_is_fast_growing 4).iterate_f_omega_is_fast_growing 4
  obtain ⟨hC, hle, -⟩ := t.iterate_lift_bounded s.mono _ h₈
  have good : good_function_structure_probabilistic_independence_bounds fun b => ack (4 * b + 21) (b + 5) := ⟨mono, fun b => (hC.2 b).trans (hA b)⟩
  have free := local_to_free_property k s t h₈ loc _ hA
  replace loc : lift_chain_structure (fun b => ack (4 * b + 21) (b + 5)) modular_action_structure :=
    fun _ h => loc _ fun b => ((hle b).trans (hA b)).trans (h b)
  exact malle_conjecture_full_conclusion k t ((good.iterate_f_omega_is_fast_growing _).iterate_f_omega_is_fast_growing _) (local_property_iterate (good.iterate_f_omega_is_fast_growing _) (local_property_iterate good loc _) _)
    (implies_height_bound_framework_3_2 k s t (good.iterate_f_omega_is_fast_growing _) (local_property_iterate good loc _) (free_implies_next_level k s t good loc free))

end bounded_height_framework.V.height_bound_framework_2
