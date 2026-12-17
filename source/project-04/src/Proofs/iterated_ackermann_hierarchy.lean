import Proofs.ring_hom_extension_lift
import Proofs.fast_growing_closure
import Proofs.inductive_height_bounds
import Proofs.transcendence_basis_integrality
import Proofs.adjoin_degree_bounds
import Proofs.cone_system_height_factor
import Proofs.valuation_subring_integrality_4
import Proofs.cone_dimension_iteration

namespace bounded_height_framework.algebraic_independence_derivations

open V.algebraic_independence_bounding transcendence_height_bounds height_bound_conjectures_2 transcendence_height_bounds_2 valuation_transcendence

theorem iterated_ack_from_derivation_bound_property {G : ℕ → ℕ} (h : good_function_structure_probabilistic_independence_bounds G) : lift_chain_structure (iterated_99_composition^[5] G) upper_bound_from_generation := by
  have t := reduction_axioms.hypotheses_imply_conclusion (h.iterate_f_omega_is_fast_growing 3) fun _ h' => triple_lift_preserves_property_holds _ _ ⟨h, h'⟩
  have ack5_lower_bound : ∀ f : (ℕ → ℕ) → ℕ → ℕ, f^[5] G = f (f (f^[3] G)) := fun _ => rfl
  rw [ack5_lower_bound]
  generalize iterated_99_composition (iterated_99_composition^[3] G) = H at t
  have h₀ := t.good
  have e := reduction_axioms.seq_elem
  have p := Cone.seq_elem
  have inverse_determinant_scalar := p.divisors p.present (e.lift_preservation_theorems t.rational_scaling t.distinguished_elements_valuation_2 t.wronskian_indep)
    (e.triple_implication_lift t.distinguished_elements_valuation_2 t.dual t.ext)
  have ul := h₀.lift_induction_step 0 fun _ h => e.lift_invariance_2 t.conductor _ _ h (t.f_is_additive.at h₀ 0) (t.generator.at h₀ 0)
  have substitution_hom := h₀.lift_induction_step 0 fun _ h => e.integral_pair_set t.pole _ _ h (t.f_is_additive.at h₀ 0) (t.generator.at h₀ 0)
  have curry_pair := h₀.lift_induction_step 0 fun _ h => e.cut _ _ h (t.f_is_additive.at h₀ 0)
  have cl := h₀.lift_induction_step 0 fun _ h => p.clear _ _ h
  have optionEquivLeft_preserves_property := h₀.lift_induction_step 1 fun _ h => p.lift_growth_bounds_height_bound_implication_chain p.present _ _ h (ul.at h₀ 1) (substitution_hom.at h₀ 1)
    (e.implies_property_c t.pole _ (t.integral_basis_existence_derivation_logarithmic_matrix.at h₀ 1)) (curry_pair.at h₀ 1)
  have ce := h₀.lift_induction_step 2 fun _ h => valuation_subring_integrality_2 t.pole inverse_determinant_scalar _ _ h (t.f_is_additive.at h₀ 2) (optionEquivLeft_preserves_property.at h₀ 2) (cl.at h₀ 2)
  exact (h₀.lift_induction_step 3 fun _ h => cone_iteration_bounds (transcendence_basis_integrality t.pole) main_theorem_29 _ _ h (ce.at h₀ 3)).next h₀

theorem iterated_ack_monotone_in_first_arg {m k : ℕ} (h : m ≤ k) (b : ℕ) : (ack m)^[5] b ≤ (ack k)^[5] b :=
  (ack_mono_right _).iterate_le_of_le (fun x => ack_mono_left x h) 5 b

theorem iterated_ack_upper_bound (k b : ℕ) : (ack k)^[5] b ≤ ack (k + 1) (b + 5) := Nat.add_comm 5 b ▸ iterate_ack_bound_algebraic_independence_bounding k 5 b

theorem iterated_ack_satisfies_full_closure_structure {m : ℕ} (hm : 16 ≤ m) : full_closure_properties_bundle (iterated_99_composition (ack m)^[5]) :=
  ninth_iterate_satisfies_closure (ackermann_iterate_good (m := 4) (by norm_num)) (ackermann_iterate_good (by omega))
    (fun b => (iterate_iterate_ack_bound (fun _ => le_rfl) 9 b).trans (iterated_ack_monotone_in_first_arg (by omega) b))
    (fun b => (iterated_triple_composition_bounded_by_ackermann_17 b).trans (iterated_ack_monotone_in_first_arg hm b)) combined_height_bound_conclusion_valuation_transcendence.1.2.1

theorem iterated_ack_dominates_threshold (mono : bounded_degree_algebraic_independence_prop) {m : ℕ} (hm : 16 ≤ m) : lift_chain_structure (iterated_99_composition (ack m)^[5])^[99 ^ 1] height_bound_with_polynomials_algebraic_independence_derivations_3 :=
  have k := iterated_ack_satisfies_full_closure_structure hm
  have hK : good_function_structure_probabilistic_independence_bounds (ack m)^[5] := ackermann_iterate_good (by omega)
  k.good.lift_induction_step 0 fun _ h => lift_transitivity_composition mono cone_system_height_factorization main_inductive_step_unconditional ⟨hK, hK.pow_99_iterate_bounded_by_f_omega (i := 1) (by norm_num)⟩
    (iterated_ack_from_derivation_bound_property (ackermann_iterate_good (m := 4) (by norm_num)) _ fun b =>
      (iterate_iterate_ack_bound (fun _ => le_rfl) 5 b).trans (iterated_ack_monotone_in_first_arg (by omega) b)) h (k.dominance_via_pointwise_bounds _ fun _ => le_rfl)

theorem double_iterated_ack_bound {m : ℕ} (hm : 4 ≤ m) (b : ℕ) : iterated_99_composition (iterated_99_composition (ack m)^[5]) b ≤ ack (m + 3) (b + 5) :=
  (iterate_bound_for_dominated_function (by omega) (iterate_bound_for_dominated_function hm fun _ => le_rfl) b).trans (iterated_ack_upper_bound _ b)

theorem ack_shifted_satisfies_property (mono : bounded_degree_algebraic_independence_prop) {m : ℕ} (hm : 16 ≤ m) : height_bound_with_polynomials_algebraic_independence_derivations_3 fun g => ack (m + 3) (g + 5) :=
  (iterated_ack_dominates_threshold mono hm).next (iterated_ack_satisfies_full_closure_structure hm).good (by norm_num) _ (double_iterated_ack_bound (by omega))

theorem ackermann_hierarchy_properties (mono : bounded_degree_algebraic_independence_prop) {j m : ℕ} (hj : j ≤ m) (hm : 16 ≤ m) (levels : step_finite_decomposition fun n => n * ack j (n + 1)) :
    (schanuel_height_bound_condition fun g => ack (m + 3) (g + 5)) ∧ (field_nonvanishing_polynomial fun g => ack (m + 5) (g + 5)) ∧
      (computable_polynomial_axioms_and_schanuel.derivations_existence_statement → transcendence_degree_implies_schanuel_condition_algebraic_independence_derivations_3_3 → schanuel_height_condition fun g => ack (m + 5) (g + 5)) := by
  have k := iterated_ack_satisfies_full_closure_structure hm
  have k' := iterated_ack_satisfies_full_closure_structure (hm.trans m.le_succ)
  have hK : good_function_structure_probabilistic_independence_bounds (ack m)^[5] := ackermann_iterate_good (by omega)
  have hK' : good_function_structure_probabilistic_independence_bounds (ack (m + 1))^[5] := ackermann_iterate_good (by omega)
  have up : ∀ b, iterated_99_composition (ack m)^[5] b ≤ (ack (m + 1))^[5] b := iterate_bound_for_dominated_function (by omega) fun _ => le_rfl
  have small : ∀ b, ack j b ≤ iterated_99_composition (ack m)^[5] b := fun b => ((ack_mono_left b hj).trans
    (Function.id_le_iterate_of_id_le (fun x => (lt_ack_right m x).le) 4 _)).trans (hK.G_le_f_omega b)
  have top : ∀ b, iterated_99_composition (iterated_99_composition (iterated_99_composition (ack (m + 1))^[5])) b ≤ ack (m + 5) (b + 5) := fun b =>
    (iterate_bound_for_dominated_function (by omega) (iterate_bound_for_dominated_function (by omega) (iterate_bound_for_dominated_function (m := m + 1) (by omega) fun _ => le_rfl)) b).trans
      (iterated_ack_upper_bound _ b)
  have two := double_iterated_ack_bound (m := m) (by omega)
  have le := iterated_ack_dominates_threshold mono hm
  have mid := hK'.pow_99_iterate_bounded_by_f_omega (i := 2) (by norm_num)
  generalize iterated_99_composition (ack m)^[5] = G at *
  generalize (ack (m + 1))^[5] = K at *
  have hG := k.good
  have pull_preserves_finite_type := hG.lift_induction_step 1 fun _ h => lift_preserves_growth_property_transcendence_schanuel levels (fun n hn => Nat.mul_pos hn (ack_pos _ _))
    (fun n => hG.up (hG.entropy_subadditive (hG.le_iterate_self 2 n) ((small _).trans (hG.iterate_bound_apply_g (i := 1)
      ((Nat.le_succ _).trans (hG.grows_at_least_b_plus_two n))))) (by norm_num)) h (le.at hG 1)
  have lift : Lift (iterated_99_composition (iterated_99_composition K)) fun g => ack (m + 5) (g + 5) :=
    ⟨k'.good.iterated_99_composition, fun b => (k'.good.iterated_99_composition.pow_99_iterate_bounded_by_f_omega (i := 1) (by norm_num) b).trans (top b)⟩
  have field := pull_preserves_finite_type _ fun b => (hG.1.iterate_le_of_le up _ b).trans (mid b)
  exact ⟨pull_preserves_finite_type.next hG (by norm_num) _ two, lift_height_bound_transfer k'.good k'.good.G_le_f_omega lift k'.f_is_additive k'.reduce_to_single_pivot field,
    fun dual all => lift_growth_property dual all k'.good k'.good.G_le_f_omega lift k'.f_is_additive k'.reduce_to_single_pivot field⟩

end bounded_height_framework.algebraic_independence_derivations
