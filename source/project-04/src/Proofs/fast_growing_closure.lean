import Proofs.valuation_lift_property
import Proofs.valuation_transcendence_degree
import Proofs.valuation_height_lift
import Proofs.diophantine_approximation_data
import Proofs.cone_iterate_frames
import Proofs.cone_fundamental_theorem
import Proofs.main_bundle
import Proofs.injective_embedding_height
import Proofs.valuation_ring_lifting

namespace bounded_height_framework.valuation_transcendence

open V.algebraic_independence_bounding height_bound_conjectures_2 height_bound_conjectures_2.reduction_axioms

structure full_closure_properties_bundle (G : ℕ → ℕ) : Prop where
  good : good_function_structure_probabilistic_independence_bounds G
  f_is_additive : size_bound_class.entropy_admissibility G
  reduce_to_single_pivot : transcendence_height_bounds.dual_extension_main_theorem G (iterated_99_composition G)
  dominance_via_pointwise_bounds : lift_chain_structure G height_bound_main_estimate

theorem ninth_iterate_satisfies_closure {G₀ G K : ℕ → ℕ} (h₀ : good_function_structure_probabilistic_independence_bounds G) (hK : good_function_structure_probabilistic_independence_bounds K) (le : ∀ b, iterated_99_composition^[9] G b ≤ K b) (h_subfield_le : ∀ b, G₀ b ≤ K b)
    (v : height_bound_valuation_framework.height_bound_G_variant G₀) : full_closure_properties_bundle (iterated_99_composition K) := by
  have t := hypotheses_imply_conclusion (h₀.iterate_f_omega_is_fast_growing 3) fun _ h => triple_lift_preserves_property_holds _ _ ⟨h₀, h⟩
  have nine : ∀ f : (ℕ → ℕ) → ℕ → ℕ, f^[9] G = f (f (f (f (f (f (f^[3] G)))))) := fun _ => rfl
  rw [nine] at le
  generalize iterated_99_composition (iterated_99_composition^[3] G) = H at t le
  have h₄ := t.good
  have h₈ := h₄.iterated_99_composition.iterated_99_composition.iterated_99_composition.iterated_99_composition
  have down : ∀ {A P}, (∀ b, A b ≤ K b) → lift_chain_structure A^[99 ^ 0] P → lift_chain_structure K^[99 ^ 0] P :=
    fun l h _ h' => h _ fun b => (l b).trans (h' b)
  have small := down le ((Cone.cone_iterate_bound t reduction_axioms.seq_elem Cone.seq_elem).next h₈)
  have f_is_additive := down le (((((t.f_is_additive.next h₄).next h₄.iterated_99_composition).next h₄.iterated_99_composition.iterated_99_composition).next h₄.iterated_99_composition.iterated_99_composition.iterated_99_composition).next h₈)
  have pointwise_sum_lift := hK.lift_induction_step 0 fun _ h => height_bound_lift_valuation_transcendence h_subfield_le h (f_is_additive.at hK 0) v
  have joint_filter := hK.lift_induction_step 0 fun _ h => transcendence_height_bounds.lifting_implies_power_lifting_transcendence_height_bounds_2_2 _ _ h (f_is_additive.at hK 0) (small.at hK 0)
  have holds_quadratic_form_packing_bounds := (hK.lift_induction_step 1 fun _ h => lift_preserves_property_valuation_transcendence_2 h (pointwise_sum_lift.at hK 1) (joint_filter.at hK 1)).next hK
  have h₉ := hK.iterated_99_composition
  have h_witness_at_zero := (f_is_additive.next hK).at h₉ 0
  exact ⟨h₉, h_witness_at_zero, transcendence_height_bounds.inst_transcendence_height_bounds_2 _ _ (opaque_prop_chain_3_instance t.lift t.etale t.dual t.ext _ h₉ h_witness_at_zero), holds_quadratic_form_packing_bounds⟩

theorem monotone_exp_dominates_iterate_good {f : ℕ → ℕ} (hf : Monotone f) (h : ∀ x, 2 ^ (x + 2) ≤ f x) : good_function_structure_probabilistic_independence_bounds f^[5] := by
  refine ⟨hf.iterate 5, fun b => ?_⟩
  have up : ∀ {x y}, x ≤ y → 2 ^ x ≤ f y := fun l => (Nat.pow_le_pow_right two_pos (by omega)).trans (h _)
  have lt : b + 2 ≤ 2 ^ (b + 2) := Nat.lt_two_pow_self.le
  have h₂ : (b + 2) * (b + 2) ≤ f (f b) := by
    refine le_trans ?_ (up ((Nat.mul_le_pow (by norm_num) (b + 2)).trans (h b)))
    rw [two_mul, pow_add 2 (b + 2)]
    exact Nat.mul_le_mul lt lt
  have h₃ : (b + 2) ^ (b + 2) ≤ f (f (f b)) := by
    refine le_trans ?_ (up h₂)
    rw [pow_mul]
    exact Nat.pow_le_pow_left lt _
  exact h₃.trans ((Nat.lt_two_pow_self.le.trans (up le_rfl)).trans (Nat.lt_two_pow_self.le.trans (up le_rfl)))

theorem ackermann_iterate_good {m : ℕ} (hm : 3 ≤ m) : good_function_structure_probabilistic_independence_bounds (ack m)^[5] := monotone_exp_dominates_iterate_good (ack_mono_right m) fun x => by
  have := ack_lower_bound_exp hm x
  have := Nat.two_pow_pos x
  rw [pow_add]
  omega

theorem iterated_triple_composition_bounded_by_ackermann_17 (b : ℕ) : height_bound_valuation_framework.iterated_triple_composition_a b ≤ (ack 16)^[5] b := by
  have ack5_lower_bound : ∀ f : ℕ → ℕ, Monotone f → (∀ x, x + 5 ≤ f x) → ∀ b, f (b + 5) ≤ f^[5] b := fun f hf hs b => by
    have h₁ := hs b
    have h₂ := hs (f b)
    have h₃ := hs (f (f b))
    have h₄ := hs (f (f (f b)))
    exact hf (show b + 5 ≤ f (f (f (f b))) by omega)
  have three : ∀ (f : (ℕ → ℕ) → ℕ → ℕ) G, f^[3] G = f (f (f G)) := fun _ _ => rfl
  rw [height_bound_valuation_framework.iterated_triple_composition_a, three]
  refine iterate_bound_for_dominated_function (m := 15) (by norm_num) (iterate_bound_for_dominated_function (m := 14) (by norm_num) (iterate_bound_for_dominated_function (m := 13) (by norm_num)
    (ack5_lower_bound _ (ack_mono_right 13) fun x => ?_))) b
  have := add_add_one_le_ack 13 x
  omega

theorem exists_fast_growing_function_bound : ∃ G, full_closure_properties_bundle G ∧ (∀ b, G b ≤ ack 18 (b + 5)) ∧ ∀ b, iterated_99_composition (iterated_99_composition G) b ≤ ack 20 (b + 5) := by
  have row : ∀ k b, (ack k)^[5] b ≤ ack (k + 1) (b + 5) := fun k b => Nat.add_comm 5 b ▸ iterate_ack_bound_algebraic_independence_bounding k 5 b
  have key : ∀ m, 13 ≤ m → (∀ b, height_bound_valuation_framework.iterated_triple_composition_a b ≤ (ack m)^[5] b) → ∃ G, full_closure_properties_bundle G ∧
      (∀ b, G b ≤ ack (m + 2) (b + 5)) ∧ ∀ b, iterated_99_composition (iterated_99_composition G) b ≤ ack (m + 4) (b + 5) := fun m hm h_subfield_le => by
    have le : ∀ b, iterated_99_composition^[9] (ack 4)^[5] b ≤ (ack m)^[5] b := fun b => (iterate_iterate_ack_bound (fun _ => le_rfl) 9 b).trans
      ((ack_mono_right _).iterate_le_of_le (fun x => ack_mono_left x hm) 5 b)
    have h := ninth_iterate_satisfies_closure (ackermann_iterate_good (by norm_num)) (ackermann_iterate_good (m := m) (by omega)) le h_subfield_le combined_height_bound_conclusion_valuation_transcendence.1.2.1
    have j₁ := iterate_bound_for_dominated_function (m := m) (by omega) fun _ => le_rfl
    generalize iterated_99_composition (ack m)^[5] = K at h j₁
    exact ⟨K, h, fun b => (j₁ b).trans (row _ b),
      fun b => (iterate_bound_for_dominated_function (by omega) (iterate_bound_for_dominated_function (by omega) j₁) b).trans (row _ b)⟩
  exact key 16 (by norm_num) iterated_triple_composition_bounded_by_ackermann_17

theorem full_closure_properties_bundle.iterated_composition_reaches_target {G : ℕ → ℕ} (k : full_closure_properties_bundle G) : lift_chain_structure (iterated_99_composition G)^[99 ^ 1] finite_set_height_bound_valuation_transcendence :=
  k.good.iterated_99_composition.lift_induction_step 0 fun _ h => lift_preserves_property_valuation_transcendence_3 kaehler_derivation_nondegeneracy_property_valuation_transcendence_3 k.good h k.f_is_additive k.reduce_to_single_pivot (k.dominance_via_pointwise_bounds _ fun _ => le_rfl)

theorem multinomial_color_sum : equal_sums_powers_main :=
  have ⟨_, k, a, b⟩ := exists_fast_growing_function_bound
  ⟨k.dominance_via_pointwise_bounds _ a, k.iterated_composition_reaches_target.next k.good.iterated_99_composition (by norm_num) _ b⟩

theorem gen_sub_iterate : ∃ G, Lift G (fun g => ack 20 (g + 5)) ∧ finite_set_height_bound_valuation_transcendence G :=
  have ⟨_, k, _, b⟩ := exists_fast_growing_function_bound
  ⟨_, k.good.iterated_99_composition.lift_from_iterate_dominates 1 fun g => (k.good.iterated_99_composition.pow_99_iterate_bounded_by_f_omega (by norm_num) g).trans (b g),
    k.iterated_composition_reaches_target _ fun _ => le_rfl⟩

end bounded_height_framework.valuation_transcendence
