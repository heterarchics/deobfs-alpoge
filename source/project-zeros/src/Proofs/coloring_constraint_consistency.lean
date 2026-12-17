module

public import Proofs.boolean_assignment_eval

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.bounded_approximation_arrays.group_permutation_cost_bounds
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode binary_inverse_left encoding_bounded_by_power encoding_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.sub_base_case
variable {𝓦 : gate_structure} {Λ : Type} {z : ℕ} [hz : Fact (2 ≤ z)]

lemma bound_on_group_permutation_cost_bounds (row s) : side_count row s ≤ 8 := by
  rcases s with (_ | _) | _ <;> cases row <;> simp [side_count]

def valid_pair_predicate (row : Bool) (c : ℕ) (st : Fin z → Bool ⊕ Bool) (t : Fin z × Fin 8) : Prop :=
  t.1 < c ∧ t.2 < side_count row (st t.1)
def eval_color_at_index {W : Type} (cl : Fin 4 → ℕ → Λ) (j : ℕ) (x : Fin 4 → Λ → W) (v r : Fin 4) : W :=
  x v (cl v (r + 4 * j))
def weighted_product_sum (ψ : Bool ⊕ Bool → (Fin 4 → Fin 4 → 𝓦.W) → valuation_and_derivative_properties) (c : ℕ) (cl : Fin 4 → ℕ → Λ)
    (st : Fin z → Bool ⊕ Bool)
    (ok : Prop) (x : Fin 4 → Λ → 𝓦.W) : valuation_and_derivative_properties :=
  of_submodule ok * ∏ j : Fin z, if j < c then ψ (st j) (eval_color_at_index cl j x) else 1
def local_constraint_value (A : assignment_family 𝓦.W) (row : Bool) (c : ℕ) (cl : Fin 4 → ℕ → Λ) (v : Fin 4) (j : Fin z)
    (s : Bool ⊕ Bool)
    (ρ : Fin 8 → ℕ) (w : Λ ⊕ Bool × Fin z → 𝓦.W) : valuation_and_derivative_properties :=
  if (v = 0 ∨ v = 2) ∧ j < c then
    A row s (v = 2) fun t => w (t.elim
      (fun p => cond p.1 (.inl (cl v (p.2 + 4 * j))) (.inr (false, .ofNat z (p.2 + 4 * j))))
      fun i => .inr (true, .ofNat z (ρ (i.castLE (bound_on_group_permutation_cost_bounds ..)))))
  else 1
def valid_index_pair (c len : ℕ) (v : Fin 4) (u : Bool × Fin z) : Prop :=
  (v = 0 ∨ v = 2) ∧ u.2 < cond u.1 len (c * 4)
def consistency_condition_group_permutation_cost_bounds_3 {W : Type} (row : Bool) (c len : ℕ) (cl : Fin 4 → ℕ → Λ)
    (w : Fin 4 → Λ ⊕ Bool × Fin z → W) : Prop :=
  (∀ s (p : Fin z), p < c * 4 →
    w (four_element_index row s true) (.inr (false, p)) = w (four_element_index row s false) (.inl (cl (four_element_index row s false) p))) ∧
  ∀ p : Fin z, p < len → w 0 (.inr (true, p)) = w 2 (.inr (true, p))

variable {row : Bool} {c : ℕ} {st : Fin z → Bool ⊕ Bool}

lemma sum_decomposition_2 : counting_of_predicate (valid_pair_predicate row c st) = ∑ j : Fin z, if j < c then side_count row (st j) else 0 := by
  rw [count_product_decomposition]
  exact sum_congr rfl fun j _ => by
    split_ifs with h <;> simp [valid_pair_predicate, h, counting_of_eq_finset_card, Fin.card_filter_val_lt, bound_on_group_permutation_cost_bounds]
lemma partial_sum_constant (hc : c ≤ z) (m : ℕ) : (∑ j : Fin z, if j < c then m else 0) = m * c := by
  rw [← sum_filter, sum_const, smul_eq_mul, mul_comm, Fin.card_filter_val_lt, min_eq_right hc]
lemma cardinality_upper_bound_group_permutation_cost_bounds (hc : c ≤ z) : counting_of_predicate (valid_pair_predicate row c st) ≤ 8 * c := by
  rw [sum_decomposition_2, ← partial_sum_constant hc]
  exact sum_le_sum fun j _ => by split_ifs; exacts [bound_on_group_permutation_cost_bounds .., le_rfl]
lemma relation_for_row (hc : c ≤ z) (st : Fin z → Bool ⊕ Bool) :
    ∃ J : ℕ, J ≤ c ∧ counting_of_predicate (valid_pair_predicate true c st) + J = 8 * c ∧
    counting_of_predicate (valid_pair_predicate false c st) = 3 * c + 5 * J + 5 * counting_of_predicate fun j : Fin z => j < c ∧ (st j).isRight := by
  refine ⟨counting_of_predicate fun j : Fin z => j < c ∧ st j = .inl true,
    (count_monotonicity fun j h => h.1).trans (by rw [counting_of_eq_finset_card, Fin.card_filter_val_lt]; omega), ?_, ?_⟩ <;>
  rw [sum_decomposition_2] <;> simp only [card_eq_sum_indicator, mul_sum, ← partial_sum_constant hc 8, ← partial_sum_constant hc 3,
    ← sum_add_distrib] <;>
  exact sum_congr rfl fun j _ => by
    rcases st j with (_ | _) | _ <;> by_cases h : (j : ℕ) < c <;> simp [h, side_count]

variable (row c st) in
abbrev decomposition_data_permutation_extension := Σ j : {j : Fin z // j < c}, Fin (side_count row (st j))
def build_triple (t : decomposition_data_permutation_extension row c st) : Fin z := .ofNat z (rank_in_subset (valid_pair_predicate row c st) (t.1, t.2.castLE (bound_on_group_permutation_cost_bounds ..)))
lemma bounded_by (hc : 8 * c ≤ z) (t : decomposition_data_permutation_extension row c st) :
    build_triple t = rank_in_subset (valid_pair_predicate row c st) (t.1, t.2.castLE (bound_on_group_permutation_cost_bounds ..)) ∧ build_triple t < counting_of_predicate (valid_pair_predicate row c st) := by
  have h : rank_in_subset (valid_pair_predicate row c st) (t.1, t.2.castLE (bound_on_group_permutation_cost_bounds ..)) < counting_of_predicate (valid_pair_predicate row c st) :=
    enumeration_index_lt_card ⟨t.1.2, t.2.2⟩
  have e := Nat.mod_eq_of_lt (h.trans_le ((cardinality_upper_bound_group_permutation_cost_bounds (by omega)).trans hc))
  exact ⟨e, e.trans_lt h⟩
lemma step_injective (hc : 8 * c ≤ z) : (build_triple : decomposition_data_permutation_extension row c st → Fin z).Injective := by
  rintro ⟨⟨j, hj⟩, i⟩ ⟨⟨j', hj'⟩, i'⟩ e
  obtain ⟨⟨⟩, h⟩ := Prod.mk.inj (enumeration_index_injective (by exact ⟨hj, i.2⟩) (by exact ⟨hj', i'.2⟩)
    ((bounded_by hc _).1.symm.trans ((congrArg Fin.val e).trans (bounded_by hc _).1)))
  cases Fin.castLE_injective _ h
  rfl
lemma range_characterization_group_permutation_cost_bounds (hc : 8 * c ≤ z) (p : Fin z) :
    (∃ t : decomposition_data_permutation_extension row c st, build_triple t = p) ↔ p < counting_of_predicate (valid_pair_predicate row c st) := by
  refine ⟨fun ⟨t, e⟩ => e ▸ (bounded_by hc t).2, fun h => ?_⟩
  obtain ⟨⟨j, i⟩, hs, e⟩ := index_surjective_below_card h
  exact ⟨⟨⟨j, hs.1⟩, i, hs.2⟩, Fin.ext ((bounded_by hc _).1.trans e)⟩

def lift_fiber_construction (cl : Fin 4 → ℕ → Λ) (x : Fin 4 → Λ → 𝓦.W) (θ : decomposition_data_permutation_extension row c st → 𝓦.W) (v : Fin 4)
    (u : Bool × Fin z) : 𝓦.W :=
  if v = 0 ∨ v = 2 then
    cond u.1 (Function.extend build_triple θ 0 u.2)
      (if u.2 < c * 4 then x (four_element_index row (v = 2) false) (cl (four_element_index row (v = 2) false) u.2) else 0)
  else 0
variable {cl : Fin 4 → ℕ → Λ} {x : Fin 4 → Λ → 𝓦.W}
lemma extended_weight_injective (hc : 8 * c ≤ z) : (lift_fiber_construction cl x : (decomposition_data_permutation_extension row c st → 𝓦.W) → _).Injective := by
  exact fun θ θ' e => funext fun t => by
    simpa [lift_fiber_construction, (step_injective hc).extend_apply] using congrFun (congrFun e 0) (true, build_triple t)
lemma extended_weight_zero_outside_valid (hc : 8 * c ≤ z) (θ : decomposition_data_permutation_extension row c st → 𝓦.W) (v u)
    (h : ¬ valid_index_pair c (counting_of_predicate (valid_pair_predicate row c st)) v u) :
    lift_fiber_construction cl x θ v u = 0 := by
  unfold lift_fiber_construction
  by_cases boolean_component_weight : v = 0 ∨ v = 2
  · rw [if_pos boolean_component_weight]
    obtain ⟨_ | _, p⟩ := u
    · simp only [Bool.cond_false]
      exact if_neg fun hp => h ⟨boolean_component_weight, hp⟩
    · exact Function.extend_apply' _ _ _ fun hp => h ⟨boolean_component_weight, (range_characterization_group_permutation_cost_bounds hc p).1 hp⟩
  · exact if_neg boolean_component_weight
lemma consistency_of_extended_weight (θ : decomposition_data_permutation_extension row c st → 𝓦.W) :
    consistency_condition_group_permutation_cost_bounds_3 row c (counting_of_predicate (valid_pair_predicate row c st)) cl fun v => Sum.elim (x v) (lift_fiber_construction cl x θ v) := by
  exact ⟨fun s p hp => by cases s <;> simp [lift_fiber_construction, four_element_index, hp], fun p _ => by simp [lift_fiber_construction]⟩
lemma field_component_bound (hc : 8 * c ≤ z) {y : Fin 4 → Bool × Fin z → 𝓦.W}
    (matrix_rank_and_entry_bound_circuit_complexity_encoding_3 : ∀ v u, ¬ valid_index_pair c (counting_of_predicate (valid_pair_predicate row c st)) v u → y v u = 0)
    (stepwise_state_construction : consistency_condition_group_permutation_cost_bounds_3 row c (counting_of_predicate (valid_pair_predicate row c st)) cl fun v => Sum.elim (x v) (y v)) :
    ∃ θ : decomposition_data_permutation_extension row c st → 𝓦.W, lift_fiber_construction cl x θ = y := by
  refine ⟨fun t => y 0 (true, build_triple t), funext fun v => funext fun u => ?_⟩
  by_cases hl : valid_index_pair c (counting_of_predicate (valid_pair_predicate row c st)) v u
  · obtain ⟨_ | _, p⟩ := u
    · obtain ⟨rfl | rfl, hp : (p : ℕ) < c * 4⟩ := hl
      · simpa [lift_fiber_construction, four_element_index, hp] using (stepwise_state_construction.1 false p hp).symm
      · simpa [lift_fiber_construction, four_element_index, hp] using (stepwise_state_construction.1 true p hp).symm
    · obtain ⟨rfl | rfl, hp : (p : ℕ) < counting_of_predicate (valid_pair_predicate row c st)⟩ := hl <;>
        obtain ⟨t, rfl⟩ := (range_characterization_group_permutation_cost_bounds hc p).2 hp
      · simp [lift_fiber_construction, (step_injective hc).extend_apply]
      · simpa [lift_fiber_construction, (step_injective hc).extend_apply] using stepwise_state_construction.2 _ hp
  · rw [extended_weight_zero_outside_valid hc _ v u hl, matrix_rank_and_entry_bound_circuit_complexity_encoding_3 v u hl]

variable {A : assignment_family 𝓦.W} {ψ : Bool ⊕ Bool → (Fin 4 → Fin 4 → 𝓦.W) → valuation_and_derivative_properties}
lemma product_decomposition_identity_group_permutation_cost_bounds (hc : 8 * c ≤ z) (θ : decomposition_data_permutation_extension row c st → 𝓦.W) (j : {j : Fin z // j < c}) :
    ∏ v, local_constraint_value A row c cl v j (st j) (fun i => rank_in_subset (valid_pair_predicate row c st) (j, i))
      (Sum.elim (x v) (lift_fiber_construction cl x θ v)) =
      ∏ side, A row (st j) side
        (Sum.elim (fun p => eval_color_at_index cl j x (four_element_index row side p.1) p.2) fun i => θ ⟨j, i⟩) := by
  have e : ∀ q : Fin 4, (Fin.ofNat z (q + 4 * j) : ℕ) = q + 4 * j := fun q =>
    Nat.mod_eq_of_lt (by have := q.2; have := j.2; omega)
  have e' : ∀ q : Fin 4, (q : ℕ) + 4 * j < c * 4 := fun q => by have := q.2; have := j.2; omega
  have h4 : ¬((1 : Fin 4) = 0 ∨ (1 : Fin 4) = 2) ∧ ¬((3 : Fin 4) = 0 ∨ (3 : Fin 4) = 2) ∧
    (0 : Fin 4) ≠ 2 := by decide
  rw [Fin.prod_univ_four, Fintype.prod_bool]
  simp only [local_constraint_value, j.2, h4.1, h4.2.1, h4.2.2, and_true, and_false, true_or, or_true, ↓reduceIte,
      mul_one,
    decide_true, decide_false]
  rw [mul_comm]
  congr 2 <;> funext t <;> rcases t with ⟨_ | _, q⟩ | i <;>
    simp only [Sum.elim_inl, Sum.elim_inr, Bool.cond_true, Bool.cond_false, lift_fiber_construction, eval_color_at_index, four_element_index, e,
        e', ↓reduceIte,
      true_or, or_true, decide_true, h4.2.2, decide_false] <;>
    exact (step_injective hc).extend_apply θ 0 ⟨j, i⟩

def entry_selector (A : assignment_family 𝓦.W) (row : Bool) (c : ℕ) (cl : Fin 4 → ℕ → Λ) (st : Fin z → Bool ⊕ Bool)
    (ok : Prop) (v : Fin 4)
    (j : Option (Fin z)) : (Λ ⊕ Bool × Fin z → 𝓦.W) → valuation_and_derivative_properties :=
  j.elim (fun _ => of_submodule ok) fun j => local_constraint_value A row c cl v j (st j) fun i => rank_in_subset (valid_pair_predicate row c st) (j, i)

lemma psi_expansion_formula (h : ∀ s x, ψ s x =
      ∑ θ, ∏ side, A row s side (Sum.elim (fun p => x (four_element_index row side p.1) p.2) θ))
    (hc : 8 * c ≤ z) (ok : Prop) : weighted_product_sum ψ c cl st ok x = ∑ y : Fin 4 → Bool × Fin z → 𝓦.W,
      (∏ v, of_submodule (∀ u, ¬ valid_index_pair c (counting_of_predicate (valid_pair_predicate row c st)) v u → y v u = 0) *
        ∏ j, entry_selector A row c cl st ok v j (Sum.elim (x v) (y v))) *
      of_submodule (consistency_condition_group_permutation_cost_bounds_3 row c (counting_of_predicate (valid_pair_predicate row c st)) cl fun v => Sum.elim (x v) (y v)) := by
  by_cases h_theta_param_2 : ok
  · rw [weighted_product_sum, entropy_decomposition_determinant.circuit_complexity_encoding.positive_eq_one h_theta_param_2, one_mul, ← prod_filter,
      prod_subtype (p := fun j : Fin z => (j : ℕ) < c) _ fun _ => by simp]
    simp only [h]
    rw [← sum_prod_distrib_sigma]
    refine Fintype.sum_of_injective (lift_fiber_construction cl x) (extended_weight_injective hc) _ _ (fun y hy => ?_) fun θ => ?_
    · by_contra kernel_nonzero_2
      exact hy (field_component_bound hc (fun v => entropy_decomposition_determinant.circuit_complexity_encoding.prop_to_field_indicator_nonzero_implies_true (left_ne_zero_of_mul
        (prod_ne_zero_iff.1 (left_ne_zero_of_mul kernel_nonzero_2) v (mem_univ v))))
        (entropy_decomposition_determinant.circuit_complexity_encoding.prop_to_field_indicator_nonzero_implies_true (right_ne_zero_of_mul kernel_nonzero_2)))
    · simp only [entropy_decomposition_determinant.circuit_complexity_encoding.positive_eq_one (consistency_of_extended_weight θ), entropy_decomposition_determinant.circuit_complexity_encoding.positive_eq_one (extended_weight_zero_outside_valid hc θ _),
        mul_one, one_mul, entry_selector, Fintype.prod_option,
        Option.elim_none, Option.elim_some, entropy_decomposition_determinant.circuit_complexity_encoding.positive_eq_one h_theta_param_2]
      simp only [← product_decomposition_identity_group_permutation_cost_bounds hc θ]
      rw [prod_comm]
      exact prod_congr rfl fun v _ => Fintype.prod_of_injective _ Subtype.val_injective _ _
        (fun j hj => if_neg fun hq => hj ⟨⟨j, hq.2⟩, rfl⟩) fun _ => rfl
  · simp [weighted_product_sum, entry_selector, Fintype.prod_option, entropy_decomposition_determinant.circuit_complexity_encoding.negative_eq_zero h_theta_param_2]

lemma psi_satisfies_constraint_system (hA : ∀ s side, 𝓦.augmented_predicate _ (A row s side))
    (h : ∀ s x, ψ s x = ∑ θ, ∏ side, A row s side (Sum.elim (fun p => x (four_element_index row side p.1) p.2) θ))
    (hc : 8 * c ≤ z) (cl : Fin 4 → ℕ → Λ) (st : Fin z → Bool ⊕ Bool) (ok : Prop) :
    weighted_sum_decomposition_def (U := Bool × Fin z) (52 * c + 4) (weighted_product_sum ψ c cl st ok) (consistency_condition_group_permutation_cost_bounds_3 row c (counting_of_predicate (valid_pair_predicate row c st)) cl)
      (valid_index_pair c (counting_of_predicate (valid_pair_predicate row c st))) (entry_selector A row c cl st ok) := by
  refine ⟨fun v j => ?_, (sum_le_card_nsmul _ _ (13 * c + 1) fun v _ => ?_).trans (by simp; omega),
    fun x => psi_expansion_formula h hc ok⟩
  · rcases j with _ | j
    · by_cases h_theta_param_2 : ok
      exacts [𝓦.c_of_sub_eval _ (.inr (entropy_decomposition_determinant.circuit_complexity_encoding.positive_eq_one h_theta_param_2)), 𝓦.c_of_sub_eval _ (.inl (entropy_decomposition_determinant.circuit_complexity_encoding.negative_eq_zero h_theta_param_2))]
    · unfold entry_selector local_constraint_value
      by_cases hq : (v = 0 ∨ v = 2) ∧ (j : ℕ) < c
      · simp only [Option.elim_some, if_pos hq]
        exact gate_structure.comp (hA _ _) _
      · simp only [Option.elim_some, if_neg hq]
        exact 𝓦.c_of_sub_eval 1 (.inr rfl)
  · have h1 : counting_of_predicate (valid_index_pair (z := z) c (counting_of_predicate (valid_pair_predicate row c st)) v) ≤ 12 * c := by
      rw [count_product_decomposition, Fintype.sum_bool]
      refine (add_le_add (count_monotonicity fun p h => h.2) (count_monotonicity fun p h => h.2)).trans ?_
      have := cardinality_upper_bound_group_permutation_cost_bounds (row := row) (st := st) (by omega : c ≤ z)
      simp only [Bool.cond_true, Bool.cond_false, counting_of_eq_finset_card, Fin.card_filter_val_lt] at this ⊢
      omega
    have h2 : counting_of_predicate (fun j => entry_selector A row c cl st ok v j ≠ 1) ≤ c + 1 := by
      rw [card_eq_sum_indicator, Fintype.sum_option]
      refine (add_le_add (by split_ifs <;> simp : _ ≤ 1) ((sum_le_sum fun j _ => ?_).trans
        (partial_sum_constant (by omega : c ≤ z) 1).le)).trans (by omega)
      split_ifs with h1 h2 <;> simp
      exact h1 (funext fun w => if_neg fun hq => h2 hq.2)
    omega

lemma product_over_fin_z_equals_partition (κ : Fin z → weight_support_and_adic_conditions) : ∏ j : Fin z, weighted_assignment_eval (fun s => ψ s (eval_color_at_index cl j x)) (j < c) (κ j) =
    weighted_product_sum ψ c cl (fun j => sign_to_pair (κ j)) (∀ j : Fin z, active_validity_condition (j < c) (κ j)) x := by
  simp only [weighted_assignment_eval, weighted_product_sum, prod_mul_distrib, indicator_prod_eq_forall]

end
end entropy_decomposition_determinant.circuit_complexity_encoding.bounded_approximation_arrays.group_permutation_cost_bounds
