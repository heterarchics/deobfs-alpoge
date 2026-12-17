module

public import Proofs.boolean_assignment_eval

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.bounded_approximation_arrays.complex_structure_derivation_valuation_complex
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode encode_decode_roundtrip_combinatorics encode_lt_two_pow encode_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.valuation_trivial
variable {𝓦 : gate_structure} {Λ : Type} {z : ℕ} [hz : Fact (2 ≤ z)]

lemma row_sum_bound_group_permutation_cost_bounds (row s) : side_count row s ≤ 8 := by rcases s with (_ | _) | _ <;> cases row <;> simp [side_count]

def valid_pair_predicate (row : Bool) (c : ℕ) (st : Fin z → Bool ⊕ Bool) (t : Fin z × Fin 8) : Prop :=
  t.1 < c ∧ t.2 < side_count row (st t.1)
def eval_column_entry {W : Type} (cl : Fin 4 → ℕ → Λ) (j : ℕ) (x : Fin 4 → Λ → W) (v r : Fin 4) : W := x v (cl v (r + 4 * j))
def product_over_columns_group_permutation_cost_bounds (ψ : Bool ⊕ Bool → (Fin 4 → Fin 4 → 𝓦.W) → main_structure_valuation_derivation_bounds_2) (c : ℕ) (cl : Fin 4 → ℕ → Λ) (st : Fin z → Bool ⊕ Bool)
    (ok : Prop) (x : Fin 4 → Λ → 𝓦.W) : main_structure_valuation_derivation_bounds_2 :=
  ite_one_zero ok * ∏ j : Fin z, if j < c then ψ (st j) (eval_column_entry cl j x) else 1
def matrix_entry_conditional (A : assignment_family 𝓦.W) (row : Bool) (c : ℕ) (cl : Fin 4 → ℕ → Λ) (v : Fin 4) (j : Fin z) (s : Bool ⊕ Bool)
    (ρ : Fin 8 → ℕ) (w : Λ ⊕ Bool × Fin z → 𝓦.W) : main_structure_valuation_derivation_bounds_2 :=
  if (v = 0 ∨ v = 2) ∧ j < c then
    A row s (v = 2) fun t => w (t.elim
      (fun p => cond p.1 (.inl (cl v (p.2 + 4 * j))) (.inr (false, .ofNat z (p.2 + 4 * j))))
      fun i => .inr (true, .ofNat z (ρ (i.castLE (row_sum_bound_group_permutation_cost_bounds ..)))))
  else 1
def valid_offset_predicate (c len : ℕ) (v : Fin 4) (u : Bool × Fin z) : Prop := (v = 0 ∨ v = 2) ∧ u.2 < cond u.1 len (c * 4)
def consistency_conditions {W : Type} (row : Bool) (c len : ℕ) (cl : Fin 4 → ℕ → Λ) (w : Fin 4 → Λ ⊕ Bool × Fin z → W) : Prop :=
  (∀ s (p : Fin z), p < c * 4 →
    w (four_element_index row s true) (.inr (false, p)) = w (four_element_index row s false) (.inl (cl (four_element_index row s false) p))) ∧
  ∀ p : Fin z, p < len → w 0 (.inr (true, p)) = w 2 (.inr (true, p))

variable {row : Bool} {c : ℕ} {st : Fin z → Bool ⊕ Bool}

lemma cardinality_of_valid_pairs : count_in_set (valid_pair_predicate row c st) = ∑ j : Fin z, if j < c then side_count row (st j) else 0 := by
  rw [prod_decompose]
  refine sum_congr rfl fun j _ => ?_
  have := row_sum_bound_group_permutation_cost_bounds row (st j)
  split_ifs with h
  · simp [valid_pair_predicate, h, eq_card, Fin.card_filter_val_lt, this]
  · simp [valid_pair_predicate, h]
lemma sum_constant_is_product (hc : c ≤ z) (m : ℕ) : (∑ j : Fin z, if j < c then m else 0) = m * c := by
  rw [← sum_filter, sum_const, Fin.card_filter_val_lt, smul_eq_mul, min_eq_right hc, mul_comm]
lemma cardinality_upper_bound_group_permutation_cost_bounds (hc : c ≤ z) : count_in_set (valid_pair_predicate row c st) ≤ 8 * c := by
  rw [cardinality_of_valid_pairs, ← sum_constant_is_product hc]
  exact sum_le_sum fun j _ => by split_ifs; exacts [row_sum_bound_group_permutation_cost_bounds .., le_rfl]
lemma cardinality_decomposition (hc : c ≤ z) (st : Fin z → Bool ⊕ Bool) : ∃ J : ℕ, J ≤ c ∧ count_in_set (valid_pair_predicate true c st) + J = 8 * c ∧
    count_in_set (valid_pair_predicate false c st) = 3 * c + 5 * J + 5 * count_in_set fun j : Fin z => j < c ∧ (st j).isRight := by
  refine ⟨count_in_set fun j : Fin z => j < c ∧ st j = .inl true,
    (mono_2 fun _ h => h.1).trans (by simp [eq_card, Fin.card_filter_val_lt]), ?_, ?_⟩ <;>
  · rw [cardinality_of_valid_pairs]
    simp only [counting_of_eq_sum_indicator, ← sum_constant_is_product hc, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    by_cases h : j < c <;> rcases st j with (_ | _) | _ <;> simp [side_count, h]

variable (row c st) in
abbrev spec_structure_permutation_extension := Σ j : {j : Fin z // j < c}, Fin (side_count row (st j))
def build_triple (t : spec_structure_permutation_extension row c st) : Fin z := .ofNat z (rank_in_subset (valid_pair_predicate row c st) (t.1, t.2.castLE (row_sum_bound_group_permutation_cost_bounds ..)))
lemma mod_fin_of_lt (hc : 8 * c ≤ z) (t : spec_structure_permutation_extension row c st) :
    build_triple t = rank_in_subset (valid_pair_predicate row c st) (t.1, t.2.castLE (row_sum_bound_group_permutation_cost_bounds ..)) ∧ build_triple t < count_in_set (valid_pair_predicate row c st) := by
  have h1 : _ < count_in_set _ := rank_lt_card (S := valid_pair_predicate row c st) (j := (t.1, t.2.castLE (row_sum_bound_group_permutation_cost_bounds ..))) ⟨t.1.2, t.2.2⟩
  have h2 := cardinality_upper_bound_group_permutation_cost_bounds (row := row) (c := c) (st := st) (by omega)
  simp only [build_triple, Fin.val_ofNat]
  rw [Nat.mod_eq_of_lt (by omega)]; exact ⟨rfl, h1⟩
lemma triple_injective (hc : 8 * c ≤ z) : (build_triple : spec_structure_permutation_extension row c st → Fin z).Injective := by
  rintro ⟨⟨j, hj⟩, i⟩ ⟨⟨j', hj'⟩, i'⟩ H
  have := rank_injective_circuit_complexity_encoding (S := valid_pair_predicate row c st) ⟨hj, i.2⟩ ⟨hj', i'.2⟩
    ((mod_fin_of_lt hc _).1.symm.trans ((congrArg _ H).trans (mod_fin_of_lt hc _).1))
  obtain ⟨rfl, h⟩ := Prod.ext_iff.1 this
  congr 1; exact Fin.ext (congrArg Fin.val h :)
lemma flatten_surjective_onto_range (hc : 8 * c ≤ z) (p : Fin z) : (∃ t : spec_structure_permutation_extension row c st, build_triple t = p) ↔ p < count_in_set (valid_pair_predicate row c st) :=
  ⟨fun ⟨t, h⟩ => h ▸ (mod_fin_of_lt hc t).2, fun h => by
    obtain ⟨⟨j, i⟩, a, b⟩ := rank_surjective h
    exact ⟨⟨⟨j, a.1⟩, ⟨i, a.2⟩⟩, Fin.ext ((mod_fin_of_lt hc _).1.trans b)⟩⟩

def conditional_value (cl : Fin 4 → ℕ → Λ) (x : Fin 4 → Λ → 𝓦.W) (θ : spec_structure_permutation_extension row c st → 𝓦.W) (v : Fin 4) (u : Bool × Fin z) : 𝓦.W :=
  if v = 0 ∨ v = 2 then
    cond u.1 (Function.extend build_triple θ 0 u.2)
      (if u.2 < c * 4 then x (four_element_index row (v = 2) false) (cl (four_element_index row (v = 2) false) u.2) else 0)
  else 0
variable {cl : Fin 4 → ℕ → Λ} {x : Fin 4 → Λ → 𝓦.W}
lemma injective_group_permutation_cost_bounds_2 (hc : 8 * c ≤ z) : (conditional_value cl x : (spec_structure_permutation_extension row c st → 𝓦.W) → _).Injective := fun θ θ' H =>
  funext fun t => by simpa [conditional_value, (triple_injective hc).extend_apply] using congrFun₂ H 0 (true, build_triple t)
lemma zero_on_nonadjacent (hc : 8 * c ≤ z) (θ : spec_structure_permutation_extension row c st → 𝓦.W) (v u) (h : ¬ valid_offset_predicate c (count_in_set (valid_pair_predicate row c st)) v u) :
    conditional_value cl x θ v u = 0 := by
  obtain ⟨b, p⟩ := u
  by_cases a : v = 0 ∨ v = 2
  swap; · exact ite_eq_right a
  refine (ite_eq_left a).trans ?_
  cases b
  exacts [ite_eq_right fun h' => h ⟨a, h'⟩,
    Function.extend_apply' _ (0 : Fin z → 𝓦.W) _ fun h' => h ⟨a, (flatten_surjective_onto_range hc p).1 h'⟩]
lemma sum_elim_satisfies_constraint (θ : spec_structure_permutation_extension row c st → 𝓦.W) :
    consistency_conditions row c (count_in_set (valid_pair_predicate row c st)) cl fun v => Sum.elim (x v) (conditional_value cl x θ v) :=
  ⟨by rintro (_ | _) p hp <;> exact ite_eq_left hp, fun _ _ => rfl⟩
lemma surjective_onto (hc : 8 * c ≤ z) {y : Fin 4 → Bool × Fin z → 𝓦.W}
    (matrix_rank_and_entry_bound_circuit_complexity_encoding_2 : ∀ v u, ¬ valid_offset_predicate c (count_in_set (valid_pair_predicate row c st)) v u → y v u = 0)
    (stepwise_state_construction : consistency_conditions row c (count_in_set (valid_pair_predicate row c st)) cl fun v => Sum.elim (x v) (y v)) :
    ∃ θ : spec_structure_permutation_extension row c st → 𝓦.W, conditional_value cl x θ = y := by
  refine ⟨fun t => y 0 (true, build_triple t), funext₂ fun v ⟨b, p⟩ => ?_⟩
  simp only [conditional_value]
  by_cases fatou_component : v = 0 ∨ v = 2
  swap; · rw [ite_eq_right fatou_component, matrix_rank_and_entry_bound_circuit_complexity_encoding_2 _ _ fun h => fatou_component h.1]
  rw [ite_eq_left fatou_component]
  cases b
  · simp only [cond]; split_ifs with hp
    · rcases fatou_component with rfl | rfl
      exacts [(stepwise_state_construction.1 false p hp).symm, (stepwise_state_construction.1 true p hp).symm]
    · exact (matrix_rank_and_entry_bound_circuit_complexity_encoding_2 _ _ fun h => hp h.2).symm
  · by_cases hp : ∃ t : spec_structure_permutation_extension row c st, build_triple t = p
    · obtain ⟨t, rfl⟩ := hp
      simp only [cond, (triple_injective hc).extend_apply]
      rcases fatou_component with rfl | rfl
      exacts [rfl, stepwise_state_construction.2 _ (mod_fin_of_lt hc t).2]
    · rw [matrix_rank_and_entry_bound_circuit_complexity_encoding_2 v (true, p) fun h => hp ((flatten_surjective_onto_range hc p).2 h.2), Bool.cond_true]
      exact Function.extend_apply' _ (0 : Fin z → 𝓦.W) _ hp

variable {A : assignment_family 𝓦.W} {ψ : Bool ⊕ Bool → (Fin 4 → Fin 4 → 𝓦.W) → main_structure_valuation_derivation_bounds_2}
lemma product_decomposition_per_side (hc : 8 * c ≤ z) (θ : spec_structure_permutation_extension row c st → 𝓦.W) (j : {j : Fin z // j < c}) :
    ∏ v, matrix_entry_conditional A row c cl v j (st j) (fun i => rank_in_subset (valid_pair_predicate row c st) (j, i)) (Sum.elim (x v) (conditional_value cl x θ v)) =
      ∏ side, A row (st j) side (Sum.elim (fun p => eval_column_entry cl j x (four_element_index row side p.1) p.2) fun i => θ ⟨j, i⟩) := by
  have lt : ∀ r : Fin 4, (r : ℕ) + 4 * j.1 < c * 4 := fun r => by have := r.2; have := j.2; omega
  have copy : ∀ r v : Fin 4, (if (Fin.ofNat z (r + 4 * j.1) : ℕ) < c * 4 then
      x v (cl v (Fin.ofNat z (r + 4 * j.1))) else 0) = x v (cl v (r + 4 * j.1)) := fun r v => by
    simp only [Fin.val_ofNat, Nat.mod_eq_of_lt ((lt r).trans_le (by omega : c * 4 ≤ z)), lt, ite_true]
  have pass := fun i => (triple_injective hc).extend_apply θ 0 ⟨j, i⟩
  simp only [matrix_entry_conditional, Fin.prod_univ_four, Fin.reduceEq, or_false, false_or, or_self, false_and, true_and, ite_false,
    j.2, ite_true, mul_one, Fintype.prod_bool]
  rw [mul_comm]
  refine congrArg₂ _ (congrArg (A row _ true) ?_) (congrArg (A row _ false) ?_) <;> ext (⟨_ | _, r⟩ | i)
  exacts [copy .., rfl, pass i, copy .., rfl, pass i]

def edge_weight_def (A : assignment_family 𝓦.W) (row : Bool) (c : ℕ) (cl : Fin 4 → ℕ → Λ) (st : Fin z → Bool ⊕ Bool) (ok : Prop) (v : Fin 4)
    (j : Option (Fin z)) : (Λ ⊕ Bool × Fin z → 𝓦.W) → main_structure_valuation_derivation_bounds_2 :=
  j.elim (fun _ => ite_one_zero ok) fun j => matrix_entry_conditional A row c cl v j (st j) fun i => rank_in_subset (valid_pair_predicate row c st) (j, i)

lemma partition_function_expansion (h : ∀ s x, ψ s x = ∑ θ, ∏ side, A row s side (Sum.elim (fun p => x (four_element_index row side p.1) p.2) θ))
    (hc : 8 * c ≤ z) (ok : Prop) : product_over_columns_group_permutation_cost_bounds ψ c cl st ok x = ∑ y : Fin 4 → Bool × Fin z → 𝓦.W,
      (∏ v, ite_one_zero (∀ u, ¬ valid_offset_predicate c (count_in_set (valid_pair_predicate row c st)) v u → y v u = 0) *
        ∏ j, edge_weight_def A row c cl st ok v j (Sum.elim (x v) (y v))) *
      ite_one_zero (consistency_conditions row c (count_in_set (valid_pair_predicate row c st)) cl fun v => Sum.elim (x v) (y v)) := by
  by_cases h_theta_param : ok
  swap; · simp [product_over_columns_group_permutation_cost_bounds, edge_weight_def, h_theta_param, Fintype.prod_option]
  have conditional_sum_over_fiber : ∀ f : Fin z → main_structure_valuation_derivation_bounds_2, (∏ j, if j.1 < c then f j else 1) = ∏ j : {j : Fin z // j < c}, f j := fun f => by
    rw [← prod_filter]; exact prod_subtype _ (by simp) _
  simp only [product_over_columns_group_permutation_cost_bounds, indicator_of_true h_theta_param, one_mul, conditional_sum_over_fiber, h, ← sum_prod_distrib_sigma]
  refine Fintype.sum_of_injective (conditional_value cl x) (injective_group_permutation_cost_bounds_2 hc) _ _ (fun y hy => ?_) fun θ => ?_
  · by_contra kernel_nonzero
    exact hy (surjective_onto hc (fun v => prop_to_field_indicator_nonzero_implies_true (left_ne_zero_of_mul
      (prod_ne_zero_iff.1 (left_ne_zero_of_mul kernel_nonzero) v (mem_univ v)))) (prop_to_field_indicator_nonzero_implies_true (right_ne_zero_of_mul kernel_nonzero)))
  · simp only [indicator_of_true (sum_elim_satisfies_constraint θ), indicator_of_true (zero_on_nonadjacent hc θ _), one_mul, mul_one, Fintype.prod_option, edge_weight_def,
      Option.elim, indicator_of_true h_theta_param, ← product_decomposition_per_side hc θ]
    rw [prod_comm (s := (univ : Finset (Fin 4))), ← conditional_sum_over_fiber fun j => ∏ v, matrix_entry_conditional A row c cl v j (st j)
      (fun i => rank_in_subset (valid_pair_predicate row c st) (j, i)) (Sum.elim (x v) (conditional_value cl x θ v))]
    exact prod_congr rfl fun j _ => by split_ifs with hj <;> simp [matrix_entry_conditional, hj]

lemma approximate_counting_bound (hA : ∀ s side, 𝓦.cone_small_valuation _ (A row s side))
    (h : ∀ s x, ψ s x = ∑ θ, ∏ side, A row s side (Sum.elim (fun p => x (four_element_index row side p.1) p.2) θ))
    (hc : 8 * c ≤ z) (cl : Fin 4 → ℕ → Λ) (st : Fin z → Bool ⊕ Bool) (ok : Prop) :
    multilinear_decomposition_condition (U := Bool × Fin z) (52 * c + 4) (product_over_columns_group_permutation_cost_bounds ψ c cl st ok) (consistency_conditions row c (count_in_set (valid_pair_predicate row c st)) cl)
      (valid_offset_predicate c (count_in_set (valid_pair_predicate row c st))) (edge_weight_def A row c cl st ok) := by
  have hS := cardinality_upper_bound_group_permutation_cost_bounds (row := row) (c := c) (st := st) (by omega)
  refine ⟨?_, (sum_le_card_nsmul _ _ (12 * c + (1 + c)) fun v _ => add_le_add ?_ ?_).trans (by simp; omega),
    fun x => partition_function_expansion h hc ok⟩
  · rintro v (_ | j)
    · exact 𝓦.card_le_pow_self (ite_one_zero _) (by rw [prop_to_field_indicator_unfold]; split_ifs <;> simp)
    · unfold edge_weight_def matrix_entry_conditional; dsimp only [Option.elim]; split_ifs; exacts [gate_structure.comp (hA ..) _, 𝓦.card_le_pow_self _ (.inr rfl)]
  · refine (mono_2 fun _ h => h.2).trans ?_
    generalize count_in_set (valid_pair_predicate row c st) = r at *
    rw [prod_decompose]; simp [eq_card, Fin.card_filter_val_lt]; omega
  · rw [counting_of_eq_sum_indicator, Fintype.sum_option, ← counting_of_eq_sum_indicator]
    refine add_le_add (by split_ifs <;> simp) ((mono_2 (q := fun j : Fin z => j < c) fun j h => by_contra
      fun hj => h (funext fun w => ite_eq_right fun e => hj e.2)).trans (by simp [eq_card, Fin.card_filter_val_lt]))

lemma product_over_fin_z_equals_partition (κ : Fin z → bounded_height_hom_structure) : ∏ j : Fin z, weighted_assignment_eval (fun s => ψ s (eval_column_entry cl j x)) (j < c) (κ j) =
    product_over_columns_group_permutation_cost_bounds ψ c cl (fun j => sign_to_pair (κ j)) (∀ j : Fin z, active_validity_condition (j < c) (κ j)) x := by
  simp only [weighted_assignment_eval, product_over_columns_group_permutation_cost_bounds, prod_mul_distrib, prod_ite_eq_ite_all]

end
end entropy_decomposition_determinant.circuit_complexity_encoding.bounded_approximation_arrays.complex_structure_derivation_valuation_complex
