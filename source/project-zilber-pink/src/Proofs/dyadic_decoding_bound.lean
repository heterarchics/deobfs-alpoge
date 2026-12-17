module

public import Proofs.dyadic_decoding_decomposition
public import Proofs.dyadic_enumeration_decoding

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.valid_partition_condition_cone_pairing_decomposition
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option maxRecDepth 8000
noncomputable section

variable {l a bound_composed : ℕ} {𝓜 : decision_tree_structure l} (e : ∀ k, 𝓜.is_compatible_galois_descent_and_valuation_bounds k ↪ Fin (a + 1))
  (cd : 𝓜.decomposition_data_weight_decomposition_proximity → Fin bound_composed → F)
variable {X Λ C T index_data_spec : Type} [Fintype X] [Fintype Λ] [Fintype C] [Fintype index_data_spec] {J M : ℕ}
  (γ : ℕ)
variable (st : X → Λ → Option (Option T)) (op : X → C → (Λ → boolean_formula l) → p_adic_condition)

abbrev rule_entry (index_data_spec : Type) (J M : ℕ) (j : Fin (J + 1)) : Type := index_data_spec × Fin (2 ^ (M - j))
def state_operation_predicate (v : X) : Bool → C ⊕ Λ → Prop := multiplicative_action_instance (st v) (op v)
def option_valued_construction (j : index_data_spec) (p : sigma_index_type J M) : Option X := lookup_via_enumeration γ (state_operation_predicate st op) (rule_entry index_data_spec J M) ⟨p.1, j, p.2⟩
def decode_pair_dyadic_decoding (j : index_data_spec) (s : sigma_pair_index_type J M) : Option T :=
  (option_valued_construction γ st op j s.1).bind fun v => (find_first_satisfying (state_operation_predicate st op v true) s.2).bind (state_join_map (st v))
def eval_lookup_function_definition (cl : Option Λ ↪ (Fin J → F)) (j : index_data_spec) (y : is_good_map J M γ bound_composed l (a + 1)) : F :=
  (option_valued_construction γ st op j y.1).elim 0 fun v =>
    (find_first_satisfying (state_operation_predicate st op v y.2.1) y.2.2.1).elim 0 (evaluate_component_dyadic_decoding e cd (st v) (op v) cl) y.2.2.2
def unique_preimage_property (index_data_spec : Type) [Fintype index_data_spec] (J M : ℕ) : Prop :=
  ∀ v, ∃! p : index_data_spec × sigma_index_type J M, option_valued_construction γ st op p.1 p.2 = some v

variable {γ st op}

lemma card_partition_scaling (h : J ≤ M) (j : Fin (J + 1)) :
    card (rule_entry index_data_spec J M j) * 2 ^ j.1 = card index_data_spec * 2 ^ M := by
  simp only [Fintype.card_prod, Fintype.card_fin, mul_assoc, ← pow_add,
    Nat.sub_add_cancel ((Nat.le_of_lt_succ j.2).trans h)]

lemma main_bound_under_hypothesis (hγ : 1 ≤ γ) (hM : J ≤ M) (h1 : card (C ⊕ Λ) ≤ 2 ^ J)
    (h : 2 * ∑ v, (γ * (1 + small_nats_distinct_mod_p_private (state_operation_predicate st op v true)) + small_nats_distinct_mod_p_private (state_operation_predicate st op v false)) ≤
      card index_data_spec * (2 ^ M * γ)) :
    unique_preimage_property γ st op index_data_spec J M := by
  intro v
  obtain ⟨⟨j, w, q⟩, boolean_component_weight, hu⟩ := unique_encoding_existence (ac := state_operation_predicate st op) (Pl := rule_entry index_data_spec J M) hγ h1
    (fun j => by rwa [← mul_assoc, card_partition_scaling hM, mul_assoc]) v
  exact ⟨⟨w, j, q⟩, boolean_component_weight, fun ⟨w', j', q'⟩ h' => by cases hu ⟨j', w', q'⟩ h'; rfl⟩

lemma weight_bound_by_partition {j : index_data_spec} {p : sigma_index_type J M} {v : X} (h : option_valued_construction γ st op j p = some v) (b : Bool) :
    small_nats_distinct_mod_p_private (state_operation_predicate st op v b) ≤ 2 ^ p.1.1 * cond b 1 γ :=
  sigma_type_weight_bound h b

lemma decode_characterization {j : index_data_spec} {s : sigma_pair_index_type J M} {t : T} :
    decode_pair_dyadic_decoding γ st op j s = some t ↔ ∃ v i, option_valued_construction γ st op j s.1 = some v ∧
      find_first_satisfying (state_operation_predicate st op v true) s.2 = some (.inr i) ∧ st v i = some (some t) := by
  simp [decode_pair_dyadic_decoding, Option.bind_eq_some_iff, Sum.exists, state_join_map, Option.join_eq_some_iff]

lemma pair_uniqueness (h : unique_preimage_property γ st op index_data_spec J M) {s s' : index_data_spec × sigma_pair_index_type J M} {v : X} {i : C ⊕ Λ}
    (c : option_valued_construction γ st op s.1 s.2.1 = some v) (d : find_first_satisfying (state_operation_predicate st op v true) s.2.2 = some i)
    (c' : option_valued_construction γ st op s'.1 s'.2.1 = some v) (d' : find_first_satisfying (state_operation_predicate st op v true) s'.2.2 = some i) :
    s = s' := by
  obtain ⟨j, p, k⟩ := s
  obtain ⟨j', p', k'⟩ := s'
  cases (h v).unique (y₁ := (j, p)) (y₂ := (j', p')) c c'
  cases Fin.ext (enumeration_injective_dyadic_decoding d d')
  rfl

lemma existence_equivalence (h : unique_preimage_property γ st op index_data_spec J M) (t : T) :
    (∃ (j : index_data_spec) (s : sigma_pair_index_type J M), decode_pair_dyadic_decoding γ st op j s = some t) ↔
      ∃ v i, st v i = some (some t) := by
  refine ⟨fun ⟨_, _, hs⟩ => (decode_characterization.1 hs).imp fun _ ⟨i, _, _, hi⟩ => ⟨i, hi⟩,
    fun ⟨v, i, hi⟩ => ?_⟩
  obtain ⟨⟨j, p⟩, hp, -⟩ := h v
  obtain ⟨k, hk⟩ := (enumeration_membership_characterization (weight_bound_by_partition hp true) (.inr i)).1 (by simp [state_operation_predicate, multiplicative_action_instance, state_join_map, hi])
  exact ⟨j, ⟨p, k⟩, decode_characterization.2 ⟨v, i, hp, hk, hi⟩⟩

lemma nonexistence_equivalence (h : unique_preimage_property γ st op index_data_spec J M) (t : T) :
    (∀ (j : index_data_spec) (s : sigma_pair_index_type J M), decode_pair_dyadic_decoding γ st op j s ≠ some t) ↔
      ∀ v i, st v i ≠ some (some t) := by
  simpa only [not_exists] using (existence_equivalence h t).not

lemma unique_preimage_lift (h : unique_preimage_property γ st op index_data_spec J M) {t : T}
    (ht : ∃! p : X × Λ, st p.1 p.2 = some (some t)) :
    ∃! s : index_data_spec × sigma_pair_index_type J M, decode_pair_dyadic_decoding γ st op s.1 s.2 = some t := by
  obtain ⟨⟨v, i⟩, tendsto_v, hu⟩ := ht
  refine existsUnique_of_exists_of_unique (by simpa using (existence_equivalence h t).2 ⟨v, i, tendsto_v⟩)
    fun s s' hs hs' => ?_
  obtain ⟨v₁, i₁, c, d, e₁⟩ := decode_characterization.1 hs
  obtain ⟨v₂, i₂, c', d', e₂⟩ := decode_characterization.1 hs'
  cases hu (v₁, i₁) e₁; cases hu (v₂, i₂) e₂
  exact pair_uniqueness h c d c' d'

lemma cardinality_bound_via_state (h : unique_preimage_property γ st op index_data_spec J M) {A : Type} (S : A → T) :
    #{s : index_data_spec × sigma_pair_index_type J M | ∃ t, decode_pair_dyadic_decoding γ st op s.1 s.2 = some (S t)} ≤
      #{p : X × Λ | ∃ t, st p.1 p.2 = some (some (S t))} := by
  refine card_le_card_of_forall_subsingleton (r := fun s p => option_valued_construction γ st op s.1 s.2.1 = some p.1 ∧
    find_first_satisfying (state_operation_predicate st op p.1 true) s.2.2 = some (.inr p.2)) (fun s hs => ?_)
    fun p _ s₁ h₁ s₂ h₂ => pair_uniqueness h h₁.2.1 h₁.2.2 h₂.2.1 h₂.2.2
  obtain ⟨v, i, c, d, hst⟩ := decode_characterization.1 (mem_filter.1 hs).2.choose_spec
  exact ⟨(v, i), mem_filter.2 ⟨mem_univ _, _, hst⟩, c, d⟩

lemma fin_of_nat_identity (hγ : 1 ≤ γ) (j : Fin (J + 1)) (b : Bool) (s : Fin (2 ^ j.1 * cond b 1 γ)) :
    (Fin.ofNat (2 ^ J * γ + 1) s : ℕ) = s := by
  rw [Fin.val_ofNat, Nat.mod_eq_of_lt]
  have := Nat.pow_le_pow_right two_pos (Nat.lt_succ_iff.1 j.2)
  have := s.2
  cases b <;> simp only [cond_true, cond_false, mul_one] at this <;> nlinarith

def local_partition_function (st : X → Λ → Option (Option T)) (op : X → C → (Λ → boolean_formula l) → p_adic_condition) (x : T → boolean_formula l)
    (v : X) : p_adic_condition :=
  ∑ w : Λ → boolean_formula l, lift_equiv (∀ i, truncation_cone_approximation x (st v i) (w i)) * ∏ c, op v c w

lemma local_product_formula {cl : Option Λ ↪ (Fin J → F)} (hl : cl none = 0) (hc : cd.Injective)
    (h0 : ∀ k, cd k ≠ 0) (hγ : 1 ≤ γ) (base_result_concludes_main_package : ∀ v c, op v c = 1 ∨ 𝓜.shift_le_x Λ (op v c))
    (x : T → boolean_formula l) (j : index_data_spec) :
    product_over_sigma_def e cd J M γ
        (Sum.elim (eval_lookup_function_definition e cd γ st op cl j) fun p => (decode_pair_dyadic_decoding γ st op j p.1).elim 0 x p.2) =
      ∏ p : sigma_index_type J M, (option_valued_construction γ st op j p).elim 1 (local_partition_function st op x) := by
  refine prod_congr rfl fun p _ => ?_
  have matrix_compatibility_under_map : ∀ s : Fin (2 ^ p.1.1 * γ), (Fin.ofNat (2 ^ J * γ + 1) s : ℕ) = s :=
    fin_of_nat_identity hγ p.1 false
  have composition_map_relation_preservation : ∀ s : Fin (2 ^ p.1.1 * 1), (Fin.ofNat (2 ^ J * γ + 1) s : ℕ) = s :=
    fin_of_nat_identity hγ p.1 true
  simp only [Sum.elim_inl, Sum.elim_inr, eval_lookup_function_definition, decode_pair_dyadic_decoding, matrix_compatibility_under_map, composition_map_relation_preservation]
  rcases hp : option_valued_construction γ st op j p with _ | v
  · refine (sum_over_support_times_product e cd (fun _ => none) (fun _ : C => 1) (fun _ => none) (fun _ => none) hl hc h0
      (by simp) (by simp [multiplicative_action_instance, Sum.forall]) (by simp [multiplicative_action_instance, state_join_map, Sum.forall]) (by simp) x).trans
      ((sum_congr rfl fun w _ => ?_).trans (indicator_delta_right 0 fun _ => 1))
    simp [truncation_cone_approximation, funext_iff]
  · simp only [Option.elim_some, Option.bind_some, local_partition_function]
    exact sum_over_support_times_product e cd _ _ _ _ hl hc h0 (base_result_concludes_main_package v) (enumeration_membership_characterization (weight_bound_by_partition hp false))
      (enumeration_membership_characterization (weight_bound_by_partition hp true)) (fun _ _ _ a b => Fin.ext (enumeration_injective_dyadic_decoding a b)) x

lemma global_product_formula (h : unique_preimage_property γ st op index_data_spec J M) {cl : Option Λ ↪ (Fin J → F)} (hl : cl none = 0)
    (hc : cd.Injective) (h0 : ∀ k, cd k ≠ 0) (hγ : 1 ≤ γ)
    (base_result_concludes_main_package : ∀ v c, op v c = 1 ∨ 𝓜.shift_le_x Λ (op v c)) (x : T → boolean_formula l) :
    ∏ j : index_data_spec, product_over_sigma_def e cd J M γ
        (Sum.elim (eval_lookup_function_definition e cd γ st op cl j) fun p => (decode_pair_dyadic_decoding γ st op j p.1).elim 0 x p.2) =
      ∏ v, local_partition_function st op x v := by
  simp only [local_product_formula e cd hl hc h0 hγ base_result_concludes_main_package x]
  rw [← Fintype.prod_prod_type']
  exact prod_option_elim_eq_prod _ _ fun v _ => h v

lemma false_branch_weight_sum : ∑ v, small_nats_distinct_mod_p_private (state_operation_predicate st op v false) =
    #{p : X × Λ | st p.1 p.2 ≠ none} + #{p : X × C | op p.1 p.2 ≠ 1} := by
  simp only [small_nats_distinct_mod_p_private, card_filter, Fintype.sum_sum_type, sum_add_distrib, Fintype.sum_prod_type]
  rw [add_comm]
  congr! 4 <;> rfl

lemma true_branch_weight_sum :
    ∑ v, small_nats_distinct_mod_p_private (state_operation_predicate st op v true) = #{p : X × Λ | ∃ t, st p.1 p.2 = some (some t)} := by
  simp only [small_nats_distinct_mod_p_private, card_filter, Fintype.sum_sum_type, Fintype.sum_prod_type]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_eq_zero fun c _ => if_neg (by simp [state_operation_predicate, multiplicative_action_instance, state_join_map]), zero_add]
  congr! with i
  simp [state_operation_predicate, multiplicative_action_instance, state_join_map, Option.ne_none_iff_exists', Option.join_eq_some_iff]

lemma cardinality_bound_inl_inr {auxiliary_structure_hypotheses_transcendence_flatness_framework structure_main_conditions : Type} [Fintype auxiliary_structure_hypotheses_transcendence_flatness_framework] {st : X → Λ → Option (Option (auxiliary_structure_hypotheses_transcendence_flatness_framework ⊕ structure_main_conditions))}
    (h : ∀ o, ∃! p : X × Λ, st p.1 p.2 = some (some (.inl o))) :
    #{p : X × Λ | ∃ t, st p.1 p.2 = some (some t)} ≤
      card auxiliary_structure_hypotheses_transcendence_flatness_framework + #{p : X × Λ | ∃ t, st p.1 p.2 = some (some (.inr t))} := by
  refine (card_le_card fun p hp => ?_).trans ((card_union_le _ _).trans (Nat.add_le_add_right
    ((card_image_le (f := fun o => (h o).exists.choose)).trans_eq card_univ) _))
  obtain ⟨t | t, ht⟩ := (mem_filter.1 hp).2
  · exact mem_union_left _ (mem_image.2 ⟨t, mem_univ _, (h t).unique (h t).exists.choose_spec ht⟩)
  · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, t, ht⟩)

lemma weighted_sum_bound_dyadic_decoding_3 {Z : ℕ} (hγ : 1 ≤ γ) (one_point_weighted_sum_probabilistic_independence_bounds : 1 ≤ Z) (h : card (C ⊕ Λ) ≤ 2 * Z) :
    ∑ v, (γ * (1 + small_nats_distinct_mod_p_private (state_operation_predicate st op v true)) + small_nats_distinct_mod_p_private (state_operation_predicate st op v false)) ≤
      card X * (5 * Z * γ) := by
  refine (sum_le_card_nsmul _ _ (5 * Z * γ) fun v _ => ?_).trans (by simp)
  have c (b) : small_nats_distinct_mod_p_private (state_operation_predicate st op v b) ≤ 2 * Z := (card_filter_le _ _).trans (card_univ.trans_le h)
  nlinarith [c true, c false]

end
end entropy_decomposition_determinant.circuit_complexity_encoding.valid_partition_condition_cone_pairing_decomposition
