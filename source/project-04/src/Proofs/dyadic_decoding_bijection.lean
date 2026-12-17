module

public import Proofs.dyadic_decoding_encoding
public import Proofs.dyadic_level_enumeration

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.valid_partition_condition_cone_pairing_decomposition
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option maxRecDepth 8000
noncomputable section

variable {l a index_degree : ℕ} {𝓜 : decision_tree_structure l} (e : ∀ k, 𝓜.mass_structure k ↪ Fin (a + 1)) (cd : 𝓜.bool_prod_fin_succ2 → Fin index_degree → F)
variable {X Λ C T source_index_type : Type} [Fintype X] [Fintype Λ] [Fintype C] [Fintype source_index_type] {J M : ℕ} (γ : ℕ)
variable (st : X → Λ → Option (Option T)) (op : X → C → (Λ → boolean_formula l) → main_structure_valuation_derivation_bounds_2)

abbrev rule_entry (source_index_type : Type) (J M : ℕ) (j : Fin (J + 1)) : Type := source_index_type × Fin (2 ^ (M - j))
def state_operation_predicate (v : X) : Bool → C ⊕ Λ → Prop := base_tag_true (st v) (op v)
def option_valued_construction (j : source_index_type) (p : sigma_index_type J M) : Option X := decode_dyadic_level γ (state_operation_predicate st op) (rule_entry source_index_type J M) ⟨p.1, j, p.2⟩
def decode_pair_dyadic_decoding (j : source_index_type) (s : sigma_pair_index_type J M) : Option T :=
  (option_valued_construction γ st op j s.1).bind fun v => (find_first_satisfying (state_operation_predicate st op v true) s.2).bind (state_join_map (st v))
def eval_left_branch (cl : Option Λ ↪ (Fin J → F)) (j : source_index_type) (y : is_minimal_regular_neg J M γ index_degree l (a + 1)) : F :=
  (option_valued_construction γ st op j y.1).elim 0 fun v => (find_first_satisfying (state_operation_predicate st op v y.2.1) y.2.2.1).elim 0 (evaluate_component_dyadic_decoding e cd (st v) (op v) cl) y.2.2.2
def bijective_decoding (source_index_type : Type) [Fintype source_index_type] (J M : ℕ) : Prop := ∀ v, ∃! p : source_index_type × sigma_index_type J M, option_valued_construction γ st op p.1 p.2 = some v

variable {γ st op}

lemma cardinality_scaling (h : J ≤ M) (j : Fin (J + 1)) : card (rule_entry source_index_type J M j) * 2 ^ j.1 = card source_index_type * 2 ^ M := by
  rw [Fintype.card_prod, Fintype.card_fin, mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)]

lemma bijective_decoding_from_counting (hγ : 1 ≤ γ) (hM : J ≤ M) (h1 : card (C ⊕ Λ) ≤ 2 ^ J)
    (h : 2 * ∑ v, (γ * (1 + count_ones (state_operation_predicate st op v true)) + count_ones (state_operation_predicate st op v false)) ≤ card source_index_type * (2 ^ M * γ)) :
    bijective_decoding γ st op source_index_type J M := fun v => by
  obtain ⟨⟨c, j, p⟩, hp, hu⟩ := unique_decoding_existence (Pl := rule_entry source_index_type J M) hγ h1
    (fun j => by rwa [← mul_assoc, cardinality_scaling hM, mul_assoc]) v
  exact ⟨(j, ⟨c, p⟩), hp, fun ⟨j', c', p'⟩ h => by cases hu ⟨c', j', p'⟩ h; rfl⟩

lemma weight_bound_dyadic_decoding {j : source_index_type} {p : sigma_index_type J M} {v : X} (h : option_valued_construction γ st op j p = some v) (b : Bool) :
    count_ones (state_operation_predicate st op v b) ≤ 2 ^ p.1.1 * cond b 1 γ := decoded_element_satisfies_bound h b

lemma decode_pair_spec {j : source_index_type} {s : sigma_pair_index_type J M} {t : T} : decode_pair_dyadic_decoding γ st op j s = some t ↔ ∃ v i, option_valued_construction γ st op j s.1 = some v ∧
    find_first_satisfying (state_operation_predicate st op v true) s.2 = some (.inr i) ∧ st v i = some (some t) := by
  simp [decode_pair_dyadic_decoding, Option.bind_eq_some_iff, state_join_map, Option.join_eq_some_iff]

lemma decode_pair_injective_dyadic_decoding (h : bijective_decoding γ st op source_index_type J M) {s s' : source_index_type × sigma_pair_index_type J M} {v : X} {i : C ⊕ Λ}
    (c : option_valued_construction γ st op s.1 s.2.1 = some v) (d : find_first_satisfying (state_operation_predicate st op v true) s.2.2 = some i)
    (c' : option_valued_construction γ st op s'.1 s'.2.1 = some v) (d' : find_first_satisfying (state_operation_predicate st op v true) s'.2.2 = some i) : s = s' := by
  obtain ⟨j, p, s⟩ := s
  obtain ⟨j', p', s'⟩ := s'
  cases (h v).unique (y₁ := (j, p)) (y₂ := (j', p')) c c'
  rw [show s = s' from Fin.ext (enumeration_injectivity d d')]

lemma decode_exists_iff (h : bijective_decoding γ st op source_index_type J M) (t : T) :
    (∃ (j : source_index_type) (s : sigma_pair_index_type J M), decode_pair_dyadic_decoding γ st op j s = some t) ↔ ∃ v i, st v i = some (some t) := by
  refine ⟨fun ⟨j, s, h⟩ => let ⟨v, i, h⟩ := decode_pair_spec.1 h; ⟨v, i, h.2.2⟩, fun ⟨v, i, hi⟩ => ?_⟩
  obtain ⟨⟨j, p⟩, hp, -⟩ := h v
  obtain ⟨s, hs⟩ := (enumeration_surjectivity (weight_bound_dyadic_decoding hp true) (.inr i)).1 (by simp [state_operation_predicate, base_tag_true, state_join_map, hi])
  exact ⟨j, ⟨p, s⟩, decode_pair_spec.2 ⟨v, i, hp, hs, hi⟩⟩

lemma decode_never_iff (h : bijective_decoding γ st op source_index_type J M) (t : T) :
    (∀ (j : source_index_type) (s : sigma_pair_index_type J M), decode_pair_dyadic_decoding γ st op j s ≠ some t) ↔ ∀ v i, st v i ≠ some (some t) := by
  simp only [ne_eq, ← not_exists, decode_exists_iff h]

lemma unique_decode_lift (h : bijective_decoding γ st op source_index_type J M) {t : T} (ht : ∃! p : X × Λ, st p.1 p.2 = some (some t)) :
    ∃! s : source_index_type × sigma_pair_index_type J M, decode_pair_dyadic_decoding γ st op s.1 s.2 = some t := by
  obtain ⟨p, hp, hu⟩ := ht
  obtain ⟨j, s, hs⟩ := (decode_exists_iff h t).2 ⟨_, _, hp⟩
  refine ⟨(j, s), hs, fun s' hs' => ?_⟩
  obtain ⟨v, i, c1, c2, matrix_divisibility_implies_subspace_preservation⟩ := decode_pair_spec.1 hs
  obtain ⟨v', i', d1, d2, d3⟩ := decode_pair_spec.1 hs'
  cases (hu (v, i) matrix_divisibility_implies_subspace_preservation).trans (hu (v', i') d3).symm
  exact decode_pair_injective_dyadic_decoding h d1 d2 c1 c2

lemma decode_cardinality_bound (h : bijective_decoding γ st op source_index_type J M) {A : Type} (S : A → T) :
    #{s : source_index_type × sigma_pair_index_type J M | ∃ t, decode_pair_dyadic_decoding γ st op s.1 s.2 = some (S t)} ≤
      #{p : X × Λ | ∃ t, st p.1 p.2 = some (some (S t))} := by
  refine card_le_card_of_forall_subsingleton' (fun (p : X × Λ) (s : source_index_type × sigma_pair_index_type J M) => option_valued_construction γ st op s.1 s.2.1 = some p.1 ∧
    find_first_satisfying (state_operation_predicate st op p.1 true) s.2.2 = some (.inr p.2)) (fun s hs => ?_) fun p _ s hs s' hs' => ?_
  · obtain ⟨t, ht⟩ := (mem_filter.1 hs).2
    obtain ⟨v, i, c1, c2, matrix_divisibility_implies_subspace_preservation⟩ := decode_pair_spec.1 ht
    exact ⟨(v, i), mem_filter.2 ⟨mem_univ _, t, matrix_divisibility_implies_subspace_preservation⟩, c1, c2⟩
  · exact decode_pair_injective_dyadic_decoding h hs.2.1 hs.2.2 hs'.2.1 hs'.2.2

lemma fin_cast_identity (hγ : 1 ≤ γ) (j : Fin (J + 1)) (b : Bool) (s : Fin (2 ^ j.1 * cond b 1 γ)) :
    (Fin.ofNat (2 ^ J * γ + 1) s : ℕ) = s :=
  Nat.mod_eq_of_lt (s.2.trans (Nat.lt_succ_of_le (Nat.mul_le_mul (pow_two_mono_sorting_network_permutation_bounds (by omega)) (by cases b <;> simp [hγ]))))

def local_weight_sum (st : X → Λ → Option (Option T)) (op : X → C → (Λ → boolean_formula l) → main_structure_valuation_derivation_bounds_2) (x : T → boolean_formula l) (v : X) : main_structure_valuation_derivation_bounds_2 :=
  ∑ w : Λ → boolean_formula l, ite_one_zero (∀ i, truncation_cone_approximation x (st v i) (w i)) * ∏ c, op v c w

lemma global_product_factorization {cl : Option Λ ↪ (Fin J → F)} (hl : cl none = 0) (hc : cd.Injective) (h0 : ∀ k, cd k ≠ 0) (hγ : 1 ≤ γ)
    (base_result_concludes_main_package : ∀ v c, op v c = 1 ∨ 𝓜.cone_small_valuation Λ (op v c)) (x : T → boolean_formula l) (j : source_index_type) :
    product_over_sigma_def e cd J M γ (Sum.elim (eval_left_branch e cd γ st op cl j) fun p => (decode_pair_dyadic_decoding γ st op j p.1).elim 0 x p.2) =
      ∏ p : sigma_index_type J M, (option_valued_construction γ st op j p).elim 1 (local_weight_sum st op x) := by
  simp only [product_over_sigma_def, Sum.elim_inl, Sum.elim_inr, eval_left_branch, decode_pair_dyadic_decoding, fin_cast_identity hγ _ true, fin_cast_identity hγ _ false]
  refine prod_congr rfl fun p _ => ?_
  rcases hp : option_valued_construction γ st op j p with _ | v
  · refine (sum_expansion_with_valuation e cd (C := C) (fun _ => none) (fun _ => 1) (fun _ => none) (fun _ => none) hl hc h0
      (fun _ => .inl rfl) (by rintro (_ | _) <;> simp [base_tag_true]) (by rintro (_ | _) <;> simp [base_tag_true, state_join_map]) (by simp)
      x).trans ?_
    simpa [truncation_cone_approximation, funext_iff] using sum_ite_eq_right (K := main_structure_valuation_derivation_bounds_2) (0 : Λ → boolean_formula l) fun _ => 1
  · simp only [Option.elim_some, Option.bind_some]
    exact sum_expansion_with_valuation e cd (st v) (op v) (fun s : Fin (2 ^ p.1.1 * γ) => find_first_satisfying (state_operation_predicate st op v false) s)
      (fun s : Fin (2 ^ p.1.1 * 1) => find_first_satisfying (state_operation_predicate st op v true) s) hl hc h0 (base_result_concludes_main_package v) (enumeration_surjectivity (weight_bound_dyadic_decoding hp false))
      (enumeration_surjectivity (weight_bound_dyadic_decoding hp true)) (fun _ _ _ p q => Fin.ext (enumeration_injectivity p q)) x

lemma product_over_indices (h : bijective_decoding γ st op source_index_type J M) {cl : Option Λ ↪ (Fin J → F)} (hl : cl none = 0) (hc : cd.Injective)
    (h0 : ∀ k, cd k ≠ 0) (hγ : 1 ≤ γ) (base_result_concludes_main_package : ∀ v c, op v c = 1 ∨ 𝓜.cone_small_valuation Λ (op v c)) (x : T → boolean_formula l) :
    ∏ j : source_index_type, product_over_sigma_def e cd J M γ (Sum.elim (eval_left_branch e cd γ st op cl j) fun p => (decode_pair_dyadic_decoding γ st op j p.1).elim 0 x p.2) =
      ∏ v, local_weight_sum st op x v := by
  simp only [global_product_factorization e cd hl hc h0 hγ base_result_concludes_main_package]
  rw [← Fintype.prod_prod_type']
  exact prod_option_elim_eq_prod (fun q : source_index_type × sigma_index_type J M => option_valued_construction γ st op q.1 q.2) _ fun v _ => h v

lemma sum_count_nonnone_plus_nonidentity : ∑ v, count_ones (state_operation_predicate st op v false) =
    #{p : X × Λ | st p.1 p.2 ≠ none} + #{p : X × C | op p.1 p.2 ≠ 1} := by
  simp only [count_ones, card_filter, Fintype.sum_sum_type, Fintype.sum_prod_type, sum_add_distrib]
  rw [add_comm]
  congr!

lemma sum_count_double_some : ∑ v, count_ones (state_operation_predicate st op v true) = #{p : X × Λ | ∃ t, st p.1 p.2 = some (some t)} := by
  simp only [count_ones, card_filter, Fintype.sum_sum_type, Fintype.sum_prod_type]
  refine sum_congr rfl fun v _ => ?_
  simp [state_operation_predicate, base_tag_true, state_join_map, Option.ne_none_iff_exists', Option.join_eq_some_iff]

lemma card_double_some_bound {delta_integrality_condition mu_bound_def : Type} [Fintype delta_integrality_condition] {st : X → Λ → Option (Option (delta_integrality_condition ⊕ mu_bound_def))}
    (h : ∀ o, ∃! p : X × Λ, st p.1 p.2 = some (some (.inl o))) :
    #{p : X × Λ | ∃ t, st p.1 p.2 = some (some t)} ≤
      card delta_integrality_condition + #{p : X × Λ | ∃ t, st p.1 p.2 = some (some (.inr t))} := by
  refine le_trans (card_le_card fun p hp => ?_) ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_image_le (s := univ) (f := fun o => (h o).choose)) _))
  obtain ⟨o | t, ht⟩ := (mem_filter.1 hp).2
  · exact mem_union_left _ (mem_image.2 ⟨o, mem_univ _, ((h o).choose_spec.2 p ht).symm⟩)
  · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, t, ht⟩)

lemma weighted_sum_bound_dyadic_decoding_2 {Z : ℕ} (hγ : 1 ≤ γ) (morphism_evaluation_at_points : 1 ≤ Z) (h : card (C ⊕ Λ) ≤ 2 * Z) :
    ∑ v, (γ * (1 + count_ones (state_operation_predicate st op v true)) + count_ones (state_operation_predicate st op v false)) ≤ card X * (5 * Z * γ) := by
  refine sum_le_card_nsmul univ _ _ fun v _ => ?_
  have h1 : count_ones (state_operation_predicate st op v true) ≤ 2 * Z := (card_le_univ _).trans h
  have h2 : count_ones (state_operation_predicate st op v false) ≤ 2 * Z := (card_le_univ _).trans h
  nlinarith [Nat.mul_le_mul_left γ h1, Nat.mul_le_mul_right Z hγ, Nat.mul_le_mul_left γ morphism_evaluation_at_points]

end
end entropy_decomposition_determinant.circuit_complexity_encoding.valid_partition_condition_cone_pairing_decomposition
