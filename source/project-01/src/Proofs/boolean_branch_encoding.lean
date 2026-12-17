module

public import Proofs.fin4_decomposition_equiv

@[expose] public section

namespace entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode encode_decode_roundtrip_combinatorics encode_lt_two_pow encode_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace state_machine_mono
variable {n J z : ℕ}

def reduction_map_nonvanishing_coefficient (n : ℕ) : (Fin n → F) ≃ Fin (2 ^ n) := finFunctionFinEquiv (m := 2)
abbrev field_structure_def (n : ℕ) := (Bool ⊕ Fin 4) × Fin n
def conditional_offset (n p : ℕ) (b : Bool) : ℕ := cond b (n - p) p

lemma factor_matrix_trace_bound {l : ℕ} (h : l ≤ n) : ∃ (enc : Fin (2 ^ l) → Fin n → F) (dec : (Fin n → F) → Fin (2 ^ l)),
    (∀ y, dec (enc y) = y) ∧ (∀ y (r : Fin n), ¬ r < l → enc y r = 0) ∧
    ∀ a, (∀ r : Fin n, ¬ r < l → a r = 0) → enc (dec a) = a := by
  refine ⟨fun y => pad_prefix n ((reduction_map_nonvanishing_coefficient l).symm y), fun a => reduction_map_nonvanishing_coefficient l fun r => a (r.castLE h), fun y => ?_,
    fun y r hr => dif_neg hr, fun a ha => funext fun r => ?_⟩
  · simp [pad_prefix]
  · by_cases hr : r < l
    · simp [pad_prefix, hr]
    · simp [pad_prefix, hr, ha r hr]

def boolean_branch_encoding (n p : ℕ) (ch : Option Bool) (e : field_structure_def n) : F := is_unit_of_is_unit_submodule (∃ b, ch = some b ∧ e.1 = .inl b ∧ e.2 < conditional_offset n p b)
def none_branch_encoding (n : ℕ) (ch : Option Bool) (e : field_structure_def n) : F := is_unit_of_is_unit_submodule (ch = none ∧ ∃ k, e.1 = .inr k)

lemma boolean_branch_weight_bound (p : ℕ) (b : Bool) : wt (boolean_branch_encoding n p (some b)) ≤ conditional_offset n p b := by
  refine (card_le_card_of_injOn (t := range (conditional_offset n p b)) (fun e => e.2.1) (fun e he => ?_)
    fun e he e' coroot_commutes_with_other_e k => ?_).trans_eq (card_range _)
  · obtain ⟨_, ⟨⟩, -, k⟩ := (@bool_to_field_eq_one_iff_circuit_complexity_encoding_3 Val.nil_list _).1 (mem_filter.1 he).2
    exact mem_range.2 k
  · obtain ⟨_, ⟨⟩, nat_index_eq, -⟩ := (@bool_to_field_eq_one_iff_circuit_complexity_encoding_3 Val.nil_list _).1 (mem_filter.1 he).2
    obtain ⟨_, ⟨⟩, pair_two_eq_add, -⟩ := (@bool_to_field_eq_one_iff_circuit_complexity_encoding_3 Val.nil_list _).1 (mem_filter.1 coroot_commutes_with_other_e).2
    exact Prod.ext (nat_index_eq.trans pair_two_eq_add.symm) (Fin.ext k)
lemma boolean_branch_none_weight_zero (p : ℕ) : wt (boolean_branch_encoding n p none) = 0 := by simp [wt, boolean_branch_encoding]
lemma none_branch_some_weight_zero (b : Bool) : wt (none_branch_encoding n (some b)) = 0 := by simp [wt, none_branch_encoding]
lemma none_branch_none_weight_bounded : wt (none_branch_encoding n none) ≤ 4 * n := by
  refine (card_le_card_of_injOn (t := (univ : Finset (Fin 4 × Fin n))) (fun e => (e.1.elim (fun _ => 0) id, e.2))
    (fun e he => mem_univ _) fun e he e' coroot_commutes_with_other_e k => ?_).trans_eq (by simp)
  obtain ⟨-, a, nat_index_eq⟩ := (@bool_to_field_eq_one_iff_circuit_complexity_encoding_3 Val.nil_list _).1 (mem_filter.1 he).2
  obtain ⟨-, b, pair_two_eq_add⟩ := (@bool_to_field_eq_one_iff_circuit_complexity_encoding_3 Val.nil_list _).1 (mem_filter.1 coroot_commutes_with_other_e).2
  simp only [nat_index_eq, pair_two_eq_add, Sum.elim_inr, id, Prod.mk.injEq] at k
  exact Prod.ext (by rw [nat_index_eq, pair_two_eq_add, k.1]) k.2

lemma exists_sign_type_decomposition_state_machine_mono {X : Type} {p : ℕ} (hp : p ≤ n) {t : (Fin 4 → X) → ℤ}
    (h : tensor_sign_decomposition_2 (augmented_label := fun _ => X) cycle_depth_indicator ![p, p, n - p, n - p] t) :
    ∃ T : Fin 4 → X → (field_structure_def n → F) → SignType, ∀ x, (t x : weight_data) =
      ∑ d : Fin 4 → field_structure_def n → F, is_unit_of_is_unit_submodule (mask_deterministic (boolean_branch_encoding n p) d) * ∏ v, (T v (x v) (d v) : weight_data) := by
  obtain ⟨A, h1, h2⟩ := h
  generalize hl : (![p, p, n - p, n - p] : Fin 4 → ℕ) = ld at A h1 h2
  have h_log_nonneg_17 : ∀ s, ld s = conditional_offset n p (bool_flag_fin4 s) := fun s => by subst hl; fin_cases s <;> rfl
  choose enc dec e1 e2 phi_preserves_sum_condition using fun s => factor_matrix_trace_bound (n := n) (l := ld s) (by
    rw [h_log_nonneg_17]; cases bool_flag_fin4 s <;> simp [conditional_offset, hp])
  let matrix_rank_and_entry_bound_circuit_complexity_encoding_2 : field_structure_def n → Prop := fun e => ∀ b, e.1 = .inl b → ¬ e.2 < conditional_offset n p b
  let H : ((s : Fin 4) → Fin (2 ^ ld s)) → Fin 4 → Fin n → F := fun y s => enc s (y s)
  refine ⟨fun v x d => if ∀ e, matrix_rank_and_entry_bound_circuit_complexity_encoding_2 e → d e = 0 then A v x fun s => dec s fun r => d (.inl (bool_flag_fin4 s), r) else 0,
    fun x => ?_⟩
  rw [show (t x : weight_data) = ∑ y : (s : Fin 4) → Fin (2 ^ ld s), ∏ v, (A v (x v) y : weight_data) by
    rw [h2]; push_cast; congr!]
  refine Fintype.sum_of_injective (fun y v e => e.1.elim (fun b => H y (branch_index_selector v b) e.2) fun _ => 0)
    (fun y y' k => funext fun s => ?_) _ _ (fun d hd => ?_) fun y => ?_
  · have : H y s = H y' s := funext fun r => by
      simpa only [Sum.elim_inl, involution_is_left_inverse] using congrFun₂ k (flat_energy s) (.inl (bool_flag_fin4 s), r)
    rw [← e1 s (y s), ← e1 s (y' s)]
    exact congrArg (dec s) this
  · by_contra kernel_nonzero
    have hc := prop_to_field_indicator_nonzero_implies_true (left_ne_zero_of_mul kernel_nonzero)
    have hz : ∀ v e, matrix_rank_and_entry_bound_circuit_complexity_encoding_2 e → d v e = 0 := fun v => by
      by_contra k
      exact prod_ne_zero_iff.1 (right_ne_zero_of_mul kernel_nonzero) v (mem_univ _) (by beta_reduce; rw [if_neg k]; rfl)
    refine hd ⟨fun s => dec s fun r => d (flat_energy s) (.inl (bool_flag_fin4 s), r), funext₂ fun v e => ?_⟩
    rcases e with ⟨b | k, r⟩
    swap
    · exact (hz v _ (by rintro _ ⟨⟩)).symm
    have k : ∀ s, H (fun s => dec s fun r => d (flat_energy s) (.inl (bool_flag_fin4 s), r)) s = fun r => d (flat_energy s) (.inl (bool_flag_fin4 s), r) :=
      fun s => phi_preserves_sum_condition s _ fun r hr => hz _ _ (by rintro _ ⟨⟩; rwa [← h_log_nonneg_17])
    simp only [Sum.elim_inl, k, bool_flag_recovers_from_inverse]
    by_cases hr : r < conditional_offset n p b
    · refine hc (some b) _ (indicator_of_true ⟨b, rfl, rfl, hr⟩) _ _ ?_
      have := involution_is_left_inverse (branch_index_selector v b)
      rwa [bool_flag_recovers_from_inverse] at this
    · rw [hz _ _ (by rintro _ ⟨⟩; exact hr), hz _ _ (by rintro _ ⟨⟩; exact hr)]
  · rw [indicator_of_true, one_mul]
    · refine prod_congr rfl fun v _ => ?_
      beta_reduce
      rw [if_pos, h1 v (x v) y fun s => dec s fun r => H y (branch_index_selector v (bool_flag_fin4 s)) r]
      · rfl
      · intro s hs
        rw [(by decide : ∀ v s, (∃ b, cycle_depth_indicator s b = v) → branch_index_selector v (bool_flag_fin4 s) = s) v s hs]
        exact (e1 ..).symm
      · rintro ⟨b | k, r⟩ hd
        exacts [e2 _ _ r (by rw [h_log_nonneg_17, bool_flag_recovers_from_inverse]; exact hd b rfl), rfl]
    · rintro ch ⟨a, r⟩ hm v v' hl
      obtain ⟨b, rfl, rfl, -⟩ := (@bool_to_field_eq_one_iff_circuit_complexity_encoding_3 Val.nil_list _).1 hm
      exact congrArg (H y · r) hl

def mask_selector (f : (Fin 4 → Fin n → F) → SignType × ℤ) (v : Fin 4) (x : Fin n → F) (d : field_structure_def n → F) : SignType × ℤ :=
  if (∀ b r, d (.inl b, r) = 0) ∧ ∀ r, d (.inr v, r) = x r then
    if v = 0 then f fun k r => d (.inr k, r) else (1, 0) else (0, 0)

lemma mask_sum_identity (i : ℕ) (f : (Fin 4 → Fin n → F) → SignType × ℤ) (x : Fin 4 → Fin n → F) :
    ∑ d : Fin 4 → field_structure_def n → F, is_unit_of_is_unit_submodule (mask_deterministic (none_branch_encoding n) d) * ∏ v, mono i (mask_selector f v (x v) (d v)) = mono i (f x) := by
  rw [Fintype.sum_eq_single (fun _ e => e.1.elim (fun _ => 0) fun k => x k e.2) fun d hd => ?_]
  · rw [indicator_of_true, one_mul]
    · simp [mask_selector, Fin.prod_univ_four, mono_sign_zero_exponent]
    · exact fun _ _ _ _ _ _ => rfl
  · by_contra kernel_nonzero
    have hc := prop_to_field_indicator_nonzero_implies_true (left_ne_zero_of_mul kernel_nonzero)
    have hz := fun v => prod_ne_zero_iff.1 (right_ne_zero_of_mul kernel_nonzero) v (mem_univ _)
    simp only [mask_selector, mono_conditional_state_machine_mono_2] at hz
    refine hd (funext₂ fun v e => ?_)
    rcases e with ⟨b | k, r⟩
    · exact (prop_to_field_indicator_nonzero_implies_true (left_ne_zero_of_mul (hz v))).1 b r
    · exact (hc none _ (indicator_of_true ⟨rfl, k, rfl⟩) v k trivial).trans ((prop_to_field_indicator_nonzero_implies_true (left_ne_zero_of_mul (hz k))).2 r)

def state_indicator (st : indexing_structure J z) (k : Fin 3 ⊕ Bool) : F :=
  k.elim (fun c => is_unit_of_is_unit_submodule (∃ a, st = .inr (some (c, a)))) fun b => cond b (is_unit_of_is_unit_submodule (∃ j, st = .inl j)) (is_unit_of_is_unit_submodule (st = .inr none))
def constraint_predicate (κ : ℕ) (s : optional_bool) (k : Fin 3 ⊕ Bool) (m : ℕ) : Prop :=
  s.elim (k.elim ![m ≤ κ, m ≤ κ, m = 0] fun b => cond b True (m = 0)) fun c => cond c
    (k.elim ![m ≤ κ, κ < m, m = 0] fun b => cond b True (m = 0))
    (k.elim ![κ < m, m = 0, True] fun b => cond b (m = 0) True)

lemma constraint_iff {closed_ball_in_X : Type} [Fintype closed_ball_in_X] (κ : ℕ) (s : optional_bool) (st : closed_ball_in_X → indexing_structure J z) :
    (∀ k, constraint_predicate κ s k (wt fun b => state_indicator (st b) k)) ↔ valid_row_add_condition κ s st := by
  have h1 : ∀ c, (wt fun b => state_indicator (st b) (.inl c)) = Q_to_B st c := fun c => by
    simp only [wt, Q_to_B, state_indicator, Sum.elim_inl, @bool_to_field_eq_one_iff_circuit_complexity_encoding_3 Val.nil_list]
  have h2 : (wt fun b => state_indicator (st b) (.inr false)) = 0 ↔ ∀ b, st b ≠ .inr none := by
    simp [wt, state_indicator, @bool_to_field_eq_one_iff_circuit_complexity_encoding_3 Val.nil_list]
  have h3 : (wt fun b => state_indicator (st b) (.inr true)) = 0 ↔ ∀ b j, st b ≠ .inl j := by
    simp [wt, state_indicator, @bool_to_field_eq_one_iff_circuit_complexity_encoding_3 Val.nil_list]
  rcases s with _ | _ | _ <;>
    simp only [constraint_predicate, valid_row_add_condition, Sum.forall, Bool.forall_bool, Fin.forall_fin_succ, h1, Option.elim, cond, Sum.elim_inl,
      Sum.elim_inr, h2, h3] <;> simp <;> tauto

lemma right_state_count_bound {closed_ball_in_X : Type} [Fintype closed_ball_in_X] {κ : ℕ} {st : closed_ball_in_X → indexing_structure J z} (h : valid_row_add_condition κ none st) :
    #{b | (st b).isRight} ≤ 2 * κ := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine (card_le_card (t := univ.filter (fun b => ∃ k, st b = .inr (some (0, k))) ∪
    univ.filter fun b => ∃ k, st b = .inr (some (1, k))) fun b hb => ?_).trans
    ((card_union_le _ _).trans (by unfold Q_to_B at h3 h4; omega))
  have h5 : ¬ ∃ k, st b = .inr (some (2, k)) := by simpa using filter_eq_empty_iff.1 (card_eq_zero.1 h2) (mem_univ b)
  have reduction_coordinate_height_dichotomy := h1 b
  simp only [mem_filter, mem_univ, true_and, mem_union] at hb ⊢
  rcases e : st b with j | _ | ⟨c, k⟩
  · simp [e] at hb
  · exact absurd e reduction_coordinate_height_dichotomy
  · fin_cases c <;> simp_all

theorem zeta_function_exists {B : partition_block (Fin 4 → Fin (2 ^ n)) J z} {lo hi acc R : ℕ} {I : (Fin 4 → Fin (2 ^ n)) → Prop}
    (hG : ∀ j, ∃ p ≤ n, tensor_sign_decomposition_2 (augmented_label := fun _ => Fin (2 ^ n)) cycle_depth_indicator ![p, p, n - p, n - p] (B.t j))
    (hB : B.Spec lo hi acc I) (h1 : lo ≤ R) (h2 : hi + z ≤ R) :
    ∃ S : graded_system (indexing_structure J z) (field_structure_def n) (Fin 3 ⊕ Bool) (Fin n), S.flag = state_indicator ∧
      (∀ i st x, S.term i st x = B.term lo hi i I (fun v => reduction_map_nonvanishing_coefficient n (x v)) st) ∧
      (∀ st, wt (S.mask st (some false)) + wt (S.mask st (some true)) ≤ n) ∧
      (∀ st, wt (S.mask st none) ≤ if st.isRight then 4 * n else 0) ∧ ∀ v st x d, |(S.τ v st x d).2| ≤ R := by
  choose p hp hw using hG
  choose T hT using fun j => exists_sign_type_decomposition_state_machine_mono (hp j) (hw j)
  let f : Option (Fin 3 × Fin (z + 1)) → (Fin 4 → Fin n → F) → SignType × ℤ := fun o x =>
    o.elim (if I fun v => reduction_map_nonvanishing_coefficient n (x v) then (1, 0) else (0, 0)) fun d => B.slice_function lo hi d.1 d.2 fun v => reduction_map_nonvanishing_coefficient n (x v)
  have hf : ∀ o x, |(f o x).2| ≤ R := by
    rintro (_ | ⟨c, k⟩) x
    · simp only [f, Option.elim]
      split_ifs <;> simp
    · have := k.2
      fin_cases c <;> simp [f, partition_block.slice_function, abs_le] <;> omega
  refine ⟨⟨Sum.elim (fun j => boolean_branch_encoding n (p j)) fun _ => none_branch_encoding n, state_indicator, fun v => Sum.elim
    (fun j x d => (T j v (reduction_map_nonvanishing_coefficient n x) d, if v = 0 then -B.h j else 0)) fun o => mask_selector (f o) v⟩, rfl, ?_, ?_, ?_, ?_⟩
  · rintro i (j | o) x
    · simp only [graded_system.term, partition_block.term, Sum.elim_inl, hT, sum_mul, mul_assoc]
      refine sum_congr rfl fun d _ => congrArg _ ?_
      simp only [mono_eq_product_powers i (T ..), prod_mul_distrib]
      simp [Fin.prod_univ_four, mono_sign_zero_exponent]
    · refine (mask_sum_identity i (f o) x).trans ?_
      rcases o with _ | d
      · exact (mono_conditional_state_machine_mono_2 ..).trans (by rw [mono_sign_zero_exponent]; exact mul_one _)
      · rfl
  · rintro (j | o)
    · have := hp j
      exact (add_le_add (boolean_branch_weight_bound _ false) (boolean_branch_weight_bound _ true)).trans (by simp only [conditional_offset, cond]; omega)
    · simp [none_branch_some_weight_zero]
  · rintro (j | o)
    · exact (boolean_branch_none_weight_zero _).le
    · exact none_branch_none_weight_bounded
  · rintro v (j | o) x d
    · have := hB.1 j
      simp only [Sum.elim_inl]
      split_ifs
      · rw [abs_le]; omega
      · simp
    · simp only [Sum.elim_inr, mask_selector]
      split_ifs
      exacts [hf _ _, by simp, by simp]

end state_machine_mono
end
end entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence
