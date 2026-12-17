module
public import Auxiliary.sorting_network
public import Mathlib.Algebra.CharP.Two

@[expose] public section

namespace cone_color_count.gray_code_binary_enumeration
open sorting_network_permutation_bounds
set_option linter.unusedSectionVars false

abbrev binary_list_type (u : ℕ) := List (bool_vec u × Fin u)
def cons_bit {u} (b : ZMod 2) (p : bool_vec u) : bool_vec (u + 1) := Fin.cons b p
def lift {u} (L : binary_list_type u) : binary_list_type (u + 1) := L.map fun l => (cons_bit 0 l.1, l.2.succ)
def gray_code_list : ∀ u, binary_list_type u
  | 0 => []
  | u + 1 => (cons_bit 1 0, 0) :: lift (gray_code_list u)
def gray_code_list_alt : ∀ u, binary_list_type u
  | 0 => []
  | u + 1 => lift (gray_code_list_alt u) ++ (cons_bit 1 1, 0) :: lift (gray_code_list u)
def all_ones_list : ∀ u, binary_list_type u
  | 0 => []
  | u + 1 => (cons_bit 1 1, 0) :: lift (all_ones_list u)
def val : ∀ {u}, bool_vec u → ℕ
  | 0, _ => 0
  | u + 1, p => (p 0).val * 2 ^ u + val (Fin.tail p)

variable {u : ℕ} {α β : Type} [LinearOrder α] [LinearOrder β] {key : α → β}

private lemma zmod_two_cases : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide

lemma cons_add_add (a b) (p q : bool_vec u) : cons_bit a p + cons_bit b q = cons_bit (a + b) (p + q) := by
  funext i; induction i using Fin.cases <;> simp [cons_bit]
lemma binary_recursion {P : bool_vec (u + 1) → Prop} (h0 : ∀ p, P (cons_bit 0 p)) (h1 : ∀ p, P (cons_bit 1 p)) (p) : P p := by
  rw [← Fin.cons_self_tail p]
  rcases zmod_two_cases (p 0) with h | h <;> rw [h]
  exacts [h0 _, h1 _]
lemma val_cons_zero_gray_code_binary_enumeration_3 (p : bool_vec u) : val (cons_bit 0 p) = val p := by
  simp [val, cons_bit]
lemma val_cons_one_gray_code_binary_enumeration_3 (p : bool_vec u) : val (cons_bit 1 p) = 2 ^ u + val p := by
  simp [val, cons_bit, show (1 : ZMod 2).val = 1 from rfl]
lemma zmod_two_one_plus_one : (1 + 1 : ZMod 2) = 0 := by
  decide
lemma val_complement (p : bool_vec u) : val (p + 1) + val p + 1 = 2 ^ u := by
  induction u with
  | zero => simp [val]
  | succ u ih =>
    rw [show (1 : bool_vec (u + 1)) = cons_bit 1 1 from (Fin.cons_self_tail 1).symm]
    induction p using binary_recursion with
    | h0 p => rw [cons_add_add, zero_add, val_cons_zero_gray_code_binary_enumeration_3, val_cons_one_gray_code_binary_enumeration_3, pow_succ]; have := ih p; omega
    | h1 p => rw [cons_add_add, zmod_two_one_plus_one, val_cons_zero_gray_code_binary_enumeration_3, val_cons_one_gray_code_binary_enumeration_3, pow_succ]; have := ih p; omega
lemma val_zero_gray_code_binary_enumeration_3 : val (0 : bool_vec u) = 0 := by
  induction u with
  | zero => rfl
  | succ u ih => rw [show (0 : bool_vec (u + 1)) = cons_bit 0 0 from (Fin.cons_self_tail 0).symm, val_cons_zero_gray_code_binary_enumeration_3, ih]

noncomputable def fold_list : binary_list_type u → (bool_vec u → α) → bool_vec u → α
  | [], it => it
  | l :: L, it => fold_list L (comparator_step l it)
lemma fold_append (L L' : binary_list_type u) (it : bool_vec u → α) : fold_list (L ++ L') it = fold_list L' (fold_list L it) := by
  induction L generalizing it with
  | nil => rfl
  | cons l L ih => exact ih _
lemma eval_append_key_preserved (L L' : binary_list_type u) (it : bool_vec u → α) (h : decomposition_data_permutation_extension key (L ++ L') it) :
    decomposition_data_permutation_extension key L' (fold_list L it) := by
  induction L generalizing it with
  | nil => exact h
  | cons l L ih => exact ih _ h.2
lemma fold_cons_succ_commute (l : bool_vec u × Fin u) (it : bool_vec (u + 1) → α) (b) :
    (fun p => comparator_step (cons_bit 0 l.1, l.2.succ) it (cons_bit b p)) = comparator_step l fun p => it (cons_bit b p) := by
  funext p
  simp only [comparator_step, cons_add_add, add_zero, show cons_bit b p l.2.succ = p l.2 from Fin.cons_succ _ _ _]
lemma fold_lift_commute (L : binary_list_type u) (it : bool_vec (u + 1) → α) (b p) :
    fold_list (lift L) it (cons_bit b p) = fold_list L (fun p => it (cons_bit b p)) p := by
  induction L generalizing it with
  | nil => rfl
  | cons l L ih =>
    simp only [lift, List.map_cons, fold_list] at ih ⊢
    rw [ih, fold_cons_succ_commute]
lemma key_prop_lift_down (L : binary_list_type u) (it : bool_vec (u + 1) → α) (b) (h : decomposition_data_permutation_extension key (lift L) it) :
    decomposition_data_permutation_extension key L fun p => it (cons_bit b p) := by
  induction L generalizing it with
  | nil => trivial
  | cons l L ih =>
    refine And.intro (fun p hp => ?_) (by rw [← fold_cons_succ_commute]; exact ih _ h.2)
    have := h.1 (cons_bit b p); simp only [cons_add_add, add_zero] at this; exact this hp
lemma min_branch_left_eval (x p : bool_vec u) (it : bool_vec (u + 1) → α) :
    comparator_step (cons_bit 1 x, 0) it (cons_bit 0 p) = min (it (cons_bit 0 p)) (it (cons_bit 1 (p + x))) := by
  have h0 : cons_bit 0 p 0 = 0 := Fin.cons_zero _ _
  simp only [comparator_step]; rw [h0, if_pos rfl, cons_add_add, zero_add]
lemma mixed_sub (x p : bool_vec u) (it : bool_vec (u + 1) → α) :
    comparator_step (cons_bit 1 x, 0) it (cons_bit 1 p) = max (it (cons_bit 1 p)) (it (cons_bit 0 (p + x))) := by
  have h0 : cons_bit 1 p 0 = 1 := Fin.cons_zero _ _
  simp only [comparator_step]; rw [h0, if_neg (by decide), cons_add_add, zmod_two_one_plus_one]

lemma eval_leaf_exists (l) (it : bool_vec u → α) (p) : ∃ q, comparator_step l it p = it q := by
  unfold comparator_step
  split_ifs
  · rcases min_choice (it p) (it (p + l.1)) with h | h <;> exact ⟨_, h⟩
  · rcases max_choice (it p) (it (p + l.1)) with h | h <;> exact ⟨_, h⟩
lemma tree_eval_exists (L : binary_list_type u) (it : bool_vec u → α) (p) : ∃ q, fold_list L it p = it q := by
  induction L generalizing it with
  | nil => exact ⟨p, rfl⟩
  | cons l L ih =>
    obtain ⟨q, hq⟩ := ih (comparator_step l it)
    obtain ⟨r, hr⟩ := eval_leaf_exists l it q
    exact ⟨r, hq.trans hr⟩
lemma tree_eval_factorization (L : binary_list_type u) (hL : ∀ l ∈ L, l.1 l.2 = 1) (it : bool_vec u → α) (p) :
    ∃ q, it p = fold_list L it q := by
  induction L generalizing it p with
  | nil => exact ⟨p, rfl⟩
  | cons l L ih =>
    have hl := hL l (by simp)
    have e : p + l.1 + l.1 = p := funext fun i => by simp [add_assoc, CharTwo.add_self_eq_zero]
    obtain ⟨r, hr⟩ : ∃ r, comparator_step l it r = it p := by
      rcases le_total (it p) (it (p + l.1)) with h' | h' <;> rcases zmod_two_cases (p l.2) with h | h <;>
        [use p; use p + l.1; use p + l.1; use p] <;> simp +decide [comparator_step, h, hl, h', e]
    obtain ⟨q, hq⟩ := ih (fun l' h' => hL l' (by simp [h'])) (comparator_step l it) r
    exact ⟨q, hr.symm.trans hq⟩

def monotone_on_val (it : bool_vec u → α) : Prop := ∀ p q, val p ≤ val q → it p ≤ it q
def Nat_index_type (it : bool_vec u → α) : Prop := ∀ t, ∃ a b, (∀ p, t ≤ it p ↔ a ≤ val p ∧ val p < b) ∨
  ∀ p, t ≤ it p ↔ ¬ (a ≤ val p ∧ val p < b)

lemma min_add_x {L : binary_list_type u} (ih : ∀ it : bool_vec u → α, Nat_index_type it → monotone_on_val (fold_list L it)) (it : bool_vec (u + 1) → α)
    (h0 : Nat_index_type fun p => it (cons_bit 0 p)) (h1 : Nat_index_type fun p => it (cons_bit 1 p))
    (h : ∀ t p q, t ≤ it (cons_bit 0 p) → t ≤ it (cons_bit 1 q)) : monotone_on_val (fold_list (lift L) it) := by
  intro P Q hPQ
  induction P using binary_recursion <;> induction Q using binary_recursion <;>
    simp only [fold_lift_commute, val_cons_zero_gray_code_binary_enumeration_3, val_cons_one_gray_code_binary_enumeration_3] at hPQ ⊢ <;> rename_i p q
  · exact ih _ h0 p q hPQ
  · obtain ⟨p', hp⟩ := tree_eval_exists L (fun p => it (cons_bit 0 p)) p
    obtain ⟨q', hq⟩ := tree_eval_exists L (fun p => it (cons_bit 1 p)) q
    rw [hp, hq]; exact h _ p' q' le_rfl
  · have := val_complement q; omega
  · exact ih _ h1 p q (by omega)

lemma bounded_eval_via_tree (u) : ∀ it : bool_vec u → α, Nat_index_type it → monotone_on_val (fold_list (gray_code_list u) it) := by
  induction u with
  | zero => intro it _ p q _; rw [Subsingleton.elim p q]
  | succ u ih =>
    intro it hb
    simp only [gray_code_list, fold_list]
    refine min_add_x ih _ ?_ ?_ ?_ <;> simp only [min_branch_left_eval, mixed_sub, add_zero]
    rotate_right
    · intro t p q hpq
      rcases hb t with ⟨a, b, hS | hS⟩ <;>
        simp only [le_min_iff, le_max_iff, hS, val_cons_zero_gray_code_binary_enumeration_3, val_cons_one_gray_code_binary_enumeration_3] at hpq ⊢ <;>
        have := val_complement p <;> have := val_complement q <;> omega
    all_goals
      intro t
      rcases hb t with ⟨a, b, hS | hS⟩ <;> simp only [le_min_iff, le_max_iff, hS, val_cons_zero_gray_code_binary_enumeration_3, val_cons_one_gray_code_binary_enumeration_3] <;>
        by_cases h1 : 2 ^ u ≤ a <;> by_cases h2 : b ≤ 2 ^ u <;>
        first
        | exact ⟨a, b - 2 ^ u, .inl fun p => by have := val_complement p; omega⟩
        | exact ⟨a, b - 2 ^ u, .inr fun p => by have := val_complement p; omega⟩
        | exact ⟨a - 2 ^ u, b - 2 ^ u, .inl fun p => by have := val_complement p; omega⟩
        | exact ⟨a - 2 ^ u, b - 2 ^ u, .inr fun p => by have := val_complement p; omega⟩
        | exact ⟨a, b, .inl fun p => by have := val_complement p; omega⟩
        | exact ⟨a, b, .inr fun p => by have := val_complement p; omega⟩
        | exact ⟨b - 2 ^ u, a, .inl fun p => by have := val_complement p; omega⟩
        | exact ⟨b - 2 ^ u, a, .inr fun p => by have := val_complement p; omega⟩

lemma monotone_on_val.bounded_iff_threshold {it : bool_vec u → α} (h : monotone_on_val it) (t : α) : ∃ a, ∀ p, t ≤ it p ↔ a ≤ val p := by
  classical
  by_cases hex : ∃ n p, val p = n ∧ t ≤ it p
  · refine ⟨Nat.find hex, fun p => ⟨fun hp => Nat.find_min' hex ⟨p, rfl, hp⟩, fun hp => ?_⟩⟩
    obtain ⟨p0, h0, ht⟩ := Nat.find_spec hex
    exact ht.trans (h p0 p (by omega))
  · refine ⟨2 ^ u, fun p => ⟨fun hp => (hex ⟨_, p, rfl, hp⟩).elim, fun hp => ?_⟩⟩
    have := val_complement p; omega

lemma bounded_eval_via_dual_tree (u) : ∀ it : bool_vec u → α, monotone_on_val (fold_list (gray_code_list_alt u) it) := by
  induction u with
  | zero => intro it p q _; rw [Subsingleton.elim p q]
  | succ u ih =>
    intro it
    simp only [gray_code_list_alt, fold_append, fold_list]
    refine min_add_x (bounded_eval_via_tree u) _ ?_ ?_ ?_ <;> simp only [min_branch_left_eval, mixed_sub, fold_lift_commute] <;> intro t <;>
      obtain ⟨a, ha⟩ := (ih fun p => it (cons_bit 0 p)).bounded_iff_threshold t <;>
      obtain ⟨b, hb⟩ := (ih fun p => it (cons_bit 1 p)).bounded_iff_threshold t <;>
      simp only [le_min_iff, le_max_iff, ha, hb]
    · exact ⟨a, 2 ^ u - b, .inl fun p => by have := val_complement p; omega⟩
    · exact ⟨2 ^ u - a, b, .inr fun p => by have := val_complement p; omega⟩
    · intro p q hpq
      have := val_complement p; have := val_complement q; omega

lemma injective_on_equal_key (hk : Monotone key) (u) : ∀ it : bool_vec u → α, monotone_on_val it → decomposition_data_permutation_extension key (all_ones_list u) it →
    ∀ p q, key (it p) = key (it q) → it p = it q := by
  induction u with
  | zero => intro it _ _ p q _; rw [Subsingleton.elim p q]
  | succ u ih =>
    intro it hs hp
    simp only [all_ones_list, decomposition_data_permutation_extension] at hp
    obtain ⟨h1, hp⟩ := hp
    have hfix : comparator_step (cons_bit 1 1, 0) it = it := by
      funext P
      induction P using binary_recursion with
      | h0 p =>
        rw [min_branch_left_eval, min_eq_left (hs _ _ ?_)]; rw [val_cons_zero_gray_code_binary_enumeration_3, val_cons_one_gray_code_binary_enumeration_3]; have := val_complement p; omega
      | h1 p =>
        rw [mixed_sub, max_eq_left (hs _ _ ?_)]; rw [val_cons_zero_gray_code_binary_enumeration_3, val_cons_one_gray_code_binary_enumeration_3]; have := val_complement (p + 1); omega
    rw [hfix] at hp
    have hh (b : ZMod 2) := ih (fun p => it (cons_bit b p))
      (fun p q h => hs _ _ (by simpa [val, cons_bit] using h)) (key_prop_lift_down _ _ b hp)
    have cross p q (hk' : key (it (cons_bit 0 p)) = key (it (cons_bit 1 q))) : it (cons_bit 0 p) = it (cons_bit 1 q) := by
      have h0 := val_complement (0 : bool_vec u); have := val_complement p
      rw [zero_add, val_zero_gray_code_binary_enumeration_3] at h0
      have ceiling_quotient_formula := hk (hs (cons_bit 0 p) (cons_bit 0 1) (by rw [val_cons_zero_gray_code_binary_enumeration_3, val_cons_zero_gray_code_binary_enumeration_3]; omega))
      have degree_formula_local_embedding_approximation := hk (hs (cons_bit 0 1) (cons_bit 1 0) (by rw [val_cons_zero_gray_code_binary_enumeration_3, val_cons_one_gray_code_binary_enumeration_3]; omega))
      have unit_shift_lemma := hk (hs (cons_bit 1 0) (cons_bit 1 q) (by rw [val_cons_one_gray_code_binary_enumeration_3, val_cons_one_gray_code_binary_enumeration_3, val_zero_gray_code_binary_enumeration_3]; omega))
      have beta_r_times_V_b1_eq_M1_c_minus_a := h1 (cons_bit 0 1)
      rw [cons_add_add, zero_add, show (1 + 1 : bool_vec u) = 0 from funext fun _ => zmod_two_one_plus_one] at beta_r_times_V_b1_eq_M1_c_minus_a
      rw [hh 0 p 1 (by order), beta_r_times_V_b1_eq_M1_c_minus_a (by order), hh 1 0 q (by order)]
    intro P Q hPQ
    induction P using binary_recursion <;> induction Q using binary_recursion
    exacts [hh 0 _ _ hPQ, cross _ _ hPQ, (cross _ _ hPQ.symm).symm, hh 1 _ _ hPQ]

private lemma canonical_trees_unit_weight (u) : (∀ l ∈ gray_code_list u, l.1 l.2 = 1) ∧ ∀ l ∈ gray_code_list_alt u, l.1 l.2 = 1 := by
  induction u <;> simp only [gray_code_list, gray_code_list_alt, lift, List.forall_mem_map, List.forall_mem_cons,
    List.forall_mem_append, cons_bit, Fin.cons_succ, Fin.cons_zero] at * <;> simp_all

theorem exists_permutation_with_encoding : sorting_network_permutation_bounds.sorting_network_exists := by
  have hm : ∀ u, (gray_code_list u).length = u ∧ (all_ones_list u).length = u := fun u => by
    induction u <;> simp_all [gray_code_list, all_ones_list, lift]
  have hs : ∀ u, (gray_code_list_alt u).length ≤ u ^ 2 := fun u => by
    induction u <;> simp_all [gray_code_list_alt, lift]; nlinarith
  intro u
  refine ⟨gray_code_list_alt u ++ all_ones_list u, by simp [hm]; nlinarith [hs u], ?_⟩
  intro α β _ _ key hk it
  constructor
  · intro hp p q hpq
    have hinj := injective_on_equal_key hk u _ (bounded_eval_via_dual_tree u it) (eval_append_key_preserved _ _ _ hp)
    obtain ⟨p', hp'⟩ := tree_eval_factorization _ (canonical_trees_unit_weight u).2 it p
    obtain ⟨q', hq'⟩ := tree_eval_factorization _ (canonical_trees_unit_weight u).2 it q
    rw [hp', hq'] at hpq ⊢; exact hinj _ _ hpq
  · intro h
    suffices ∀ (L : binary_list_type u) (it : bool_vec u → α), (∀ p q, key (it p) = key (it q) → it p = it q) →
        decomposition_data_permutation_extension key L it from this _ _ h
    intro L
    induction L with
    | nil => intros; trivial
    | cons l L ih =>
      intro it h
      refine And.intro (fun p => h _ _) (ih _ fun p q => ?_)
      obtain ⟨p', hp⟩ := eval_leaf_exists l it p
      obtain ⟨q', hq⟩ := eval_leaf_exists l it q
      rw [hp, hq]; exact h _ _

end cone_color_count.gray_code_binary_enumeration
