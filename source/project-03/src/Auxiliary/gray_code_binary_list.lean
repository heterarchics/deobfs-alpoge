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
def sorted_perm_exists : ∀ u, binary_list_type u
  | 0 => []
  | u + 1 => lift (sorted_perm_exists u) ++ (cons_bit 1 1, 0) :: lift (gray_code_list u)
def all_ones_list : ∀ u, binary_list_type u
  | 0 => []
  | u + 1 => (cons_bit 1 1, 0) :: lift (all_ones_list u)
def val : ∀ {u}, bool_vec u → ℕ
  | 0, _ => 0
  | u + 1, p => (p 0).val * 2 ^ u + val (Fin.tail p)

variable {u : ℕ} {α β : Type} [LinearOrder α] [LinearOrder β] {key : α → β}
lemma cons_bit_add (a b) (p q : bool_vec u) : cons_bit a p + cons_bit b q = cons_bit (a + b) (p + q) := by
  ext i; cases i using Fin.cases <;> rfl
lemma binary_cases {P : bool_vec (u + 1) → Prop} (h0 : ∀ p, P (cons_bit 0 p)) (h1 : ∀ p, P (cons_bit 1 p)) (p) : P p := by
  have : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rw [← Fin.cons_self_tail p]
  rcases this (p 0) with e | e <;> rw [e]; exacts [h0 _, h1 _]
lemma val_cons_zero_gray_code_binary_enumeration_2 (p : bool_vec u) : val (cons_bit 0 p) = val p := by simp [val, cons_bit]
lemma val_cons_one_gray_code_binary_enumeration_2 (p : bool_vec u) : val (cons_bit 1 p) = 2 ^ u + val p := by simp [val, cons_bit, ZMod.val_one]
lemma one_plus_one_eq_zero : (1 + 1 : ZMod 2) = 0 := by decide
lemma valuation_maps_one_to_one_valuation_ring_hom_and_derivations (p : bool_vec u) : val (p + 1) + val p + 1 = 2 ^ u := by
  induction u with
  | zero => rfl
  | succ u ih =>
    have e : (1 : bool_vec (u + 1)) = cons_bit 1 1 := by ext i; cases i using Fin.cases <;> rfl
    induction p using binary_cases <;> simp only [e, cons_bit_add, one_plus_one_eq_zero, zero_add, val_cons_zero_gray_code_binary_enumeration_2, val_cons_one_gray_code_binary_enumeration_2, pow_succ] <;>
      grind
lemma valuation_maps_zero_to_zero_valuation_ring_hom_and_derivations : val (0 : bool_vec u) = 0 := by
  induction u with
  | zero => rfl
  | succ u ih => simp only [val, Pi.zero_apply, ZMod.val_zero, zero_mul, zero_add]; exact ih

noncomputable def fold_list : binary_list_type u → (bool_vec u → α) → bool_vec u → α
  | [], it => it
  | l :: L, it => fold_list L (comparator_step l it)
lemma eval_append_x (L L' : binary_list_type u) (it : bool_vec u → α) : fold_list (L ++ L') it = fold_list L' (fold_list L it) := by
  induction L generalizing it <;> simp [fold_list, *]
lemma eval_append_key_preserved (L L' : binary_list_type u) (it : bool_vec u → α) (h : spec_structure_permutation_extension key (L ++ L') it) :
    spec_structure_permutation_extension key L' (fold_list L it) := by
  induction L generalizing it with
  | nil => exact h
  | cons l L ih => exact ih _ h.2
lemma eval_pair_succ_shift (l : bool_vec u × Fin u) (it : bool_vec (u + 1) → α) (b) :
    (fun p => comparator_step (cons_bit 0 l.1, l.2.succ) it (cons_bit b p)) = comparator_step l fun p => it (cons_bit b p) := by
  ext p; simp only [comparator_step, cons_bit_add, add_zero]; rfl
lemma eval_lift_at_index (L : binary_list_type u) (it : bool_vec (u + 1) → α) (b p) :
    fold_list (lift L) it (cons_bit b p) = fold_list L (fun p => it (cons_bit b p)) p := by
  induction L generalizing it with
  | nil => rfl
  | cons l L ih => rw [fold_list, ← eval_pair_succ_shift]; exact ih _
lemma lift_key_preserved (L : binary_list_type u) (it : bool_vec (u + 1) → α) (b) (h : spec_structure_permutation_extension key (lift L) it) :
    spec_structure_permutation_extension key L fun p => it (cons_bit b p) := by
  induction L generalizing it with
  | nil => trivial
  | cons l L ih =>
    exact ⟨fun p => by simpa only [cons_bit_add, add_zero] using h.1 (cons_bit b p), eval_pair_succ_shift l it b ▸ ih _ h.2⟩
lemma eval_pair_zero_min (x p : bool_vec u) (it : bool_vec (u + 1) → α) :
    comparator_step (cons_bit 1 x, 0) it (cons_bit 0 p) = min (it (cons_bit 0 p)) (it (cons_bit 1 (p + x))) := by
  simp only [comparator_step, cons_bit_add, zero_add]; exact if_pos rfl
lemma mixed_sub (x p : bool_vec u) (it : bool_vec (u + 1) → α) :
    comparator_step (cons_bit 1 x, 0) it (cons_bit 1 p) = max (it (cons_bit 1 p)) (it (cons_bit 0 (p + x))) := by
  simp only [comparator_step, cons_bit_add, one_plus_one_eq_zero]; exact if_neg (one_ne_zero (α := ZMod 2))

lemma eval_pair_exists_index (l) (it : bool_vec u → α) (p) : ∃ q, comparator_step l it p = it q := by
  unfold comparator_step; split_ifs
  exacts [(min_choice ..).elim (⟨_, ·⟩) (⟨_, ·⟩), (max_choice ..).elim (⟨_, ·⟩) (⟨_, ·⟩)]
lemma eval_list_exists_index (L : binary_list_type u) (it : bool_vec u → α) (p) : ∃ q, fold_list L it p = it q := by
  induction L generalizing it with
  | nil => exact ⟨p, rfl⟩
  | cons l L ih => obtain ⟨q, e⟩ := ih (comparator_step l it); exact (eval_pair_exists_index l it q).imp fun _ => e.trans
lemma eval_list_surjective (L : binary_list_type u) (hL : ∀ l ∈ L, l.1 l.2 = 1) (it : bool_vec u → α) (p) :
    ∃ q, it p = fold_list L it q := by
  induction L generalizing it p with
  | nil => exact ⟨p, rfl⟩
  | cons l L ih =>
    obtain ⟨q, e⟩ : ∃ q, it p = comparator_step l it q := by
      have e : p + l.1 + l.1 = p := by ext; simp [add_assoc, CharTwo.add_self_eq_zero]
      have : ∀ a : ZMod 2, a + 1 = 0 ↔ ¬ a = 0 := by decide
      by_contra hc
      have h1 := not_exists.1 hc p; have h2 := not_exists.1 hc (p + l.1)
      simp only [comparator_step, e, Pi.add_apply, hL l (by simp), this] at h1 h2
      grind
    exact e ▸ ih (fun l h => hL l (by simp [h])) _ q

def monotone_on_val (it : bool_vec u → α) : Prop := ∀ p q, val p ≤ val q → it p ≤ it q
def Nat_index_type (it : bool_vec u → α) : Prop := ∀ t, ∃ a b, (∀ p, t ≤ it p ↔ a ≤ val p ∧ val p < b) ∨
  ∀ p, t ≤ it p ↔ ¬ (a ≤ val p ∧ val p < b)

lemma merge_two_families {L : binary_list_type u} (ih : ∀ it : bool_vec u → α, Nat_index_type it → monotone_on_val (fold_list L it)) (it : bool_vec (u + 1) → α)
    (h0 : Nat_index_type fun p => it (cons_bit 0 p)) (h1 : Nat_index_type fun p => it (cons_bit 1 p))
    (h : ∀ t p q, t ≤ it (cons_bit 0 p) → t ≤ it (cons_bit 1 q)) : monotone_on_val (fold_list (lift L) it) := by
  intro p q
  induction p using binary_cases with
  | h0 p =>
    induction q using binary_cases with
    | h0 q => simpa only [val_cons_zero_gray_code_binary_enumeration_2, eval_lift_at_index] using ih _ h0 p q
    | h1 q =>
      obtain ⟨_, e⟩ := eval_list_exists_index L (fun p => it (cons_bit 0 p)) p
      obtain ⟨_, e'⟩ := eval_list_exists_index L (fun p => it (cons_bit 1 p)) q
      rw [eval_lift_at_index, eval_lift_at_index, e, e']; exact fun _ => h _ _ _ le_rfl
  | h1 p =>
    induction q using binary_cases with
    | h0 q => rw [val_cons_zero_gray_code_binary_enumeration_2, val_cons_one_gray_code_binary_enumeration_2]; have := valuation_maps_one_to_one_valuation_ring_hom_and_derivations q; omega
    | h1 q => simpa only [val_cons_one_gray_code_binary_enumeration_2, eval_lift_at_index, add_le_add_iff_left] using ih _ h1 p q

lemma monotone_preservation_by_gray_code_binary_enumeration_2 (u) : ∀ it : bool_vec u → α, Nat_index_type it → monotone_on_val (fold_list (gray_code_list u) it) := by
  induction u with
  | zero => exact fun it _ p q _ => by rw [Subsingleton.elim p q]
  | succ u ih =>
    intro it h
    have key : ∀ a b, ∃ a' b', (∀ v < 2 ^ u, (a ≤ v ∧ v < b ∨ a ≤ 2 ^ u + v ∧ 2 ^ u + v < b) ↔
        a' ≤ v ∧ v < b') ∨ ∀ v < 2 ^ u, (a ≤ v ∧ v < b ∨ a ≤ 2 ^ u + v ∧ 2 ^ u + v < b) ↔
        ¬ (a' ≤ v ∧ v < b') := fun a b => by
      by_cases 2 ^ u ≤ a
      · exact ⟨a - 2 ^ u, b - 2 ^ u, Or.inl (by omega)⟩
      by_cases b ≤ 2 ^ u
      · exact ⟨a, b, Or.inl (by omega)⟩
      · exact ⟨b - 2 ^ u, a, Or.inr (by omega)⟩
    have lt : ∀ p : bool_vec u, val p < 2 ^ u := fun p => by have := valuation_maps_one_to_one_valuation_ring_hom_and_derivations p; omega
    refine merge_two_families ih _ (fun t => ?_) (fun t => ?_) fun t p q => ?_ <;>
      obtain ⟨a, b, H | H⟩ := h t <;>
      simp only [eval_pair_zero_min, mixed_sub, add_zero, le_min_iff, le_max_iff, H, val_cons_zero_gray_code_binary_enumeration_2, val_cons_one_gray_code_binary_enumeration_2]
    · exact ⟨a, b - 2 ^ u, Or.inl fun p => by have := lt p; omega⟩
    · obtain ⟨a', b', e⟩ := key a b
      exact ⟨a', b', e.symm.imp (fun e p => by have := e _ (lt p); omega)
        fun e p => by have := e _ (lt p); omega⟩
    · obtain ⟨a', b', e⟩ := key a b
      exact ⟨a', b', e.imp (fun e p => by have := e _ (lt p); omega)
        fun e p => by have := e _ (lt p); omega⟩
    · exact ⟨a, b - 2 ^ u, Or.inr fun p => by have := lt p; omega⟩
    all_goals have := lt p; have := lt q; omega

lemma monotone_on_val.geometric_bound_sequence {it : bool_vec u → α} (h : monotone_on_val it) (t : α) : ∃ a, ∀ p, t ≤ it p ↔ a ≤ val p := by
  classical
  by_cases e : ∃ n p, val p = n ∧ t ≤ it p
  · obtain ⟨q, e1, e2⟩ := Nat.find_spec e
    exact ⟨_, fun p => ⟨fun h => Nat.find_min' e ⟨p, rfl, h⟩, fun H => e2.trans (h _ _ (e1 ▸ H))⟩⟩
  · exact ⟨2 ^ u, fun p => iff_of_false (fun h => e ⟨_, p, rfl, h⟩) (by have := valuation_maps_one_to_one_valuation_ring_hom_and_derivations p; omega)⟩

lemma monotone_preservation_by_gray_code_binary_enumeration_3 (u) : ∀ it : bool_vec u → α, monotone_on_val (fold_list (sorted_perm_exists u) it) := by
  induction u with
  | zero => exact fun it p q _ => by rw [Subsingleton.elim p q]
  | succ u ih =>
    intro it
    rw [sorted_perm_exists, eval_append_x]
    refine merge_two_families (monotone_preservation_by_gray_code_binary_enumeration_2 u) _ (fun t => ?_) (fun t => ?_) fun t p q => ?_ <;>
      obtain ⟨a, A⟩ := (ih fun p => it (cons_bit 0 p)).geometric_bound_sequence t <;>
      obtain ⟨b, B⟩ := (ih fun p => it (cons_bit 1 p)).geometric_bound_sequence t <;>
      simp only [eval_pair_zero_min, mixed_sub, le_min_iff, le_max_iff, eval_lift_at_index, A, B]
    · exact ⟨a, 2 ^ u - b, Or.inl fun p => by have := valuation_maps_one_to_one_valuation_ring_hom_and_derivations p; omega⟩
    · exact ⟨2 ^ u - a, b, Or.inr fun p => by have := valuation_maps_one_to_one_valuation_ring_hom_and_derivations p; omega⟩
    · have := valuation_maps_one_to_one_valuation_ring_hom_and_derivations p; have := valuation_maps_one_to_one_valuation_ring_hom_and_derivations q; omega

lemma injective_on_key_fibers (hk : Monotone key) (u) : ∀ it : bool_vec u → α, monotone_on_val it → spec_structure_permutation_extension key (all_ones_list u) it →
    ∀ p q, key (it p) = key (it q) → it p = it q := by
  induction u with
  | zero => exact fun it _ _ p q _ => by rw [Subsingleton.elim p q]
  | succ u ih =>
    rintro it h ⟨h1, h2⟩
    have le : ∀ p q, it (cons_bit 0 p) ≤ it (cons_bit 1 q) := fun p q => h _ _ (by
      rw [val_cons_zero_gray_code_binary_enumeration_2, val_cons_one_gray_code_binary_enumeration_2]; have := valuation_maps_one_to_one_valuation_ring_hom_and_derivations p; omega)
    rw [show comparator_step (cons_bit 1 1, 0) it = it from funext (binary_cases (fun p => by rw [eval_pair_zero_min, min_eq_left (le ..)])
      fun p => by rw [mixed_sub, max_eq_left (le ..)])] at h2
    have g_at_base := ih _ (fun p q e => h _ _ (by rwa [val_cons_zero_gray_code_binary_enumeration_2, val_cons_zero_gray_code_binary_enumeration_2])) (lift_key_preserved _ _ 0 h2)
    have g1 := ih _ (fun p q e => h _ _ (by rw [val_cons_one_gray_code_binary_enumeration_2, val_cons_one_gray_code_binary_enumeration_2]; omega)) (lift_key_preserved _ _ 1 h2)
    have cr : ∀ p q, key (it (cons_bit 0 p)) = key (it (cons_bit 1 q)) → it (cons_bit 0 p) = it (cons_bit 1 q) :=
      fun p q e => by
        have a := hk (h (cons_bit 0 p) (cons_bit 0 (0 + 1)) (by
          rw [val_cons_zero_gray_code_binary_enumeration_2, val_cons_zero_gray_code_binary_enumeration_2]; have := valuation_maps_one_to_one_valuation_ring_hom_and_derivations p; have := valuation_maps_one_to_one_valuation_ring_hom_and_derivations (0 : bool_vec u); rw [valuation_maps_zero_to_zero_valuation_ring_hom_and_derivations] at this
          omega))
        have b := hk (le (0 + 1) 0)
        have c := hk (h (cons_bit 1 0) (cons_bit 1 q) (by rw [val_cons_one_gray_code_binary_enumeration_2, val_cons_one_gray_code_binary_enumeration_2, valuation_maps_zero_to_zero_valuation_ring_hom_and_derivations]; omega))
        have d := h1 (cons_bit 1 0)
        simp only [cons_bit_add, one_plus_one_eq_zero] at d
        exact (g_at_base _ _ (by order)).trans ((d (by order)).symm.trans (g1 _ _ (by order)))
    exact binary_cases (fun p => binary_cases (g_at_base p) (cr p)) fun p =>
      binary_cases (fun q e => (cr q p e.symm).symm) (g1 p)

theorem symmetry_with_encoding_exists : sorting_network_permutation_bounds.sorting_network_exists := by
  intro u
  have lm : ∀ u, (gray_code_list u).length = u := fun u => by induction u <;> simp [gray_code_list, lift, *]
  have restrict_to_left_component : ∀ u, (all_ones_list u).length = u := fun u => by induction u <;> simp [all_ones_list, lift, *]
  have val_le_sup : ∀ u, (sorted_perm_exists u).length ≤ u ^ 2 := fun u => by
    induction u <;> simp [sorted_perm_exists, lift, lm]; nlinarith
  have twisted_sum_map : ∀ {u} {L : binary_list_type u}, (∀ l ∈ L, l.1 l.2 = 1) → ∀ l ∈ lift L, l.1 l.2 = 1 := fun h l hl => by
    obtain ⟨l, h2, rfl⟩ := List.mem_map.1 hl; exact h l h2
  have vec_mul_matrix_col_expansion : ∀ u, ∀ l ∈ gray_code_list u, l.1 l.2 = 1 := fun u => by
    induction u with
    | zero => simp [gray_code_list]
    | succ u ih => exact List.forall_mem_cons.2 ⟨rfl, twisted_sum_map ih⟩
  have perm_from_sum_and_group : ∀ u, ∀ l ∈ sorted_perm_exists u, l.1 l.2 = 1 := fun u => by
    induction u with
    | zero => simp [sorted_perm_exists]
    | succ u ih => exact List.forall_mem_append.2 ⟨twisted_sum_map ih, List.forall_mem_cons.2 ⟨rfl, twisted_sum_map (vec_mul_matrix_col_expansion u)⟩⟩
  refine ⟨sorted_perm_exists u ++ all_ones_list u, by rw [List.length_append, restrict_to_left_component]; nlinarith [val_le_sup u],
    fun α β _ _ key hk it => ⟨fun h p q => ?_, ?_⟩⟩
  · obtain ⟨p, e⟩ := eval_list_surjective _ (perm_from_sum_and_group u) it p; obtain ⟨q, e'⟩ := eval_list_surjective _ (perm_from_sum_and_group u) it q
    rw [e, e']; exact injective_on_key_fibers hk u _ (monotone_preservation_by_gray_code_binary_enumeration_3 u it) (eval_append_key_preserved _ _ _ h) p q
  · induction sorted_perm_exists u ++ all_ones_list u generalizing it with
    | nil => exact fun _ => trivial
    | cons l L ih =>
      refine fun h => ⟨fun p => h _ _, ih _ fun p q => ?_⟩
      obtain ⟨p, e⟩ := eval_pair_exists_index l it p; obtain ⟨q, e'⟩ := eval_pair_exists_index l it q
      rw [e, e']; exact h p q

end cone_color_count.gray_code_binary_enumeration
