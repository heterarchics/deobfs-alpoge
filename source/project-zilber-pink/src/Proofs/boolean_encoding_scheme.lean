module
public import Proofs.fin4_sum_product_identity

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord approx_norm inv_fun_decode binary_inverse_left encoding_bounded_by_power encoding_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace state_machine_mono
variable {n J z : ℕ}

def product_sum_eval (n : ℕ) : (Fin n → F) ≃ Fin (2 ^ n) := finFunctionFinEquiv (m := 2)
abbrev vector_field_and_frame_conditions (n : ℕ) := (Bool ⊕ Fin 4) × Fin n
def conditional_offset (n p : ℕ) (b : Bool) : ℕ := cond b (n - p) p

lemma encoding_decoding_partial_support {l : ℕ} (h : l ≤ n) : ∃ (enc : Fin (2 ^ l) → Fin n → F) (dec : (Fin n → F) → Fin (2 ^ l)),
    (∀ y, dec (enc y) = y) ∧ (∀ y (r : Fin n), ¬ r < l → enc y r = 0) ∧
    ∀ a, (∀ r : Fin n, ¬ r < l → a r = 0) → enc (dec a) = a := by
  refine ⟨fun y => pad_prefix n ((product_sum_eval l).symm y), fun a => product_sum_eval l fun i => a (Fin.castLE h i), fun y => ?_, fun y r hr => ?_,
    fun a ha => ?_⟩
  · rw [← Equiv.eq_symm_apply]; funext i; simp [pad_prefix]
  · simp [pad_prefix, hr]
  · funext r; by_cases hr : (r : ℕ) < l
    · simp [pad_prefix, hr]
    · simp [pad_prefix, hr, ha r hr]

def boolean_branch_encoding (n p : ℕ) (ch : Option Bool) (e : vector_field_and_frame_conditions n) : F := lift_equiv (∃ b, ch = some b ∧ e.1 = .inl b ∧ e.2 < conditional_offset n p b)
def none_branch_encoding (n : ℕ) (ch : Option Bool) (e : vector_field_and_frame_conditions n) : F := lift_equiv (ch = none ∧ ∃ k, e.1 = .inr k)

lemma weight_bound_some_bool (p : ℕ) (b : Bool) : wt (boolean_branch_encoding n p (some b)) ≤ conditional_offset n p b := by
  have key : ∀ e, e ∈ ({e | boolean_branch_encoding n p (some b) e = 1} : Finset (vector_field_and_frame_conditions n)) → e.1 = .inl b ∧ (e.2 : ℕ) < conditional_offset n p b := by
    intro e he; rw [mem_filter, boolean_branch_encoding, @indicator_prop_eq_one_iff Val.multiplicative_map_preserves_nilpotent] at he
    obtain ⟨b', hb', h1, h2⟩ := he.2; cases Option.some_inj.1 hb'; exact ⟨h1, h2⟩
  unfold wt
  calc #{e : vector_field_and_frame_conditions n | boolean_branch_encoding n p (some b) e = 1} ≤ #(range (conditional_offset n p b)) :=
        card_le_card_of_injOn (fun e => (e.2 : ℕ)) (fun e he => mem_range.2 (key e he).2)
          (fun e he e' coroot_commutes_with_other_e hee => Prod.ext ((key e he).1.trans (key e' coroot_commutes_with_other_e).1.symm) (Fin.ext hee))
    _ = conditional_offset n p b := card_range _
lemma weight_zero_none (p : ℕ) : wt (boolean_branch_encoding n p none) = 0 := by
  simp [wt, boolean_branch_encoding, lift_equiv]
lemma weight_zero_some_bool (b : Bool) : wt (none_branch_encoding n (some b)) = 0 := by
  simp [wt, none_branch_encoding, lift_equiv]
lemma weight_bound_none : wt (none_branch_encoding n none) ≤ 4 * n := by
  unfold wt
  calc #{e : vector_field_and_frame_conditions n | none_branch_encoding n none e = 1} ≤ #(univ.image fun q : Fin 4 × Fin n => ((.inr q.1 : Bool ⊕ Fin 4), q.2)) := by
        apply card_le_card; intro e he
        rw [mem_filter, none_branch_encoding, @indicator_prop_eq_one_iff Val.multiplicative_map_preserves_nilpotent] at he
        obtain ⟨-, k, hk⟩ := he.2; exact mem_image.2 ⟨(k, e.2), mem_univ _, Prod.ext hk.symm rfl⟩
    _ ≤ 4 * n := card_image_le.trans (by simp)

lemma tensor_decomposition_with_signs {X : Type} {p : ℕ} (hp : p ≤ n) {t : (Fin 4 → X) → ℤ}
    (h : tensor_sign_decomposition_2 (augmented_label := fun _ => X) implies_next ![p, p, n - p, n - p] t) :
    ∃ T : Fin 4 → X → (vector_field_and_frame_conditions n → F) → SignType, ∀ x, (t x : p_adic_condition) =
      ∑ d : Fin 4 → vector_field_and_frame_conditions n → F, lift_equiv (mask_deterministic (boolean_branch_encoding n p) d) * ∏ v, (T v (x v) (d v) : p_adic_condition) := by
  classical
  generalize hL : (![p, p, n - p, n - p] : Fin 4 → ℕ) = L at h
  have hl : ∀ s, L s = conditional_offset n p (bool_flag_fin4 s) := by subst hL; intro s; fin_cases s <;> rfl
  have hln : ∀ s, L s ≤ n := fun s => by rw [hl]; cases bool_flag_fin4 s <;> simp [conditional_offset, hp]
  choose enc dec hde hz_mem hed using fun s => encoding_decoding_partial_support (hln s)
  obtain ⟨A, hA, ht⟩ := h
  have hadj : ∀ s b v, implies_next s b = v → branch_index_selector v (bool_flag_fin4 s) = s := by decide
  have theorem_aux : ∀ v b, branch_index_selector (int_to_real_add_hom (branch_index_selector v b)) b = branch_index_selector v b := fun v b => by
    have := left_inverse_state_machine_mono (branch_index_selector v b); rwa [right_inverse_state_machine_mono] at this
  refine ⟨fun v x dvd_map => if ∀ e : vector_field_and_frame_conditions n, (¬ ∃ b, e.1 = .inl b ∧ (e.2 : ℕ) < conditional_offset n p b) → dvd_map e = 0 then
    A v x fun s => dec s fun r => dvd_map (.inl (bool_flag_fin4 s), r) else 0, fun x => ?_⟩
  let φ : ((s : Fin 4) → Fin (2 ^ L s)) → Fin 4 → vector_field_and_frame_conditions n → F := fun y v e =>
    Sum.elim (fun b => enc (branch_index_selector v b) (y (branch_index_selector v b)) e.2) (fun _ => 0) e.1
  rw [ht x]; push_cast
  refine @Fintype.sum_of_injective _ _ _ Pi.instFintype _ _ φ ?_ _ _ ?_ ?_
  · intro y y' h_eval_pair; funext s
    have h1 : ∀ r, enc s (y s) r = enc s (y' s) r := fun r => by
      have := congrFun (congrFun h_eval_pair (int_to_real_add_hom s)) (.inl (bool_flag_fin4 s), r)
      simp only [φ, Sum.elim_inl] at this; rwa [left_inverse_state_machine_mono] at this
    rw [← hde s (y s), ← hde s (y' s)]; congr 1; funext r; exact h1 r
  · intro d hd; by_contra kernel_nonzero; apply hd
    obtain ⟨hC, hp'⟩ := mul_ne_zero_iff.1 kernel_nonzero
    have hT : ∀ v, ∀ e : vector_field_and_frame_conditions n, (¬ ∃ b, e.1 = .inl b ∧ (e.2 : ℕ) < conditional_offset n p b) → d v e = 0 := by
      intro v; by_contra boolean_component_weight; apply prod_ne_zero_iff.1 hp' v (mem_univ _); simp only [boolean_component_weight, ↓reduceIte, SignType.coe_zero]
    have hC' : mask_deterministic (boolean_branch_encoding n p) d := circuit_complexity_encoding.prop_to_field_indicator_nonzero_implies_true hC
    refine ⟨fun s => dec s fun r => d (int_to_real_add_hom s) (.inl (bool_flag_fin4 s), r), ?_⟩
    funext v e; rcases e with ⟨b | k, r⟩
    · simp only [φ, Sum.elim_inl]
      rw [hed]
      · simp only [right_inverse_state_machine_mono]
        by_cases hr : (r : ℕ) < conditional_offset n p b
        · exact hC' (some b) (.inl b, r) (by rw [boolean_branch_encoding, @indicator_prop_eq_one_iff Val.multiplicative_map_preserves_nilpotent]; exact ⟨b, rfl, rfl, hr⟩) _ v (theorem_aux v b)
        · rw [hT _ _ (by rintro ⟨b', hb', hr'⟩; cases hb'; exact hr hr'), hT _ _ (by rintro ⟨b', hb', hr'⟩; cases hb'; exact hr hr')]
      · intro r' hr'; apply hT; rintro ⟨b', hb', phi_sum_le_r⟩; rw [hl] at hr'
        simp only [Sum.inl.injEq] at hb'; subst hb'; exact hr' phi_sum_le_r
    · exact (hT v _ (by rintro ⟨b', hb', -⟩; cases hb')).symm
  · intro y
    have h_extend_poly_y : mask_deterministic (boolean_branch_encoding n p) (φ y) := by
      intro ch e he v v' h_mul_self_sqrt; rcases ch with _ | b
      · simp [boolean_branch_encoding, lift_equiv] at he
      · rw [boolean_branch_encoding, @indicator_prop_eq_one_iff Val.multiplicative_map_preserves_nilpotent] at he; obtain ⟨b', hb', he1, -⟩ := he; obtain rfl : b = b' := Option.some_inj.1 hb'
        rcases e with ⟨c, r⟩; simp only at he1; subst he1; simp only [φ, Sum.elim_inl]
        rw [show branch_index_selector v b = branch_index_selector v' b from h_mul_self_sqrt]
    have h_forall_lt_length : ∀ v, ∀ e : vector_field_and_frame_conditions n, (¬ ∃ b, e.1 = .inl b ∧ (e.2 : ℕ) < conditional_offset n p b) → φ y v e = 0 := by
      rintro v ⟨b | k, r⟩ he
      · simp only [φ, Sum.elim_inl]; apply hz_mem; rw [hl, right_inverse_state_machine_mono]; intro hr; exact he ⟨b, rfl, hr⟩
      · rfl
    rw [show (lift_equiv (mask_deterministic (boolean_branch_encoding n p) (φ y)) : p_adic_condition) = 1 by simp only [lift_equiv, h_extend_poly_y, ↓reduceIte], one_mul]
    refine prod_congr rfl fun v _ => ?_
    rw [ite_eq_left_iff.2 fun h => absurd (h_forall_lt_length v) h]; congr 1; refine hA _ _ _ _ ?_
    rintro s ⟨b, quadratic_form_bound_by_rank⟩; simp only [φ, Sum.elim_inl]; rw [hadj s b v quadratic_form_bound_by_rank]; exact (hde s (y s)).symm

def mask_selector (f : (Fin 4 → Fin n → F) → SignType × ℤ) (v : Fin 4) (x : Fin n → F) (d : vector_field_and_frame_conditions n → F) : SignType × ℤ :=
  if (∀ b r, d (.inl b, r) = 0) ∧ ∀ r, d (.inr v, r) = x r then
    if v = 0 then f fun k r => d (.inr k, r) else (1, 0) else (0, 0)

lemma monomial_expansion_identity (i : ℕ) (f : (Fin 4 → Fin n → F) → SignType × ℤ) (x : Fin 4 → Fin n → F) :
    ∑ d : Fin 4 → vector_field_and_frame_conditions n → F, lift_equiv (mask_deterministic (none_branch_encoding n) d) * ∏ v, mono i (mask_selector f v (x v) (d v)) = mono i (f x) := by
  have hx : ∀ v, mono i (mask_selector f v (x v) (fun e : vector_field_and_frame_conditions n => Sum.elim (fun _ => 0) (fun k => x k e.2) e.1)) =
      if v = 0 then mono i (f x) else 1 := by
    intro v; by_cases boolean_component_weight : v = 0 <;> simp [mask_selector, boolean_component_weight, mono_zero_shift]
  rw [Finset.sum_eq_single (fun _ (e : vector_field_and_frame_conditions n) => Sum.elim (fun _ => 0) (fun k => x k e.2) e.1)]
  · have hc : mask_deterministic (none_branch_encoding n) fun _ (e : vector_field_and_frame_conditions n) => Sum.elim (fun _ => (0 : F)) (fun k => x k e.2) e.1 :=
      fun _ _ _ _ _ _ => rfl
    simp only [hx, lift_equiv, hc, ite_true, one_mul, Fin.prod_univ_four]; simp
  · intro d _ hd; by_contra kernel_nonzero
    obtain ⟨hC, hp⟩ := mul_ne_zero_iff.1 kernel_nonzero
    have H : ∀ v, (∀ b r, d v (.inl b, r) = 0) ∧ ∀ r, d v (.inr v, r) = x v r := by
      intro v; by_contra boolean_component_weight; apply prod_ne_zero_iff.1 hp v (mem_univ _); rw [mask_selector, ite_eq_right_of_eq_false _ _ (eq_false boolean_component_weight), mono_zero_sign]
    apply hd; funext v e; rcases e with ⟨b | k, r⟩
    · exact (H v).1 b r
    · exact (circuit_complexity_encoding.prop_to_field_indicator_nonzero_implies_true hC none (.inr k, r) (by simp [none_branch_encoding, lift_equiv]) v k trivial).trans ((H k).2 r)
  · intro h; exact absurd (mem_univ _) h

def state_indicator (st : cartan_matrix_condition J z) (k : Fin 3 ⊕ Bool) : F :=
  k.elim (fun c => lift_equiv (∃ a, st = .inr (some (c, a)))) fun b => cond b (lift_equiv (∃ j, st = .inl j)) (lift_equiv (st = .inr none))
def constraint_predicate (κ : ℕ) (s : optional_bool) (k : Fin 3 ⊕ Bool) (m : ℕ) : Prop :=
  s.elim (k.elim ![m ≤ κ, m ≤ κ, m = 0] fun b => cond b True (m = 0)) fun c => cond c
    (k.elim ![m ≤ κ, κ < m, m = 0] fun b => cond b True (m = 0))
    (k.elim ![κ < m, m = 0, True] fun b => cond b (m = 0) True)

lemma equiv_condition_characterization {closed_ball_in_X : Type} [Fintype closed_ball_in_X] (κ : ℕ) (s : optional_bool) (st : closed_ball_in_X → cartan_matrix_condition J z) :
    (∀ k, constraint_predicate κ s k (wt fun b => state_indicator (st b) k)) ↔ valid_row_add_condition κ s st := by
  have e1 : ∀ c, wt (fun b => state_indicator (st b) (.inl c)) = Q_to_B st c := fun c => by
    unfold wt Q_to_B; congr 1; ext b; simp [state_indicator, @indicator_prop_eq_one_iff Val.multiplicative_map_preserves_nilpotent]
  have e2 : ∀ c, wt (fun b => state_indicator (st b) (.inr c)) = 0 ↔ ∀ b, state_indicator (st b) (.inr c) ≠ 1 := fun c => by
    simp [wt, card_eq_zero, filter_eq_empty_iff]
  rcases s with _ | _ | _ <;> simp only [constraint_predicate, valid_row_add_condition, Sum.forall, Bool.forall_bool, Fin.forall_fin_succ, e1, e2] <;>
    simp [state_indicator, @indicator_prop_eq_one_iff Val.multiplicative_map_preserves_nilpotent] <;> tauto

lemma right_count_bound {closed_ball_in_X : Type} [Fintype closed_ball_in_X] {κ : ℕ} {st : closed_ball_in_X → cartan_matrix_condition J z} (h : valid_row_add_condition κ none st) :
    #{b | (st b).isRight} ≤ 2 * κ := by
  obtain ⟨h0, h2, ha, hb⟩ := h
  rw [Q_to_B, card_eq_zero, filter_eq_empty_iff] at h2
  calc #{b | (st b).isRight} ≤ #(univ.filter (fun b => ∃ k, st b = .inr (some (0, k))) ∪
        univ.filter (fun b => ∃ k, st b = .inr (some (1, k)))) := by
        apply card_le_card; intro b hb
        simp only [mem_filter, mem_univ, true_and, mem_union] at hb ⊢
        rcases hst : st b with j | _ | ⟨c, k⟩
        · simp [hst] at hb
        · exact absurd hst (h0 b)
        · fin_cases c
          · exact .inl ⟨k, rfl⟩
          · exact .inr ⟨k, rfl⟩
          · exact absurd ⟨k, hst⟩ (h2 (mem_univ b))
    _ ≤ Q_to_B st 0 + Q_to_B st 1 := card_union_le _ _
    _ ≤ 2 * κ := by omega

theorem zeta_measure_existence {B : partition_block (Fin 4 → Fin (2 ^ n)) J z} {lo hi acc R : ℕ} {I : (Fin 4 → Fin (2 ^ n)) → Prop}
    (hG : ∀ j, ∃ p ≤ n, tensor_sign_decomposition_2 (augmented_label := fun _ => Fin (2 ^ n)) implies_next ![p, p, n - p, n - p] (B.t j))
    (hB : B.Spec lo hi acc I) (h1 : lo ≤ R) (h2 : hi + z ≤ R) :
    ∃ S : zeta_measure_structure (cartan_matrix_condition J z) (vector_field_and_frame_conditions n) (Fin 3 ⊕ Bool) (Fin n), S.flag = state_indicator ∧
      (∀ i st x, S.term i st x = B.term lo hi i I (fun v => product_sum_eval n (x v)) st) ∧
      (∀ st, wt (S.mask st (some false)) + wt (S.mask st (some true)) ≤ n) ∧
      (∀ st, wt (S.mask st none) ≤ if st.isRight then 4 * n else 0) ∧ ∀ v st x d, |(S.τ v st x d).2| ≤ R := by
  choose p hp hW using hG
  choose T hT using fun j => tensor_decomposition_with_signs (hp j) (hW j)
  let f : Option (Fin 3 × Fin (z + 1)) → (Fin 4 → Fin n → F) → SignType × ℤ := fun o w =>
    o.elim ((if I fun v => product_sum_eval n (w v) then 1 else 0), 0) fun dg => B.slice_function lo hi dg.1 dg.2 fun v => product_sum_eval n (w v)
  refine ⟨⟨fun st ch => st.elim (fun j => boolean_branch_encoding n (p j) ch) fun _ => none_branch_encoding n ch, state_indicator,
    fun v st x d => st.elim (fun j => (T j v (product_sum_eval n x) d, if v = 0 then -B.h j else 0)) fun o => mask_selector (f o) v x d⟩,
    rfl, ?_, ?_, ?_, ?_⟩
  · intro i st x; rcases st with j | o
    · have hm : ∀ v d, mono i (T j v (product_sum_eval n (x v)) d, if v = 0 then -B.h j else 0) =
          (T j v (product_sum_eval n (x v)) d : p_adic_condition) * if v = 0 then mono i (1, -B.h j) else 1 := by
        intro v d; split_ifs
        · exact mono_eq_product_powers _ _ _
        · rw [mono_zero_shift, mul_one]
      simp only [zeta_measure_structure.term, Sum.elim_inl, partition_block.term, hm, prod_mul_distrib, prod_ite_eq', mem_univ, ite_true]
      rw [hT j (fun v => product_sum_eval n (x v)), sum_mul]; exact sum_congr rfl fun d _ => (mul_assoc _ _ _).symm
    · simp only [zeta_measure_structure.term, Sum.elim_inr]; rw [monomial_expansion_identity]
      rcases o with _ | dg
      · simp only [f, Option.elim, partition_block.term, Sum.elim_inr, mono_zero_shift]; split_ifs <;> simp [lift_equiv, *]
      · rfl
  · rintro (j | o)
    · have h0 := weight_bound_some_bool (n := n) (p j) false; have h1 := weight_bound_some_bool (n := n) (p j) true
      simp only [Sum.elim_inl]; simp only [conditional_offset, Bool.cond_true, Bool.cond_false] at h0 h1; have := hp j; omega
    · simp [weight_zero_some_bool]
  · rintro (j | o)
    · simp [weight_zero_none]
    · simpa using weight_bound_none
  · have hh := hB.1
    rintro v (j | o) x d
    · have := hh j; simp only [Sum.elim_inl]; split_ifs <;> simp only [abs_neg, abs_zero] <;> try omega
      rw [abs_le]; omega
    · simp only [Sum.elim_inr, mask_selector]; split_ifs <;> try simp
      rcases o with _ | ⟨c, k⟩
      · simp [f]
      · have := k.2; fin_cases c <;> simp [f, partition_block.slice_function] <;> rw [abs_le] <;> constructor <;> omega

end state_machine_mono
end
end entropy_decomposition_determinant.circuit_complexity_encoding
