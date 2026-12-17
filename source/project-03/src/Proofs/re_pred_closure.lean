import Proofs.computable_fn_closure

namespace number_field_discriminant_height_bounds.recursively_enumerable_predicates_2

open Nat.Partrec computable_function_closure_3

variable {A B : Type} [Primcodable A] [Primcodable B]

theorem repred_exists_nat_decomposition {p : A → Prop} (hp : REPred p) :
    ∃ q : A × ℕ → Prop, ComputablePred q ∧ (∀ a n n', n ≤ n' → q (a, n) → q (a, n')) ∧
      ∀ a, p a ↔ ∃ n, q (a, n) := by
  obtain ⟨c, hc⟩ := Code.exists_code.1 hp
  have hd : ∀ a, (c.eval (Encodable.encode a)).Dom ↔ p a := by
    intro a
    rw [hc]
    simp [Part.dom_iff_mem, Part.mem_assert_iff]
  refine ⟨fun x => (Code.evaln x.2 c (Encodable.encode x.1)).isSome = true, ?_, ?_, ?_⟩
  · exact ComputablePred.computable_iff.2 ⟨_, Primrec.to_comp (Primrec.option_isSome.comp
      (Code.primrec_evaln.comp ((Primrec.snd.pair (Primrec.const c)).pair
        (Primrec.encode.comp Primrec.fst)))), rfl⟩
  · intro a n n' h h'
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 h'
    exact Option.isSome_iff_exists.2 ⟨y, Code.evaln_mono h hy⟩
  · intro a
    rw [← hd, Part.dom_iff_mem]
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨t, ht⟩ := Code.evaln_complete.1 hy
      exact ⟨t, Option.isSome_iff_exists.2 ⟨y, ht⟩⟩
    · rintro ⟨t, ht⟩
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 ht
      exact ⟨y, Code.evaln_sound hy⟩

theorem exists_computable_is_repred {q : A × ℕ → Prop} (hq : ComputablePred q) : REPred fun a => ∃ n, q (a, n) := by
  classical
  have h : Partrec fun a => Nat.rfind fun n => Part.some (decide (q (a, n))) :=
    Partrec.rfind hq.decide.partrec
  refine h.dom_re.of_eq fun a => Nat.rfind_dom.trans ?_
  simp

theorem exists_computable_B_is_repred {q : A × B → Prop} (hq : ComputablePred q) : REPred fun a => ∃ b, q (a, b) := by
  have hP : ComputablePred fun x : A × ℕ =>
      ∃ b ∈ (Encodable.decode x.2 : Option B).toList, q (x.1, b) :=
    computable_pred_exists_mem_list_computable_function_closure_5 (r := fun (x : A × ℕ) b => q (x.1, b))
      (computable_pred_comp_computable_function_closure_5 hq (g := fun y : (A × ℕ) × B => (y.1.1, y.2)) (by fun_prop))
      (Primrec.optionToList.to_comp.comp (Computable.decode.comp Computable.snd))
  refine (exists_computable_is_repred hP).of_eq fun a => ⟨fun ⟨_, b, _, h⟩ => ⟨b, h⟩, fun ⟨b, h⟩ => ?_⟩
  exact ⟨Encodable.encode b, b, by simp, h⟩

theorem repred_and_recursively_enumerable_predicates_3 {p q : A → Prop} (hp : REPred p) (hq : REPred q) : REPred fun a => p a ∧ q a := by
  obtain ⟨P, h1, h2, h3⟩ := repred_exists_nat_decomposition hp
  obtain ⟨Q, ceiling_quotient_formula, degree_formula_local_embedding_approximation, unit_shift_lemma⟩ := repred_exists_nat_decomposition hq
  refine (exists_computable_is_repred (computable_pred_and_computable_function_closure_5 h1 ceiling_quotient_formula)).of_eq fun a => ?_
  rw [h3, unit_shift_lemma]
  exact ⟨fun ⟨n, h, k⟩ => ⟨⟨n, h⟩, n, k⟩, fun ⟨⟨n, h⟩, n', k⟩ =>
    ⟨max n n', h2 _ _ _ (le_max_left _ _) h, degree_formula_local_embedding_approximation _ _ _ (le_max_right _ _) k⟩⟩

theorem repred_or_recursively_enumerable_predicates_3 {p q : A → Prop} (hp : REPred p) (hq : REPred q) : REPred fun a => p a ∨ q a := by
  obtain ⟨P, h1, -, h3⟩ := repred_exists_nat_decomposition hp
  obtain ⟨Q, ceiling_quotient_formula, -, unit_shift_lemma⟩ := repred_exists_nat_decomposition hq
  refine (exists_computable_is_repred (computable_pred_or_computable_function_closure_5 h1 ceiling_quotient_formula)).of_eq fun a => ?_
  rw [h3, unit_shift_lemma, exists_or]

theorem redpred_comp_computable {p : A → Prop} (hp : REPred p) {g : B → A} (hg : Computable g) :
    REPred fun b => p (g b) :=
  Partrec.comp hp hg

theorem redpred_exists_snd {p : A × B → Prop} (hp : REPred p) : REPred fun a => ∃ b, p (a, b) := by
  obtain ⟨P, h1, -, h3⟩ := repred_exists_nat_decomposition hp
  refine (exists_computable_B_is_repred (computable_pred_comp_computable_function_closure_5 h1 (g := fun x : A × B × ℕ => ((x.1, x.2.1), x.2.2))
    (by fun_prop))).of_eq fun a => ?_
  simp [h3]

theorem redpred_ball_list {p : A × B → Prop} (hp : REPred p) {l : A → List B} (hl : Computable l) :
    REPred fun a => ∀ b ∈ l a, p (a, b) := by
  obtain ⟨P, h1, h2, h3⟩ := repred_exists_nat_decomposition hp
  have h : ComputablePred fun x : A × ℕ => ∀ b ∈ l x.1, P ((x.1, b), x.2) :=
    computable_pred_forall_mem_list_computable_function_closure_5 (r := fun (x : A × ℕ) b => P ((x.1, b), x.2))
      (computable_pred_comp_computable_function_closure_5 h1 (g := fun y : (A × ℕ) × B => ((y.1.1, y.2), y.1.2)) (by fun_prop)) (by fun_prop)
  refine (exists_computable_is_repred h).of_eq fun a => ⟨fun ⟨n, hn⟩ b hb => (h3 _).2 ⟨n, hn b hb⟩, ?_⟩
  show (∀ b ∈ l a, p (a, b)) → ∃ n, ∀ b ∈ l a, P ((a, b), n)
  induction l a with
  | nil => exact fun _ => ⟨0, by simp⟩
  | cons b L ih =>
    intro H
    obtain ⟨n, hn⟩ := ih fun b hb => H b (List.mem_cons_of_mem _ hb)
    obtain ⟨n', hn'⟩ := (h3 _).1 (H b List.mem_cons_self)
    refine ⟨max n n', fun b' hb' => ?_⟩
    rcases List.mem_cons.1 hb' with rfl | hb'
    · exact h2 _ _ _ (le_max_right _ _) hn'
    · exact h2 _ _ _ (le_max_left _ _) (hn _ hb')

theorem redpred_finite_ball {ι : Type} [Finite ι] {r : ι → A → Prop} (hr : ∀ i, REPred (r i)) :
    REPred fun a => ∀ i, r i a := by
  classical
  have := Fintype.ofFinite ι
  suffices ∀ s : Finset ι, REPred fun a => ∀ i ∈ s, r i a from
    (this Finset.univ).of_eq fun _ => by simp
  intro s
  induction s using Finset.induction_on with
  | empty => exact (computable_pred_eq_computable_function_closure_5 (const 0) (const 0)).to_re.of_eq fun _ => by simp
  | insert i s _ ih => exact (repred_and_recursively_enumerable_predicates_3 (hr i) ih).of_eq fun _ => by simp

theorem redpred_choice_function {r : A × B → Prop} (hr : REPred r) (h : ∀ a, ∃ b, r (a, b)) :
    ∃ f : A → B, Computable f ∧ ∀ a, r (a, f a) := by
  classical
  obtain ⟨P, h1, -, h3⟩ := repred_exists_nat_decomposition hr
  let Q : A → ℕ → Prop := fun a n =>
    ∃ b ∈ (Encodable.decode n : Option (B × ℕ)).toList, P ((a, b.1), b.2)
  have hQ : ComputablePred fun x : A × ℕ => Q x.1 x.2 :=
    computable_pred_exists_mem_list_computable_function_closure_5 (r := fun (x : A × ℕ) (b : B × ℕ) => P ((x.1, b.1), b.2))
      (computable_pred_comp_computable_function_closure_5 h1 (g := fun y : (A × ℕ) × B × ℕ => ((y.1.1, y.2.1), y.2.2)) (by fun_prop))
      (Primrec.optionToList.to_comp.comp (Computable.decode.comp Computable.snd))
  have ex : ∀ a, ∃ n, Q a n := fun a => by
    obtain ⟨b, hb⟩ := h a
    obtain ⟨n, hn⟩ := (h3 _).1 hb
    exact ⟨Encodable.encode (b, n), (b, n), by simp, hn⟩
  choose f ceiling_quotient_formula degree_formula_local_embedding_approximation using fun a => Nat.find_spec (ex a)
  have hf : Computable f := Computable.option_some_iff.1
    ((Computable.decode.comp (Computable.find hQ ex)).of_eq fun a => by simpa using ceiling_quotient_formula a)
  exact ⟨fun a => (f a).1, by fun_prop, fun a => (h3 _).2 ⟨_, degree_formula_local_embedding_approximation a⟩⟩

def list_prefixes_n {C : Type} (l : List C) (n : ℕ) : List (List C) :=
  (fun L => l.flatMap fun a => L.map fun x => a :: x)^[n] [[]]

theorem list_prefixes_n_mem_iff {C : Type} {l : List C} {n : ℕ} {x : List C} :
    x ∈ list_prefixes_n l n ↔ x.length = n ∧ ∀ a ∈ x, a ∈ l := by
  induction n generalizing x with
  | zero => cases x <;> simp [list_prefixes_n]
  | succ n ih =>
    have : list_prefixes_n l (n + 1) = l.flatMap fun a => (list_prefixes_n l n).map fun x => a :: x := by
      simp [list_prefixes_n, Function.iterate_succ_apply']
    rw [this]
    cases x with
    | nil => simp
    | cons a x => simp [ih]; tauto

@[fun_prop] theorem list_prefixes_n_computable {l : A → List B} {n : A → ℕ} (hl : Computable l)
    (hn : Computable n) : Computable fun a => list_prefixes_n (l a) (n a) :=
  iterate (h := fun a (L : List (List B)) => (l a).flatMap fun b => L.map fun x => b :: x)
    (by fun_prop) hn (const _)

end number_field_discriminant_height_bounds.recursively_enumerable_predicates_2
