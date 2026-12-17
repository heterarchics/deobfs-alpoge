import Proofs.computable_predicate_arith

namespace number_field_discriminant_height_bounds.arithmetization_and_computable_predicates

open prime_ideal_containment_set recursively_enumerable_predicates_2

abbrev good_structure_bilinear_form_shift_operator := List ℕ × ℕ
abbrev U := ℕ × good_structure_bilinear_form_shift_operator

def sum_elim_preserves_family (b t : ℕ) (e : good_structure_bilinear_form_shift_operator) : ℕ :=
  Nat.pair (Nat.pair b t) (Nat.pair (Encodable.encode e.1) e.2) + 1

def A (a b : ℕ) : ℕ := sum_elim_preserves_family 0 (expr_x.add (.var 0) (.var 1)).arith_term_encode ([a, b], 0)
def M (a b : ℕ) : ℕ := sum_elim_preserves_family 0 (expr_x.mul (.var 0) (.var 1)).arith_term_encode ([a, b], 0)
def N (a : ℕ) : ℕ := sum_elim_preserves_family 0 (expr_x.neg (.var 0)).arith_term_encode ([a], 0)
def I (a : ℕ) : ℕ := sum_elim_preserves_family 0 (expr_x.inv (.var 0)).arith_term_encode ([a], 0)
def Z : ℕ := sum_elim_preserves_family 0 (expr_x.nat 0).arith_term_encode ([], 0)
def E : ℕ := sum_elim_preserves_family 0 (expr_x.nat 1).arith_term_encode ([], 0)
def Q (a b : ℕ) : U := ((arith_formula.eq (.var 0) (.var 1)).arith_term_encode, [a, b], 0)
def fixes_low_vectors (a : ℕ) : U := ((arith_formula.base (.var 0)).arith_term_encode, [a], 0)
def int_term (a : ℕ) : U := ((arith_formula.int (.var 0)).arith_term_encode, [a], 0)
def encode_zero_arithmetization_and_computable_predicates (i : ℕ) : ℕ := Nat.pair 0 i
def encode_succ (i : ℕ) : ℕ := Nat.pair 1 i

def ring_axiom_rules (x y z w : ℕ) : List (List U × List U) :=
  [([], [Q x x]),
    ([Q x y], [Q y x]),
    ([Q x y, Q y z], [Q x z]),
    ([Q x y, Q z w], [Q (A x z) (A y w)]),
    ([Q x y, Q z w], [Q (M x z) (M y w)]),
    ([Q x y], [Q (N x) (N y)]),
    ([Q x y], [Q (I x) (I y)]),
    ([Q x y, fixes_low_vectors x], [fixes_low_vectors y]),
    ([Q x y, int_term x], [int_term y]),
    ([], [Q (A (A x y) z) (A x (A y z))]),
    ([], [Q (A Z x) x]),
    ([], [Q (A (N x) x) Z]),
    ([], [Q (M (M x y) z) (M x (M y z))]),
    ([], [Q (M x y) (M y x)]),
    ([], [Q (M E x) x]),
    ([], [Q x Z, Q (M x (I x)) E]),
    ([], [Q (I Z) Z]),
    ([], [Q (M x (A y z)) (A (M x y) (M x z))]),
    ([Q Z E], [])]

def expression_eval_rules (s t x : ℕ) (e : good_structure_bilinear_form_shift_operator) : List (List U × List U) :=
  [([], [Q (sum_elim_preserves_family 0 (encode_zero_arithmetization_and_computable_predicates x) e) (e.1.getD x e.2)]),
    ([], [Q (sum_elim_preserves_family 0 (encode_succ 0) e) Z]),
    ([], [Q (sum_elim_preserves_family 0 (encode_succ (x + 1)) e) (A (sum_elim_preserves_family 0 (encode_succ x) e) E)]),
    ([], [Q (sum_elim_preserves_family 0 (Nat.pair 2 (Nat.pair s t)) e) (A (sum_elim_preserves_family 0 s e) (sum_elim_preserves_family 0 t e))]),
    ([], [Q (sum_elim_preserves_family 0 (Nat.pair 3 (Nat.pair s t)) e) (M (sum_elim_preserves_family 0 s e) (sum_elim_preserves_family 0 t e))]),
    ([], [Q (sum_elim_preserves_family 0 (Nat.pair 4 s) e) (N (sum_elim_preserves_family 0 s e))]),
    ([], [Q (sum_elim_preserves_family 0 (Nat.pair 5 s) e) (I (sum_elim_preserves_family 0 s e))]),
    ([(Nat.pair 0 (Nat.pair s t), e)], [Q (sum_elim_preserves_family 0 s e) (sum_elim_preserves_family 0 t e)]),
    ([Q (sum_elim_preserves_family 0 s e) (sum_elim_preserves_family 0 t e)], [(Nat.pair 0 (Nat.pair s t), e)]),
    ([(Nat.pair 1 s, e)], [fixes_low_vectors (sum_elim_preserves_family 0 s e)]),
    ([fixes_low_vectors (sum_elim_preserves_family 0 s e)], [(Nat.pair 1 s, e)]),
    ([(Nat.pair 2 s, e)], [int_term (sum_elim_preserves_family 0 s e)]),
    ([int_term (sum_elim_preserves_family 0 s e)], [(Nat.pair 2 s, e)])]

def quantifier_rules (φ ψ x : ℕ) (l : List ℕ) (e : good_structure_bilinear_form_shift_operator) : List (List U × List U) :=
  [([(Nat.pair 3 φ, e), (φ, e)], []),
    ([], [(φ, e), (Nat.pair 3 φ, e)]),
    ([(Nat.pair 4 (Nat.pair φ ψ), e)], [(φ, e)]),
    ([(Nat.pair 4 (Nat.pair φ ψ), e)], [(ψ, e)]),
    ([(φ, e), (ψ, e)], [(Nat.pair 4 (Nat.pair φ ψ), e)]),
    ([(φ, x :: e.1, e.2)], [(Nat.pair 5 φ, e)]),
    ([(Nat.pair 5 φ, e)], [(φ, sum_elim_preserves_family 1 φ e :: e.1, e.2)]),
    ([(Nat.pair 6 (Nat.pair (Encodable.encode l) φ), e)],
      [(φ, l.map (e.1.getD · e.2), e.1.getD 0 e.2)]),
    ([(φ, l.map (e.1.getD · e.2), e.1.getD 0 e.2)],
      [(Nat.pair 6 (Nat.pair (Encodable.encode l) φ), e)])]

section
variable {α : Type} [Primcodable α] {f g k : α → ℕ} {e : α → good_structure_bilinear_form_shift_operator}

@[fun_prop] theorem computable_triple_apply_arithmetization_and_computable_predicates (hf : Computable f) (hg : Computable g) (he : Computable e) :
    Computable fun a => sum_elim_preserves_family (f a) (g a) (e a) := by unfold sum_elim_preserves_family; fun_prop
@[fun_prop] theorem computable_add_arithmetization_and_computable_predicates (hf : Computable f) (hg : Computable g) :
    Computable fun a => A (f a) (g a) := by unfold A; fun_prop
@[fun_prop] theorem computable_M_binary (hf : Computable f) (hg : Computable g) :
    Computable fun a => M (f a) (g a) := by unfold M; fun_prop
@[fun_prop] theorem computable_Q_binary (hf : Computable f) (hg : Computable g) :
    Computable fun a => Q (f a) (g a) := by unfold Q; fun_prop
@[fun_prop] theorem computable_N_unary (hf : Computable f) : Computable fun a => N (f a) := by
  unfold N; fun_prop
@[fun_prop] theorem computable_I_unary (hf : Computable f) : Computable fun a => I (f a) := by
  unfold I; fun_prop
@[fun_prop] theorem computable_var_unary (hf : Computable f) : Computable fun a => fixes_low_vectors (f a) := by
  unfold fixes_low_vectors; fun_prop
@[fun_prop] theorem computable_nat_unary (hf : Computable f) : Computable fun a => int_term (f a) := by
  unfold int_term; fun_prop
@[fun_prop] theorem computable_op6_unary (hf : Computable f) : Computable fun a => encode_zero_arithmetization_and_computable_predicates (f a) := by
  unfold encode_zero_arithmetization_and_computable_predicates; fun_prop
@[fun_prop] theorem computable_op7_unary (hf : Computable f) : Computable fun a => encode_succ (f a) := by
  unfold encode_succ; fun_prop

set_option maxHeartbeats 1000000 in
@[fun_prop] theorem computable_quadruple_op1 {r : α → ℕ} (hf : Computable f) (hg : Computable g) (hk : Computable k)
    (hr : Computable r) : Computable fun a => ring_axiom_rules (f a) (g a) (k a) (r a) := by
  unfold ring_axiom_rules; fun_prop (config := { maxSteps := 1000000 })

set_option maxHeartbeats 1000000 in
@[fun_prop] theorem computable_quadruple_op2 (hf : Computable f) (hg : Computable g) (hk : Computable k)
    (he : Computable e) : Computable fun a => expression_eval_rules (f a) (g a) (k a) (e a) := by
  unfold expression_eval_rules; fun_prop (config := { maxSteps := 1000000 })

set_option maxHeartbeats 1000000 in
@[fun_prop] theorem computable_quintuple_op {l : α → List ℕ} (hf : Computable f) (hg : Computable g)
    (hk : Computable k) (hl : Computable l) (he : Computable e) :
    Computable fun a => quantifier_rules (f a) (g a) (k a) (l a) (e a) := by
  unfold quantifier_rules; fun_prop (config := { maxSteps := 1000000 })

end

def approx_def (embed_single_coord : ℕ → ℕ) (c : ℕ) (k : List U × List U) : Prop :=
  (∃ y : ℕ × ℕ × ℕ × ℕ, k ∈ ring_axiom_rules y.1 y.2.1 y.2.2.1 y.2.2.2) ∨
  (∃ y : (ℕ × ℕ) × ℕ × good_structure_bilinear_form_shift_operator, (∃ s : expr_x, s.arith_term_encode = y.1.1) ∧ (∃ t : expr_x, t.arith_term_encode = y.1.2) ∧
    k ∈ expression_eval_rules y.1.1 y.1.2 y.2.1 y.2.2) ∨
  (∃ y : (ℕ × ℕ) × ℕ × List ℕ × good_structure_bilinear_form_shift_operator, (∃ s : arith_formula, s.arith_term_encode = y.1.1) ∧ (∃ t : arith_formula, t.arith_term_encode = y.1.2) ∧
    k ∈ quantifier_rules y.1.1 y.1.2 y.2.1 y.2.2.1 y.2.2.2) ∨
  (∃ y : ℕ × good_structure_bilinear_form_shift_operator, k = ([], [(embed_single_coord y.1, y.2)])) ∨ k = ([(c, [], Z)], [])

theorem transition_is_repred {embed_single_coord : ℕ × ℕ → ℕ} (h : Computable embed_single_coord) :
    REPred fun x : (ℕ × ℕ) × List U × List U => approx_def (fun n => embed_single_coord (x.1.1, n)) x.1.2 x.2 := by
  refine repred_or_recursively_enumerable_predicates_3 (exists_computable_B_is_repred (q := fun z : ((ℕ × ℕ) × List U × List U) × ℕ × ℕ × ℕ × ℕ =>
      z.1.2 ∈ ring_axiom_rules z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) (by h_aux_7))
    (repred_or_recursively_enumerable_predicates_3 (exists_computable_B_is_repred (q := fun z : ((ℕ × ℕ) × List U × List U) × (ℕ × ℕ) × ℕ × good_structure_bilinear_form_shift_operator =>
      (∃ s : expr_x, s.arith_term_encode = z.2.1.1) ∧ (∃ t : expr_x, t.arith_term_encode = z.2.1.2) ∧
        z.1.2 ∈ expression_eval_rules z.2.1.1 z.2.1.2 z.2.2.1 z.2.2.2)
      (computable_pred_and_computable_function_closure_5 (computable_pred_comp_computable_function_closure_5 computable_pred_exists_term_with_index (by fun_prop)) (computable_pred_and_computable_function_closure_5 (computable_pred_comp_computable_function_closure_5 computable_pred_exists_term_with_index (by fun_prop)) (by h_aux_7))))
    (repred_or_recursively_enumerable_predicates_3 (exists_computable_B_is_repred (q := fun z : ((ℕ × ℕ) × List U × List U) × (ℕ × ℕ) × ℕ × List ℕ × good_structure_bilinear_form_shift_operator =>
      (∃ s : arith_formula, s.arith_term_encode = z.2.1.1) ∧ (∃ t : arith_formula, t.arith_term_encode = z.2.1.2) ∧
        z.1.2 ∈ quantifier_rules z.2.1.1 z.2.1.2 z.2.2.1 z.2.2.2.1 z.2.2.2.2)
      (computable_pred_and_computable_function_closure_5 (computable_pred_comp_computable_function_closure_5 computable_pred_exists_formula_with_index (by fun_prop)) (computable_pred_and_computable_function_closure_5 (computable_pred_comp_computable_function_closure_5 computable_pred_exists_formula_with_index (by fun_prop)) (by h_aux_7))))
    (repred_or_recursively_enumerable_predicates_3 (exists_computable_B_is_repred (q := fun z : ((ℕ × ℕ) × List U × List U) × ℕ × good_structure_bilinear_form_shift_operator =>
      z.1.2 = ([], [(embed_single_coord (z.1.1.1, z.2.1), z.2.2)])) (by h_aux_7))
      (ComputablePred.to_re (by h_aux_7)))))

theorem transition_invariant_iff {τ : U → Prop} {embed_single_coord : ℕ → ℕ} {c : ℕ} : (∀ k, approx_def embed_single_coord c k → truncation_cone_approximation τ k) ↔
    (∀ x y z w, ∀ k ∈ ring_axiom_rules x y z w, truncation_cone_approximation τ k) ∧
    (∀ (s t : expr_x) x e, ∀ k ∈ expression_eval_rules s.arith_term_encode t.arith_term_encode x e, truncation_cone_approximation τ k) ∧
    (∀ (φ ψ : arith_formula) x l e, ∀ k ∈ quantifier_rules φ.arith_term_encode ψ.arith_term_encode x l e, truncation_cone_approximation τ k) ∧
    (∀ n e, τ (embed_single_coord n, e)) ∧ ¬ τ (c, [], Z) := by
  constructor
  · intro h
    refine ⟨fun x y z w k hk => h k (.inl ⟨(x, y, z, w), hk⟩),
      fun s t x e k hk => h k (.inr (.inl ⟨((_, _), x, e), ⟨s, rfl⟩, ⟨t, rfl⟩, hk⟩)),
      fun s t x l e k hk => h k (.inr (.inr (.inl ⟨((_, _), x, l, e), ⟨s, rfl⟩, ⟨t, rfl⟩, hk⟩))),
      fun n e => ?_, ?_⟩
    · simpa [truncation_cone_approximation] using h _ (.inr (.inr (.inr (.inl ⟨(n, e), rfl⟩))))
    · simpa [truncation_cone_approximation] using h _ (.inr (.inr (.inr (.inr rfl))))
  · rintro ⟨h1, h2, h3, h4, h5⟩ k (⟨y, h⟩ | ⟨⟨⟨_, _⟩, y⟩, ⟨s, rfl⟩, ⟨t, rfl⟩, h⟩ |
      ⟨⟨⟨_, _⟩, y⟩, ⟨s, rfl⟩, ⟨t, rfl⟩, h⟩ | ⟨y, rfl⟩ | rfl)
    · exact h1 _ _ _ _ k h
    · exact h2 _ _ _ _ k h
    · exact h3 _ _ _ _ _ k h
    · simpa [truncation_cone_approximation] using h4 _ _
    · simpa [truncation_cone_approximation] using h5

section
variable (s t : expr_x) (φ ψ : arith_formula) (i : ℕ) (l : List ℕ)
theorem var_index_eq : encode_zero_arithmetization_and_computable_predicates i = (expr_x.var i).arith_term_encode := rfl
theorem nat_index_eq : encode_succ i = (expr_x.nat i).arith_term_encode := rfl
theorem pair_two_eq_add : Nat.pair 2 (Nat.pair s.arith_term_encode t.arith_term_encode) = (expr_x.add s t).arith_term_encode := rfl
theorem pair_three_eq_mul : Nat.pair 3 (Nat.pair s.arith_term_encode t.arith_term_encode) = (expr_x.mul s t).arith_term_encode := rfl
theorem pair_four_eq_neg : Nat.pair 4 s.arith_term_encode = (expr_x.neg s).arith_term_encode := rfl
theorem pair_five_eq_inv : Nat.pair 5 s.arith_term_encode = (expr_x.inv s).arith_term_encode := rfl
theorem pair_zero_eq_eq : Nat.pair 0 (Nat.pair s.arith_term_encode t.arith_term_encode) = (arith_formula.eq s t).arith_term_encode := rfl
theorem pair_one_eq_base : Nat.pair 1 s.arith_term_encode = (arith_formula.base s).arith_term_encode := rfl
theorem pair_two_eq_int : Nat.pair 2 s.arith_term_encode = (arith_formula.int s).arith_term_encode := rfl
theorem pair_three_eq_not : Nat.pair 3 φ.arith_term_encode = φ.not.arith_term_encode := rfl
theorem pair_four_eq_and : Nat.pair 4 (Nat.pair φ.arith_term_encode ψ.arith_term_encode) = (φ.and ψ).arith_term_encode := rfl
theorem pair_five_eq_ex : Nat.pair 5 φ.arith_term_encode = φ.ex.arith_term_encode := rfl
theorem pair_six_eq_bind : Nat.pair 6 (Nat.pair (Encodable.encode l) φ.arith_term_encode) = (φ.multi_poly_index_map l).arith_term_encode := rfl
end

theorem cons_cons_iff_x {τ : U → Prop} {u : U} {n p : List U} :
    truncation_cone_approximation τ (u :: n, p) ↔ (τ u → truncation_cone_approximation τ (n, p)) := by simp [truncation_cone_approximation]

theorem nil_nil_iff_false {τ : U → Prop} : truncation_cone_approximation τ ([], []) ↔ False := by simp [truncation_cone_approximation]

theorem nil_singleton_iff {τ : U → Prop} {u : U} : truncation_cone_approximation τ ([], [u]) ↔ τ u := by simp [truncation_cone_approximation]

theorem nil_two_iff {τ : U → Prop} {u v : U} : truncation_cone_approximation τ ([], [u, v]) ↔ (¬ τ u → τ v) := by
  rw [← or_iff_not_imp_left]
  simp [truncation_cone_approximation]

def build_context_list {Ω : Type} (ι : ℕ → Ω) (e : good_structure_bilinear_form_shift_operator) (i : ℕ) : Ω := ι (e.1.getD i e.2)

theorem cons_nth_indexed_fun {Ω : Type} (ι : ℕ → Ω) (x : ℕ) (e : good_structure_bilinear_form_shift_operator) :
    build_context_list ι (x :: e.1, e.2) = fun i => Nat.casesOn i (ι x) (build_context_list ι e) := by
  funext i
  cases i <;> rfl

theorem map_getD_indexed_fun {Ω : Type} (ι : ℕ → Ω) (l : List ℕ) (e : good_structure_bilinear_form_shift_operator) :
    build_context_list ι (l.map (e.1.getD · e.2), e.1.getD 0 e.2) = fun i => build_context_list ι e (l.getD i 0) := by
  funext i
  exact congrArg ι (List.getD_map l 0 (e.1.getD · e.2))

end number_field_discriminant_height_bounds.arithmetization_and_computable_predicates
