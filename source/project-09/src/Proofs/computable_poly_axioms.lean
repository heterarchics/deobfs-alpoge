import Proofs.signed_nat_list_polynomials
import Proofs.fast_growing_dependence_bounds

noncomputable section

namespace bounded_height_framework.computable_polynomial_axioms_and_schanuel

open MvPolynomial V.extended_scheme_height_properties V.algebraic_independence_bounding

variable {α β : Type} [Primcodable α] [Primcodable β]

def computable_function_closure_2 (p : α → MvPolynomial ℕ ℤ) : Prop := ∃ c : α → signed_nat_list, Computable c ∧ ∀ a, (c a).val X = p a

def matrix_patch (x y : ℕ → ℂ) (i : ℕ) : ℂ := if i % 2 = 0 then x (i / 2) else y (i / 2)

def satisfiable_by_interleave (E : List signed_nat_list) (x : ℕ → ℂ) : Prop := ∃ y, ∀ c ∈ E, c.val (matrix_patch x y) = 0

def arithmetically_definable_computable_polynomial_axioms_and_schanuel (R : α → (ℕ → ℂ) → Prop) : Prop := ∃ E : α → List signed_nat_list, Computable E ∧ ∀ a x, R a x ↔ satisfiable_by_interleave (E a) x

def bi_arithmetically_definable (R : α → (ℕ → ℂ) → Prop) : Prop := arithmetically_definable_computable_polynomial_axioms_and_schanuel R ∧ arithmetically_definable_computable_polynomial_axioms_and_schanuel fun a x => ¬ R a x

def binary_tree (φ : α → (ℕ → ℂ) → ℂ) : Prop := arithmetically_definable_computable_polynomial_axioms_and_schanuel fun a x => x 0 = φ a fun i => x (i + 1)

def computable_enumeration {ι : α → Type} [∀ a, Fintype (ι a)] (enc : ∀ a, ι a → β) : Prop :=
  ∃ l : α → List β, Computable l ∧ ∀ a, (l a : Multiset β) = Finset.univ.val.map (enc a)

def size (c : signed_nat_list) : ℕ := (c.map fun m => m.2.length + 1).sum

def cons_nat {R : Type} (a : R) (x : ℕ → R) (i : ℕ) : R := i.casesOn a x

def indicator_fin2 {R : Type} [Zero R] (T : List ℕ) (x : ℕ → R) (l : ℕ) : R := (T.map x).getD l 0

def good_hypothesis (T : List ℕ) (x : ℕ → ℂ) : Prop := AlgebraicIndependent ℚ fun l : Fin T.length => x (T.get l)

structure computable_polynomial_axioms : Prop where
  comp {α β : Type} [Primcodable α] [Primcodable β] {p : β → _} {f : α → β} : computable_function_closure_2 p → Computable f → computable_function_closure_2 fun a => p (f a)
  var {α : Type} [Primcodable α] {f : α → ℕ} : Computable f → computable_function_closure_2 fun a => X (f a)
  int {α : Type} [Primcodable α] {f : α → ℤ} : Computable f → computable_function_closure_2 fun a => (f a : MvPolynomial ℕ ℤ)
  add {α : Type} [Primcodable α] {p q : α → _} : computable_function_closure_2 p → computable_function_closure_2 q → computable_function_closure_2 fun a => p a + q a
  sub {α : Type} [Primcodable α] {p q : α → _} : computable_function_closure_2 p → computable_function_closure_2 q → computable_function_closure_2 fun a => p a - q a
  mul {α : Type} [Primcodable α] {p q : α → _} : computable_function_closure_2 p → computable_function_closure_2 q → computable_function_closure_2 fun a => p a * q a
  ite {α : Type} [Primcodable α] {p q : α → _} {b : α → Prop} [DecidablePred b] : ComputablePred b → computable_function_closure_2 p → computable_function_closure_2 q →
    computable_function_closure_2 fun a => if b a then p a else q a
  sum {α : Type} [Primcodable α] {n : α → ℕ} {p : α × ℕ → _} : Computable n → computable_function_closure_2 p →
    computable_function_closure_2 fun a => ∑ i ∈ Finset.range (n a), p (a, i)
  prod {α : Type} [Primcodable α] {n : α → ℕ} {p : α × ℕ → _} : Computable n → computable_function_closure_2 p →
    computable_function_closure_2 fun a => ∏ i ∈ Finset.range (n a), p (a, i)
  subst {α : Type} [Primcodable α] {p : α → _} {q : α × ℕ → _} : computable_function_closure_2 p → computable_function_closure_2 q →
    computable_function_closure_2 fun a => aeval (fun i => q (a, i)) (p a)
  det {α : Type} [Primcodable α] {n : α → ℕ} {p : α × ℕ × ℕ → _} : Computable n → computable_function_closure_2 p →
    computable_function_closure_2 fun a => (Matrix.of fun i j : Fin (n a) => p (a, i, j)).det
  isZero {α : Type} [Primcodable α] {p : α → _} : computable_function_closure_2 p → ComputablePred fun a => p a = 0
  deriv : Computable₂ signed_nat_list.expand_by_count
  size : Computable size
  bounded {τ : Type} (c : signed_nat_list) (v : ℕ → MvPolynomial τ ℤ) : (∀ i, v i = 0 ∨ ∃ t, v i = X t) → main_estimates_and_descent (computable_polynomial_axioms_and_schanuel.size c) (c.val v)
  enumerate : ∃ l : ℕ → List signed_nat_list, Computable l ∧ ∀ s, ∀ n ≤ s, ∀ H : MvPolynomial (Fin n) ℤ, main_estimates_and_descent s H →
    ∃ c ∈ l s, c.val X = rename Fin.val H

structure computable_relation_axioms : Prop where
  comp {α β : Type} [Primcodable α] [Primcodable β] {P : β → Prop} {f : α → β} : REPred P → Computable f →
    REPred fun a => P (f a)
  and {α : Type} [Primcodable α] {P Q : α → Prop} : REPred P → REPred Q → REPred fun a => P a ∧ Q a
  or {α : Type} [Primcodable α] {P Q : α → Prop} : REPred P → REPred Q → REPred fun a => P a ∨ Q a
  ex {α β : Type} [Primcodable α] [Primcodable β] {P : α × β → Prop} : REPred P → REPred fun a => ∃ b, P (a, b)
  all {α β : Type} [Primcodable α] [Primcodable β] {P : α × β → Prop} {l : α → List β} : REPred P → Computable l →
    REPred fun a => ∀ b ∈ l a, P (a, b)
  h_repred_bounded {α : Type} [Primcodable α] {P : α × ℕ → Prop} {n : α → ℕ} : REPred P → Computable n →
    REPred fun a => ∀ i < n a, P (a, i)
  choice {α β : Type} [Primcodable α] [Primcodable β] {P : α × β → Prop} : REPred P → ∃ f : α →. β, Partrec f ∧
    ∀ a, (∀ b ∈ f a, P (a, b)) ∧ ((∃ b, P (a, b)) → (f a).Dom)
  repred_total_selection_2 {α β : Type} [Primcodable α] [Primcodable β] {P : α × β → Prop} : REPred P → (∀ a, ∃ b, P (a, b)) →
    ∃ f : α → β, Computable f ∧ ∀ a, P (a, f a)
  list_prefixes_n {β : Type} [Primcodable β] : ∃ t : List β × ℕ → List (List β), Computable t ∧
    ∀ l n w, w ∈ t (l, n) ↔ w.length = n ∧ ∀ b ∈ w, b ∈ l

structure computable_enumeration_axioms : Prop where
  fin {α : Type} [Primcodable α] {n : α → ℕ} : Computable n → computable_enumeration fun a (i : Fin (n a)) => (i : ℕ)
  prod {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ] {ι κ : α → Type} [∀ a, Fintype (ι a)]
    [∀ a, Fintype (κ a)] {e : ∀ a, ι a → β} {e' : ∀ a, κ a → γ} : computable_enumeration e → computable_enumeration e' →
      computable_enumeration fun a (p : ι a × κ a) => (e a p.1, e' a p.2)
  pi {α β : Type} [Primcodable α] [Primcodable β] {ι : α → Type} [∀ a, Fintype (ι a)] {e : ∀ a, ι a → β} {n : α → ℕ} :
    Computable n → computable_enumeration e → computable_enumeration fun a (f : Fin (n a) → ι a) => List.ofFn fun i => e a (f i)
  comp {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ] {ι : α → Type} [∀ a, Fintype (ι a)] {e : ∀ a, ι a → β}
    {f : γ → α} : computable_enumeration e → Computable f → computable_enumeration fun c => e (f c)

structure arithmetically_definable_relation_axioms : Prop where
  comp {α β : Type} [Primcodable α] [Primcodable β] {R : β → _} {f : α → β} {v : α × ℕ → ℕ} : arithmetically_definable_computable_polynomial_axioms_and_schanuel R → Computable f →
    Computable v → arithmetically_definable_computable_polynomial_axioms_and_schanuel fun a x => R (f a) fun i => x (v (a, i))
  pure {α : Type} [Primcodable α] {P : α → Prop} : ComputablePred P → arithmetically_definable_computable_polynomial_axioms_and_schanuel fun a _ => P a
  zero {α : Type} [Primcodable α] {p : α → _} : computable_function_closure_2 p → bi_arithmetically_definable fun a x => aeval x (p a) = 0
  and {α : Type} [Primcodable α] {R S : α → _} : arithmetically_definable_computable_polynomial_axioms_and_schanuel R → arithmetically_definable_computable_polynomial_axioms_and_schanuel S → arithmetically_definable_computable_polynomial_axioms_and_schanuel fun a x => R a x ∧ S a x
  or {α : Type} [Primcodable α] {R S : α → _} : arithmetically_definable_computable_polynomial_axioms_and_schanuel R → arithmetically_definable_computable_polynomial_axioms_and_schanuel S → arithmetically_definable_computable_polynomial_axioms_and_schanuel fun a x => R a x ∨ S a x
  all {α β : Type} [Primcodable α] [Primcodable β] {R : α × β → _} {l : α → List β} : arithmetically_definable_computable_polynomial_axioms_and_schanuel R → Computable l →
    arithmetically_definable_computable_polynomial_axioms_and_schanuel fun a x => ∀ b ∈ l a, R (a, b) x
  any {α β : Type} [Primcodable α] [Primcodable β] {R : α × β → _} {l : α → List β} : arithmetically_definable_computable_polynomial_axioms_and_schanuel R → Computable l →
    arithmetically_definable_computable_polynomial_axioms_and_schanuel fun a x => ∃ b ∈ l a, R (a, b) x
  ex {α : Type} [Primcodable α] {R : α → (ℕ → ℂ) → (ℕ → ℂ) → Prop} :
    (arithmetically_definable_computable_polynomial_axioms_and_schanuel fun a z => R a (fun i => z (2 * i)) fun i => z (2 * i + 1)) → arithmetically_definable_computable_polynomial_axioms_and_schanuel fun a x => ∃ y, R a x y
  map {α : Type} [Primcodable α] {R : α → _} : arithmetically_definable_computable_polynomial_axioms_and_schanuel R → ∀ a x (σ : ℂ →+* ℂ), R a x → R a (σ ∘ x)

structure recursion_scheme_axioms : Prop where
  comp {α β : Type} [Primcodable α] [Primcodable β] {φ : β → _} {f : α → β} {v : α × ℕ → ℕ} : binary_tree φ → Computable f →
    Computable v → binary_tree fun a x => φ (f a) fun i => x (v (a, i))
  var {α : Type} [Primcodable α] {f : α → ℕ} : Computable f → binary_tree fun a x => x (f a)
  int {α : Type} [Primcodable α] {f : α → ℤ} : Computable f → binary_tree fun a _ => f a
  val {α : Type} [Primcodable α] {c : α → signed_nat_list} {φ : α × ℕ → _} : Computable c → binary_tree φ →
    binary_tree fun a x => (c a).val fun i => φ (a, i) x
  add {α : Type} [Primcodable α] {φ ψ : α → _} : binary_tree φ → binary_tree ψ → binary_tree fun a x => φ a x + ψ a x
  sub {α : Type} [Primcodable α] {φ ψ : α → _} : binary_tree φ → binary_tree ψ → binary_tree fun a x => φ a x - ψ a x
  mul {α : Type} [Primcodable α] {φ ψ : α → _} : binary_tree φ → binary_tree ψ → binary_tree fun a x => φ a x * ψ a x
  div {α : Type} [Primcodable α] {φ ψ : α → _} : binary_tree φ → binary_tree ψ → binary_tree fun a x => φ a x / ψ a x
  pow {α : Type} [Primcodable α] {φ : α → _} {n : α → ℕ} : binary_tree φ → Computable n → binary_tree fun a x => φ a x ^ n a
  ite {α : Type} [Primcodable α] {φ ψ : α → _} {b : α → Prop} [DecidablePred b] : ComputablePred b → binary_tree φ → binary_tree ψ →
    binary_tree fun a x => if b a then φ a x else ψ a x
  cons {α : Type} [Primcodable α] {φ : α → _} {ψ : α × ℕ → _} : binary_tree φ → binary_tree ψ →
    binary_tree fun (p : α × ℕ) x => cons_nat (φ p.1 x) (fun i => ψ (p.1, i) x) p.2
  pick {α : Type} [Primcodable α] {T : α → List ℕ} {ψ : α × ℕ → _} : Computable T → binary_tree ψ →
    binary_tree fun (p : α × ℕ) x => indicator_fin2 (T p.1) (fun i => ψ (p.1, i) x) p.2
  sum {α β : Type} [Primcodable α] [Primcodable β] {φ : α × β → _} {l : α → List β} : binary_tree φ → Computable l →
    binary_tree fun a x => ((l a).map fun b => φ (a, b) x).sum
  prod {α β : Type} [Primcodable α] [Primcodable β] {φ : α × β → _} {l : α → List β} : binary_tree φ → Computable l →
    binary_tree fun a x => ((l a).map fun b => φ (a, b) x).prod
  det {α : Type} [Primcodable α] {n : α → ℕ} {φ : α × ℕ × ℕ → _} : Computable n → binary_tree φ →
    binary_tree fun a x => (Matrix.of fun i j : Fin (n a) => φ (a, i, j) x).det
  tree_weight_function {α β : Type} [Primcodable α] [Primcodable β] {ι : α → Type} [∀ a, Fintype (ι a)] {e : ∀ a, ι a → β}
    {φ : α × β → _} : computable_enumeration e → binary_tree φ →
      (binary_tree fun a x => ∑ i, φ (a, e a i) x) ∧ binary_tree fun a x => ∏ i, φ (a, e a i) x
  eq {α : Type} [Primcodable α] {φ ψ : α → _} : binary_tree φ → binary_tree ψ → bi_arithmetically_definable fun a x => φ a x = ψ a x
  not {α : Type} [Primcodable α] {R : α → _} : bi_arithmetically_definable R → bi_arithmetically_definable fun a x => ¬ R a x
  and {α : Type} [Primcodable α] {R S : α → _} : bi_arithmetically_definable R → bi_arithmetically_definable S → bi_arithmetically_definable fun a x => R a x ∧ S a x
  or {α : Type} [Primcodable α] {R S : α → _} : bi_arithmetically_definable R → bi_arithmetically_definable S → bi_arithmetically_definable fun a x => R a x ∨ S a x
  h_param_thm {α β : Type} [Primcodable α] [Primcodable β] {R : α × β → _} {l : α → List β} : bi_arithmetically_definable R → Computable l →
    (bi_arithmetically_definable fun a x => ∀ b ∈ l a, R (a, b) x) ∧ bi_arithmetically_definable fun a x => ∃ b ∈ l a, R (a, b) x
  below {α : Type} [Primcodable α] {R : α × ℕ → _} {n : α → ℕ} : bi_arithmetically_definable R → Computable n →
    (bi_arithmetically_definable fun a x => ∀ i < n a, R (a, i) x) ∧ bi_arithmetically_definable fun a x => ∃ i < n a, R (a, i) x
  h_lemma {α β : Type} [Primcodable α] [Primcodable β] {ι : α → Type} [∀ a, Fintype (ι a)] {e : ∀ a, ι a → β}
    {R : α × β → _} : computable_enumeration e → arithmetically_definable_computable_polynomial_axioms_and_schanuel R →
      (arithmetically_definable_computable_polynomial_axioms_and_schanuel fun a x => ∀ i, R (a, e a i) x) ∧ arithmetically_definable_computable_polynomial_axioms_and_schanuel fun a x => ∃ i, R (a, e a i) x

def generic_point_condition_nash_blowing_up_tower : Prop := ∀ (E : List signed_nat_list) (T : List ℕ), (∀ x, satisfiable_by_interleave E x → ¬ good_hypothesis T x) →
  ∃ D : signed_nat_list, D.val (indicator_fin2 (List.range T.length) (X : ℕ → MvPolynomial ℕ ℤ)) ≠ 0 ∧ ∀ x, satisfiable_by_interleave E x → D.val (indicator_fin2 T x) = 0

def computable_repred_separation : Prop := ∀ (α : Type) [Primcodable α] (R : α → (ℕ → ℂ) → Prop), arithmetically_definable_computable_polynomial_axioms_and_schanuel R →
  (REPred fun a => ∀ x, ¬ R a x) ∧ ∀ T : α → List ℕ, Computable T → REPred fun a => ∀ x, R a x → ¬ good_hypothesis (T a) x

def implication_to_2 : Prop := eval_ring_homomorphism_properties → computable_relation_axioms → computable_polynomial_axioms

def implication_to : Prop := eval_ring_homomorphism_properties → computable_polynomial_axioms → arithmetically_definable_relation_axioms

def computable_arithmetic_operations : Prop := eval_ring_homomorphism_properties → computable_polynomial_axioms → arithmetically_definable_relation_axioms → recursion_scheme_axioms

def hilbert_criterion_implication : Prop := eval_ring_homomorphism_properties → generic_point_condition_nash_blowing_up_tower

def denominator_clearing_and_aeval : Prop := eval_ring_homomorphism_properties → computable_polynomial_axioms → computable_relation_axioms → arithmetically_definable_relation_axioms → recursion_scheme_axioms → generic_point_condition_nash_blowing_up_tower → computable_repred_separation

end bounded_height_framework.computable_polynomial_axioms_and_schanuel
