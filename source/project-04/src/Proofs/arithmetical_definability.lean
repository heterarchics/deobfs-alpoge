import Proofs.provable_type_class
set_option autoImplicit false
noncomputable section
namespace arithmetical_definability
open MvPolynomial
def interleave_sequences_arithmetical_definability {α : Type} (e e' : ℕ → α) (n : ℕ) : α := if n % 2 = 0 then e (n / 2) else e' (n / 2)
inductive tangent_space_structure : Type
  | add | mul | one
  | not (φ : tangent_space_structure) | and (φ ψ : tangent_space_structure) | ex (φ : tangent_space_structure) | all (φ : tangent_space_structure)
  | multi_poly_index_map (f : ℕ → ℕ) (r : ℕ → ℕ → ℕ) (hf : Primrec f) (hr : Primrec₂ r) (φ : tangent_space_structure)
def tangent_space_structure.truncation_cone_approximation (K : Type) [Field K] : tangent_space_structure → ℕ → (ℕ → K) → Prop
  | .add, _, e => e 0 + e 1 = e 2
  | .mul, _, e => e 0 * e 1 = e 2
  | .one, _, e => e 0 = 1
  | .not φ, n, e => ¬ φ.truncation_cone_approximation K n e
  | .and φ ψ, n, e => φ.truncation_cone_approximation K n e ∧ ψ.truncation_cone_approximation K n e
  | .ex φ, n, e => ∃ e', φ.truncation_cone_approximation K n (interleave_sequences_arithmetical_definability e e')
  | .all φ, n, e => ∀ i < n.unpair.2, φ.truncation_cone_approximation K (Nat.pair n.unpair.1 i) e
  | .multi_poly_index_map f r _ _ φ, n, e => φ.truncation_cone_approximation K (f n) fun i => e (r n i)
abbrev E := ℕ → ℂ
def good_function_structure_probabilistic_independence_bounds {α : Type} (enc : α → ℕ) (P : α → E → Prop) : Prop := ∃ φ : tangent_space_structure, ∀ a e, P a e ↔ φ.truncation_cone_approximation ℂ (enc a) e
def algebraic_witness_property : Prop := ∀ (φ : tangent_space_structure) (n : ℕ), ∃ T : Finset (Finset (MvPolynomial ℕ ℤ) × MvPolynomial ℕ ℤ), ∀ (K : Type) [Field K] [IsAlgClosed K] (e : ℕ → K),
  φ.truncation_cone_approximation K n e ↔ ∃ t ∈ T, (∀ p ∈ t.1, aeval e p = 0) ∧ aeval e t.2 ≠ 0
def bounded_quantifier_property : Prop := ∀ (φ : tangent_space_structure) (n : ℕ → ℕ) (c : E), (∀ e, ∃ w, φ.truncation_cone_approximation ℂ (n w) (interleave_sequences_arithmetical_definability c e)) → ∃ W, ∀ e, ∃ w ≤ W, φ.truncation_cone_approximation ℂ (n w) (interleave_sequences_arithmetical_definability c e)
def computable_bounding_function_arithmetical_definability : Prop := ∀ P : ℕ × ℕ → E → Prop, good_function_structure_probabilistic_independence_bounds (fun a => Nat.pair a.1 a.2) P → (∀ k e, ∃ w, P (k, w) e) →
  ∃ G : ℕ → ℕ, Computable G ∧ ∀ k e, ∃ w ≤ G k, P (k, w) e
inductive sort_tag | n | k | e
abbrev sort_to_type : sort_tag → Type
  | .n => ℕ
  | .k => ℂ
  | .e => E
abbrev noetherian_condition := formal_provable_type_class_framework.type_class sort_to_type
def norm_map_2 (M : noetherian_condition) (a : ℕ) : M.T .n := M.le_of_le_default (n := .n) (0 : ℕ) (fun a _ : ℕ => a + 1) a
def twisted_sum_map (M : noetherian_condition) (e : M.T .e) (i : ℕ) : M.T .k := M.ap (a := .e) (b := .n) (c := .k) (fun e i => e i) e (norm_map_2 M i)
def tendsto_cubic_bound (M : noetherian_condition) (F : Field (M.T .k)) : Prop := (∀ x y, F.add x y = M.ap (a := .k) (b := .k) (c := .k) (· + ·) x y) ∧
  (∀ x y, F.mul x y = M.ap (a := .k) (b := .k) (c := .k) (· * ·) x y) ∧ F.one = M.norm_ratio_bound_special (a := .k) (1 : ℂ)
def primitive_recursive_and_order_axioms : Prop := (∀ f : ℕ → ℕ → ℕ, Primrec₂ f → formal_provable_type_class_framework.set_indicator_representation fun M : noetherian_condition => ∀ a b, M.ap (a := .n) (b := .n) (c := .n) f (norm_map_2 M a) (norm_map_2 M b) = norm_map_2 M (f a b)) ∧
  formal_provable_type_class_framework.set_indicator_representation fun M : noetherian_condition => ∀ x a, M.coepp_transfer (a := .n) (b := .n) (· < ·) x (norm_map_2 M a) ↔ ∃ i < a, x = norm_map_2 M i
def bounded_set_finiteness : Prop := formal_provable_type_class_framework.set_indicator_representation fun M : noetherian_condition => (∃ F : Field (M.T .k), tendsto_cubic_bound M F ∧ @IsAlgClosed _ F ∧ @CharZero _ F.toDivisionRing.toRing.toAddGroupWithOne.toAddMonoidWithOne) ∧
  ∀ (v : ℕ → M.T .k) (m : ℕ), ∃ e, ∀ i < m, twisted_sum_map M e i = v i
def formula_evaluation_axiom : Prop := ∀ φ : tangent_space_structure, formal_provable_type_class_framework.set_indicator_representation fun M : noetherian_condition => ∀ F : Field (M.T .k), tendsto_cubic_bound M F → ∀ a e,
  M.coepp_transfer (a := .n) (b := .e) (φ.truncation_cone_approximation ℂ) (norm_map_2 M a) e ↔ @tangent_space_structure.truncation_cone_approximation _ F φ a (twisted_sum_map M e)
def main_implication_arithmetical_definability : Prop := primitive_recursive_and_order_axioms → bounded_set_finiteness → formula_evaluation_axiom
def full_chain_implication_arithmetical_definability : Prop := formal_provable_type_class_framework.computable_bound_existence_formal_provable_type_class_framework → algebraic_witness_property → bounded_quantifier_property → primitive_recursive_and_order_axioms → bounded_set_finiteness → formula_evaluation_axiom → computable_bounding_function_arithmetical_definability
end arithmetical_definability
