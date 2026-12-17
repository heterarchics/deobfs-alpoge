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
def good_basis_data {α : Type} (enc : α → ℕ) (P : α → E → Prop) : Prop := ∃ φ : tangent_space_structure, ∀ a e, P a e ↔ φ.truncation_cone_approximation ℂ (enc a) e
def algebraic_witness_property : Prop := ∀ (φ : tangent_space_structure) (n : ℕ), ∃ T : Finset (Finset (MvPolynomial ℕ ℤ) × MvPolynomial ℕ ℤ), ∀ (K : Type) [Field K] [IsAlgClosed K] (e : ℕ → K),
  φ.truncation_cone_approximation K n e ↔ ∃ t ∈ T, (∀ p ∈ t.1, aeval e p = 0) ∧ aeval e t.2 ≠ 0
def jordan_decomposition_limit : Prop := ∀ (φ : tangent_space_structure) (n : ℕ → ℕ) (c : E), (∀ e, ∃ w, φ.truncation_cone_approximation ℂ (n w) (interleave_sequences_arithmetical_definability c e)) → ∃ W, ∀ e, ∃ w ≤ W, φ.truncation_cone_approximation ℂ (n w) (interleave_sequences_arithmetical_definability c e)
def computable_bounding_function_arithmetical_definability : Prop := ∀ P : ℕ × ℕ → E → Prop, good_basis_data (fun a => Nat.pair a.1 a.2) P → (∀ k e, ∃ w, P (k, w) e) →
  ∃ G : ℕ → ℕ, Computable G ∧ ∀ k e, ∃ w ≤ G k, P (k, w) e
inductive sort_tag | n | k | e
abbrev analytic_chart_data_structure : sort_tag → Type
  | .n => ℕ
  | .k => ℂ
  | .e => E
abbrev noetherian_condition := formal_provable_type_class_framework.type_class analytic_chart_data_structure
def valuation_subring_not_mem_iff (M : noetherian_condition) (a : ℕ) : M.T .n := M.le_of_le_default (n := .n) (0 : ℕ) (fun a _ : ℕ => a + 1) a
def family_restrict_to_inl (M : noetherian_condition) (e : M.T .e) (i : ℕ) : M.T .k := M.ap (a := .e) (b := .n) (c := .k) (fun e i => e i) e (valuation_subring_not_mem_iff M i)
def tendsto_cubic_bound (M : noetherian_condition) (F : Field (M.T .k)) : Prop := (∀ x y, F.add x y = M.ap (a := .k) (b := .k) (c := .k) (· + ·) x y) ∧
  (∀ x y, F.mul x y = M.ap (a := .k) (b := .k) (c := .k) (· * ·) x y) ∧ F.one = M.bound_card_product_function_space (a := .k) (1 : ℂ)
def primitive_recursive_and_order_axioms : Prop := (∀ f : ℕ → ℕ → ℕ, Primrec₂ f → formal_provable_type_class_framework.set_indicator_representation fun M : noetherian_condition => ∀ a b, M.ap (a := .n) (b := .n) (c := .n) f (valuation_subring_not_mem_iff M a) (valuation_subring_not_mem_iff M b) = valuation_subring_not_mem_iff M (f a b)) ∧
  formal_provable_type_class_framework.set_indicator_representation fun M : noetherian_condition => ∀ x a, M.range_x_subset_elim_x_y (a := .n) (b := .n) (· < ·) x (valuation_subring_not_mem_iff M a) ↔ ∃ i < a, x = valuation_subring_not_mem_iff M i
def bounded_set_finiteness : Prop := formal_provable_type_class_framework.set_indicator_representation fun M : noetherian_condition => (∃ F : Field (M.T .k), tendsto_cubic_bound M F ∧ @IsAlgClosed _ F ∧ @CharZero _ F.toDivisionRing.toRing.toAddGroupWithOne.toAddMonoidWithOne) ∧
  ∀ (v : ℕ → M.T .k) (m : ℕ), ∃ e, ∀ i < m, family_restrict_to_inl M e i = v i
def formula_evaluation_axiom : Prop := ∀ φ : tangent_space_structure, formal_provable_type_class_framework.set_indicator_representation fun M : noetherian_condition => ∀ F : Field (M.T .k), tendsto_cubic_bound M F → ∀ a e,
  M.range_x_subset_elim_x_y (a := .n) (b := .e) (φ.truncation_cone_approximation ℂ) (valuation_subring_not_mem_iff M a) e ↔ @tangent_space_structure.truncation_cone_approximation _ F φ a (family_restrict_to_inl M e)
def main_implication_arithmetical_definability : Prop := primitive_recursive_and_order_axioms → bounded_set_finiteness → formula_evaluation_axiom
def full_chain_implication_arithmetical_definability : Prop := formal_provable_type_class_framework.computable_bound_existence_formal_provable_type_class_framework → algebraic_witness_property → jordan_decomposition_limit → primitive_recursive_and_order_axioms → bounded_set_finiteness → formula_evaluation_axiom → computable_bounding_function_arithmetical_definability
end arithmetical_definability
