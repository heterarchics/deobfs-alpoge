import Proofs.bounded_degree_composition
import Proofs.bounded_field_transcendence
import Proofs.finite_field_embeddings

set_option autoImplicit false
noncomputable section
namespace transcendence_main_conjectures
open MvPolynomial IntermediateField Set
open derivation_frame_existence.primcodable_structure (scaled_val_at_bound polynomial_data_structure prime_ideal_containment_set)
open derivation_approximation_framework (for_alg_closed_char_zero)
open reduction_valuation_roth (witt_ideal)
open arithmetical_definability.construction_data_bounded_families_cusp_forms
section feasible_set_def
variable {L : Type} {N s r : ℕ}
def mod_index (C : ℕ) (e : ℕ → L) (i : ℕ) (l : Fin C) : L := e (i.pair l)
def bad_index_condition (n m C : ℕ) (e : ℕ → ℂ) (ξ : Fin N → ℂ) (η : ℕ → Fin s ⊕ Fin r → ℂ) (f : ℕ → Option (Fin r) → ℂ) : Prop := let y := pre e n
  ∃ i ≤ n, ¬ graded_data_structure m (mod_index C e i) ξ (η i) (f i) ∨ (∃ A ≠ 0, main_construction_polynomial_degree_height_tower n y A ∧ eval (fun l => f i (some l) / f i none) A = 0) ∨ (∃ o, polynomially_bounded_transcendence_valuation_bounds n y (η i) m (f i o)) ∨ ∃ j ≤ n, j ≠ i ∧
    (∃ a : Fin n → ℂ, (∀ l, polynomial_data_structure n y (a l)) ∧ ∀ o, scaled_val_at_bound n (Sum.elim a (η i)) (η j o) ∧ scaled_val_at_bound n (Sum.elim a (η j)) (η i o)) ∧ (η i = η j ∨ ∃ P, main_construction_polynomial_degree_height_tower n y P ∧ eval (η i) P = 0 ∧ eval (η j) P ≠ 0)
end feasible_set_def
def forall_period_triples (P : ℕ → ℕ → ∀ (k L W : Type) [Field k] [Field L] [Field W] [Algebra k L] [Algebra k W] {N : ℕ}, (Fin N → L) → Prop) : Prop := prime_ideal_containment_set fun σ C => σ ≤ C ∧ for_alg_closed_char_zero fun k _ =>
  ∀ (L W : Type) [Field L] [Field W] [Algebra k L] [Algebra k W], ∀ N ≤ σ, ∀ (X : Set (Fin N → k)) (ξ : Fin N → L), derivation_approximation_framework.field_data.main_sieve_estimate σ X → (∀ P, aeval ξ P = 0 ↔ ∀ x ∈ X, eval x P = 0) →
    adjoin k (range ξ) = ⊤ → bounded_by_iterate_transcendence_lift_instances σ k W → Nonempty (W →ₐ[k] L) → P σ C k L W ξ
def bounded_degree_representation_transcendence_main_conjectures : Prop := forall_period_triples fun _ C k L W _ _ _ _ _ {N} ξ => ∃ w : Fin C → W, adjoin k (range w) = ⊤ ∧ ∀ j : W →ₐ[k] L, ∃ (a : Fin C → MvPolynomial (Fin N) k) (b : MvPolynomial (Fin N) k),
  (∀ i, (a i).totalDegree ≤ C) ∧ b.totalDegree ≤ C ∧ ∀ i, j (w i) = aeval ξ (a i) / aeval ξ b
def nontrivial_extension_property : Prop := forall_period_triples fun σ C k L W _ _ _ _ _ _ ξ => (⊤ : IntermediateField k W) ≠ ⊥ → ∃ r ≤ σ, ∃ m ≤ σ, ∃ (η : Fin C ⊕ Fin r → W) (f : _), ∀ j : W →ₐ[k] L, ∃ κ : Fin C → k, transcendence_basis_witness m κ ξ j η f
def universal_predicate (P : ℕ → (ℕ → Prop) → Prop) : Prop := ∀ m C N s r e (ξ : Fin N → ℂ) (η : ℕ → Fin s ⊕ Fin r → ℂ) f, P (m + C + N + s + r) fun n => bad_index_condition n m C e ξ η f
def existence_of_bad_index : Prop := universal_predicate fun _ O => ∃ n, O n
def bounded_bad_index : Prop := prime_ideal_containment_set fun σ c => universal_predicate fun s O => s ≤ σ → ∃ n ≤ c, O n
def existence_implies_bounded : Prop := existence_of_bad_index → bounded_bad_index
def intermediate_field_coincidence (h : ∀ (L : Type) [Field L], Prop) : Prop := prime_ideal_containment_set fun σ c => for_alg_closed_char_zero fun k _ => ∀ (L : Type) [Field L] [Algebra k L] m C N s r (ξ : Fin N → L) (W : Fin (c + 1) → IntermediateField k L)
  (κ : Fin (c + 1) → Fin C → k) (η : ∀ i, Fin s ⊕ Fin r → W i) (f : ∀ i, Option (Fin r) → W i), h L → m + C + N + s + r ≤ σ → (∀ i, transcendence_basis_witness m (κ i) ξ (W i).val (η i) (f i)) →
    ∃ i j, i ≠ j ∧ W i = W j ∧ ((∀ o, (η i o : L) = η j o) ∨ witt_ideal k (η i) ≠ witt_ideal k (η j))
def bounded_to_complex_coincidence : Prop := bounded_bad_index → intermediate_field_coincidence fun L _ => Nonempty (L →+* ℂ)
def complex_to_unconditional_coincidence : Prop := (intermediate_field_coincidence fun L _ => Nonempty (L →+* ℂ)) → intermediate_field_coincidence fun _ _ => True
def main_conclusion_chain_transcendence_main_conjectures : Prop := nontrivial_extension_property → (intermediate_field_coincidence fun _ _ => True) → bounded_intermediate_subfields ∧ rational_point_structure
theorem main_conjunction_cross_ratio (fourier_transform_sum_a_identity : nontrivial_extension_property) (c : existence_of_bad_index) (s : existence_implies_bounded) (n : bounded_to_complex_coincidence) (d : complex_to_unconditional_coincidence) (t : main_conclusion_chain_transcendence_main_conjectures) : bounded_intermediate_subfields ∧ rational_point_structure := t fourier_transform_sum_a_identity (d (n (s c)))
end transcendence_main_conjectures
