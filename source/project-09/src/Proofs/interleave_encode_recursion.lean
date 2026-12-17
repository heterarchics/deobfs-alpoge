import Proofs.clause_reindex_encoding

noncomputable section

namespace bounded_height_framework.computable_polynomial_axioms_and_schanuel

open MvPolynomial V.extended_scheme_height_properties Encodable implication_to

namespace computable_arithmetic_operations

variable {α β : Type} [Primcodable α] [Primcodable β]

theorem interleave_zero_eq_x0 (x y : ℕ → ℂ) : matrix_patch x y 0 = x 0 := interleave_even_index_computable_relations_and_chain_vanishing x y 0

theorem interleave_three_eq_y1 (x y : ℕ → ℂ) : matrix_patch x y 3 = y 1 := interleave_odd_index_computable_relations_and_chain_vanishing x y 1

theorem encode_true_eq_one : encode true = 1 := rfl

theorem encode_false_eq_zero : encode false = 0 := rfl

theorem encode_nat_eq_id (n : ℕ) : encode n = n := rfl

theorem congr_number_field_bounds_and_homogeneous_components_3 {φ ψ : α → (ℕ → ℂ) → ℂ} (hφ : binary_tree φ) (h : ∀ a x, φ a x = ψ a x) : binary_tree ψ :=
  congr_number_field_bounds_and_homogeneous_components_2 hφ fun a x => by rw [h]

theorem encode_pair_existence_iff {A B : ℂ} {G : ℂ → ℂ → Prop} :
    (∃ y : ℕ → ℂ, (∀ b ∈ [true, false], y (encode b) = bif b then A else B) ∧ G (y 1) (y 0)) ↔ G A B := by
  constructor
  · rintro ⟨y, hy, hg⟩
    have h1 : y 1 = A := hy true (by simp)
    have h0 : y 0 = B := hy false (by simp)
    rwa [h1, h0] at hg
  · intro h
    refine ⟨fun k => if k = 1 then A else B, fun b _ => ?_, by simpa using h⟩
    cases b <;> rfl

theorem singleton_sequence_iff {A : ℂ} {G : ℂ → Prop} :
    (∃ y : ℕ → ℂ, (∀ b ∈ [()], y (encode b) = A) ∧ G (y 0)) ↔ G A :=
  ⟨fun ⟨y, hy, hg⟩ => by rwa [show y 0 = A from hy () (List.mem_singleton_self _)] at hg,
    fun h => ⟨fun _ => A, fun _ _ => rfl, h⟩⟩

variable (D : arithmetically_definable_relation_axioms)
include D

theorem computable_reindex {φ : β → (ℕ → ℂ) → ℂ} {f : α → β} {v : α × ℕ → ℕ} (hφ : binary_tree φ) (hf : Computable f)
    (boolean_component_weight : Computable v) : binary_tree fun a x => φ (f a) fun i => x (v (a, i)) := by
  have hv' : Computable fun q : α × ℕ => if q.2 = 0 then 0 else v (q.1, q.2 - 1) + 1 :=
    number_field_discriminant_height_bounds.computable_function_closure_3.pred_ite (number_field_discriminant_height_bounds.computable_function_closure_3.computable_pred_eq_computable_function_closure_5 Computable.snd (Computable.const 0)) (Computable.const 0) (by fun_prop)
  exact congr_number_field_bounds_and_homogeneous_components_2 (D.comp hφ hf hv') fun a x => by simp

theorem computable_shift {φ : β → (ℕ → ℂ) → ℂ} (hφ : binary_tree φ) : binary_tree fun b x => φ b fun i => x (i + 1) :=
  computable_reindex D (f := id) (v := fun q : β × ℕ => q.2 + 1) hφ Computable.id (by fun_prop)

theorem computable_pair_unit_fst {φ : α → (ℕ → ℂ) → ℂ} (hφ : binary_tree φ) : binary_tree fun (p : α × Unit) x => φ p.1 x :=
  computable_reindex D (f := Prod.fst) (v := Prod.snd) hφ Computable.fst Computable.snd

theorem computable_if_pred {φ ψ : α → (ℕ → ℂ) → ℂ} {b : α → Prop} [DecidablePred b] (hb : ComputablePred b)
    (hφ : binary_tree φ) (hψ : binary_tree ψ) : binary_tree fun a x => if b a then φ a x else ψ a x := by
  refine congr_number_field_bounds_and_homogeneous_components_2 (D.or (D.and (D.pure hb) hφ) (D.and (D.pure hb.not) hψ)) fun a x => ?_
  by_cases h : b a <;> simp [h]

theorem computable_bool_branch {φ ψ : α → (ℕ → ℂ) → ℂ} (hφ : binary_tree φ) (hψ : binary_tree ψ) :
    binary_tree fun (p : α × Bool) x => bif p.2 then φ p.1 x else ψ p.1 x := by
  refine congr_number_field_bounds_and_homogeneous_components_3 (computable_if_pred D (b := fun p : α × Bool => p.2 = true)
    (number_field_discriminant_height_bounds.computable_function_closure_3.computable_pred_eq_computable_function_closure_5 Computable.snd (Computable.const true))
    (computable_reindex D (f := (Prod.fst : α × Bool → α)) (v := Prod.snd) hφ Computable.fst Computable.snd)
    (computable_reindex D (f := (Prod.fst : α × Bool → α)) (v := Prod.snd) hψ Computable.fst Computable.snd)) fun p x => ?_
  obtain ⟨a, _ | _⟩ := p <;> rfl

theorem combined_construction {φ : α × β → (ℕ → ℂ) → ℂ} {l : α → List β} {Q : α → (ℕ → ℂ) → Prop} (hφ : binary_tree φ)
    (hl : Computable l) (hQ : arithmetically_definable_computable_polynomial_axioms_and_schanuel Q) :
    arithmetically_definable_computable_polynomial_axioms_and_schanuel fun a x => ∃ y : ℕ → ℂ, (∀ b ∈ l a, y (encode b) = φ (a, b) x) ∧ Q a (matrix_patch x y) := by
  have boolean_component_weight : Computable fun q : (α × β) × ℕ => if q.2 = 0 then 2 * encode q.1.2 + 1 else 2 * (q.2 - 1) :=
    number_field_discriminant_height_bounds.computable_function_closure_3.pred_ite (number_field_discriminant_height_bounds.computable_function_closure_3.computable_pred_eq_computable_function_closure_5 Computable.snd (Computable.const 0)) (by fun_prop) (by fun_prop)
  have h1 : arithmetically_definable_computable_polynomial_axioms_and_schanuel fun (p : α × β) z => z (2 * encode p.2 + 1) = φ p fun j => z (2 * j) :=
    congr_number_field_bounds_and_homogeneous_components_2 (D.comp (f := id) hφ Computable.id boolean_component_weight) fun p z => by simp
  have h2 : arithmetically_definable_computable_polynomial_axioms_and_schanuel fun a z => (∀ b ∈ l a, z (2 * encode b + 1) = φ (a, b) fun j => z (2 * j)) ∧ Q a z :=
    D.and (D.all h1 hl) hQ
  refine D.ex (R := fun a x y => (∀ b ∈ l a, y (encode b) = φ (a, b) x) ∧ Q a (matrix_patch x y))
    (congr_number_field_bounds_and_homogeneous_components_2 h2 fun a z => ?_)
  rw [interleave_deinterleave_inv]

theorem computable_recursion_from_list {φ : α × β → (ℕ → ℂ) → ℂ} {l : α → List β} {Q : α → (ℕ → ℂ) → Prop}
    {ψ : α → (ℕ → ℂ) → ℂ} (hφ : binary_tree φ) (hl : Computable l) (hQ : arithmetically_definable_computable_polynomial_axioms_and_schanuel Q)
    (h : ∀ a x, x 0 = ψ a (fun i => x (i + 1)) ↔
      ∃ y : ℕ → ℂ, (∀ b ∈ l a, y (encode b) = φ (a, b) fun i => x (i + 1)) ∧ Q a (matrix_patch x y)) : binary_tree ψ :=
  congr_number_field_bounds_and_homogeneous_components_2 (combined_construction D (computable_shift D hφ) hl hQ) fun a x => (h a x).symm

theorem computable_eq_zero_of_computable_valued {P : α → signed_nat_list} (hP : Computable P) : arithmetically_definable_computable_polynomial_axioms_and_schanuel fun a z => (P a).val z = 0 :=
  congr_number_field_bounds_and_homogeneous_components_2 (D.zero (p := fun a => (P a).val X) ⟨P, hP, fun _ => rfl⟩).1 fun a z => by rw [aeval_X_eq_val]

theorem semi_computable_mv_poly_root (orbit_separation : eval_ring_homomorphism_properties) (P : MvPolynomial ℕ ℤ) : arithmetically_definable_computable_polynomial_axioms_and_schanuel fun (_ : α) z => aeval z P = 0 := by
  obtain ⟨r, hr, -⟩ := (orbit_separation [] []).2.2.2.2.2.2 P
  exact (D.zero (p := fun _ => P) ⟨fun _ => r, Computable.const r, fun _ => hr⟩).1

theorem semi_computable_mv_poly_nonroot (orbit_separation : eval_ring_homomorphism_properties) (P : MvPolynomial ℕ ℤ) :
    arithmetically_definable_computable_polynomial_axioms_and_schanuel fun (_ : α) z => ¬ aeval z P = 0 := by
  obtain ⟨r, hr, -⟩ := (orbit_separation [] []).2.2.2.2.2.2 P
  exact (D.zero (p := fun _ => P) ⟨fun _ => r, Computable.const r, fun _ => hr⟩).2

end computable_arithmetic_operations

end bounded_height_framework.computable_polynomial_axioms_and_schanuel
