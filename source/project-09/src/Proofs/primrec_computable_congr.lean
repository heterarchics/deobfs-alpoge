import Proofs.schanuel_height_framework

noncomputable section

namespace bounded_height_framework.computable_polynomial_axioms_and_schanuel.implication_chain_to_conjunction

open V.extended_scheme_height_properties

variable {α β : Type} [Primcodable α] [Primcodable β]

theorem congr_number_field_bounds_and_homogeneous_components_2 {R S : α → (ℕ → ℂ) → Prop} (h : arithmetically_definable_computable_polynomial_axioms_and_schanuel R) (e : ∀ a x, R a x ↔ S a x) :
    arithmetically_definable_computable_polynomial_axioms_and_schanuel S := by
  obtain ⟨E, hE, hR⟩ := h
  exact ⟨E, hE, fun a x => (e a x).symm.trans (hR a x)⟩

theorem congr_primitive_recursive_state_operations {R S : α → (ℕ → ℂ) → Prop} (h : bi_arithmetically_definable R) (e : ∀ a x, R a x ↔ S a x) :
    bi_arithmetically_definable S :=
  ⟨congr_number_field_bounds_and_homogeneous_components_2 h.1 e, congr_number_field_bounds_and_homogeneous_components_2 h.2 fun a x => not_congr (e a x)⟩

theorem congr_number_field_bounds_and_homogeneous_components_3 {φ ψ : α → (ℕ → ℂ) → ℂ} (h : binary_tree φ) (e : ∀ a x, φ a x = ψ a x) : binary_tree ψ := by
  have : φ = ψ := funext fun a => funext fun x => e a x
  exact this ▸ h

theorem primrec_pred_implies_computable_pred {P : α → Prop} (h : PrimrecPred P) : ComputablePred P := by
  obtain ⟨i, h⟩ := h
  exact ⟨i, h.to_comp⟩

theorem primrec_pred (dl : arithmetically_definable_relation_axioms) {P : α → Prop} (h : PrimrecPred P) :
    bi_arithmetically_definable fun a (_ : ℕ → ℂ) => P a :=
  ⟨dl.pure (primrec_pred_implies_computable_pred h), dl.pure (primrec_pred_implies_computable_pred h.not)⟩

theorem primrec_comp_preserves (drop_prefix_x : recursion_scheme_axioms) {φ : β → (ℕ → ℂ) → ℂ} {f : α → β} (h : binary_tree φ) (hf : Primrec f) :
    binary_tree fun a x => φ (f a) x :=
  drop_prefix_x.comp h hf.to_comp Computable.snd

theorem primrec_nat_cast_is (drop_prefix_x : recursion_scheme_axioms) {n : α → ℕ} (hn : Primrec n) : binary_tree fun a (_ : ℕ → ℂ) => (n a : ℂ) := by
  have := drop_prefix_x.sum (φ := fun (_ : α × ℕ) (_ : ℕ → ℂ) => ((1 : ℤ) : ℂ)) (drop_prefix_x.int (Computable.const 1))
    (Primrec.list_range.comp hn).to_comp
  exact congr_number_field_bounds_and_homogeneous_components_3 this fun a x => by simp

theorem primrec_list_nth_is (drop_prefix_x : recursion_scheme_axioms) {T : α → List ℕ} (hT : Primrec T) :
    binary_tree fun (p : α × ℕ) x => indicator_fin2 (T p.1) x p.2 :=
  drop_prefix_x.pick hT.to_comp (drop_prefix_x.var Computable.snd)

theorem primrec_iterated_composition (cl : computable_polynomial_axioms) (drop_prefix_x : recursion_scheme_axioms) {Q : α → signed_nat_list} (hQ : Primrec Q)
    {φ : α → (ℕ → ℂ) → ℂ} {ψ : α × ℕ → (ℕ → ℂ) → ℂ} (hφ : binary_tree φ) (hψ : binary_tree ψ) :
    bi_arithmetically_definable fun a x => alg_hom_smoothness (Q a) (φ a x) fun i => ψ (a, i) x := by
  have hc := drop_prefix_x.cons hφ hψ
  have h1 := drop_prefix_x.eq (drop_prefix_x.val hQ.to_comp hc) (drop_prefix_x.int (Computable.const 0))
  have h2 := drop_prefix_x.not (drop_prefix_x.eq (drop_prefix_x.val (cl.deriv.comp (Computable.const 0) hQ.to_comp) hc)
    (drop_prefix_x.int (Computable.const 0)))
  exact congr_primitive_recursive_state_operations (drop_prefix_x.and h1 h2) fun a x => by simp [alg_hom_smoothness]

end bounded_height_framework.computable_polynomial_axioms_and_schanuel.implication_chain_to_conjunction
