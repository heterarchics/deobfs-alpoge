module

public import Proofs.local_consistency_domain

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.bounded_approximation_arrays.complex_structure_derivation_valuation_complex
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode encode_decode_roundtrip_combinatorics encode_lt_two_pow encode_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

abbrev bounded_height_hom_structure := Bool ⊕ Unit → F

def sign_to_pair (b : bounded_height_hom_structure) : Bool ⊕ Bool :=
  if b (.inl false) = 1 then .inr false else if b (.inl true) = 1 then .inr true else .inl (b (.inr ()) = 1)
def valid (b : bounded_height_hom_structure) : Prop :=
  (b (.inl false) = 1 → b (.inl true) = 0 ∧ b (.inr ()) = 0) ∧ (b (.inl true) = 1 → b (.inr ()) = 0)
def active_validity_condition (act : Prop) (b : bounded_height_hom_structure) : Prop := (act → valid b) ∧ (¬ act → b = 0)

lemma fin_two_sum_decomposition_group_permutation_cost_bounds_2 {K : Type} [AddCommMonoid K] (f : F → K) : ∑ t, f t = f 0 + f 1 := Fin.sum_univ_two f
lemma triple_sum_expansion {K : Type} [AddCommMonoid K] (f : bounded_height_hom_structure → K) :
    ∑ b, f b = ∑ u : F, ∑ v : F, ∑ w : F, f (Sum.elim (fun c => cond c v u) fun _ => w) := by
  simp only [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv ⟨fun b => (b (.inl false), b (.inl true), b (.inr ())),
    fun p => Sum.elim (fun c => cond c p.2.1 p.1) fun _ => p.2.2, fun b => by ext ((_ | _) | _) <;> rfl,
    fun _ => rfl⟩ _ _ fun b => by congr 1; ext ((_ | _) | _) <;> rfl

variable (ψ : Bool ⊕ Bool → main_structure_valuation_derivation_bounds_2) (act : Prop)
def eval_option_sum (s : optional_bool) : main_structure_valuation_derivation_bounds_2 :=
  if act then s.elim (ψ (.inl false) + ψ (.inl true)) fun b => ψ (.inr b) else ite_one_zero (s = none)
def weighted_assignment_eval (b : bounded_height_hom_structure) : main_structure_valuation_derivation_bounds_2 := ite_one_zero (active_validity_condition act b) * if act then ψ (sign_to_pair b) else 1

variable {ψ act}
lemma conditional_independence_transfer {D i : ℕ} {p : parameter_tuple_circuit_complexity_encoding} {I : Prop}
    (h : derivation_on_polynomial_ring D i p I fun s => s.elim (ψ (.inl false) + ψ (.inl true)) fun b => ψ (.inr b)) :
    derivation_on_polynomial_ring D i p (act → I) (eval_option_sum ψ act) := by
  unfold eval_option_sum
  by_cases ha : act
  · simpa only [ha, ite_true, forall_true_left] using h
  · simpa only [ha, ite_false, false_imp_iff] using derivation_on_polynomial_ring.entropy_weight p

lemma eval_as_sum_over_assignments (s : optional_bool) :
    eval_option_sum ψ act s = ∑ b : bounded_height_hom_structure, ite_one_zero (∀ c, b (.inl c) = ite_one_zero (s = some c)) * weighted_assignment_eval ψ act b := by
  rw [triple_sum_expansion]
  by_cases ha : act <;> rcases s with _ | _ | _ <;>
    simp [fin_two_sum_decomposition_group_permutation_cost_bounds_2, eval_option_sum, weighted_assignment_eval, active_validity_condition, valid, sign_to_pair, ha, funext_iff]

lemma both_true_gives_zero {b : bounded_height_hom_structure} (h0 : b (.inl false) = 1) (h1 : b (.inl true) = 1) : weighted_assignment_eval ψ act b = 0 := by
  have : ¬ active_validity_condition act b := fun h => by
    by_cases ha : act
    · simpa [h1] using ((h.1 ha).1 h0).1
    · simp [h.2 ha] at h0
  simp [weighted_assignment_eval, this]

lemma right_projection_implies_true {b : bounded_height_hom_structure} (h : (sign_to_pair b).isRight) : b (.inl false) = 1 ∨ b (.inl true) = 1 := by
  unfold sign_to_pair at h; split_ifs at h <;> simp_all

end
end entropy_decomposition_determinant.circuit_complexity_encoding.bounded_approximation_arrays.complex_structure_derivation_valuation_complex
