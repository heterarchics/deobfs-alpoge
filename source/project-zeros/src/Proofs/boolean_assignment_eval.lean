module
public import Proofs.local_consistency_domain

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.bounded_approximation_arrays.group_permutation_cost_bounds
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode binary_inverse_left encoding_bounded_by_power encoding_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

abbrev weight_support_and_adic_conditions := Bool ⊕ Unit → F

private def fin_three_equiv_sum : F × F × F ≃ weight_support_and_adic_conditions where
  toFun x := Sum.elim (fun c => cond c x.2.1 x.1) fun _ => x.2.2
  invFun b := (b (.inl false), b (.inl true), b (.inr ()))
  left_inv _ := rfl
  right_inv b := by
    funext c
    rcases c with (_ | _) | _ <;> rfl

def sign_to_pair (b : weight_support_and_adic_conditions) : Bool ⊕ Bool :=
  if b (.inl false) = 1 then .inr false else if b (.inl true) = 1 then .inr true else .inl (b (.inr ()) = 1)
def valid (b : weight_support_and_adic_conditions) : Prop :=
  (b (.inl false) = 1 → b (.inl true) = 0 ∧ b (.inr ()) = 0) ∧ (b (.inl true) = 1 → b (.inr ()) = 0)
def active_validity_condition (act : Prop) (b : weight_support_and_adic_conditions) : Prop := (act → valid b) ∧ (¬ act → b = 0)

lemma fin_two_sum_decomposition_group_permutation_cost_bounds_3 {K : Type} [AddCommMonoid K] (f : F → K) : ∑ t, f t = f 0 + f 1 := by
  exact Fin.sum_univ_two f
lemma fin_three_sum_reindex {K : Type} [AddCommMonoid K] (f : weight_support_and_adic_conditions → K) :
    ∑ b, f b = ∑ u : F, ∑ v : F, ∑ w : F, f (Sum.elim (fun c => cond c v u) fun _ => w) := by
  rw [← (fin_three_equiv_sum.sum_comp f)]
  simp only [Fintype.sum_prod_type]
  rfl

variable (ψ : Bool ⊕ Bool → valuation_and_derivative_properties) (act : Prop)
def eval_option_sum (s : optional_bool) : valuation_and_derivative_properties :=
  if act then s.elim (ψ (.inl false) + ψ (.inl true)) fun b => ψ (.inr b) else of_submodule (s = none)
def weighted_assignment_eval (b : weight_support_and_adic_conditions) : valuation_and_derivative_properties := of_submodule (active_validity_condition act b) * if act then ψ (sign_to_pair b) else 1

variable {ψ act}
lemma mellin_act_transfer {D i : ℕ} {p : parameter_tuple_circuit_complexity_encoding} {I : Prop}
    (h : smoothness_data_structure D i p I fun s => s.elim (ψ (.inl false) + ψ (.inl true)) fun b => ψ (.inr b)) :
    smoothness_data_structure D i p (act → I) (eval_option_sum ψ act) := by
  by_cases ha : act
  · have e : (act → I) = I := propext ⟨fun f => f ha, fun x _ => x⟩
    have g : eval_option_sum ψ act = fun s => s.elim (ψ (.inl false) + ψ (.inl true)) fun b => ψ (.inr b) := by
      funext s; simp [eval_option_sum, ha]
    rw [e, g]; exact h
  · have e : (act → I) = True := propext ⟨fun _ => trivial, fun _ x => absurd x ha⟩
    have g : eval_option_sum ψ act = fun s => of_submodule (s = none) := by
      funext s; simp [eval_option_sum, ha]
    rw [e, g]; exact smoothness_data_structure.entropy_weight p

lemma mellin_act_expansion (s : optional_bool) :
    eval_option_sum ψ act s = ∑ b : weight_support_and_adic_conditions, of_submodule (∀ c, b (.inl c) = of_submodule (s = some c)) * weighted_assignment_eval ψ act b := by
  rw [fin_three_sum_reindex]
  by_cases ha : act <;> rcases s with _ | _ | _ <;>
    simp [fin_two_sum_decomposition_group_permutation_cost_bounds_3, eval_option_sum, weighted_assignment_eval, active_validity_condition, valid, sign_to_pair, of_submodule, ha, Bool.forall_bool, funext_iff, Sum.forall]

lemma mellin_act_vanishing {b : weight_support_and_adic_conditions} (h0 : b (.inl false) = 1) (h1 : b (.inl true) = 1) : weighted_assignment_eval ψ act b = 0 := by
  have hn : ¬ active_validity_condition act b := by
    rintro ⟨boolean_component_weight, hz⟩
    by_cases ha : act
    · have h' := ((boolean_component_weight ha).1 h0).1
      rw [h1] at h' 
      exact one_ne_zero h'
    · have h' := congrFun (hz ha) (.inl false)
      rw [h0] at h'
      exact one_ne_zero h'
  simp [weighted_assignment_eval, negative_eq_zero hn]

lemma right_component_nonvanishing {b : weight_support_and_adic_conditions} (h : (sign_to_pair b).isRight) : b (.inl false) = 1 ∨ b (.inl true) = 1 := by
  unfold sign_to_pair at h
  split_ifs at h with h1 h2 <;> simp_all

end
end entropy_decomposition_determinant.circuit_complexity_encoding.bounded_approximation_arrays.group_permutation_cost_bounds
