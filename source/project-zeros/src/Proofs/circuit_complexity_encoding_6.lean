module

public import Proofs.power_bound_arithmetic_lemmas

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode binary_inverse_left encoding_bounded_by_power encoding_injective_combinatorics encode_eq_sum)
open Fintype (card)
noncomputable section
attribute [local instance] Val.sub_base_case
variable {ι : Type} {l index_degree : ℕ}

lemma shift_composition_circuit_complexity_encoding (sh : Fin l → ι) (u : bool_vec l → ι) :
    expressible_with_equality_constraint (1000 * (2 ^ l + 2 ^ l) * (l + 1 + 1) * (l + 1 + 1) ^ 2)
      fun x p => x (u (p + fun i => x (sh i))) := by
  unfold expressible_with_equality_constraint
  refine (function_composition_bound (ι := ι ⊕ bool_vec l) (J := bool_vec l) (K1 := Fin l) (K2 := Unit) (σ := l + 1)
    (a := fun x j k => j k + x (.inl (sh k))) (o := fun x j _ => x (.inr j))
    (g := fun x v _ => x (.inl (u v))) (by simp [pow_succ, mul_two])
    (fun j k => (depends_on_single_coord.block_to_move _).map (j k + ·)) (fun _ _ => depends_on_single_coord.block_to_move _) (fun _ _ => depends_on_single_coord.block_to_move _)).mono
    (by simp) fun x => prop_to_field_indicator_iff ?_
  (simp only [funext_iff, forall_const]) <;> exact Iff.rfl

lemma constant_function_circuit_complexity_encoding (perm_cond_hyp : Fin index_degree → ι) (c : Fin index_degree → F) :
    expressible_with_equality_constraint (5 * index_degree + 1) fun x (_ : Unit) => of_submodule ((fun i => x (perm_cond_hyp i)) = c) := by
  unfold expressible_with_equality_constraint
  have h2 : ∀ a b : F, a + b = 0 ↔ a = b := by decide
  refine (h_sum_indicator_eq.vector_comparison_complexity index_degree (ι := ι ⊕ Unit) (a := fun x i => x (.inl (perm_cond_hyp i)) + c i)
    (b := fun _ _ => 0) (fun i => (depends_on_single_coord.block_to_move _).map (· + c i)) (fun _ => depends_on_single_coord.const 0) (depends_on_single_coord.const 1)
    (depends_on_single_coord.block_to_move (.inr ()))).mono
    le_rfl fun x => prop_to_field_indicator_iff ?_
  beta_reduce
  rw [funext_iff, Unique.forall_iff, eq_ite_iff_eq_one_iff, encoding_injective_combinatorics.eq_iff]
  simp [encode_eq_sum, funext_iff, h2]

end
end entropy_decomposition_determinant.circuit_complexity_encoding
