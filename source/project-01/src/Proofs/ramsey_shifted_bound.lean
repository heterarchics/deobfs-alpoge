module

public import Proofs.power_bound_arithmetic_lemmas

@[expose] public section

namespace entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode encode_decode_roundtrip_combinatorics encode_lt_two_pow encode_injective_combinatorics encode_eq_sum)
open Fintype (card)
noncomputable section
attribute [local instance] Val.nil_list
variable {ι : Type} {l index_degree : ℕ}

lemma ramsey_bound_with_shift (sh : Fin l → ι) (u : bool_vec l → ι) :
    expressible_with_equality_constraint (1000 * (2 ^ l + 2 ^ l) * (l + 1 + 1) * (l + 1 + 1) ^ 2) fun x p => x (u (p + fun i => x (sh i))) := by
  have lookup_at_index := encode_function_composition_constraint (ι := ι ⊕ bool_vec l) (σ := l + 1) (J := bool_vec l) (K1 := Fin l) (K2 := Unit)
    (by simp [pow_succ]; omega) (fun p i => (depends_on_single_coord.G_base_variable (Sum.inl (sh i))).map (p i + ·))
    (fun p _ => depends_on_single_coord.G_base_variable (.inr p)) fun p _ => depends_on_single_coord.G_base_variable (.inl (u p))
  refine lookup_at_index.mono (by simp) fun x => prop_to_field_indicator_iff ?_
  simp only [funext_iff, forall_const]
  rfl

lemma ramsey_bound_equality_check (perm_cond_hyp : Fin index_degree → ι) (c : Fin index_degree → F) :
    expressible_with_equality_constraint (5 * index_degree + 1) fun x (_ : Unit) => is_unit_of_is_unit_submodule ((fun i => x (perm_cond_hyp i)) = c) := by
  have cmp := decomposition_data_ball_containment_transcendence.h_sum_indicator_eq.lexicographic_order_comparison index_degree (ι := ι ⊕ Unit) (a := fun x i => x (.inl (perm_cond_hyp i)) - c i) (b := fun _ => 0)
    (fun i => (depends_on_single_coord.G_base_variable (Sum.inl (perm_cond_hyp i))).map (· - c i)) (fun _ => depends_on_single_coord.const _) (depends_on_single_coord.const 1) (depends_on_single_coord.G_base_variable (.inr ()))
  refine measurable_congr_circuit_complexity_encoding cmp fun x => prop_to_field_indicator_iff ?_
  have zero : fin_function_fin_equiv_combinatorics (0 : Fin index_degree → F) = 0 := by simp [encode_eq_sum]
  have gate : fin_function_fin_equiv_combinatorics (fun i => x (.inl (perm_cond_hyp i)) - c i) = fin_function_fin_equiv_combinatorics (0 : Fin index_degree → F) ↔ (fun i => x (.inl (perm_cond_hyp i))) = c := by
    simp only [encode_injective_combinatorics.eq_iff, funext_iff, Pi.zero_apply, sub_eq_zero]
  rw [gate, zero]
  simp [funext_iff, eq_one_iff_prop, Unique.forall_iff]

end
end entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence
