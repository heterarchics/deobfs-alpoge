module

public import Proofs.power_bound_arithmetic_lemmas

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord approx_norm inv_fun_decode binary_inverse_left encoding_bounded_by_power encoding_injective_combinatorics encode_eq_sum)
open Fintype (card)
noncomputable section
attribute [local instance] Val.multiplicative_map_preserves_nilpotent
variable {ι : Type} {l bound_composed : ℕ}

lemma shift_composition_circuit_complexity_encoding (sh : Fin l → ι) (u : bool_vec l → ι) :
    bracket_structure (1000 * (2 ^ l + 2 ^ l) * (l + 1 + 1) * (l + 1 + 1) ^ 2)
      fun x p => x (u (p + fun i => x (sh i))) := by
  unfold bracket_structure
  refine (function_composition_bound (ι := ι ⊕ bool_vec l) (J := bool_vec l) (K1 := Fin l) (K2 := Unit) (σ := l + 1)
    (a := fun x j k => j k + x (.inl (sh k))) (o := fun x j _ => x (.inr j))
    (g := fun x v _ => x (.inl (u v))) (by simp [pow_succ, mul_two])
    (fun j k => (depends_on_single_coord.projection_2 _).map (j k + ·)) (fun _ _ => depends_on_single_coord.projection_2 _) (fun _ _ => depends_on_single_coord.projection_2 _)).mono
    (by simp) fun x => prop_to_field_indicator_iff ?_
  (simp only [funext_iff, forall_const]) <;> exact Iff.rfl

lemma constant_function_circuit_complexity_encoding (perm_cond_hyp : Fin bound_composed → ι) (c : Fin bound_composed → F) :
    bracket_structure (5 * bound_composed + 1) fun x (_ : Unit) => lift_equiv ((fun i => x (perm_cond_hyp i)) = c) := by
  unfold bracket_structure
  have h2 : ∀ a b : F, a + b = 0 ↔ a = b := by decide
  refine (h_sum_indicator_eq.vector_comparison_complexity bound_composed (ι := ι ⊕ Unit) (a := fun x i => x (.inl (perm_cond_hyp i)) + c i)
    (b := fun _ _ => 0) (fun i => (depends_on_single_coord.projection_2 _).map (· + c i)) (fun _ => depends_on_single_coord.const 0) (depends_on_single_coord.const 1)
    (depends_on_single_coord.projection_2 (.inr ()))).mono
    le_rfl fun x => prop_to_field_indicator_iff ?_
  beta_reduce
  rw [funext_iff, Unique.forall_iff, eq_ite_iff_eq_one_iff, encoding_injective_combinatorics.eq_iff]
  simp [encode_eq_sum, funext_iff, h2]

end
end entropy_decomposition_determinant.circuit_complexity_encoding
