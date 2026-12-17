module

public import Proofs.circuit_complexity_encoding_3

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord approx_norm inv_fun_decode binary_inverse_left encoding_bounded_by_power encoding_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace complex_structure_circuit_complexity_encoding
variable (𝓛 : complex_structure_circuit_complexity_encoding)

def error_bound_for_injective_evaluation (A B : 𝓛.pure_shimura_bounds_composite_structure) (t : Fin (𝓛.H + 2)) : 𝓛.pure_shimura_bounds_composite_structure :=
  fun g p => if p.1.1.val < t.val then B g p else A g p

lemma second_component_agreement_iff_pointwise (c : Fin (𝓛.H + 1)) (s s' : 𝓛.pure_shimura_bounds_composite_structure) :
    (𝓛.succ_above_equiv c s).2 = (𝓛.succ_above_equiv c s').2 ↔ ∀ g p, p.1.1 ≠ c → s g p = s' g p := by
  simp only [succ_above_equiv, Equiv.coe_fn_mk]
  constructor
  · rintro h g ⟨⟨d, q⟩, j⟩ hd
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hd
    exact congrFun (congrFun h g) (k, q, j)
  · intro h
    funext g ⟨k, q, j⟩
    exact h g _ (Fin.succAbove_ne c k)

lemma step_function_characterization_recursive_index_decomposition (A B : 𝓛.pure_shimura_bounds_composite_structure) (sg : Fin (𝓛.H + 2) → 𝓛.pure_shimura_bounds_composite_structure) :
    ((sg 0 = A ∧ sg (.last _) = B) ∧
      ∀ c : Fin (𝓛.H + 1), (𝓛.succ_above_equiv c (sg c.castSucc)).2 = (𝓛.succ_above_equiv c (sg c.succ)).2) ↔
    sg = 𝓛.error_bound_for_injective_evaluation A B := by
  constructor
  · rintro ⟨⟨h0, hl⟩, hf⟩
    have hf' := fun c => (𝓛.second_component_agreement_iff_pointwise c _ _).1 (hf c)
    funext t g p
    have hA : ∀ t : Fin (𝓛.H + 2), t.val ≤ p.1.1.val → sg t g p = A g p := by
      intro t
      induction t using Fin.induction with
      | zero => intro _; rw [h0]
      | succ c ih =>
        intro ht
        have hc : p.1.1 ≠ c := by intro e; rw [e] at ht; simp at ht
        rw [← hf' c g p hc]; exact ih (by simp at ht ⊢; omega)
    have hB : ∀ t : Fin (𝓛.H + 2), p.1.1.val < t.val → sg t g p = B g p := by
      intro t
      induction t using Fin.reverseInduction with
      | last => intro _; rw [hl]
      | cast c ih =>
        intro ht
        have hc : p.1.1 ≠ c := by intro e; rw [e] at ht; simp at ht
        rw [hf' c g p hc]; exact ih (by simp at ht ⊢; omega)
    simp only [error_bound_for_injective_evaluation]
    split_ifs with ht
    exacts [hB t ht, hA t (not_lt.1 ht)]
  · rintro rfl
    refine ⟨⟨?_, ?_⟩, fun c => (𝓛.second_component_agreement_iff_pointwise c _ _).2 fun g p hp => ?_⟩
    · funext g p; simp [error_bound_for_injective_evaluation]
    · funext g p; exact if_pos p.1.1.isLt
    · have := Fin.val_ne_of_ne hp
      simp only [error_bound_for_injective_evaluation, Fin.coe_castSucc, Fin.val_succ]
      split_ifs <;> first | rfl | omega

lemma path_sum_product_factorization (A B : 𝓛.pure_shimura_bounds_composite_structure) (G : Fin (𝓛.H + 1) → 𝓛.type_f → 𝓛.type_f → p_adic_condition) :
    ∑ sg : Fin (𝓛.H + 2) → 𝓛.pure_shimura_bounds_composite_structure, lift_equiv (sg 0 = A) * lift_equiv (sg (.last _) = B) *
      ∏ c : Fin (𝓛.H + 1), G c (𝓛.succ_above_equiv c (sg c.castSucc)).1 (𝓛.succ_above_equiv c (sg c.succ)).1 *
        lift_equiv ((𝓛.succ_above_equiv c (sg c.castSucc)).2 = (𝓛.succ_above_equiv c (sg c.succ)).2) =
      ∏ c, G c (𝓛.succ_above_equiv c A).1 (𝓛.succ_above_equiv c B).1 := by
  conv_lhs => enter [2, sg]; rw [prod_mul_distrib, indicator_prod_eq_forall, ← mul_assoc, mul_right_comm,
    prop_to_field_indicator_mul, prop_to_field_indicator_mul, prop_to_field_indicator_iff (𝓛.step_function_characterization_recursive_index_decomposition A B sg)]
  rw [indicator_delta_right]
  refine prod_congr rfl fun c _ => congrArg₂ (G c) ?_ ?_ <;> funext g p <;> simp [succ_above_equiv, error_bound_for_injective_evaluation]
end complex_structure_circuit_complexity_encoding

end
end entropy_decomposition_determinant.circuit_complexity_encoding
