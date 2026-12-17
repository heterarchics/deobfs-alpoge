module
public import Proofs.circuit_complexity_encoding_10

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.polynomial_eval_degree
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode binary_inverse_left encoding_bounded_by_power encoding_injective_combinatorics encode_eq_sum)
open Fintype (card)
noncomputable section
variable {G C : Type} [Fintype G] [Fintype C] {r D : ℕ} {H : ℕ → ℕ}

def partial_sum_by_rank (vr : C → Fin r) (n : G → C → ℕ) (j : Fin r) : ℕ := ∑ g, ∑ c with vr c ≤ j, n g c

def parameter_conditions (H : ℕ → ℕ) (D : ℕ) (vr : C → Fin r) (n : G → C → ℕ) : Prop := ∀ j,
  partial_sum_by_rank vr (fun (_ : G) _ => D) j < H 0 + partial_sum_by_rank vr n j ∧ H 0 + partial_sum_by_rank vr n j ≤ H j + partial_sum_by_rank vr (fun (_ : G) _ => D) j

def action_2 (H : ℕ → ℕ) (D : ℕ) (vr : C → Fin (r + 1)) (n : G → C → ℕ) : ℤ :=
  if parameter_conditions H D vr n then 2 ^ (partial_sum_by_rank vr (fun (_ : G) _ => D) (.last r) - partial_sum_by_rank vr n (.last r)) else 0

lemma partial_sum_bound_pseudorandom_weight_compression (vr : C → Fin r) {n : G → C → ℕ} {m : ℕ} (h : ∀ g c, n g c ≤ m) (j : Fin r) :
    partial_sum_by_rank vr n j ≤ card G * (card C * m) := by
  unfold partial_sum_by_rank
  refine (sum_le_card_nsmul _ _ (card C * m) fun g _ => ?_).trans (by simp [card_univ])
  refine (sum_le_card_nsmul _ _ m fun c _ => h g c).trans ?_
  exact Nat.mul_le_mul_right m (card_filter_le _ _)

def base_threshold_constant (h D : ℕ) (vr : C → Fin r) (n : G → C → ℕ) : search_witness :=
  Finsupp.single 0 (h : ℤ) + ∑ g, ∑ c, Finsupp.single (vr c : ℕ) ((n g c : ℤ) - D)

lemma telescoping_sum_identity_pseudorandom_weight_compression (h : ℕ) (vr : C → Fin r) (n : G → C → ℕ) (j : Fin r) :
    ∑ k ∈ range (j + 1), base_threshold_constant h D vr n k = h + partial_sum_by_rank vr n j - partial_sum_by_rank vr (fun (_ : G) _ => D) j := by
  simp only [base_threshold_constant, Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.single_apply, sum_add_distrib,
    sum_ite_eq, mem_range, Nat.succ_pos, ite_true]
  rw [sum_comm, sum_congr rfl fun g _ => sum_comm]
  simp only [sum_ite_eq, mem_range, Nat.lt_succ_iff, Fin.val_fin_le, ← sum_filter, partial_sum_by_rank, Nat.cast_sum,
    sum_sub_distrib]
  ring

lemma total_sum_formula (h : ℕ) (vr : C → Fin (r + 1)) (n : G → C → ℕ) :
    step_integral (base_threshold_constant h D vr n) = h + partial_sum_by_rank vr n (.last r) - partial_sum_by_rank vr (fun (_ : G) _ => D) (.last r) := by
  have hs : (base_threshold_constant h D vr n).support ⊆ range (r + 1) := fun k hk => by
    rw [mem_range]; by_contra hk'
    refine Finsupp.mem_support_iff.1 hk ?_
    simp only [base_threshold_constant, Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.single_apply]
    rw [sum_eq_zero fun g _ => sum_eq_zero fun c _ => by simp only [ite_eq_right_iff]; intro; have := (vr c).isLt; omega]
    simp; omega
  rw [step_integral, Finsupp.sum_of_support_subset _ hs _ fun _ _ => rfl]
  simpa using telescoping_sum_identity_pseudorandom_weight_compression (D := D) h vr n (.last r)

lemma predicate_equivalence_via_construction (vr : C → Fin r) (n : G → C → ℕ) : index_in_range H r (base_threshold_constant (H 0) D vr n) ↔ parameter_conditions H D vr n := by
  refine ⟨fun hw j => ?_, fun hw j hj => ?_⟩
  · have := hw j j.isLt; rw [telescoping_sum_identity_pseudorandom_weight_compression] at this; omega
  · have := hw ⟨j, hj⟩; rw [telescoping_sum_identity_pseudorandom_weight_compression (j := ⟨j, hj⟩)]; simp only at this ⊢; omega

lemma algebraic_identity_with_products (hH : H r = H 0) (vr : C → Fin (r + 1)) (n : G → C → ℕ) (z : G → C → ℤ) :
    2 ^ H 0 * phi_from_scaled H (r + 1) (single_element_monomial (Finsupp.single 0 (H 0)) *
      ∏ g, ∏ c, AddMonoidAlgebra.single (Finsupp.single (vr c : ℕ) ((n g c : ℤ) - D)) (z g c)) =
      (((∏ g, ∏ c, z g c) * action_2 H D vr n : ℤ) : ℚ) := by
  have H_product_rule : single_element_monomial (Finsupp.single 0 (H 0 : ℤ)) *
      ∏ g, ∏ c, AddMonoidAlgebra.single (Finsupp.single (vr c : ℕ) ((n g c : ℤ) - D)) (z g c) =
      AddMonoidAlgebra.single (base_threshold_constant (H 0) D vr n) (∏ g, ∏ c, z g c) := by
    simp only [AddMonoidAlgebra.prod_single, single_element_monomial, AddMonoidAlgebra.single_mul_single, one_mul, base_threshold_constant]
  rw [H_product_rule, phi_from_scaled, evaluation_single, total_sum_formula, action_2]
  by_cases hw : parameter_conditions H D vr n
  · have hle : partial_sum_by_rank vr n (.last r) ≤ partial_sum_by_rank vr (fun (_ : G) _ => D) (.last r) := by
      have := (hw (.last r)).2; simp only [Fin.val_last, hH] at this; omega
    simp only [(predicate_equivalence_via_construction vr n).2 hw, hw, ite_true]
    push_cast
    rw [mul_left_comm, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ two_ne_zero]
    congr 2
    push_cast [hle]; ring
  · simp [mt (predicate_equivalence_via_construction vr n).1 hw, hw]

end
end entropy_decomposition_determinant.circuit_complexity_encoding.polynomial_eval_degree
