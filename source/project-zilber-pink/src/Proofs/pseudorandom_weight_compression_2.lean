module
public import Proofs.circuit_complexity_encoding_10

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.nat_le_mul_bound
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord approx_norm inv_fun_decode binary_inverse_left encoding_bounded_by_power encoding_injective_combinatorics encode_eq_sum)
open Fintype (card)
noncomputable section
variable {G C : Type} [Fintype G] [Fintype C] {r D : ℕ} {H : ℕ → ℕ}

def power_sum_inverse (vr : C → Fin r) (n : G → C → ℕ) (j : Fin r) : ℕ := ∑ g, ∑ c with vr c ≤ j, n g c

def parameter_conditions (H : ℕ → ℕ) (D : ℕ) (vr : C → Fin r) (n : G → C → ℕ) : Prop := ∀ j,
  power_sum_inverse vr (fun (_ : G) _ => D) j < H 0 + power_sum_inverse vr n j ∧ H 0 + power_sum_inverse vr n j ≤ H j + power_sum_inverse vr (fun (_ : G) _ => D) j

def action_2 (H : ℕ → ℕ) (D : ℕ) (vr : C → Fin (r + 1)) (n : G → C → ℕ) : ℤ :=
  if parameter_conditions H D vr n then 2 ^ (power_sum_inverse vr (fun (_ : G) _ => D) (.last r) - power_sum_inverse vr n (.last r)) else 0

lemma partial_sum_bound_pseudorandom_weight_compression (vr : C → Fin r) {n : G → C → ℕ} {m : ℕ} (h : ∀ g c, n g c ≤ m) (j : Fin r) :
    power_sum_inverse vr n j ≤ card G * (card C * m) := by
  unfold power_sum_inverse
  refine (sum_le_card_nsmul _ _ (card C * m) fun g _ => ?_).trans (by simp [card_univ])
  refine (sum_le_card_nsmul _ _ m fun c _ => h g c).trans ?_
  exact Nat.mul_le_mul_right m (card_filter_le _ _)

def finsupp_of_fin_function (h D : ℕ) (vr : C → Fin r) (n : G → C → ℕ) : root_system_parameters :=
  Finsupp.single 0 (h : ℤ) + ∑ g, ∑ c, Finsupp.single (vr c : ℕ) ((n g c : ℤ) - D)

lemma telescoping_sum_identity_pseudorandom_weight_compression (h : ℕ) (vr : C → Fin r) (n : G → C → ℕ) (j : Fin r) :
    ∑ k ∈ range (j + 1), finsupp_of_fin_function h D vr n k = h + power_sum_inverse vr n j - power_sum_inverse vr (fun (_ : G) _ => D) j := by
  simp only [finsupp_of_fin_function, Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.single_apply, sum_add_distrib,
    sum_ite_eq, mem_range, Nat.succ_pos, ite_true]
  rw [sum_comm, sum_congr rfl fun g _ => sum_comm]
  simp only [sum_ite_eq, mem_range, Nat.lt_succ_iff, Fin.val_fin_le, ← sum_filter, power_sum_inverse, Nat.cast_sum,
    sum_sub_distrib]
  ring

lemma total_sum_formula (h : ℕ) (vr : C → Fin (r + 1)) (n : G → C → ℕ) :
    step_integral (finsupp_of_fin_function h D vr n) = h + power_sum_inverse vr n (.last r) - power_sum_inverse vr (fun (_ : G) _ => D) (.last r) := by
  have hs : (finsupp_of_fin_function h D vr n).support ⊆ range (r + 1) := fun k hk => by
    rw [mem_range]; by_contra hk'
    refine Finsupp.mem_support_iff.1 hk ?_
    simp only [finsupp_of_fin_function, Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.single_apply]
    rw [sum_eq_zero fun g _ => sum_eq_zero fun c _ => by simp only [ite_eq_right_iff]; intro; have := (vr c).isLt; omega]
    simp; omega
  rw [step_integral, Finsupp.sum_of_support_subset _ hs _ fun _ _ => rfl]
  simpa using telescoping_sum_identity_pseudorandom_weight_compression (D := D) h vr n (.last r)

lemma predicate_equivalence_via_construction (vr : C → Fin r) (n : G → C → ℕ) : partial_sum_bound_circuit_complexity_encoding H r (finsupp_of_fin_function (H 0) D vr n) ↔ parameter_conditions H D vr n := by
  refine ⟨fun hw j => ?_, fun hw j hj => ?_⟩
  · have := hw j j.isLt; rw [telescoping_sum_identity_pseudorandom_weight_compression] at this; omega
  · have := hw ⟨j, hj⟩; rw [telescoping_sum_identity_pseudorandom_weight_compression (j := ⟨j, hj⟩)]; simp only at this ⊢; omega

lemma algebraic_identity_with_products (hH : H r = H 0) (vr : C → Fin (r + 1)) (n : G → C → ℕ) (z : G → C → ℤ) :
    2 ^ H 0 * phi_from_scaled H (r + 1) (single_element_monomial (Finsupp.single 0 (H 0)) *
      ∏ g, ∏ c, AddMonoidAlgebra.single (Finsupp.single (vr c : ℕ) ((n g c : ℤ) - D)) (z g c)) =
      (((∏ g, ∏ c, z g c) * action_2 H D vr n : ℤ) : ℚ) := by
  have H_product_rule : single_element_monomial (Finsupp.single 0 (H 0 : ℤ)) *
      ∏ g, ∏ c, AddMonoidAlgebra.single (Finsupp.single (vr c : ℕ) ((n g c : ℤ) - D)) (z g c) =
      AddMonoidAlgebra.single (finsupp_of_fin_function (H 0) D vr n) (∏ g, ∏ c, z g c) := by
    simp only [AddMonoidAlgebra.prod_single, single_element_monomial, AddMonoidAlgebra.single_mul_single, one_mul, finsupp_of_fin_function]
  rw [H_product_rule, phi_from_scaled, evaluation_single, total_sum_formula, action_2]
  by_cases hw : parameter_conditions H D vr n
  · have hle : power_sum_inverse vr n (.last r) ≤ power_sum_inverse vr (fun (_ : G) _ => D) (.last r) := by
      have := (hw (.last r)).2; simp only [Fin.val_last, hH] at this; omega
    simp only [(predicate_equivalence_via_construction vr n).2 hw, hw, ite_true]
    push_cast
    rw [mul_left_comm, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ two_ne_zero]
    congr 2
    push_cast [hle]; ring
  · simp [mt (predicate_equivalence_via_construction vr n).1 hw, hw]

end
end entropy_decomposition_determinant.circuit_complexity_encoding.nat_le_mul_bound
