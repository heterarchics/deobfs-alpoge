module

public import Proofs.box_parameter_encoding
public import Proofs.circuit_complexity_encoding_8
import Proofs.permutation_existence_property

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
attribute [local instance] Val.multiplicative_map_preserves_nilpotent
open permutation_extension

theorem complexity_bound_base_decomposition (T k : ℕ) (Q J hensel_lift_structure Kv : Type) [Fintype Q] [Fintype J] [Fintype hensel_lift_structure] [Fintype Kv]
    (left_kernel_of_one_minus_eps : card J ≤ 2 ^ k) :
    decomposition_property_circuit_complexity_encoding_4 (card Q * card J * (card Kv + 2 * k + 3)) 0
      (card Q * card J * (card Kv + 2 * k + 2))
      (product_with_bool_split (T := T) (Q := Q) (J := J) (hensel_lift_structure := hensel_lift_structure) (Kv := Kv))
      (product_without_bool_split (Q := Q) (J := J) (hensel_lift_structure := Unit ⊕ hensel_lift_structure) (Kv := Kv ⊕ Bool × Fin (k + 1))) := by
  obtain ⟨A, _, L, r, hA, hL, hs, e⟩ := decomposition_existence_circuit_complexity_encoding_3 (hensel_lift_structure := hensel_lift_structure) (Kv := Kv) left_kernel_of_one_minus_eps
  exact ((vp_decomposition.height_prod_le Q ⟨A, _, L, fun z i => z (r i), hA, hL, hs, fun i => Comp.depends_on_single_coord.projection_2 _, e⟩).vp_decomposition_product_over_fintype
    T).mono (mul_assoc ..).ge le_rfl (mul_assoc ..).ge

private lemma arithmetic_inequality_pair_circuit_complexity_encoding_3 {G β L n d b τ₁ τ₂ : ℕ} (germ_at_zero : 0 < G) (h_beta_3 : 0 < β) (n0 : 0 < n)
    (h_zero_smul : 0 < L * d) (hb : L * d ≤ b) :
    1 + (10 ^ 7 * (G * n * β * b) +
        L * (G * (n * β * (5 * (d + τ₁) + 3)) + G * n * (5 * (d + τ₂) + 3))) ≤
      10 ^ 8 * (L + 1) * (G * n * β) * (b + τ₁ + τ₂) ∧
    1 + L * (2 * (G * n * β * b) + (G * (n * β * τ₁) + G * n * τ₂)) ≤
      10 * L * (G * n * β) * (b + τ₁ + τ₂) := by
  have hL : 0 < L := Nat.pos_of_ne_zero (by rintro rfl; simp at h_zero_smul)
  have hd := (Nat.le_mul_of_pos_left d hL).trans hb
  have hU : G * n ≤ G * n * β := Nat.le_mul_of_pos_right _ h_beta_3
  simp only [show ∀ x, G * (n * β * x) = G * n * β * x from fun x => by ring]
  generalize hw : b + τ₁ + τ₂ = w
  have P : 0 < G * n * β * w := Nat.mul_pos (by positivity) (by omega)
  generalize G * n * β = V at hU P ⊢
  have matrix_right_inverse : V * (5 * (d + τ₁) + 3) ≤ V * (8 * w) := Nat.mul_le_mul_left _ (by omega)
  have matrix_left_inverse : G * n * (5 * (d + τ₂) + 3) ≤ V * (8 * w) := Nat.mul_le_mul hU (by omega)
  have unit_shift_lemma : V * (2 * b + τ₁) ≤ V * (3 * w) := Nat.mul_le_mul_left _ (by omega)
  have pair_four_eq_neg_2 : G * n * τ₂ ≤ V * w := Nat.mul_le_mul hU (by omega)
  constructor <;> nlinarith [Nat.mul_le_mul_left L (add_le_add matrix_right_inverse matrix_left_inverse),
    Nat.mul_le_mul_left L (add_le_add unit_shift_lemma pair_four_eq_neg_2), Nat.mul_le_mul_left L P]

theorem combined_complexity_bound_circuit_complexity_encoding {T G β L B n d b τ₁ τ₂ : ℕ} (Q J hensel_lift_structure Kv : Type) [Fintype Q] [Fintype J]
    [Fintype hensel_lift_structure] [Fintype Kv] (germ_at_zero : 0 < G) (h_beta_3 : 0 < β) (e_base_sequence : 0 < B) (left_kernel_of_one_minus_eps : card J ≤ G * B * β)
    (boolean_component_weight : card hensel_lift_structure + card Kv + 1 ≤ L * d) (hb : L * d + card hensel_lift_structure + card Kv + 1 ≤ b)
    (hn : B + L * 2 ^ d ≤ n) (h1 : n * β ≤ 2 ^ τ₁) (h2 : G * n ≤ 2 ^ τ₂) :
    decomposition_property_circuit_complexity_encoding_4 (10 ^ 8 * (L + 1) * card Q * (G * n * β) * (b + τ₁ + τ₂)) 0
      (10 * L * card Q * (G * n * β) * (b + τ₁ + τ₂))
      (product_without_bool_split (T := T) (Q := Q) (J := J) (hensel_lift_structure := hensel_lift_structure) (Kv := Kv))
      (both
        (product_with_bool_split (Q := Q × Fin L × Fin G) (J := Fin (2 * (n * β))) (hensel_lift_structure := Fin τ₁) (Kv := Fin b))
        (product_with_bool_split (Q := Q × Fin L) (J := Fin (2 * (G * n))) (hensel_lift_structure := Fin τ₂) (Kv := Fin (β * b)))) := by
  obtain _ | G := G; · omega
  obtain _ | β := β; · omega
  obtain _ | B := B; · omega
  have make_tuple := arithmetic_inequality_pair_circuit_complexity_encoding_3 (L := L) (n := n) (b := b) (d := d) (τ₁ := τ₁) (τ₂ := τ₂) germ_at_zero h_beta_3
    (by omega) (by omega) (by omega)
  have H := ((main_encoding_existence_with_cardinality (J := J) (hensel_lift_structure := hensel_lift_structure) (Kv := Kv) (L := L) (B := B) (permutation_property_instance b d h1)
    (permutation_property_instance ((β + 1) * b) d h2) left_kernel_of_one_minus_eps (by omega) (by omega) hn).height_prod_le Q).target
    (fun y k => y (Sum.elim (fun p => (p.1.1, p.1.2.1, .inl (p.1.2.2, p.2)))
      (fun p => (p.1.1, p.1.2, .inr p.2)) k)) (fun _ => Comp.depends_on_single_coord.projection_2 _)
    (g' := pair_height_add
      (finite_product_over_index (Q × Fin L × Fin (G + 1))
        (e7_structure (J := Fin (2 * (n * (β + 1)))) (hensel_lift_structure := Fin τ₁) (Kv := Fin b)))
      (finite_product_over_index (Q × Fin L)
        (e7_structure (J := Fin (2 * ((G + 1) * n))) (hensel_lift_structure := Fin τ₂) (Kv := Fin ((β + 1) * b)))))
    fun y => by simp [finite_product_over_index, pair_height_add, prod_mul_distrib, Fintype.prod_prod_type]
  refine decomposition_property_circuit_complexity_encoding_4.mono ?_ ((Nat.mul_le_mul_left (card Q) make_tuple.1).trans_eq (by ring)) le_rfl
    ((Nat.mul_le_mul_left (card Q) make_tuple.2).trans_eq (by ring))
  obtain ⟨A, _, L', r, hA, hL, hs, hr, e⟩ := H.vp_decomposition_product_over_fintype T
  exact ⟨A, _, L', r, hA, hL, hs, hr, fun x =>
    (e x).trans (by simp only [both, product_with_bool_split, pair_height_add, finite_product_over_index, prod_mul_distrib])⟩

end
end entropy_decomposition_determinant.circuit_complexity_encoding
