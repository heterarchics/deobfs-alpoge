import Mathlib
import Proofs.cyclotomic_quotient_cardinality
import Proofs.neille_polynomial_endomorphism

namespace invariant_function_structure

namespace artin_l_frobenius

namespace shift_operator_exact_sequences

variable {A : Type*} [AddCommGroup A]

private theorem lagrange_subgroup_cardinality {B : Type*} [AddCommGroup B] [Finite B] (K R : AddSubgroup B)
    (h : R ≤ K) : Nat.card (K ⧸ R.addSubgroupOf K) * Nat.card R = Nat.card K := by
  rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (R.addSubgroupOf K)]
  rw [Nat.card_congr (AddSubgroup.addSubgroupOfEquivOfLe h).toEquiv]

private theorem rank_nullity_finite_endomorphism {B : Type*} [AddCommGroup B] [Finite B] (f : AddMonoid.End B) :
    Nat.card f.ker * Nat.card f.range = Nat.card B := by
  rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup f.ker,
    Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f).toEquiv, mul_comm]

theorem fixed_point_cardinality_equality [Finite A] (σ : AddMonoid.End A) (n : ℕ) (hσ : σ ^ n = 1) :
    Nat.card (quotient_ker_one_minus_sigma_mod_range σ n) = Nat.card (quotient_ker_sum_mod_range_one_minus_sigma σ n) := by
  have h1 := lagrange_subgroup_cardinality (1 - σ).ker (sum_of_iterated_endomorphism σ n).range (neille_poly_range_in_ker_of_one_minus_sigma σ n hσ)
  have h2 := lagrange_subgroup_cardinality (sum_of_iterated_endomorphism σ n).ker (1 - σ).range (one_minus_sigma_range_in_neille_poly_kernel σ n hσ)
  have h3 := rank_nullity_finite_endomorphism (1 - σ)
  have h4 := rank_nullity_finite_endomorphism (sum_of_iterated_endomorphism σ n)
  have p1 : 0 < Nat.card (1 - σ).range := Nat.card_pos
  have p2 : 0 < Nat.card (sum_of_iterated_endomorphism σ n).range := Nat.card_pos
  change Nat.card ((1 - σ).ker ⧸ (sum_of_iterated_endomorphism σ n).range.addSubgroupOf (1 - σ).ker) =
    Nat.card ((sum_of_iterated_endomorphism σ n).ker ⧸ (1 - σ).range.addSubgroupOf (sum_of_iterated_endomorphism σ n).ker)
  have key : Nat.card ((1 - σ).ker ⧸ (sum_of_iterated_endomorphism σ n).range.addSubgroupOf (1 - σ).ker) *
      (Nat.card (sum_of_iterated_endomorphism σ n).range * Nat.card (1 - σ).range) =
      Nat.card ((sum_of_iterated_endomorphism σ n).ker ⧸ (1 - σ).range.addSubgroupOf (sum_of_iterated_endomorphism σ n).ker) *
      (Nat.card (sum_of_iterated_endomorphism σ n).range * Nat.card (1 - σ).range) := by
    calc _ = Nat.card A := by rw [← mul_assoc, h1, h3]
      _ = _ := by rw [← h4, ← h2]; ring
  exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos p2 p1) key

theorem finite_order_endomorphism_properties [Finite A] (σ : AddMonoid.End A) (n : ℕ) (hσ : σ ^ n = 1) :
    finite_kernel_image_at_n σ n ∧ rational_cardinality_ratio σ n = 1 := by
  have pair_zero_eq_encode_decode_state : Finite (quotient_ker_one_minus_sigma_mod_range σ n) :=
    inferInstanceAs (Finite ((1 - σ).ker ⧸ (sum_of_iterated_endomorphism σ n).range.addSubgroupOf (1 - σ).ker))
  have f1 : Finite (quotient_ker_sum_mod_range_one_minus_sigma σ n) :=
    inferInstanceAs (Finite ((sum_of_iterated_endomorphism σ n).ker ⧸ (1 - σ).range.addSubgroupOf (sum_of_iterated_endomorphism σ n).ker))
  refine ⟨⟨pair_zero_eq_encode_decode_state, f1⟩, ?_⟩
  have p : 0 < Nat.card (quotient_ker_one_minus_sigma_mod_range σ n) :=
    haveI : Nonempty (quotient_ker_one_minus_sigma_mod_range σ n) := ⟨0⟩
    Nat.card_pos
  unfold rational_cardinality_ratio
  rw [← fixed_point_cardinality_equality σ n hσ]
  have : (Nat.card (quotient_ker_one_minus_sigma_mod_range σ n) : ℚ) ≠ 0 := by exact_mod_cast p.ne'
  exact div_self this

end shift_operator_exact_sequences

end artin_l_frobenius

end invariant_function_structure
