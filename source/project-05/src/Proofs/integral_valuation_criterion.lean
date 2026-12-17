module
public import Proofs.height_bound_polynomial_factorization

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_valuation_framework
open MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding

namespace integral_criterion_valuation

variable {K : Type} [Field K]

theorem integral_criterion_via_valuation_subrings_integral_criterion_valuation [CharZero K] {n : ℕ} {z : Fin n → K} {x : K}
    (hx : ∀ V : ValuationSubring K, (∀ j, z j ∈ V) → x ∈ V) : IsIntegral (ring z) x := by
  let s : Set K := Set.range z ∪ Set.range (algebraMap ℚ K)
  have hle : Subring.closure s ≤ (ring z).toSubring := Subring.closure_le.mpr <|
    Set.union_subset Algebra.subset_adjoin (by rintro _ ⟨c, rfl⟩; exact (ring z).algebraMap_mem c)
  have hmem : x ∈ (⨅ V : {V : ValuationSubring K // s ⊆ V.toSubring}, V.1.toSubring) :=
    Subring.mem_iInf.mpr fun V => hx V.1 fun j => V.2 (Or.inl ⟨j, rfl⟩)
  rw [iInf_valuationSubring_superset] at hmem
  exact IsIntegral.map_of_comp_eq (ψ := RingHom.id K)
    ((Subring.closure s).subtype.codRestrict (ring z) fun y => hle y.2) (by ext; rfl) hmem

theorem power_inverse_cancellation {a : K} (ha : a ≠ 0) (l r : ℕ) : a ^ l * a⁻¹ ^ (l + r) = a⁻¹ ^ r := by
  rw [pow_add, ← mul_assoc, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ ha), one_mul]

end integral_criterion_valuation

theorem integral_element_in_valuation_ring_main : integral_criterion_valuation := by
  intro K _ _ O n h z i a hz hO ha h_aeval_integral
  classical
  obtain ⟨p, hpa, hpb, hpX⟩ := homogeneous_vanishing_height.bounded_height_nonvanishing_derivative i hz ha
  set c : ℕ → K := fun l => aeval z (p.coeff l) with hc
  set D := p.natDegree
  have h_xj_in_o : ∀ j, z j ∈ O := hO.1.2
  set k := Nat.findGreatest (fun l => ¬ X i ∣ p.coeff l) D
  have h_degree_eq_2 : k ≤ D := Nat.findGreatest_le D
  have k_le_x_pow_nine : ¬ X i ∣ p.coeff k := by
    obtain ⟨l, hl⟩ := hpX
    have h_log_d_le_e : l ≤ D := by
      by_contra hlt
      push_neg at hlt
      exact hl (by rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt]; exact dvd_zero _)
    exact Nat.findGreatest_spec (P := fun l => ¬ X i ∣ p.coeff l) h_log_d_le_e hl
  have h_covering_3 : ∀ l, k < l → X i ∣ p.coeff l := fun l hl => by
    by_cases h_log_d_le_e : l ≤ D
    · exact not_not.mp (Nat.findGreatest_is_greatest hl h_log_d_le_e)
    · push_neg at h_log_d_le_e
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt h_log_d_le_e]
      exact dvd_zero _
  have hsum : ∑ l ∈ Finset.range (D + 1), c l * a ^ l = 0 := by
    have h1 := hpa
    rw [Polynomial.eval_eq_sum_range' (n := D + 1) (Nat.lt_succ_of_le Polynomial.natDegree_map_le)] at h1
    simpa [Polynomial.coeff_map, hc] using h1
  set b := ∑ l ∈ Finset.Ico k (D + 1), c l * a ^ (l - k) with hb
  have hsplit : a ^ k * b = -∑ l ∈ Finset.range k, c l * a ^ l := by
    rw [← Finset.sum_range_add_sum_Ico _ (Nat.le_succ_of_le h_degree_eq_2)] at hsum
    rw [eq_neg_iff_add_eq_zero, add_comm, ← hsum, hb, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [Finset.mem_Ico] at hl
    rw [mul_left_comm, ← pow_add, Nat.add_sub_cancel' hl.1]
  have complex_sign_to_zmod2 : O.valuation b = 1 := by
    have h_pair_elim : O.valuation (c k) = 1 := hO.2.2 _ (hpb k) k_le_x_pow_nine
    have h_prod_bound_2 : O.valuation (b - c k) < 1 := by
      have h_dim_bound : b - c k = ∑ l ∈ Finset.Ico (k + 1) (D + 1), c l * a ^ (l - k) := by
        rw [hb, Finset.sum_eq_sum_Ico_succ_bot (by omega : k < D + 1), Nat.sub_self, pow_zero, mul_one,
          add_sub_cancel_left]
      rw [h_dim_bound]
      refine Valuation.map_sum_lt _ one_ne_zero fun l hl => ?_
      rw [Finset.mem_Ico] at hl
      obtain ⟨d, hd⟩ := h_covering_3 l (by omega)
      have ht : aeval z d * a ^ (l - k) ∈ O :=
        mul_mem (homogeneous_vanishing_height.aeval_in_valuation_subring_mv_poly_coefficient_bounds (S := O.toSubring) h_xj_in_o d) (pow_mem h_aeval_integral _)
      have he : c l * a ^ (l - k) = z i * (aeval z d * a ^ (l - k)) := by
        simp only [hc, hd, map_mul, aeval_X]
        ring
      rw [he, Valuation.map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 ht)) hO.2.1
    calc O.valuation b = O.valuation (c k + (b - c k)) := by congr 1; ring
      _ = 1 := by rw [O.valuation.map_add_eq_of_lt_left (x := c k) (y := b - c k) (by rw [h_pair_elim]; exact h_prod_bound_2), h_pair_elim]
  have transition_matrix_existence : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · exfalso
      have corollary_Q : a ^ k * b = 0 := by rw [hsplit, h0, Finset.range_zero, Finset.sum_empty, neg_zero]
      rw [h0, pow_zero, one_mul] at corollary_Q
      rw [corollary_Q, map_zero] at complex_sign_to_zmod2
      exact zero_ne_one complex_sign_to_zmod2
    · exact h0
  have hV : ∀ V : ValuationSubring K, (∀ j, z j ∈ V) → ∀ j ≤ 1, b * a ^ j ∈ V := by
    intro V hzV j hj
    have c_in_span : ∀ l, c l ∈ V := fun l => homogeneous_vanishing_height.aeval_in_valuation_subring_mv_poly_coefficient_bounds (S := V.toSubring) hzV (p.coeff l)
    by_cases vars_subset_v : a ∈ V
    · exact mul_mem (sum_mem fun l _ => mul_mem (c_in_span l) (pow_mem vars_subset_v _)) (pow_mem vars_subset_v _)
    have ha0 : a ≠ 0 := by rintro rfl; exact vars_subset_v (zero_mem V)
    have inv_mem_v : a⁻¹ ∈ V := (V.mem_or_inv_mem a).resolve_left vars_subset_v
    have h1 : a ^ k * a⁻¹ ^ k = 1 := by simpa using integral_criterion_valuation.power_inverse_cancellation ha0 k 0
    have h2 := integral_criterion_valuation.power_inverse_cancellation ha0 j (k - j)
    rw [Nat.add_sub_cancel' (by omega : j ≤ k)] at h2
    have h3 : b * a ^ j = (a ^ k * b) * (a ^ j * a⁻¹ ^ k) := by
      linear_combination (-(b * a ^ j)) * h1
    rw [h3, hsplit, h2, neg_mul, Finset.sum_mul]
    refine neg_mem (sum_mem fun l hl => ?_)
    rw [Finset.mem_range] at hl
    have h4 := integral_criterion_valuation.power_inverse_cancellation ha0 l (k - j - l)
    rw [Nat.add_sub_cancel' (by omega : l ≤ k - j)] at h4
    rw [mul_assoc, h4]
    exact mul_mem (c_in_span l) (pow_mem inv_mem_v _)
  refine ⟨b, integral_criterion_valuation.integral_criterion_via_valuation_subrings_integral_criterion_valuation fun V hzV => by simpa using hV V hzV 0 (by omega),
    integral_criterion_valuation.integral_criterion_via_valuation_subrings_integral_criterion_valuation fun V hzV => by simpa using hV V hzV 1 le_rfl, complex_sign_to_zmod2⟩

end bounded_height_framework.height_bound_valuation_framework
