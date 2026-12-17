module
public import Proofs.valuation_size_bounds_2

@[expose] public section

noncomputable section

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds
open bounded_height_framework.V.algebraic_independence_bounding MvPolynomial

variable {ι : Type}

private def sum_nat_abs_coeffs_height_bounds_transfer (q : MvPolynomial ι ℤ) : ℕ := ∑ a ∈ q.support, (q.coeff a).natAbs

private theorem l1_norm_support_subset {q : MvPolynomial ι ℤ} {s : Finset (ι →₀ ℕ)} (h : q.support ⊆ s) :
    ∑ a ∈ s, (q.coeff a).natAbs = sum_nat_abs_coeffs_height_bounds_transfer q := by
  refine (Finset.sum_subset h fun a _ ha => ?_).symm
  rw [MvPolynomial.mem_support_iff, not_not] at ha
  simp [ha]

private theorem nat_abs_sum_le (p q : MvPolynomial ι ℤ) : sum_nat_abs_coeffs_height_bounds_transfer (p + q) ≤ sum_nat_abs_coeffs_height_bounds_transfer p + sum_nat_abs_coeffs_height_bounds_transfer q := by
  classical
  calc sum_nat_abs_coeffs_height_bounds_transfer (p + q) = ∑ a ∈ p.support ∪ q.support, ((p + q).coeff a).natAbs :=
        (l1_norm_support_subset support_add).symm
    _ ≤ ∑ a ∈ p.support ∪ q.support, ((p.coeff a).natAbs + (q.coeff a).natAbs) :=
        Finset.sum_le_sum fun a _ => by
          rw [show (p + q).coeff a = p.coeff a + q.coeff a by simp]
          exact Int.natAbs_add_le _ _
    _ = sum_nat_abs_coeffs_height_bounds_transfer p + sum_nat_abs_coeffs_height_bounds_transfer q := by
        rw [Finset.sum_add_distrib, l1_norm_support_subset Finset.subset_union_left,
          l1_norm_support_subset Finset.subset_union_right]

private theorem nat_abs_finset_sum_le {α : Type*} (s : Finset α) (f : α → MvPolynomial ι ℤ) :
    sum_nat_abs_coeffs_height_bounds_transfer (∑ i ∈ s, f i) ≤ ∑ i ∈ s, sum_nat_abs_coeffs_height_bounds_transfer (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sum_nat_abs_coeffs_height_bounds_transfer]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (nat_abs_sum_le _ _).trans (Nat.add_le_add_left ih _)

private theorem norm_monomial (m : ι →₀ ℕ) (c : ℤ) : sum_nat_abs_coeffs_height_bounds_transfer (monomial m c) = c.natAbs := by
  classical
  by_cases hc : c = 0
  · simp [sum_nat_abs_coeffs_height_bounds_transfer, hc]
  · simp [sum_nat_abs_coeffs_height_bounds_transfer, support_monomial, hc]

private theorem nat_abs_mul_le (p q : MvPolynomial ι ℤ) : sum_nat_abs_coeffs_height_bounds_transfer (p * q) ≤ sum_nat_abs_coeffs_height_bounds_transfer p * sum_nat_abs_coeffs_height_bounds_transfer q := by
  have hpq : p * q = ∑ a ∈ p.support, ∑ b ∈ q.support, monomial (a + b) (p.coeff a * q.coeff b) := by
    conv_lhs => rw [p.as_sum, q.as_sum]
    rw [Finset.sum_mul_sum]
    simp [monomial_mul_monomial]
  rw [hpq]
  calc _ ≤ ∑ a ∈ p.support, sum_nat_abs_coeffs_height_bounds_transfer (∑ b ∈ q.support, monomial (a + b) (p.coeff a * q.coeff b)) :=
        nat_abs_finset_sum_le _ _
    _ ≤ ∑ a ∈ p.support, ∑ b ∈ q.support, sum_nat_abs_coeffs_height_bounds_transfer (monomial (a + b) (p.coeff a * q.coeff b)) :=
        Finset.sum_le_sum fun a _ => nat_abs_finset_sum_le _ _
    _ = ∑ a ∈ p.support, ∑ b ∈ q.support, (p.coeff a).natAbs * (q.coeff b).natAbs := by
        simp [norm_monomial, Int.natAbs_mul]
    _ = sum_nat_abs_coeffs_height_bounds_transfer p * sum_nat_abs_coeffs_height_bounds_transfer q := by rw [sum_nat_abs_coeffs_height_bounds_transfer, sum_nat_abs_coeffs_height_bounds_transfer, Finset.sum_mul_sum]

private theorem poly_degree_monotone_algebraic_independence_bounding {g h : ℕ} {q : MvPolynomial ι ℤ} (hq : bounded_height_number_field_structure g q) (hgh : g ≤ h) : bounded_height_number_field_structure h q :=
  ⟨hq.1.trans hgh, hq.2.trans (Nat.pow_le_pow_right (by norm_num) hgh)⟩

private theorem coeff_bound_exists (q : MvPolynomial ι ℤ) : bounded_height_number_field_structure (q.totalDegree + sum_nat_abs_coeffs_height_bounds_transfer q) q :=
  ⟨Nat.le_add_right _ _, (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_left _ _))⟩

private theorem valuation_neg_ball_containment_transcendence {g : ℕ} {q : MvPolynomial ι ℤ} (hq : bounded_height_number_field_structure g q) : bounded_height_number_field_structure g (-q) := by
  refine ⟨by rw [totalDegree_neg]; exact hq.1, ?_⟩
  simpa [support_neg] using hq.2

private theorem height_bound_addition_bound_increases {g h : ℕ} {p q : MvPolynomial ι ℤ} (hp : bounded_height_number_field_structure g p) (hq : bounded_height_number_field_structure h q) :
    bounded_height_number_field_structure (g + h + 1) (p + q) := by
  refine ⟨(totalDegree_add p q).trans (max_le (by have := hp.1; omega) (by have := hq.1; omega)), ?_⟩
  have h1 : 2 ^ g ≤ 2 ^ (g + h) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : 2 ^ h ≤ 2 ^ (g + h) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : 2 ^ (g + h + 1) = 2 ^ (g + h) * 2 := pow_succ _ _
  have := nat_abs_sum_le p q
  have := hp.2
  have := hq.2
  unfold sum_nat_abs_coeffs_height_bounds_transfer at *
  omega

private theorem valuation_mul_ball_containment_transcendence {g h : ℕ} {p q : MvPolynomial ι ℤ} (hp : bounded_height_number_field_structure g p) (hq : bounded_height_number_field_structure h q) :
    bounded_height_number_field_structure (g + h) (p * q) := by
  refine ⟨(totalDegree_mul p q).trans (Nat.add_le_add hp.1 hq.1), ?_⟩
  calc _ = sum_nat_abs_coeffs_height_bounds_transfer (p * q) := rfl
    _ ≤ sum_nat_abs_coeffs_height_bounds_transfer p * sum_nat_abs_coeffs_height_bounds_transfer q := nat_abs_mul_le p q
    _ ≤ 2 ^ g * 2 ^ h := Nat.mul_le_mul hp.2 hq.2
    _ = 2 ^ (g + h) := (pow_add _ _ _).symm

def coeff_bound_min (q : MvPolynomial ι ℤ) : ℕ := sInf {g | bounded_height_number_field_structure g q}

theorem coeff_bound_min_le_iff {g : ℕ} {q : MvPolynomial ι ℤ} : coeff_bound_min q ≤ g ↔ bounded_height_number_field_structure g q := by
  refine ⟨fun h => poly_degree_monotone_algebraic_independence_bounding (Nat.sInf_mem (s := {g | bounded_height_number_field_structure g q}) ⟨_, coeff_bound_exists q⟩) h, fun h => Nat.sInf_le h⟩

theorem coeff_bound_min_zero : coeff_bound_min (0 : MvPolynomial ι ℤ) = 0 := by
  refine Nat.le_zero.mp (coeff_bound_min_le_iff.mpr ⟨by simp, by simp⟩)

theorem coeff_bound_min_one : coeff_bound_min (1 : MvPolynomial ι ℤ) = 0 := by
  classical
  refine Nat.le_zero.mp (coeff_bound_min_le_iff.mpr ⟨by simp, ?_⟩)
  rw [← C_1, support_C]
  simp

theorem coeff_bound_min_neg (q : MvPolynomial ι ℤ) : coeff_bound_min (-q) = coeff_bound_min q := by
  refine le_antisymm (coeff_bound_min_le_iff.mpr (valuation_neg_ball_containment_transcendence (coeff_bound_min_le_iff.mp le_rfl))) ?_
  refine coeff_bound_min_le_iff.mpr ?_
  simpa using valuation_neg_ball_containment_transcendence (coeff_bound_min_le_iff.mp (le_refl (coeff_bound_min (-q))))

theorem coeff_bound_min_mul_le (q r : MvPolynomial ι ℤ) : coeff_bound_min (q * r) ≤ coeff_bound_min q + coeff_bound_min r :=
  coeff_bound_min_le_iff.mpr (valuation_mul_ball_containment_transcendence (coeff_bound_min_le_iff.mp le_rfl) (coeff_bound_min_le_iff.mp le_rfl))

theorem coeff_bound_min_add_le (q r : MvPolynomial ι ℤ) : coeff_bound_min (q + r) ≤ coeff_bound_min q + coeff_bound_min r + 1 :=
  coeff_bound_min_le_iff.mpr (height_bound_addition_bound_increases (coeff_bound_min_le_iff.mp le_rfl) (coeff_bound_min_le_iff.mp le_rfl))

variable (ι) in
def mv_polynomial_size_measure : subadditive_monotone_functional (MvPolynomial ι ℤ) where
  size := coeff_bound_min
  size_zero := coeff_bound_min_zero
  size_one := coeff_bound_min_one
  size_neg := coeff_bound_min_neg
  size_mul := coeff_bound_min_mul_le
  size_add_le_max := coeff_bound_min_add_le

theorem mv_poly_size_le_iff_finite_set_bound {g : ℕ} {q : MvPolynomial ι ℤ} : (mv_polynomial_size_measure ι).size q ≤ g ↔ bounded_height_number_field_structure g q :=
  coeff_bound_min_le_iff

theorem mv_poly_X_size_le_one (l : ι) : (mv_polynomial_size_measure ι).size (X l) ≤ 1 := by
  classical
  refine mv_poly_size_le_iff_finite_set_bound.mpr ⟨by rw [totalDegree_X], ?_⟩
  rw [X, support_monomial]
  simp

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
