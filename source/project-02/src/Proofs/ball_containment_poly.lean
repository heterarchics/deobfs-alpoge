module
public import Proofs.multivar_poly_vanishing
public import Proofs.poly_coefficient_norms

@[expose] public section

noncomputable section
namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds.algebraic_independence_bounding
open Polynomial bounded_height_framework.V.algebraic_independence_bounding

variable {τ : Type}

private theorem poly_degree_monotone_algebraic_independence_bounding {g g' : ℕ} {P : MvPolynomial τ ℤ} (h : g ≤ g') (hP : bounded_height_number_field_structure g P) :
    bounded_height_number_field_structure g' P :=
  (bounded_poly_closure_properties_holds τ τ g g' P 0).1 h hP

private theorem zero_polynomial_satisfies_property (g : ℕ) : bounded_height_number_field_structure g (0 : MvPolynomial τ ℤ) :=
  (bounded_poly_closure_properties_holds τ τ g g 0 0).2.1

private theorem height_bound_addition_bound_increases {g : ℕ} {P Q : MvPolynomial τ ℤ} (hP : bounded_height_number_field_structure g P)
    (hQ : bounded_height_number_field_structure g Q) : bounded_height_number_field_structure (g + 1) (P + Q) :=
  (bounded_poly_closure_properties_holds τ τ g g P Q).2.2.2.2.2.1 hP hQ

private theorem valuation_mul_ball_containment_transcendence {g g' : ℕ} {P Q : MvPolynomial τ ℤ} (hP : bounded_height_number_field_structure g P)
    (hQ : bounded_height_number_field_structure g' Q) : bounded_height_number_field_structure (g + g') (P * Q) :=
  (bounded_poly_closure_properties_holds τ τ g g' P Q).2.2.2.2.2.2.1 hP hQ

private theorem X_mul_coeff {B : ℕ} {p : Polynomial (MvPolynomial τ ℤ)}
    (h : ∀ k, bounded_height_number_field_structure B (p.coeff k)) (k : ℕ) : bounded_height_number_field_structure B ((X * p).coeff k) := by
  cases k with
  | zero => simpa using zero_polynomial_satisfies_property B
  | succ k => simpa [coeff_X_mul] using h k

private theorem C_coeff {B : ℕ} {t : MvPolynomial τ ℤ} (h : bounded_height_number_field_structure B t) (k : ℕ) :
    bounded_height_number_field_structure B ((C t : Polynomial (MvPolynomial τ ℤ)).coeff k) := by
  rw [coeff_C]
  split_ifs
  exacts [h, zero_polynomial_satisfies_property B]

private theorem leading_coeff_power_division {g : ℕ} (ν : Polynomial (MvPolynomial τ ℤ))
    (hν : ∀ k, bounded_height_number_field_structure g (ν.coeff k)) (hn : 0 < ν.natDegree) (j : ℕ) :
    ∃ q r : Polynomial (MvPolynomial τ ℤ), C ν.leadingCoeff ^ j * X ^ j = q * ν + r ∧
      r.natDegree < ν.natDegree ∧ q.natDegree ≤ j ∧
      ∀ k, bounded_height_number_field_structure (j * (g + 1)) (q.coeff k) ∧ bounded_height_number_field_structure (j * (g + 1)) (r.coeff k) := by
  induction j with
  | zero =>
    refine ⟨0, 1, by simp, by simpa using hn, by simp, fun k => ⟨by simpa using zero_polynomial_satisfies_property 0, ?_⟩⟩
    simpa using C_coeff ((bounded_poly_closure_properties_holds τ τ 0 0 0 0).2.2.2.1 1 (by simp)) k
  | succ j ih =>
    obtain ⟨q, r, hqr, hr, hq, hB⟩ := ih
    set a := ν.leadingCoeff
    set n := ν.natDegree
    set t := r.coeff (n - 1)
    have ha : bounded_height_number_field_structure g a := hν n
    refine ⟨C a * (X * q) + C t, C a * (X * r) - C t * ν, ?_, ?_, ?_, fun k => ?_⟩
    · linear_combination C a * X * hqr
    · have top : ∀ k, n ≤ k → (C a * (X * r) - C t * ν).coeff k = 0 := by
        intro k hk
        obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
        rw [coeff_sub, coeff_C_mul, coeff_C_mul, coeff_X_mul]
        rcases hk.eq_or_lt with h | h
        · rw [show k = n - 1 by omega, Nat.sub_add_cancel hn]
          change a * t - t * a = 0
          ring
        · rw [coeff_eq_zero_of_natDegree_lt (by omega : r.natDegree < k),
            coeff_eq_zero_of_natDegree_lt h]
          ring
      have := natDegree_le_iff_coeff_eq_zero.2 fun k (hk : n - 1 < k) => top k (by omega)
      omega
    · refine (natDegree_add_le _ _).trans (max_le ?_ (by simp))
      refine natDegree_C_mul_le _ _ |>.trans ((natDegree_mul_le).trans ?_)
      have := natDegree_X_le (R := MvPolynomial τ ℤ)
      omega
    · have hj : g + j * (g + 1) + 1 = (j + 1) * (g + 1) := by ring
      rw [← hj, coeff_add, coeff_sub, coeff_C_mul, coeff_C_mul, coeff_C_mul, sub_eq_add_neg]
      refine ⟨height_bound_addition_bound_increases (valuation_mul_ball_containment_transcendence ha (X_mul_coeff                     (fun k => (hB k).1) k))
        (poly_degree_monotone_algebraic_independence_bounding (by omega) (C_coeff (hB (n - 1)).2            k)),
        height_bound_addition_bound_increases (valuation_mul_ball_containment_transcendence ha (X_mul_coeff (fun k                    => (hB k).2) k)) ?_⟩
      exact (bounded_poly_closure_properties_holds τ τ _ 0 _ 0).2.2.2.2.1
        (poly_degree_monotone_algebraic_independence_bounding (by omega) (valuation_mul_ball_containment_transcendence (hB (n - 1)).2 (hν        k)))

theorem division_with_coefficient_bound_conclusion : division_with_coefficient_bound := by
  intro τ g e j ν hν hn poly_subst_rename
  have ha : bounded_height_number_field_structure g ν.leadingCoeff := hν.2 _
  have house_pow_le_pow_house := (bounded_poly_closure_properties_holds τ τ g 0 ν.leadingCoeff 0).2.2.2.2.2.2.2.1 ha
  by_cases hj : j < ν.natDegree
  · refine ⟨0, C ν.leadingCoeff ^ e * X ^ j, by simp, ?_, by simp,
      fun k => ⟨by simpa using zero_polynomial_satisfies_property _, ?_⟩, fun _ => rfl⟩
    · rw [← C_pow]
      exact (natDegree_C_mul_X_pow_le _ _).trans_lt hj
    · rw [← C_pow, coeff_C_mul_X_pow]
      split_ifs
      exacts [poly_degree_monotone_algebraic_independence_bounding (by nlinarith) (house_pow_le_pow_house e), zero_polynomial_satisfies_property _]
  obtain ⟨q, r, hqr, hr, hq, hB⟩ := leading_coeff_power_division ν hν.2 hn j
  have hs : (e - j) * g + j * (g + 1) ≤ e * (g + 1) := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le poly_subst_rename
    rw [Nat.add_sub_cancel_left]
    nlinarith
  refine ⟨C (ν.leadingCoeff ^ (e - j)) * q, C (ν.leadingCoeff ^ (e - j)) * r, ?_,
    (natDegree_C_mul_le _ _).trans_lt hr, (natDegree_C_mul_le _ _).trans hq, fun k => ?_,
    fun h => absurd h hj⟩
  · rw [← pow_sub_mul_pow _ poly_subst_rename, mul_assoc, hqr, C_pow]
    ring
  · simp only [coeff_C_mul]
    exact ⟨poly_degree_monotone_algebraic_independence_bounding hs (valuation_mul_ball_containment_transcendence (house_pow_le_pow_house _) (hB k).1),
      poly_degree_monotone_algebraic_independence_bounding hs (valuation_mul_ball_containment_transcendence (house_pow_le_pow_house _) (hB k).2)⟩

end bounded_height_framework.linear_recurrence_and_polynomial_bounds.algebraic_independence_bounding
