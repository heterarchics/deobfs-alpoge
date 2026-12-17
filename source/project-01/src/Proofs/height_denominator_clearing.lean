import Proofs.roth_theorem_height_bound
import Proofs.size_tower_growth_bounds
import Proofs.height_exponential_bounds
import Proofs.polynomial_l1_norm_height

noncomputable section
namespace bounded_height_framework_2.V.height_bound_roth_theorem
open MvPolynomial
open bounded_height_framework_2.height_bound_implications.algebraic_height_bounds_3 (choice_admissibility mv_polynomial_coefficient_sum_abs)
open diophantine_approximation_height_bounds (ht)
open Fintype (card)

namespace height_bounds_and_denominator_clearing

theorem size_succ_succ_eq_pow4 (L : ℕ) : size (L + 2) = size L ^ 4 := by
  unfold size
  rw [pow_add, pow_mul]
  norm_num

theorem nat_poly_bound_height_bounds_and_denominator_clearing {N : ℕ} (hN : 2 ≤ N) : N + N * (N + N * N) ≤ N ^ 4 := by
  have h1 : N * N ≥ 2 * N := by nlinarith
  have h2 : N * N * N ≥ 2 * (N * N) := by nlinarith
  have h3 : N * N * N * N ≥ 2 * (N * N * N) := by nlinarith
  have h4 : N ^ 4 = N * N * N * N := by ring
  nlinarith

theorem rat_mul_nat_is_int {x : ℚ} {n : ℕ} (h : x.den ∣ n) : ∃ m : ℤ, x * n = m := by
  obtain ⟨k, rfl⟩ := h
  exact ⟨x.num * k, by push_cast; rw [← mul_assoc, Rat.mul_den_eq_num]⟩

theorem rat_mul_nat_abs_bound {x : ℚ} {n : ℕ} {m : ℤ} (h : x * n = m) : m.natAbs ≤ x.num.natAbs * n := by
  have hden : (1 : ℚ) ≤ x.den := by exact_mod_cast x.den_pos
  have hnum : |x| * x.den = |(x.num : ℚ)| := by
    rw [← Rat.mul_den_eq_num, abs_mul, Nat.abs_cast]
  have hx : |x| ≤ |(x.num : ℚ)| := by
    rw [← hnum]; exact le_mul_of_one_le_right (abs_nonneg x) hden
  have hq : (m.natAbs : ℚ) ≤ (x.num.natAbs : ℚ) * n := by
    rw [Nat.cast_natAbs, Nat.cast_natAbs, Int.cast_abs, Int.cast_abs, ← h, abs_mul, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg n)
  exact_mod_cast hq

theorem mvpoly_const_height_bound {σ : Type} {X b : ℕ} (hb : 1 ≤ b) (m : ℤ) (hm : m.natAbs ≤ X ^ b) (i : σ) :
    choice_admissibility X b (C m * MvPolynomial.X i : MvPolynomial σ ℤ) := by
  refine ⟨?_, ?_⟩
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, totalDegree_X]
    omega
  · refine (bounded_height_framework_2.height_bound_implications.algebraic_height_bounds_3.mv_polynomial_l1_norm_mul_le _ _).trans ?_
    rw [show (C m : MvPolynomial σ ℤ) = monomial 0 m from rfl,
      show (MvPolynomial.X i : MvPolynomial σ ℤ) = monomial (Finsupp.single i 1) 1 from rfl,
      bounded_height_framework_2.height_bound_implications.algebraic_height_bounds_3.mv_polynomial_l1_norm_monomial, bounded_height_framework_2.height_bound_implications.algebraic_height_bounds_3.mv_polynomial_l1_norm_monomial]
    simpa using hm

theorem germ_size_condition {F : Type} [Field F] [CharZero F] (𝒢 : Germ F) {X L D : ℕ} (hD : 0 < D)
    (hDX : D + 1 ≤ X ^ size L) : 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X L (D : 𝒢.K)⁻¹ := by
  have prod_ne_zero_3 : (D : 𝒢.K) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  refine ⟨𝒢.isLocal _ (natCast_mem _ D) ?_, ?_⟩
  · rw [val_nat]; exact Nat.cast_ne_zero.mpr hD.ne'
  refine ⟨C (D : ℤ) * MvPolynomial.X none - 1, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro h
    have := congrArg (aeval fun _ : Option (Fin 𝒢.s) => (0 : ℚ)) h
    simp at this
  · refine (totalDegree_sub _ _).trans (max_le ((totalDegree_mul _ _).trans ?_) ?_)
    · rw [totalDegree_C, totalDegree_X]; have := floor_exp_lower_bound L; omega
    · rw [totalDegree_one]; exact Nat.zero_le _
  · rw [sub_eq_add_neg]
    refine (bounded_height_framework_2.height_bound_implications.algebraic_height_bounds_3.mv_polynomial_l1_norm_add_le _ _).trans ?_
    rw [bounded_height_framework_2.height_bound_implications.algebraic_height_bounds_3.mv_polynomial_l1_norm_neg, bounded_height_framework_2.height_bound_implications.algebraic_height_bounds_3.max_coeff_one_polynomial_l1_norm_height]
    refine le_trans (Nat.add_le_add_right ((mvpoly_const_height_bound (X := D) le_rfl (D : ℤ) (by simp)
      (none : Option (Fin 𝒢.s))).2) 1) ?_
    simpa using hDX
  · simp [mul_inv_cancel₀ prod_ne_zero_3]

theorem aeval_split_sum_elim {K γ ι : Type} [Field K] [CharZero K] (c : γ → ℚ) (y : ι → K) {D : ℕ} (hD : D ≠ 0)
    (m : γ → ℤ) (hm : ∀ k, c k * D = m k) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    ring_hom_from_pq (algebraMap ℚ K ∘ c) y P = aeval (fun o : Option ι => o.elim (D : K)⁻¹ y)
      (aeval (Sum.elim (fun k => C (m k) * MvPolynomial.X none) fun i => MvPolynomial.X (some i)) P) := by
  have prod_ne_zero_3 : (D : K) ≠ 0 := Nat.cast_ne_zero.mpr hD
  have e : ring_hom_from_pq (algebraMap ℚ K ∘ c) y P = aeval (Sum.elim (algebraMap ℚ K ∘ c) y) P := by
    simp only [ring_hom_from_pq, coe_eval₂Hom, aeval_def, algebraMap_int_eq]
  rw [e]
  change _ = aeval _ (bind₁ _ P)
  rw [aeval_bind₁]
  refine congrArg (fun f => aeval f P) (funext fun v => ?_)
  rcases v with k | i
  · have h1 : algebraMap ℚ K (c k) = (m k : K) * (D : K)⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq₀ prod_ne_zero_3]
      have h2 := congrArg (algebraMap ℚ K) (hm k)
      rwa [map_mul, map_natCast, map_intCast] at h2
    simp only [Sum.elim_inl, Function.comp_apply]
    rw [h1, map_mul, aeval_C, aeval_X]
    rfl
  · simp only [Sum.elim_inr]
    rw [aeval_X]
    rfl

theorem rat_log_height_bound {x : ℚ} {X N : ℕ} (hX : 1 ≤ X) (h : ht x ≤ N * Real.log X) :
    x.num.natAbs ≤ X ^ N ∧ x.den ≤ X ^ N := by
  have he : Real.exp (N * Real.log X) = (X : ℝ) ^ N := by
    rw [Real.exp_nat_mul, Real.exp_log (by exact_mod_cast (show 0 < X by omega))]
  have hb := height_exponential_and_tower_bounds.height_bound_exp x h
  rw [he] at hb
  exact ⟨by exact_mod_cast hb.1, by exact_mod_cast hb.2⟩

theorem nat_linear_inequality {L t v : ℕ} (ht : 1000 ≤ t) (ratio_le_sum_cross : 1000 * t ≤ v) : L + 2 + (t + 1000) ≤ L + v := by
  have h1 : t + 1002 ≤ 1000 * t := by
    have : 2 * t ≤ 1000 * t := Nat.mul_le_mul_right t (by norm_num)
    linarith
  linarith

theorem tower_function_inequality_height_bounds_and_denominator_clearing (L a : ℕ) : L + 2 + threshold_power (a + 1) 1 ≤ L + threshold_power a 2 := by
  have h1 : threshold_power (a + 1) 1 = 1000 * (a + 2) := by simp [threshold_power]
  have h2 : threshold_power a 2 = 1000 * (a + 1) * (1000 * (a + 1)) := by simp [threshold_power, sq]
  rw [h1, h2, show 1000 * (a + 2) = 1000 * (a + 1) + 1000 by ring]
  have flat_subproperty_from_valuation_separation : 1000 ≤ 1000 * (a + 1) := Nat.le_mul_of_pos_right 1000 (Nat.succ_pos a)
  exact nat_linear_inequality flat_subproperty_from_valuation_separation (Nat.mul_le_mul_right _ flat_subproperty_from_valuation_separation)

end height_bounds_and_denominator_clearing

open height_bounds_and_denominator_clearing in
theorem main_result_height_bound_roth_theorem_3 : height_bounds_and_denominator_clearing := by
  intro h_closed_bound F γ ι _ _ _ _ 𝒢 a X L c y P hs h_a_le_l hX hι hγ hc hy hP
  classical
  have hX1 : 1 ≤ X := by omega
  have hN2 : 2 ≤ size L := floor_exp_lower_bound L
  set N := size L with hN
  set D : ℕ := ∏ k, (c k).den
  have discriminant_pos : 0 < D := Finset.prod_pos fun k _ => (c k).den_pos
  have hnd : ∀ k, (c k).num.natAbs ≤ X ^ N ∧ (c k).den ≤ X ^ N := fun k => rat_log_height_bound hX1 (hc k)
  have h_obtain_mid : D ≤ X ^ (N * N) := by
    calc D ≤ ∏ _k : γ, X ^ N := Finset.prod_le_prod fun k _ => (hnd k).2
      _ = (X ^ N) ^ card γ := by rw [Finset.prod_const, Finset.card_univ]
      _ ≤ (X ^ N) ^ N := Nat.pow_le_pow_right (Nat.one_le_pow _ _ (by omega)) hγ
      _ = X ^ (N * N) := by rw [← pow_mul]
  choose m hm using fun k => rat_mul_nat_is_int
    (Finset.dvd_prod_of_mem (fun k => (c k).den) (Finset.mem_univ k) : (c k).den ∣ D)
  have remainder_bound : ∀ k, (m k).natAbs ≤ X ^ (N + N * N) := fun k => by
    calc (m k).natAbs ≤ (c k).num.natAbs * D := rat_mul_nat_abs_bound (hm k)
      _ ≤ X ^ N * X ^ (N * N) := Nat.mul_le_mul (hnd k).1 h_obtain_mid
      _ = X ^ (N + N * N) := by rw [pow_add]
  set Q : γ ⊕ ι → MvPolynomial (Option ι) ℤ :=
    Sum.elim (fun k => C (m k) * MvPolynomial.X none) fun i => MvPolynomial.X (some i)
  have hb : 1 ≤ N + N * N := by omega
  have hQs : ∀ v, choice_admissibility X (N + N * N) (Q v) := by
    rintro (k | i)
    · exact mvpoly_const_height_bound hb (m k) (remainder_bound k) none
    · exact monotone_in_Y_bound hX1 le_rfl hb (bounded_poly_X hX1 (some i))
  have hPs : choice_admissibility X N P := ⟨hP.1, hP.2.trans (Nat.pow_le_pow_left hX N)⟩
  have hR : choice_admissibility X (N + N * (N + N * N)) (aeval Q P) :=
    (bounded_height_framework_2.height_bound_implications.algebraic_height_bounds_3.multivariate_polynomial_height_axioms_hold (γ ⊕ ι) X N (N + N * N) P 0 hX).2.2.2.2.2 (Option ι) Q hPs hQs
  have hR' : choice_admissibility X (size (L + 2)) (aeval Q P) :=
    monotone_in_Y_bound hX1 le_rfl (by rw [size_succ_succ_eq_pow4, ← hN]; exact nat_poly_bound_height_bounds_and_denominator_clearing hN2) hR
  have hDX : D + 1 ≤ X ^ size (L + 2) := by
    have h1 : X ^ (N * N) + 1 ≤ X ^ (N * N + 1) := by
      rw [pow_succ]
      have : 1 ≤ X ^ (N * N) := Nat.one_le_pow _ _ (by omega)
      nlinarith
    have h2 : N * N + 1 ≤ size (L + 2) := by
      rw [size_succ_succ_eq_pow4, ← hN]
      have := nat_poly_bound_height_bounds_and_denominator_clearing hN2
      nlinarith
    calc D + 1 ≤ X ^ (N * N) + 1 := Nat.add_le_add_right h_obtain_mid 1
      _ ≤ X ^ (N * N + 1) := h1
      _ ≤ X ^ size (L + 2) := Nat.pow_le_pow_right (by omega) h2
  have hw : ∀ o : Option ι, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X (L + 2) (o.elim (D : 𝒢.K)⁻¹ y) := by
    rintro (_ | i)
    · exact germ_size_condition 𝒢 discriminant_pos hDX
    · exact 𝒢.germ_monotone_in_L hX1 le_rfl (by omega) (hy i)
  have hcard : card (Option ι) ≤ 2 ^ (a + 1) := by
    rw [Fintype.card_option]
    have := @Nat.lt_two_pow_self (a + 1)
    omega
  have coefficients_realizable_as_mvpolynomials := (h_closed_bound F 𝒢 (a + 1) X (L + 2)).2.2.2.1 (Option ι) (fun o => o.elim (D : 𝒢.K)⁻¹ y) (aeval Q P)
    (by omega) (by omega) hX hcard hw hR'
  rw [aeval_split_sum_elim c y discriminant_pos.ne' m hm P]
  refine 𝒢.germ_monotone_in_L hX1 le_rfl ?_ coefficients_realizable_as_mvpolynomials
  exact tower_function_inequality_height_bounds_and_denominator_clearing L a

end bounded_height_framework_2.V.height_bound_roth_theorem
