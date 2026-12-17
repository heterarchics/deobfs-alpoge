module
public import Proofs.bivariate_series_derivatives
public import Mathlib.RingTheory.MvPowerSeries.Equiv
public import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.main_result_and_hypothesis_chain
open MvPowerSeries IsLocalRing Finsupp

section Ring
variable {R R' : Type} [CommRing R] [CommRing R']

theorem degree_of_bivariate_finemap (μ : Fin 2 →₀ ℕ) : μ.degree = μ 0 + μ 1 := by rw [degree_eq_sum, Fin.sum_univ_two]

theorem order_le_iff_coeffs_vanish {F : is_adic_power_series_pair R} {T : ℕ} : (T : ℕ∞) ≤ F.order ↔ ∀ μ : Fin 2 →₀ ℕ, μ 0 + μ 1 < T → coeff μ F = 0 :=
  ⟨fun h μ hμ => coeff_of_lt_order (lt_of_lt_of_le (by rw [degree_of_bivariate_finemap]; exact_mod_cast hμ) h),
    fun h => nat_le_order fun μ hμ => h μ (degree_of_bivariate_finemap μ ▸ hμ)⟩

theorem exists_of_x {F : is_adic_power_series_pair R} (h : constantCoeff F = 0) : ∃ A B : is_adic_power_series_pair R, F = X 0 * A + X 1 * B ∧
    (∀ μ, coeff μ A = coeff (μ + single 0 1) F) ∧ ∀ μ, coeff μ B = if μ 0 = 0 then coeff (μ + single 1 1) F else 0 := by
  obtain ⟨A, hA⟩ : ∃ A : is_adic_power_series_pair R, ∀ μ, coeff μ A = coeff (μ + single 0 1) F := ⟨fun μ => coeff (μ + single 0 1) F, fun _ => rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : is_adic_power_series_pair R, ∀ μ, coeff μ B = if μ 0 = 0 then coeff (μ + single 1 1) F else 0 :=
    ⟨fun μ => if μ 0 = 0 then coeff (μ + single 1 1) F else 0, fun _ => rfl⟩
  refine ⟨A, B, MvPowerSeries.ext fun μ => ?_, hA, hB⟩
  rw [map_add, X_def, X_def, coeff_monomial_mul, coeff_monomial_mul, one_mul, one_mul, hA, hB]
  by_cases h₀ : single 0 1 ≤ μ
  · have : μ 0 ≠ 0 := Nat.one_le_iff_ne_zero.1 (single_le_iff.1 h₀)
    simp [h₀, this, tsub_add_cancel_of_le h₀]
  · have e₀ : μ 0 = 0 := by simpa using h₀
    by_cases h₁ : single 1 1 ≤ μ
    · simp [h₀, h₁, e₀, tsub_add_cancel_of_le h₁]
    · obtain rfl : μ = 0 := Finsupp.ext (Fin.forall_fin_two.2 ⟨e₀, by simpa using h₁⟩)
      simpa using h

theorem order_le_iff_in_irreducible_maximal_ideal_power {F : is_adic_power_series_pair R} {T : ℕ} : (T : ℕ∞) ≤ F.order ↔ F ∈ Ideal.span {(X 0 : is_adic_power_series_pair R), X 1} ^ T := by
  induction T generalizing F with
  | zero => simp
  | succ T ih =>
    rw [pow_succ']
    refine ⟨fun h => ?_, fun h => Submodule.mul_induction_on h (fun a ha b hb => ?_) fun a b ha hb =>
      (le_min ha hb).trans min_order_le_add⟩
    · rw [order_le_iff_coeffs_vanish] at h
      obtain ⟨A, B, e, hA, hB⟩ := exists_of_x (F := F) (h 0 T.succ_pos)
      refine e ▸ add_mem (Ideal.mul_mem_mul (Ideal.subset_span (by simp)) (ih.1 (order_le_iff_coeffs_vanish.2 fun μ hμ => ?_)))
        (Ideal.mul_mem_mul (Ideal.subset_span (by simp)) (ih.1 (order_le_iff_coeffs_vanish.2 fun μ hμ => ?_)))
      · exact (hA μ).trans (h _ (by simp; omega))
      · rw [hB, h _ (by simp; omega), ite_self]
    · obtain ⟨c, d, rfl⟩ := Ideal.mem_span_pair.1 ha
      rw [Nat.cast_succ, add_comm]
      exact (add_le_add (one_le_order_iff_constCoeff_eq_zero.2 (by simp)) (ih.2 hb)).trans le_order_mul

theorem maximal_ideal_of_power_series_ring (K : Type) [Field K] : maximalIdeal (is_adic_power_series_pair K) = Ideal.span {X 0, X 1} := by
  ext F
  rw [← pow_one (Ideal.span _), ← order_le_iff_in_irreducible_maximal_ideal_power, Nat.cast_one, one_le_order_iff_constCoeff_eq_zero, mem_maximalIdeal,
    mem_nonunits_iff, isUnit_iff_constantCoeff, isUnit_iff_ne_zero, not_not]

theorem pderiv_commute_iterated_pderiv_height (i j : Fin 2) (F : is_adic_power_series_pair R) : pderiv i (pderiv j F) = pderiv j (pderiv i F) := by
  rcases eq_or_ne i j with rfl | h
  · rfl
  · ext μ
    simp only [coeff_pderiv, Finsupp.add_apply, single_eq_of_ne h, single_eq_of_ne h.symm, add_zero, add_right_comm μ]
    ring

theorem pderiv_mul_2 (i : Fin 2) (a b : is_adic_power_series_pair R) : pderiv i (a * b) = a * pderiv i b + pderiv i a * b := by
  simp only [Derivation.leibniz, smul_eq_mul, mul_comm b]

theorem pderiv_add (i : Fin 2) (a b : is_adic_power_series_pair R) : pderiv i (a + b) = pderiv i a + pderiv i b := map_add _ a b

theorem coeff_iterated_pderiv (i : Fin 2) (k : ℕ) (F : is_adic_power_series_pair R) (μ : Fin 2 →₀ ℕ) :
    coeff μ ((pderiv i)^[k] F) = coeff (μ + single i k) F * ((μ i + 1).ascFactorial k : ℕ) := by
  induction k generalizing F with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, coeff_pderiv, Nat.ascFactorial_succ, single_add, ← add_assoc]
    simp only [Finsupp.add_apply, single_eq_same]
    push_cast
    ring

def map_coeff_addHom (D : R →+ R') : is_adic_power_series_pair R →+ is_adic_power_series_pair R' where
  toFun F := fun μ => D (coeff μ F)
  map_zero' := funext fun _ => D.map_zero
  map_add' _ _ := funext fun _ => D.map_add _ _

theorem coeff_map_coeff_addHom (D : R →+ R') (F : is_adic_power_series_pair R) (μ : Fin 2 →₀ ℕ) : coeff μ (map_coeff_addHom D F) = D (coeff μ F) := rfl

def isDerivation (D : R →+ R) : Prop := ∀ a b, D (a * b) = a * D b + D a * b

theorem isDerivation.map_coeff_addHom {D : R →+ R} (h : isDerivation D) : isDerivation (map_coeff_addHom D) := fun a b => by
  classical
  ext μ
  simp only [coeff_map_coeff_addHom, coeff_mul, map_sum, map_add, h _ _, Finset.sum_add_distrib]

theorem isDerivation.matrix_image_map_mul {D : R →+ R} (h : isDerivation D) {s : Set R} {J : Ideal R} (h₁ : Ideal.span s ≤ J)
    (h₂ : ∀ a ∈ s, D a ∈ J) {a : R} (ha : a ∈ Ideal.span s) : D a ∈ J := by
  induction ha using Submodule.span_induction with
  | mem a ha => exact h₂ a ha
  | zero => simp
  | add a b _ _ ha hb => exact D.map_add a b ▸ J.add_mem ha hb
  | smul c a ha ih => exact (h c a).symm ▸ J.add_mem (J.mul_mem_left _ ih) (J.mul_mem_left _ (h₁ ha))

theorem isDerivation.pow {D : R →+ R} (h : isDerivation D) (x : R) (n : ℕ) : D (x ^ (n + 1)) = (n + 1 : ℕ) * x ^ n * D x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, h, ih]
    push_cast
    ring

theorem isDerivation.isDerivation_radical {D : R →+ R} (h : isDerivation D) (unit : ∀ n : ℕ, IsUnit ((n + 1 : ℕ) : R)) {J : Ideal R}
    (left_kernel_of_one_minus_eps : ∀ a ∈ J, D a ∈ J) {x : R} (hx : x ∈ J.radical) : D x ∈ J.radical := by
  obtain ⟨n, hn⟩ := hx
  suffices ∀ n m, x ^ n * D x ^ (m + 1) ∈ J → D x ∈ J.radical from this n 0 (J.mul_mem_right _ hn)
  intro n
  induction n with
  | zero => exact fun m hm => ⟨m + 1, by simpa using hm⟩
  | succ n ih =>
    refine fun m hm => ih (m + 2) ((J.unit_mul_mem_iff_mem (unit n)).1 ?_)
    have := J.sub_mem (J.mul_mem_left (D x) (left_kernel_of_one_minus_eps _ hm)) (J.mul_mem_left ((m + 1 : ℕ) * D (D x)) hm)
    rw [h, h.pow, h.pow] at this
    convert this using 1
    ring
end Ring

def pderiv_addMonoidHom (i : Fin 2) : is_adic_power_series_pair ℂ →+ is_adic_power_series_pair ℂ := (pderiv i : Derivation ℂ (is_adic_power_series_pair ℂ) (is_adic_power_series_pair ℂ)).toLinearMap.toAddMonoidHom

theorem pderiv_addMonoidHom_apply (i : Fin 2) (F : is_adic_power_series_pair ℂ) : pderiv_addMonoidHom i F = pderiv i F := rfl

theorem pderiv_isDerivation (i : Fin 2) : isDerivation (pderiv_addMonoidHom i) := pderiv_mul_2 i

theorem pderiv_comm_monomial (i : Fin 2) (μ : Fin 2 →₀ ℕ) (F : is_adic_power_series_pair ℂ) :
    pderiv i (iterated_partial_derivative μ F) = iterated_partial_derivative μ (pderiv i F) := by
  rw [iterated_partial_derivative, iterated_partial_derivative, (Function.Commute.iterate_right (pderiv_commute_iterated_pderiv_height i 0) _).eq,
    (Function.Commute.iterate_right (pderiv_commute_iterated_pderiv_height i 1) _).eq]

theorem monomial_single_pderiv (i : Fin 2) (μ : Fin 2 →₀ ℕ) (F : is_adic_power_series_pair ℂ) :
    iterated_partial_derivative (μ + single i 1) F = pderiv i (iterated_partial_derivative μ F) := by
  revert i
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · simp [iterated_partial_derivative, Function.iterate_succ_apply', -Function.iterate_succ]
  · rw [pderiv_comm_monomial]
    simp [iterated_partial_derivative]

theorem fin_two_finsupp_induction {P : (Fin 2 →₀ ℕ) → Prop} (h₀ : P 0) (h : ∀ μ i, P μ → P (μ + single i 1)) (μ : Fin 2 →₀ ℕ) : P μ := by
  have step : ∀ ν i k, P ν → P (ν + single i k) := fun ν i k hν => by
    induction k with
    | zero => simpa using hν
    | succ k ih => rw [single_add, ← add_assoc]; exact h _ _ ih
  have := step _ 1 (μ 1) (step 0 0 (μ 0) h₀)
  rwa [show 0 + single 0 (μ 0) + single 1 (μ 1) = μ from Finsupp.ext (Fin.forall_fin_two.2 (by simp))] at this

theorem coeff_shift_eq_factorial_smul (μ : Fin 2 →₀ ℕ) (F : is_adic_power_series_pair ℂ) :
    coeff μ (shift F) = (((μ 0).factorial * (μ 1).factorial : ℕ) : ℂ)⁻¹ • iterated_partial_derivative μ F := rfl

theorem constant_coeff_shift_eq_self (F : is_adic_power_series_pair ℂ) : constantCoeff (shift F) = F := by
  simp [← coeff_zero_eq_constantCoeff_apply, coeff_shift_eq_factorial_smul, iterated_partial_derivative]

theorem mul_vec_shift_eq_shift_pderiv (i : Fin 2) (F : is_adic_power_series_pair ℂ) : map_coeff_addHom (pderiv_addMonoidHom i) (shift F) = shift (pderiv i F) := by
  refine MvPowerSeries.ext fun μ => ?_
  rw [coeff_map_coeff_addHom, coeff_shift_eq_factorial_smul, coeff_shift_eq_factorial_smul, pderiv_addMonoidHom_apply, Derivation.map_smul, pderiv_comm_monomial]

theorem pderiv_shift_eq_mul_vec_shift (i : Fin 2) (F : is_adic_power_series_pair ℂ) : pderiv i (shift F) = map_coeff_addHom (pderiv_addMonoidHom i) (shift F) := by
  refine MvPowerSeries.ext fun μ => ?_
  have e : ((μ + single i 1 : Fin 2 →₀ ℕ) 0).factorial * ((μ + single i 1 : Fin 2 →₀ ℕ) 1).factorial =
      (μ i + 1) * ((μ 0).factorial * (μ 1).factorial) := by
    revert i
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;> simp [Nat.factorial_succ] <;> ring
  rw [coeff_pderiv, coeff_map_coeff_addHom, coeff_shift_eq_factorial_smul, coeff_shift_eq_factorial_smul, pderiv_addMonoidHom_apply, Derivation.map_smul, monomial_single_pderiv, e,
    ← Nat.cast_succ, mul_comm, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, Nat.cast_mul (_ + 1), mul_inv,
    mul_inv_cancel_left₀ (Nat.cast_ne_zero.2 (μ i).succ_ne_zero)]

theorem shift_constant_coeff_inverse {y : is_adic_power_series_pair (is_adic_power_series_pair ℂ)} (h : ∀ i, pderiv i y = map_coeff_addHom (pderiv_addMonoidHom i) y) : shift (constantCoeff y) = y := by
  refine MvPowerSeries.ext (fin_two_finsupp_induction (by simp [constant_coeff_shift_eq_self]) fun μ i ih => ?_)
  have : ((μ i : is_adic_power_series_pair ℂ) + 1) ≠ 0 := fun e => by
    have := congrArg constantCoeff e
    simp only [map_add, map_natCast, map_one, map_zero] at this
    exact Nat.cast_add_one_ne_zero _ this
  refine mul_right_cancel₀ this ?_
  rw [← coeff_pderiv, ← coeff_pderiv, h, pderiv_shift_eq_mul_vec_shift, coeff_map_coeff_addHom, coeff_map_coeff_addHom, ih]

def shift_ring_hom : is_adic_power_series_pair ℂ →+* is_adic_power_series_pair (is_adic_power_series_pair ℂ) := RingHom.mk'
  { toFun := shift
    map_one' := (congrArg shift (map_one _).symm).trans (shift_constant_coeff_inverse fun i => by
      have := (pderiv_isDerivation i).map_coeff_addHom 1 1
      rw [one_mul, one_mul, mul_one, left_eq_add] at this
      rw [this, pderiv_one])
    map_mul' := fun a b => by
      rw [← shift_constant_coeff_inverse (y := shift a * shift b) fun i => by
        rw [(pderiv_isDerivation i).map_coeff_addHom, pderiv_mul_2, pderiv_shift_eq_mul_vec_shift, pderiv_shift_eq_mul_vec_shift], map_mul, constant_coeff_shift_eq_self,
        constant_coeff_shift_eq_self] }
  fun a b => by
    change shift _ = shift a + shift b
    rw [← shift_constant_coeff_inverse (y := shift a + shift b) fun i => by rw [pderiv_add, map_add, pderiv_shift_eq_mul_vec_shift, pderiv_shift_eq_mul_vec_shift], map_add,
      constant_coeff_shift_eq_self, constant_coeff_shift_eq_self]

theorem constant_coeff_eq_factorial_coeff (μ : Fin 2 →₀ ℕ) (F : is_adic_power_series_pair ℂ) :
    constantCoeff (iterated_partial_derivative μ F) = coeff μ F * ((μ 1).factorial * (μ 0).factorial : ℕ) := by
  rw [← coeff_zero_eq_constantCoeff_apply, iterated_partial_derivative, coeff_iterated_pderiv, coeff_iterated_pderiv,
    show 0 + single 0 (μ 0) + single 1 (μ 1) = μ from Finsupp.ext (Fin.forall_fin_two.2 (by simp))]
  simp [Nat.one_ascFactorial, mul_assoc]

theorem inst_main_result_and_hypothesis_chain : order_characterization := by
  refine fun F T => ⟨⟨fun h v k hk => ?_, fun h => order_le_iff_coeffs_vanish.2 fun μ hμ => ?_⟩, maximal_ideal_of_power_series_ring ℂ ▸ order_le_iff_in_irreducible_maximal_ideal_power⟩
  · induction k generalizing F T with
    | zero => exact order_le_iff_coeffs_vanish.1 h 0 hk
    | succ k ih =>
      refine ih (edge_point v F) (T - 1) (order_le_iff_coeffs_vanish.2 fun μ hμ => ?_) (by omega)
      simp only [edge_point, Fin.sum_univ_two, map_add, map_smul, coeff_pderiv]
      rw [order_le_iff_coeffs_vanish.1 h _ (by simp; omega), order_le_iff_coeffs_vanish.1 h _ (by simp; omega)]
      simp
  · let D : Fin 2 → Module.End ℂ (is_adic_power_series_pair ℂ) := fun i => (pderiv i : Derivation ℂ (is_adic_power_series_pair ℂ) (is_adic_power_series_pair ℂ)).toLinearMap
    let P : Polynomial ℂ := ∑ j ∈ Finset.range (μ 0 + μ 1 + 1), Polynomial.monomial j
      (((μ 0 + μ 1).choose j : ℂ) * constantCoeff ((pderiv 0)^[j] ((pderiv 1)^[μ 0 + μ 1 - j] F)))
    have hP : P = 0 := Polynomial.funext fun t => by
      have c : Commute (t • D 0) (D 1) := Commute.smul_left (LinearMap.ext (pderiv_commute_iterated_pderiv_height 0 1)) t
      have e : edge_point ![t, 1] = (t • D 0 + D 1 :) := funext fun G => by simp [edge_point, D]
      have := h ![t, 1] _ hμ
      rw [e, ← Module.End.pow_apply, c.add_pow, LinearMap.sum_apply, map_sum] at this
      rw [Polynomial.eval_zero, ← this, Polynomial.eval_finset_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Polynomial.eval_monomial, ← Nat.cast_comm, smul_pow, Module.End.mul_apply, Module.End.natCast_apply, map_nsmul,
        Module.End.mul_apply, LinearMap.smul_apply, Module.End.pow_apply, Module.End.pow_apply, smul_eq_C_mul, map_mul,
        constantCoeff_C, nsmul_eq_mul, mul_assoc, mul_comm _ (t ^ j)]
      rfl
    have := congrArg (Polynomial.coeff · (μ 0)) hP
    simp only [P, Polynomial.finset_sum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq', Finset.mem_range,
      show μ 0 < μ 0 + μ 1 + 1 by omega, if_true, Nat.add_sub_cancel_left, Polynomial.coeff_zero] at this
    have h₂ := (mul_eq_zero.1 this).resolve_left (Nat.cast_ne_zero.2 (Nat.choose_pos (Nat.le_add_right _ _)).ne')
    exact (mul_eq_zero.1 ((constant_coeff_eq_factorial_coeff μ F).symm.trans h₂)).resolve_right (Nat.cast_ne_zero.2 (by positivity))

end valuation_height_bounds_4.main_result_and_hypothesis_chain
