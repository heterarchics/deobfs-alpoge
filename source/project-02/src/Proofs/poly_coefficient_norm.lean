module
public import Proofs.transcendence_degree_height_2

@[expose] public section

noncomputable section
namespace bounded_height_framework.transcendence_degree_height_bounds
open MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.height_bound_valuation_framework

namespace derivation_nonvanishing_bound

section Norm
variable {σ τ : Type}

private def sum_abs_coeffs_bounded_complexity_framework (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem nat_abs_sum_eq_finset_sum_number_field_approximation_and_witt_vectors {P : MvPolynomial σ ℤ} {S : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ S) : sum_abs_coeffs_bounded_complexity_framework P = ∑ m ∈ S, (P.coeff m).natAbs := by
  refine Finset.sum_subset h fun m _ hm => ?_
  rw [mem_support_iff, not_not] at hm
  rw [hm, Int.natAbs_zero]

private theorem nat_abs_sum_add_le_number_field_approximation_and_witt_vectors (P Q : MvPolynomial σ ℤ) :
    sum_abs_coeffs_bounded_complexity_framework (P + Q) ≤ sum_abs_coeffs_bounded_complexity_framework P + sum_abs_coeffs_bounded_complexity_framework Q := by
  classical
  rw [nat_abs_sum_eq_finset_sum_number_field_approximation_and_witt_vectors (support_add (p := P) (q := Q)),
    nat_abs_sum_eq_finset_sum_number_field_approximation_and_witt_vectors (Finset.subset_union_left (s₂ := Q.support)),
    nat_abs_sum_eq_finset_sum_number_field_approximation_and_witt_vectors (Finset.subset_union_right (s₁ := P.support)),
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by simpa using Int.natAbs_add_le (P.coeff m) (Q.coeff m)

private theorem height_monomial_le_coeff_natAbs (m : σ →₀ ℕ) (c : ℤ) :
    sum_abs_coeffs_bounded_complexity_framework (monomial m c) = c.natAbs := by
  classical
  unfold sum_abs_coeffs_bounded_complexity_framework
  rw [support_monomial]
  split_ifs with h
  · simp [h]
  · simp [coeff_monomial]

private theorem sum_le_algebraic_independence_bounding {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    sum_abs_coeffs_bounded_complexity_framework (∑ j ∈ s, f j) ≤ ∑ j ∈ s, sum_abs_coeffs_bounded_complexity_framework (f j) := by
  classical
  refine Finset.induction_on s (by simp [sum_abs_coeffs_bounded_complexity_framework]) fun a s ha ih => ?_
  rw [Finset.sum_insert ha, Finset.sum_insert ha]
  exact (nat_abs_sum_add_le_number_field_approximation_and_witt_vectors _ _).trans (Nat.add_le_add_left ih _)

private theorem le_finsum_of_finsupp (m : σ →₀ ℕ) (i : σ) : m i ≤ m.sum fun _ e => e := by
  have hg : m = Finsupp.single i (m i) + (m - Finsupp.single i (m i)) :=
    (add_tsub_cancel_of_le (Finsupp.single_le_iff.mpr le_rfl)).symm
  conv_rhs => rw [hg]
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
  exact Nat.le_add_right _ _

private theorem monomial_totalDegree_le_finsum (m : σ →₀ ℕ) (c : ℤ) :
    (monomial m c).totalDegree ≤ m.sum fun _ e => e := by
  by_cases hc : c = 0
  · simp [hc]
  · rw [totalDegree_monomial _ hc]

private theorem height_rename_injective_number_field_approximation_and_witt_vectors (f : σ → τ) {g : ℕ} {P : MvPolynomial σ ℤ} (hP : bounded_height_number_field_structure g P) :
    bounded_height_number_field_structure g (rename f P) := by
  refine ⟨(totalDegree_rename_le f P).trans hP.1, le_trans ?_ hP.2⟩
  change sum_abs_coeffs_bounded_complexity_framework (rename f P) ≤ sum_abs_coeffs_bounded_complexity_framework P
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (sum_le_algebraic_independence_bounding _ _).trans (le_of_eq (Finset.sum_congr rfl fun m _ => ?_))
  rw [rename_monomial, height_monomial_le_coeff_natAbs]

private theorem pderiv_degree_and_natAbs_bound (P : MvPolynomial σ ℤ) (i : σ) :
    (pderiv i P).totalDegree ≤ P.totalDegree - 1 ∧ sum_abs_coeffs_bounded_complexity_framework (pderiv i P) ≤ P.totalDegree * sum_abs_coeffs_bounded_complexity_framework P := by
  have hsum : pderiv i P =
      ∑ m ∈ P.support, monomial (m - Finsupp.single i 1) (P.coeff m * (m i : ℤ)) := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
    exact Finset.sum_congr rfl fun m _ => pderiv_monomial
  rw [hsum]
  constructor
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
    by_cases h0 : m i = 0
    · simp [h0]
    · refine (monomial_totalDegree_le_finsum _ _).trans ?_
      have hle : Finsupp.single i 1 ≤ m := Finsupp.single_le_iff.mpr (by omega)
      have total_coeff_degree : ((m - Finsupp.single i 1).sum fun _ e => e) + 1 = m.sum fun _ e => e := by
        conv_rhs => rw [← tsub_add_cancel_of_le hle]
        rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
      have := le_totalDegree hm
      omega
  · refine (sum_le_algebraic_independence_bounding _ _).trans ?_
    calc ∑ m ∈ P.support, sum_abs_coeffs_bounded_complexity_framework (monomial (m - Finsupp.single i 1) (P.coeff m * (m i : ℤ)))
        ≤ ∑ m ∈ P.support, (P.coeff m).natAbs * P.totalDegree := by
          refine Finset.sum_le_sum fun m hm => ?_
          rw [height_monomial_le_coeff_natAbs, Int.natAbs_mul, Int.natAbs_natCast]
          exact Nat.mul_le_mul_left _ ((le_finsum_of_finsupp m i).trans (le_totalDegree hm))
      _ = P.totalDegree * sum_abs_coeffs_bounded_complexity_framework P := by rw [sum_abs_coeffs_bounded_complexity_framework, ← Finset.sum_mul, mul_comm]

private theorem iterated_pderiv_degree_and_coefficient_norm_bound (P : MvPolynomial σ ℤ) (i : σ) {d c : ℕ} (hd : P.totalDegree ≤ d)
    (hc : sum_abs_coeffs_bounded_complexity_framework P ≤ c) (l : ℕ) :
    ((fun Q => pderiv i Q)^[l] P).totalDegree ≤ d - l ∧
      sum_abs_coeffs_bounded_complexity_framework ((fun Q => pderiv i Q)^[l] P) ≤ d.descFactorial l * c := by
  induction l with
  | zero => simpa using ⟨hd, hc⟩
  | succ l ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨h₁, h₂⟩ := pderiv_degree_and_natAbs_bound ((fun Q => pderiv i Q)^[l] P) i
    refine ⟨h₁.trans (by omega), h₂.trans ?_⟩
    rw [Nat.descFactorial_succ, mul_assoc]
    exact Nat.mul_le_mul (by omega) ih.2

private theorem iterated_pderiv_degree_bound_growth {s : ℕ} {P : MvPolynomial σ ℤ} (hP : bounded_height_number_field_structure s P) (i : σ) (l : ℕ) :
    bounded_height_number_field_structure (s * s + s) ((fun Q => pderiv i Q)^[l] P) := by
  obtain ⟨h₁, h₂⟩ := iterated_pderiv_degree_and_coefficient_norm_bound P i (c := 2 ^ s) hP.1 hP.2 l
  refine ⟨h₁.trans (by omega), h₂.trans ?_⟩
  rw [pow_add]
  refine Nat.mul_le_mul_right _ ?_
  rcases lt_or_ge s l with h | h
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr h]
    exact Nat.zero_le _
  · calc s.descFactorial l ≤ s ^ l := Nat.descFactorial_le_pow s l
      _ ≤ (2 ^ s) ^ l := Nat.pow_le_pow_left Nat.lt_two_pow_self.le l
      _ ≤ (2 ^ s) ^ s := Nat.pow_le_pow_right (Nat.two_pow_pos s) h
      _ = 2 ^ (s * s) := (pow_mul 2 s s).symm

end Norm

section auxiliary_system_monotonicity
variable {M : Type} [Field M] [CharZero M]

private theorem derivation_option_polynomial_evaluation {ι : Type} [Fintype ι] (D : Derivation ℚ M M) (f : ι → M) (P : MvPolynomial ι ℤ) :
    D (aeval f P) = ∑ k, aeval f (pderiv k P) * D (f k) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p j hp =>
    have hs : ∑ k, aeval f (p * pderiv k (X j)) * D (f k) = aeval f p * D (f j) := by
      rw [Finset.sum_eq_single j (fun k _ hk => by rw [pderiv_X_of_ne (Ne.symm hk)]; simp)
        (fun h => absurd (Finset.mem_univ j) h)]
      simp
    calc D (aeval f (p * X j)) = aeval f p * D (f j) + f j * D (aeval f p) := by
          rw [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      _ = _ := by
          rw [hp, ← hs, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [pderiv_mul]
          simp only [map_add, map_mul, aeval_X]
          ring

private theorem derivation_aeval_equals_pderiv_aeval {n : ℕ} {D : Fin n → Derivation ℚ M M} {t : Fin n → M} (hD : dual_derivations_lift_preservation_main_theorems D t)
    (j : Fin n) (P : MvPolynomial (Fin n) ℤ) : D j (aeval t P) = aeval t (pderiv j P) := by
  rw [derivation_option_polynomial_evaluation, Finset.sum_eq_single j (fun k _ hk => by rw [hD j k, if_neg (Ne.symm hk), mul_zero])
    (fun h => absurd (Finset.mem_univ j) h), hD j j, if_pos rfl, mul_one]

private theorem derivation_vanishes_on_algebraic_polynomial_coefficient_norm_and_derivations (D : Derivation ℚ M M) (A : Subalgebra ℚ M)
    (hA : ∀ a ∈ A, D a = 0) {x : M} (hx : IsAlgebraic A x) : D x = 0 := by
  classical
  have key : ∀ q : Polynomial A,
      D (Polynomial.aeval x q) = Polynomial.aeval x (Polynomial.derivative q) * D x := by
    intro q
    induction q using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, hp, hq, add_mul]
    | monomial k c =>
      have hc : D (algebraMap A M c) = 0 := hA _ c.2
      rw [Polynomial.aeval_monomial, Polynomial.derivative_monomial, Polynomial.aeval_monomial,
        Derivation.leibniz, Derivation.leibniz_pow, hc, smul_zero, add_zero]
      simp only [smul_eq_mul, nsmul_eq_mul, map_mul, map_natCast]
      ring
  obtain ⟨q, zero_character_bounded_denominator, hq⟩ := hx
  by_contra rep_zero_witness
  have ex : ∃ d, ∃ q : Polynomial A, q ≠ 0 ∧ Polynomial.aeval x q = 0 ∧ q.natDegree = d :=
    ⟨_, q, zero_character_bounded_denominator, hq, rfl⟩
  obtain ⟨r, hr0, hr, hrd⟩ := Nat.find_spec ex
  have homogeneous_poly_deriv_at_zero : Polynomial.aeval x (Polynomial.derivative r) = 0 := by
    have h := key r
    rw [hr, map_zero] at h
    exact (mul_eq_zero.1 h.symm).resolve_right rep_zero_witness
  by_cases h0 : r.natDegree = 0
  · rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.aeval_C] at hr
    have hc : r.coeff 0 = 0 := Subtype.ext hr
    exact hr0 (by rw [Polynomial.eq_C_of_natDegree_eq_zero h0, hc, map_zero])
  · have kernel_nonzero : Polynomial.derivative r ≠ 0 := fun h => h0 (Polynomial.natDegree_eq_zero_of_derivative_eq_zero h)
    exact Nat.find_min ex (by rw [← hrd]; exact Polynomial.natDegree_derivative_lt h0) ⟨_, kernel_nonzero, homogeneous_poly_deriv_at_zero, rfl⟩

private theorem approximant_is_algebraic {ι : Type} {g : ℕ} {y : ι → M}
    (hy : AlgebraicIndependent ℚ y) {a : M} (ha : bounded_dependence_with_constant g y a) :
    IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) a := by
  obtain ⟨H, h_alg_indep_apply, -, hH⟩ := ha
  by_contra hna
  have hind : AlgebraicIndependent ℚ fun o : Option ι => o.elim a y :=
    AlgebraicIndependent.option_iff.2 ⟨hy, hna⟩
  have is_unit_preserved_under_ring_map : MvPolynomial.map (algebraMap ℤ ℚ) H = 0 :=
    (algebraicIndependent_iff.1 hind) _ (by rw [MvPolynomial.aeval_map_algebraMap]; exact hH)
  exact h_alg_indep_apply (MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int (by simpa using is_unit_preserved_under_ring_map))

private theorem aeval_nonvanishing {ι : Type} {x : ι → M} (hx : AlgebraicIndependent ℚ x) {Q : MvPolynomial ι ℤ}
    (hQ : Q ≠ 0) : aeval x Q ≠ 0 := by
  intro h
  have is_unit_preserved_under_ring_map : MvPolynomial.map (algebraMap ℤ ℚ) Q = 0 :=
    (algebraicIndependent_iff.1 hx) _ (by rw [MvPolynomial.aeval_map_algebraMap]; exact h)
  exact hQ (MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int (by simpa using is_unit_preserved_under_ring_map))

private theorem derivation_vanishes_on_lower_derivations {n : ℕ} {D : Fin n → Derivation ℚ M M} {t : Fin n → M}
    (ht : AlgebraicIndependent ℚ t) (hD : dual_derivations_lift_preservation_main_theorems D t) {i j : Fin n} (hij : i ≤ j) {s : ℕ} {x : M}
    (hx : bounded_dependence_with_constant s (fun l : Set.Iio i => t l) x) : D j x = 0 := by
  let C : Subalgebra ℚ M :=
    { carrier := {y | D j y = 0}
      mul_mem' := fun {a b} (ha : D j a = 0) (hb : D j b = 0) => by
        show D j (a * b) = 0
        rw [Derivation.leibniz, ha, hb, smul_zero, smul_zero, add_zero]
      one_mem' := (D j).map_one_eq_zero
      add_mem' := fun {a b} (ha : D j a = 0) (hb : D j b = 0) => by
        show D j (a + b) = 0
        rw [map_add, ha, hb, add_zero]
      zero_mem' := map_zero (D j)
      algebraMap_mem' := fun r => (D j).map_algebraMap r }
  have hle : Algebra.adjoin ℚ (Set.range fun l : Set.Iio i => t l) ≤ C := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨l, rfl⟩
    show D j (t l) = 0
    rw [hD j l, if_neg (lt_of_lt_of_le (Set.mem_Iio.1 l.2) hij).ne']
  exact derivation_vanishes_on_algebraic_polynomial_coefficient_norm_and_derivations (D j) _ (fun a ha => hle ha)
    (approximant_is_algebraic (ht.comp _ Subtype.val_injective) hx)

end auxiliary_system_monotonicity

section Taylor
variable {M : Type} [Field M] [CharZero M]

private theorem mul_lt_mul_right_of_pos {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {a b c : Γ} (h : a < b)
    (hc : c ≠ 0) : a * c < b * c := by
  refine lt_of_not_ge fun hle => ?_
  have h' := mul_le_mul_left hle c⁻¹
  rw [mul_assoc, mul_assoc, mul_inv_cancel₀ hc, mul_one, mul_one] at h'
  exact absurd h (not_lt.2 h')

private theorem valuation_nat_eq_one (O : ValuationSubring M) (hq : ∀ q : ℚ, (q : M) ∈ O) {k : ℕ}
    (hk : (k : M) ≠ 0) : O.valuation (k : M) = 1 := by
  have h₁ : O.valuation (k : M) ≤ 1 := (O.valuation_le_one_iff _).2 (by simpa using hq k)
  have h₂ : O.valuation ((k : M)⁻¹) ≤ 1 := (O.valuation_le_one_iff _).2 (by simpa using hq (k : ℚ)⁻¹)
  have h₃ : O.valuation (k : M) * O.valuation ((k : M)⁻¹) = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hk, map_one]
  refine le_antisymm h₁ ?_
  rw [← h₃]
  exact mul_le_of_le_one_right' h₂

private theorem exists_nonvanishing_valuation_log (O : ValuationSubring M) (hq : ∀ q : ℚ, (q : M) ∈ O) (F : Polynomial M) (r ξ : M)
    (w : ℕ → M) (hw : ∀ l, ((⇑Polynomial.derivative)^[l] F).eval r = w l) (hξ : ξ ≠ 0)
    (bounded_integral_power_and_root : F.eval (r - ξ) = 0) (h0 : w 0 ≠ 0) (hchain : ∀ l, w l = 0 → w (l + 1) = 0) :
    ∃ l, w l ≠ 0 ∧ O.valuation (w l) ≤ O.valuation (w (l + 1) * ξ) := by
  by_contra hcon
  have hlt : ∀ l, w l ≠ 0 → O.valuation (w (l + 1) * ξ) < O.valuation (w l) :=
    fun l hl => lt_of_not_ge fun h => hcon ⟨l, hl, h⟩
  have cons_le_sum_pairs : O.valuation (w 0) ≠ 0 := (Valuation.ne_zero_iff _).2 h0
  have small : ∀ k, O.valuation (w (k + 1) * ξ ^ (k + 1)) < O.valuation (w 0) := by
    intro k
    induction k with
    | zero => simpa using hlt 0 h0
    | succ k ih =>
      by_cases hk : w (k + 1) = 0
      · rw [hchain _ hk, zero_mul, map_zero]
        exact zero_lt_iff.2 cons_le_sum_pairs
      · calc O.valuation (w (k + 1 + 1) * ξ ^ (k + 1 + 1))
            = O.valuation (w (k + 1 + 1) * ξ) * O.valuation (ξ ^ (k + 1)) := by
              rw [← map_mul, pow_succ' ξ (k + 1), mul_assoc]
          _ < O.valuation (w (k + 1)) * O.valuation (ξ ^ (k + 1)) :=
              mul_lt_mul_right_of_pos (hlt _ hk) ((Valuation.ne_zero_iff _).2 (pow_ne_zero _ hξ))
          _ = O.valuation (w (k + 1) * ξ ^ (k + 1)) := (map_mul _ _ _).symm
          _ < O.valuation (w 0) := ih
  have log_height_bound : ∀ k, O.valuation ((Polynomial.taylor r F).coeff k * (-ξ) ^ k) = O.valuation (w k * ξ ^ k) := by
    intro k
    have hk : (k.factorial : M) * (Polynomial.taylor r F).coeff k = w k := by
      rw [Polynomial.taylor_coeff, ← hw, ← Polynomial.factorial_smul_hasseDeriv, LinearMap.smul_apply,
        Polynomial.eval_smul, nsmul_eq_mul]
    rw [← hk, map_mul, map_mul, map_mul,
      valuation_nat_eq_one O hq (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k)), one_mul, map_pow, map_pow,
      Valuation.map_neg]
  have hsum := bounded_integral_power_and_root
  have hw0 : F.eval r = w 0 := hw 0
  rw [show r - ξ = -ξ + r by ring, ← Polynomial.taylor_eval, Polynomial.eval_eq_sum_range,
    Finset.sum_range_succ', pow_zero, mul_one, Polynomial.taylor_coeff_zero, hw0] at hsum
  have hlt' : O.valuation (∑ k ∈ Finset.range (Polynomial.taylor r F).natDegree,
      (Polynomial.taylor r F).coeff (k + 1) * (-ξ) ^ (k + 1)) < O.valuation (w 0) :=
    O.valuation.map_sum_lt cons_le_sum_pairs fun k _ => (log_height_bound (k + 1)).trans_lt (small k)
  have hS := congrArg O.valuation (add_eq_zero_iff_eq_neg.1 hsum)
  rw [Valuation.map_neg] at hS
  rw [hS] at hlt'
  exact lt_irrefl _ hlt'

end Taylor

section Line
variable {M : Type} [Field M] {n : ℕ}

private def line_chart (t : Fin n → M) (i : Fin n) : MvPolynomial (Fin n) ℤ →ₐ[ℤ] Polynomial M :=
  aeval (Function.update (fun k => Polynomial.C (t k)) i Polynomial.X)

private theorem eval_delta_linear_combo (t : Fin n → M) (i : Fin n) (x : M) (P : MvPolynomial (Fin n) ℤ) :
    (line_chart t i P).eval x = aeval (Function.update t i x) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [line_chart]
  | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
  | mul_X p k hp =>
    rw [map_mul, Polynomial.eval_mul, hp, map_mul, aeval_X]
    congr 1
    simp only [line_chart, aeval_X]
    rcases eq_or_ne k i with rfl | hk
    · simp
    · simp [Function.update_of_ne hk]

private theorem derivative_commutes_with_substitution (t : Fin n → M) (i : Fin n) (P : MvPolynomial (Fin n) ℤ) :
    Polynomial.derivative (line_chart t i P) = line_chart t i (pderiv i P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [line_chart]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p k hp =>
    rw [map_mul, Polynomial.derivative_mul, hp, pderiv_mul, map_add, map_mul, map_mul]
    simp only [line_chart, aeval_X]
    rcases eq_or_ne k i with rfl | hk
    · simp
    · simp [Function.update_of_ne hk, pderiv_X_of_ne hk]

private theorem iterated_derivative_commutes_with_substitution (t : Fin n → M) (i : Fin n) (P : MvPolynomial (Fin n) ℤ) (l : ℕ) :
    (⇑Polynomial.derivative)^[l] (line_chart t i P) = line_chart t i ((fun Q => pderiv i Q)^[l] P) := by
  induction l with
  | zero => rfl
  | succ l ih => rw [Function.iterate_succ_apply', ih, derivative_commutes_with_substitution, Function.iterate_succ_apply']

end Line

private theorem pderiv_commutes_with_rename_polynomial_coefficient_norm_and_derivations {σ τ : Type} {f : σ → τ} (hf : Function.Injective f) (x : σ)
    (P : MvPolynomial σ ℤ) (l : ℕ) :
    (fun Q => pderiv (f x) Q)^[l] (rename f P) = rename f ((fun Q => pderiv x Q)^[l] P) := by
  induction l with
  | zero => rfl
  | succ l ih => rw [Function.iterate_succ_apply', ih, pderiv_rename hf, Function.iterate_succ_apply']

private theorem pderiv_rename_irrelevant_var {σ τ : Type} (f : σ → τ) {j : τ} (hj : ∀ x, f x ≠ j)
    (P : MvPolynomial σ ℤ) : pderiv j (rename f P) = 0 := by
  classical
  refine pderiv_eq_zero_of_notMem_vars fun h => ?_
  obtain ⟨x, -, hx⟩ := Finset.mem_image.1 (vars_rename f P h)
  exact hj x hx

private theorem hensel_valuation_bound_for_algebraic_independent {M : Type} [Field M] [CharZero M] (O : ValuationSubring M) (hq : ∀ q : ℚ, (q : M) ∈ O)
    {n s : ℕ} {t : Fin n → M} {D : Fin n → Derivation ℚ M M} (ht : AlgebraicIndependent ℚ t) (hD : dual_derivations_lift_preservation_main_theorems D t)
    (i : Fin n) {x : M} (hx : bounded_dependence_with_constant s (fun j : Set.Iio i => t j) x) :
    ∃ p : MvPolynomial (Fin n) ℤ, bounded_height_number_field_structure (s * s + s) p ∧ (∀ j, i < j → pderiv j p = 0) ∧ aeval t p ≠ 0 ∧
      t i - x ≠ 0 ∧ O.valuation (aeval t p) ≤ O.valuation (aeval t (pderiv i p) * (t i - x)) := by
  classical
  obtain ⟨H, h_alg_indep_apply, h_second_component_24, hH⟩ := hx
  let f : Option (Set.Iio i) → Fin n := fun o => o.elim i Subtype.val
  have hrange : ∀ o, f o ≤ i := by
    rintro (_ | a)
    exacts [le_rfl, (Set.mem_Iio.1 a.2).le]
  have hf : Function.Injective f := by
    rintro (_ | a) (_ | b) h
    · rfl
    · have h' : i = (b : Fin n) := h
      exact absurd (Set.mem_Iio.1 b.2) (by rw [← h']; exact lt_irrefl _)
    · have h' : (a : Fin n) = i := h
      exact absurd (Set.mem_Iio.1 a.2) (by rw [h']; exact lt_irrefl _)
    · exact congrArg some (Subtype.ext h)
  have h_matrix_eq_3 : aeval t (rename f H) ≠ 0 := by
    rw [aeval_rename]
    exact aeval_nonvanishing (ht.comp f hf) h_alg_indep_apply
  have hQx : aeval (Function.update t i x) (rename f H) = 0 := by
    have heq : Function.update t i x ∘ f = fun o => o.elim x fun j : Set.Iio i => t j := by
      funext o
      rcases o with _ | a
      · simp [f]
      · simp [f, Function.update_of_ne (ne_of_lt (Set.mem_Iio.1 a.2))]
    rw [aeval_rename, heq]
    exact hH
  have hξ : t i - x ≠ 0 := by
    intro h
    have h' := hQx
    rw [← sub_eq_zero.1 h, Function.update_eq_self] at h'
    exact h_matrix_eq_3 h'
  obtain ⟨l, h_last_bound, hl⟩ := exists_nonvanishing_valuation_log O hq (line_chart t i (rename f H)) (t i) (t i - x)
    (fun l => aeval t ((fun P => pderiv i P)^[l] (rename f H)))
    (fun l => by rw [iterated_derivative_commutes_with_substitution, eval_delta_linear_combo, Function.update_eq_self]) hξ
    (by rw [sub_sub_cancel, eval_delta_linear_combo]; exact hQx) h_matrix_eq_3
    (fun l hl => by
      beta_reduce at hl ⊢
      rw [Function.iterate_succ_apply', ← derivation_aeval_equals_pderiv_aeval hD, hl, map_zero])
  have tower_growth_result : (fun P => pderiv i P)^[l] (rename f H) = rename f ((fun P => pderiv none P)^[l] H) :=
    pderiv_commutes_with_rename_polynomial_coefficient_norm_and_derivations hf none H l
  refine ⟨(fun P => pderiv i P)^[l] (rename f H), iterated_pderiv_degree_bound_growth (height_rename_injective_number_field_approximation_and_witt_vectors f h_second_component_24) i l,
    fun j hij => ?_, h_last_bound, hξ, ?_⟩
  · rw [tower_growth_result]
    exact pderiv_rename_irrelevant_var f (fun o => (lt_of_le_of_lt (hrange o) hij).ne) _
  · beta_reduce at hl
    rwa [Function.iterate_succ_apply'] at hl

end derivation_nonvanishing_bound

open derivation_nonvanishing_bound in
theorem main_result_155 : transcendence_degree_height_bounds.derivation_nonvanishing_bound := by
  intro M _ _ O n s t α D hq ht hD distance_triangle_ineq
  classical
  choose p hpb hpz existence_special_eigenvector hξ h_selector_def using fun i => hensel_valuation_bound_for_algebraic_independent O hq ht hD i (distance_triangle_ineq i)
  have hα : ∀ i j, i ≤ j → D j (α i) = 0 := fun i j hij => derivation_vanishes_on_lower_derivations ht hD hij (distance_triangle_ineq i)
  have h_agree_on_j : derivation_logarithmic_matrix.determinant_ratio D (t - α) = ∏ i, (t i - α i)⁻¹ := by
    unfold derivation_logarithmic_matrix.determinant_ratio
    rw [Matrix.det_of_isLowerTriangular]
    · refine Finset.prod_congr rfl fun i _ => ?_
      simp [hD i i, hα i i le_rfl]
    · intro i j hij
      have hij' : i < j := OrderDual.toDual_lt_toDual.1 hij
      simp [hD j i, hα i j hij'.le, hij'.ne']
  have h_support_ne_univ : derivation_logarithmic_matrix.determinant_ratio D (fun i => aeval t (p i)) =
      ∏ i, aeval t (pderiv i (p i)) / aeval t (p i) := by
    unfold derivation_logarithmic_matrix.determinant_ratio
    rw [Matrix.det_of_isLowerTriangular]
    · refine Finset.prod_congr rfl fun i _ => ?_
      simp [derivation_aeval_equals_pderiv_aeval hD]
    · intro i j hij
      have hij' : i < j := OrderDual.toDual_lt_toDual.1 hij
      simp [derivation_aeval_equals_pderiv_aeval hD, hpz i j hij']
  refine ⟨?_, p, hpb, ?_⟩
  · rw [h_agree_on_j]
    exact Finset.prod_ne_zero_iff.2 fun i _ => inv_ne_zero (hξ i)
  · have hsplit : ∏ i, aeval t (pderiv i (p i)) / aeval t (p i) =
        (∏ i, (t i - α i)⁻¹) * ∏ i, aeval t (pderiv i (p i)) * (t i - α i) / aeval t (p i) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      field_simp [hξ i, existence_special_eigenvector i]
    rw [h_agree_on_j, h_support_ne_univ, hsplit, map_mul]
    refine le_mul_of_one_le_right' ?_
    rw [map_prod]
    refine Finset.one_le_prod' fun i _ => ?_
    have hb : O.valuation (aeval t (p i)) ≠ 0 := (Valuation.ne_zero_iff _).2 (existence_special_eigenvector i)
    calc (1 : _) = O.valuation (aeval t (p i)) * (O.valuation (aeval t (p i)))⁻¹ := (mul_inv_cancel₀ hb).symm
      _ ≤ O.valuation (aeval t (pderiv i (p i)) * (t i - α i)) * (O.valuation (aeval t (p i)))⁻¹ :=
          mul_le_mul_left (h_selector_def i) _
      _ = _ := by rw [map_div₀, div_eq_mul_inv]

end bounded_height_framework.transcendence_degree_height_bounds
