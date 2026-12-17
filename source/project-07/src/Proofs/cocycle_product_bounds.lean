module
public import Proofs.cocycle_log_series
public import Proofs.j_invariant_height_bounds
import Mathlib.FieldTheory.KummerExtension

@[expose] public section

namespace valuation_height_bounds_4

open UpperHalfPlane Matrix Real Function.Periodic Filter Topology
open scoped MatrixGroups Manifold

variable {p : ℕ} [Fact p.Prime] {t : ZMod p} {N₀ m₀ : ℕ} {c : cocycle_type p}
  {F : mat2_zmod_p p → mat2_zmod_p p → ℍ → ℂ} {ψ : mat2_zmod_p p}

private theorem valuation_nonneg_valuation_height_bounds_5 (H : poincare_series_coefficient_conditions t N₀ m₀ c F) (hψ : ψ.det = t) {a d : ℕ}
    (ha : 1 ≤ a) (hd : 1 ≤ d) (b : ZMod p) : 0 ≤ cocycle_eval c ψ a b d := by
  obtain ⟨-, -, -, ideal_restriction_norm_bound, hcong, -, every_mv_polynomial_is_bounded, -⟩ := H.2.2 ψ hψ
  unfold cocycle_eval
  have hm : -((a : ℤ) * d) = -((a * d : ℕ) : ℤ) := by push_cast; ring
  rw [hm]
  by_cases hle : a * d ≤ m₀
  · by_cases hc : ((a * d : ℕ) : ZMod p) = (matrix_entry_valuation_height_bounds_5 (p := p) a b d).det
    · have h := (every_mv_polynomial_is_bounded (a * d) (matrix_entry_valuation_height_bounds_5 a b d) (Nat.mul_pos ha hd) hle hc).1
      have hw : 0 ≤ orbital_integral_weight ψ (matrix_entry_valuation_height_bounds_5 (p := p) (a : ℤ) b (d : ℤ)) (a * d) := by
        unfold orbital_integral_weight; positivity
      have h0 : (0 : ℝ) ≤ (c ψ (-((a * d : ℕ) : ℤ)) (matrix_entry_valuation_height_bounds_5 a b d) : ℝ) :=
        le_trans (by positivity) h
      exact_mod_cast h0
    · rw [hcong _ _ (by intro h; apply hc; push_cast at h ⊢; exact neg_injective h)]
  · rw [ideal_restriction_norm_bound _ _ (neg_lt_neg (by exact_mod_cast not_le.mp hle))]

private theorem cyclotomic_product_factorization {n : ℕ} (hn : 0 < n) (x y : ℂ) :
    ∏ k ∈ Finset.range n, (x - Complex.exp (2 * π * Complex.I * k / n) * y) = x ^ n - y ^ n := by
  have h := congrArg (Polynomial.eval x) (X_pow_sub_C_eq_prod
    (Complex.isPrimitiveRoot_exp n hn.ne') hn (rfl : y ^ n = y ^ n))
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.eval_prod] at h
  rw [h]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [← Complex.exp_nat_mul]
  ring_nf

private theorem product_reindex_neg (f : ZMod p → ℂ) :
    ∏ b, f b = ∏ i ∈ Finset.range p, f (-(i : ZMod p)) := by
  rw [← Equiv.prod_comp (Equiv.neg (ZMod p))]
  refine Finset.prod_nbij' ZMod.val Nat.cast (fun b _ => Finset.mem_range.2 (ZMod.val_lt b))
    (fun _ _ => Finset.mem_univ _) (fun b _ => ZMod.natCast_zmod_val b)
    (fun i hi => ZMod.val_cast_of_lt (Finset.mem_range.1 hi)) fun b _ => by simp

private theorem prod_range_mul_reindex (f : ℕ → ℂ) (k n : ℕ) :
    ∏ b ∈ Finset.range (k * n), f b =
      ∏ i ∈ Finset.range k, ∏ j ∈ Finset.range n, f (k * j + i) := by
  induction n with
  | zero => simp
  | succ n ih => simp only [mul_add_one, Finset.prod_range_add, ih, Finset.prod_range_one,
      add_zero, Finset.prod_mul_distrib]

private theorem prod_zmod_factorization_identity {a : ℕ} (ha : 0 < a) (d : ℕ) (w : ZMod p → ℕ) (hw : ∀ b, 2 * p ∣ w b)
    (hw' : ¬ p ∣ a → ∀ b, w b = w 0) (T σ : ℂ) :
    ∏ b : ZMod p, (qParam p σ ^ d - ZMod.stdAddChar b * T ^ a) ^ w b =
      ∏ b ∈ Finset.range a, (T ^ p - qParam 1 ((d * σ + b) / a)) ^ w (-(b : ZMod p)) := by
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast hp0.ne'
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  by_cases hpa : p ∣ a
  · obtain ⟨n, rfl⟩ := hpa
    have hn : 0 < n := Nat.pos_of_mul_pos_left ha
    have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [product_reindex_neg, prod_range_mul_reindex]
    refine Finset.prod_congr rfl fun i _ => ?_
    have h1 : ∀ j : ℕ, qParam 1 ((d * σ + (p * j + i : ℕ)) / (p * n : ℕ)) =
        Complex.exp (2 * π * Complex.I * j / n) * qParam 1 ((d * σ + i) / (p * n)) := fun j => by
      simp only [qParam, ← Complex.exp_add]
      congr 1
      push_cast
      field_simp
      ring
    have h2 : qParam 1 ((d * σ + i) / (p * n)) ^ n =
        ZMod.stdAddChar (i : ZMod p) * qParam p σ ^ d := by
      rw [← Int.cast_natCast (R := ZMod p), ZMod.stdAddChar_coe]
      simp only [qParam, ← Complex.exp_add, ← Complex.exp_nat_mul]
      congr 1
      push_cast
      field_simp
      ring
    obtain ⟨k, hk⟩ := hw (-(i : ZMod p))
    have h3 : (-ZMod.stdAddChar (i : ZMod p) : ℂ) ^ w (-(i : ZMod p)) = 1 := by
      rw [hk, mul_assoc, pow_mul, neg_sq, ← pow_mul, ← AddChar.map_nsmul_eq_pow]
      simp
    have h4 : (ZMod.stdAddChar (i : ZMod p) : ℂ) * ZMod.stdAddChar (-(i : ZMod p)) = 1 := by
      rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
    simp only [h1]
    simp only [Nat.cast_add, Nat.cast_mul, CharP.cast_eq_zero, zero_mul, zero_add]
    rw [Finset.prod_pow, cyclotomic_product_factorization hn, h2, ← one_mul (_ ^ w _), ← h3, ← mul_pow]
    congr 1
    linear_combination T ^ (p * n) * h4
  · have h1 : ∀ b : ℕ, qParam 1 ((d * σ + b) / a) =
        Complex.exp (2 * π * Complex.I * b / a) * qParam 1 (d * σ / a) := fun j => by
      simp only [qParam, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    have h2 : qParam 1 (d * σ / a) ^ a = (qParam p σ ^ d) ^ p := by
      simp only [qParam, ← Complex.exp_nat_mul]
      congr 1
      push_cast
      field_simp
    have h3 : ∀ i : ℕ, (ZMod.stdAddChar (- -(i : ZMod p)) : ℂ) =
        Complex.exp (2 * π * Complex.I * i / p) := fun i => by
      rw [neg_neg, ← Int.cast_natCast (R := ZMod p), ZMod.stdAddChar_coe, Int.cast_natCast]
    obtain ⟨k, hk⟩ := hw 0
    simp only [hw' hpa, h1]
    rw [← Equiv.prod_comp (Equiv.neg (ZMod p)), product_reindex_neg]
    simp only [Equiv.neg_apply, h3]
    rw [Finset.prod_pow, Finset.prod_pow, cyclotomic_product_factorization hp0, cyclotomic_product_factorization ha, h2, hk,
      mul_assoc, pow_mul, pow_mul _ 2]
    congr 1
    ring

private theorem prod_icc_triple_reindex (m : ℕ) (G : ℕ × ℕ × ℕ → ℂ)
    (hG : ∀ a b d, 0 < a → b < d → m < a * d → G (a, b, d) = 1) :
    ∏ k ∈ Finset.Icc 1 m, ∏ x ∈ factorization_triples k, G x =
      ∏ d ∈ Finset.Icc 1 m, ∏ a ∈ Finset.Icc 1 m, ∏ b ∈ Finset.range d, G (a, b, d) := by
  simp only [Finset.prod_sigma']
  refine Finset.prod_bij_ne_one (fun y _ _ => ⟨y.2.2.2, y.2.1, y.2.2.1⟩) ?_ ?_ ?_ fun _ _ _ => rfl
  · rintro ⟨k, a, b, d⟩ h -
    simp only [factorization_triples, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter,
      Finset.mem_product, Finset.mem_range] at h ⊢
    obtain ⟨⟨h1, h2⟩, ⟨h3, -, h4⟩, rfl, h5⟩ := h
    exact ⟨⟨by omega, by omega⟩, ⟨Nat.pos_of_mul_pos_right h1, by omega⟩, h5⟩
  · rintro ⟨k, a, b, d⟩ h - ⟨k', a', b', d'⟩ h' - he
    simp only [factorization_triples, Finset.mem_sigma, Finset.mem_filter] at h h'
    simp only [Sigma.mk.injEq, heq_eq_eq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    rw [← h.2.2.1, ← h'.2.2.1]
  · rintro ⟨d, a, b⟩ h kernel_nonzero
    simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at h
    have h1 : a * d ≤ m := not_lt.1 fun hlt => kernel_nonzero (hG _ _ _ h.2.1.1 h.2.2 hlt)
    have h2 : a ≤ a * d := Nat.le_mul_of_pos_right _ h.1.1
    have h3 : d ≤ a * d := Nat.le_mul_of_pos_left _ h.2.1.1
    refine ⟨⟨a * d, a, b, d⟩, ?_, kernel_nonzero, rfl⟩
    simp only [factorization_triples, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter,
      Finset.mem_product, Finset.mem_range, true_and]
    omega

theorem bijective_det_preserving_map {U V : mat2_zmod_p p} (hU : U.det = 1) (hV : V.det = 1) :
    (Function.Bijective fun X : mat2_zmod_p p => U * X * V) ∧ ∀ X : mat2_zmod_p p,
      X ∈ Finset.univ.filter (fun ψ : mat2_zmod_p p => ψ.det = t) ↔
        U * X * V ∈ Finset.univ.filter fun ψ : mat2_zmod_p p => ψ.det = t :=
  ⟨(IsUnit.isUnit_iff_mulRight_bijective.1 ((isUnit_iff_isUnit_det V).2 (hV ▸ isUnit_one))).comp
    (IsUnit.isUnit_iff_mulLeft_bijective.1 ((isUnit_iff_isUnit_det U).2 (hU ▸ isUnit_one))),
    fun X => by simp [hU, hV]⟩

variable (c t) in
noncomputable def weighted_count_sum (a : ℕ) (b : ZMod p) (d : ℕ) : ℕ :=
  ∑ ψ ∈ Finset.univ.filter (fun ψ : mat2_zmod_p p => ψ.det = t), 24 * (cocycle_eval c ψ a b d).toNat

private theorem weighted_count_int_cast (H : poincare_series_coefficient_conditions t N₀ m₀ c F) {a d : ℕ} (ha : 0 < a) (hd : 0 < d)
    (b : ZMod p) : (weighted_count_sum t c a b d : ℤ) = 24 *
      ∑ ψ ∈ Finset.univ.filter (fun ψ : mat2_zmod_p p => ψ.det = t), cocycle_eval c ψ a b d := by
  rw [weighted_count_sum, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ψ hψ => ?_
  rw [Nat.cast_mul, Int.toNat_of_nonneg (valuation_nonneg_valuation_height_bounds_5 H (Finset.mem_filter.1 hψ).2 ha hd b),
    Nat.cast_ofNat]

private theorem weighted_count_divisibility_and_vanishing (H : poincare_series_coefficient_conditions t N₀ m₀ c F) {a d : ℕ} (ha : 0 < a) (hd : 0 < d)
    (b : ZMod p) : 2 * p ∣ weighted_count_sum t c a b d ∧ (m₀ < a * d → weighted_count_sum t c a b d = 0) ∧
      (¬ p ∣ a → weighted_count_sum t c a b d = weighted_count_sum t c a 0 d) := by
  refine ⟨Int.natCast_dvd_natCast.1 ?_, fun h => Finset.sum_eq_zero fun ψ hψ => ?_, fun h => ?_⟩
  · rw [weighted_count_int_cast H ha hd]
    exact (Finset.dvd_sum fun ψ hψ =>
      (H.2.2 ψ (Finset.mem_filter.1 hψ).2).2.2.1 _ _).mul_left _
  · rw [cocycle_eval, (H.2.2 ψ (Finset.mem_filter.1 hψ).2).2.2.2.1 _ _
      (neg_lt_neg (by exact_mod_cast h))]
    rfl
  · have ha' : (a : ZMod p) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
    let u : SL(2, ZMod p) := ⟨!![1, (a : ZMod p)⁻¹ * b; 0, 1], by simp⟩
    have hb := bijective_det_preserving_map (t :=           t) (1 : SL(2, ZMod p)).2 u.2
    have hu : matrix_entry_valuation_height_bounds_5 (p := p) a 0 d * u.1 = matrix_entry_valuation_height_bounds_5 a b d := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [u, matrix_entry_valuation_height_bounds_5, Matrix.mul_apply, Fin.sum_univ_two, ha']
    refine (Finset.sum_bijective _ hb.1 hb.2 fun ψ hψ => ?_).symm
    rw [cocycle_eval, cocycle_eval,
      ← (H.2.2 ψ (Finset.mem_filter.1 hψ).2).2.2.2.2.2.2.2.1 1 u _ (matrix_entry_valuation_height_bounds_5 a 0 d), ← hu]
    simp

private theorem matrix_entry_to_weighted_count (H : poincare_series_coefficient_conditions t N₀ m₀ c F) {a b d : ℕ} (ha : 0 < a)
    (hb : b < d) : (24 * determinant_sum c t !![(a : ℤ), b; 0, d]).toNat =
      if b = 0 ∧ a = d ∧ p ∣ d then 0 else weighted_count_sum t c d (-(b : ZMod p)) a := by
  have hd : 0 < d := Nat.zero_lt_of_lt hb
  have hiff : (∃ (k : ℤ) (g : SL(2, ℤ)), (!![(a : ℤ), b; 0, d]).adjugate = (p * k) • g.1) ↔
      b = 0 ∧ a = d ∧ p ∣ d := by
    constructor
    · rintro ⟨k, g, hg⟩
      have e := fun i j => congrFun (congrFun hg i) j
      have h_val_bound_8 : (d : ℤ) = p * k * g 0 0 := by simpa using e 0 0
      have height_zero_one_bound : -(b : ℤ) = p * k * g 0 1 := by simpa using e 0 1
      have hd_one_one : (a : ℤ) = p * k * g 1 1 := by simpa using e 1 1
      have hk : (p : ℤ) * k ≠ 0 := fun h => by rw [h] at h_val_bound_8; omega
      have eval_sum_result : g 1 0 = 0 := (mul_eq_zero.1 (show (p * k : ℤ) * g 1 0 = 0 by
        simpa only [Matrix.smul_apply, smul_eq_mul] using
          (e 1 0).symm.trans (by simp))).resolve_left hk
      have det_bound_divisibility : g 0 0 * g 1 1 = 1 := by
        have := g.det_coe
        rwa [Matrix.det_fin_two, eval_sum_result, mul_zero, sub_zero] at this
      have hdb : (d : ℤ) ∣ b := ⟨-(g 1 1 * g 0 1), by
        rw [h_val_bound_8]; linear_combination -height_zero_one_bound + (p * k * g 0 1) * det_bound_divisibility⟩
      refine ⟨Nat.eq_zero_of_dvd_of_lt (Int.natCast_dvd_natCast.1 hdb) hb, ?_,
        Int.natCast_dvd_natCast.1 ⟨k * g 0 0, by rw [h_val_bound_8]; ring⟩⟩
      rcases Int.eq_one_or_neg_one_of_mul_eq_one' det_bound_divisibility with h | h <;> simp only [h] at h_val_bound_8 hd_one_one <;>
        omega
    · rintro ⟨rfl, rfl, k, rfl⟩
      refine ⟨k, 1, ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp
  simp only [determinant_sum, modified_coefficient, hiff]
  split_ifs
  · simp
  · rw [← Int.toNat_natCast (weighted_count_sum _ _ _ _ _), weighted_count_int_cast H hd ha]
    congr 4
    funext ψ
    rw [cocycle_eval]
    congr 1
    · simp [Matrix.det_fin_two]
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [matrix_entry_valuation_height_bounds_5]

theorem det_t_sum_equals_divisible_sum (H : poincare_series_coefficient_conditions t N₀ m₀ c F) :
    ∑ ψ ∈ Finset.univ.filter (fun ψ : mat2_zmod_p p => ψ.det = t), correction_exponent_valuation_height_bounds_5 c ψ m₀ =
      (∑ a ∈ Finset.Icc 1 m₀, if p ∣ a then weighted_count_sum t c a 0 a else 0 : ℕ) := by
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  have h1 : ∑ k ∈ Finset.Icc 1 m₀, weighted_count_sum t c (p * k) 0 (p * k) =
      ∑ a ∈ Finset.Icc 1 m₀, if p ∣ a then weighted_count_sum t c a 0 a else 0 := by
    refine Finset.sum_bij_ne_zero (fun k _ _ => p * k) (fun k hk h => ?_)
      (fun _ _ _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hp0 h) (fun a ha h => ?_) fun _ _ _ => by simp
    · have hk' : 0 < p * k := Nat.mul_pos hp0 (Finset.mem_Icc.1 hk).1
      exact Finset.mem_Icc.2 ⟨hk', (Nat.le_mul_self _).trans
        (not_lt.1 fun h' => h ((weighted_count_divisibility_and_vanishing H hk' hk' 0).2.1 h'))⟩
    · obtain ⟨⟨k, rfl⟩, h⟩ := ite_ne_right_iff.1 h
      rw [Finset.mem_Icc] at ha
      exact ⟨k, Finset.mem_Icc.2 ⟨Nat.pos_of_mul_pos_left ha.1,
        (Nat.le_mul_of_pos_left k hp0).trans ha.2⟩, h, rfl⟩
  rw [← h1, Nat.cast_sum]
  simp only [correction_exponent_valuation_height_bounds_5, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : 0 < p * k := Nat.mul_pos hp0 (Finset.mem_Icc.1 hk).1
  have h0 : matrix_entry_valuation_height_bounds_5 (p := p) (p * k : ℕ) 0 (p * k : ℕ) = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [matrix_entry_valuation_height_bounds_5]
  simp only [weighted_count_int_cast H hk' hk', Finset.mul_sum, cocycle_eval, h0, sq]

theorem main_product_identity (H : poincare_series_coefficient_conditions t N₀ m₀ c F) (T σ : ℂ) :
    ∏ ψ ∈ Finset.univ.filter (fun ψ : mat2_zmod_p p => ψ.det = t),
      (∏ a ∈ Finset.Icc 1 m₀, ∏ d ∈ Finset.Icc 1 m₀, ∏ b : ZMod p,
        (qParam p σ ^ d - ZMod.stdAddChar b * T ^ a) ^ cocycle_eval c ψ a b d) ^ 24 =
      (∏ k ∈ Finset.Icc 1 m₀, ∏ x ∈ factorization_triples k,
        (T ^ p - qParam 1 ((x.1 * σ + x.2.1) / x.2.2)) ^
          (24 * determinant_sum c t !![(x.1 : ℤ), x.2.1; 0, x.2.2]).toNat) *
        (T ^ p - qParam 1 σ) ^
          ∑ a ∈ Finset.Icc 1 m₀, if p ∣ a then weighted_count_sum t c a 0 a else 0 := by
  rw [prod_icc_triple_reindex, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  · simp only [← Finset.prod_pow]
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun a ha => ?_
    have ha0 : 0 < a := (Finset.mem_Icc.1 ha).1
    have h1 : (T ^ p - qParam 1 σ) ^ (if p ∣ a then weighted_count_sum t c a 0 a else 0) =
        ∏ d ∈ Finset.Icc 1 m₀, ∏ b ∈ Finset.range a, if b = 0 ∧ d = a ∧ p ∣ a then
          (T ^ p - qParam 1 σ) ^ weighted_count_sum t c a 0 a else 1 := by
      simp [ite_and, ha0, ha]
    rw [h1, ← Finset.prod_mul_distrib, Finset.prod_comm]
    refine Finset.prod_congr rfl fun d hd => ?_
    have moller_character_formula : 0 < d := (Finset.mem_Icc.1 hd).1
    rw [← Finset.prod_mul_distrib, Finset.prod_comm]
    refine (Finset.prod_congr rfl fun b _ => ?_).trans ((prod_zmod_factorization_identity ha0 d (weighted_count_sum t c a · d)
      (fun b => (weighted_count_divisibility_and_vanishing H ha0 moller_character_formula b).1)
      (fun h b => (weighted_count_divisibility_and_vanishing H ha0 moller_character_formula b).2.2 h) T σ).trans
      (Finset.prod_congr rfl fun b hb => ?_))
    · rw [weighted_count_sum, ← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_congr rfl fun ψ hψ => ?_
      obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le
        (valuation_nonneg_valuation_height_bounds_5 H (Finset.mem_filter.1 hψ).2 ha0 moller_character_formula b)
      rw [hn, zpow_natCast, Int.toNat_natCast, ← pow_mul, mul_comm n]
    · rw [matrix_entry_to_weighted_count H moller_character_formula (Finset.mem_range.1 hb)]
      split_ifs with h
      · obtain ⟨rfl, rfl, -⟩ := h
        simp [ha0.ne']
      · rw [mul_one]
  · intro a b d ha hb h
    rw [matrix_entry_to_weighted_count H ha hb, (weighted_count_divisibility_and_vanishing H (Nat.zero_lt_of_lt hb) ha _).2.1
      (by rwa [mul_comm]), ite_self, pow_zero]

end valuation_height_bounds_4
