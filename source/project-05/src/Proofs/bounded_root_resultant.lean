module
public import Proofs.resultant_height_bounds_3
public import Proofs.vojta_height_conjectures
public import Proofs.factor_coefficient_bound
public import Proofs.coprime_separable_factorization
public import Proofs.bezout_resultant_bound

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4

open Polynomial diophantine_approximation_height_bounds

def bounded_root_bound_property (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ f : ℤ[X], 3 ≤ count_simple_roots f → ∀ H : ℕ, (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    ∀ n : ℤ, f.eval n ≠ 0 → squarefree_2 (f.eval n) → |n| ≤ (B f.natDegree H : ℤ)

def explicit_resultant_bound_formula (K : ℕ → ℕ → ℕ → ℕ) (e H : ℕ) : ℕ :=
  ((e + 1) * (2 ^ e * (e + 1) * H)) ^ 2 * resultant_bound_coeff_fn e (2 ^ e * (e + 1) * H) ^ 4 *
    (∑ a ∈ Finset.range (e + 1), K a (2 ^ e * (e + 1) * H) 3) ^ 4

private theorem divisibility_from_factorization {a b m K R x y : ℤ} (hab : a * b = K * m) (hxy : x * a + y * b = R)
    (hm : squarefree_2 m) : radical_diophantine_approximation_height_bounds a.natAbs ^ 2 ∣ (a * (K * R) ^ 2).natAbs := by
  rw [← Int.natCast_dvd, radical_diophantine_approximation_height_bounds]
  push_cast
  rw [← Finset.prod_pow]
  refine Finset.prod_dvd_of_coprime (fun p hp q hq hpq => ?_) fun p hp => ?_
  · exact (Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mpr hpq)).pow
  · have hpp := Nat.prime_of_mem_primeFactors hp
    have hpa : (p : ℤ) ∣ a := Int.natCast_dvd.mpr (Nat.dvd_of_mem_primeFactors hp)
    have hpr : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hpp
    by_cases k_div_r_nonneg : (p : ℤ) ∣ K * R
    · exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd k_div_r_nonneg 2) a
    · have hK : ¬(p : ℤ) ∣ K := fun h => k_div_r_nonneg (dvd_mul_of_dvd_left h R)
      have hR : ¬(p : ℤ) ∣ R := fun h => k_div_r_nonneg (dvd_mul_of_dvd_right h K)
      have pm_intertwining_2 : (p : ℤ) ∣ m := by
        have : (p : ℤ) ∣ K * m := by rw [← hab]; exact dvd_mul_of_dvd_left hpa b
        exact (hpr.dvd_or_dvd this).resolve_left hK
      have hp2 : (p : ℤ) ^ 2 ∣ a * b := by rw [hab]; exact dvd_mul_of_dvd_right (hm p hpp pm_intertwining_2) K
      have hpb : ¬(p : ℤ) ∣ b := fun h => hR (by
        rw [← hxy]; exact dvd_add (dvd_mul_of_dvd_right hpa x) (dvd_mul_of_dvd_right h y))
      have hcop : IsCoprime ((p : ℤ) ^ 2) b :=
        (hpr.irreducible.coprime_iff_not_dvd.mpr hpb).pow_left
      exact dvd_mul_of_dvd_left (hcop.dvd_of_dvd_mul_right hp2) _

private theorem eval_nat_abs_bound (P : ℤ[X]) {n : ℤ} (hn : n ≠ 0) :
    (P.eval n).natAbs ≤
      (∑ i ∈ Finset.range (P.natDegree + 1), (P.coeff i).natAbs) * n.natAbs ^ P.natDegree := by
  rw [eval_eq_sum_range, Finset.sum_mul]
  refine (Int.natAbs_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [Int.natAbs_mul, Int.natAbs_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Int.natAbs_pos.mpr hn)
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))

private theorem int_abs_le_nat_bound {x : ℤ} {H : ℕ} (h : |x| ≤ (H : ℤ)) : x.natAbs ≤ H := by
  rw [← Int.natCast_natAbs] at h
  exact_mod_cast h

theorem explicit_bound_satisfies_property {K : ℕ → ℕ → ℕ → ℕ} (h : eval_height_bound_valuation_height_bounds_5_3 K) :
    bounded_root_bound_property (explicit_resultant_bound_formula K) := by
  intro f hf H hH n bilinear_form_neg_left house_pow_le_pow_house
  have rational_in_zmultiples_implies_zero : f ≠ 0 := by
    rintro rfl
    simp [count_simple_roots] at hf
  obtain ⟨A, B, hAB, hcop, hsep, total_coeff_degree⟩ := exists_coprime_separable_factorization_over_Z f hf
  obtain ⟨e, he⟩ : ∃ e, f.natDegree = e := ⟨_, rfl⟩
  obtain ⟨H', h_apply_4⟩ : ∃ H', 2 ^ e * (e + 1) * H = H' := ⟨_, rfl⟩
  rw [he, explicit_resultant_bound_formula, h_apply_4]
  have h_poly_coeff_nonneg : A ≠ 0 := by
    rintro rfl
    exact rational_in_zmultiples_implies_zero (by rw [← hAB, zero_mul])
  have hB0 : B ≠ 0 := by
    rintro rfl
    exact rational_in_zmultiples_implies_zero (by rw [← hAB, mul_zero])
  have h_total_degree_mul : A.natDegree + B.natDegree = e := by rw [← he, ← hAB, natDegree_mul h_poly_coeff_nonneg hB0]
  have h_chart_def := factor_coefficient_bound rational_in_zmultiples_implies_zero hAB he.le hH
  have hBc := factor_coefficient_bound rational_in_zmultiples_implies_zero ((mul_comm B A).trans hAB) he.le hH
  rw [h_apply_4] at h_chart_def hBc
  obtain ⟨U, V, R, hR, h_eventually_bound, hUV⟩ :=
    polynomial_bezout_bound hcop (by omega : A.natDegree ≤ e) (by omega) h_chart_def hBc
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [abs_zero]
    positivity
  have hxy : U.eval n * A.eval n + V.eval n * B.eval n = R := by simpa using congrArg (eval n) hUV
  have hab : A.eval n * B.eval n = 1 * f.eval n := by rw [one_mul, ← eval_mul, hAB]
  have ha : A.eval n ≠ 0 := fun h0 => bilinear_form_neg_left (by rw [← hAB, eval_mul, h0, zero_mul])
  have h_approx_height_2 : radical_diophantine_approximation_height_bounds (A.eval n).natAbs ^ 2 ≤ (A.eval n).natAbs * R.natAbs ^ 2 := by
    have hpos : 0 < (A.eval n * (1 * R) ^ 2).natAbs :=
      Int.natAbs_pos.mpr (by rw [one_mul]; exact mul_ne_zero ha (pow_ne_zero 2 hR))
    simpa [Int.natAbs_mul, Int.natAbs_pow] using Nat.le_of_dvd hpos (divisibility_from_factorization hab hxy house_pow_le_pow_house)
  have hb := h A hsep H' 3 h_chart_def n hn ha
  have one_minus_s_sq : (1 : ℝ) / (((3 : ℕ) : ℝ) + 1) = 1 / 4 := by norm_num
  rw [one_minus_s_sq, show |(n : ℝ)| = (n.natAbs : ℝ) by rw [Nat.cast_natAbs, Int.cast_abs]] at hb
  have hX1 : (1 : ℝ) ≤ n.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hn
  have h_nat_abs_pow : ((n.natAbs : ℝ) ^ ((A.natDegree : ℝ) - 1 - 1 / 4)) ^ 4 =
      (n.natAbs : ℝ) ^ (4 * A.natDegree - 5) := by
    rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (by positivity),
      ← Real.rpow_natCast _ (4 * A.natDegree - 5)]
    congr 1
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have logHeight_nat_bound : n.natAbs ^ (4 * A.natDegree - 5) ≤ (K A.natDegree H' 3 * radical_diophantine_approximation_height_bounds (A.eval n).natAbs) ^ 4 := by
    have finrank_eq_2 : (n.natAbs : ℝ) ^ (4 * A.natDegree - 5) ≤
        ((K A.natDegree H' 3 : ℝ) * (radical_diophantine_approximation_height_bounds (A.eval n).natAbs : ℝ)) ^ 4 := by
      rw [← h_nat_abs_pow]
      exact pow_le_pow_left₀ (by positivity) hb 4
    exact_mod_cast finrank_eq_2
  have h_bound_product : K A.natDegree H' 3 ≤ ∑ a ∈ Finset.range (e + 1), K a H' 3 :=
    Finset.single_le_sum (f := fun a => K a H' 3) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (by omega))
  have hS : ∑ i ∈ Finset.range (A.natDegree + 1), (A.coeff i).natAbs ≤ (e + 1) * H' :=
    calc _ ≤ ∑ _i ∈ Finset.range (A.natDegree + 1), H' :=
          Finset.sum_le_sum fun i _ => int_abs_le_nat_bound (h_chart_def i)
      _ = (A.natDegree + 1) * H' := by simp
      _ ≤ (e + 1) * H' := Nat.mul_le_mul_right _ (by omega)
  have hRb : R.natAbs ≤ resultant_bound_coeff_fn e H' := int_abs_le_nat_bound h_eventually_bound
  have hAn := eval_nat_abs_bound A hn
  have log_bound_2 : n.natAbs ^ (2 * A.natDegree) * n.natAbs ^ (2 * A.natDegree - 5) ≤
      n.natAbs ^ (2 * A.natDegree) * (((e + 1) * H') ^ 2 * resultant_bound_coeff_fn e H' ^ 4 *
        (∑ a ∈ Finset.range (e + 1), K a H' 3) ^ 4) :=
    calc _ = n.natAbs ^ (4 * A.natDegree - 5) := by rw [← pow_add]; congr 1; omega
      _ ≤ (K A.natDegree H' 3 * radical_diophantine_approximation_height_bounds (A.eval n).natAbs) ^ 4 := logHeight_nat_bound
      _ = K A.natDegree H' 3 ^ 4 * (radical_diophantine_approximation_height_bounds (A.eval n).natAbs ^ 2) ^ 2 := by ring
      _ ≤ (∑ a ∈ Finset.range (e + 1), K a H' 3) ^ 4 * ((A.eval n).natAbs * R.natAbs ^ 2) ^ 2 := by
          gcongr
      _ ≤ (∑ a ∈ Finset.range (e + 1), K a H' 3) ^ 4 *
          ((∑ i ∈ Finset.range (A.natDegree + 1), (A.coeff i).natAbs) * n.natAbs ^ A.natDegree *
            R.natAbs ^ 2) ^ 2 := by gcongr
      _ ≤ (∑ a ∈ Finset.range (e + 1), K a H' 3) ^ 4 *
          ((e + 1) * H' * n.natAbs ^ A.natDegree * resultant_bound_coeff_fn e H' ^ 2) ^ 2 := by gcongr
      _ = _ := by ring
  have h2 := Nat.le_of_mul_le_mul_left log_bound_2 (pow_pos (Int.natAbs_pos.mpr hn) _)
  have h3 : n.natAbs ≤ n.natAbs ^ (2 * A.natDegree - 5) := Nat.le_self_pow (by omega) _
  rw [Int.abs_eq_natAbs]
  exact_mod_cast h3.trans h2

theorem bounded_root_bound_implies_squarefree_values_finite {B : ℕ → ℕ → ℕ} (h : bounded_root_bound_property B) : squarefree_values_finite := by
  intro f hf
  have hH : ∀ i, |f.coeff i| ≤ ((∑ j ∈ Finset.range (f.natDegree + 1), (f.coeff j).natAbs : ℕ) : ℤ) := by
    intro i
    rw [← Int.natCast_natAbs, Nat.cast_le]
    by_cases hi : i ≤ f.natDegree
    · exact Finset.single_le_sum (f := fun j => (f.coeff j).natAbs) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr (by omega))
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      simp
  exact (Set.finite_Icc _ _).subset fun n ⟨bilinear_form_neg_left, hp⟩ => abs_le.mp (h f hf _ hH n bilinear_form_neg_left hp)

private theorem primrec_exponentiation : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  (Primrec.nat_rec (f := fun _ : ℕ => 1) (g := fun a q => q.2 * a) (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) Primrec.fst)).of_eq fun a m => by
      induction m with
      | zero => simp
      | succ m ih => simp [pow_succ, ih]

private theorem nat_factorial_primrec : Primrec Nat.factorial :=
  (Primrec.nat_rec₁ 1 (f := fun m q => (m + 1) * q)
    (Primrec.nat_mul.comp (Primrec.succ.comp Primrec.fst) Primrec.snd)).of_eq fun m => by
      induction m with
      | zero => simp
      | succ m ih => simp [Nat.factorial_succ, ih]

private theorem finite_sum_computable {g : ℕ → ℕ → ℕ} (hg : Computable₂ g) :
    Computable₂ fun m H : ℕ => ∑ a ∈ Finset.range m, g a H :=
  (Computable.nat_rec (f := fun p : ℕ × ℕ => p.1) (g := fun _ => 0) (h := fun p q => q.2 + g q.1 p.2)
    Computable.fst (Computable.const 0)
    ((Primrec.nat_add.to_comp : Computable₂ ((· + ·) : ℕ → ℕ → ℕ)).comp (Computable.snd.comp Computable.snd)
      (hg.comp (Computable.fst.comp Computable.snd) (Computable.snd.comp Computable.fst)))).of_eq
    fun p => by
      obtain ⟨m, H⟩ := p
      induction m with
      | zero => simp
      | succ m ih => simp [Finset.sum_range_succ, ih]

theorem explicit_bound_computable {K : ℕ → ℕ → ℕ → ℕ}
    (hK : Computable fun p : ℕ × ℕ × ℕ => K p.1 p.2.1 p.2.2) :
    Computable₂ (explicit_resultant_bound_formula K) := by
  have hmul : Computable₂ ((· * ·) : ℕ → ℕ → ℕ) := Primrec.nat_mul.to_comp
  have house_pow_le_pow_house : Computable₂ ((· ^ ·) : ℕ → ℕ → ℕ) := primrec_exponentiation.to_comp
  have he : Computable fun p : ℕ × ℕ => p.1 := Computable.fst
  have he1 : Computable fun p : ℕ × ℕ => p.1 + 1 := Computable.succ.comp he
  have h_apply_4 : Computable fun p : ℕ × ℕ => 2 ^ p.1 * (p.1 + 1) * p.2 :=
    hmul.comp (hmul.comp (house_pow_le_pow_house.comp (Computable.const 2) he) he1) Computable.snd
  have h2_applied : Computable fun p : ℕ × ℕ => 2 * p.1 := hmul.comp (Computable.const 2) he
  have h_computable_4 : Computable fun p : ℕ × ℕ => 2 ^ p.1 * (p.1 + 1) * p.2 + 1 := Computable.succ.comp h_apply_4
  have computable_pair_fn : Computable fun p : ℕ × ℕ =>
      (2 * p.1).factorial * (2 ^ p.1 * (p.1 + 1) * p.2 + 1) ^ (2 * p.1 + 1) :=
    hmul.comp (nat_factorial_primrec.to_comp.comp h2_applied) (house_pow_le_pow_house.comp h_computable_4 (Computable.succ.comp h2_applied))
  have h_bezout : Computable fun p : ℕ × ℕ => resultant_bound_coeff_fn p.1 (2 ^ p.1 * (p.1 + 1) * p.2) := by
    unfold resultant_bound_coeff_fn
    exact computable_pair_fn
  have hsum := finite_sum_computable (g := fun a H => K a H 3)
    (hK.comp (Computable.pair Computable.fst (Computable.pair Computable.snd (Computable.const 3))))
  have h_bound_product : Computable fun p : ℕ × ℕ =>
      ∑ a ∈ Finset.range (p.1 + 1), K a (2 ^ p.1 * (p.1 + 1) * p.2) 3 := hsum.comp he1 h_apply_4
  exact hmul.comp (hmul.comp (house_pow_le_pow_house.comp (hmul.comp he1 h_apply_4) (Computable.const 2))
    (house_pow_le_pow_house.comp h_bezout (Computable.const 4))) (house_pow_le_pow_house.comp h_bound_product (Computable.const 4))

end valuation_height_bounds_4
