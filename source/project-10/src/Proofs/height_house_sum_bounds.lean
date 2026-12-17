import Proofs.linear_substitution_equiv
import Proofs.height_log_norm_identity
import Proofs.height_basic_properties
import Proofs.house_function_bounds

noncomputable section
namespace bounded_height_framework.D.approximation_condition_weighted_triple_approximation
open NumberField Polynomial bounded_height_framework.D.matrix_proportionality

section measure_minkowski_constructions
variable {F : Type} [Field F] [NumberField F]
open Module

theorem height_nonneg_height_and_house_sum_bounds (x : F) : 0 ≤ diophantine_approximation_height_bounds.ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem exists_integral_multiple_with_log_bound_height_and_house_sum_bounds (x : F) :
    ∃ n : ℕ, 0 < n ∧ (∃ y : 𝓞 F, (y : F) = n * x) ∧ Real.log n ≤ finrank ℚ F * diophantine_approximation_height_bounds.ht x ∧
      Real.log (max 1 (house x)) ≤ finrank ℚ F * diophantine_approximation_height_bounds.ht x := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 F) x
  have corollary_Q : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hbF : (b : F) ≠ 0 := by exact_mod_cast corollary_Q
  have hxe : algebraMap (𝓞 F) F a / algebraMap (𝓞 F) F b = (a : F) / (b : F) := rfl
  rw [hxe]
  have hF := bounded_height_framework.F.height_log_norm_identity_main F a b corollary_Q
  set I : Ideal (𝓞 F) := Ideal.span {a, b} with eq_i_def
  have h_b_in_ideal : b ∈ I := Ideal.subset_span (by simp)
  have haI : a ∈ I := Ideal.subset_span (by simp)
  obtain ⟨B, hB⟩ := Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem I).2 h_b_in_ideal)
  have hB0 : Ideal.absNorm B ≠ 0 := by
    intro h
    rw [Ideal.absNorm_eq_zero_iff] at h
    rw [h, Ideal.mul_bot, Ideal.span_singleton_eq_bot] at hB
    exact corollary_Q hB
  have hI0 : Ideal.absNorm I ≠ 0 := by
    intro h
    rw [Ideal.absNorm_eq_zero_iff] at h
    rw [h, Ideal.mem_bot] at h_b_in_ideal
    exact corollary_Q h_b_in_ideal
  have nonvanishing_log_representation : bounded_height_framework.F.log_abs_norm_algebraic_height_and_house_bound b = Real.log (Ideal.absNorm I : ℝ) + Real.log (Ideal.absNorm B : ℝ) := by
    rw [bounded_height_framework.F.log_abs_norm_algebraic_height_and_house_bound, ← Real.log_mul (by exact_mod_cast hI0) (by exact_mod_cast hB0)]
    congr 1
    rw [← Nat.cast_mul, ← map_mul, ← hB, Ideal.absNorm_span_singleton, Nat.cast_natAbs, Int.cast_abs]
  have hsum : 0 ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w ((a : F) / b))) :=
    Finset.sum_nonneg fun w _ => mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (le_max_left _ _))
  have valuation_bound_3 : 0 ≤ Real.log (Ideal.absNorm B : ℝ) := Real.log_natCast_nonneg _
  have hbound : ∀ w : InfinitePlace F, Real.log (max 1 (w ((a : F) / b))) ≤
      finrank ℚ F * diophantine_approximation_height_bounds.ht ((a : F) / b) := by
    intro w
    have h1 : (w.mult : ℝ) * Real.log (max 1 (w ((a : F) / b))) ≤
        ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (max 1 (v ((a : F) / b))) :=
      Finset.single_le_sum (f := fun v : InfinitePlace F => (v.mult : ℝ) * Real.log (max 1 (v ((a : F) / b))))
        (fun v _ => mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (le_max_left _ _))) (Finset.mem_univ w)
    have h2 : Real.log (max 1 (w ((a : F) / b))) ≤ (w.mult : ℝ) * Real.log (max 1 (w ((a : F) / b))) :=
      le_mul_of_one_le_left (Real.log_nonneg (le_max_left _ _)) (by exact_mod_cast w.mult_pos)
    linarith
  have h_approx_bound_9 := height_nonneg_height_and_house_sum_bounds ((a : F) / b)
  have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  refine ⟨Ideal.absNorm B, Nat.pos_of_ne_zero hB0, ?_, by linarith, ?_⟩
  · have hmem : (Ideal.absNorm B : 𝓞 F) * a ∈ Ideal.span {b} := by
      rw [hB, mul_comm I B]
      exact Ideal.mul_mem_mul (Ideal.absNorm_mem B) haI
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1 hmem
    refine ⟨y, ?_⟩
    have e := congrArg (algebraMap (𝓞 F) F) hy
    rw [map_mul, map_mul, map_natCast] at e
    change (y : F) * (b : F) = (Ideal.absNorm B : F) * (a : F) at e
    field_simp
    linear_combination e
  · have hB' : 0 ≤ finrank ℚ F * diophantine_approximation_height_bounds.ht ((a : F) / b) := mul_nonneg hd h_approx_bound_9
    have hh : house ((a : F) / b) ≤ Real.exp (finrank ℚ F * diophantine_approximation_height_bounds.ht ((a : F) / b)) := by
      refine bounded_height_framework.F.house_function_and_height_multiplicativity.house_le_of_uniform_bound _ (Real.exp_pos _).le fun φ => ?_
      have hw := hbound (InfinitePlace.mk φ)
      rw [InfinitePlace.apply] at hw
      have := (Real.log_le_iff_le_exp (lt_of_lt_of_le one_pos (le_max_left _ _))).1 hw
      exact (le_max_right _ _).trans this
    have hm : max 1 (house ((a : F) / b)) ≤ Real.exp (finrank ℚ F * diophantine_approximation_height_bounds.ht ((a : F) / b)) :=
      max_le (Real.one_le_exp hB') hh
    exact (Real.log_le_iff_le_exp (lt_of_lt_of_le one_pos (le_max_left _ _))).2 hm

theorem exists_common_integral_multiple_finset {ι : Type} (s : Finset ι) (x : ι → F) :
    ∃ n : ℕ, 0 < n ∧ (∀ i ∈ s, ∃ y : 𝓞 F, (y : F) = n * x i) ∧
      Real.log n ≤ ∑ i ∈ s, finrank ℚ F * diophantine_approximation_height_bounds.ht (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨n, hn, hy, hl⟩ := ih
    obtain ⟨k, hk, ⟨z, hz⟩, hlk, -⟩ := exists_integral_multiple_with_log_bound_height_and_house_sum_bounds (x i)
    refine ⟨k * n, Nat.mul_pos hk hn, fun l hl' => ?_, ?_⟩
    · rcases Finset.mem_insert.1 hl' with rfl | hl'
      · refine ⟨z * n, ?_⟩
        rw [show ((z * n : 𝓞 F) : F) = (z : F) * (n : F) by norm_cast, hz]
        push_cast
        ring
      · obtain ⟨y, hy'⟩ := hy l hl'
        refine ⟨k * y, ?_⟩
        rw [show ((k * y : 𝓞 F) : F) = (k : F) * (y : F) by norm_cast, hy']
        push_cast
        ring
    · rw [Finset.sum_insert hi, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
      linarith

theorem height_add_nat_le (y : F) (n : ℕ) : diophantine_approximation_height_bounds.ht (y + n) ≤ diophantine_approximation_height_bounds.ht y + n * Real.log 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := (bounded_height_framework.F.height_basic_properties_hold F (y + n)).1
    push_cast
    rw [← add_assoc]
    linarith

theorem height_sub_nat_le (y : F) (n : ℕ) : diophantine_approximation_height_bounds.ht (y - n) ≤ diophantine_approximation_height_bounds.ht y + n * Real.log 2 := by
  have h1 := (bounded_height_framework.F.height_basic_properties_hold F (y - n)).2.2.2.2
  have h2 := height_add_nat_le (-y) n
  have h3 := (bounded_height_framework.F.height_basic_properties_hold F y).2.2.2.2
  rw [show -(y - n) = -y + n by ring] at h1
  linarith

theorem height_div_bound_height_and_house_sum_bounds {c y : 𝓞 F} (hc : c ≠ 0) {t : F} (hy : (y : F) = c * t)
    (height_of_pair_u_one : ∀ w : InfinitePlace F, w t ≤ 2) : diophantine_approximation_height_bounds.ht t ≤ bounded_height_framework.height_bound_monomial_system.log_house c + Real.log 2 := by
  have hcF : (c : F) ≠ 0 := by exact_mod_cast hc
  have hF := bounded_height_framework.F.height_log_norm_identity_main F y c hc
  have hyc : (y : F) / c = t := by rw [hy]; field_simp
  rw [hyc] at hF
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 Module.finrank_pos
  have hsum : ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w t)) ≤ finrank ℚ F * Real.log 2 := by
    calc ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w t))
        ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log 2 :=
          Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left
            (Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le (by norm_num) (height_of_pair_u_one w)))
            (Nat.cast_nonneg _)
      _ = finrank ℚ F * Real.log 2 := by
          rw [← Finset.sum_mul]
          congr 1
          exact_mod_cast InfinitePlace.sum_mult_eq
  have hI : 0 ≤ Real.log (Ideal.absNorm (Ideal.span {y, c}) : ℝ) := Real.log_natCast_nonneg _
  have hN := (bounded_height_framework.F.house_function_and_height_multiplicativity.height_bounded_by_degree_and_log c hc).2
  have key : (finrank ℚ F : ℝ) * diophantine_approximation_height_bounds.ht t ≤ finrank ℚ F * (bounded_height_framework.height_bound_monomial_system.log_house c + Real.log 2) := by
    rw [mul_add]
    linarith
  exact le_of_mul_le_mul_left key hd

end measure_minkowski_constructions

section Integral
variable {F : Type} [Field F] [NumberField F]

def poly_house_sum_height_and_house_sum_bounds (p : analytic_growth_bounds F) : ℝ := ∑ e ∈ p.support, house (p.coeff e)

theorem house_zero_height_and_house_sum_bounds : house (0 : F) = 0 := by
  unfold house
  simp

theorem poly_house_sum_nonneg_height_and_house_sum_bounds (p : analytic_growth_bounds F) : 0 ≤ poly_house_sum_height_and_house_sum_bounds p := Finset.sum_nonneg fun _ _ => house_nonneg _

theorem poly_house_sum_extend_support (p : analytic_growth_bounds F) {s : Finset (Fin 2 →₀ ℕ)} (hs : p.support ⊆ s) :
    poly_house_sum_height_and_house_sum_bounds p = ∑ e ∈ s, house (p.coeff e) := by
  unfold poly_house_sum_height_and_house_sum_bounds
  refine Finset.sum_subset hs (fun e _ he => ?_)
  rw [MvPolynomial.mem_support_iff, not_not] at he
  rw [he, house_zero_height_and_house_sum_bounds]

theorem house_coeff_le_poly_house_sum_height_and_house_sum_bounds (p : analytic_growth_bounds F) (e : Fin 2 →₀ ℕ) : house (p.coeff e) ≤ poly_house_sum_height_and_house_sum_bounds p := by
  by_cases he : e ∈ p.support
  · exact Finset.single_le_sum (f := fun e => house (p.coeff e)) (fun _ _ => house_nonneg _) he
  · rw [MvPolynomial.mem_support_iff, not_not] at he
    rw [he, house_zero_height_and_house_sum_bounds]
    exact poly_house_sum_nonneg_height_and_house_sum_bounds p

theorem poly_house_sum_monomial_height_and_house_sum_bounds (e : Fin 2 →₀ ℕ) (c : F) : poly_house_sum_height_and_house_sum_bounds (MvPolynomial.monomial e c) = house c := by
  rw [poly_house_sum_extend_support _ MvPolynomial.support_monomial_subset, Finset.sum_singleton,
    MvPolynomial.coeff_monomial]
  simp

theorem poly_house_sum_add_le_height_and_house_sum_bounds (p q : analytic_growth_bounds F) : poly_house_sum_height_and_house_sum_bounds (p + q) ≤ poly_house_sum_height_and_house_sum_bounds p + poly_house_sum_height_and_house_sum_bounds q := by
  rw [poly_house_sum_extend_support (p + q) MvPolynomial.support_add,
    poly_house_sum_extend_support p Finset.subset_union_left, poly_house_sum_extend_support q Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun e _ => by rw [MvPolynomial.coeff_add]; exact house_add_le _ _

theorem poly_house_sum_zero_height_and_house_sum_bounds : poly_house_sum_height_and_house_sum_bounds (0 : analytic_growth_bounds F) = 0 := by simp [poly_house_sum_height_and_house_sum_bounds]

theorem poly_house_sum_finset_sum_le_height_and_house_sum_bounds {ι : Type} (s : Finset ι) (f : ι → analytic_growth_bounds F) :
    poly_house_sum_height_and_house_sum_bounds (∑ i ∈ s, f i) ≤ ∑ i ∈ s, poly_house_sum_height_and_house_sum_bounds (f i) :=
  Finset.le_sum_of_subadditive poly_house_sum_height_and_house_sum_bounds poly_house_sum_zero_height_and_house_sum_bounds.le poly_house_sum_add_le_height_and_house_sum_bounds s f

theorem poly_house_sum_mul_le_height_and_house_sum_bounds (p q : analytic_growth_bounds F) : poly_house_sum_height_and_house_sum_bounds (p * q) ≤ poly_house_sum_height_and_house_sum_bounds p * poly_house_sum_height_and_house_sum_bounds q := by
  have e : p * q = ∑ a ∈ p.support, ∑ b ∈ q.support,
      MvPolynomial.monomial (a + b) (p.coeff a * q.coeff b) := by
    conv_lhs => rw [p.as_sum, q.as_sum]
    rw [Finset.sum_mul_sum]
    simp only [MvPolynomial.monomial_mul_monomial]
  rw [e]
  calc poly_house_sum_height_and_house_sum_bounds (∑ a ∈ p.support, ∑ b ∈ q.support, MvPolynomial.monomial (a + b) (p.coeff a * q.coeff b))
      ≤ ∑ a ∈ p.support, poly_house_sum_height_and_house_sum_bounds (∑ b ∈ q.support, MvPolynomial.monomial (a + b) (p.coeff a * q.coeff b)) :=
        poly_house_sum_finset_sum_le_height_and_house_sum_bounds _ _
    _ ≤ ∑ a ∈ p.support, ∑ b ∈ q.support, house (p.coeff a) * house (q.coeff b) := by
        refine Finset.sum_le_sum fun a _ => (poly_house_sum_finset_sum_le_height_and_house_sum_bounds _ _).trans (Finset.sum_le_sum fun b _ => ?_)
        rw [poly_house_sum_monomial_height_and_house_sum_bounds]
        exact house_mul_le _ _
    _ = poly_house_sum_height_and_house_sum_bounds p * poly_house_sum_height_and_house_sum_bounds q := by
        unfold poly_house_sum_height_and_house_sum_bounds
        rw [Finset.sum_mul_sum]

theorem house_one_height_and_house_sum_bounds : house (1 : F) = 1 := by simpa using house_intCast (K := F) 1

theorem house_norm_le_one : poly_house_sum_height_and_house_sum_bounds (1 : analytic_growth_bounds F) ≤ 1 := by
  rw [← MvPolynomial.C_1, MvPolynomial.C_apply, poly_house_sum_monomial_height_and_house_sum_bounds, house_one_height_and_house_sum_bounds]

theorem house_norm_pow_le_pow (p : analytic_growth_bounds F) (k : ℕ) : poly_house_sum_height_and_house_sum_bounds (p ^ k) ≤ poly_house_sum_height_and_house_sum_bounds p ^ k := by
  induction k with
  | zero => simpa using house_norm_le_one
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (poly_house_sum_mul_le_height_and_house_sum_bounds _ _).trans (mul_le_mul_of_nonneg_right ih (poly_house_sum_nonneg_height_and_house_sum_bounds _))

theorem house_norm_C_mul_X (c : F) (i : Fin 2) : poly_house_sum_height_and_house_sum_bounds (MvPolynomial.C c * MvPolynomial.X i) = house c := by
  rw [MvPolynomial.C_mul_X_eq_monomial, poly_house_sum_monomial_height_and_house_sum_bounds]

theorem house_norm_X_eq_one (i : Fin 2) : poly_house_sum_height_and_house_sum_bounds (MvPolynomial.X i : analytic_growth_bounds F) = 1 := by
  rw [show (MvPolynomial.X i : analytic_growth_bounds F) = MvPolynomial.monomial (Finsupp.single i 1) 1 from rfl,
    poly_house_sum_monomial_height_and_house_sum_bounds, house_one_height_and_house_sum_bounds]

theorem house_norm_linear_form_bound (j : ℕ) :
    poly_house_sum_height_and_house_sum_bounds (MvPolynomial.X 0 - MvPolynomial.C (j : F) * MvPolynomial.X 1) ≤ 1 + j := by
  rw [sub_eq_add_neg, ← neg_mul, ← map_neg]
  refine (poly_house_sum_add_le_height_and_house_sum_bounds _ _).trans ?_
  rw [house_norm_X_eq_one, house_norm_C_mul_X, show -(j : F) = ((-(j : ℤ) : ℤ) : F) by push_cast; ring, house_intCast]
  simp

theorem evaluate_substitution_expansion (p : analytic_growth_bounds F) (m j : F) (c : ℕ) :
    MvPolynomial.C (m ^ c) * linear_substitution_alg_hom_linear_substitution_homogeneous_polynomials m j p = ∑ e ∈ p.support,
      MvPolynomial.C (p.coeff e * m ^ (e 0 + e 1 + c)) *
        ((MvPolynomial.X 0 - MvPolynomial.C j * MvPolynomial.X 1) ^ e 0 * MvPolynomial.X 1 ^ e 1) := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  simp only [map_mul, map_pow, linear_substitution_maps_const, linear_substitution_maps_x0, linear_substitution_maps_x1, mul_pow, pow_add]
  ring

theorem substitution_in_integral_range (p : analytic_growth_bounds F) (m j c : ℕ)
    (hint : ∀ e ∈ p.support, ∃ y : 𝓞 F, (y : F) = p.coeff e * (m : F) ^ (e 0 + e 1 + c)) :
    MvPolynomial.C ((m : F) ^ c) * linear_substitution_alg_hom_linear_substitution_homogeneous_polynomials (m : F) (j : F) p ∈
      (MvPolynomial.map (algebraMap (𝓞 F) F)).range := by
  rw [evaluate_substitution_expansion]
  refine Subring.sum_mem _ fun e he => Subring.mul_mem _ ?_ (Subring.mul_mem _ (Subring.pow_mem _ ?_ _)
    (Subring.pow_mem _ ?_ _))
  · obtain ⟨y, hy⟩ := hint e he
    exact ⟨MvPolynomial.C y, by rw [MvPolynomial.map_C, ← hy]⟩
  · refine ⟨MvPolynomial.X 0 - MvPolynomial.C (j : 𝓞 F) * MvPolynomial.X 1, ?_⟩
    simp
  · exact ⟨MvPolynomial.X 1, by simp⟩

theorem house_norm_substitution_bound (p : analytic_growth_bounds F) (m j c : ℕ) :
    poly_house_sum_height_and_house_sum_bounds (MvPolynomial.C ((m : F) ^ c) * linear_substitution_alg_hom_linear_substitution_homogeneous_polynomials (m : F) (j : F) p) ≤
      ∑ e ∈ p.support, house (p.coeff e * (m : F) ^ (e 0 + e 1 + c)) * (1 + j) ^ e 0 := by
  rw [evaluate_substitution_expansion]
  refine (poly_house_sum_finset_sum_le_height_and_house_sum_bounds _ _).trans (Finset.sum_le_sum fun e _ => ?_)
  refine (poly_house_sum_mul_le_height_and_house_sum_bounds _ _).trans ?_
  rw [MvPolynomial.C_apply, poly_house_sum_monomial_height_and_house_sum_bounds]
  refine mul_le_mul_of_nonneg_left ?_ (house_nonneg _)
  refine (poly_house_sum_mul_le_height_and_house_sum_bounds _ _).trans ?_
  have h1 := (house_norm_pow_le_pow (MvPolynomial.X 0 - MvPolynomial.C (j : F) * MvPolynomial.X 1) (e 0)).trans
    (pow_le_pow_left₀ (poly_house_sum_nonneg_height_and_house_sum_bounds _) (house_norm_linear_form_bound j) _)
  have h2 : poly_house_sum_height_and_house_sum_bounds ((MvPolynomial.X 1 : analytic_growth_bounds F) ^ e 1) ≤ 1 :=
    (house_norm_pow_le_pow _ _).trans (by rw [house_norm_X_eq_one, one_pow])
  calc poly_house_sum_height_and_house_sum_bounds ((MvPolynomial.X 0 - MvPolynomial.C (j : F) * MvPolynomial.X 1) ^ e 0) *
        poly_house_sum_height_and_house_sum_bounds ((MvPolynomial.X 1 : analytic_growth_bounds F) ^ e 1) ≤ (1 + (j : ℝ)) ^ e 0 * 1 :=
        mul_le_mul h1 h2 (poly_house_sum_nonneg_height_and_house_sum_bounds _) (by positivity)
    _ = (1 + (j : ℝ)) ^ e 0 := mul_one _

theorem house_exp_implies_log_bound {x : F} {B : ℝ} (hB : 0 ≤ B) (h : house x ≤ Real.exp B) :
    Real.log (max 1 (house x)) ≤ B :=
  (Real.log_le_iff_le_exp (lt_of_lt_of_le one_pos (le_max_left _ _))).2 (max_le (Real.one_le_exp hB) h)

theorem log_bound_implies_house_exp {x : F} {B : ℝ} (h : Real.log (max 1 (house x)) ≤ B) : house x ≤ Real.exp B :=
  (le_max_right 1 _).trans ((Real.log_le_iff_le_exp (lt_of_lt_of_le one_pos (le_max_left _ _))).1 h)

omit [NumberField F] in
theorem homogeneous_support_bound {P : analytic_growth_bounds F} {n : ℕ} (hP : P.IsHomogeneous n) :
    P.support.card ≤ n + 1 := by
  calc P.support.card ≤ (Finset.range (n + 1)).card := by
        refine Finset.card_le_card_of_injOn (fun e => e 0) ?_ ?_
        · intro e he
          have h := hP (MvPolynomial.mem_support_iff.1 he)
          rw [finsupp_weight_fin_two] at h
          simp only [Finset.coe_range, Set.mem_Iio]
          omega
        · intro e he e' coroot_commutes_with_other_e h
          exact homogeneous_support_unique_degree hP he coroot_commutes_with_other_e 0 h
    _ = n + 1 := Finset.card_range _

theorem house_coeff_substitution_log_bound {p : analytic_growth_bounds F} {n : ℕ} (hp : p.IsHomogeneous n) (m j c : ℕ)
    (hm : 1 ≤ m) {L : ℝ} (hL : 0 ≤ L) (hpL : ∀ e, Real.log (max 1 (house (p.coeff e))) ≤ L)
    (h_support_finite_3 : Real.log m ≤ L) (e' : Fin 2 →₀ ℕ) :
    Real.log (max 1 (house ((MvPolynomial.C ((m : F) ^ c) * linear_substitution_alg_hom_linear_substitution_homogeneous_polynomials (m : F) (j : F) p).coeff e'))) ≤
      n + (1 + n + c) * L + n * j := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have h_m_le_exp_l : (m : ℝ) ≤ Real.exp L := (Real.log_le_iff_le_exp hm0).1 h_support_finite_3
  have log_height_bound : ∀ e ∈ p.support, house (p.coeff e * (m : F) ^ (e 0 + e 1 + c)) * (1 + (j : ℝ)) ^ e 0 ≤
      Real.exp ((1 + n + c) * L + n * j) := by
    intro e he
    have hw := hp (MvPolynomial.mem_support_iff.1 he)
    rw [finsupp_weight_fin_two] at hw
    rw [hw]
    have h1 : house (p.coeff e) ≤ Real.exp L := log_bound_implies_house_exp (hpL e)
    have h2 : house ((m : F) ^ (n + c)) ≤ Real.exp L ^ (n + c) := by
      rw [show ((m : F) ^ (n + c)) = (((m ^ (n + c) : ℕ) : ℤ) : F) by push_cast; ring, house_intCast]
      push_cast
      rw [abs_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) h_m_le_exp_l _
    have h3 : (1 + (j : ℝ)) ^ e 0 ≤ Real.exp j ^ n :=
      calc (1 + (j : ℝ)) ^ e 0 ≤ Real.exp j ^ e 0 :=
            pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (j : ℝ)]) _
        _ ≤ Real.exp j ^ n := pow_le_pow_right₀ (Real.one_le_exp (Nat.cast_nonneg _)) (by omega)
    calc house (p.coeff e * (m : F) ^ (n + c)) * (1 + (j : ℝ)) ^ e 0
        ≤ (Real.exp L * Real.exp L ^ (n + c)) * Real.exp j ^ n :=
          mul_le_mul ((house_mul_le _ _).trans (mul_le_mul h1 h2 (house_nonneg _) (Real.exp_pos _).le)) h3
            (by positivity) (by positivity)
      _ = Real.exp ((1 + n + c) * L + n * j) := by
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
          congr 1
          push_cast
          ring
  have hsum := house_norm_substitution_bound p m j c
  have hcard := homogeneous_support_bound hp
  have hT : 0 ≤ (n : ℝ) + (1 + n + c) * L + n * j := by positivity
  refine house_exp_implies_log_bound hT ?_
  refine (house_coeff_le_poly_house_sum_height_and_house_sum_bounds _ _).trans (hsum.trans ?_)
  calc ∑ e ∈ p.support, house (p.coeff e * (m : F) ^ (e 0 + e 1 + c)) * (1 + (j : ℝ)) ^ e 0
      ≤ ∑ e ∈ p.support, Real.exp ((1 + n + c) * L + n * j) := Finset.sum_le_sum log_height_bound
    _ = p.support.card * Real.exp ((1 + n + c) * L + n * j) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ Real.exp n * Real.exp ((1 + n + c) * L + n * j) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        calc (p.support.card : ℝ) ≤ n + 1 := by exact_mod_cast hcard
          _ ≤ Real.exp n := by linarith [Real.add_one_le_exp (n : ℝ)]
    _ = Real.exp (n + (1 + n + c) * L + n * j) := by rw [← Real.exp_add]; ring_nf

end Integral

end bounded_height_framework.D.approximation_condition_weighted_triple_approximation
