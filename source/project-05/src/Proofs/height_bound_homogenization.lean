module
public import Proofs.bezout_coefficient_bounds
public import Proofs.valuation_height_bounds_18

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4

open NumberField IsDedekindDomain Real Module Polynomial diophantine_approximation_height_bounds

def height_bound_fn (e H : ℕ) : ℕ :=
  (2 * (e + 1)) ^ 2 * (H * H) + (4 * (e + 1)) ^ 2 * (coefficient_bound_formula e (H * H) * 2) ^ 4 + 1

theorem height_bound_fn_monotone {e e' H H' : ℕ} (he : e ≤ e') (hH : H ≤ H') :
    height_bound_fn e H ≤ height_bound_fn e' H' := by
  have hb := coefficient_bound_monotone_valuation_height_bounds_5_2 he (Nat.mul_le_mul hH hH)
  unfold height_bound_fn
  gcongr

theorem height_bound_fn_primrec : Primrec₂ height_bound_fn := by
  have house_pow_le_pow_house : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have hE : Primrec fun p : ℕ × ℕ => p.1 + 1 := Primrec.nat_add.comp Primrec.fst (Primrec.const 1)
  have h_height_def_2 : Primrec fun p : ℕ × ℕ => p.2 * p.2 := Primrec.nat_mul.comp Primrec.snd Primrec.snd
  have hb : Primrec fun p : ℕ × ℕ => coefficient_bound_formula p.1 (p.2 * p.2) :=
    coefficient_bound_primrec.comp Primrec.fst h_height_def_2
  have ha : Primrec fun p : ℕ × ℕ => (2 * (p.1 + 1)) ^ 2 * (p.2 * p.2) :=
    Primrec.nat_mul.comp (house_pow_le_pow_house.comp (Primrec.nat_mul.comp (Primrec.const 2) hE) (Primrec.const 2)) h_height_def_2
  have hc : Primrec fun p : ℕ × ℕ => (4 * (p.1 + 1)) ^ 2 * (coefficient_bound_formula p.1 (p.2 * p.2) * 2) ^ 4 :=
    Primrec.nat_mul.comp (house_pow_le_pow_house.comp (Primrec.nat_mul.comp (Primrec.const 4) hE) (Primrec.const 2))
      (house_pow_le_pow_house.comp (Primrec.nat_mul.comp hb (Primrec.const 2)) (Primrec.const 4))
  exact Primrec.nat_add.comp (Primrec.nat_add.comp ha hc) (Primrec.const 1)

private def double_variable_polynomial_map (n : ℕ) (f : ℚ[X]) : MvPolynomial (Fin 2) ℚ :=
  ∑ i ∈ Finset.range (n + 1),
    MvPolynomial.C (f.coeff i) * MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ (n - i)

private lemma homogenize_univariate_is_homogeneous (n : ℕ) (f : ℚ[X]) : (double_variable_polynomial_map n f).IsHomogeneous n := by
  apply MvPolynomial.IsHomogeneous.sum
  intro i hi
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have h := ((MvPolynomial.isHomogeneous_C (Fin 2) (f.coeff i)).mul
    ((MvPolynomial.isHomogeneous_X ℚ (0 : Fin 2)).pow i)).mul
    ((MvPolynomial.isHomogeneous_X ℚ (1 : Fin 2)).pow (n - i))
  convert h using 1
  omega

private lemma homogenize_univariate_eval {F : Type} [Field F] [CharZero F] {n : ℕ} {f : ℚ[X]} (hf : f.natDegree ≤ n)
    (x : F) : MvPolynomial.eval ![x, 1] (MvPolynomial.map (algebraMap ℚ F) (double_variable_polynomial_map n f)) = aeval x f := by
  rw [aeval_eq_sum_range' (Nat.lt_succ_of_le hf), double_variable_polynomial_map]
  simp [Algebra.smul_def]

private lemma homogenize_univariate_monomial_form (n : ℕ) (f : ℚ[X]) :
    double_variable_polynomial_map n f = ∑ i ∈ Finset.range (n + 1),
      MvPolynomial.monomial (Finsupp.single 0 i + Finsupp.single 1 (n - i)) (f.coeff i) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial]

private lemma homogenize_univariate_support_bound (n : ℕ) (f : ℚ[X]) : (double_variable_polynomial_map n f).support.card ≤ n + 1 := by
  classical
  have hsub : (double_variable_polynomial_map n f).support ⊆ (Finset.range (n + 1)).image
      fun i => Finsupp.single 0 i + Finsupp.single 1 (n - i) := by
    rw [homogenize_univariate_monomial_form]
    intro s hs
    obtain ⟨i, hi, hsi⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hs)
    have := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hsi)
    exact Finset.mem_image.mpr ⟨i, hi, this.symm⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))

private lemma homogenize_univariate_integer_coeff {f : ℚ[X]} {D Hc : ℕ}
    (h : ∀ i, ∃ z : ℤ, |z| ≤ (Hc : ℤ) ∧ (z : ℚ) = D * f.coeff i) (n : ℕ) (s : Fin 2 →₀ ℕ) :
    ∃ z : ℤ, |z| ≤ (Hc : ℤ) ∧ (z : ℚ) = D * (double_variable_polynomial_map n f).coeff s := by
  rw [homogenize_univariate_monomial_form, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  by_cases hs : ∃ i ∈ Finset.range (n + 1), Finsupp.single 0 i + Finsupp.single 1 (n - i) = s
  · obtain ⟨i, hi, his⟩ := hs
    rw [Finset.sum_eq_single i (fun j _ hji => ite_eq_right fun hjs => hji (by
      simpa using congrArg (fun t : Fin 2 →₀ ℕ => t 0) (hjs.trans his.symm))) (absurd hi), ite_eq_left his]
    exact h i
  · rw [Finset.sum_eq_zero fun i hi => ite_eq_right fun his => hs ⟨i, hi, his⟩]
    exact ⟨0, by simp, by simp⟩

private lemma scaled_coeff_integer_bound {c : ℚ[X]} {m k D B K Hc : ℕ}
    (hc : ∀ i, ∃ z : ℤ, |z| ≤ (B : ℤ) ∧ (z : ℚ) = (Polynomial.C (m : ℚ) * c).coeff i) (hk : k ≤ K)
    (h_param_ineq : K * B ≤ Hc) (hD : D = k * m) (i : ℕ) :
    ∃ z : ℤ, |z| ≤ (Hc : ℤ) ∧ (z : ℚ) = D * c.coeff i := by
  obtain ⟨z, hz, coeff_complex_height_bound⟩ := hc i
  refine ⟨k * z, ?_, ?_⟩
  · rw [abs_mul, Nat.abs_cast]
    calc (k : ℤ) * |z| ≤ K * B := mul_le_mul (by exact_mod_cast hk) hz (abs_nonneg _) (by positivity)
      _ ≤ Hc := by exact_mod_cast h_param_ineq
  · push_cast
    rw [coeff_complex_height_bound, coeff_C_mul, hD]
    push_cast
    ring

private lemma monomial_pow_height_bound {n k : ℕ} (hn : n ≤ k) : poly_bounded_coeffs ((X : ℚ[X]) ^ n) k 1 := by
  refine ⟨by simpa using hn, fun i => ⟨if i = n then 1 else 0, by split_ifs <;> simp, ?_⟩⟩
  rw [coeff_X_pow]
  split_ifs <;> simp

private lemma eval_pair_matches_aeval {F : Type} [Field F] [CharZero F] {p q : ℚ[X]} {N : ℕ}
    (hp : p.natDegree ≤ N) (hq : q.natDegree ≤ N) (x : F) :
    (fun j => MvPolynomial.eval ![x, 1] (MvPolynomial.map (algebraMap ℚ F) (![double_variable_polynomial_map N p, double_variable_polynomial_map N q] j))) =
      ![aeval x p, aeval x q] := by
  funext j
  fin_cases j <;> simp [homogenize_univariate_eval hp, homogenize_univariate_eval hq]

private lemma ratio_approximation_bound_valuation_height_bounds_5 {H h d K L N : ℝ} (hd : 0 < d) (bound_monotone_exponent : H ≤ K * d + N * h)
    (hlo : N * h - L * d ≤ H) : |H / d - N * (h / d)| ≤ max K L := by
  have e : H / d - N * (h / d) = (H - N * h) / d := by field_simp
  rw [e, abs_div, abs_of_pos hd, div_le_iff₀ hd, abs_le]
  have hK := mul_le_mul_of_nonneg_right (le_max_left K L) hd.le
  have hL := mul_le_mul_of_nonneg_right (le_max_right K L) hd.le
  constructor <;> linarith

private lemma logHeight_upper_bound_pair {F : Type} [Field F] [NumberField F] {p q : ℚ[X]} {N : ℕ}
    (hp : p.natDegree ≤ N) (hq : q.natDegree ≤ N) {K : ℝ}
    (hK : log (max (Height.mulHeightBound (fun j => MvPolynomial.map (algebraMap ℚ F)
      (![double_variable_polynomial_map N p, double_variable_polynomial_map N q] j))) 1) ≤ K * finrank ℚ F) (x : F) :
    Height.logHeight ![aeval x p, aeval x q] ≤ K * finrank ℚ F + N * Height.logHeight ![x, 1] := by
  have hom : ∀ j, (MvPolynomial.map (algebraMap ℚ F) (![double_variable_polynomial_map N p, double_variable_polynomial_map N q] j)).IsHomogeneous N := by
    intro j
    fin_cases j <;> exact (homogenize_univariate_is_homogeneous N _).map _
  have h := Height.logHeight_eval_le hom ![x, 1]
  have boolean_component_weight := eval_pair_matches_aeval hp hq x
  rw [boolean_component_weight] at h
  linarith

private lemma logHeight_lower_bound_via_relations {F : Type} [Field F] [NumberField F] {p q : ℚ[X]} {N M : ℕ}
    (hp : p.natDegree ≤ N) (hq : q.natDegree ≤ N) {A : Fin 2 × Fin 2 → MvPolynomial (Fin 2) ℚ}
    (hA : ∀ a, (A a).IsHomogeneous M) {K : ℝ}
    (hK : log (max (Height.mulHeightBound (fun a => MvPolynomial.map (algebraMap ℚ F) (A a))) 1) ≤
      K * finrank ℚ F) {x : F}
    (hrel : ∀ k, ∑ j, MvPolynomial.eval ![x, 1] (MvPolynomial.map (algebraMap ℚ F) (A (k, j))) *
      ![aeval x p, aeval x q] j = (![x, 1] k) ^ (M + N)) :
    N * Height.logHeight ![x, 1] - (log 2 + K) * finrank ℚ F ≤
      Height.logHeight ![aeval x p, aeval x q] := by
  have hom : ∀ a, (MvPolynomial.map (algebraMap ℚ F) (A a)).IsHomogeneous M := fun a => (hA a).map _
  have boolean_component_weight := eval_pair_matches_aeval hp hq x
  have hv' := congrFun boolean_component_weight
  have h := Height.logHeight_eval_ge hom
    (fun j => MvPolynomial.map (algebraMap ℚ F) (![double_variable_polynomial_map N p, double_variable_polynomial_map N q] j)) (x := ![x, 1]) (N := N)
    (fun k => by simpa only [hv'] using hrel k)
  rw [boolean_component_weight] at h
  have hB : 0 < max (Height.mulHeightBound (fun a => MvPolynomial.map (algebraMap ℚ F) (A a))) 1 :=
    lt_of_lt_of_le one_pos (le_max_right _ _)
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin, Nat.cast_ofNat] at h
  rw [Real.log_mul (by positivity) hB.ne', Real.log_pow] at h
  rw [NumberField.totalWeight_eq_finrank] at h
  linarith

private lemma product_le_cube_bound {a b c B : ℕ} (ha : a ≤ B) (hb : b ≤ B) (hc : c ≤ B) : a * b * c ≤ B ^ 3 :=
  (Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc).trans (le_of_eq (by ring))

private lemma ht_ratio_coprime_bound {P Q : ℚ[X]} {e H₀ : ℕ} (hpq : IsCoprime P Q) (hP : poly_bounded_coeffs P e H₀)
    (hQ : poly_bounded_coeffs Q e H₀) (F : Type) [Field F] [NumberField F] (x : F) :
    |ht (aeval x P / aeval x Q) - ((max P.natDegree Q.natDegree : ℕ) : ℝ) * ht x| ≤
      (((2 * (e + 1)) ^ 2 * H₀ + (4 * (e + 1)) ^ 2 * (coefficient_bound_formula e H₀ * 2) ^ 4 + 1 : ℕ) : ℝ) := by
  set N := max P.natDegree Q.natDegree with card_def_x
  have hp : P.natDegree ≤ N := le_max_left _ _
  have hq : Q.natDegree ≤ N := le_max_right _ _
  have hNe : N ≤ e := max_le hP.1 hQ.1
  obtain ⟨B, hB⟩ : ∃ B, coefficient_bound_formula e H₀ * 2 = B := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, (2 * (e + 1)) ^ 2 * H₀ = a := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, (4 * (e + 1)) ^ 2 * B ^ 4 = b := ⟨_, rfl⟩
  rw [hB, ha, hb]
  have h_deg : ∀ j s, ∃ z : ℤ, |z| ≤ (H₀ : ℤ) ∧
      (z : ℚ) = ((1 : ℕ) : ℚ) * (![double_variable_polynomial_map N P, double_variable_polynomial_map N Q] j).coeff s := by
    intro j s
    fin_cases j
    · exact homogenize_univariate_integer_coeff (fun i => by simpa using hP.2 i) N s
    · exact homogenize_univariate_integer_coeff (fun i => by simpa using hQ.2 i) N s
  have hsupp : ∀ j, (![double_variable_polynomial_map N P, double_variable_polynomial_map N Q] j).support.card ≤ e + 1 := by
    intro j
    fin_cases j <;> exact (homogenize_univariate_support_bound N _).trans (by simp; omega)
  have hK₁ := height_bound_multivariate_valuation_height_bounds_5 ![double_variable_polynomial_map N P, double_variable_polynomial_map N Q] one_pos h_deg hsupp F
  rw [Fintype.card_fin, ha] at hK₁
  obtain ⟨L, h_good_structure_bound, hL⟩ : ∃ L : ℝ, L ≤ b + 1 ∧
      (N : ℝ) * Height.logHeight ![x, 1] - L * finrank ℚ F ≤ Height.logHeight ![aeval x P, aeval x Q] := by
    rcases Nat.eq_zero_or_pos N with valuation_bound_submodule_2 | h_pos_n
    · refine ⟨0, by positivity, ?_⟩
      rw [valuation_bound_submodule_2]
      simpa using Height.logHeight_nonneg _
    obtain ⟨c₀, e₀, hc₀, he₀, h₀, ⟨m₀, hm₀, h_main_13, hs₀⟩, ⟨m₁, hm₁, h_second_bound, hs₁⟩⟩ :=
      bezout_with_coefficient_bounds hpq hP hQ h_pos_n (monomial_pow_height_bound le_rfl)
    obtain ⟨c₁, e₁, hc₁, he₁, h₁, ⟨m₂, hm₂, h_eq_4, hs₂⟩, ⟨m₃, h_common_multiple, h_m3, hs₃⟩⟩ :=
      bezout_with_coefficient_bounds hpq hP hQ h_pos_n (f := X ^ 0) (monomial_pow_height_bound (Nat.zero_le _))
    have h_lin_form_bound : coefficient_bound_formula e H₀ * (1 + 1) = B := hB
    rw [h_lin_form_bound] at h_main_13 hs₀ h_second_bound hs₁ h_eq_4 hs₂ h_m3 hs₃
    have h_param_ineq : B ^ 3 * B ≤ B ^ 4 := le_of_eq (by ring)
    let A : Fin 2 × Fin 2 → MvPolynomial (Fin 2) ℚ :=
      fun a => double_variable_polynomial_map (N - 1) (![![c₀, e₀], ![c₁, e₁]] a.1 a.2)
    have exists_z_bound : ∀ j s, ∃ z : ℤ, |z| ≤ ((B ^ 4 : ℕ) : ℤ) ∧
        (z : ℚ) = ((m₀ * m₁ * m₂ * m₃ : ℕ) : ℚ) * (A j).coeff s := by
      rintro ⟨i, j⟩ s
      fin_cases i <;> fin_cases j
      · exact homogenize_univariate_integer_coeff (scaled_coeff_integer_bound hs₀.2 (product_le_cube_bound h_second_bound h_eq_4 h_m3) h_param_ineq (by ring)) _ s
      · exact homogenize_univariate_integer_coeff (scaled_coeff_integer_bound hs₁.2 (product_le_cube_bound h_main_13 h_eq_4 h_m3) h_param_ineq (by ring)) _ s
      · exact homogenize_univariate_integer_coeff (scaled_coeff_integer_bound hs₂.2 (product_le_cube_bound h_main_13 h_second_bound h_m3) h_param_ineq (by ring)) _ s
      · exact homogenize_univariate_integer_coeff (scaled_coeff_integer_bound hs₃.2 (product_le_cube_bound h_main_13 h_second_bound h_eq_4) h_param_ineq (by ring)) _ s
    have h_support_card_bound : ∀ j, (A j).support.card ≤ e + 1 := fun j => (homogenize_univariate_support_bound _ _).trans (by omega)
    have hK₂ := height_bound_multivariate_valuation_height_bounds_5 A (by positivity) exists_z_bound h_support_card_bound F
    rw [show Fintype.card (Fin 2 × Fin 2) = 4 by simp, hb] at hK₂
    refine ⟨log 2 + log ((b : ℝ) + 1), ?_,
      logHeight_lower_bound_via_relations hp hq (M := N - 1) (A := A) (fun a => homogenize_univariate_is_homogeneous _ _) hK₂ ?_⟩
    · have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (b : ℝ) + 1 by positivity)
      have h2 := Real.log_two_lt_d9
      norm_num at h2
      linarith
    rw [Fin.forall_fin_two]
    constructor
    · have h := congrArg (aeval x) h₀
      simp only [map_add, map_mul, map_pow, aeval_X] at h
      rw [show N - 1 + N = 2 * N - 1 by omega]
      simp only [Fin.sum_univ_two, A, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [homogenize_univariate_eval hc₀, homogenize_univariate_eval he₀, h]
    · have h := congrArg (aeval x) h₁
      simp only [map_add, map_mul, pow_zero] at h
      simp only [Fin.sum_univ_two, A, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [homogenize_univariate_eval hc₁, homogenize_univariate_eval he₁, h]
      simp
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold ht
  rw [Height.logHeight₁_div_eq_logHeight, Height.logHeight₁_eq_logHeight]
  refine (ratio_approximation_bound_valuation_height_bounds_5 hd (logHeight_upper_bound_pair hp hq hK₁ x) hL).trans (max_le ?_ ?_)
  · have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (a : ℝ) + 1 by positivity)
    have h3 : (0 : ℝ) ≤ b := b.cast_nonneg
    push_cast
    linarith
  · have h3 : (0 : ℝ) ≤ a := a.cast_nonneg
    push_cast
    linarith

theorem ht_ratio_main_bound {p q : ℚ[X]} {e H : ℕ} (hpq : IsCoprime p q) (hp : poly_cleared_bounded p e H)
    (hq : poly_cleared_bounded q e H) (F : Type) [Field F] [NumberField F] (x : F) :
    |ht (aeval x p / aeval x q) - ((max p.natDegree q.natDegree : ℕ) : ℝ) * ht x| ≤
      height_bound_fn e H := by
  obtain ⟨mp, hmp, h_extra_57, prime_int_p⟩ := hp
  obtain ⟨map_int_poly_to_rat, integrality_iff_real_cast, integrality_condition, q_le_exp_z⟩ := hq
  have hc0 : ((mp * map_int_poly_to_rat : ℕ) : ℚ) ≠ 0 := by positivity
  have hpd : (C ((mp : ℕ) : ℚ) * p).natDegree = p.natDegree := natDegree_C_mul (by positivity)
  have h_fourth_component_3 : (C ((map_int_poly_to_rat : ℕ) : ℚ) * q).natDegree = q.natDegree := natDegree_C_mul (by positivity)
  have h_poly_cond : poly_bounded_coeffs (C ((mp * map_int_poly_to_rat : ℕ) : ℚ) * p) e (H * H) := by
    refine ⟨(natDegree_C_mul hc0).trans_le (hpd ▸ prime_int_p.1), fun i => ?_⟩
    obtain ⟨z, hz, coeff_complex_height_bound⟩ := scaled_coeff_integer_bound (D := mp * map_int_poly_to_rat) prime_int_p.2 integrality_condition le_rfl (by ring) i
    exact ⟨z, hz, by rw [coeff_C_mul]; exact coeff_complex_height_bound⟩
  have h_weighted_eq : poly_bounded_coeffs (C ((mp * map_int_poly_to_rat : ℕ) : ℚ) * q) e (H * H) := by
    refine ⟨(natDegree_C_mul hc0).trans_le (h_fourth_component_3 ▸ q_le_exp_z.1), fun i => ?_⟩
    obtain ⟨z, hz, coeff_complex_height_bound⟩ := scaled_coeff_integer_bound (D := mp * map_int_poly_to_rat) q_le_exp_z.2 h_extra_57 le_rfl rfl i
    exact ⟨z, hz, by rw [coeff_C_mul]; exact coeff_complex_height_bound⟩
  have hu : IsUnit (C ((mp * map_int_poly_to_rat : ℕ) : ℚ)) := isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0)
  have hcF : algebraMap ℚ F ((mp * map_int_poly_to_rat : ℕ) : ℚ) ≠ 0 := (_root_.map_ne_zero _).mpr hc0
  have h := ht_ratio_coprime_bound ((isCoprime_mul_unit_left hu p q).mpr hpq) h_poly_cond h_weighted_eq F x
  simp only [map_mul, aeval_C] at h
  rw [mul_div_mul_left _ _ hcF, natDegree_C_mul hc0, natDegree_C_mul hc0] at h
  exact h

end valuation_height_bounds_4
