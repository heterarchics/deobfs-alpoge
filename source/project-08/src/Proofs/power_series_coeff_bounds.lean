module
public import Proofs.bounded_coefficient_polynomial

@[expose] public section

namespace valuation_height_bounds_4.power_series_coeff_bounds

open diophantine_approximation_height_bounds Real PowerSeries Matrix

def factorial_scaling (n : ℕ) : ℕ := 6 * (3 * n + 1).factorial

noncomputable def power_series_from_poly_family (P : ℕ → Polynomial ℤ) (M : ℕ) : (Polynomial ℤ)⟦X⟧ :=
  PowerSeries.mk fun n => Polynomial.C (((factorial_scaling M / factorial_scaling n) ^ (100 * n) : ℕ) : ℤ) * P n

noncomputable def composite_power_series (P : ℕ → Polynomial ℤ) (M : ℕ) (j₀ : ℤ) (k : ℕ × ℕ) :
    (Polynomial ℤ)⟦X⟧ :=
  (C (Polynomial.C j₀) + C (Polynomial.C ((factorial_scaling M : ℤ) ^ 100)) * X) ^ k.1 *
    (C (Polynomial.C j₀) + power_series_from_poly_family P M) ^ k.2

noncomputable def coeff_composite_power_series (P : ℕ → Polynomial ℤ) (M : ℕ) (j₀ : ℤ) (k : ℕ × ℕ) (m : ℕ) :
    Polynomial ℤ :=
  coeff m (composite_power_series P M j₀ k)

noncomputable def weighted_polynomial_transform (p h : ℕ) (a b : ℤ) (w : Polynomial ℤ) (m : ℕ) :
    Polynomial ℤ :=
  ∑ i ∈ Finset.range (m + 1), Polynomial.C (w.coeff i * (p : ℤ) ^ (h * (m - i))) *
    (Polynomial.C a + Polynomial.C b * Polynomial.X) ^ (2 * h * i)

noncomputable def partial_norm_sum (m : ℕ) (f : ℂ⟦X⟧) : ℝ :=
  ∑ n ∈ Finset.range (m + 1), ‖coeff n f‖

def threshold_bound_power_series_coeff_bounds (M : ℕ) : ℕ :=
  1728 + factorial_scaling M ^ 100 + (M + 1) ^ 2 * factorial_scaling M ^ (300 * M)

theorem lift_coeff_degree_bound {f g : (Polynomial ℤ)⟦X⟧}
    (hf : ∀ n, (coeff n f).natDegree ≤ n) (hg : ∀ n, (coeff n g).natDegree ≤ n) (n : ℕ) :
    (coeff n (f * g)).natDegree ≤ n := by
  rw [coeff_mul]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  refine (Polynomial.natDegree_mul_le).trans ?_
  have := hf x.1
  have := hg x.2
  omega

theorem coeff_natDegree_le_add {f g : (Polynomial ℤ)⟦X⟧}
    (hf : ∀ n, (coeff n f).natDegree ≤ n) (hg : ∀ n, (coeff n g).natDegree ≤ n) (n : ℕ) :
    (coeff n (f + g)).natDegree ≤ n := by
  rw [map_add]
  exact (Polynomial.natDegree_add_le _ _).trans (max_le (hf n) (hg n))

theorem coeff_natDegree_le_pow {f : (Polynomial ℤ)⟦X⟧}
    (hf : ∀ n, (coeff n f).natDegree ≤ n) (k n : ℕ) :
    (coeff n (f ^ k)).natDegree ≤ n := by
  induction k generalizing n with
  | zero =>
    rw [pow_zero, coeff_one]
    split_ifs <;> simp
  | succ k ih => rw [pow_succ]; exact lift_coeff_degree_bound ih hf n

theorem coeff_natDegree_le_constant (c : ℤ) (n : ℕ) :
    (coeff n (C (Polynomial.C c) : (Polynomial ℤ)⟦X⟧)).natDegree ≤ n := by
  rw [coeff_C]
  split_ifs <;> simp

theorem coeff_natDegree_le_linear (c : ℤ) (n : ℕ) :
    (coeff n (C (Polynomial.C c) * X : (Polynomial ℤ)⟦X⟧)).natDegree ≤ n := by
  rw [coeff_C_mul, coeff_X]
  split_ifs <;> simp

theorem coeff_natDegree_le_auxiliary (P : ℕ → Polynomial ℤ) (hP : ∀ n, (P n).natDegree ≤ n)
    (M : ℕ) (j₀ : ℤ) (k : ℕ × ℕ) (m : ℕ) : (coeff_composite_power_series P M j₀ k m).natDegree ≤ m := by
  have hs : ∀ n, (coeff n (power_series_from_poly_family P M)).natDegree ≤ n := fun n => by
    rw [power_series_from_poly_family, coeff_mk]
    exact (Polynomial.natDegree_C_mul_le _ _).trans (hP n)
  exact lift_coeff_degree_bound
    (coeff_natDegree_le_pow (coeff_natDegree_le_add (coeff_natDegree_le_constant j₀)
      (coeff_natDegree_le_linear _)) _)
    (coeff_natDegree_le_pow (coeff_natDegree_le_add (coeff_natDegree_le_constant j₀) hs) _) m

theorem rescale_const {K : Type} [Field K] (t r : K) : rescale t (C r) = C r := by
  ext n
  rw [coeff_rescale, coeff_C]
  split_ifs with h
  · subst h; simp
  · simp

theorem mvpolynomial_aeval_bilinear_expansion {K : Type} [Field K] [CharZero K] (D : ℕ)
    (c : Fin (D + 1) × Fin (D + 1) → ℚ) (x y : K⟦X⟧) :
    MvPolynomial.aeval ![x, y] (bivariate_polynomial_from_coefficients_valuation_height_bounds_5 D c) =
      ∑ k, C (c k : K) * x ^ (k.1 : ℕ) * y ^ (k.2 : ℕ) := by
  simp only [bivariate_polynomial_from_coefficients_valuation_height_bounds_5, map_sum, map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, PowerSeries.algebraMap_apply]
  rfl

theorem divisibility_iff_coefficient_vanishing (P : ℕ → Polynomial ℤ) (M D : ℕ) (j₀ : ℤ)
    {K : Type} [Field K] [CharZero K] (u : K) (φ : K⟦X⟧)
    (hφ : ∀ n < M, ((factorial_scaling n : ℕ) : K) ^ (100 * n) * coeff n φ = Polynomial.aeval u (P n))
    (c : Fin (D + 1) × Fin (D + 1) → ℚ) :
    (X : K⟦X⟧) ^ M ∣ MvPolynomial.aeval ![C (j₀ : K) + X, C (j₀ : K) + φ] (bivariate_polynomial_from_coefficients_valuation_height_bounds_5 D c) ↔
      ∀ m < M, ∑ k, (c k : K) * Polynomial.aeval u (coeff_composite_power_series P M j₀ ((k.1 : ℕ), (k.2 : ℕ)) m) = 0 := by
  classical
  have norm_pos_x : ((factorial_scaling M : ℕ) : K) ≠ 0 := by
    have : 0 < factorial_scaling M := by unfold factorial_scaling; positivity
    exact_mod_cast this.ne'
  set g : K := ((factorial_scaling M : ℕ) : K) ^ 100 with hg
  have hg0 : g ≠ 0 := pow_ne_zero _ norm_pos_x
  set t : K := g⁻¹ with ht
  have height_of_finite_family_nonneg : t ≠ 0 := inv_ne_zero hg0
  have divisibility_property_for_object : t * g = 1 := inv_mul_cancel₀ hg0
  have key : ∀ n, t ^ n * ((factorial_scaling M : ℕ) : K) ^ (100 * n) = 1 := by
    intro n
    rw [pow_mul, ← hg, ← mul_pow, divisibility_property_for_object, one_pow]
  set ev : Polynomial ℤ →+* K := (Polynomial.aeval u : Polynomial ℤ →ₐ[ℤ] K).toRingHom with homogeneous_form_eval_diophantine_approximation_main_2
  have h_ratfunc_eval_pair : ∀ z : ℤ, ev (Polynomial.C z) = (z : K) := by
    intro z; simp [homogeneous_form_eval_diophantine_approximation_main_2]
  set ψ : K⟦X⟧ := PowerSeries.map ev (power_series_from_poly_family P M) with hψ
  have h1 : (X : K⟦X⟧) ^ M ∣ φ - rescale t ψ := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro n hn
    rw [map_sub, coeff_rescale, hψ, coeff_map, power_series_from_poly_family, coeff_mk, map_mul, h_ratfunc_eval_pair]
    have log_height_division_bound : factorial_scaling n ∣ factorial_scaling M := by
      simp only [factorial_scaling]
      exact Nat.mul_dvd_mul_left 6 (Nat.factorial_dvd_factorial (by omega))
    have hcast : ((factorial_scaling M / factorial_scaling n : ℕ) : K) * (factorial_scaling n : K) = factorial_scaling M := by
      rw [← Nat.cast_mul, Nat.div_mul_cancel log_height_division_bound]
    have form_eval_eq : ev (P n) = Polynomial.aeval u (P n) := rfl
    rw [form_eval_eq, ← hφ n hn]
    have hfin : t ^ n * (((factorial_scaling M / factorial_scaling n : ℕ) : K) ^ (100 * n) *
        ((factorial_scaling n : K) ^ (100 * n) * coeff n φ)) = coeff n φ := by
      rw [← mul_assoc (((factorial_scaling M / factorial_scaling n : ℕ) : K) ^ (100 * n)), ← mul_pow, hcast,
        ← mul_assoc,
        key, one_mul]
    simp only [Int.cast_pow, Int.cast_natCast, Nat.cast_pow] at hfin ⊢
    rw [hfin, sub_self]
  have h2 : (X : K⟦X⟧) ^ M ∣
      MvPolynomial.aeval ![C (j₀ : K) + X, C (j₀ : K) + φ] (bivariate_polynomial_from_coefficients_valuation_height_bounds_5 D c) -
        MvPolynomial.aeval ![C (j₀ : K) + X, C (j₀ : K) + rescale t ψ] (bivariate_polynomial_from_coefficients_valuation_height_bounds_5 D c) := by
    rw [mvpolynomial_aeval_bilinear_expansion, mvpolynomial_aeval_bilinear_expansion, ← Finset.sum_sub_distrib]
    apply Finset.dvd_sum
    intro k _
    rw [← mul_sub]
    apply dvd_mul_of_dvd_right
    refine h1.trans ?_
    have := sub_dvd_pow_sub_pow (C (j₀ : K) + φ) (C (j₀ : K) + rescale t ψ) (k.2 : ℕ)
    rwa [add_sub_add_left_eq_sub] at this
  have h3 : (X : K⟦X⟧) ^ M ∣
      MvPolynomial.aeval ![C (j₀ : K) + X, C (j₀ : K) + φ] (bivariate_polynomial_from_coefficients_valuation_height_bounds_5 D c) ↔
      (X : K⟦X⟧) ^ M ∣
        MvPolynomial.aeval ![C (j₀ : K) + X, C (j₀ : K) + rescale t ψ] (bivariate_polynomial_from_coefficients_valuation_height_bounds_5 D c) := by
    constructor
    · intro hb
      have := dvd_sub hb h2
      rwa [sub_sub_cancel] at this
    · intro hc
      have := dvd_add h2 hc
      rwa [sub_add_cancel] at this
  set F : K⟦X⟧ := ∑ k : Fin (D + 1) × Fin (D + 1),
    C (c k : K) * PowerSeries.map ev (composite_power_series P M j₀ ((k.1 : ℕ), (k.2 : ℕ))) with hF
  have hmono : ∀ k : ℕ × ℕ, PowerSeries.map ev (composite_power_series P M j₀ k) =
      (C (j₀ : K) + C g * X) ^ k.1 * (C (j₀ : K) + ψ) ^ k.2 := by
    intro k
    simp only [composite_power_series, map_mul, map_pow, map_add, PowerSeries.map_C, PowerSeries.map_X, h_ratfunc_eval_pair,
      hψ]
    congr 3
    simp [hg]
  have h4 : rescale t F =
      MvPolynomial.aeval ![C (j₀ : K) + X, C (j₀ : K) + rescale t ψ] (bivariate_polynomial_from_coefficients_valuation_height_bounds_5 D c) := by
    rw [mvpolynomial_aeval_bilinear_expansion, hF, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hX : C g * (C t * X) = (X : K⟦X⟧) := by
      rw [← mul_assoc, ← map_mul, mul_comm g t, divisibility_property_for_object, map_one, one_mul]
    rw [hmono]
    simp only [map_mul, map_pow, map_add, rescale_const, rescale_X, hX]
    ring
  rw [h3, ← h4, PowerSeries.X_pow_dvd_iff]
  refine forall₂_congr fun m _ => ?_
  rw [coeff_rescale, hF, map_sum]
  simp only [coeff_C_mul, coeff_map]
  rw [mul_eq_zero, or_iff_right (pow_ne_zero _ height_of_finite_family_nonneg)]
  rfl

theorem aeval_substitution_identity_power_series_coeff_bounds {K : Type} [Field K] (p h : ℕ) (a b : ℤ) (w : Polynomial ℤ)
    (m : ℕ) (hw : w.natDegree ≤ m) (θ : K) (hp : (p : K) ≠ 0) :
    (p : K) ^ (h * m) * Polynomial.aeval (((a : K) + b * θ) ^ (2 * h) / (p : K) ^ h) w =
      Polynomial.aeval θ (weighted_polynomial_transform p h a b w m) := by
  rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hw), Finset.mul_sum]
  simp only [weighted_polynomial_transform, map_sum, map_mul, map_pow, map_add, Polynomial.aeval_X,
    eq_intCast, map_intCast, map_natCast]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have house_pow_le_pow_house : (p : K) ^ (h * m) = (p : K) ^ (h * (m - i)) * ((p : K) ^ h) ^ i := by
    rw [← pow_mul, ← pow_add]
    congr 1
    rw [← Nat.mul_add, Nat.sub_add_cancel hi']
  have hph : ((p : K) ^ h) ^ i ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hp)
  rw [zsmul_eq_mul, house_pow_le_pow_house, div_pow, ← pow_mul, ← pow_mul]
  field_simp

theorem aeval_quadratic_mod_reduction {K : Type} [CommRing K] (mp R : Polynomial ℤ)
    (hmp : mp.Monic) (h_deg_eq_two : mp.natDegree = 2) (θ : K) (hθ : Polynomial.aeval θ mp = 0) :
    Polynomial.aeval θ R = ((R %ₘ mp).coeff 0 : K) + ((R %ₘ mp).coeff 1 : K) * θ := by
  rw [← Polynomial.aeval_modByMonic_eq_self_of_root hθ]
  have total_coeff_degree : (R %ₘ mp).degree ≤ 1 := by
    have kernel_nonzero : mp ≠ 1 := by
      rintro rfl
      simp at h_deg_eq_two
    have h1 := Polynomial.natDegree_modByMonic_lt R hmp kernel_nonzero
    have h2 : (R %ₘ mp).natDegree ≤ 1 := by omega
    simpa using Polynomial.degree_le_of_natDegree_le h2
  conv_lhs => rw [Polynomial.eq_X_add_C_of_degree_le_one total_coeff_degree]
  simp only [map_add, map_mul, Polynomial.aeval_X, eq_intCast, map_intCast]
  ring

theorem coeff_bound_on_unit_circle_power_series_coeff_bounds (mp R : Polynomial ℤ) (hmp : mp.Monic)
    (h_deg_eq_two : mp.natDegree = 2) (n_dim : ℂ) (h_continuous_theta : Polynomial.aeval n_dim mp = 0)
    (h_im_lower_bound : 1 / 2 ≤ |n_dim.im|) (h_bounded_dependence_8 : ‖n_dim‖ = 1) :
    |((R %ₘ mp).coeff 0 : ℝ)| ≤ 3 * ‖Polynomial.aeval n_dim R‖ ∧
      |((R %ₘ mp).coeff 1 : ℝ)| ≤ 3 * ‖Polynomial.aeval n_dim R‖ := by
  have key := aeval_quadratic_mod_reduction mp R hmp h_deg_eq_two n_dim h_continuous_theta
  set z := Polynomial.aeval n_dim R
  set α := (R %ₘ mp).coeff 0
  set β := (R %ₘ mp).coeff 1
  have hasFDeriv_im_of_hasDerivAt : z.im = (β : ℝ) * n_dim.im := by rw [key]; simp
  have hβ : |(β : ℝ)| ≤ 2 * ‖z‖ := by
    have h1 : |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm z
    rw [hasFDeriv_im_of_hasDerivAt, abs_mul] at h1
    nlinarith [mul_le_mul_of_nonneg_left h_im_lower_bound (abs_nonneg (β : ℝ))]
  have hα : |(α : ℝ)| ≤ 3 * ‖z‖ := by
    have hz : (α : ℂ) = z - β * n_dim := by rw [key]; ring
    calc |(α : ℝ)| = ‖(α : ℂ)‖ := (Complex.norm_intCast α).symm
      _ = ‖z - β * n_dim‖ := by rw [hz]
      _ ≤ ‖z‖ + ‖(β : ℂ) * n_dim‖ := norm_sub_le _ _
      _ = ‖z‖ + |(β : ℝ)| := by rw [norm_mul, h_bounded_dependence_8, mul_one, Complex.norm_intCast]
      _ ≤ 3 * ‖z‖ := by linarith
  exact ⟨hα, hβ.trans (by linarith [norm_nonneg z])⟩

theorem sup_coeff_mul_submultiplicative (m : ℕ) (f g : ℂ⟦X⟧) :
    partial_norm_sum m (f * g) ≤ partial_norm_sum m f * partial_norm_sum m g := by
  unfold partial_norm_sum
  have hdisj : ((Finset.range (m + 1) : Finset ℕ) : Set ℕ).PairwiseDisjoint
      (fun n => Finset.HasAntidiagonal.antidiagonal n) := by
    intro a _ b _ hab
    rw [Function.onFun, Finset.disjoint_left]
    intro x hxa hxb
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hxa hxb
    exact hab (hxa.symm.trans hxb)
  calc ∑ n ∈ Finset.range (m + 1), ‖coeff n (f * g)‖
      ≤ ∑ n ∈ Finset.range (m + 1), ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n,
          ‖coeff x.1 f‖ * ‖coeff x.2 g‖ := by
        gcongr with n hn
        rw [coeff_mul]
        exact (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun x _ => norm_mul _ _))
    _ = ∑ x ∈ (Finset.range (m + 1)).biUnion (fun n => Finset.HasAntidiagonal.antidiagonal n),
          ‖coeff x.1 f‖ * ‖coeff x.2 g‖ := (Finset.sum_biUnion hdisj).symm
    _ ≤ ∑ x ∈ Finset.range (m + 1) ×ˢ Finset.range (m + 1), ‖coeff x.1 f‖ * ‖coeff x.2 g‖ := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro x hx
          simp only [Finset.mem_biUnion, Finset.mem_range, Finset.HasAntidiagonal.mem_antidiagonal] at hx
          obtain ⟨n, hn, hx⟩ := hx
          simp only [Finset.mem_product, Finset.mem_range]
          omega
        · intros; positivity
    _ = _ := by rw [Finset.sum_product, Finset.sum_mul_sum]

lemma aeval_norm_bound_power_series_coeff_bounds {f : Polynomial ℤ} {c : ℝ} (hc : ∀ i, |(f.coeff i : ℝ)| ≤ c)
    {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖Polynomial.aeval z f‖ ≤ (f.natDegree + 1) * c := by
  rw [Polynomial.aeval_eq_sum_range]
  calc _ ≤ ∑ i ∈ Finset.range (f.natDegree + 1), ‖f.coeff i • z ^ i‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ Finset.range (f.natDegree + 1), c := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [zsmul_eq_mul, norm_mul, norm_pow]
        calc _ ≤ |(f.coeff i : ℝ)| * 1 := by
              gcongr
              · simp [Complex.norm_intCast]
              · exact pow_le_one₀ (norm_nonneg _) hz
          _ ≤ c := by simpa using hc i
    _ = _ := by simp

noncomputable abbrev power_series_map_aeval (u : ℂ) : (Polynomial ℤ)⟦X⟧ →+* ℂ⟦X⟧ :=
  PowerSeries.map (Polynomial.aeval u).toRingHom

lemma sup_coeff_nonneg (m : ℕ) (f : ℂ⟦X⟧) : 0 ≤ partial_norm_sum m f :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

lemma coeff_le_sup_coeff {m n : ℕ} (h : n ≤ m) (f : ℂ⟦X⟧) :
    ‖coeff n f‖ ≤ partial_norm_sum m f :=
  Finset.single_le_sum (f := fun n => ‖coeff n f‖) (fun _ _ => norm_nonneg _)
    (show n ∈ Finset.range (m + 1) from Finset.mem_range.mpr (by omega))

lemma formal_mult_seminorm_triangle_ineq (m : ℕ) (f g : ℂ⟦X⟧) :
    partial_norm_sum m (f + g) ≤ partial_norm_sum m f + partial_norm_sum m g := by
  unfold partial_norm_sum
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun n _ => by rw [map_add]; exact norm_add_le _ _

lemma formal_mult_seminorm_constant (m : ℕ) (a : ℂ) : partial_norm_sum m (C a) = ‖a‖ := by
  unfold partial_norm_sum
  rw [Finset.sum_eq_single 0]
  · simp
  · intro n _ hn; simp [coeff_C, hn]
  · intro h; simp at h

lemma formal_mult_seminorm_const_mul_X (m : ℕ) (a : ℂ) : partial_norm_sum m (C a * X) ≤ ‖a‖ := by
  unfold partial_norm_sum
  calc _ ≤ ∑ n ∈ Finset.range (m + 2), ‖coeff n (C a * X)‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => by simp only [Finset.mem_range] at hx ⊢; omega)
          fun _ _ _ => norm_nonneg _
    _ = ‖coeff 1 (C a * X)‖ := by
        refine Finset.sum_eq_single_of_mem 1 (Finset.mem_range.mpr (by omega)) fun n _ hn => ?_
        simp [coeff_C_mul, coeff_X, hn]
    _ = ‖a‖ := by simp

lemma formal_mult_seminorm_one (m : ℕ) : partial_norm_sum m (1 : ℂ⟦X⟧) = 1 := by
  rw [← map_one (C (R := ℂ)), formal_mult_seminorm_constant, norm_one]

lemma formal_mult_seminorm_pow_submultiplicative (m : ℕ) (f : ℂ⟦X⟧) (k : ℕ) :
    partial_norm_sum m (f ^ k) ≤ partial_norm_sum m f ^ k := by
  induction k with
  | zero => simp [formal_mult_seminorm_one]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (sup_coeff_mul_submultiplicative m _ _).trans
      (mul_le_mul_of_nonneg_right ih (sup_coeff_nonneg m f))

lemma lower_bound_one_power_series_coeff_bounds (n : ℕ) : 1 ≤ factorial_scaling n := by
  unfold factorial_scaling; have := Nat.factorial_pos (3 * n + 1); omega

lemma monotone_power_series_coeff_bounds {n M : ℕ} (h : n ≤ M) : factorial_scaling n ≤ factorial_scaling M := by
  unfold factorial_scaling
  exact Nat.mul_le_mul_left _ (Nat.factorial_le (by omega))

lemma growth_inequality_power_series_coeff_bounds {n M : ℕ} (hn : n ≤ M) :
    (factorial_scaling M / factorial_scaling n) ^ (100 * n) * ((n + 1) * factorial_scaling n ^ (200 * n)) ≤
      (M + 1) * factorial_scaling M ^ (300 * M) := by
  have hc := lower_bound_one_power_series_coeff_bounds M
  calc _ ≤ factorial_scaling M ^ (100 * n) * ((M + 1) * factorial_scaling M ^ (200 * n)) := by
        gcongr
        all_goals first | exact Nat.div_le_self _ _ | omega | exact monotone_power_series_coeff_bounds hn
    _ ≤ factorial_scaling M ^ (100 * M) * ((M + 1) * factorial_scaling M ^ (200 * M)) := by
        gcongr
    _ = (M + 1) * factorial_scaling M ^ (300 * M) := by ring_nf

theorem aeval_polynomial_combination_bound (P : ℕ → Polynomial ℤ)
    (hPdeg : ∀ n, (P n).natDegree ≤ n)
    (h_coeff_nat_abs_bound : ∀ n i, ((P n).coeff i).natAbs ≤ factorial_scaling n ^ (200 * n))
    (M : ℕ) (j₀ : ℤ) (sieve_bound : |j₀| ≤ 1728) (D : ℕ) (k : ℕ × ℕ) (from_membership : k.1 ≤ D) (transfer_prop_a : k.2 ≤ D)
    (m : ℕ) (hm : m < M) (u : ℂ) (hu : ‖u‖ = 1) :
    ‖Polynomial.aeval u (coeff_composite_power_series P M j₀ k m)‖ ≤ (threshold_bound_power_series_coeff_bounds M : ℝ) ^ (2 * D) := by
  have hc1 : (1 : ℝ) ≤ factorial_scaling M := by exact_mod_cast lower_bound_one_power_series_coeff_bounds M
  have hc0 : (0 : ℝ) ≤ factorial_scaling M := zero_le_one.trans hc1
  have hypothesis_x := pow_nonneg hc0 100
  have pow_nonneg_300m := pow_nonneg hc0 (300 * M)
  have hB1 : (1 : ℝ) ≤ threshold_bound_power_series_coeff_bounds M := by
    unfold threshold_bound_power_series_coeff_bounds; push_cast; nlinarith
  have hj : ‖((j₀ : ℤ) : ℂ)‖ ≤ 1728 := by rw [Complex.norm_intCast]; exact_mod_cast sieve_bound
  have hg : ∀ a : ℤ, (Polynomial.aeval u).toRingHom (Polynomial.C a) = (a : ℂ) := by
    intro a; simp
  have h1 : partial_norm_sum m (power_series_map_aeval u (C (Polynomial.C j₀) +
      C (Polynomial.C ((factorial_scaling M : ℤ) ^ 100)) * X)) ≤ threshold_bound_power_series_coeff_bounds M := by
    rw [map_add, map_mul, PowerSeries.map_C, PowerSeries.map_C, PowerSeries.map_X, hg, hg]
    calc _ ≤ _ := formal_mult_seminorm_triangle_ineq m _ _
      _ ≤ 1728 + (factorial_scaling M : ℝ) ^ 100 := by
          rw [formal_mult_seminorm_constant]
          gcongr
          refine (formal_mult_seminorm_const_mul_X m _).trans (le_of_eq ?_)
          push_cast; rw [norm_pow, Complex.norm_natCast]
      _ ≤ threshold_bound_power_series_coeff_bounds M := by
          unfold threshold_bound_power_series_coeff_bounds; push_cast; nlinarith
  have log_height_bound : ∀ n ≤ m, ‖coeff n (power_series_map_aeval u (power_series_from_poly_family P M))‖ ≤
      ((M + 1) * factorial_scaling M ^ (300 * M) : ℕ) := by
    intro n hn
    rw [PowerSeries.coeff_map, power_series_from_poly_family, coeff_mk]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, eq_intCast, Int.cast_natCast,
      norm_mul]
    have h_find_spec : ‖Polynomial.aeval u (P n)‖ ≤ (n + 1) * (factorial_scaling n ^ (200 * n) : ℕ) := by
      calc _ ≤ ((P n).natDegree + 1) * ((factorial_scaling n ^ (200 * n) : ℕ) : ℝ) :=
            aeval_norm_bound_power_series_coeff_bounds (fun i => by
              rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast h_coeff_nat_abs_bound n i) hu.le
        _ ≤ _ := by gcongr; exact_mod_cast hPdeg n
    calc _ ≤ (((factorial_scaling M / factorial_scaling n) ^ (100 * n) : ℕ) : ℝ) *
          ((n + 1) * (factorial_scaling n ^ (200 * n) : ℕ)) := by
          gcongr
          all_goals simp [map_natCast]
      _ ≤ _ := by exact_mod_cast growth_inequality_power_series_coeff_bounds (M := M) (n := n) (by omega)
  have h2 : partial_norm_sum m (power_series_map_aeval u (C (Polynomial.C j₀) + power_series_from_poly_family P M)) ≤ threshold_bound_power_series_coeff_bounds M := by
    rw [map_add, PowerSeries.map_C, hg]
    calc _ ≤ _ := formal_mult_seminorm_triangle_ineq m _ _
      _ ≤ 1728 + ((M + 1) * ((M + 1) * factorial_scaling M ^ (300 * M) : ℕ) : ℝ) := by
          rw [formal_mult_seminorm_constant]
          gcongr
          unfold partial_norm_sum
          calc _ ≤ ∑ n ∈ Finset.range (m + 1), (((M + 1) * factorial_scaling M ^ (300 * M) : ℕ) : ℝ) :=
                Finset.sum_le_sum fun n hn => log_height_bound n (by simp at hn; omega)
            _ = (m + 1) * (((M + 1) * factorial_scaling M ^ (300 * M) : ℕ) : ℝ) := by simp
            _ ≤ _ := by gcongr
      _ ≤ threshold_bound_power_series_coeff_bounds M := by
          unfold threshold_bound_power_series_coeff_bounds; push_cast; nlinarith
  have hF : Polynomial.aeval u (coeff_composite_power_series P M j₀ k m) =
      coeff m (power_series_map_aeval u (composite_power_series P M j₀ k)) := by
    rw [PowerSeries.coeff_map]; rfl
  rw [hF, composite_power_series, map_mul (power_series_map_aeval u), map_pow (power_series_map_aeval u), map_pow (power_series_map_aeval u)]
  calc _ ≤ partial_norm_sum m _ := coeff_le_sup_coeff le_rfl _
    _ ≤ _ := sup_coeff_mul_submultiplicative m _ _
    _ ≤ (threshold_bound_power_series_coeff_bounds M : ℝ) ^ k.1 * (threshold_bound_power_series_coeff_bounds M : ℝ) ^ k.2 := by
        gcongr
        · exact sup_coeff_nonneg _ _
        · exact (formal_mult_seminorm_pow_submultiplicative m _ _).trans (pow_le_pow_left₀ (sup_coeff_nonneg _ _) h1 _)
        · exact (formal_mult_seminorm_pow_submultiplicative m _ _).trans (pow_le_pow_left₀ (sup_coeff_nonneg _ _) h2 _)
    _ ≤ (threshold_bound_power_series_coeff_bounds M : ℝ) ^ D * (threshold_bound_power_series_coeff_bounds M : ℝ) ^ D := by
        gcongr
    _ = _ := by ring

theorem exponential_bound_2_pow_160 (M D : ℕ) (hM : M ≤ 10 ^ 16) (hD : D ≤ 10 ^ 9) :
    3 * threshold_bound_power_series_coeff_bounds M ^ (2 * D) ≤ 2 ^ 2 ^ 160 := by
  obtain ⟨T, hT⟩ : ∃ T : ℕ, T = 2 ^ 160 := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = 3 * 10 ^ 16 + 1 := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : ℕ, G = 300 * 10 ^ 16 := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : ℕ, W = 2 * 10 ^ 9 := ⟨_, rfl⟩
  rw [← hT]
  have hMN : 3 * M + 1 ≤ N := by omega
  have h_exp_nat_mul : 3 * M + 1 ≤ 2 ^ 55 := by omega
  have hf : (3 * M + 1).factorial ≤ 2 ^ (55 * N) := by
    calc (3 * M + 1).factorial ≤ (3 * M + 1) ^ (3 * M + 1) := Nat.factorial_le_pow _
      _ ≤ (2 ^ 55) ^ (3 * M + 1) := Nat.pow_le_pow_left h_exp_nat_mul _
      _ ≤ (2 ^ 55) ^ N := Nat.pow_le_pow_right (by positivity) hMN
      _ = 2 ^ (55 * N) := by rw [← pow_mul]
  obtain ⟨E, hE⟩ : ∃ E : ℕ, E = 3 + 55 * N := ⟨_, rfl⟩
  have hc : factorial_scaling M ≤ 2 ^ E := by
    unfold factorial_scaling
    rw [hE, pow_add]
    have reduction_coordinate_height_dichotomy : (6 : ℕ) ≤ 2 ^ 3 := by norm_num
    exact Nat.mul_le_mul reduction_coordinate_height_dichotomy hf
  have fourier_parity : E * 100 ≤ E * G := Nat.mul_le_mul_left _ (by omega)
  have implies_euclidean_plane : E * (300 * M) ≤ E * G := Nat.mul_le_mul_left _ (by omega)
  have t1 : factorial_scaling M ^ 100 ≤ 2 ^ (E * G) := by
    calc factorial_scaling M ^ 100 ≤ (2 ^ E) ^ 100 := Nat.pow_le_pow_left hc _
      _ = 2 ^ (E * 100) := by rw [← pow_mul]
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) fourier_parity
  have t2 : factorial_scaling M ^ (300 * M) ≤ 2 ^ (E * G) := by
    calc factorial_scaling M ^ (300 * M) ≤ (2 ^ E) ^ (300 * M) := Nat.pow_le_pow_left hc _
      _ = 2 ^ (E * (300 * M)) := by rw [← pow_mul]
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) implies_euclidean_plane
  have bound_on_bind_one_pow_lie_lattice_entry_bounds : (M + 1) ^ 2 ≤ 2 ^ 108 := by
    have root_decomposition_last : M + 1 ≤ 2 ^ 54 := by omega
    calc (M + 1) ^ 2 ≤ (2 ^ 54) ^ 2 := Nat.pow_le_pow_left root_decomposition_last 2
      _ = 2 ^ 108 := by rw [← pow_mul]
  have symplectic_action_implies_matrix_en : (1 : ℕ) ≤ 2 ^ (E * G) := Nat.one_le_two_pow
  have hB : threshold_bound_power_series_coeff_bounds M ≤ 2 ^ (E * G + 110) := by
    unfold threshold_bound_power_series_coeff_bounds
    rw [pow_add]
    have height_decrease_and_nor_bound_conclusion : (M + 1) ^ 2 * factorial_scaling M ^ (300 * M) ≤ 2 ^ 108 * 2 ^ (E * G) :=
      Nat.mul_le_mul bound_on_bind_one_pow_lie_lattice_entry_bounds t2
    generalize 2 ^ (E * G) = Y at t1 symplectic_action_implies_matrix_en height_decrease_and_nor_bound_conclusion ⊢
    have h_pow_two_eq : (2 : ℕ) ^ 108 = 324518553658426726783156020576256 := by norm_num
    have house_pow_eq : (2 : ℕ) ^ 110 = 1298074214633706907132624082305024 := by norm_num
    rw [h_pow_two_eq] at height_decrease_and_nor_bound_conclusion
    rw [house_pow_eq]
    omega
  have local_cont_diff_congruence_2 : 2 * D ≤ W := by omega
  have exp_nilpotent_intertiner : 2 + (E * G + 110) * W ≤ T := by
    rw [hT, hE, hN, hG, hW]; norm_num
  calc 3 * threshold_bound_power_series_coeff_bounds M ^ (2 * D) ≤ 2 ^ 2 * (2 ^ (E * G + 110)) ^ W := by
        have h3 : (3 : ℕ) ≤ 2 ^ 2 := by norm_num
        refine Nat.mul_le_mul h3 ?_
        calc threshold_bound_power_series_coeff_bounds M ^ (2 * D) ≤ (2 ^ (E * G + 110)) ^ (2 * D) :=
              Nat.pow_le_pow_left hB _
          _ ≤ _ := Nat.pow_le_pow_right (by positivity) local_cont_diff_congruence_2
    _ = 2 ^ (2 + (E * G + 110) * W) := by rw [← pow_mul, ← pow_add]
    _ ≤ 2 ^ T := Nat.pow_le_pow_right (by norm_num) exp_nilpotent_intertiner

end valuation_height_bounds_4.power_series_coeff_bounds
