import Mathlib

noncomputable section

namespace multivariate_polynomial_homogeneous

open Polynomial

section
variable {R : Type} [CommRing R]

def alg_hom_option_elim : MvPolynomial (Fin 2) R →+* R[X] :=
  MvPolynomial.eval₂Hom Polynomial.C ![1, Polynomial.X]

private theorem finsupp_weight_sum (m : Fin 2 →₀ ℕ) : Finsupp.weight 1 m = m 0 + m 1 := by
  simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two]

theorem homogeneous_degree_sum_multivariate_polynomial_homogeneous {P : MvPolynomial (Fin 2) R} {n : ℕ} (hP : P.IsHomogeneous n)
    {m : Fin 2 →₀ ℕ} (hm : m ∈ P.support) : m 0 + m 1 = n :=
  finsupp_weight_sum m ▸ hP (MvPolynomial.mem_support_iff.1 hm)

private theorem homogeneous_coeff_zero_off_degree {P : MvPolynomial (Fin 2) R} {n : ℕ}
    (hP : P.IsHomogeneous n) {m : Fin 2 →₀ ℕ} (hm : m 0 + m 1 ≠ n) : P.coeff m = 0 :=
  MvPolynomial.notMem_support_iff.1 fun h ↦ hm (homogeneous_degree_sum_multivariate_polynomial_homogeneous hP h)

private theorem homogeneous_support_unique_monomial {P : MvPolynomial (Fin 2) R} {n : ℕ}
    (hP : P.IsHomogeneous n) {m m' : Fin 2 →₀ ℕ} (hm : m 0 + m 1 = n) (hm' : m' ∈ P.support)
    (i : Fin 2) (h : m' i = m i) : m' = m := by
  have := homogeneous_degree_sum_multivariate_polynomial_homogeneous hP hm'
  ext j
  fin_cases i <;> fin_cases j <;> simp_all <;> omega

end

section

theorem homogeneous_support_card_bound_multivariate_polynomial_homogeneous {K : Type} [Field K] {c : MvPolynomial (Fin 2) K}
    {n : ℕ} (hc : c.IsHomogeneous n) : c.support.card ≤ n + 1 := by
  simpa using Finset.card_le_card_of_injOn (fun m ↦ m 1) (t := Finset.range (n + 1))
    (fun m hm ↦ by have := homogeneous_degree_sum_multivariate_polynomial_homogeneous hc hm; simp; omega)
    fun m hm m' hm' h ↦ homogeneous_support_unique_monomial hc (homogeneous_degree_sum_multivariate_polynomial_homogeneous hc hm') hm 1 h

end

section
variable {R : Type} [CommRing R]

theorem poly_coeff_dehomogenize (P : MvPolynomial (Fin 2) R) (k : ℕ) :
    (alg_hom_option_elim P).coeff k = ∑ m ∈ P.support, if k = m 1 then P.coeff m else 0 := by
  simp [alg_hom_option_elim, MvPolynomial.eval₂_eq', Fin.prod_univ_two]

theorem univariate_coeff_of_homogeneous {P : MvPolynomial (Fin 2) R} {n : ℕ}
    (hP : P.IsHomogeneous n) (m : Fin 2 →₀ ℕ) (hm : m 0 + m 1 = n) :
    (alg_hom_option_elim P).coeff (m 1) = P.coeff m := by
  rw [poly_coeff_dehomogenize, Finset.sum_eq_single m
    (fun b hb main_result_assembled_ultrametric_germ_davenport ↦ ite_eq_right fun h ↦ main_result_assembled_ultrametric_germ_davenport (homogeneous_support_unique_monomial hP hm hb 1 h.symm))
    (fun h ↦ by simpa using h), ite_eq_left rfl]

theorem univariate_coeff_exists_monomial {P : MvPolynomial (Fin 2) R} {n : ℕ} (hP : P.IsHomogeneous n)
    (k : ℕ) : ∃ m, (alg_hom_option_elim P).coeff k = P.coeff m := by
  refine ⟨Finsupp.single 0 (n - k) + Finsupp.single 1 k, ?_⟩
  by_cases hk : k ≤ n
  · have h := univariate_coeff_of_homogeneous hP (Finsupp.single 0 (n - k) +
      Finsupp.single 1 k) (by simp [-Finsupp.single_tsub]; omega)
    rwa [show (Finsupp.single 0 (n - k) + Finsupp.single 1 k : Fin 2 →₀ ℕ) 1 = k by simp] at h
  · rw [poly_coeff_dehomogenize, homogeneous_coeff_zero_off_degree hP (by simp [-Finsupp.single_tsub]; omega)]
    refine Finset.sum_eq_zero fun b hb ↦ ite_eq_right fun h ↦ ?_
    have := homogeneous_degree_sum_multivariate_polynomial_homogeneous hP hb
    omega

theorem univariate_injective_on_homogeneous {P Q : MvPolynomial (Fin 2) R} {n : ℕ} (hP : P.IsHomogeneous n)
    (hQ : Q.IsHomogeneous n) (h : alg_hom_option_elim P = alg_hom_option_elim Q) : P = Q := by
  ext m
  by_cases hm : m 0 + m 1 = n
  · rw [← univariate_coeff_of_homogeneous hP m hm,
      ← univariate_coeff_of_homogeneous hQ m hm, h]
  · rw [homogeneous_coeff_zero_off_degree hP hm, homogeneous_coeff_zero_off_degree hQ hm]

theorem eval_at_zero_one_equals_leading_coeff {P : MvPolynomial (Fin 2) R} {n : ℕ} (hP : P.IsHomogeneous n) :
    MvPolynomial.eval ![0, 1] P = (alg_hom_option_elim P).coeff n := by
  rw [MvPolynomial.eval_eq', poly_coeff_dehomogenize]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have := homogeneous_degree_sum_multivariate_polynomial_homogeneous hP hm
  by_cases h0 : m 0 = 0 <;> simp [Fin.prod_univ_two, h0] <;> omega

theorem univariate_natDegree_le_totalDegree_multivariate_polynomial_homogeneous (P : MvPolynomial (Fin 2) R) :
    (alg_hom_option_elim P).natDegree ≤ P.totalDegree := by
  refine natDegree_le_iff_coeff_eq_zero.2 fun k hk ↦ ?_
  rw [poly_coeff_dehomogenize]
  refine Finset.sum_eq_zero fun m hm ↦ ite_eq_right fun h ↦ ?_
  have := MvPolynomial.le_totalDegree hm
  simp [Finsupp.sum_fintype, Fin.sum_univ_two] at this
  omega

theorem univariate_commutes_with_map {S : Type} [CommRing S] (f : R →+* S) (P : MvPolynomial (Fin 2) R) :
    (alg_hom_option_elim P).map f = alg_hom_option_elim (MvPolynomial.map f P) := by
  refine RingHom.congr_fun (f := (mapRingHom f).comp alg_hom_option_elim)
    (g := alg_hom_option_elim.comp (MvPolynomial.map f)) (MvPolynomial.ringHom_ext
    (fun r ↦ by simp [alg_hom_option_elim]) fun i ↦ by fin_cases i <;> simp [alg_hom_option_elim]) P

end

section
variable {K : Type} [Field K]

theorem divisor_degree_bound_via_univariate {Δ h : MvPolynomial (Fin 2) K} {n : ℕ}
    (hΔ : Δ.IsHomogeneous n) (height_zero_one_bound : MvPolynomial.eval ![0, 1] Δ ≠ 0) (hh : h ∣ Δ) :
    h.totalDegree ≤ (alg_hom_option_elim h).natDegree := by
  obtain ⟨q, rfl⟩ := hh
  rw [eval_at_zero_one_equals_leading_coeff hΔ] at height_zero_one_bound
  have kernel_nonzero : h * q ≠ 0 := by rintro h0; simp [h0] at height_zero_one_bound
  have total_coeff_degree : (alg_hom_option_elim (h * q)).natDegree = n :=
    natDegree_eq_of_le_of_coeff_ne_zero ((univariate_natDegree_le_totalDegree_multivariate_polynomial_homogeneous _).trans hΔ.totalDegree_le)
      height_zero_one_bound
  have h_sum_bound_5 := hΔ.totalDegree kernel_nonzero
  have hne' : alg_hom_option_elim (h * q) ≠ 0 := by rintro h0; simp [h0] at height_zero_one_bound
  rw [MvPolynomial.totalDegree_mul_of_isDomain (left_ne_zero_of_mul kernel_nonzero)
    (right_ne_zero_of_mul kernel_nonzero)] at h_sum_bound_5
  rw [map_mul] at total_coeff_degree hne'
  rw [natDegree_mul (left_ne_zero_of_mul hne') (right_ne_zero_of_mul hne')] at total_coeff_degree
  have := univariate_natDegree_le_totalDegree_multivariate_polynomial_homogeneous h
  have := univariate_natDegree_le_totalDegree_multivariate_polynomial_homogeneous q
  omega

def homogenize_from_univariate (k : ℕ) (g : K[X]) : MvPolynomial (Fin 2) K :=
  ∑ i ∈ Finset.range (k + 1), MvPolynomial.C (g.coeff i) * MvPolynomial.X 0 ^ (k - i) *
    MvPolynomial.X 1 ^ i

theorem homogenization_is_homogeneous_height_function_properties (k : ℕ) (g : K[X]) : (homogenize_from_univariate k g).IsHomogeneous k := by
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun i hi ↦ ?_
  have : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  convert ((MvPolynomial.isHomogeneous_C (Fin 2) (g.coeff i)).mul
    (MvPolynomial.isHomogeneous_X_pow 0 (k - i))).mul (MvPolynomial.isHomogeneous_X_pow 1 i) using 1
  omega

theorem univariate_of_homogenize_is_id {k : ℕ} {g : K[X]} (hg : g.natDegree ≤ k) :
    alg_hom_option_elim (homogenize_from_univariate k g) = g := by
  rw [homogenize_from_univariate, map_sum]
  conv_rhs => rw [g.as_sum_range' (k + 1) (Nat.lt_succ_of_le hg)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [alg_hom_option_elim, C_mul_X_pow_eq_monomial]

theorem divisor_lifts_to_homogeneous_multivariate_polynomial_homogeneous {P : MvPolynomial (Fin 2) K} {n : ℕ} (hP : P.IsHomogeneous n) {g : K[X]}
    (hg : g ∣ alg_hom_option_elim P) : homogenize_from_univariate g.natDegree g ∣ P := by
  obtain ⟨r, hr⟩ := hg
  by_cases h0 : alg_hom_option_elim P = 0
  · rw [univariate_injective_on_homogeneous hP (MvPolynomial.isHomogeneous_zero _ _ n) (by simp [h0])]
    exact dvd_zero _
  have total_coeff_degree : g.natDegree + r.natDegree ≤ n := by
    rw [← natDegree_mul (by rintro rfl; simp_all) (by rintro rfl; simp_all), ← hr]
    exact (univariate_natDegree_le_totalDegree_multivariate_polynomial_homogeneous P).trans hP.totalDegree_le
  refine ⟨MvPolynomial.X 0 ^ (n - g.natDegree - r.natDegree) * homogenize_from_univariate r.natDegree r,
    univariate_injective_on_homogeneous hP ?_ ?_⟩
  · convert (homogenization_is_homogeneous_height_function_properties _ g).mul ((MvPolynomial.isHomogeneous_X_pow 0 _).mul
      (homogenization_is_homogeneous_height_function_properties _ r)) using 1
    omega
  · rw [map_mul, map_mul, map_pow, univariate_of_homogenize_is_id le_rfl, univariate_of_homogenize_is_id le_rfl,
      hr]
    simp [alg_hom_option_elim]

theorem gcd_univariate_degree_bound [DecidableEq K] {Δ Φ : MvPolynomial (Fin 2) K} {D e c μ : ℕ}
    (hΔ : Δ.IsHomogeneous D) (hΦ : Φ.IsHomogeneous e)
    (hR : ∀ h : MvPolynomial (Fin 2) K, h ∣ Δ → h ∣ Φ → h.totalDegree + c < μ)
    (kernel_nonzero : alg_hom_option_elim Δ ≠ 0) :
    (gcd (alg_hom_option_elim Φ) (alg_hom_option_elim Δ)).natDegree + c < μ := by
  set g := gcd (alg_hom_option_elim Φ) (alg_hom_option_elim Δ)
  have hg0 : g ≠ 0 := fun h ↦ kernel_nonzero ((gcd_eq_zero_iff _ _).1 h).2
  have hne' : homogenize_from_univariate g.natDegree g ≠ 0 := fun h ↦ hg0 <| by
    rw [← univariate_of_homogenize_is_id (le_refl g.natDegree), h, map_zero]
  have := hR _ (divisor_lifts_to_homogeneous_multivariate_polynomial_homogeneous hΔ (gcd_dvd_right _ _)) (divisor_lifts_to_homogeneous_multivariate_polynomial_homogeneous hΦ (gcd_dvd_left _ _))
  rwa [(homogenization_is_homogeneous_height_function_properties g.natDegree g).totalDegree hne'] at this

end

section

theorem homogeneous_reflects_injective_map {R S ι : Type} [CommSemiring R] [CommSemiring S]
    {f : R →+* S} (hf : Function.Injective f) {φ : MvPolynomial ι R} {n : ℕ}
    (h : (MvPolynomial.map f φ).IsHomogeneous n) : φ.IsHomogeneous n :=
  h.of_map hf

end

section

theorem homogeneous_eval_scaling_homogeneous_height_bounds {R : Type} [CommRing R] {p : MvPolynomial (Fin 2) R} {n : ℕ}
    (hp : p.IsHomogeneous n) (μ x z : R) :
    MvPolynomial.eval ![μ * x, μ * z] p = μ ^ n * MvPolynomial.eval ![x, z] p := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  rw [← homogeneous_degree_sum_multivariate_polynomial_homogeneous hp he]
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_pow, pow_add]
  ring

theorem partial_derivative_homogeneous_degree_minus_one {R : Type} [CommRing R] {p : MvPolynomial (Fin 2) R} {n : ℕ}
    (hp : p.IsHomogeneous n) (i : Fin 2) : (MvPolynomial.pderiv i p).IsHomogeneous (n - 1) :=
  hp.pderiv

end

section
variable {R : Type} [CommRing R]

private theorem aeval_substituting_X_equals_univariate (p : MvPolynomial (Fin 2) R) :
    MvPolynomial.aeval (![1, X] : Fin 2 → R[X]) p = alg_hom_option_elim p :=
  rfl

theorem aeval_one_X_coeff_eq_sum (p : MvPolynomial (Fin 2) R) (k : ℕ) :
    (MvPolynomial.aeval (![1, X] : Fin 2 → R[X]) p).coeff k =
      ∑ e ∈ p.support.filter (fun e ↦ e 1 = k), p.coeff e := by
  simp_rw [aeval_substituting_X_equals_univariate, poly_coeff_dehomogenize, Finset.sum_filter, eq_comm]

theorem aeval_X_one_coeff_eq_sum (p : MvPolynomial (Fin 2) R) (k : ℕ) :
    (MvPolynomial.aeval (![X, 1] : Fin 2 → R[X]) p).coeff k =
      ∑ e ∈ p.support.filter (fun e ↦ e 0 = k), p.coeff e := by
  simp [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Fin.prod_univ_two, Finset.sum_filter,
    eq_comm]

theorem homogeneous_support_degree_determines_monomial {p : MvPolynomial (Fin 2) R} {n : ℕ}
    (hp : p.IsHomogeneous n) {e e' : Fin 2 →₀ ℕ} (he : e ∈ p.support) (coroot_commutes_with_other_e : e' ∈ p.support)
    (i : Fin 2) (h : e i = e' i) : e = e' :=
  homogeneous_support_unique_monomial hp (homogeneous_degree_sum_multivariate_polynomial_homogeneous hp coroot_commutes_with_other_e) he i h

theorem homogeneous_support_filter_coeff_sum_eq_coeff {p : MvPolynomial (Fin 2) R} {n : ℕ} (hp : p.IsHomogeneous n)
    {e : Fin 2 →₀ ℕ} (he : e ∈ p.support) (i : Fin 2) :
    ∑ e' ∈ p.support.filter (fun e' ↦ e' i = e i), p.coeff e' = p.coeff e :=
  Finset.sum_eq_single_of_mem e (Finset.mem_filter.2 ⟨he, rfl⟩) fun _ hb hbe ↦
    absurd (homogeneous_support_degree_determines_monomial hp (Finset.mem_filter.1 hb).1 he i
      (Finset.mem_filter.1 hb).2) hbe

theorem homogeneous_aeval_one_X_coeff_zero_or_single {p : MvPolynomial (Fin 2) R} {n : ℕ} (hp : p.IsHomogeneous n)
    (k : ℕ) :
    (MvPolynomial.aeval (![1, X] : Fin 2 → R[X]) p).coeff k = 0 ∨
      ∃ e, (MvPolynomial.aeval (![1, X] : Fin 2 → R[X]) p).coeff k = p.coeff e :=
  Or.inr (univariate_coeff_exists_monomial hp k)

theorem homogeneous_aeval_one_X_coeff_degree_n {p : MvPolynomial (Fin 2) R} {n : ℕ} (hp : p.IsHomogeneous n) :
    (MvPolynomial.aeval (![1, X] : Fin 2 → R[X]) p).coeff n = p.coeff (Finsupp.single 1 n) := by
  have h := univariate_coeff_of_homogeneous hp (Finsupp.single 1 n) (by simp)
  rwa [Finsupp.single_eq_same] at h

theorem homogeneous_nonzero_aeval_X_one_nonzero {p : MvPolynomial (Fin 2) R} {n : ℕ} (hp : p.IsHomogeneous n)
    (h0 : p ≠ 0) : MvPolynomial.aeval (![X, 1] : Fin 2 → R[X]) p ≠ 0 := by
  obtain ⟨e, he⟩ := MvPolynomial.ne_zero_iff.1 h0
  intro hq
  have h := congrArg (coeff · (e 0)) hq
  simp only [coeff_zero, aeval_X_one_coeff_eq_sum,
    homogeneous_support_filter_coeff_sum_eq_coeff hp (MvPolynomial.mem_support_iff.2 he) 0] at h
  exact he h

theorem homogeneous_aeval_X_one_natDegree_le {p : MvPolynomial (Fin 2) R} {n : ℕ} (hp : p.IsHomogeneous n) :
    (MvPolynomial.aeval (![X, 1] : Fin 2 → R[X]) p).natDegree ≤ n := by
  refine natDegree_le_iff_coeff_eq_zero.2 fun k hk ↦ ?_
  rw [aeval_X_one_coeff_eq_sum]
  refine Finset.sum_eq_zero fun e he ↦ ?_
  rw [Finset.mem_filter] at he
  have := homogeneous_degree_sum_multivariate_polynomial_homogeneous hp he.1
  omega

end

section

theorem aeval_X_one_eval_eq_mv_eval {K : Type} [Field K] (p : MvPolynomial (Fin 2) K) (x : K) :
    (MvPolynomial.aeval (![X, 1] : Fin 2 → K[X]) p).eval x = MvPolynomial.eval ![x, 1] p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i ih => fin_cases i <;> simp [ih]

theorem aeval_one_X_aeval_eq_mv_eval_map {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    (p : MvPolynomial (Fin 2) R) (x : S) :
    Polynomial.aeval x (MvPolynomial.aeval (![1, X] : Fin 2 → R[X]) p) =
      MvPolynomial.eval ![1, x] (MvPolynomial.map (algebraMap R S) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i ih => fin_cases i <;> simp [ih]

end

end multivariate_polynomial_homogeneous
