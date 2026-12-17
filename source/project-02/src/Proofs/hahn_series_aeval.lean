import Proofs.hensel_dvr_implications

noncomputable section

open MvPolynomial
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main.smooth_approximation_tools_2.hahn_series_homogeneous.aeval_range_basic_properties

open bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main

variable {R : Type} [CommRing R]

private lemma hahn_algebra_map_single_zero (c : R) : algebraMap R R⸨X⸩ c = HahnSeries.single 0 c := by
  rw [HahnSeries.algebraMap_apply']
  simp [HahnSeries.ofPowerSeries_C, HahnSeries.C_apply]

private lemma hahn_order_power_lower_bound {x : R⸨X⸩} {a : ℤ} (h : (a : WithTop ℤ) ≤ x.orderTop) (n : ℕ) :
    ((n * a : ℤ) : WithTop ℤ) ≤ (x ^ n).orderTop := by
  induction n with
  | zero =>
    rw [pow_zero, ← HahnSeries.single_zero_one]
    simpa using HahnSeries.orderTop_single_le (a := (0 : ℤ)) (r := (1 : R))
  | succ n ih =>
    rw [pow_succ]
    refine le_trans ?_ HahnSeries.orderTop_add_le_mul
    have := add_le_add ih h
    rw [← WithTop.coe_add] at this
    simpa [add_mul] using this

private lemma hahn_aeval_nonneg_order {X : Fin 3 → R⸨X⸩} (hX : ∀ i, ((0 : ℤ) : WithTop ℤ) ≤ (X i).orderTop)
    (F : MvPolynomial (Fin 3) R) : ((0 : ℤ) : WithTop ℤ) ≤ (aeval X F).orderTop := by
  induction F using MvPolynomial.induction_on with
  | C c =>
    rw [aeval_C, hahn_algebra_map_single_zero]
    exact HahnSeries.orderTop_single_le
  | add p q hp hq => rw [map_add]; exact le_trans (le_min hp hq) HahnSeries.min_orderTop_le_orderTop_add
  | mul_X p i hp =>
    rw [map_mul, aeval_X]
    refine le_trans ?_ HahnSeries.orderTop_add_le_mul
    simpa using add_le_add hp (hX i)

private lemma aeval_single_coeff_extract (P : Polynomial R) (n : ℕ) :
    (Polynomial.aeval (HahnSeries.single (1 : ℤ) (1 : R)) P).coeff (n : ℤ) = P.coeff n := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial k c =>
    rw [Polynomial.aeval_monomial, HahnSeries.single_pow, hahn_algebra_map_single_zero,
      HahnSeries.single_mul_single, HahnSeries.coeff_single, Polynomial.coeff_monomial]
    simp [eq_comm]

private lemma decompose_aeval_range {X : Fin 3 → R⸨X⸩} (h1 : X 1 = 1) (F : MvPolynomial (Fin 3) R) :
    ∃ a ∈ Algebra.adjoin R {X 0}, ∃ r₁ ∈ (aeval (R := R) X).range, aeval X F = a + X 2 * r₁ := by
  have h_step_cond : ∀ i, X i ∈ (aeval (R := R) X).range := fun i => ⟨MvPolynomial.X i, aeval_X _ _⟩
  have hA : Algebra.adjoin R {X 0} ≤ (aeval (R := R) X).range :=
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr (h_step_cond 0))
  induction F using MvPolynomial.induction_on with
  | C c => exact ⟨algebraMap R _ c, Subalgebra.algebraMap_mem _ c, 0, zero_mem _, by simp⟩
  | add p q hp hq =>
    obtain ⟨a, ha, r₁, hr₁, hpe⟩ := hp
    obtain ⟨a', ha', r₁', hr₁', h_approx_4⟩ := hq
    exact ⟨a + a', add_mem ha ha', r₁ + r₁', add_mem hr₁ hr₁', by rw [map_add, hpe, h_approx_4]; ring⟩
  | mul_X p i hp =>
    obtain ⟨a, ha, r₁, hr₁, hpe⟩ := hp
    rw [map_mul, aeval_X, hpe]
    fin_cases i
    · exact ⟨a * X 0, mul_mem ha (Algebra.subset_adjoin rfl), r₁ * X 0, mul_mem hr₁ (h_step_cond 0), by simp; ring⟩
    · exact ⟨a, ha, r₁, hr₁, by simp [h1]⟩
    · exact ⟨0, zero_mem _, a + X 2 * r₁, add_mem (hA ha) (mul_mem (h_step_cond 2) hr₁), by simp; ring⟩

theorem range_membership_criterion {X : Fin 3 → R⸨X⸩} (hs : X 0 = HahnSeries.single 1 1) (h1 : X 1 = 1)
    (hz : ∀ n ≤ 0, (X 2).coeff n = 0) {N M : ℕ} (hNM : N ≤ M) {e : R⸨X⸩} (he : e ∈ (aeval (R := R) X).range)
    (hu : ∃ u ∈ (aeval (R := R) X).range, 1 - e = X 2 ^ M * u)
    (hw : ∃ w ∈ (aeval (R := R) X).range, X 2 ^ M * e = X 0 ^ M * w)
    (ht : ∃ t ∈ (aeval (R := R) X).range, e * X 2 = X 0 * t) {q : R⸨X⸩} (hq : ∀ n < 0, q.coeff n = 0)
    (hqs : q * X 0 ^ N ∈ (aeval (R := R) X).range) (hqz : q * X 2 ^ M ∈ (aeval (R := R) X).range) :
    q ∈ (aeval (R := R) X).range := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · have : q = 0 := HahnSeries.ext (funext fun _ => Subsingleton.elim _ _)
    rw [this]
    exact zero_mem _
  set S := (aeval (R := R) X).range with h_s_def_3
  have h_step_cond : ∀ i, X i ∈ S := fun i => ⟨MvPolynomial.X i, aeval_X _ _⟩
  have hA : Algebra.adjoin R {X 0} ≤ S := Algebra.adjoin_le (Set.singleton_subset_iff.mpr (h_step_cond 0))
  obtain ⟨u, h_subset_11, hu⟩ := hu
  obtain ⟨w, w_in_s, hw⟩ := hw
  obtain ⟨t, htS, ht⟩ := ht
  have key : ∀ k ≤ M, ∀ r ∈ S, ∃ a ∈ Algebra.adjoin R {X 0}, ∃ t' ∈ S, e * r = e * a + X 0 ^ k * t' := by
    intro k
    induction k with
    | zero => exact fun _ r hr => ⟨0, zero_mem _, e * r, mul_mem he hr, by simp⟩
    | succ k ih =>
      intro hk r hr
      obtain ⟨F, rfl⟩ := hr
      obtain ⟨a₀, ha₀, r₁, hr₁, hF⟩ := decompose_aeval_range h1 F
      have hF' : (aeval (R := R) X).toRingHom F = a₀ + X 2 * r₁ := hF
      rw [hF']
      obtain ⟨a', ha', t'', ht'', hrec⟩ := ih (by omega) (t * r₁) (mul_mem htS hr₁)
      have house_pow_le_pow_house : X 0 ^ (k + 1) * X 0 ^ (M - (k + 1)) = X 0 ^ M := by
        rw [← pow_add, Nat.add_sub_cancel' hk]
      refine ⟨a₀ + X 0 * a', add_mem ha₀ (mul_mem (Algebra.subset_adjoin rfl) ha'),
        t'' + X 0 ^ (M - (k + 1)) * (w * u * X 2 * r₁), add_mem ht'' (mul_mem (pow_mem (h_step_cond 0) _)
          (mul_mem (mul_mem (mul_mem w_in_s h_subset_11) (h_step_cond 2)) hr₁)), ?_⟩
      linear_combination (e * r₁) * ht + (e * X 2 * r₁) * hu + (u * X 2 * r₁) * hw + X 0 * hrec -
        (w * u * X 2 * r₁) * house_pow_le_pow_house
  have hsplit : q = e * q + (1 - e) * q := by ring
  rw [hsplit]
  refine add_mem ?_ (by rw [hu, show X 2 ^ M * u * q = u * (q * X 2 ^ M) by ring]; exact mul_mem h_subset_11 hqz)
  obtain ⟨a, ha, t', h_t_prime_exists, v_le_bound_expr⟩ := key N hNM (q * X 0 ^ N) hqs
  rw [Algebra.adjoin_singleton_eq_range_aeval] at ha
  obtain ⟨P, rfl⟩ := ha
  set Pl := P %ₘ Polynomial.X ^ N
  set is_real_differentiable := P /ₘ Polynomial.X ^ N
  have hP : P = Pl + Polynomial.X ^ N * is_real_differentiable := (Polynomial.modByMonic_add_div P (Polynomial.X ^ N)).symm
  have h_mem_s_2 : Polynomial.aeval (X 0) is_real_differentiable ∈ S :=
    hA (Polynomial.aeval_mem_adjoin_singleton R (X 0))
  have order_top_nonneg_2 : ∀ i, ((0 : ℤ) : WithTop ℤ) ≤ (X i).orderTop := by
    intro i
    fin_cases i
    · simp only [Fin.zero_eta, hs]
      exact le_trans (by simp) HahnSeries.orderTop_single_le
    · simp only [Fin.mk_one, h1, ← HahnSeries.single_zero_one]
      exact HahnSeries.orderTop_single_le
    · exact HahnSeries.le_orderTop_iff_forall.mpr fun j hj => hz j (by exact_mod_cast hj.le)
  have log_height_sum_nonneg : ∀ y ∈ S, ((0 : ℤ) : WithTop ℤ) ≤ y.orderTop := by
    rintro y ⟨F, rfl⟩
    exact hahn_aeval_nonneg_order order_top_nonneg_2 F
  have coordinate_satisfies_H : ((1 : ℤ) : WithTop ℤ) ≤ (X 2).orderTop :=
    HahnSeries.le_orderTop_iff_forall.mpr fun j hj => hz j (by exact_mod_cast Int.lt_add_one_iff.mp (by exact_mod_cast hj))
  set m := e * q - e * Polynomial.aeval (X 0) is_real_differentiable - t' with hm
  have ideal_restriction_norm_bound : e * Polynomial.aeval (X 0) Pl = X 0 ^ N * m := by
    have h2 := congrArg (Polynomial.aeval (X 0)) hP
    rw [map_add, map_mul, map_pow, Polynomial.aeval_X] at h2
    rw [hm]
    linear_combination -v_le_bound_expr - e * h2
  have h_order_top_nonneg : ((0 : ℤ) : WithTop ℤ) ≤ q.orderTop :=
    HahnSeries.le_orderTop_iff_forall.mpr fun j hj => hq j (by exact_mod_cast hj)
  have zero_le_order_top : ((0 : ℤ) : WithTop ℤ) ≤ m.orderTop := by
    have transcendence_linear_dependence_from_unique_derivation := log_height_sum_nonneg e he
    have h3 := log_height_sum_nonneg _ h_mem_s_2
    have h4 := log_height_sum_nonneg _ h_t_prime_exists
    have h_ratio_rewrite : ((0 : ℤ) : WithTop ℤ) ≤ (e * q).orderTop :=
      le_trans (by simpa using add_le_add transcendence_linear_dependence_from_unique_derivation h_order_top_nonneg) HahnSeries.orderTop_add_le_mul
    have h_bound_117 : ((0 : ℤ) : WithTop ℤ) ≤ (e * Polynomial.aeval (X 0) is_real_differentiable).orderTop :=
      le_trans (by simpa using add_le_add transcendence_linear_dependence_from_unique_derivation h3) HahnSeries.orderTop_add_le_mul
    rw [hm, sub_sub, sub_eq_add_neg]
    refine le_trans (le_min h_ratio_rewrite ?_) HahnSeries.min_orderTop_le_orderTop_add
    rw [HahnSeries.orderTop_neg]
    exact le_trans (le_min h_bound_117 h4) HahnSeries.min_orderTop_le_orderTop_add
  have hPl : Pl = 0 := by
    ext n
    rw [Polynomial.coeff_zero]
    rcases lt_or_ge n N with hn | hn
    · have h_poly_coeff_nonneg : (X 0 ^ N * m).coeff (n : ℤ) = 0 := by
        refine HahnSeries.coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le ?_ HahnSeries.orderTop_add_le_mul)
        have hsN : ((N * 1 : ℤ) : WithTop ℤ) ≤ (X 0 ^ N).orderTop :=
          hahn_order_power_lower_bound (by rw [hs]; exact HahnSeries.orderTop_single_le) N
        exact lt_of_lt_of_le (by rw [← WithTop.coe_add]; exact_mod_cast (by omega : (n : ℤ) < N * 1 + 0))
          (add_le_add hsN zero_le_order_top)
      have hB : (X 2 ^ M * u * Polynomial.aeval (X 0) Pl).coeff (n : ℤ) = 0 := by
        refine HahnSeries.coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le ?_ HahnSeries.orderTop_add_le_mul)
        refine lt_of_lt_of_le ?_ (add_le_add HahnSeries.orderTop_add_le_mul
          (log_height_sum_nonneg _ (hA (Polynomial.aeval_mem_adjoin_singleton R (X 0)))))
        refine lt_of_lt_of_le ?_ (add_le_add (add_le_add (hahn_order_power_lower_bound coordinate_satisfies_H M) (log_height_sum_nonneg u h_subset_11)) le_rfl)
        rw [← WithTop.coe_add, ← WithTop.coe_add]
        exact_mod_cast (by omega : (n : ℤ) < M * 1 + 0 + 0)
      have he1 : e = 1 - X 2 ^ M * u := by rw [← hu]; ring
      rw [← ideal_restriction_norm_bound, he1, sub_mul, one_mul, HahnSeries.coeff_sub, hB, sub_zero, hs] at h_poly_coeff_nonneg
      rw [← aeval_single_coeff_extract]
      exact h_poly_coeff_nonneg
    · refine Polynomial.coeff_eq_zero_of_degree_lt (lt_of_lt_of_le (Polynomial.degree_modByMonic_lt _
        (Polynomial.monic_X_pow N)) ?_)
      rw [Polynomial.degree_X_pow]
      exact_mod_cast hn
  have hm0 : m = 0 := by
    have hunit : IsUnit (X 0 ^ N) := by
      refine IsUnit.pow N ⟨⟨X 0, HahnSeries.single (-1) 1, ?_, ?_⟩, rfl⟩ <;>
        simp [hs, HahnSeries.single_mul_single]
    rw [hPl, map_zero, mul_zero] at ideal_restriction_norm_bound
    exact (hunit.mul_right_eq_zero).mp ideal_restriction_norm_bound.symm
  have heq : e * q = e * Polynomial.aeval (X 0) is_real_differentiable + t' := by
    rw [hm] at hm0
    linear_combination hm0
  rw [heq]
  exact add_mem (mul_mem he h_mem_s_2) h_t_prime_exists

end bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main.smooth_approximation_tools_2.hahn_series_homogeneous.aeval_range_basic_properties
