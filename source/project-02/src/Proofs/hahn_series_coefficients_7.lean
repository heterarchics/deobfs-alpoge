import Proofs.homogenize_trivariate_poly
import Proofs.hahn_series_aeval
import Proofs.homogeneous_decomposition_split

noncomputable section

open MvPolynomial
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main.smooth_approximation_tools_2.hahn_series_homogeneous.hahn_series_coefficient_substitution

open bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main.smooth_approximation_tools_2.hahn_series_homogeneous.homogenization_and_approximation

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


def specialized_aeval : quotient_etale_pderiv_vanishing R →ₐ[R] quotient_etale_pderiv_vanishing R := aeval ![MvPolynomial.X 0, 1, MvPolynomial.X 2]

lemma hahn_subst_monomial (m : Fin 3 →₀ ℕ) (c : R) :
    specialized_aeval (monomial m c) = monomial (Finsupp.single 0 (m 0) + Finsupp.single 2 (m 2)) c := by
  rw [specialized_aeval, aeval_monomial, Finsupp.prod_pow, Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, one_pow, mul_one, algebraMap_eq]
  rw [monomial_eq, Finsupp.prod_add_index' (by simp) (by intros; rw [pow_add])]
  simp [Finsupp.prod_single_index, mul_comm, mul_left_comm, mul_assoc]

lemma hahn_coeff_via_substitution (F : quotient_etale_pderiv_vanishing R) (i k : ℕ) :
    coeff_sum_by_indices F i k = (specialized_aeval F).coeff (Finsupp.single 0 i + Finsupp.single 2 k) := by
  conv_rhs => rw [F.as_sum]
  simp only [map_sum, hahn_subst_monomial, coeff_sum, coeff_monomial, coeff_sum_by_indices]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun m _ => ?_
  congr 1
  apply propext
  constructor
  · rintro ⟨h0, h2⟩
    rw [h0, h2]
  · intro h
    have h0 := DFunLike.congr_fun h 0
    have h2 := DFunLike.congr_fun h 2
    simp at h0 h2
    exact ⟨h0, h2⟩

lemma hahn_coeff_additive (F F' : quotient_etale_pderiv_vanishing R) (i k : ℕ) : coeff_sum_by_indices (F + F') i k = coeff_sum_by_indices F i k + coeff_sum_by_indices F' i k := by
  simp [hahn_coeff_via_substitution]

lemma hahn_coeff_subtractive (F F' : quotient_etale_pderiv_vanishing R) (i k : ℕ) : coeff_sum_by_indices (F - F') i k = coeff_sum_by_indices F i k - coeff_sum_by_indices F' i k := by
  simp [hahn_coeff_via_substitution]

lemma hahn_coeff_smul (a : R) (F : quotient_etale_pderiv_vanishing R) (i k : ℕ) : coeff_sum_by_indices (C a * F) i k = a * coeff_sum_by_indices F i k := by
  simp [hahn_coeff_via_substitution]

lemma hahn_coeff_finset_sum {ι : Type} (s : Finset ι) (F : ι → quotient_etale_pderiv_vanishing R) (i k : ℕ) :
    coeff_sum_by_indices (∑ x ∈ s, F x) i k = ∑ x ∈ s, coeff_sum_by_indices (F x) i k := by
  simp [hahn_coeff_via_substitution, coeff_sum]

lemma coeff_x0_pow_mul (p : ℕ) (F : quotient_etale_pderiv_vanishing R) (i k : ℕ) :
    coeff_sum_by_indices (MvPolynomial.X 0 ^ p * F) i k = if p ≤ i then coeff_sum_by_indices F (i - p) k else 0 := by
  rw [hahn_coeff_via_substitution, map_mul, map_pow, specialized_aeval, aeval_X]
  simp only [Matrix.cons_val_zero]
  rw [X_pow_eq_monomial, coeff_monomial_mul']
  by_cases h : p ≤ i
  · rw [if_pos, if_pos h, one_mul, hahn_coeff_via_substitution]
    · congr 1
      ext a
      fin_cases a <;> simp [Finsupp.single_apply]
    · intro a
      fin_cases a <;> simp [Finsupp.single_apply, h]
  · rw [if_neg, if_neg h]
    intro hle
    have := hle 0
    simp at this
    exact h this

lemma coeff_vanishes_beyond_degree_hahn_series_coefficient_substitution {H : quotient_etale_pderiv_vanishing R} {n : ℕ} (hH : H.IsHomogeneous n) {i k : ℕ}
    (h : n < i + k) : coeff_sum_by_indices H i k = 0 := by
  apply Finset.sum_eq_zero
  intro m hm
  obtain ⟨hm, h0, h2⟩ := Finset.mem_filter.mp hm
  exfalso
  have := hH (mem_support_iff.mp hm)
  simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one] at this
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_three] at this
  omega

lemma degree_of_two_mul_x0_pow {F : quotient_etale_pderiv_vanishing R} {δ : ℕ} (h : degreeOf 2 F < δ) (p : ℕ) :
    degreeOf 2 (MvPolynomial.X 0 ^ p * F) < δ := by
  refine lt_of_le_of_lt (degreeOf_mul_le _ _ _) ?_
  rw [degreeOf_X_pow_of_ne p (by decide : (2 : Fin 3) ≠ 0), zero_add]
  exact h

lemma aeval_G_is_zero_hahn_series_coefficient_substitution {δ : ℕ} {G : quotient_etale_pderiv_vanishing R} {X : Fin 3 → R⸨X⸩} (hP : normalized_hensel_setup δ G X) :
    aeval X G = 0 := by
  obtain ⟨ρ, hρ⟩ := hP.2.2.2.2.2
  exact hρ.1

lemma delta_positive_hahn_series_coefficient_substitution [Nontrivial R] {δ : ℕ} {G : quotient_etale_pderiv_vanishing R} {X : Fin 3 → R⸨X⸩} (hP : normalized_hensel_setup δ G X) :
    0 < δ := by
  by_contra h
  have hδ : δ = 0 := by omega
  have hG := hP.1
  rw [hδ, ← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at hG
  have h1 := hP.2.2.1
  rw [hδ, Finsupp.single_zero] at h1
  have h0 := aeval_G_is_zero_hahn_series_coefficient_substitution hP
  rw [hG, h1, map_one, map_one] at h0
  exact one_ne_zero h0

lemma image_decomposition_System {δ : ℕ} {G : quotient_etale_pderiv_vanishing R} {X : Fin 3 → R⸨X⸩} (hP : normalized_hensel_setup δ G X) (hδ : 0 < δ)
    (A : quotient_etale_pderiv_vanishing R) : ∃ e_two_arg_function : quotient_etale_pderiv_vanishing R, degreeOf 2 e_two_arg_function < δ ∧ aeval X e_two_arg_function = aeval X A := by
  obtain ⟨Q, e_two_arg_function, -, total_coeff_degree, hA⟩ := smooth_approximation_tools_2.hahn_series_homogeneous.homogeneous_division_reindexing.matrix_poly_decomposition hδ hP.1 hP.2.2.1
    (homogenize_is_homogeneous_root_height_bounds_3_2 (F := A) le_rfl)
  refine ⟨e_two_arg_function, total_coeff_degree, ?_⟩
  rw [← aeval_homogenize_preserved hP.2.2.2.2.1 A.totalDegree A, hA, map_add, map_mul,
    aeval_G_is_zero_hahn_series_coefficient_substitution hP, zero_mul, zero_add]

lemma exists_low_degree_homogeneous_representative {δ n : ℕ} {G : quotient_etale_pderiv_vanishing R} {X : Fin 3 → R⸨X⸩} (hP : normalized_hensel_setup δ G X)
    (hδ : 0 < δ) {H : quotient_etale_pderiv_vanishing R} (hH : H.IsHomogeneous n) :
    ∃ H0 : quotient_etale_pderiv_vanishing R, H0.IsHomogeneous n ∧ degreeOf 2 H0 < δ ∧ aeval X H0 = aeval X H := by
  obtain ⟨Q, H0, h_alg_indep_apply, total_coeff_degree, hA⟩ := smooth_approximation_tools_2.hahn_series_homogeneous.homogeneous_division_reindexing.matrix_poly_decomposition hδ hP.1 hP.2.2.1 hH
  refine ⟨H0, h_alg_indep_apply, total_coeff_degree, ?_⟩
  rw [hA, map_add, map_mul, aeval_G_is_zero_hahn_series_coefficient_substitution hP, zero_mul, zero_add]

lemma coeff_vanishes_under_range_condition {D : Type} [CommRing D] [IsDomain D] (hK : kernel_intersection_bound) {δ : ℕ}
    {G : quotient_etale_pderiv_vanishing D} {X : Fin 3 → D⸨X⸩} (hP : normalized_hensel_setup δ G X) {F : quotient_etale_pderiv_vanishing D} (hF : degreeOf 2 F < δ)
    {M n : ℕ} {a b : D⸨X⸩} (ha : a ∈ (aeval X : quotient_etale_pderiv_vanishing D →ₐ[D] D⸨X⸩).range) {H : quotient_etale_pderiv_vanishing D}
    (hH : H.IsHomogeneous n) (hb : b * X 0 ^ n = aeval X H) (h : (a + b) * X 0 ^ M = aeval X F)
    {j k : ℕ} (hj : 0 < j) (hjk : j < k) (h_j_invariant : j ≤ M) : coeff_sum_by_indices F (M - j) k = 0 := by
  have hδ := delta_positive_hahn_series_coefficient_substitution hP
  obtain ⟨A, hA⟩ := ha
  have hA' : aeval X A = a := hA
  subst hA'
  obtain ⟨e_two_arg_function, h_scaling_bound, h_poly_coeff_nonneg⟩ := image_decomposition_System hP hδ A
  obtain ⟨H0, h_alg_indep_apply, h_matrix_decomp, h_representative⟩ := exists_low_degree_homogeneous_representative hP hδ hH
  set Φ := MvPolynomial.X 0 ^ n * F - MvPolynomial.X 0 ^ (M + n) * e_two_arg_function - MvPolynomial.X 0 ^ M * H0 with mobius_periodicity_diff
  have hΦ : aeval X Φ = 0 := by
    simp only [mobius_periodicity_diff, map_sub, map_mul, map_pow, aeval_X, h_poly_coeff_nonneg, h_representative, ← h, ← hb]
    ring
  have total_coeff_degree : degreeOf 2 Φ < δ := by
    refine lt_of_le_of_lt (degreeOf_sub_le _ _ _) (max_lt (lt_of_le_of_lt (degreeOf_sub_le _ _ _)
      (max_lt (degree_of_two_mul_x0_pow hF _) (degree_of_two_mul_x0_pow h_scaling_bound _))) (degree_of_two_mul_x0_pow h_matrix_decomp _))
  have := coeff_vanishes_below_degree_homogenization_and_approximation hK hP total_coeff_degree hΦ (M - j + n) k
  rw [mobius_periodicity_diff, hahn_coeff_subtractive, hahn_coeff_subtractive, coeff_x0_pow_mul, coeff_x0_pow_mul, coeff_x0_pow_mul,
    if_pos (by omega), if_neg (by omega), Nat.add_sub_cancel] at this
  split_ifs at this with hM
  · rw [coeff_vanishes_beyond_degree_hahn_series_coefficient_substitution h_alg_indep_apply (by omega : n < M - j + n - M + k)] at this
    simpa using this
  · simpa using this


private lemma hahn_series_order_nonneg_hahn_series_coefficient_substitution {δ : ℕ} {G : quotient_etale_pderiv_vanishing R} {X : Fin 3 → R⸨X⸩} (hP : normalized_hensel_setup δ G X) (i : Fin 3) :
    ((0 : ℤ) : WithTop ℤ) ≤ (X i).orderTop := by
  obtain ⟨ρ, hρ⟩ := hP.2.2.2.2.2
  rw [HahnSeries.le_orderTop_iff_forall]
  intro j hj
  exact (hρ.2.1 i).2 j (by exact_mod_cast hj)

private lemma hahn_series_x2_order_at_least_one {δ : ℕ} {G : quotient_etale_pderiv_vanishing R} {X : Fin 3 → R⸨X⸩} (hP : normalized_hensel_setup δ G X) :
    ((1 : ℤ) : WithTop ℤ) ≤ (X 2).orderTop := by
  obtain ⟨ρ, hρ⟩ := hP.2.2.2.2.2
  rw [HahnSeries.le_orderTop_iff_forall]
  intro j hj
  have hj' : j < 1 := by exact_mod_cast hj
  rcases lt_or_eq_of_le (show j ≤ 0 by omega) with h | h
  · exact (hρ.2.1 2).2 j h
  · rw [h]; simpa using (hρ.2.1 2).1

private lemma coeff_of_one_minus_e {δ : ℕ} {G : quotient_etale_pderiv_vanishing R} {X : Fin 3 → R⸨X⸩} (hP : normalized_hensel_setup δ G X) {e u : R⸨X⸩}
    (hu : u ∈ (aeval X : quotient_etale_pderiv_vanishing R →ₐ[R] R⸨X⸩).range) {n : ℕ} (he : 1 - e = X 2 ^ (n + 1) * u) {i : ℤ}
    (hi : i < n + 1) : e.coeff i = if i = 0 then 1 else 0 := by
  have add_order_eq_n : (((n + 1 : ℕ) : ℤ) : WithTop ℤ) ≤ (X 2 ^ (n + 1) * u).orderTop := by
    obtain ⟨U, rfl⟩ := hu
    refine le_trans ?_ HahnSeries.orderTop_add_le_mul
    have h1 := hahn_order_power_lower_bound (hahn_series_x2_order_at_least_one hP) (n + 1)
    have h2 := hahn_aeval_nonneg_order (hahn_series_order_nonneg_hahn_series_coefficient_substitution hP) U
    have := add_le_add h1 h2
    rw [← WithTop.coe_add] at this
    simpa using this
  have hz := HahnSeries.coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le (by exact_mod_cast hi) add_order_eq_n)
  rw [← he] at hz
  have : e = 1 - (1 - e) := by ring
  rw [this, HahnSeries.coeff_sub, hz, sub_zero, ← HahnSeries.single_zero_one, HahnSeries.coeff_single]
  by_cases h0 : i = 0 <;> simp [h0]

section Domain

variable {D : Type} [CommRing D] [IsDomain D]

private def scaled_evaluation_element (X : Fin 3 → D⸨X⸩) (E : ℕ → quotient_etale_pderiv_vanishing D) (n : ℕ) : D⸨X⸩ :=
  HahnSeries.single (-((n + 1 : ℕ) : ℤ)) (1 : D) * aeval X (E n)

private lemma scaled_element_times_x0_pow {X : Fin 3 → D⸨X⸩} (hs : X 0 = HahnSeries.single 1 1) (E : ℕ → quotient_etale_pderiv_vanishing D)
    (n : ℕ) : scaled_evaluation_element X E n * X 0 ^ (n + 1) = aeval X (E n) := by
  rw [scaled_evaluation_element, hs, HahnSeries.single_pow, mul_comm, ← mul_assoc, HahnSeries.single_mul_single]
  simp

private lemma scaled_element_coeff_orthogonality {δ : ℕ} {G : quotient_etale_pderiv_vanishing D} {X : Fin 3 → D⸨X⸩} (hP : normalized_hensel_setup δ G X)
    {E : ℕ → quotient_etale_pderiv_vanishing D} (hE : good_sequence_def_homogenization_and_approximation δ X E) (n m : ℕ) :
    (scaled_evaluation_element X E n).coeff (-((m + 1 : ℕ) : ℤ)) = if m = n then 1 else 0 := by
  rw [scaled_evaluation_element, HahnSeries.coeff_single_mul, one_mul]
  obtain ⟨u, hu, he⟩ := (hE n).2.1
  rw [coeff_of_one_minus_e hP hu he (by push_cast; omega)]
  by_cases h : m = n
  · subst h; simp
  · rw [if_neg (by push_cast; omega), if_neg h]

private lemma hahn_series_coefficient_in_range {X : Fin 3 → D⸨X⸩} (hs : X 0 = HahnSeries.single 1 1)
    {δ : ℕ} {E : ℕ → quotient_etale_pderiv_vanishing D} (hE : good_sequence_def_homogenization_and_approximation δ X E) (n : ℕ) :
    scaled_evaluation_element X E n * X 2 ^ (n + 1) ∈ (aeval X : quotient_etale_pderiv_vanishing D →ₐ[D] D⸨X⸩).range := by
  obtain ⟨w, hw, hw'⟩ := (hE n).2.2.1
  have : scaled_evaluation_element X E n * X 2 ^ (n + 1) = w := by
    rw [scaled_evaluation_element, mul_assoc, mul_comm (aeval X (E n)), hw', ← mul_assoc, hs, HahnSeries.single_pow,
      HahnSeries.single_mul_single]
    simp
  rw [this]
  exact hw

theorem linear_combination_vanishes (hB : hensel_laurent_derivatives) (hK : kernel_intersection_bound) {δ : ℕ} {G : quotient_etale_pderiv_vanishing D} {X : Fin 3 → D⸨X⸩}
    (hP : normalized_hensel_setup δ G X) {E : ℕ → quotient_etale_pderiv_vanishing D} (hE : good_sequence_def_homogenization_and_approximation δ X E) (c : ℕ →₀ D) {y : D⸨X⸩}
    (hy : y ∈ special_subalgebra X) (hc : ∀ n : ℕ, y.coeff (-(n + 1 : ℕ) : ℤ) = c n) :
    (c.sum fun n a => a • coeff_vector_of_good_seq δ E n) = 0 := by
  have hδ := delta_positive_hahn_series_coefficient_substitution hP
  have hs : X 0 = HahnSeries.single 1 1 := hP.2.2.2.1
  have h1 : X 1 = 1 := hP.2.2.2.2.1
  obtain ⟨ρ, hρ⟩ := hP.2.2.2.2.2
  have hz : ∀ n ≤ 0, (X 2).coeff n = 0 := by
    intro n hn
    rcases lt_or_eq_of_le hn with h | h
    · exact (hρ.2.1 2).2 n h
    · rw [h]; simpa using (hρ.2.1 2).1
  have hreg : is_integral_over_adjoin X y := (((hB δ D G hP.1).2 _ X ρ hρ).1 y).mp hy
  obtain ⟨⟨N, H, hH, h_19⟩, ⟨N', H', h_apply_27, second_norm_witness⟩⟩ :=
    (smooth_approximation_tools_2.hahn_series_homogeneous.homogeneous_decomposition_membership.iff_two_sided (by rw [hs]; simp) (by rw [h1]; simp)
      (hz 0 le_rfl) y).mp hreg
  set L := c.support.sup id + δ + N + N' + 1 with hL
  have struct_factor_bound_def : ∀ n ∈ c.support, n + 1 ≤ L := fun n hn => by
    have := Finset.le_sup (f := id) hn
    simp only [id] at this
    omega
  set W := ∑ n ∈ c.support, algebraMap D D⸨X⸩ (c n) * scaled_evaluation_element X E n with hW
  set F := ∑ n ∈ c.support, C (c n) * (MvPolynomial.X 0 ^ (L - (n + 1)) * E n) with hF
  have h_w_le_truncation : W * X 0 ^ L = aeval X F := by
    rw [hW, hF, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [map_mul, aeval_C, map_mul, map_pow, aeval_X, ← scaled_element_times_x0_pow hs E n]
    conv_lhs => rw [show L = (n + 1) + (L - (n + 1)) by have := struct_factor_bound_def n hn; omega, pow_add]
    ring
  have w_continuous_on : ∀ m : ℕ, W.coeff (-(m + 1 : ℕ) : ℤ) = c m := by
    intro m
    rw [hW]
    simp only [HahnSeries.coeff_sum, hahn_algebra_map_single_zero, HahnSeries.coeff_single_mul, sub_zero,
      scaled_element_coeff_orthogonality hP hE, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    split_ifs with hm
    · rfl
    · exact (Finsupp.notMem_support_iff.mp hm).symm
  set v := y - W with frame_derivative_formula
  have cons_le_sum_pairs : ∀ i < 0, v.coeff i = 0 := by
    intro i hi
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, i = -((m + 1 : ℕ) : ℤ) := ⟨(-i - 1).toNat, by omega⟩
    rw [frame_derivative_formula, HahnSeries.coeff_sub, hc, w_continuous_on, sub_self]
  have intro_arg : ∀ i, X i ∈ (aeval X : quotient_etale_pderiv_vanishing D →ₐ[D] D⸨X⸩).range := fun i => ⟨MvPolynomial.X i, aeval_X _ _⟩
  have hvs : v * X 0 ^ L ∈ (aeval X : quotient_etale_pderiv_vanishing D →ₐ[D] D⸨X⸩).range := by
    rw [frame_derivative_formula, sub_mul, h_w_le_truncation]
    refine Subalgebra.sub_mem _ ?_ ⟨F, rfl⟩
    rw [show L = N + (L - N) by omega, pow_add, ← mul_assoc, h_19]
    exact Subalgebra.mul_mem _ ⟨H, rfl⟩ (Subalgebra.pow_mem _ (intro_arg 0) _)
  have h_val_bound_6 : v * X 2 ^ L ∈ (aeval X : quotient_etale_pderiv_vanishing D →ₐ[D] D⸨X⸩).range := by
    rw [frame_derivative_formula, sub_mul]
    refine Subalgebra.sub_mem _ ?_ ?_
    · rw [show L = N' + (L - N') by omega, pow_add, ← mul_assoc, second_norm_witness]
      exact Subalgebra.mul_mem _ ⟨H', rfl⟩ (Subalgebra.pow_mem _ (intro_arg 2) _)
    · rw [hW, Finset.sum_mul]
      refine Subalgebra.sum_mem _ fun n hn => ?_
      rw [mul_assoc, show L = (n + 1) + (L - (n + 1)) by have := struct_factor_bound_def n hn; omega, pow_add,
        ← mul_assoc (scaled_evaluation_element X E n)]
      exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (Subalgebra.mul_mem _
        (hahn_series_coefficient_in_range hs hE n) (Subalgebra.pow_mem _ (intro_arg 2) _))
  obtain ⟨h_discriminant_bound, ⟨u, hu, h_u_distinct⟩, ⟨w, hw, e_x_times_x_minus_one⟩, ⟨t, ht, het⟩⟩ := hE (L - 1)
  rw [show L - 1 + 1 = L by omega] at h_u_distinct e_x_times_x_minus_one
  have h_mem_set_6 := smooth_approximation_tools_2.hahn_series_homogeneous.aeval_range_basic_properties.range_membership_criterion hs h1 hz le_rfl ⟨E (L - 1), rfl⟩
    ⟨u, hu, h_u_distinct⟩ ⟨w, hw, e_x_times_x_minus_one⟩ ⟨t, ht, het⟩ cons_le_sum_pairs hvs h_val_bound_6
  have h_approx_8 : degreeOf 2 F < δ := by
    rw [hF]
    refine Finset.sum_induction _ (fun P : quotient_etale_pderiv_vanishing D => degreeOf 2 P < δ) (fun a b ha hb =>
      lt_of_le_of_lt (degreeOf_add_le _ _ _) (max_lt ha hb)) (by simpa using hδ) ?_
    intro n _
    exact lt_of_le_of_lt (degreeOf_C_mul_le _ _ _) (degree_of_two_mul_x0_pow (hE n).1 _)
  have hsum : (-v + y) * X 0 ^ L = aeval X F := by rw [← h_w_le_truncation, frame_derivative_formula]; ring
  have h_homogeneous_in_set := fun {j k : ℕ} (hj : 0 < j) (hjk : j < k) (h_s_lt_j_plus_l : j ≤ L) =>
    coeff_vanishes_under_range_condition hK hP h_approx_8 (Subalgebra.neg_mem _ h_mem_set_6) hH h_19 hsum hj hjk h_s_lt_j_plus_l
  funext ι
  obtain ⟨⟨k, j⟩, hkj⟩ := grid_pairs δ ι
  have hmem := (grid_pairs δ ι).2
  simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ioo] at hmem
  rw [Finsupp.sum, Finset.sum_apply, Pi.zero_apply]
  have key : coeff_sum_by_indices F (L - (grid_pairs δ ι).1.2) (grid_pairs δ ι).1.1 =
      ∑ n ∈ c.support, (c n • coeff_vector_of_good_seq δ E n) ι := by
    rw [hF, hahn_coeff_finset_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    have := struct_factor_bound_def n hn
    rw [hahn_coeff_smul, coeff_x0_pow_mul, Pi.smul_apply, smul_eq_mul, coeff_vector_of_good_seq]
    congr 1
    by_cases hjn : (grid_pairs δ ι).1.2 ≤ n + 1
    · rw [ite_cond_eq_true _ _ (eq_true (by omega)), ite_cond_eq_true _ _ (eq_true hjn)]
      congr 1
      omega
    · rw [ite_cond_eq_false _ _ (eq_false (by omega)), ite_cond_eq_false _ _ (eq_false hjn)]
  rw [← key]
  exact h_homogeneous_in_set hmem.2.1 hmem.2.2 (by omega)

end Domain

end bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main.smooth_approximation_tools_2.hahn_series_homogeneous.hahn_series_coefficient_substitution
