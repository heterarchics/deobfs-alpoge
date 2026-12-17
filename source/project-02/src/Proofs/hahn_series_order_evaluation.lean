import Proofs.hahn_series_coefficients_7

noncomputable section

open MvPolynomial
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main.smooth_approximation_tools_2.hahn_series_homogeneous.hahn_order_truncation_independence

open bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main.smooth_approximation_tools_2.hahn_series_homogeneous.homogenization_and_approximation
  bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main.smooth_approximation_tools_2.hahn_series_homogeneous.hahn_series_coefficient_substitution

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


lemma truncation_is_homogeneous {P : quotient_etale_pderiv_vanishing R} {M : ℕ}
    (h : ∀ i k, M < i + k → coeff_sum_by_indices P i k = 0) : (weighted_homogenize M P).IsHomogeneous M := by
  intro d hd
  have hd' := mem_support_iff.mpr hd
  obtain ⟨m, hm, hdm⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hd')
  have h_support_singleton := Finset.mem_singleton.mp (support_monomial_subset hdm)
  rw [h_support_singleton] at hd
  rw [coeff_of_eq] at hd
  have hle : m 0 + m 2 ≤ M := by
    by_contra hlt
    exact hd (h _ _ (by omega))
  rw [h_support_singleton]
  have := homogenize_monomial_degree (D := M) hle
  simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one]
  exact this

lemma monomial_bidegree_coefficient (t : Fin 3 →₀ ℕ) (a : R) (i k : ℕ) :
    coeff_sum_by_indices (monomial t a) i k = if t 0 = i ∧ t 2 = k then a else 0 := by
  rw [hahn_coeff_via_substitution, hahn_subst_monomial, coeff_monomial]
  by_cases h : t 0 = i ∧ t 2 = k
  · rw [if_pos, if_pos h]
    rw [h.1, h.2]
  · rw [if_neg, if_neg h]
    intro he
    apply h
    have h0 := DFunLike.congr_fun he 0
    have h2 := DFunLike.congr_fun he 2
    simp at h0 h2
    exact ⟨h0, h2⟩

def trunc_ge (L : ℕ) (F : quotient_etale_pderiv_vanishing R) : quotient_etale_pderiv_vanishing R :=
  ∑ m ∈ F.support.filter (fun m => L ≤ m 0), monomial (m - Finsupp.single 0 L) (F.coeff m)

lemma shift_bidegree_coefficient_identity (L : ℕ) (F : quotient_etale_pderiv_vanishing R) (i k : ℕ) :
    coeff_sum_by_indices (trunc_ge L F) i k = coeff_sum_by_indices F (i + L) k := by
  rw [trunc_ge, hahn_coeff_finset_sum]
  simp only [monomial_bidegree_coefficient, Finsupp.tsub_apply, Finsupp.single_apply]
  rw [Finset.sum_filter, coeff_sum_by_indices, Finset.sum_filter]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq, tsub_zero]
  by_cases h1 : L ≤ m 0 <;> by_cases h2 : m 2 = k <;> by_cases h3 : m 0 = i + L <;> simp [h1, h2, h3] <;> omega

def trunc_lt (L : ℕ) (F : quotient_etale_pderiv_vanishing R) : quotient_etale_pderiv_vanishing R := F - MvPolynomial.X 0 ^ L * trunc_ge L F

lemma coeff_after_subtract_leading_term (L : ℕ) (F : quotient_etale_pderiv_vanishing R) (i k : ℕ) :
    coeff_sum_by_indices (trunc_lt L F) i k = if i < L then coeff_sum_by_indices F i k else 0 := by
  rw [trunc_lt, hahn_coeff_subtractive, coeff_x0_pow_mul, shift_bidegree_coefficient_identity]
  by_cases h : i < L
  · rw [if_neg (by omega), if_pos h, sub_zero]
  · rw [if_pos (by omega), if_neg h, Nat.sub_add_cancel (by omega), sub_self]

lemma coeff_vanishes_above_degree_hahn_order_truncation_independence {F : quotient_etale_pderiv_vanishing R} {δ : ℕ} (hF : degreeOf 2 F < δ) {i k : ℕ} (hk : δ ≤ k) :
    coeff_sum_by_indices F i k = 0 := by
  apply Finset.sum_eq_zero
  intro m hm
  obtain ⟨hm, -, h2⟩ := Finset.mem_filter.mp hm
  exfalso
  have := monomial_le_degreeOf 2 hm
  omega

theorem linear_independence_one_direction (hB : hensel_laurent_derivatives) (hK : kernel_intersection_bound) {δ : ℕ} {G : quotient_etale_pderiv_vanishing D}
    {X : Fin 3 → D⸨X⸩} (hP : normalized_hensel_setup δ G X) {E : ℕ → quotient_etale_pderiv_vanishing D} (hE : good_sequence_def_homogenization_and_approximation δ X E) (c : ℕ →₀ D)
    (h0 : (c.sum fun n a => a • coeff_vector_of_good_seq δ E n) = 0) :
    ∃ y ∈ special_subalgebra X, ∀ n : ℕ, y.coeff (-(n + 1 : ℕ) : ℤ) = c n := by
  have hδ := delta_positive_hahn_series_coefficient_substitution hP
  have hs : X 0 = HahnSeries.single 1 1 := hP.2.2.2.1
  have h1 : X 1 = 1 := hP.2.2.2.2.1
  obtain ⟨ρ, hρ⟩ := hP.2.2.2.2.2
  have hz : ∀ n ≤ 0, (X 2).coeff n = 0 := by
    intro n hn
    rcases lt_or_eq_of_le hn with h | h
    · exact (hρ.2.1 2).2 n h
    · rw [h]; simpa using (hρ.2.1 2).1
  set L := c.support.sup id + δ + 1 with hL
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
  have intro_arg : ∀ i, X i ∈ (aeval X : quotient_etale_pderiv_vanishing D →ₐ[D] D⸨X⸩).range := fun i => ⟨MvPolynomial.X i, aeval_X _ _⟩
  have h_final_8 : W * X 2 ^ L ∈ (aeval X : quotient_etale_pderiv_vanishing D →ₐ[D] D⸨X⸩).range := by
    rw [hW, Finset.sum_mul]
    refine Subalgebra.sum_mem _ fun n hn => ?_
    rw [mul_assoc, show L = (n + 1) + (L - (n + 1)) by have := struct_factor_bound_def n hn; omega, pow_add,
      ← mul_assoc (scaled_evaluation_element X E n)]
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (Subalgebra.mul_mem _
      (hahn_series_coefficient_in_range hs hE n) (Subalgebra.pow_mem _ (intro_arg 2) _))
  have h_approx_8 : degreeOf 2 F < δ := by
    rw [hF]
    refine Finset.sum_induction _ (fun P : quotient_etale_pderiv_vanishing D => degreeOf 2 P < δ) (fun a b ha hb =>
      lt_of_le_of_lt (degreeOf_add_le _ _ _) (max_lt ha hb)) (by simpa using hδ) ?_
    intro n _
    exact lt_of_le_of_lt (degreeOf_C_mul_le _ _ _) (degree_of_two_mul_x0_pow (hE n).1 _)
  have coeff_sum_zero : ∀ i k, i < L → L < i + k → coeff_sum_by_indices F i k = 0 := by
    intro i k hi hik
    by_cases hk : δ ≤ k
    · exact coeff_vanishes_above_degree_hahn_order_truncation_independence h_approx_8 hk
    have hmem : (⟨k, L - i⟩ : Σ _ : ℕ, ℕ) ∈ (Finset.range δ).sigma fun k => Finset.Ioo 0 k := by
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ioo]
      omega
    set ι := (grid_pairs δ).symm ⟨_, hmem⟩
    have hι : grid_pairs δ ι = ⟨_, hmem⟩ := by simp [ι]
    have complex_sign_to_zmod2 := congrFun h0 ι
    rw [Finsupp.sum, Finset.sum_apply, Pi.zero_apply] at complex_sign_to_zmod2
    have h_s_lt_j_plus_l : (grid_pairs δ ι).1.2 ≤ L := by rw [hι]; dsimp only; omega
    have key : coeff_sum_by_indices F (L - (grid_pairs δ ι).1.2) (grid_pairs δ ι).1.1 =
        ∑ n ∈ c.support, (c n • coeff_vector_of_good_seq δ E n) ι := by
      rw [hF, hahn_coeff_finset_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      have := struct_factor_bound_def n hn
      rw [hahn_coeff_smul, coeff_x0_pow_mul, Pi.smul_apply, smul_eq_mul, coeff_vector_of_good_seq]
      congr 1
      by_cases hjn : (grid_pairs δ ι).1.2 ≤ n + 1
      · rw [if_pos (by omega), if_pos hjn]
        congr 1
        omega
      · rw [if_neg (by omega), if_neg hjn]
    rw [complex_sign_to_zmod2, hι] at key
    simpa [show L - (L - i) = i by omega] using key
  set a := aeval X (trunc_ge L F) with ha
  have haS : a ∈ (aeval X : quotient_etale_pderiv_vanishing D →ₐ[D] D⸨X⸩).range := ⟨trunc_ge L F, rfl⟩
  set B := weighted_homogenize L (trunc_lt L F) with b_def
  have h_is_homogeneous_4 : B.IsHomogeneous L := by
    apply truncation_is_homogeneous
    intro i k hik
    rw [coeff_after_subtract_leading_term]
    split_ifs with hi
    · exact coeff_sum_zero i k hi hik
    · rfl
  refine ⟨W - a, ?_, ?_⟩
  · have hyL : (W - a) * X 0 ^ L = aeval X B := by
      rw [b_def, aeval_homogenize_preserved h1, trunc_lt, sub_mul, h_w_le_truncation, ha, map_sub, map_mul, map_pow, aeval_X]
      ring
    have hyz : (W - a) * X 2 ^ L ∈ (aeval X : quotient_etale_pderiv_vanishing D →ₐ[D] D⸨X⸩).range := by
      rw [sub_mul]
      exact Subalgebra.sub_mem _ h_final_8 (Subalgebra.mul_mem _ haS (Subalgebra.pow_mem _ (intro_arg 2) _))
    obtain ⟨P, hP0⟩ := hyz
    have h_pow_ne_zero_4 : aeval X P = (W - a) * X 2 ^ L := hP0
    obtain ⟨P0, h_height_bound_40, h_height_bound_24⟩ := image_decomposition_System hP hδ P
    obtain ⟨vandermonde_and_nonvanishing, h_log_height_nonneg_2, h_gen_diff_sep, h_low_deg_rep⟩ := exists_low_degree_homogeneous_representative hP hδ
      (h_is_homogeneous_4.mul (isHomogeneous_X_pow (2 : Fin 3) L))
    have hdiff : aeval X (MvPolynomial.X 0 ^ L * P0 - vandermonde_and_nonvanishing) = 0 := by
      rw [map_sub, map_mul, map_pow, aeval_X, h_height_bound_24, h_pow_ne_zero_4, h_low_deg_rep, map_mul, map_pow, aeval_X, ← hyL]
      ring
    have total_coeff_degree : degreeOf 2 (MvPolynomial.X 0 ^ L * P0 - vandermonde_and_nonvanishing) < δ :=
      lt_of_le_of_lt (degreeOf_sub_le _ _ _) (max_lt (degree_of_two_mul_x0_pow h_height_bound_40 _) h_gen_diff_sep)
    have hp_bound_2 : (weighted_homogenize L P0).IsHomogeneous L := by
      apply truncation_is_homogeneous
      intro i k hik
      have := coeff_vanishes_below_degree_homogenization_and_approximation hK hP total_coeff_degree hdiff (i + L) k
      rw [hahn_coeff_subtractive, coeff_x0_pow_mul, if_pos (by omega), Nat.add_sub_cancel,
        coeff_vanishes_beyond_degree_hahn_series_coefficient_substitution h_log_height_nonneg_2 (by omega), sub_zero] at this
      exact this
    have hreg : is_integral_over_adjoin X (W - a) :=
      (smooth_approximation_tools_2.hahn_series_homogeneous.homogeneous_decomposition_membership.iff_two_sided (by rw [hs]; simp) (by rw [h1]; simp)
        (hz 0 le_rfl) _).mpr ⟨⟨L, B, h_is_homogeneous_4, hyL⟩, ⟨L, weighted_homogenize L P0, hp_bound_2,
          by rw [aeval_homogenize_preserved h1, h_height_bound_24, h_pow_ne_zero_4]⟩⟩
    exact (((hB δ D G hP.1).2 _ X ρ hρ).1 _).mpr hreg
  · intro n
    rw [HahnSeries.coeff_sub, w_continuous_on]
    have hneg : HahnSeries.coeff a (-((n + 1 : ℕ) : ℤ)) = 0 := by
      apply HahnSeries.coeff_eq_zero_of_lt_orderTop
      refine lt_of_lt_of_le ?_ (hahn_aeval_nonneg_order (hahn_series_order_nonneg_hahn_series_coefficient_substitution hP) _)
      exact_mod_cast (by omega : (-((n + 1 : ℕ) : ℤ)) < 0)
    rw [hneg, sub_zero]

theorem linear_independence_iff (hB : hensel_laurent_derivatives) (hK : kernel_intersection_bound) {δ : ℕ} {G : quotient_etale_pderiv_vanishing D}
    {X : Fin 3 → D⸨X⸩} (hP : normalized_hensel_setup δ G X) {E : ℕ → quotient_etale_pderiv_vanishing D} (hE : good_sequence_def_homogenization_and_approximation δ X E) (c : ℕ →₀ D) :
    (c.sum fun n a => a • coeff_vector_of_good_seq δ E n) = 0 ↔
      ∃ y ∈ special_subalgebra X, ∀ n : ℕ, y.coeff (-(n + 1 : ℕ) : ℤ) = c n :=
  ⟨linear_independence_one_direction hB hK hP hE c,
    fun ⟨_, hy, hc⟩ => linear_combination_vanishes hB hK hP hE c hy hc⟩

end Domain

end bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main.smooth_approximation_tools_2.hahn_series_homogeneous.hahn_order_truncation_independence
