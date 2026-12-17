import Proofs.number_field_height_approx

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.approximation_teichmuller
open NumberField Module bounded_height_framework.algebraic_number_theory_minkowski
open diophantine_approximation_height_bounds (ht)
open bounded_height_framework.height_bound_monomial_system (log_house)
open scoped nonZeroDivisors

namespace number_field_height_bounds_3

variable {F : Type} [Field F] [NumberField F]

theorem house_bound_from_placewise {x : 𝓞 F} {B : ℝ} (hB : 1 ≤ B) (h : ∀ v : InfinitePlace F, v (x : F) ≤ B) :
    log_house x ≤ Real.log B := by
  unfold log_house
  refine Real.log_le_log (by positivity) (max_le hB ?_)
  rw [house, pi_norm_le_iff_of_nonneg (by linarith)]
  intro φ
  rw [canonicalEmbedding.apply_at]
  simpa [InfinitePlace.apply] using h (InfinitePlace.mk φ)

theorem finite_place_integral_le_one_place_height_bounds (w : FinitePlace F) (t : 𝓞 F) : w (t : F) ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq]
  exact FinitePlace.norm_le_one F (FinitePlace.maximalIdeal w) t

def extend_by_one {φ : Type} (x : φ → F) : Option φ → F := fun i => i.elim 1 x

theorem exists_common_denominator_number_field_height_bounds_5 {φ : Type} [Fintype φ] (x : φ → F) :
    ∃ (n : ℕ) (y : Option φ → 𝓞 F), n ≠ 0 ∧ ∀ i, (y i : F) = n * extend_by_one x i := by
  classical
  choose m hm _ hmi using fun f => exists_nat_le_mulHeight₁ (x f)
  have logHeight_nat_bound : ∀ k : ℕ, IsIntegral ℤ (k : F) := fun k => by
    simpa using (isIntegral_algebraMap (R := ℤ) (A := F) (x := (k : ℤ)))
  have hint : ∀ i, IsIntegral ℤ (((∏ f, m f : ℕ) : F) * extend_by_one x i) := by
    intro i
    rcases i with _ | f
    · simpa [extend_by_one] using logHeight_nat_bound (∏ f, m f)
    · have hsplit : ((∏ f, m f : ℕ) : F) * extend_by_one x (some f) =
          ((∏ g ∈ Finset.univ.erase f, m g : ℕ) : F) * (m f * x f) := by
        rw [← Finset.mul_prod_erase Finset.univ m (Finset.mem_univ f)]
        simp only [extend_by_one, Option.elim, Nat.cast_mul]
        ring
      rw [hsplit]
      exact (logHeight_nat_bound _).mul (hmi f)
  exact ⟨∏ f, m f, fun i => ⟨_, hint i⟩,
    Finset.prod_ne_zero_iff.mpr fun f _ => hm f, fun i => rfl⟩

theorem mulHeight_vector_le_prod_mulHeight1 {φ : Type} [Fintype φ] (x : φ → F) :
    Height.mulHeight (extend_by_one x) ≤ ∏ f, Height.mulHeight₁ (x f) := by
  classical
  have hx : ∀ f, (![x f, 1] : Fin 2 → F) ≠ 0 := fun f h => by simpa using congrFun h 1
  rw [Finset.prod_congr rfl fun f _ => Height.mulHeight₁_eq_mulHeight (x f),
      ← Height.mulHeight_fun_prod_eq hx]
  let if_then_pick : Option φ → φ → Fin 2 := fun i => i.elim (fun _ => 1) fun f g => if g = f then 0 else 1
  have : extend_by_one x = (fun I : φ → Fin 2 => ∏ a, (![x a, 1] : Fin 2 → F) (I a)) ∘ if_then_pick := by
    funext i
    rcases i with _ | f
    · simp [extend_by_one, if_then_pick]
    · simp only [extend_by_one, Option.elim, Function.comp, if_then_pick]
      rw [Finset.prod_eq_single f (fun g _ hg => by simp [hg]) (by simp)]
      simp
  rw [this]
  exact Height.mulHeight_comp_le _ _

theorem fractional_ideal_height_factorization {φ : Type} [Fintype φ] (x : φ → F) : ∃ K : FractionalIdeal (𝓞 F)⁰ F,
    K ≠ 0 ∧ 1 ∈ K ∧
    (∀ f, x f ∈ K) ∧ (∀ k ∈ K, ∃ a : Option φ → 𝓞 F, k = a none + ∑ f, (a (some f) : F) * x f) ∧
    1 ≤ ((FractionalIdeal.absNorm K⁻¹ : ℚ) : ℝ) ∧
    ((FractionalIdeal.absNorm K⁻¹ : ℚ) : ℝ) * ∏ v : InfinitePlace F,
        (⨆ i, v (extend_by_one x i)) ^ v.mult =
      Height.mulHeight (extend_by_one x) := by
  classical
  obtain ⟨n, y, hn, hy⟩ := exists_common_denominator_number_field_height_bounds_5 x
  have log_lead_exists : (n : F) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have y_ne_zero : (fun i => (y i : F)) ≠ 0 :=
      fun h => log_lead_exists (by simpa [hy, extend_by_one] using congrFun h none)
  have hy_ne : y ≠ 0 := fun h => y_ne_zero (by funext i; simp [h])
  set S := Ideal.span (Set.range y) with h_s_def_2
  have hy0 : y none = (n : 𝓞 F) := RingOfIntegers.ext (by rw [hy]; simp [extend_by_one])
  have hnS : (n : 𝓞 F) ∈ S := hy0 ▸ Ideal.subset_span ⟨none, rfl⟩
  have hS : S ≠ ⊥ := fun h => log_lead_exists (by
    have h0 : (n : 𝓞 F) = 0 := by simpa [h] using hnS
    simpa using congrArg (fun t : 𝓞 F => (t : F)) h0)
  set K : FractionalIdeal (𝓞 F)⁰ F := FractionalIdeal.spanSingleton _ ((n : F)⁻¹) *
      (S : FractionalIdeal (𝓞 F)⁰ F)
    with h_k_def_2
  have hmem : ∀ k, k ∈ K ↔ ∃ t ∈ S, k = (n : F)⁻¹ * algebraMap (𝓞 F) F t := by
    intro k
    rw [h_k_def_2, FractionalIdeal.mem_singleton_mul]
    constructor
    · rintro ⟨y', hy', rfl⟩
      obtain ⟨t, ht, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp hy'
      exact ⟨t, ht, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨_, (FractionalIdeal.mem_coeIdeal _).mpr ⟨t, ht, rfl⟩, rfl⟩
  have h_u_pos : 0 < Ideal.absNorm S := Nat.pos_of_ne_zero (by rwa [Ne, Ideal.absNorm_eq_zero_iff])
  have h_s_le_bound : Ideal.absNorm S ≤ n ^ finrank ℚ F := by
    rw [← RingOfIntegers.rank, ← Ideal.absNorm_span_natCast]
    refine Nat.le_of_dvd ?_ (Ideal.absNorm_dvd_absNorm_of_le
        (Ideal.span_le.mpr (by simpa using hnS)))
    rw [Ideal.absNorm_span_natCast]
    positivity
  have hK : FractionalIdeal.absNorm K = ((n : ℚ)⁻¹) ^ finrank ℚ F * Ideal.absNorm S := by
    have h1 : ((n : F)⁻¹) = algebraMap ℚ F ((n : ℚ)⁻¹) := by simp
    rw [h_k_def_2, map_mul, FractionalIdeal.absNorm_span_singleton (𝓞 F),
        FractionalIdeal.coeIdeal_absNorm, h1,
      Algebra.norm_algebraMap, abs_of_nonneg (by positivity)]
  have h_abs_norm_eq : ((FractionalIdeal.absNorm K⁻¹ : ℚ) : ℝ) =
      (n : ℝ) ^ finrank ℚ F / Ideal.absNorm S := by
    have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    rw [map_inv₀, hK]
    push_cast
    rw [mul_inv, inv_pow, inv_inv, div_eq_mul_inv]
  refine ⟨K, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h_k_def_2]
    exact mul_ne_zero (FractionalIdeal.spanSingleton_ne_zero_iff.mpr (inv_ne_zero log_lead_exists))
      (FractionalIdeal.coeIdeal_ne_zero.mpr hS)
  · exact (hmem 1).mpr ⟨_, hnS, by simp [log_lead_exists]⟩
  · intro f
    refine (hmem _).mpr ⟨y (some f), Ideal.subset_span ⟨some f, rfl⟩, ?_⟩
    rw [← RingOfIntegers.coe_eq_algebraMap, hy]
    simp [extend_by_one, log_lead_exists]
  · intro k hk
    obtain ⟨t, ht, rfl⟩ := (hmem k).mp hk
    obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp ht
    refine ⟨c, ?_⟩
    rw [map_sum]
    simp only [map_mul]
    simp only [← RingOfIntegers.coe_eq_algebraMap, hy, Fintype.sum_option, extend_by_one, Option.elim]
    field_simp
    rw [mul_add, Finset.mul_sum]
    simp only [mul_assoc]
  · rw [h_abs_norm_eq, le_div_iff₀ (by exact_mod_cast h_u_pos), one_mul]
    exact_mod_cast h_s_le_bound
  · have hfin := NumberField.absNorm_mul_finprod_finitePlace_eq_one hy_ne
    have h_sum_elim_eq : (n : F) • extend_by_one x = fun i => ((y i : 𝓞 F) : F) := funext fun i => by simp [hy]
    rw [← Height.mulHeight_smul_eq_mulHeight (extend_by_one x) log_lead_exists, h_sum_elim_eq, NumberField.mulHeight_eq y_ne_zero]
    have hsup : ∀ v : InfinitePlace F, (⨆ i, v (y i : F)) = n * ⨆ i, v (extend_by_one x i) := by
      intro v
      simp_rw [hy, map_mul]
      rw [Real.mul_iSup_of_nonneg (by positivity)]
      simp
    simp_rw [hsup, mul_pow]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, h_abs_norm_eq]
    have hSR : (0 : ℝ) < Ideal.absNorm S := by exact_mod_cast h_u_pos
    have h_frobenius : ∏ᶠ v : FinitePlace F, ⨆ i, v (y i : F) = (Ideal.absNorm S : ℝ)⁻¹ := by
      exact eq_inv_of_mul_eq_one_right hfin
    rw [h_frobenius]
    field_simp

theorem discriminant_log_formula_number_field_height_bounds_5 : Real.log (approximation_constant F) =
    Real.log 2 + 2 * Real.log (finrank ℚ F) + normalized_log_discriminant_algebraic_number_theory_minkowski F := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  rw [approximation_constant, Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_mul (by norm_num) (by positivity),
    Real.log_pow, Real.log_exp]
  push_cast
  ring

theorem house_degree_nonneg : 0 ≤ normalized_log_discriminant_algebraic_number_theory_minkowski F := by
  refine div_nonneg (Real.log_nonneg ?_) (Nat.cast_nonneg _)
  exact_mod_cast Int.one_le_abs (discr_ne_zero F)

theorem minkowski_bound_lower : 1 + Real.log (finrank ℚ F) + normalized_log_discriminant_algebraic_number_theory_minkowski F ≤ height_offset F := le_rfl

theorem height_one_pos : 0 < approximation_constant F := by
  have : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  rw [approximation_constant]
  positivity

theorem exp_three_four_lower_bounds : (9 : ℝ) < Real.exp 3 ∧ (36 : ℝ) < Real.exp 4 := by
  have he := Real.exp_one_gt_d9
  have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
  have h4 : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
  rw [h3, h4]
  constructor <;> nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7182818283) he.le 3,
    pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7182818283) he.le 4]

theorem discriminant_squared_log_bound : Real.log (9 * approximation_constant F ^ 2) ≤ 4 * height_offset F := by
  have hc := height_one_pos (F := F)
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, discriminant_log_formula_number_field_height_bounds_5]
  have h_radical_pos : Real.log 9 + 2 * Real.log 2 < 4 := by
    rw [show Real.log 9 + 2 * Real.log 2 = Real.log 36 by
      rw [show (36 : ℝ) = 9 * 2 ^ 2 by norm_num, Real.log_mul (by norm_num) (by norm_num),
                                         Real.log_pow]; push_cast; ring]
    exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr exp_three_four_lower_bounds.2
  have := minkowski_bound_lower (F := F)
  push_cast
  linarith [house_degree_nonneg (F := F)]

theorem discriminant_shifted_log_bound (k : ℕ) : Real.log ((9 + k) * approximation_constant F) ≤ (k + 5) * height_offset F := by
  have hc := height_one_pos (F := F)
  rw [Real.log_mul (by positivity) hc.ne', discriminant_log_formula_number_field_height_bounds_5]
  have hk : Real.log (9 + k) ≤ Real.log 9 + k := by
    calc Real.log (9 + k) ≤ Real.log (9 * (1 + k)) :=
          Real.log_le_log (by positivity) (by nlinarith [(k.cast_nonneg : (0 : ℝ) ≤ k)])
      _ = Real.log 9 + Real.log (1 + k) := Real.log_mul (by norm_num) (by positivity)
      _ ≤ Real.log 9 + k := by linarith [Real.log_le_sub_one_of_pos
                                 (by positivity : (0 : ℝ) < 1 + k)]
  have h_sub_ne_zero : Real.log 9 < 3 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr exp_three_four_lower_bounds.1
  have h2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have hE := minkowski_bound_lower (F := F)
  have fourier_parity : 1 ≤ height_offset F := by
    linarith [Real.log_natCast_nonneg (finrank ℚ F), house_degree_nonneg (F := F)]
  have : (k : ℝ) + 3 ≤ (k + 3) * height_offset F := by nlinarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
  linarith [house_degree_nonneg (F := F)]

theorem infinite_place_sub_triangle_infinite_place_poly_bounds (v : InfinitePlace F) (a b : F) : v (a - b) ≤ v a + v b := by
  simp only [← InfinitePlace.norm_embedding_eq, map_sub]
  exact norm_sub_le _ _

theorem place_triangle_inequality {φ : Type} [Fintype φ] (v : InfinitePlace F) (z : φ → F) : v (∑ f, z f) ≤ ∑ f,
    v (z f) := by
  simp only [← InfinitePlace.norm_embedding_eq, map_sum]
  exact norm_sum_le _ _

theorem height_one_ge_one : 1 ≤ approximation_constant F := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast finrank_pos
  have he : 1 ≤ Real.exp (normalized_log_discriminant_algebraic_number_theory_minkowski F) := Real.one_le_exp house_degree_nonneg
  rw [approximation_constant]
  nlinarith [one_le_pow₀ (n := 2) hd]

theorem prod_mulHeight1_exp_formula {φ : Type} [Fintype φ] (x : φ → F) :
    ∏ f, Height.mulHeight₁ (x f) = Real.exp (finrank ℚ F * ∑ f, ht (x f)) := by
  have hd : (finrank ℚ F : ℝ) ≠ 0 := by exact_mod_cast finrank_pos.ne'
  rw [Finset.mul_sum, Real.exp_sum]
  refine Finset.prod_congr rfl fun f _ => ?_
  rw [diophantine_approximation_height_bounds.ht, mul_div_cancel₀ _ hd, Height.logHeight₁_eq_log_mulHeight₁,
      Real.exp_log (Height.mulHeight₁_pos _)]

theorem ht_nonneg_height_degree_bounds_3 (x : F) : 0 ≤ ht x := div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

end number_field_height_bounds_3

open number_field_height_bounds_3 in
theorem composite_prop_definition_number_field_height_approximation_2 : number_field_height_bounds_3 := by
  intro hcover h_u_exists_4 F _ _ φ _ x
  classical
  obtain ⟨K, hK0, h1K, hxK, hrep, hN1, scalar_point_eq_zero⟩ := fractional_ideal_height_factorization x
  set nonsingular_jacobian_condition : ℝ := ((FractionalIdeal.absNorm K⁻¹ : ℚ) : ℝ) with h_abs_norm_def
  set H := ∑ f, ht (x f) with h_height_def
  set c := approximation_constant F with h_c_def_4
  set m : InfinitePlace F → ℝ := fun v => ⨆ i, v (extend_by_one x i) with h_m_def
  have hc : 0 < c := height_one_pos
  have hd : 0 < finrank ℚ F := finrank_pos
  have h_alg_indep_apply : 0 ≤ H := Finset.sum_nonneg fun f _ => ht_nonneg_height_degree_bounds_3 (x f)
  have hm1 : ∀ v, 1 ≤ m v := fun v => Finite.le_ciSup_of_le none (by simp [extend_by_one])
  have h_deriv_on_ratfunc : ∀ v f, v (x f) ≤ m v := fun v f => Finite.le_ciSup_of_le (some f) le_rfl
  have hP1 : 1 ≤ ∏ v : InfinitePlace F, m v ^ v.mult := by
    exact Finset.one_le_prod₀ fun v _ => one_le_pow₀ (hm1 v)
  have jacobian_product_bound : nonsingular_jacobian_condition * ∏ v : InfinitePlace F, m v ^ v.mult ≤ Real.exp (finrank ℚ F * H) := by
    rw [scalar_point_eq_zero, ← prod_mulHeight1_exp_formula]
    exact mulHeight_vector_le_prod_mulHeight1 x
  have h_jacobian_nonneg : 0 ≤ nonsingular_jacobian_condition := by linarith
  have h_jacobian_bound : nonsingular_jacobian_condition ≤ Real.exp (finrank ℚ F * H) := le_trans (le_mul_of_one_le_right h_jacobian_nonneg hP1) jacobian_product_bound
  set s : ℝ := nonsingular_jacobian_condition ^ ((finrank ℚ F : ℝ)⁻¹) with h_sigma_over_sqrt_m
  have hs1 : 1 ≤ s := Real.one_le_rpow hN1 (by positivity)
  have h_exp_bound_8 : s ≤ Real.exp H := by
    calc s ≤ Real.exp (finrank ℚ F * H) ^ ((finrank ℚ F : ℝ)⁻¹) :=
          Real.rpow_le_rpow h_jacobian_nonneg h_jacobian_bound (by positivity)
      _ = Real.exp H := by
        rw [← Real.exp_mul]
        congr 1
        field_simp
  have jacobian_prod : ∏ _v : InfinitePlace F, s ^ _v.mult = nonsingular_jacobian_condition := by
    rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, h_sigma_over_sqrt_m,
        Real.rpow_inv_natCast_pow h_jacobian_nonneg hd.ne']
  have hI0 : K⁻¹ ≠ 0 := inv_ne_zero hK0
  have hI : ∀ z ∈ K⁻¹, ∀ k ∈ K, ∃ t : 𝓞 F, (t : F) = z * k := fun z hz k hk => by
    obtain ⟨t, ht⟩ := (FractionalIdeal.mem_one_iff _).mp
        ((FractionalIdeal.mem_inv_iff hK0).mp hz k hk)
    exact ⟨t, ht⟩
  obtain ⟨u, h_u, hu⟩ := h_u_exists_4 F K⁻¹ (fun _ => s) hI0 (fun _ => by positivity) jacobian_prod.symm.le
  obtain ⟨U, hU⟩ := hI u h_u 1 h1K
  rw [mul_one] at hU
  obtain ⟨v₀⟩ : Nonempty (InfinitePlace F) := inferInstance
  have h_bound_16 : U ≠ 0 := by
    rintro rfl
    have := (hu v₀).1
    simp only [← hU, map_zero] at this
    nlinarith
  have u_ne_zero : (U : F) ≠ 0 := by exact_mod_cast h_bound_16
  have j_squared_eq_neg_one : FractionalIdeal.spanSingleton (𝓞 F)⁰ (U : F) * K ≠ 0 :=
    mul_ne_zero (FractionalIdeal.spanSingleton_ne_zero_iff.mpr u_ne_zero) hK0
  have is_min_on_point : FractionalIdeal.absNorm K ≠ 0 := by rwa [Ne, FractionalIdeal.absNorm_eq_zero_iff]
  have h_abs_norm_le : ((FractionalIdeal.absNorm (FractionalIdeal.spanSingleton (𝓞 F)⁰ (U : F) * K) :
      ℚ) : ℝ) ≤
      ∏ v : InfinitePlace F, (3 * c) ^ v.mult := by
    have nonsing_jac_eq : nonsingular_jacobian_condition = (((FractionalIdeal.absNorm K : ℚ) : ℝ))⁻¹ := by
      rw [h_abs_norm_def, map_inv₀]; push_cast; rfl
    have abs_norm_pos_2 : (0 : ℝ) < ((FractionalIdeal.absNorm K : ℚ) : ℝ) := by
      have := FractionalIdeal.absNorm_nonneg K
      exact_mod_cast lt_of_le_of_ne this (Ne.symm is_min_on_point)
    rw [map_mul, FractionalIdeal.absNorm_span_singleton (𝓞 F), Rat.cast_mul,
        ← InfinitePlace.prod_eq_abs_norm]
    calc (∏ v : InfinitePlace F, v (U : F) ^ v.mult) * ((FractionalIdeal.absNorm K : ℚ) : ℝ)
        ≤ (∏ v : InfinitePlace F, (3 * c * s) ^ v.mult) *
            ((FractionalIdeal.absNorm K : ℚ) : ℝ) := by
          gcongr with v
          rw [hU]
          exact (hu v).2
      _ = ∏ v : InfinitePlace F, (3 * c) ^ v.mult := by
          simp_rw [mul_pow (3 * c) s]
          rw [Finset.prod_mul_distrib, jacobian_prod, nonsing_jac_eq, mul_assoc, inv_mul_cancel₀ abs_norm_pos_2.ne', mul_one]
  obtain ⟨Mf, h_main, hM⟩ := h_u_exists_4 F _ (fun _ => 3 * c) j_squared_eq_neg_one (fun _ => by positivity) h_abs_norm_le
  obtain ⟨k, h_log_le_sub_one, rfl⟩ := FractionalIdeal.mem_singleton_mul.mp h_main
  obtain ⟨M, hMk⟩ := hI u h_u k h_log_le_sub_one
  rw [← hU] at hMk
  obtain ⟨a, rfl⟩ := hrep k h_log_le_sub_one
  set N : InfinitePlace F → ℝ := fun v => Real.exp H / m v with card_def_2
  have h_pos_n : ∀ v, 0 < N v := fun v => div_pos (Real.exp_pos _) (by linarith [hm1 v])
  have h_jacobian_le_prod : nonsingular_jacobian_condition ≤ ∏ v : InfinitePlace F, N v ^ v.mult := by
    have hP0 : 0 < ∏ v : InfinitePlace F, m v ^ v.mult := by linarith
    simp_rw [card_def_2, div_pow]
    rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq,
        ← Real.exp_nat_mul,
      le_div_iff₀ hP0]
    exact jacobian_product_bound
  choose monic_polynomial_eval h_monic_eval huf using fun f => hcover F K⁻¹ N hI0 h_pos_n h_jacobian_le_prod
      (mixedEmbedding F (a (some f) : F))
  choose t₀ ht₀ using fun f => hI (monic_polynomial_eval f) (h_monic_eval f) 1 h1K
  choose t ht using fun f => hI (monic_polynomial_eval f) (h_monic_eval f) (x f) (hxK f)
  set g : φ → 𝓞 F := fun f => a (some f) - t₀ f with g_def
  set μ : 𝓞 F := a none + ∑ f, t f with h_mu_def
  have hg : ∀ (v : InfinitePlace F) f, v (g f : F) ≤ c * N v := by
    intro v f
    have := huf f v
    rw [← map_sub, mixedEmbedding.normAtPlace_apply] at this
    simpa [g_def, ht₀] using this
  have hgx : ∀ (v : InfinitePlace F) f, v ((g f : F) * x f) ≤ c * Real.exp H := by
    intro v f
    rw [map_mul]
    calc v (g f : F) * v (x f) ≤ c * N v * m v :=
          mul_le_mul (hg v f) (h_deriv_on_ratfunc v f) (by positivity) (mul_pos hc (h_pos_n v)).le
      _ = c * Real.exp H := by
          rw [card_def_2]
          field_simp [(by linarith [hm1 v] : m v ≠ 0)]
  have heq : (M : F) = U * (∑ f, (g f : F) * x f + μ) := by
    rw [hMk, h_mu_def, g_def]
    push_cast
    simp only [sub_mul, Finset.sum_sub_distrib, ht₀, ht, mul_one]
    ring
  have hu' : ∀ v : InfinitePlace F, c * s ≤ v (U : F) ∧ v (U : F) ≤ 3 * c * s := fun v => hU ▸ hu v
  have hM' : ∀ v : InfinitePlace F, c * (3 * c) ≤ v (M : F) ∧ v (M : F) ≤ 3 * c * (3 * c) :=
      fun v => hMk ▸ hM v
  have hc1 : 1 ≤ c := height_one_ge_one
  have heH : 1 ≤ Real.exp H := Real.one_le_exp h_alg_indep_apply
  set B : ℝ := (9 + Fintype.card φ) * c * Real.exp H with b_def
  have hB1 : 1 ≤ B := by
    have : (1 : ℝ) ≤ 9 + Fintype.card φ := by linarith [(Fintype.card φ).cast_nonneg (α := ℝ)]
    rw [b_def]
    calc (1 : ℝ) = 1 * 1 * 1 := by ring
      _ ≤ _ := by gcongr
  have log_b_nonneg : Real.log B ≤ H + (Fintype.card φ + 5) * height_offset F := by
    rw [b_def, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
    linarith [discriminant_shifted_log_bound (F := F) (Fintype.card φ)]
  have h_nonvanishing : c * Real.exp H ≤ B := by
    rw [b_def, mul_assoc]
    exact le_mul_of_one_le_left (by positivity)
        (by linarith [(Fintype.card φ).cast_nonneg (α := ℝ)])
  have h_dep_2 : ∀ v : InfinitePlace F, v (U : F) ≤ B := fun v => by
    rw [b_def]
    calc v (U : F) ≤ 3 * c * s := (hu' v).2
      _ ≤ 3 * c * Real.exp H := by gcongr
      _ ≤ _ := by gcongr; linarith [(Fintype.card φ).cast_nonneg (α := ℝ)]
  have hgB : ∀ (v : InfinitePlace F) f, v (g f : F) ≤ B := fun v f => by
    refine (hg v f).trans (le_trans ?_ h_nonvanishing)
    rw [card_def_2]
    exact mul_le_mul_of_nonneg_left (div_le_self (Real.exp_pos _).le (hm1 v)) hc.le
  have hμB : ∀ v : InfinitePlace F, v (μ : F) ≤ B := fun v => by
    have hμ : (μ : F) = M / U - ∑ f, (g f : F) * x f := by
      rw [heq]
      field_simp
      ring
    have hvU : 0 < v (U : F) := by nlinarith [(hu' v).1]
    calc v (μ : F) ≤ v ((M : F) / U) + v (∑ f, (g f : F) * x f) := by
          rw [hμ]; exact infinite_place_sub_triangle_infinite_place_poly_bounds _ _ _
      _ ≤ 9 * c + Fintype.card φ * (c * Real.exp H) := by
        gcongr
        · rw [map_div₀, div_le_iff₀ hvU]
          nlinarith [(hu' v).1, (hM' v).2]
        · calc v (∑ f, (g f : F) * x f) ≤ ∑ f, v ((g f : F) * x f) := place_triangle_inequality _ _
            _ ≤ ∑ _f : φ, c * Real.exp H := Finset.sum_le_sum fun f _ => hgx v f
            _ = _ := by simp
      _ ≤ B := by
        rw [b_def]
        nlinarith [(Fintype.card φ).cast_nonneg (α := ℝ)]
  refine ⟨g, U, M, μ, h_bound_16, ?_, ?_, ?_, heq, ?_⟩
  · rintro rfl
    have := (hM' v₀).1
    simp only [map_zero] at this
    nlinarith
  · refine (house_bound_from_placewise (B := 9 * c ^ 2) (by nlinarith) fun v => ?_).trans discriminant_squared_log_bound
    nlinarith [(hM' v).2]
  · intro z hz
    simp only [List.mem_cons, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and] at hz
    refine le_trans (house_bound_from_placewise hB1 fun v => ?_) log_b_nonneg
    rcases hz with rfl | rfl | ⟨f, rfl⟩
    · exact h_dep_2 v
    · exact hμB v
    · exact hgB v f
  · intro w f
    obtain ⟨r, hr⟩ := hI u h_u (x f) (hxK f)
    rw [hU, ← hr]
    exact finite_place_integral_le_one_place_height_bounds w r

end bounded_height_framework.algebraic_number_theory_minkowski.approximation_teichmuller
