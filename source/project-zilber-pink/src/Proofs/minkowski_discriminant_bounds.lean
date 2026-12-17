import Proofs.minkowski_aux_polynomials

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open NumberField Module
open scoped nonZeroDivisors

section lifting_structure_weighted_triple_approximation
variable (F : Type) [Field F] [NumberField F]

private lemma house_bound_from_places {x : F} {B : ℝ} (h : ∀ w : InfinitePlace F, w x ≤ B) :
    house x ≤ B := by
  obtain ⟨σ⟩ : Nonempty (F →+* ℂ) := inferInstance
  have hB : 0 ≤ B := (AbsoluteValue.nonneg _ _).trans (h (InfinitePlace.mk σ))
  unfold house
  refine (pi_norm_le_iff_of_nonneg hB).mpr fun φ => ?_
  rw [canonicalEmbedding.apply_at, ← InfinitePlace.apply]
  exact h _

private lemma discriminant_at_least_one_algebraic_number_theory_minkowski : (1 : ℝ) ≤ |(discr F : ℝ)| := by
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs (discr_ne_zero F)

private lemma house_degree_nonneg : 0 ≤ normalized_log_discriminant_algebraic_number_theory_minkowski F :=
  div_nonneg (Real.log_nonneg (discriminant_at_least_one_algebraic_number_theory_minkowski F)) (Nat.cast_nonneg _)

private lemma minkowski_constant_formula :
    Real.exp (log_three_times_bound_plus_house F) = 6 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (2 * normalized_log_discriminant_algebraic_number_theory_minkowski F) := by
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.mpr finrank_pos
  unfold log_three_times_bound_plus_house approximation_constant
  rw [Real.exp_add, Real.exp_log (by positivity),
    show 2 * normalized_log_discriminant_algebraic_number_theory_minkowski F = normalized_log_discriminant_algebraic_number_theory_minkowski F + normalized_log_discriminant_algebraic_number_theory_minkowski F by ring, Real.exp_add]
  ring

private lemma at_least_one_algebraic_number_theory_minkowski : 1 ≤ log_three_times_bound_plus_house F := by
  have hd : (1 : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 :=
    one_le_pow₀ (Nat.one_le_cast.mpr finrank_pos)
  have he : 1 ≤ Real.exp (2 * normalized_log_discriminant_algebraic_number_theory_minkowski F) :=
    Real.one_le_exp (by linarith [house_degree_nonneg F])
  have reduction_coordinate_height_dichotomy : (6 : ℝ) ≤ Real.exp (log_three_times_bound_plus_house F) := by
    rw [minkowski_constant_formula]
    nlinarith
  by_contra h
  have := Real.exp_lt_exp.mpr (lt_of_not_ge h)
  linarith [Real.exp_one_lt_d9]

private lemma approximation_constant_bounded_by_exp : approximation_constant F ≤ Real.exp (log_three_times_bound_plus_house F) := by
  rw [minkowski_constant_formula]
  unfold approximation_constant
  have h1 : Real.exp (normalized_log_discriminant_algebraic_number_theory_minkowski F) ≤ Real.exp (2 * normalized_log_discriminant_algebraic_number_theory_minkowski F) :=
    Real.exp_le_exp.mpr (by linarith [house_degree_nonneg F])
  have h2 : (0 : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 := by positivity
  nlinarith [Real.exp_pos (normalized_log_discriminant_algebraic_number_theory_minkowski F)]

private lemma exists_nonzero_differend_with_small_house : ∃ δ : 𝓞 F, δ ≠ 0 ∧ δ ∈ differentIdeal ℤ (𝓞 F) ∧
    house (δ : F) ≤ Real.exp (log_three_times_bound_plus_house F) := by
  classical
  have kernel_nonzero : (differentIdeal ℤ (𝓞 F) : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 :=
    FractionalIdeal.coeIdeal_ne_zero.mpr differentIdeal_ne_bot
  set I : (FractionalIdeal (𝓞 F)⁰ F)ˣ := Units.mk0 _ kernel_nonzero with hI
  set d := finrank ℚ F with d_finrank
  have hd : 0 < d := finrank_pos
  set D : ℝ := |(discr F : ℝ)| with h_disc_eq
  have hD : 1 ≤ D := discriminant_at_least_one_algebraic_number_theory_minkowski F
  set t : ℝ := 3 * Real.exp (2 * normalized_log_discriminant_algebraic_number_theory_minkowski F) with h_t_def_2
  have height_of_finite_family_nonneg : 0 ≤ t := by positivity
  have htd : t ^ d = 3 ^ d * D ^ 2 := by
    have moller_character_formula : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    have h2 : (d : ℝ) * (2 * normalized_log_discriminant_algebraic_number_theory_minkowski F) = Real.log (D ^ 2) := by
      rw [Real.log_pow]
      unfold normalized_log_discriminant_algebraic_number_theory_minkowski
      rw [← d_finrank, ← h_disc_eq]
      field_simp
      push_cast
      ring
    rw [h_t_def_2, mul_pow, ← Real.exp_nat_mul, h2, Real.exp_log (by positivity)]
  have hN : ((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) = D := by
    rw [hI, Units.val_mk0, FractionalIdeal.coeIdeal_absNorm, absNorm_differentIdeal F]
    simp [h_disc_eq, Nat.cast_natAbs]
  have main_conjunction_third_group_holds : mixedEmbedding.minkowskiBound F I ≤ ENNReal.ofReal (D * D * 2 ^ d) := by
    rw [mixedEmbedding.minkowskiBound,
      mixedEmbedding.volume_fundamentalDomain_fractionalIdealLatticeBasis,
      mixedEmbedding.volume_fundamentalDomain_latticeBasis, NumberField.mixedEmbedding.finrank,
      hN, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat, ← d_finrank]
    gcongr
    calc _ ≤ (1 : ENNReal) * ((NNReal.sqrt ‖discr F‖₊ : NNReal) : ENNReal) := by
          gcongr
          exact pow_le_one₀ (by positivity) (ENNReal.inv_le_one.mpr (by norm_num))
      _ ≤ ENNReal.ofReal D := by
          rw [one_mul, ← ENNReal.ofReal_coe_nnreal]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [Real.coe_sqrt, coe_nnnorm, Int.norm_eq_abs]
          exact Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  set eta_T_extended : NNReal := ⟨t, height_of_finite_family_nonneg⟩ with applied_result
  have hvol : ENNReal.ofReal (t ^ d) ≤
      MeasureTheory.volume (mixedEmbedding.convexBodyLT F fun _ => eta_T_extended) := by
    rw [mixedEmbedding.convexBodyLT_volume, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq,
      ← d_finrank]
    calc ENNReal.ofReal (t ^ d) = ((eta_T_extended : ENNReal) ^ d) := by
          rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_pow (NNReal.coe_nonneg _)]
          rfl
      _ ≤ _ := le_mul_of_one_le_left (by positivity)
          (by exact_mod_cast mixedEmbedding.one_le_convexBodyLTFactor F)
  have hlt : mixedEmbedding.minkowskiBound F I <
      MeasureTheory.volume (mixedEmbedding.convexBodyLT F fun _ => eta_T_extended) := by
    refine lt_of_le_of_lt main_conjunction_third_group_holds (lt_of_lt_of_le ?_ hvol)
    rw [ENNReal.ofReal_lt_ofReal_iff (by positivity), htd]
    have h23 : (2 : ℝ) ^ d < 3 ^ d := pow_lt_pow_left₀ (by norm_num) (by norm_num) hd.ne'
    have local_cont_diff_congruence : 0 < D * D := by positivity
    nlinarith
  obtain ⟨a, ha, ha0, hlt'⟩ := mixedEmbedding.exists_ne_zero_mem_ideal_lt F I hlt
  rw [hI, Units.val_mk0, FractionalIdeal.mem_coeIdeal] at ha
  obtain ⟨δ, hδ, rfl⟩ := ha
  refine ⟨δ, ?_, hδ, ?_⟩
  · rintro rfl
    simp at ha0
  · have h1 : house (algebraMap (𝓞 F) F δ) ≤ t := house_bound_from_places F fun w => (hlt' w).le
    refine h1.trans ?_
    rw [minkowski_constant_formula, h_t_def_2]
    have modular_difference_expression_derivative : (1 : ℝ) ≤ (d : ℝ) ^ 2 := one_le_pow₀ (Nat.one_le_cast.mpr hd)
    nlinarith [Real.exp_pos (2 * normalized_log_discriminant_algebraic_number_theory_minkowski F)]

private lemma degree_le_two_pow : finrank ℚ F ≤ 2 ^ scaled_convolution_partition_identity F :=
  (Nat.le_pow_clog one_lt_two _).trans
    (Nat.pow_le_pow_right (by norm_num) (by unfold scaled_convolution_partition_identity; omega))

private lemma dual_prop_three_at_least_two : 2 ≤ scaled_convolution_partition_identity F := by
  unfold scaled_convolution_partition_identity; omega

end lifting_structure_weighted_triple_approximation

section Bounds

private lemma polynomial_inequality_nat {m n r g : ℕ} (hm : m ≤ n) (hn : 1 ≤ n) (hr : r ≤ 9 * g) (hg : 2 ≤ g) :
    40 * m ^ 4 * (r + g) * (r + 1) ^ m ≤ (100 * n * g) ^ (n + 3) := by
  have h1 : (r + 1) ^ m ≤ (10 * g) ^ n :=
    (Nat.pow_le_pow_left (by omega) m).trans (Nat.pow_le_pow_right (by omega) hm)
  have h2 : m ^ 4 ≤ n ^ 4 := Nat.pow_le_pow_left hm 4
  have h3 : n ≤ (10 * n) ^ n := (by omega : n ≤ 10 * n).trans (Nat.le_self_pow (by omega) _)
  have h4 : (100 * n * g) ^ (n + 3) = (10 * g) ^ n * (10 * n) ^ n * (100 * n * g) ^ 3 := by
    rw [pow_add, show 100 * n * g = 10 * g * (10 * n) by ring, mul_pow]
  have h5 : g ≤ g ^ 3 := Nat.le_self_pow (by norm_num) g
  have reduction_coordinate_height_dichotomy : 400 * n ^ 4 * g ≤ n * (100 * n * g) ^ 3 := by
    calc 400 * n ^ 4 * g ≤ 1000000 * (n ^ 4 * g ^ 3) := by
          rw [← mul_assoc]; exact Nat.mul_le_mul (by omega) h5
      _ = n * (100 * n * g) ^ 3 := by ring
  rw [h4]
  calc 40 * m ^ 4 * (r + g) * (r + 1) ^ m ≤ 40 * n ^ 4 * (10 * g) * (10 * g) ^ n := by
        gcongr; omega
    _ = (10 * g) ^ n * (400 * n ^ 4 * g) := by ring
    _ ≤ (10 * g) ^ n * (n * (100 * n * g) ^ 3) := Nat.mul_le_mul_left _ reduction_coordinate_height_dichotomy
    _ ≤ (10 * g) ^ n * ((10 * n) ^ n * (100 * n * g) ^ 3) := by gcongr
    _ = _ := by ring

private lemma linear_le_exponential_nat {n g : ℕ} (hn : 1 ≤ n) (hg : 2 ≤ g) :
    2 * g + 3 ≤ (100 * n * g) ^ (n + 3) := by
  have h : 100 * g ≤ 100 * n * g := by nlinarith
  exact (by omega : 2 * g + 3 ≤ 100 * g).trans (h.trans (Nat.le_self_pow (by omega) _))

private lemma real_polynomial_inequality_algebraic_number_theory_minkowski {m n : ℕ} {g X Λ : ℝ} (hm : m ≤ n) (hn : 1 ≤ n) (hg : 2 ≤ g)
    (hX : 1 ≤ X) (hΛ : Λ = 2 * 10 ^ 6 * g ^ 2 * X) :
    500 * ((m : ℝ) + 1) ^ 5 * (Λ + g) ≤ 10 ^ 12 * (n : ℝ) ^ 6 * g ^ 2 * X := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hm' : (m : ℝ) + 1 ≤ 2 * n := by
    have : (m : ℝ) ≤ n := by exact_mod_cast hm
    linarith
  have h1 : ((m : ℝ) + 1) ^ 5 ≤ 32 * (n : ℝ) ^ 5 := by
    calc ((m : ℝ) + 1) ^ 5 ≤ (2 * (n : ℝ)) ^ 5 := pow_le_pow_left₀ (by positivity) hm' 5
      _ = 32 * (n : ℝ) ^ 5 := by ring
  have hY : g ≤ g ^ 2 * X := by nlinarith
  have h2 : Λ + g ≤ (2 * 10 ^ 6 + 1) * (g ^ 2 * X) := by rw [hΛ]; nlinarith
  have h3 : (n : ℝ) ^ 5 ≤ (n : ℝ) ^ 6 := pow_le_pow_right₀ hn' (by norm_num)
  have log_height_nonneg_2 : 0 ≤ g ^ 2 * X := by positivity
  calc 500 * ((m : ℝ) + 1) ^ 5 * (Λ + g)
      ≤ 500 * (32 * (n : ℝ) ^ 5) * ((2 * 10 ^ 6 + 1) * (g ^ 2 * X)) := by
        gcongr
        rw [hΛ]; positivity
    _ ≤ 10 ^ 12 * (n : ℝ) ^ 6 * (g ^ 2 * X) := by
        nlinarith [mul_le_mul_of_nonneg_right h3 log_height_nonneg_2,
          mul_nonneg (pow_nonneg (Nat.cast_nonneg n) 6) log_height_nonneg_2]
    _ = _ := by ring

end Bounds

section linear_map_valuation_transfer
variable {F : Type} [Field F] [NumberField F]

private lemma flag_structure_nonempty_monotone {r m : ℕ} {s : Fin r → 𝓞 F} {ℓ H E H' E' : ℝ} (hH : H ≤ H') (hE : E ≤ E')
    (f : Nonempty (flag_structure_algebraic_number_theory_minkowski_2 s m ℓ H E)) : Nonempty (flag_structure_algebraic_number_theory_minkowski_2 s m ℓ H' E') := by
  obtain ⟨f⟩ := f
  refine ⟨⟨f.g, f.unit, f.adapted, f.rank, f.rank_inj, f.step,
    fun I => ⟨(f.frame_rank_distinctness I).1, (f.frame_rank_distinctness I).2.trans (Real.exp_le_exp.mpr hH)⟩, f.wt,
    fun I => (f.power_bounds I).trans hH, fun I N => ?_, f.total.trans hE⟩⟩
  obtain ⟨c, h0, h1, h2, h3⟩ := f.shift I N
  exact ⟨c, h0, h1, h2, fun J => (h3 J).trans (by gcongr)⟩

end linear_map_valuation_transfer

private lemma exists_lifted_coefficients_preserving_height {F : Type} [Field F] {r k : ℕ} (hk : 0 < k) (s : Fin r → 𝓞 F)
    {ℓ B : ℝ} (hB : 0 ≤ B) (c : Finset (Fin r) → ℤ) (hc : mv_poly_weight_bounded ℓ c B) :
    ∃ c' : Finset (Fin (r * k)) → ℤ,
      tensor_table_evaluate (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) c' = tensor_table_evaluate s c ∧
        mv_poly_weight_bounded ℓ c' B := by
  classical
  let e : Fin r ↪ Fin (r * k) := ⟨fun i => finProdFinEquiv (i, ⟨0, hk⟩), fun i j h => by
    simpa using finProdFinEquiv.injective h⟩
  let g : Finset (Fin r) → Finset (Fin (r * k)) := fun J => J.map e
  have hg : Function.Injective g := Finset.map_injective e
  have he : ∀ i, s (finProdFinEquiv.symm (e i)).1 = s i := fun i => by
    change s (finProdFinEquiv.symm (finProdFinEquiv (i, ⟨0, hk⟩))).1 = s i
    rw [Equiv.symm_apply_apply]
  refine ⟨Function.extend g c 0, ?_, ?_⟩
  · unfold tensor_table_evaluate
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map ⟨g, hg⟩)) fun J' _ hJ' => ?_,
      Finset.sum_map]
    · refine Finset.sum_congr rfl fun J _ => ?_
      simp only [Function.Embedding.coeFn_mk, hg.extend_apply, subset_product_x, Finset.empty_subset,
        ite_true, Finset.sdiff_empty, g, Finset.prod_map, he]
    · have h : ¬ ∃ J, g J = J' := fun ⟨J, left_kernel_of_one_minus_eps⟩ => hJ' (Finset.mem_map.mpr ⟨J, Finset.mem_univ _, left_kernel_of_one_minus_eps⟩)
      simp [Function.extend_apply' _ _ _ h]
  · intro J'
    by_cases h : ∃ J, g J = J'
    · obtain ⟨J, rfl⟩ := h
      rw [hg.extend_apply]
      simpa [g] using hc J
    · rw [Function.extend_apply' _ _ _ h]
      simpa using hB


theorem main_result_38 : prop_implication_j_algebraic_number_theory_minkowski := by
  unfold prop_implication_j_algebraic_number_theory_minkowski main_existence_statement_algebraic_number_theory_minkowski_2
  intro h_remainder_20 intro_param_3 h_theta_diff h_galois_factorization h_intro_57 h_varpi F _ _ n K hn
  obtain ⟨δ, h_delta_nonneg_3, delta_in_ideal, h_delta_bound_5⟩ := exists_nonzero_differend_with_small_house F
  obtain ⟨θ, h_theta_le, hθ⟩ := h_galois_factorization F δ h_delta_nonneg_3
  have hS := at_least_one_algebraic_number_theory_minkowski F
  have h_theta_4 : house (θ : F) ≤ Real.exp (3 * log_three_times_bound_plus_house F) := by
    have h1 := approximation_constant_bounded_by_exp F
    calc house (θ : F) ≤ approximation_constant F * house (δ : F) ^ 2 := h_theta_le
      _ ≤ Real.exp (log_three_times_bound_plus_house F) * Real.exp (log_three_times_bound_plus_house F) ^ 2 := by
          gcongr
          exact house_nonneg _
      _ = Real.exp (3 * log_three_times_bound_plus_house F) := by
          rw [sq, ← Real.exp_add, ← Real.exp_add]
          congr 1
          ring
  obtain ⟨r, s, i₁, i₂, v, ℓ, hr, hi, integrality_under_hasse_derivative_property, hoff, hP⟩ := h_remainder_20 F K θ h_theta_4
  set g : ℕ := scaled_convolution_partition_identity F with def_g_def
  have hg : 2 ≤ g := dual_prop_three_at_least_two F
  have hg1 : (2 : ℝ) ≤ g := by exact_mod_cast hg
  have hL : 0 ≤ Real.log ((K : ℝ) + 1) :=
    Real.log_nonneg (by linarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K)])
  set X : ℝ := log_three_times_bound_plus_house F + Real.log ((K : ℝ) + 1) with hx_def
  have hX : 1 ≤ X := by linarith
  set Λ : ℝ := 2 * 10 ^ 6 * (g : ℝ) ^ 2 * X with lambda_def
  have h_g_le_x : 0 ≤ (g : ℝ) ^ 2 * X := by positivity
  have card_prod_le_nb : X ≤ Λ := by
    have h4 : (1 : ℝ) ≤ 2 * 10 ^ 6 * (g : ℝ) ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h4 (by linarith : (0 : ℝ) ≤ X)]
  have h_log_bound_13 : log_three_times_bound_plus_house F ≤ Λ := by linarith
  have hsurj : Function.Surjective (tensor_table_evaluate s) := fun x => (hP.rho_def.lift x).imp fun c hc => hc.1
  have hrel := h_theta_diff F r s ℓ Λ δ hP delta_in_ideal (h_delta_bound_5.trans (Real.exp_le_exp.mpr h_log_bound_13))
  have h_shift_bound_11 : ∀ i, ∃ P, polynomial_truncation_agreement 2 (polynomial_evaluation_shift s P)
      (MvPolynomial.C δ * (MvPolynomial.X i : MvPolynomial (Fin r) (𝓞 F))) :=
    fun i => (hrel i).imp fun P h => h.1
  have hax := hθ r s i₁ v integrality_under_hasse_derivative_property hsurj h_shift_bound_11
  have threshold_le_u := fun m => h_intro_57 F r m s i₁ i₂ ℓ Λ δ hP hi h_delta_nonneg_3 h_delta_bound_5 h_shift_bound_11 hax
  have nonneg_l : 0 ≤ ℓ := hP.size.1
  have ell_r_le_ell_r : ℓ * r ≤ Λ := hP.size.2.1
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast Fin.pos i₁
  have ell_le_lambda : ℓ ≤ Λ := by nlinarith
  have hn1 : 1 ≤ n := hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have h_bound_99 : (n : ℝ) ≤ (n : ℝ) ^ 6 := le_self_pow₀ hn' (by norm_num)
  have hk : 0 < 4 * n := by omega
  have h_inj_result : 4 * n * Λ ≤ threshold_T F n K := by
    unfold threshold_T
    rw [← def_g_def, ← hx_def, lambda_def]
    nlinarith [mul_le_mul_of_nonneg_right h_bound_99 h_g_le_x, mul_nonneg (Nat.cast_nonneg n) h_g_le_x]
  have h_coeff_vanishes_3 : 2 * Λ ≤ threshold_T F n K := by
    have : 0 ≤ Λ := by positivity
    nlinarith
  have hT : ((2 * g + 3 : ℕ) : ℝ) ≤ threshold_H F n := by
    unfold threshold_H
    rw [← def_g_def]
    exact_mod_cast linear_le_exponential_nat hn1 hg
  have z_sub_x_ne_zero : 8 * (finrank ℚ F : ℝ) ^ 2 ≤ Real.exp (threshold_H F n) := by
    have hd : (finrank ℚ F : ℝ) ≤ 2 ^ g := by exact_mod_cast degree_le_two_pow F
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have house_pow_le_pow_house : (2 : ℝ) ^ (2 * g + 3) ≤ Real.exp ((2 * g + 3 : ℕ) : ℝ) := by
      rw [show ((2 * g + 3 : ℕ) : ℝ) = ((2 * g + 3 : ℕ) : ℝ) * 1 by ring, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by norm_num) h2 _
    calc 8 * (finrank ℚ F : ℝ) ^ 2 ≤ 8 * ((2 : ℝ) ^ g) ^ 2 := by gcongr
      _ = 2 ^ (2 * g + 3) := by ring
      _ ≤ _ := house_pow_le_pow_house.trans (Real.exp_le_exp.mpr hT)
  have h_nonempty_flag : ∀ m, m ≤ n → Nonempty (flag_structure_algebraic_number_theory_minkowski_2 (fun j : Fin (r * (4 * n)) =>
      s (finProdFinEquiv.symm j).1) m ℓ (threshold_T F n K)
        (n ^ 5 * log_three_times_bound_plus_house F + threshold_H F n)) := by
    intro m hm
    have hm' : (m : ℝ) ≤ n := by exact_mod_cast hm
    have h_max_lt_chain : (m : ℝ) ≤ ((m : ℝ) + 1) ^ 5 :=
      (by linarith : (m : ℝ) ≤ m + 1).trans
        (le_self_pow₀ (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]) (by norm_num))
    refine flag_structure_nonempty_monotone ?_ ?_
      (h_varpi F r m (4 * n) (4 * m) s ℓ _ _ (by omega) (by omega) nonneg_l ?_ (threshold_le_u m))
    · unfold threshold_T
      rw [← def_g_def, ← hx_def]
      exact real_polynomial_inequality_algebraic_number_theory_minkowski hm hn1 hg1 hX lambda_def
    · have h1 : (m : ℝ) ^ 5 * log_three_times_bound_plus_house F ≤ (n : ℝ) ^ 5 * log_three_times_bound_plus_house F := by
        gcongr
      have h2 : 40 * (m : ℝ) ^ 4 * (r + g) * (r + 1) ^ m ≤ threshold_H F n := by
        unfold threshold_H
        rw [← def_g_def]
        exact_mod_cast polynomial_inequality_nat hm hn1 hr hg
      linarith
    · have hA : 0 ≤ ((m : ℝ) + 1) ^ 5 * (Λ + g) := by positivity
      calc ℓ * m ≤ Λ * m := mul_le_mul_of_nonneg_right ell_le_lambda (Nat.cast_nonneg m)
        _ ≤ (Λ + g) * ((m : ℝ) + 1) ^ 5 :=
          mul_le_mul (by linarith) h_max_lt_chain (Nat.cast_nonneg _) (by positivity)
        _ ≤ 500 * ((m : ℝ) + 1) ^ 5 * (Λ + g) := by nlinarith
  refine ⟨⟨r * (4 * n), ?_, fun j => s (finProdFinEquiv.symm j).1, ℓ, fun j => hP.abs_le_mul_height_one _, ?_,
    fun j u hu => hoff _ u hu, ?_, fun m hm => Classical.choice (h_nonempty_flag m hm)⟩⟩
  · calc r * (4 * n) ≤ 9 * g * (4 * n) := Nat.mul_le_mul_right _ hr
      _ = 36 * (n * g) := by ring
      _ ≤ 40 * (n * g) := Nat.mul_le_mul_right _ (by norm_num)
      _ = 40 * n * g := by ring
  · refine ⟨nonneg_l, ?_⟩
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right ell_r_le_ell_r (by positivity : (0 : ℝ) ≤ 4 * n)]
  · intro x
    obtain ⟨c, hc, h_aeval_eq_submodule⟩ := intro_param_3 F r s ℓ Λ hP x
    obtain ⟨c', hc', h_mem_ideal_2⟩ := exists_lifted_coefficients_preserving_height hk s
      (add_nonneg (mul_nonneg (by positivity) (house_nonneg _)) (Real.exp_pos _).le) c h_aeval_eq_submodule
    refine ⟨c', hc'.trans hc, fun J => (h_mem_ideal_2 J).trans ?_⟩
    have h0 := house_nonneg ((x : 𝓞 F) : F)
    have := Real.exp_le_exp.mpr h_coeff_vanishes_3
    nlinarith [mul_le_mul_of_nonneg_right z_sub_x_ne_zero h0]

end bounded_height_framework.algebraic_number_theory_minkowski
