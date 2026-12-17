module
public import Proofs.schwarz_lemma_approximation
public import Proofs.degree_bound_functions

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding Module

theorem sqrt_power_exp_bound {d : ℕ} (hd : 1 ≤ d) {D : ℝ} (hD : 1 ≤ D) :
    (d : ℝ) * (Real.sqrt D * 2 ^ d + 2) ^ d ≤ Real.exp (two_d_times_d_plus_one d * (1 + Real.log D)) := by
  have hs : Real.sqrt D ≤ D := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  have h_derivation_kernel : (2 : ℝ) ≤ 2 ^ d := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ d := pow_le_pow_right₀ (by norm_num) hd
  have hpos : (0 : ℝ) ≤ 2 ^ d := by positivity
  have hH : Real.sqrt D * 2 ^ d + 2 ≤ 2 ^ (d + 1) * D := by
    have h1 : Real.sqrt D * 2 ^ d ≤ 2 ^ d * D := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left hs hpos
    have h2 : (2 : ℝ) ≤ 2 ^ d * D := h_derivation_kernel.trans (le_mul_of_one_le_right hpos hD)
    rw [pow_succ]; linarith
  have hX2 : (2 : ℝ) ≤ 2 ^ (d + 1) * D := by
    have : (2 : ℝ) ≤ 2 ^ (d + 1) := by
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (d + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    exact this.trans (le_mul_of_one_le_right (by positivity) hD)
  have h_diff_at_zero : (d : ℝ) ≤ (2 ^ (d + 1) * D) ^ d := by
    have modular_difference_expression_derivative : (d : ℝ) ≤ 2 ^ d := by
      have := @Nat.lt_two_pow_self d
      exact_mod_cast this.le
    exact modular_difference_expression_derivative.trans (pow_le_pow_left₀ (by norm_num) hX2 d)
  have reduce_polynomial_identity_to_S : (d : ℝ) * (Real.sqrt D * 2 ^ d + 2) ^ d ≤ (2 ^ (d + 1) * D) ^ (2 * d) := by
    rw [two_mul, pow_add]
    exact mul_le_mul h_diff_at_zero (pow_le_pow_left₀ (by positivity) hH d) (by positivity) (by positivity)
  have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hXe : 2 ^ (d + 1) * D ≤ (Real.exp 1 * D) ^ (d + 1) := by
    rw [mul_pow]
    exact mul_le_mul (pow_le_pow_left₀ (by norm_num) he _) (le_self_pow₀ hD (by omega))
      (by linarith) (by positivity)
  calc (d : ℝ) * (Real.sqrt D * 2 ^ d + 2) ^ d ≤ (2 ^ (d + 1) * D) ^ (2 * d) := reduce_polynomial_identity_to_S
    _ ≤ ((Real.exp 1 * D) ^ (d + 1)) ^ (2 * d) := pow_le_pow_left₀ (by positivity) hXe _
    _ = Real.exp (two_d_times_d_plus_one d * (1 + Real.log D)) := by
      rw [Real.exp_nat_mul, Real.exp_add, Real.exp_log (by linarith), ← pow_mul]
      congr 1
      unfold two_d_times_d_plus_one
      ring

variable {K : Type} [Field K] [NumberField K]

theorem small_element_bounded_at_all_places :
    ∃ θ : 𝓞 K, (minpoly ℚ (θ : K)).natDegree = finrank ℚ K ∧
      ∀ w : InfinitePlace K, w (θ : K) ≤ Real.sqrt |(discr K : ℝ)| * 2 ^ finrank ℚ K + 2 := by
  classical
  set B : NNReal := NNReal.sqrt ‖discr K‖₊ * 2 ^ finrank ℚ K + 1 with b_def
  have log_height_bound_6 : (B : ℝ) = Real.sqrt |(discr K : ℝ)| * 2 ^ finrank ℚ K + 1 := by
    simp [b_def, Int.norm_eq_abs]
  have hB1 : (1 : ℝ) ≤ B := by
    rw [log_height_bound_6]
    exact le_add_of_nonneg_left (mul_nonneg (Real.sqrt_nonneg _) (by positivity))
  have h_lift_seq_eq_limit : (1 : NNReal) ≤ B := by exact_mod_cast hB1
  have main_conjunction_third_group_holds : minkowskiBound K ↑1 < (B : ENNReal) := by
    have h1 : minkowskiBound K ↑1 ≤
        ((NNReal.sqrt ‖discr K‖₊ * 2 ^ finrank ℚ K : NNReal) : ENNReal) := by
      rw [minkowskiBound, volume_fundamentalDomain_fractionalIdealLatticeBasis, Units.val_one,
        FractionalIdeal.absNorm_one, Rat.cast_one, ENNReal.ofReal_one, one_mul,
        mixedEmbedding.finrank, volume_fundamentalDomain_latticeBasis, ENNReal.coe_mul,
        ENNReal.coe_pow, ENNReal.coe_ofNat]
      gcongr ?_ * _
      exact mul_le_of_le_one_left zero_le
        (pow_le_one₀ zero_le (ENNReal.inv_le_one.mpr one_le_two))
    refine lt_of_le_of_lt h1 (ENNReal.coe_lt_coe.mpr ?_)
    rw [b_def]
    exact lt_add_one _
  have hfac : ∀ c : NNReal, 1 ≤ c → minkowskiBound K ↑1 < ((c * B : NNReal) : ENNReal) :=
    fun c hc => lt_of_lt_of_le main_conjunction_third_group_holds (ENNReal.coe_le_coe.mpr (le_mul_of_one_le_left zero_le hc))
  have hH : (B : ℝ) + 1 = Real.sqrt |(discr K : ℝ)| * 2 ^ finrank ℚ K + 2 := by
    rw [log_height_bound_6]; ring
  obtain ⟨w₀⟩ := (inferInstance : Nonempty (InfinitePlace K))
  rcases w₀.isReal_or_isComplex with hw₀ | hw₀
  · obtain ⟨θ, hθ, ratio_bound⟩ :=
      exists_primitive_element_lt_of_isReal K hw₀ (hfac _ (one_le_convexBodyLTFactor K))
    refine ⟨θ, (Field.primitive_element_iff_minpoly_natDegree_eq ℚ (θ : K)).mp hθ, fun w => ?_⟩
    rw [← hH]
    have h := ratio_bound w
    rw [max_eq_left h_lift_seq_eq_limit] at h
    linarith
  · obtain ⟨θ, hθ, ratio_bound⟩ :=
      exists_primitive_element_lt_of_isComplex K hw₀ (hfac _ (one_le_convexBodyLT'Factor K))
    refine ⟨θ, (Field.primitive_element_iff_minpoly_natDegree_eq ℚ (θ : K)).mp hθ, fun w => ?_⟩
    rw [← hH]
    have h := ratio_bound w
    push_cast at h
    have hsq : Real.sqrt (1 + (B : ℝ) ^ 2) ≤ B + 1 :=
      Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
    linarith

theorem norm_triangle_inequality_height_and_lattice_definitions {ι : Type*} (w : InfinitePlace K) (s : Finset ι) (e : ι → ℝ)
    (v : ι → mixedSpace K) :
    normAtPlace w (∑ i ∈ s, e i • v i) ≤ ∑ i ∈ s, |e i| * normAtPlace w (v i) := by
  classical
  refine Finset.induction_on s (by simp) (fun j s hj ih => ?_)
  rw [Finset.sum_insert hj, Finset.sum_insert hj]
  exact (normAtPlace_add_le _ _ _).trans (by rw [normAtPlace_smul]; linarith)

theorem span_preserved_under_mixed_embedding {ι : Type*} (b : ι → K)
    (hb : Submodule.span ℚ (Set.range b) = ⊤) :
    Submodule.span ℝ (Set.range fun i => mixedEmbedding K (b i)) = ⊤ := by
  have hmem : ∀ x : K, mixedEmbedding K x ∈
      Submodule.span ℝ (Set.range fun i => mixedEmbedding K (b i)) := by
    intro x
    have hx : x ∈ Submodule.span ℚ (Set.range b) := by rw [hb]; exact Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      exact Submodule.subset_span ⟨i, rfl⟩
    | zero => simp
    | add y z _ _ hy hz => rw [map_add]; exact Submodule.add_mem _ hy hz
    | smul q y _ hy =>
      have hq : mixedEmbedding K (q • y) = (q : ℝ) • mixedEmbedding K y := by
        refine Prod.ext (funext fun w => ?_) (funext fun w => ?_) <;>
          simp [Rat.smul_def, map_mul, map_ratCast, Complex.real_smul, smul_eq_mul]
      rw [hq]
      exact Submodule.smul_mem _ _ hy
  rw [eq_top_iff, ← (latticeBasis K).span_eq, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  rw [latticeBasis_apply]
  exact hmem _

theorem approximation_degree_bound_2d_d_plus_1 : approximation_theorem_type two_d_times_d_plus_one := by
  intro d K _ _ hd ξ hξ
  subst hd
  classical
  obtain ⟨θ, total_coeff_degree, hθ⟩ := small_element_bounded_at_all_places (K := K)
  set m := (minpoly ℚ (θ : K)).natDegree with hm
  have h_ib_result : Submodule.span ℚ (Set.range fun i : Fin m => (θ : K) ^ (i : ℕ)) = ⊤ :=
    (linearIndependent_pow (K := ℚ) (S := K) (θ : K)).span_eq_top_of_card_eq_finrank'
      (by simpa using total_coeff_degree)
  set v : Fin m → mixedSpace K := fun i => mixedEmbedding K ((θ : K) ^ (i : ℕ)) with v_def_x
  have htop : Submodule.span ℝ (Set.range v) = ⊤ := span_preserved_under_mixed_embedding _ h_ib_result
  let index_map_x : mixedSpace K := (fun w => (ξ w.1).re, fun w => ξ w.1)
  have neg_varpi_le_xi : index_map_x ∈ Submodule.span ℝ (Set.range v) := by rw [htop]; exact Submodule.mem_top
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp neg_varpi_le_xi
  set a : K := ∑ i, round (c i) • (θ : K) ^ (i : ℕ) with ha_def
  have ha : IsIntegral ℤ a := by
    have hO : a = ((∑ i, round (c i) • θ ^ (i : ℕ) : 𝓞 K) : K) := by
      rw [ha_def]; push_cast; rfl
    rw [hO]
    exact RingOfIntegers.isIntegral_coe _
  refine ⟨a, ha, fun w => ?_⟩
  have hφa : mixedEmbedding K a = ∑ i, ((round (c i) : ℤ) : ℝ) • v i := by
    rw [ha_def, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, Int.cast_smul_eq_zsmul]
  have h_sum_bound_4 : index_map_x - mixedEmbedding K a = ∑ i, (c i - round (c i)) • v i := by
    rw [← hc, hφa, ← Finset.sum_sub_distrib]
    simp_rw [sub_smul]
  have hnorm : ‖ξ w - w.embedding a‖ = normAtPlace w (index_map_x - mixedEmbedding K a) := by
    rcases w.isReal_or_isComplex with hw | hw
    · rw [normAtPlace_apply_of_isReal hw]
      have hasFDeriv_re_of_hasDerivAt : ξ w = ((ξ w).re : ℂ) := Complex.ext rfl (by simp [hξ w hw])
      rw [hasFDeriv_re_of_hasDerivAt, ← embedding_of_isReal_apply hw, ← Complex.ofReal_sub, Complex.norm_real]
      simp [index_map_x]
    · rw [normAtPlace_apply_of_isComplex hw]
      simp [index_map_x]
  have boolean_component_weight : ∀ i : Fin m, normAtPlace w (v i) = w (θ : K) ^ (i : ℕ) := fun i => by
    show normAtPlace w (mixedEmbedding K ((θ : K) ^ (i : ℕ))) = _
    rw [map_pow, map_pow, normAtPlace_apply]
  have hw0 : 0 ≤ w (θ : K) := by simpa using normAtPlace_nonneg w (mixedEmbedding K (θ : K))
  have hD : (1 : ℝ) ≤ |(discr K : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  set H : ℝ := Real.sqrt |(discr K : ℝ)| * 2 ^ finrank ℚ K + 2 with h_height_def_2
  have one_le_h : 1 ≤ H := by
    rw [h_height_def_2]
    have := mul_nonneg (Real.sqrt_nonneg |(discr K : ℝ)|) (pow_nonneg zero_le_two (finrank ℚ K))
    linarith
  rw [hnorm, h_sum_bound_4]
  calc normAtPlace w (∑ i, (c i - round (c i)) • v i)
      ≤ ∑ i, |c i - round (c i)| * normAtPlace w (v i) := norm_triangle_inequality_height_and_lattice_definitions w _ _ _
    _ ≤ ∑ _i : Fin m, 1 * H ^ finrank ℚ K := by
      refine Finset.sum_le_sum fun i _ => mul_le_mul ((abs_sub_round _).trans (by norm_num)) ?_
        (normAtPlace_nonneg _ _) zero_le_one
      rw [boolean_component_weight i]
      have hi : (i : ℕ) ≤ finrank ℚ K := by have := i.2; omega
      exact (pow_le_pow_left₀ hw0 (hθ w) _).trans (pow_le_pow_right₀ one_le_h hi)
    _ = (finrank ℚ K : ℝ) * H ^ finrank ℚ K := by simp [total_coeff_degree]
    _ ≤ Real.exp (two_d_times_d_plus_one (finrank ℚ K) * (1 + Real.log |(discr K : ℝ)|)) :=
      sqrt_power_exp_bound Module.finrank_pos hD

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
