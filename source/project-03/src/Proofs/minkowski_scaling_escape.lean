module
public import Proofs.height_discriminant_bounds_2

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open NumberField NumberField.mixedEmbedding Height Module IsDedekindDomain Real
open scoped NNReal ENNReal nonZeroDivisors

variable {L : Type} [Field L] [NumberField L]

private lemma minkowski_bound_nnreal :
    minkowskiBound L 1 ≤ ((NNReal.sqrt (discr L).natAbs * 2 ^ finrank ℚ L : ℝ≥0) : ℝ≥0∞) := by
  rw [minkowskiBound, volume_fundamentalDomain_fractionalIdealLatticeBasis,
    Units.val_one, FractionalIdeal.absNorm_one, Rat.cast_one,
    ENNReal.ofReal_one, one_mul, mixedEmbedding.finrank, volume_fundamentalDomain_latticeBasis,
    ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_ofNat,
    show (NNReal.sqrt (discr L).natAbs : ℝ≥0∞) = (1 : ℝ≥0∞) * NNReal.sqrt (discr L).natAbs by
      rw [one_mul]]
  gcongr
  · exact pow_le_one₀ (by positivity) (by simp)
  · rw [← NNReal.coe_le_coe, coe_nnnorm, Int.norm_eq_abs, NNReal.coe_natCast, Nat.cast_natAbs,
      Int.cast_abs]

private lemma exists_integral_generator_bounded :
    ∃ θ : 𝓞 L, IntermediateField.adjoin ℚ {(θ : L)} = ⊤ ∧
      ∀ w : InfinitePlace L, w θ ≤ 2 ^ (finrank ℚ L + 2) * |(discr L : ℝ)| := by
  set N := (discr L).natAbs with hN
  have hN1 : (1 : ℝ) ≤ N := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr (discr_ne_zero L))
  have h_reduction_bound : |(discr L : ℝ)| = N := by rw [hN, Nat.cast_natAbs, Int.cast_abs]
  set B : ℝ≥0 := NNReal.sqrt N * 2 ^ finrank ℚ L + 1 with hB
  have h_abs_m_bound : minkowskiBound L 1 < B := by
    refine lt_of_le_of_lt minkowski_bound_nnreal (ENNReal.coe_lt_coe.mpr ?_)
    rw [hB]
    exact lt_add_one _
  have hB1 : (1 : ℝ≥0) ≤ B := le_add_self
  have hsq : Real.sqrt N ≤ N := by
    calc Real.sqrt N ≤ Real.sqrt ((N : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = N := Real.sqrt_sq (by linarith)
  have b_le_g_sub_u : (B : ℝ) + 1 ≤ 2 ^ (finrank ℚ L + 2) * N := by
    have h2 : (1 : ℝ) ≤ 2 ^ finrank ℚ L := one_le_pow₀ (by norm_num)
    simp only [hB, NNReal.coe_add, NNReal.coe_mul, Real.coe_sqrt, NNReal.coe_natCast,
      NNReal.coe_pow, NNReal.coe_ofNat, NNReal.coe_one, pow_add]
    nlinarith [mul_le_mul_of_nonneg_right hsq (by positivity : (0 : ℝ) ≤ 2 ^ finrank ℚ L)]
  rw [h_reduction_bound]
  obtain ⟨w₀⟩ := (inferInstance : Nonempty (InfinitePlace L))
  rcases w₀.isReal_or_isComplex with hw | hw
  · have h : minkowskiBound L 1 < convexBodyLTFactor L * B :=
      calc minkowskiBound L 1 < B := h_abs_m_bound
        _ = 1 * B := (one_mul _).symm
        _ ≤ convexBodyLTFactor L * B := by gcongr; exact_mod_cast one_le_convexBodyLTFactor L
    obtain ⟨θ, hθ, ratio_bound⟩ := exists_primitive_element_lt_of_isReal L hw h
    refine ⟨θ, hθ, fun w => ?_⟩
    have h1 := ratio_bound w
    rw [max_eq_left hB1] at h1
    linarith
  · have h : minkowskiBound L 1 < convexBodyLT'Factor L * B :=
      calc minkowskiBound L 1 < B := h_abs_m_bound
        _ = 1 * B := (one_mul _).symm
        _ ≤ convexBodyLT'Factor L * B := by gcongr; exact_mod_cast one_le_convexBodyLT'Factor L
    obtain ⟨θ, hθ, ratio_bound⟩ := exists_primitive_element_lt_of_isComplex L hw h
    refine ⟨θ, hθ, fun w => ?_⟩
    have h1 := ratio_bound w
    have h2 : Real.sqrt (1 + (B : ℝ) ^ 2) ≤ 1 + B :=
      calc Real.sqrt (1 + (B : ℝ) ^ 2) ≤ Real.sqrt ((1 + B) ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith [B.2])
        _ = 1 + B := Real.sqrt_sq (by positivity)
    linarith

private lemma algebraMap_mem_fractional_ideal_iff {r : 𝓞 L} {I : Ideal (𝓞 L)} :
    algebraMap (𝓞 L) L r ∈ (I : FractionalIdeal (𝓞 L)⁰ L) ↔ r ∈ I := by
  rw [FractionalIdeal.mem_coeIdeal]
  constructor
  · rintro ⟨x', hx', h⟩
    rwa [← IsFractionRing.injective (𝓞 L) L h]
  · intro h
    exact ⟨r, h, rfl⟩

private lemma mem_spanFinset_univ {ι : Type} [Fintype ι] (t : ι → L) (a : ι) :
    t a ∈ FractionalIdeal.spanFinset (𝓞 L) Finset.univ t := by
  rw [← FractionalIdeal.mem_coe, FractionalIdeal.spanFinset_coe]
  exact Submodule.subset_span ⟨a, Finset.mem_coe.mpr (Finset.mem_univ a), rfl⟩

private lemma exists_scaling_escape_height_one {ι : Type} [Finite ι] (t : ι → L) (ht : t ≠ 0)
    (w : HeightOneSpectrum (𝓞 L)) :
    ∃ x : L, (∀ a, x * t a ∈ (1 : FractionalIdeal (𝓞 L)⁰ L)) ∧
      ∃ a, x * t a ∉ (w.asIdeal : FractionalIdeal (𝓞 L)⁰ L) := by
  have := Fintype.ofFinite ι
  set I := FractionalIdeal.spanFinset (𝓞 L) Finset.univ t with eq_i_def
  have hI : I ≠ 0 := by
    rw [FractionalIdeal.spanFinset_ne_zero]
    obtain ⟨a, ha⟩ := Function.ne_iff.mp ht
    exact ⟨a, Finset.mem_univ a, ha⟩
  have hinv : ∀ x ∈ I⁻¹, ∀ a, x * t a ∈ (1 : FractionalIdeal (𝓞 L)⁰ L) := fun x hx a =>
    (FractionalIdeal.mem_inv_iff hI).mp hx _ (mem_spanFinset_univ t a)
  by_contra! h
  have hle : I⁻¹ * I ≤ (w.asIdeal : FractionalIdeal (𝓞 L)⁰ L) := by
    rw [FractionalIdeal.mul_le]
    intro x hx y hy
    have hy' : y ∈ Submodule.span (𝓞 L) (t '' (Finset.univ : Finset ι)) := by
      rw [← FractionalIdeal.spanFinset_coe, FractionalIdeal.mem_coe]; exact hy
    rw [← FractionalIdeal.mem_coe]
    refine Submodule.span_induction (p := fun y _ =>
      x * y ∈ ((w.asIdeal : FractionalIdeal (𝓞 L)⁰ L) : Submodule (𝓞 L) L)) ?_ ?_ ?_ ?_ hy'
    · rintro _ ⟨a, -, rfl⟩
      exact h x (hinv x hx) a
    · simp
    · intro y z _ _ hy hz
      rw [mul_add]
      exact Submodule.add_mem _ hy hz
    · intro c y _ hy
      rw [mul_smul_comm]
      exact Submodule.smul_mem _ c hy
  rw [inv_mul_cancel₀ hI, ← FractionalIdeal.coeIdeal_top,
    FractionalIdeal.coeIdeal_le_coeIdeal L] at hle
  exact w.isPrime.ne_top (top_le_iff.mp hle)

private lemma exists_element_avoiding_finite_spectrum (W : Finset (HeightOneSpectrum (𝓞 L)))
    (w : HeightOneSpectrum (𝓞 L)) :
    ∃ e : 𝓞 L, e ∉ w.asIdeal ∧ ∀ w' ∈ W, w' ≠ w → e ∈ w'.asIdeal := by
  classical
  have hle : ¬ (∏ w' ∈ W.erase w, w'.asIdeal) ≤ w.asIdeal := by
    intro h
    obtain ⟨w', hw', hle⟩ := (Ideal.IsPrime.prod_le w.isPrime).mp h
    have heq : w'.asIdeal = w.asIdeal := w'.isMaximal.eq_of_le w.isPrime.ne_top hle
    exact (Finset.mem_erase.mp hw').1 (HeightOneSpectrum.ext heq)
  obtain ⟨e, h_ramification_bound, e_x_times_x_minus_one⟩ := SetLike.not_le_iff_exists.mp hle
  refine ⟨e, e_x_times_x_minus_one, fun w' hw' kernel_nonzero => ?_⟩
  exact (Ideal.prod_le_inf.trans (Finset.inf_le (Finset.mem_erase.mpr ⟨kernel_nonzero, hw'⟩))) h_ramification_bound

private lemma exists_scaling_escape_finite_spectrum {ι : Type} [Finite ι] (t : ι → L) (ht : t ≠ 0)
    (W : Finset (HeightOneSpectrum (𝓞 L))) :
    ∃ s₀ : L, (∀ a, s₀ * t a ∈ (1 : FractionalIdeal (𝓞 L)⁰ L)) ∧
      ∀ w ∈ W, ∃ a, s₀ * t a ∉ (w.asIdeal : FractionalIdeal (𝓞 L)⁰ L) := by
  classical
  choose x hx a hxa using exists_scaling_escape_height_one t ht
  choose e he e_x_times_x_minus_one using exists_element_avoiding_finite_spectrum W
  refine ⟨∑ w ∈ W, (e w : L) * x w, fun b => ?_, fun w hw => ⟨a w, fun hmem => ?_⟩⟩
  · rw [← FractionalIdeal.mem_coe, Finset.sum_mul]
    refine Submodule.sum_mem _ fun w _ => ?_
    rw [mul_assoc, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ ((FractionalIdeal.mem_coe).mpr (hx w b))
  · apply hxa w
    obtain ⟨z, hz⟩ := (FractionalIdeal.mem_one_iff _).mp (hx w (a w))
    have h_prod_bound_2 : ∀ w' ∈ W.erase w, (e w' : L) * x w' * t (a w) ∈
        ((w.asIdeal : FractionalIdeal (𝓞 L)⁰ L) : Submodule (𝓞 L) L) := by
      intro w' hw'
      obtain ⟨z', hz'⟩ := (FractionalIdeal.mem_one_iff _).mp (hx w' (a w))
      rw [FractionalIdeal.mem_coe, mul_assoc, ← hz', ← map_mul,
        algebraMap_mem_fractional_ideal_iff]
      exact Ideal.mul_mem_right _ _ (e_x_times_x_minus_one w' w hw (Ne.symm (Finset.mem_erase.mp hw').1))
    rw [Finset.sum_mul, ← Finset.add_sum_erase W _ hw] at hmem
    have first_map_eq : (e w : L) * x w * t (a w) ∈
        ((w.asIdeal : FractionalIdeal (𝓞 L)⁰ L) : Submodule (𝓞 L) L) := by
      have := Submodule.sub_mem _ ((FractionalIdeal.mem_coe).mpr hmem)
        (Submodule.sum_mem _ fun w' hw' => h_prod_bound_2 w' hw')
      simpa using this
    rw [FractionalIdeal.mem_coe, mul_assoc, ← hz, ← map_mul,
      algebraMap_mem_fractional_ideal_iff] at first_map_eq
    rw [← hz, algebraMap_mem_fractional_ideal_iff]
    exact ((w.isPrime.mem_or_mem first_map_eq).resolve_left (he w))

private lemma exists_scaling_with_height_bound {ι : Type} (t : ι → L)
    (W : Finset (HeightOneSpectrum (𝓞 L))) (s₀ : L)
    (hs₀ : ∀ a, s₀ * t a ∈ (1 : FractionalIdeal (𝓞 L)⁰ L))
    (h_ideal_non_member : ∀ w ∈ W, ∃ a, s₀ * t a ∉ (w.asIdeal : FractionalIdeal (𝓞 L)⁰ L))
    (M : ℕ) (hM : 0 < M) (hM1 : ∀ a, (M : L) * t a ∈ (1 : FractionalIdeal (𝓞 L)⁰ L))
    (h_mul_in_ideal : ∀ w ∈ W, ∀ a, (M : L) * t a ∈ (w.asIdeal : FractionalIdeal (𝓞 L)⁰ L))
    (θ : 𝓞 L) (hθ : IntermediateField.adjoin ℚ {(θ : L)} = ⊤) :
    ∃ s : L, s ≠ 0 ∧ (∀ a, s * t a ∈ (1 : FractionalIdeal (𝓞 L)⁰ L)) ∧
      (∀ w ∈ W, ∃ a, s * t a ∉ (w.asIdeal : FractionalIdeal (𝓞 L)⁰ L)) ∧
      ∀ w : InfinitePlace L, w s ≤ finrank ℚ L * M * max 1 (w θ) ^ finrank ℚ L := by
  have theta_is_integral : IsIntegral ℚ (θ : L) := Algebra.IsIntegral.isIntegral _
  have hadj : Algebra.adjoin ℚ {(θ : L)} = ⊤ := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic theta_is_integral.isAlgebraic, hθ,
      IntermediateField.top_toSubalgebra]
  set pb := PowerBasis.ofAdjoinEqTop theta_is_integral hadj with hpb
  have hdim : pb.dim = finrank ℚ L := pb.finrank.symm
  have hbasis : ∀ i, pb.basis i = (θ : L) ^ (i : ℕ) := fun i => by
    rw [pb.coe_basis]
    rfl
  set r := pb.basis.repr s₀ with hr
  set s : L := ∑ i, ((M : ℚ) * Int.fract (r i / M)) • (θ : L) ^ (i : ℕ) with hs
  have hMq : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  have h_sum_repr : s₀ = ∑ i, r i • (θ : L) ^ (i : ℕ) := by
    conv_lhs => rw [← pb.basis.sum_repr s₀]
    simp only [hbasis]
    rfl
  have hdiff : s₀ - s = ∑ i, ((⌊r i / M⌋ : ℤ) : L) * ((M : L) * (θ : L) ^ (i : ℕ)) := by
    rw [h_sum_repr, hs, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← sub_smul, Rat.smul_def]
    have h : r i - (M : ℚ) * Int.fract (r i / M) = (⌊r i / M⌋ : ℚ) * M := by
      rw [Int.fract]
      field_simp
      ring
    rw [h]
    push_cast
    ring
  have frac_ideal_div : ∀ J : FractionalIdeal (𝓞 L)⁰ L, (∀ a, (M : L) * t a ∈ J) →
      ∀ a, (s₀ - s) * t a ∈ J := by
    intro J left_kernel_of_one_minus_eps a
    rw [hdiff, Finset.sum_mul, ← FractionalIdeal.mem_coe]
    refine Submodule.sum_mem _ fun i _ => ?_
    have h : ((⌊r i / M⌋ : ℤ) : L) * ((M : L) * (θ : L) ^ (i : ℕ)) * t a =
        (⌊r i / M⌋ : ℤ) • ((θ ^ (i : ℕ) : 𝓞 L) • ((M : L) * t a)) := by
      rw [zsmul_eq_mul, Algebra.smul_def, map_pow]
      ring_nf
    rw [h]
    exact Submodule.smul_of_tower_mem _ _
      (Submodule.smul_mem _ _ ((FractionalIdeal.mem_coe).mpr (left_kernel_of_one_minus_eps a)))
  have hint : ∀ a, s * t a ∈ (1 : FractionalIdeal (𝓞 L)⁰ L) := by
    intro a
    have h : s * t a = s₀ * t a - (s₀ - s) * t a := by ring
    rw [h, ← FractionalIdeal.mem_coe]
    exact Submodule.sub_mem _ ((FractionalIdeal.mem_coe).mpr (hs₀ a))
      ((FractionalIdeal.mem_coe).mpr (frac_ideal_div 1 hM1 a))
  have hW : ∀ w ∈ W, ∃ a, s * t a ∉ (w.asIdeal : FractionalIdeal (𝓞 L)⁰ L) := by
    intro w hw
    obtain ⟨a, ha⟩ := h_ideal_non_member w hw
    refine ⟨a, fun hsa => ha ?_⟩
    have h : s₀ * t a = s * t a + (s₀ - s) * t a := by ring
    rw [h, ← FractionalIdeal.mem_coe]
    exact Submodule.add_mem _ ((FractionalIdeal.mem_coe).mpr hsa)
      ((FractionalIdeal.mem_coe).mpr (frac_ideal_div _ (h_mul_in_ideal w hw) a))
  have hn1 : 1 ≤ finrank ℚ L := Module.finrank_pos
  have hsize : ∀ w : InfinitePlace L, w s ≤ finrank ℚ L * M * max 1 (w θ) ^ finrank ℚ L := by
    intro w
    have log_height_bound_2 : ∀ i : Fin pb.dim, w.1 (((M : ℚ) * Int.fract (r i / M)) • (θ : L) ^ (i : ℕ)) ≤
        M * max 1 (w θ) ^ finrank ℚ L := by
      intro i
      rw [Rat.smul_def, map_mul, map_pow]
      have hq : w.1 (((M : ℚ) * Int.fract (r i / M) : ℚ) : L) ≤ M := by
        have h := InfinitePlace.map_ratCast w ((M : ℚ) * Int.fract (r i / M))
        change w.1 _ = _ at h
        rw [h, ← Rat.norm_cast_real, Real.norm_eq_abs, ← Rat.cast_abs]
        have hq' : |(M : ℚ) * Int.fract (r i / M)| ≤ M := by
          rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg M) (Int.fract_nonneg _))]
          nlinarith [Int.fract_nonneg (r i / M), Int.fract_lt_one (r i / M),
            (Nat.cast_nonneg M : (0 : ℚ) ≤ M)]
        exact_mod_cast hq'
      have h_theta_le : w.1 (θ : L) ^ (i : ℕ) ≤ max 1 (w θ) ^ finrank ℚ L := by
        calc w.1 (θ : L) ^ (i : ℕ) ≤ max 1 (w θ) ^ (i : ℕ) :=
              pow_le_pow_left₀ (AbsoluteValue.nonneg _ _) (le_max_right _ _) _
          _ ≤ max 1 (w θ) ^ finrank ℚ L :=
              pow_le_pow_right₀ (le_max_left _ _) (by rw [← hdim]; exact i.2.le)
      exact mul_le_mul hq h_theta_le (pow_nonneg (AbsoluteValue.nonneg _ _) _) (by positivity)
    calc w s = w.1 s := rfl
      _ ≤ ∑ i, w.1 (((M : ℚ) * Int.fract (r i / M)) • (θ : L) ^ (i : ℕ)) :=
          AbsoluteValue.sum_le _ _ _
      _ ≤ ∑ _i : Fin pb.dim, (M : ℝ) * max 1 (w θ) ^ finrank ℚ L :=
          Finset.sum_le_sum fun i _ => log_height_bound_2 i
      _ = finrank ℚ L * M * max 1 (w θ) ^ finrank ℚ L := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hdim, nsmul_eq_mul]
          ring
  by_cases h0 : s = 0
  · refine ⟨M, by exact_mod_cast hM.ne', hM1, fun w hw => ?_, fun w => ?_⟩
    · obtain ⟨a, ha⟩ := hW w hw
      rw [h0, zero_mul] at ha
      exact absurd ((FractionalIdeal.mem_coe).mp (Submodule.zero_mem _)) ha
    · have h := InfinitePlace.map_ratCast w (M : ℚ)
      rw [Rat.cast_natCast, ← Rat.norm_cast_real, Real.norm_eq_abs, Rat.cast_natCast,
        Nat.abs_cast] at h
      rw [h]
      have h1 : (1 : ℝ) ≤ max 1 (w θ) ^ finrank ℚ L := one_le_pow₀ (le_max_left _ _)
      have h2 : (1 : ℝ) ≤ finrank ℚ L := by exact_mod_cast hn1
      have omega1_relation : (0 : ℝ) ≤ M := by positivity
      nlinarith [mul_le_mul h2 h1 zero_le_one (by positivity)]
  · exact ⟨s, h0, hint, hW, hsize⟩

private lemma logHeight_one_bound_via_infinite_places (s : L) {y : L} (hy : y ≠ 0)
    (hsy : s * y ∈ (1 : FractionalIdeal (𝓞 L)⁰ L)) :
    logHeight₁ s ≤ ∑ w : InfinitePlace L, (w.mult : ℝ) * log⁺ (w s) + 2 * logHeight₁ y := by
  obtain ⟨z, hz⟩ := (FractionalIdeal.mem_one_iff _).mp hsy
  have h1 : logHeight₁ s ≤ logHeight₁ (s * y) + logHeight₁ y := by
    calc logHeight₁ s = logHeight₁ ((s * y) * y⁻¹) := by rw [mul_inv_cancel_right₀ hy]
      _ ≤ logHeight₁ (s * y) + logHeight₁ y⁻¹ := logHeight₁_mul_le _ _
      _ = logHeight₁ (s * y) + logHeight₁ y := by rw [logHeight₁_inv]
  have h2 : logHeight₁ (s * y) ≤
      ∑ w : InfinitePlace L, (w.mult : ℝ) * (log⁺ (w s) + log⁺ (w y)) := by
    rw [NumberField.logHeight₁_eq]
    have hfin : ∑ᶠ v : FinitePlace L, log⁺ (v (s * y)) = 0 := by
      apply finsum_eq_zero_of_forall_eq_zero
      intro v
      rw [← hz, Real.posLog_eq_zero_iff, abs_of_nonneg (apply_nonneg _ _),
        ← FinitePlace.norm_embedding_eq]
      exact FinitePlace.norm_le_one L _ z
    rw [hfin, add_zero]
    gcongr with w
    rw [map_mul]
    exact Real.posLog_mul
  have h3 : ∑ w : InfinitePlace L, (w.mult : ℝ) * log⁺ (w y) ≤ logHeight₁ y := by
    rw [NumberField.logHeight₁_eq]
    have : 0 ≤ ∑ᶠ v : FinitePlace L, log⁺ (v y) := finsum_nonneg fun _ => Real.posLog_nonneg
    linarith
  have h4 : ∑ w : InfinitePlace L, (w.mult : ℝ) * (log⁺ (w s) + log⁺ (w y)) =
      ∑ w : InfinitePlace L, (w.mult : ℝ) * log⁺ (w s) +
        ∑ w : InfinitePlace L, (w.mult : ℝ) * log⁺ (w y) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun w _ => by ring
  linarith

private lemma logHeight_pair_eq_logHeight_one (x : L) : logHeight ![(1 : L), x] = logHeight₁ x := by
  rw [logHeight₁_eq_logHeight]
  unfold logHeight
  rw [mulHeight_swap]

private lemma height_combinatorial_inequality {n d T S D Y A H y : ℝ} (hn1 : 1 ≤ n) (hnd : n ≤ d) (valuation_subring_integral_2 : 0 ≤ T)
    (hS : 0 ≤ S) (hD : 0 ≤ D) (hY : Y ≤ n + S + T + n * (n + 2) + n * D) (hy : y ≤ T)
    (hA : A ≤ n * Y) (hH : H ≤ A + 2 * y) :
    H ≤ 3 * (d + 2) ^ 2 * (T + D + n * (S + 1)) := by
  set C : ℝ := 3 * (d + 2) ^ 2 with hC
  have moller_character_formula : (0 : ℝ) ≤ d := by linarith
  have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ n := by linarith
  have degree_upper_bound : d + 2 ≤ C := by rw [hC]; nlinarith
  have range_bdd_above : d * d ≤ C := by rw [hC]; nlinarith
  have h_divisibility_3 : d + d * (d + 2) ≤ C := by rw [hC]; nlinarith
  have h_n_sq_le_d_sq : n * n ≤ d * d := mul_le_mul hnd hnd quadratic_form_real_part_nonnegativity moller_character_formula
  have h_poly_ineq : n + n * (n + 2) ≤ d + d * (d + 2) :=
    add_le_add hnd (mul_le_mul hnd (by linarith) (by linarith) moller_character_formula)
  have h1 : n * T + 2 * T ≤ C * T := by
    have := mul_le_mul_of_nonneg_right (show n + 2 ≤ C by linarith) valuation_subring_integral_2
    linarith [show (n + 2) * T = n * T + 2 * T by ring]
  have h2 : n * n * D ≤ C * D := mul_le_mul_of_nonneg_right (by linarith) hD
  have spectrum_map_comp : 1 ≤ C := by linarith
  have h3 : n * S ≤ C * (n * S) := le_mul_of_one_le_left (by positivity) spectrum_map_comp
  have h4 : n * (n + n * (n + 2)) ≤ C * n := by
    rw [mul_comm C]
    exact mul_le_mul_of_nonneg_left (by linarith) quadratic_form_real_part_nonnegativity
  have reduce_polynomial_identity_to_S : n * Y ≤ n * (n + S + T + n * (n + 2) + n * D) := mul_le_mul_of_nonneg_left hY quadratic_form_real_part_nonnegativity
  have exp_nilpotent_intertiner : n * (n + S + T + n * (n + 2) + n * D) =
      n * (n + n * (n + 2)) + n * S + n * T + n * n * D := by ring
  have hgoal : C * (T + D + n * (S + 1)) = C * T + C * D + C * (n * S) + C * n := by ring
  rw [hgoal]
  linarith

private def triple_square_bound (N : ℕ) : ℕ := 3 * ((N + 2) * (N + 2))

private lemma triple_square_bound_computable : Computable triple_square_bound := by
  have h : Primrec fun N : ℕ => N + 2 := Primrec.nat_add.comp Primrec.id (Primrec.const 2)
  exact (Primrec.nat_mul.comp (Primrec.const 3) (Primrec.nat_mul.comp h h)).to_comp

private lemma triple_square_monotone_growth : integral_scaling_with_prime_control triple_square_bound := by
  intro d' d ι _ hd' _ L _ _ hd t ht S
  classical
  set n := finrank ℚ L with hn
  have hn1 : 1 ≤ n := Module.finrank_pos
  set Q : ℕ := ∏ q ∈ S, (q : ℕ) with hQ
  have h_log_height_nonneg_2 : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q _ => q.2.ne_zero
  have h_deformation : Ideal.span {(Q : 𝓞 L)} ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact_mod_cast h_log_height_nonneg_2
  set W := (Ideal.finite_factors h_deformation).toFinset with hW
  have h_mem_iff_3 : ∀ w, w ∈ W ↔ (Q : 𝓞 L) ∈ w.asIdeal := fun w => by
    rw [hW, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Ideal.dvd_span_singleton]
  choose m hm0 h_house_bound_m h_nat_le_height_2 using fun a => exists_nat_le_mulHeight₁ (t a)
  set N : ℕ := ∏ a, m a with hN
  have valuation_bound_submodule_2 : N ≠ 0 := Finset.prod_ne_zero_iff.mpr fun a _ => hm0 a
  have h_is_integral_20 : ∀ a, IsIntegral ℤ ((N : L) * t a) := fun a => by
    rw [hN, ← Finset.mul_prod_erase _ _ (Finset.mem_univ a), Nat.cast_mul,
      mul_comm ((m a : ℕ) : L), mul_assoc]
    have hc : IsIntegral ℤ (((∏ b ∈ Finset.univ.erase a, m b : ℕ)) : L) := by
      rw [← map_natCast (algebraMap ℤ L)]
      exact isIntegral_algebraMap
    exact hc.mul (h_nat_le_height_2 a)
  set cone_vector : ι → 𝓞 L := fun a => ⟨(N : L) * t a, h_is_integral_20 a⟩ with h_kappa_in_set
  have scaled_torsion_identity : ∀ a, ((Q * N : ℕ) : L) * t a = algebraMap (𝓞 L) L ((Q : 𝓞 L) * cone_vector a) := by
    intro a
    rw [map_mul, map_natCast]
    push_cast
    rw [mul_assoc]
    rfl
  have hM1 : ∀ a, ((Q * N : ℕ) : L) * t a ∈ (1 : FractionalIdeal (𝓞 L)⁰ L) := fun a => by
    rw [scaled_torsion_identity]
    exact (FractionalIdeal.mem_one_iff _).mpr ⟨_, rfl⟩
  have h_mul_in_ideal : ∀ w ∈ W, ∀ a, ((Q * N : ℕ) : L) * t a ∈
      (w.asIdeal : FractionalIdeal (𝓞 L)⁰ L) := fun w hw a => by
    rw [scaled_torsion_identity, algebraMap_mem_fractional_ideal_iff]
    exact Ideal.mul_mem_right _ _ ((h_mem_iff_3 w).mp hw)
  obtain ⟨θ, hθ, ratio_bound⟩ := exists_integral_generator_bounded (L := L)
  obtain ⟨s₀, hs₀, h_ideal_non_member⟩ := exists_scaling_escape_finite_spectrum t ht W
  obtain ⟨s, hs0, hs1, h_log_sum_bound_2, hsize⟩ := exists_scaling_with_height_bound t W s₀ hs₀ h_ideal_non_member (Q * N)
    (Nat.pos_of_ne_zero (mul_ne_zero h_log_height_nonneg_2 valuation_bound_submodule_2)) hM1 h_mul_in_ideal θ hθ
  refine ⟨s, hs0, fun a => ?_, fun q hq w hw => ?_, ?_⟩
  · obtain ⟨z, hz⟩ := (FractionalIdeal.mem_one_iff _).mp (hs1 a)
    rw [← hz]
    exact z.isIntegral_coe
  · have h_lies_over : (Q : 𝓞 L) ∈ w.asIdeal := by
      rw [hQ, Nat.cast_prod]
      obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun q : Nat.Primes => ((q : ℕ) : 𝓞 L)) hq
      rw [hc]
      exact Ideal.mul_mem_right _ _ hw
    obtain ⟨a, ha⟩ := h_log_sum_bound_2 w ((h_mem_iff_3 w).mpr h_lies_over)
    refine ⟨a, ?_⟩
    obtain ⟨z, hz⟩ := (FractionalIdeal.mem_one_iff _).mp (hs1 a)
    rw [← hz, HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_eq_one_iff]
    intro hzw
    exact ha (by rw [← hz]; exact algebraMap_mem_fractional_ideal_iff.mpr hzw)
  · obtain ⟨b, hb⟩ := Function.ne_iff.mp ht
    have hH := logHeight_one_bound_via_infinite_places s hb (hs1 b)
    set T := ∑ a, logHeight ![(1 : L), t a] with ht_def
    have hT : T = ∑ a, logHeight₁ (t a) := by simp only [ht_def, logHeight_pair_eq_logHeight_one]
    have hnn : ∀ x : L, 0 ≤ logHeight₁ x := fun x => by
      rw [← logHeight_pair_eq_logHeight_one]
      exact logHeight_nonneg _
    have valuation_subring_integral_2 : 0 ≤ T := by
      rw [hT]
      exact Finset.sum_nonneg fun a _ => hnn _
    have product_valuation_bound_relation_valuation_construction : logHeight₁ (t b) ≤ T := by
      rw [hT]
      exact Finset.single_le_sum (fun a _ => hnn _) (Finset.mem_univ b)
    have log_bound_2 : Real.log N ≤ T := by
      rw [hT, hN, Nat.cast_prod, Real.log_prod (fun a _ => by exact_mod_cast hm0 a)]
      refine Finset.sum_le_sum fun a _ => ?_
      rw [logHeight₁_eq_log_mulHeight₁]
      exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero (hm0 a)) (h_house_bound_m a)
    set base_sieve_def_2 := ∑ q ∈ S, Real.log ((q : ℕ) : ℝ) with base_sieve_def
    have h_log_eq : Real.log Q = base_sieve_def_2 := by
      rw [hQ, Nat.cast_prod, Real.log_prod (fun q _ => by exact_mod_cast q.2.ne_zero)]
    have log_height_sum_nonneg : 0 ≤ base_sieve_def_2 :=
      Finset.sum_nonneg fun q _ => Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
    set D := |(discr L : ℝ)| with hD
    have hD1 : 1 ≤ D := by
      rw [hD, ← Int.cast_abs]
      exact_mod_cast Int.one_le_abs (discr_ne_zero L)
    have h_log_nonneg_17 : 0 ≤ Real.log D := Real.log_nonneg hD1
    set B₁ : ℝ := 2 ^ (n + 2) * D with hB₁
    have one_le_b1 : 1 ≤ B₁ := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hD1
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have h_sign_map : (1 : ℝ) ≤ ((Q * N : ℕ) : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (mul_ne_zero h_log_height_nonneg_2 valuation_bound_submodule_2)
    set Y : ℝ := n * ((Q * N : ℕ) : ℝ) * B₁ ^ n with hY
    have h_r_bound_le_qy : 1 ≤ Y := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hnR h_sign_map)
      (one_le_pow₀ one_le_b1)
    have hws : ∀ w : InfinitePlace L, log⁺ (w s) ≤ Real.log Y := fun w => by
      have h1 : w s ≤ Y := (hsize w).trans (by
        rw [hY]
        gcongr
        exact max_le one_le_b1 (ratio_bound w))
      calc log⁺ (w s) ≤ log⁺ Y := Real.posLog_le_posLog (by linarith [apply_nonneg w s]) h1
        _ = Real.log Y := Real.posLog_eq_log (by rw [abs_of_nonneg (by linarith)]; exact h_r_bound_le_qy)
    have gauss_theta_result : ∑ w : InfinitePlace L, (w.mult : ℝ) * log⁺ (w s) ≤ n * Real.log Y := by
      calc ∑ w : InfinitePlace L, (w.mult : ℝ) * log⁺ (w s)
          ≤ ∑ w : InfinitePlace L, (w.mult : ℝ) * Real.log Y :=
            Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hws w) (Nat.cast_nonneg _)
        _ = n * Real.log Y := by
            rw [← Finset.sum_mul, hn]
            congr 1
            exact_mod_cast InfinitePlace.sum_mult_eq
    have h_log_y_eq : Real.log Y =
        Real.log n + base_sieve_def_2 + Real.log N + n * ((n + 2) * Real.log 2 + Real.log D) := by
      rw [hY, hB₁, Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_mul (by positivity)
        (by positivity), Real.log_pow, Nat.cast_mul, Real.log_mul (by exact_mod_cast h_log_height_nonneg_2)
        (by exact_mod_cast valuation_bound_submodule_2), h_log_eq]
      push_cast
      ring
    have log_le_log_height : Real.log n ≤ n := (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    have h_log_two_nonneg : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    have h2n : (n : ℝ) * ((n + 2) * Real.log 2) ≤ n * (n + 2) := by
      have := mul_le_mul_of_nonneg_left h_log_two_nonneg (by positivity : (0 : ℝ) ≤ n * (n + 2))
      nlinarith
    have h_log_bound_27 : Real.log Y ≤ n + base_sieve_def_2 + T + n * (n + 2) + n * Real.log D := by
      rw [h_log_y_eq]
      nlinarith
    have hF : ((triple_square_bound d' : ℕ) : ℝ) = 3 * ((d' : ℝ) + 2) ^ 2 := by
      rw [triple_square_bound]
      push_cast
      ring
    rw [logHeight_pair_eq_logHeight_one, hF]
    exact height_combinatorial_inequality hnR (by exact_mod_cast hd.trans hd') valuation_subring_integral_2 log_height_sum_nonneg h_log_nonneg_17 h_log_bound_27 product_valuation_bound_relation_valuation_construction gauss_theta_result hH

theorem exists_computable_growth_main : exists_computable_growth_gaussian_theta_transformations_5 :=
  ⟨triple_square_bound, triple_square_bound_computable, triple_square_monotone_growth⟩

end bounded_height_framework.gaussian_theta_transformations
