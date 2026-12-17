import Proofs.algebraic_height_house_bound_3

noncomputable section
namespace bounded_height_framework.F
open NumberField Module bounded_height_framework.number_field_data

lemma embedding_bounded_by_house_algebraic_height_and_house_bound {F : Type} [Field F] [NumberField F] (φ : F →+* ℂ) (x : F) :
    ‖φ x‖ ≤ house x := by
  unfold house
  rw [← NumberField.canonicalEmbedding.apply_at]
  exact norm_le_pi_norm _ φ

lemma house_bounded_by_max_infinite_place {F : Type} [Field F] [NumberField F] (x : F) (X : ℝ) (hX : 0 ≤ X)
    (h : ∀ w : InfinitePlace F, w x ≤ X) : house x ≤ X := by
  unfold house
  refine (pi_norm_le_iff_of_nonneg hX).2 fun φ => ?_
  have := h (InfinitePlace.mk φ)
  rwa [InfinitePlace.apply, ← NumberField.canonicalEmbedding.apply_at] at this

lemma infinite_place_le_house_algebraic_height_and_house_bound {F : Type} [Field F] [NumberField F] (w : InfinitePlace F) (x : F) :
    w x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq]
  exact embedding_bounded_by_house_algebraic_height_and_house_bound _ x

lemma minkowski_bound_le_sqrt_discr_times_degree (F : Type) [Field F] [NumberField F] :
    mixedEmbedding.minkowskiBound F 1 ≤
      ((NNReal.sqrt ‖discr F‖₊ * 2 ^ finrank ℚ F : NNReal) : ENNReal) := by
  rw [mixedEmbedding.minkowskiBound, mixedEmbedding.volume_fundamentalDomain_fractionalIdealLatticeBasis,
    Units.val_one, FractionalIdeal.absNorm_one, Rat.cast_one, ENNReal.ofReal_one, one_mul,
    mixedEmbedding.finrank, mixedEmbedding.volume_fundamentalDomain_latticeBasis,
    ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_ofNat]
  gcongr
  calc _ ≤ (1 : ENNReal) * _ := by
        gcongr
        exact pow_le_one₀ (by positivity) (ENNReal.inv_le_one.2 one_le_two)
    _ = _ := one_mul _

lemma exists_integral_generator_with_bounded_house (F : Type) [Field F] [NumberField F] :
    ∃ θ : 𝓞 F, IntermediateField.adjoin ℚ {(θ : F)} = ⊤ ∧
      house (θ : F) ≤ Real.sqrt |(discr F : ℝ)| * 2 ^ finrank ℚ F + 2 := by
  set B : NNReal := NNReal.sqrt ‖discr F‖₊ * 2 ^ finrank ℚ F + 1 with hB
  have h_b_le_c_n : (B : ℝ) = Real.sqrt |(discr F : ℝ)| * 2 ^ finrank ℚ F + 1 := by
    simp only [hB, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_one, NNReal.coe_ofNat,
      Real.coe_sqrt, coe_nnnorm, Int.norm_eq_abs]
  have hB0 : (0 : ℝ) ≤ B := B.2
  have hlt : mixedEmbedding.minkowskiBound F 1 < (B : ENNReal) :=
    lt_of_le_of_lt (minkowski_bound_le_sqrt_discr_times_degree F) (ENNReal.coe_lt_coe.2 (lt_add_one _))
  obtain ⟨w₀⟩ : Nonempty (InfinitePlace F) := inferInstance
  suffices h : ∃ θ : 𝓞 F, IntermediateField.adjoin ℚ {(θ : F)} = ⊤ ∧
      ∀ w : InfinitePlace F, w (θ : F) ≤ (B : ℝ) + 1 by
    obtain ⟨θ, h1, h2⟩ := h
    refine ⟨θ, h1, ?_⟩
    have := house_bounded_by_max_infinite_place (θ : F) ((B : ℝ) + 1) (by linarith) h2
    rw [h_b_le_c_n] at this; linarith
  rcases InfinitePlace.isReal_or_isComplex w₀ with h | h
  · obtain ⟨θ, h1, h2⟩ := mixedEmbedding.exists_primitive_element_lt_of_isReal F h (B := B)
      (lt_of_lt_of_le hlt (le_mul_of_one_le_left' (ENNReal.one_le_coe_iff.2
        (mixedEmbedding.one_le_convexBodyLTFactor F))))
    refine ⟨θ, h1, fun w => ?_⟩
    have hm : max B 1 = B := max_eq_left (le_add_of_nonneg_left (by positivity))
    have := h2 w
    rw [hm] at this
    linarith
  · obtain ⟨θ, h1, h2⟩ := mixedEmbedding.exists_primitive_element_lt_of_isComplex F h (B := B)
      (lt_of_lt_of_le hlt (le_mul_of_one_le_left' (ENNReal.one_le_coe_iff.2
        (mixedEmbedding.one_le_convexBodyLT'Factor F))))
    refine ⟨θ, h1, fun w => (h2 w).le.trans ?_⟩
    calc Real.sqrt (1 + (B : ℝ) ^ 2) ≤ Real.sqrt (((B : ℝ) + 1) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith)
      _ = (B : ℝ) + 1 := Real.sqrt_sq (by linarith)

lemma adjoin_eq_top_implies_power_basis {F : Type} [Field F] [NumberField F] (θ : F) (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) :
    ∃ pb : PowerBasis ℚ F, pb.gen = θ := by
  refine ⟨(IntermediateField.adjoin.powerBasis (Algebra.IsIntegral.isIntegral (R := ℚ) θ)).map
    ((IntermediateField.equivOfEq hθ).trans IntermediateField.topEquiv), ?_⟩
  simp

lemma discr_of_integral_power_basis_is_integer {F : Type} [Field F] [NumberField F] (pb : PowerBasis ℚ F) (hint : IsIntegral ℤ pb.gen) :
    ∃ n : ℤ, (n : ℚ) = Algebra.discr ℚ pb.basis := by
  have : IsIntegral ℤ (Algebra.discr ℚ pb.basis) :=
    Algebra.discr_isIntegral ℚ (fun i => by rw [PowerBasis.coe_basis]; exact hint.pow _)
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.1 this
  exact ⟨n, by simpa using hn⟩

lemma discr_bound_by_house {F : Type} [Field F] [NumberField F] (pb : PowerBasis ℚ F) (n : ℤ)
    (hn : (n : ℚ) = Algebra.discr ℚ pb.basis) (H : ℝ) (hH : 1 ≤ H) (hh : house pb.gen ≤ H) :
    |(n : ℝ)| ≤ (2 * H) ^ (2 * (pb.dim * pb.dim)) := by
  have hcard : Fintype.card (Fin pb.dim) = Fintype.card (F →ₐ[ℚ] ℂ) := by
    rw [Fintype.card_fin, AlgHom.card, pb.finrank]
  let e : Fin pb.dim ≃ (F →ₐ[ℚ] ℂ) := Fintype.equivOfCardEq hcard
  have h := Algebra.discr_powerBasis_eq_prod ℚ ℂ pb e
  rw [← hn] at h
  rw [map_intCast] at h
  have hn' : ‖(n : ℂ)‖ = |(n : ℝ)| := by simp
  have hb : ∀ i j : Fin pb.dim, ‖(e j) pb.gen - (e i) pb.gen‖ ≤ 2 * H := by
    intro i j
    have h1 : ‖(e j) pb.gen‖ ≤ H := (embedding_bounded_by_house_algebraic_height_and_house_bound (e j).toRingHom pb.gen).trans hh
    have h2 : ‖(e i) pb.gen‖ ≤ H := (embedding_bounded_by_house_algebraic_height_and_house_bound (e i).toRingHom pb.gen).trans hh
    calc _ ≤ ‖(e j) pb.gen‖ + ‖(e i) pb.gen‖ := norm_sub_le _ _
      _ ≤ 2 * H := by linarith
  have hC : (1 : ℝ) ≤ (2 * H) ^ 2 := one_le_pow₀ (by linarith)
  have key : ∀ (s : Finset (Fin pb.dim)) (f : Fin pb.dim → ℝ) (C : ℝ), (∀ j ∈ s, 0 ≤ f j) →
      (∀ j ∈ s, f j ≤ C) → ∏ j ∈ s, f j ≤ C ^ s.card := by
    intro s f C h0 h1
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod₀ h0 h1
  rw [← hn', h, norm_prod]
  calc _ ≤ (((2 * H) ^ 2) ^ pb.dim) ^ (Finset.univ : Finset (Fin pb.dim)).card := by
        refine key _ _ _ (fun _ _ => norm_nonneg _) fun i _ => ?_
        rw [norm_prod]
        refine (key _ _ ((2 * H) ^ 2) (fun _ _ => norm_nonneg _) fun j _ => ?_).trans ?_
        · rw [norm_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) (hb i j) 2
        · exact pow_le_pow_right₀ hC ((Finset.card_le_univ _).trans (by simp))
    _ = (2 * H) ^ (2 * (pb.dim * pb.dim)) := by
        rw [Finset.card_univ, Fintype.card_fin, ← pow_mul, ← pow_mul]

lemma house_sum_le_sum_house_algebraic_height_and_house_bound {F : Type} [Field F] [NumberField F] {ι : Type} (s : Finset ι) (f : ι → F) :
    house (∑ i ∈ s, f i) ≤ ∑ i ∈ s, house (f i) := by
  unfold house
  rw [map_sum]
  exact norm_sum_le _ _

lemma house_mul_pow_bound {F : Type} [Field F] [NumberField F] (m : ℤ) (y : F) (k : ℕ) :
    house ((m : F) * y ^ k) ≤ |(m : ℝ)| * max 1 (house y) ^ k := by
  calc house ((m : F) * y ^ k) ≤ house (m : F) * house (y ^ k) := house_mul_le _ _
    _ ≤ |(m : ℝ)| * max 1 (house y) ^ k := by
        rw [house_intCast, Int.cast_abs]
        exact mul_le_mul_of_nonneg_left ((house_pow y k).le.trans
          (pow_le_pow_left₀ (house_nonneg y) (le_max_right _ _) k)) (abs_nonneg _)

lemma ideal_norm_le_house_pow_degree {F : Type} [Field F] [NumberField F] (c : 𝓞 F) :
    ((Ideal.absNorm (Ideal.span {c}) : ℕ) : ℝ) ≤ max 1 (house (c : F)) ^ finrank ℚ F := by
  rw [Ideal.absNorm_span_singleton, Nat.cast_natAbs, Int.cast_abs]
  have h1 : (((Algebra.norm ℤ c : ℤ) : ℚ)) = Algebra.norm ℚ (c : F) := by
    exact Algebra.coe_norm_int c
  have h2 := InfinitePlace.prod_eq_abs_norm (c : F)
  have h3 : |((Algebra.norm ℤ c : ℤ) : ℝ)| = ∏ w : InfinitePlace F, w (c : F) ^ w.mult := by
    rw [h2, ← h1, Rat.cast_abs, Rat.cast_intCast]
  rw [h3, ← InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod₀ (fun _ _ => by positivity) fun w _ =>
    pow_le_pow_left₀ (by positivity) ((infinite_place_le_house_algebraic_height_and_house_bound w _).trans (le_max_right _ _)) _

lemma exists_representative_with_bounded_house_mod_ideal {F : Type} [Field F] [NumberField F] (θ : 𝓞 F) (pb : PowerBasis ℚ F)
    (hpb : pb.gen = θ) (n : ℤ) (hn : (n : ℚ) = Algebra.discr ℚ pb.basis) (x : 𝓞 F) (ν : ℤ)
    (hν : 0 < ν) :
    ∃ s w : 𝓞 F, (n : 𝓞 F) * x = s + (ν : 𝓞 F) * w ∧
      house (s : F) ≤ finrank ℚ F * ((ν : ℝ) * max 1 (house (θ : F)) ^ finrank ℚ F) := by
  have theta_is_integral_2 : IsIntegral ℤ (θ : F) := θ.isIntegral_coe
  have hmem := Algebra.discr_mul_isIntegral_mem_adjoin ℚ (R := ℤ) (B := pb) (hpb ▸ theta_is_integral_2)
    x.isIntegral_coe
  rw [hpb, Algebra.adjoin_singleton_eq_range_aeval] at hmem
  obtain ⟨p, hp⟩ := (AlgHom.mem_range _).1 hmem
  have h_nat_degree_bound_2 : (minpoly ℤ (θ : F)).Monic := minpoly.monic theta_is_integral_2
  set q := p %ₘ minpoly ℤ (θ : F) with hq
  have integral_valued_implies_bounded_denominator : Polynomial.aeval (θ : F) q = Polynomial.aeval (θ : F) p :=
    Polynomial.aeval_modByMonic_eq_self_of_root (minpoly.aeval ℤ _)
  have total_coeff_degree : q.natDegree < finrank ℚ F := by
    refine (Polynomial.natDegree_modByMonic_lt p h_nat_degree_bound_2 (minpoly.ne_one ℤ _)).trans_le ?_
    have h1 := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ theta_is_integral_2
    have h2 : (minpoly ℚ (θ : F)).natDegree = (minpoly ℤ (θ : F)).natDegree := by
      rw [h1, h_nat_degree_bound_2.natDegree_map]
    rw [← h2]
    exact minpoly.natDegree_le _
  have norm_inv_two_rat_le_one : ((Polynomial.aeval θ q : 𝓞 F) : F) = (((n : 𝓞 F) * x : 𝓞 F) : F) := by
    have h4 : ((Polynomial.aeval θ q : 𝓞 F) : F) = Polynomial.aeval (θ : F) q :=
      (Polynomial.aeval_algebraMap_apply F θ q).symm
    rw [h4, integral_valued_implies_bounded_denominator, hp, Algebra.smul_def, ← hn, map_intCast]
    push_cast
    rfl
  have hq3 : Polynomial.aeval θ q = (n : 𝓞 F) * x := by
    exact RingOfIntegers.ext norm_inv_two_rat_le_one
  refine ⟨∑ i ∈ Finset.range (finrank ℚ F), ((q.coeff i % ν : ℤ) : 𝓞 F) * θ ^ i,
    ∑ i ∈ Finset.range (finrank ℚ F), ((q.coeff i / ν : ℤ) : 𝓞 F) * θ ^ i, ?_, ?_⟩
  · rw [← hq3, Polynomial.aeval_eq_sum_range' total_coeff_degree, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [zsmul_eq_mul]
    have log_height_division_bound : q.coeff i % ν + ν * (q.coeff i / ν) = q.coeff i := by
      linarith [Int.mul_ediv_add_emod (q.coeff i) ν]
    conv_lhs => rw [← log_height_division_bound]
    push_cast
    ring
  · have hs : (((∑ i ∈ Finset.range (finrank ℚ F), ((q.coeff i % ν : ℤ) : 𝓞 F) * θ ^ i : 𝓞 F)) : F) =
        ∑ i ∈ Finset.range (finrank ℚ F), ((q.coeff i % ν : ℤ) : F) * (θ : F) ^ i := by
      push_cast
      rfl
    rw [hs]
    refine (house_sum_le_sum_house_algebraic_height_and_house_bound _ _).trans ?_
    have h_log_height_bound_5 : (1 : ℝ) ≤ max 1 (house (θ : F)) := le_max_left _ _
    calc _ ≤ ∑ _i ∈ Finset.range (finrank ℚ F), (ν : ℝ) * max 1 (house (θ : F)) ^ finrank ℚ F := by
          refine Finset.sum_le_sum fun i hi => (house_mul_pow_bound _ _ _).trans ?_
          have h0 : 0 ≤ q.coeff i % ν := Int.emod_nonneg _ hν.ne'
          have h1 : q.coeff i % ν < ν := Int.emod_lt_of_pos _ hν
          have h5 : |((q.coeff i % ν : ℤ) : ℝ)| ≤ ν := by
            rw [abs_of_nonneg (by exact_mod_cast h0)]
            exact_mod_cast h1.le
          exact mul_le_mul h5 (pow_le_pow_right₀ h_log_height_bound_5 (Finset.mem_range.1 hi).le)
            (pow_nonneg (zero_le_one.trans h_log_height_bound_5) _) (by exact_mod_cast hν.le)
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

theorem bezout_identity_for_norm_derivative : bezout_coefficient_bound_algebraic_height_and_house_bound := by
  intro F _ _ a c hc
  obtain ⟨θ, hθ, integral_generator⟩ := exists_integral_generator_with_bounded_house F
  obtain ⟨pb, hpb⟩ := adjoin_eq_top_implies_power_basis (θ : F) hθ
  obtain ⟨n, hn⟩ := discr_of_integral_power_basis_is_integer pb (hpb ▸ θ.isIntegral_coe)
  have hdim : pb.dim = finrank ℚ F := pb.finrank.symm
  obtain ⟨bounded_degree_property_transcendence_main_conjectures, h_max_bound⟩ : ∃ H : ℝ, H = max 1 (house (θ : F)) := ⟨_, rfl⟩
  have h_one_le_parabolic : (1 : ℝ) ≤ bounded_degree_property_transcendence_main_conjectures := h_max_bound ▸ le_max_left _ _
  have hnle := discr_bound_by_house pb n hn bounded_degree_property_transcendence_main_conjectures h_one_le_parabolic (hpb ▸ h_max_bound ▸ le_max_right _ _)
  rw [hdim] at hnle
  have quadratic_form_real_part_nonnegativity : n ≠ 0 := by
    intro h0
    apply Algebra.discr_not_zero_of_basis ℚ pb.basis
    rw [← hn, h0, Int.cast_zero]
  have hI : Ideal.span {a, c} ≠ ⊥ := by
    intro h
    apply hc
    have : c ∈ Ideal.span {a, c} := Ideal.subset_span (by simp)
    rw [h, Ideal.mem_bot] at this
    exact this
  have valuation_bound_submodule_2 : Ideal.absNorm (Ideal.span {a, c}) ≠ 0 := by
    rwa [Ne, Ideal.absNorm_eq_zero_iff]
  have h_nonneg_6 : Ideal.absNorm (Ideal.span {c}) ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]
    exact hc
  obtain ⟨s₀, t₀, hst⟩ := Ideal.mem_span_pair.1 (Ideal.absNorm_mem (Ideal.span {a, c}))
  obtain ⟨g, hg⟩ := Ideal.mem_span_singleton'.1 (Ideal.absNorm_mem (Ideal.span {c}))
  obtain ⟨s, w, theta_series_eq, hs⟩ := exists_representative_with_bounded_house_mod_ideal θ pb hpb n hn s₀ (Ideal.absNorm (Ideal.span {c}) : ℤ)
    (by exact_mod_cast Nat.pos_of_ne_zero h_nonneg_6)
  rw [← h_max_bound] at hs
  push_cast at theta_series_eq hs
  have hD1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    have h := NumberField.discr_ne_zero F
    exact_mod_cast Int.one_le_abs h
  have h_log_nonneg_9 : 0 ≤ Real.log |(discr F : ℝ)| := Real.log_nonneg hD1
  have hL : discr_log_bound_height_bound_monomial_system F = 1 + Real.log |(discr F : ℝ)| := rfl
  have complexification_tensor_lift : 1 ≤ discr_log_bound_height_bound_monomial_system F := by rw [hL]; linarith
  have term_hamsxh : 1 ≤ Real.sqrt |(discr F : ℝ)| := Real.one_le_sqrt.2 hD1
  have moller_character_formula : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have h_derivation_kernel : (1 : ℝ) ≤ 2 ^ finrank ℚ F := one_le_pow₀ (by norm_num)
  have h_parabolic_bound : bounded_degree_property_transcendence_main_conjectures ≤ 2 ^ (finrank ℚ F + 2) * Real.sqrt |(discr F : ℝ)| := by
    rw [h_max_bound, pow_add]
    apply max_le
    · nlinarith
    · nlinarith
  have h_log_two_nonneg : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have h_log_bound_31 : Real.log bounded_degree_property_transcendence_main_conjectures ≤ (finrank ℚ F + 3) * discr_log_bound_height_bound_monomial_system F := by
    have e1 : Real.log (2 ^ (finrank ℚ F + 2) * Real.sqrt |(discr F : ℝ)|) =
        ((finrank ℚ F : ℝ) + 2) * Real.log 2 + Real.log |(discr F : ℝ)| / 2 := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_sqrt (abs_nonneg _)]
      push_cast
      ring
    have e2 := Real.log_le_log (by linarith) h_parabolic_bound
    rw [e1] at e2
    have eval_rename_sum_inr_eq_aeval_map := mul_le_mul_of_nonneg_left h_log_two_nonneg (by positivity : (0 : ℝ) ≤ (finrank ℚ F : ℝ) + 2)
    have bounded_rational_projection_with_lifting_main_implication_chains := mul_nonneg moller_character_formula h_log_nonneg_9
    rw [hL]
    nlinarith
  have heB : (base_degree_bound_algebraic_height_and_house_bound (finrank ℚ F) : ℝ) = 100 * ((finrank ℚ F : ℝ) + 1) ^ 3 := by
    unfold base_degree_bound_algebraic_height_and_house_bound
    push_cast
    ring
  refine ⟨s, (n : 𝓞 F) * t₀ + g * w * a, n * (Ideal.absNorm (Ideal.span {a, c}) : ℤ), ?_, ?_, ?_, ?_⟩
  · exact mul_ne_zero quadratic_form_real_part_nonnegativity (by exact_mod_cast valuation_bound_submodule_2)
  · push_cast
    linear_combination (n : 𝓞 F) * hst - a * theta_series_eq + w * a * hg
  · have hnpos : 0 < |(n : ℝ)| := abs_pos.2 (by exact_mod_cast quadratic_form_real_part_nonnegativity)
    have h_pos_n : (0 : ℝ) < (Ideal.absNorm (Ideal.span {a, c}) : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero valuation_bound_submodule_2
    push_cast
    rw [abs_mul, Real.log_mul hnpos.ne' (by positivity), Nat.abs_cast, heB]
    have log_le_log_height : Real.log |(n : ℝ)| ≤
        (2 * ((finrank ℚ F : ℝ) * (finrank ℚ F : ℝ))) * (Real.log 2 + Real.log bounded_degree_property_transcendence_main_conjectures) := by
      have := Real.log_le_log hnpos hnle
      rw [Real.log_pow, Real.log_mul (by norm_num) (by positivity)] at this
      push_cast at this
      exact this
    have hA : (0 : ℝ) ≤ 2 * ((finrank ℚ F : ℝ) * (finrank ℚ F : ℝ)) := by positivity
    have f1 := mul_le_mul_of_nonneg_left (add_le_add h_log_two_nonneg h_log_bound_31) hA
    have f2 := mul_le_mul_of_nonneg_left complexification_tensor_lift hA
    have coefficients_realizable_as_mvpolynomials : 2 * ((finrank ℚ F : ℝ) * (finrank ℚ F : ℝ)) * ((finrank ℚ F : ℝ) + 4) ≤
        100 * ((finrank ℚ F : ℝ) + 1) ^ 3 := by
      nlinarith [mul_nonneg (mul_nonneg moller_character_formula moller_character_formula) moller_character_formula, mul_nonneg moller_character_formula moller_character_formula]
    have parametric_hypotheses_imply_cardinality_bound := mul_le_mul_of_nonneg_right coefficients_realizable_as_mvpolynomials (by linarith : (0 : ℝ) ≤ discr_log_bound_height_bound_monomial_system F)
    nlinarith
  · have moller_column_decomposition : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
    have h_one_le_nu : (1 : ℝ) ≤ (Ideal.absNorm (Ideal.span {c}) : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.2   h_nonneg_6
    have one_le_pow_3 : 1 ≤ bounded_degree_property_transcendence_main_conjectures ^ finrank ℚ F := one_le_pow₀ h_one_le_parabolic
    have hX1 : 1 ≤ (finrank ℚ F : ℝ) * ((Ideal.absNorm (Ideal.span {c}) : ℝ) * bounded_degree_property_transcendence_main_conjectures ^ finrank ℚ F) := by
      have := one_le_mul_of_one_le_of_one_le    h_one_le_nu one_le_pow_3
      exact one_le_mul_of_one_le_of_one_le moller_column_decomposition this
    have h_digit_map := ideal_norm_le_house_pow_degree                     c
    have h_log_abs_norm_le : Real.log (Ideal.absNorm (Ideal.span {c}) : ℝ) ≤
        finrank ℚ F * Real.log (max 1 (house    (c : F))) := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by linarith) h_digit_map
    have log_le_id := Real.log_le_sub_one_of_pos  (by linarith : (0 : ℝ) < finrank ℚ F)
    have g1 := mul_le_mul_of_nonneg_left h_log_bound_31 moller_character_formula
    have g2 := mul_le_mul_of_nonneg_left complexification_tensor_lift moller_character_formula
    have coefficients_realizable_as_mvpolynomials : (finrank ℚ F : ℝ) * ((finrank ℚ F : ℝ) + 4) ≤ 100 * ((finrank ℚ F : ℝ) + 1) ^ 3 := by
      nlinarith [mul_nonneg (mul_nonneg moller_character_formula moller_character_formula) moller_character_formula, mul_nonneg moller_character_formula moller_character_formula]
    have eta2_over_eta3_cubed := mul_le_mul_of_nonneg_right coefficients_realizable_as_mvpolynomials (by linarith : (0 : ℝ) ≤ discr_log_bound_height_bound_monomial_system F)
    unfold log_house
    rw [heB]
    calc Real.log (max 1 (house (s : F)))
        ≤ Real.log ((finrank ℚ F : ℝ) * ((Ideal.absNorm (Ideal.span {c}) : ℝ) * bounded_degree_property_transcendence_main_conjectures ^ finrank ℚ F)) :=
          Real.log_le_log (by positivity) (max_le hX1 hs)
      _ = Real.log (finrank ℚ F : ℝ) + Real.log (Ideal.absNorm (Ideal.span {c}) : ℝ) +
            finrank ℚ F * Real.log bounded_degree_property_transcendence_main_conjectures := by
          rw [Real.log_mul (by positivity) (by  positivity), Real.log_mul (by positivity) (by positivity),
            Real.log_pow]
          ring
      _ ≤ _ := by nlinarith

end bounded_height_framework.F
