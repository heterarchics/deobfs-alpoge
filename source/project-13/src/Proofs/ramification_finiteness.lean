import Proofs.ramification_valuation_bounds

noncomputable section
namespace bounded_height_framework.field_jacobian_criterion_main
open NumberField Module

namespace subchain_six_dependencies

theorem finsum_decomposition_by_finite_support {A B : Type} (below : B → A) (t : A → Finset B)
    (ht : ∀ a W, W ∈ t a ↔ below W = a)
    (g : B → ℝ) (hg : (Function.support g).Finite) :
    ∃ S : Finset A, (∀ a ∉ S, ∑ W ∈ t a, g W = 0) ∧ ∑ a ∈ S, ∑ W ∈ t a, g W = ∑ᶠ W, g W := by
  classical
  refine ⟨hg.toFinset.image below, fun a ha => Finset.sum_eq_zero fun W hW => ?_, ?_⟩
  · by_contra kernel_nonzero
    exact ha (Finset.mem_image.2 ⟨W, hg.mem_toFinset.2 kernel_nonzero, (ht a W).1 hW⟩)
  · rw [finsum_eq_sum_of_support_subset g (s := hg.toFinset) (by simp),
      ← Finset.sum_fiberwise_of_maps_to (fun W hW => Finset.mem_image_of_mem below hW)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_filter_of_ne (p := (· ∈ hg.toFinset)) fun W _ kernel_nonzero => hg.mem_toFinset.2 kernel_nonzero]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext W
    simp [ht, and_comm]

theorem log_place_finite_support_height_place_bounds_2 {L : Type} [Field L] [NumberField L] {M : L} (hM : M ≠ 0) :
    (Function.support fun W : FinitePlace L => Real.log (W M)).Finite := by
  refine (FinitePlace.hasFiniteMulSupport hM).subset fun W hW => ?_
  intro h
  exact hW (by simp only [h, Real.log_one])

end subchain_six_dependencies

open subchain_six_dependencies in
theorem reexport_finite_partition_sum : subchain_six_dependencies := by
  intro h_prime_ideal hLP _ k L σ ι _ _ _ _ _ _ _ x V M β β' G hM hβ hC hG
  classical
  obtain ⟨⟨below, m, hm, last_component⟩, hinf⟩ := h_prime_ideal k L (algebraMap k L)
  choose t ht total_coeff_degree using last_component
  have finrank_pos_4 : (0 : ℝ) < finrank ℚ k := Nat.cast_pos.2 Module.finrank_pos
  have h_diff_det_2 : (0 : ℝ) < finrank ℚ L := Nat.cast_pos.2 Module.finrank_pos
  have nonvanishing_log_representation := log_place_finite_support_height_place_bounds_2 hM
  obtain ⟨S, hS0, h_finite_support⟩ := finsum_decomposition_by_finite_support below t ht (fun W => β W + Real.log (W M))
      ((hβ.union nonvanishing_log_representation).subset
    (Function.support_add _ _))
  refine ⟨S, fun w => finrank ℚ k / finrank ℚ L * ∑ W ∈ t w, (β W + Real.log (W M)),
    fun w => finrank ℚ k / (finrank ℚ L * w.mult) * ∑ W : InfinitePlace L,
      if W.comap (algebraMap k L) = w then (W.mult : ℝ) * (β' W + Real.log (W M)) else 0,
    fun w hw => by simp only [hS0 w hw, mul_zero], ?_, fun C valuation_compat_2 =>
                     ⟨fun w h_det_bound => ?_, fun w hw => ?_⟩⟩
  · have h_sieve_weight : ∀ w : InfinitePlace k, (w.mult : ℝ) * (finrank ℚ k / (finrank ℚ L * w.mult)) =
        finrank ℚ k / finrank ℚ L := fun w => by
      field_simp [(Nat.cast_pos.2 w.mult_pos : (0 : ℝ) < w.mult).ne']
    have infinite_place_sum : ∑ w : InfinitePlace k, (w.mult : ℝ) * (finrank ℚ k / (finrank ℚ L * w.mult) *
        ∑ W : InfinitePlace L, if W.comap (algebraMap k L) =
            w then (W.mult : ℝ) * (β' W + Real.log (W M)) else 0) =
        finrank ℚ k / finrank ℚ L * ∑ W : InfinitePlace L,
            (W.mult : ℝ) * (β' W + Real.log (W M)) := by
      simp_rw [← mul_assoc, h_sieve_weight, ← Finset.mul_sum]
      rw [Finset.sum_comm]
      simp [Finset.sum_ite_eq]
    have hsplit : ∑ W : InfinitePlace L, (W.mult : ℝ) * (β' W + Real.log (W M)) =
        ∑ W : InfinitePlace L, (W.mult : ℝ) * β' W + ∑ W : InfinitePlace L,
            (W.mult : ℝ) * Real.log (W M) := by
      simp only [mul_add, Finset.sum_add_distrib]
    have h0 := hLP L M hM
    rw [infinite_place_sum, ← Finset.mul_sum, h_finite_support, finsum_add_distrib hβ nonvanishing_log_representation, hsplit]
    calc (finrank ℚ k : ℝ) * G = finrank ℚ k / finrank ℚ L * (finrank ℚ L * G) := by field_simp
      _ ≤ finrank ℚ k / finrank ℚ L * (∑ᶠ W, β W + ∑ W : InfinitePlace L, (W.mult : ℝ) * β' W) :=
        mul_le_mul_of_nonneg_left hG (by positivity)
      _ = _ := by linear_combination (-((finrank ℚ k : ℝ) / finrank ℚ L)) * h0
  · have hwc : 0 < w C.det := FinitePlace.pos_iff.2 valuation_compat_2
    have hloc : ∀ W ∈ t w, β W + Real.log (W M) ≤ -((m W : ℝ) * Real.log (w C.det)) := by
      intro W hW
      have hbw := (ht w W).1 hW
      have hU : is_upper_bound_valuation (algebraMap k L) W w := ⟨m W, (hm W).1, fun z => hbw ▸ (hm W).2 z⟩
      have h1 := (hC C valuation_compat_2).1 w W hU h_det_bound
      rw [map_mul, (hm W).2, hbw, Real.log_mul (pow_pos hwc _).ne' (FinitePlace.pos_iff.2 hM).ne',
        Real.log_pow] at h1
      linarith
    have hsum : ∑ W ∈ t w, (β W + Real.log (W M)) ≤
        -((∑ W ∈ t w, (m W : ℝ)) * Real.log (w C.det)) := by
      rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum hloc
    have hd : (finrank ℚ k : ℝ) * ∑ W ∈ t w, (m W : ℝ) = finrank ℚ L := by exact_mod_cast total_coeff_degree w
    calc _ ≤ (finrank ℚ k : ℝ) / finrank ℚ L * -((∑ W ∈ t w, (m W : ℝ)) * Real.log (w C.det)) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = _ := by
          rw [div_mul_eq_mul_div, mul_neg, ← mul_assoc, hd, neg_div, mul_div_cancel_left₀ _ h_diff_det_2.ne']
  · have hwc : 0 < w C.det := InfinitePlace.pos_iff.2 valuation_compat_2
    have hloc : ∀ W : InfinitePlace L, (if W.comap (algebraMap k L) =
        w then (W.mult : ℝ) * (β' W + Real.log (W M))
        else 0) ≤ -Real.log (w C.det) * (if W.comap (algebraMap k L) =
            w then (W.mult : ℝ) else 0) := by
      intro W
      split_ifs with hW
      · have hap : ∀ z, W (algebraMap k L z) = w z := fun z => by
          rw [← InfinitePlace.comap_apply, hW]
        have h1 := (hC C valuation_compat_2).2 W fun a l => by rw [hap]; exact hw a l
        rw [map_mul, hap, Real.log_mul hwc.ne' (InfinitePlace.pos_iff.2 hM).ne'] at h1
        have h_w_nonneg : (0 : ℝ) < W.mult := Nat.cast_pos.2 W.mult_pos
        nlinarith
      · simp
    have hd : (finrank ℚ k : ℝ) * ∑ W : InfinitePlace L,
        (if W.comap (algebraMap k L) = w then (W.mult : ℝ) else 0) = finrank ℚ L * w.mult := by
      simpa [Finset.sum_ite_eq'] using hinf fun w' => if w' = w then (1 : ℝ) else 0
    have hw0 : (0 : ℝ) < finrank ℚ L * w.mult := mul_pos h_diff_det_2 (Nat.cast_pos.2 w.mult_pos)
    calc _ ≤ (finrank ℚ k : ℝ) / (finrank ℚ L * w.mult) * ∑ W : InfinitePlace L,
          -Real.log (w C.det) * (if W.comap (algebraMap k L) = w then (W.mult : ℝ) else 0) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun W _ => hloc W) (by positivity)
      _ = _ := by
          rw [← Finset.mul_sum, div_mul_eq_mul_div, mul_left_comm, hd,
              mul_div_cancel_right₀ _ hw0.ne']

end bounded_height_framework.field_jacobian_criterion_main

end

noncomputable section
namespace bounded_height_framework.field_jacobian_criterion_main
open NumberField Module IsDedekindDomain bounded_height_framework.algebraic_number_theory_minkowski

namespace ramification_finiteness

theorem finite_place_lt_one_iff_positive_order {K : Type} [Field K] [NumberField K] (w : FinitePlace K) {x : K}
    (hx : x ≠ 0) :
    w x < 1 ↔ 0 < order w x := by
  have boolean_component_weight : w.maximalIdeal.valuation K x ≠ 0 := by simpa using hx
  have hw : w x = WithZeroMulInt.toNNReal (HeightOneSpectrum.absNorm_ne_zero w.maximalIdeal)
      (w.maximalIdeal.valuation K x) := by
    rw [← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding, HeightOneSpectrum.adicAbv_def]
  have hmono := WithZeroMulInt.toNNReal_strictMono
      (HeightOneSpectrum.one_lt_absNorm_nnreal w.maximalIdeal)
  rw [hw, order, Left.neg_pos_iff, WithZero.log_lt_iff_lt_exp boolean_component_weight, WithZero.exp_zero,
      ← NNReal.coe_one,
    NNReal.coe_lt_coe, ← map_one (WithZeroMulInt.toNNReal
        (HeightOneSpectrum.absNorm_ne_zero w.maximalIdeal)),
    hmono.lt_iff_lt]

theorem lam_ge_1 {k F : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F]
    {e : FinitePlace F → ℤ} (he : place_order_realization_field_jacobian_criterion_main_3 k e) (P : FinitePlace F) : 1 ≤ e P := by
  obtain ⟨w, π, ⟨m, hm, hP⟩, hπ, hPe⟩ := he P
  have pi_ne_zero_2 : π ≠ 0 := by
    rintro rfl
    simp [order] at hπ
  have hw : w π < 1 := (finite_place_lt_one_iff_positive_order w pi_ne_zero_2).2 (by rw [hπ]; exact one_pos)
  have hlt : P (algebraMap k F π) < 1 := by
    rw [hP]
    exact pow_lt_one₀ (apply_nonneg w π) hw hm.ne'
  have h := (finite_place_lt_one_iff_positive_order P ((map_ne_zero _).2 pi_ne_zero_2)).1 hlt
  rw [hPe] at h
  exact h

theorem abs_norm_ge_two_ramification_finiteness {F : Type} [Field F] [NumberField F] (P : FinitePlace F) :
    (2 : ℝ) ≤ Ideal.absNorm P.maximalIdeal.asIdeal := by
  exact_mod_cast HeightOneSpectrum.one_lt_absNorm P.maximalIdeal

theorem finite_places_with_large_ramification (hR : ramification_log_bound) {k F : Type} [Field k] [NumberField k] [Field F]
    [NumberField F]
    [Algebra k F] {e : FinitePlace F → ℤ} (he : place_order_realization_field_jacobian_criterion_main_3 k e) : {P | 2 ≤ e P}.Finite := by
  by_contra hT
  have nonvanishing_log_representation : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨s, hs, hcard⟩ := Set.Infinite.exists_subset_card_eq hT
    (⌈(finrank ℚ F * normalized_log_discriminant_algebraic_number_theory_minkowski F) / Real.log 2⌉₊ + 1)
  have hsum := hR k F s e (fun P _ => he P)
  have log_height_bound : ∀ P ∈ s, Real.log 2 ≤ ((e P : ℝ) - 1) * Real.log
      (Ideal.absNorm P.maximalIdeal.asIdeal) := by
    intro P hP
    have h2 : (2 : ℝ) ≤ e P := by exact_mod_cast (hs hP : 2 ≤ e P)
    have hN := Real.log_le_log two_pos (abs_norm_ge_two_ramification_finiteness P)
    nlinarith
  have hle := Finset.card_nsmul_le_sum s _ _ log_height_bound
  rw [hcard, nsmul_eq_mul] at hle
  have hc := Nat.le_ceil ((finrank ℚ F * normalized_log_discriminant_algebraic_number_theory_minkowski F) / Real.log 2)
  rw [div_le_iff₀ nonvanishing_log_representation] at hc
  push_cast at hle
  nlinarith

end ramification_finiteness

open ramification_finiteness in
theorem reexport_ramification_finiteness : ramification_finiteness := by
  intro hR k F _ _ _ _ _ d x₀ e hx0 hx1 he
  have hfin : ∀ z : F, z ≠ 0 → {P : FinitePlace F | P z ≠ 1}.Finite :=
    fun z hz => FinitePlace.hasFiniteMulSupport hz
  have hd : (d.factorial : F) ≠ 0 := Nat.cast_ne_zero.2 d.factorial_ne_zero
  have h1 : (1 - x₀ : F) ≠ 0 := sub_ne_zero.2 (Ne.symm hx1)
  refine ((((hfin _ hd).union (hfin _ hx0)).union (hfin _ h1)).union
      (finite_places_with_large_ramification hR he)).subset ?_
  intro P hP
  simp only [Function.mem_support, local_height_contribution_field_jacobian_criterion_main_3] at hP
  simp only [Set.mem_union, Set.mem_ofPred_eq]
  split_ifs at hP with moller_column_decomposition hc
  · right
    have kernel_nonzero : (e P : ℝ) ≠ 1 := by
      intro h
      apply hP
      rw [h]
      ring
    have base_change_bound := lam_ge_1 he P
    have : e P ≠ 1 := fun h => kernel_nonzero (by exact_mod_cast h)
    omega
  · left
    by_cases hx : P x₀ = 1
    · exact Or.inr (fun h => hc ⟨hx, h⟩)
    · exact Or.inl (Or.inr hx)
  · left; left; left
    exact moller_column_decomposition

end bounded_height_framework.field_jacobian_criterion_main

end

noncomputable section
namespace bounded_height_framework.field_jacobian_criterion_main
open NumberField Module bounded_height_framework.One

namespace place_bound_linear_eval

private lemma evaluation_linear_combination_place_bound_linear_eval {k : Type} [Field k] [NumberField k] {d s : ℕ} (t : Fin d → k)
    (c : Fin s → k)
    (v : Matrix (Fin s) (Fin d) k) (f : MvPolynomial (Fin d) ℚ) :
    partial_derivative_log_ratio t (fun l => ∑ b, c b * v b l) f = ∑ b, c b * partial_derivative_log_ratio t (v b) f := by
  simp only [partial_derivative_log_ratio, Finset.mul_sum, Finset.sum_div]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun l _ => by ring

private lemma place_bound_on_transformed_matrix_entry {k F L ι : Type} [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F] [Field L]
    [NumberField L] [Algebra k L] {d s e : ℕ} {x₀ : F} {v : Matrix (Fin s) (Fin d) k} {x : ι → k}
    {V : Matrix (Fin s) ι k} (ψ : Fin s → F →ₐ[k] L) (W : InfinitePlace L)
    (C : Matrix (Fin s) (Fin s) k)
    (hSB : valuation_bound_on_hasse_quotient) (hG : good_matrix_configuration k d s e x₀ v x V)
    (hW : ∀ a l, W (algebraMap k L ((C * V) a l / x l)) ≤ 1) (b a : Fin s) :
    W (ψ a (ratio_mod_p x₀ ((C * v) b))) ≤ (4 * d * 4 ^ d) ^ d * min (W (ψ a x₀)) (W (1 - ψ a x₀)) := by
  obtain ⟨hd, h0, h1, -, h_min_bound, h_intro_var_12⟩ := hG
  have height_bound_bilinear : (C * v) b = fun l => ∑ b', C b b' * v b' l := by
    ext l
    simp [Matrix.mul_apply]
  obtain ⟨γ, hγ⟩ := h_min_bound (C b)
  rw [← height_bound_bilinear] at hγ
  let w : AbsoluteValue F ℝ := W.1.comp (ψ a).toRingHom.injective
  have hw : ∀ z, w z = W (ψ a z) := fun z => rfl
  let τ : F →+* ℂ := W.embedding.comp (ψ a).toRingHom
  have hτ : ∀ z, w z = ‖τ z‖ := fun z => by
    rw [hw]
    exact (InfinitePlace.norm_embedding_eq W (ψ a z)).symm
  have nonvanishing_log_representation : ∀ f ∈ reversed_hasse_list (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ),
      w (algebraMap k F (partial_derivative_log_ratio (charpoly_coeff_vector k d x₀) ((C * v) b) f)) ≤ 1 := by
    intro f hf
    by_cases hz : MvPolynomial.aeval (charpoly_coeff_vector k d x₀) f = 0
    · simp [partial_derivative_log_ratio, hz]
    obtain ⟨l, -, hV⟩ := h_intro_var_12 f hf hz
    have hsum : partial_derivative_log_ratio (charpoly_coeff_vector k d x₀) ((C * v) b) f = (C * V) b l / x l := by
      rw [height_bound_bilinear, evaluation_linear_combination_place_bound_linear_eval]
      simp only [← hV, Matrix.mul_apply, Finset.sum_div, mul_div_assoc]
    rw [hsum, hw, AlgHom.commutes]
    exact hW b l
  have hfac : max 1 (w (d.factorial : F))⁻¹ = 1 := by
    rw [hτ, map_natCast, Complex.norm_natCast]
    exact max_eq_left (inv_le_one_of_one_le₀ (Nat.one_le_cast.2 (Nat.factorial_pos d)))
  have key := (hSB k F w d x₀ ((C * v) b) γ hd h0 h1 hγ (Or.inr ⟨τ, hτ⟩) nonvanishing_log_representation).1
  rw [hfac, mul_one, hw, hw, hw, map_sub, map_one] at key
  exact key

end place_bound_linear_eval

open place_bound_linear_eval in
theorem reexport_main_lemma_block : place_bound_linear_eval := by
  intro hSB h_intro_26 k F L ι _ _ _ _ _ _ _ _ d s e x₀ v x V ψ W C hG hW
  have hK : (0 : ℝ) ≤ (4 * d * 4 ^ d) ^ d := by positivity
  have det_bound_divisibility := h_intro_26 s ((W.embedding).mapMatrix (Matrix.of fun b a => ψ a (ratio_mod_p x₀ ((C * v) b))))
    ((4 * d * 4 ^ d) ^ d) (fun a => min (W (ψ a x₀)) (W (1 - ψ a x₀))) hK fun b a => by
      rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
          InfinitePlace.norm_embedding_eq]
      exact place_bound_on_transformed_matrix_entry ψ W C hSB hG hW b a
  rw [← RingHom.map_det, InfinitePlace.norm_embedding_eq, ← pow_mul] at det_bound_divisibility
  exact det_bound_divisibility

end bounded_height_framework.field_jacobian_criterion_main

end

noncomputable section
namespace bounded_height_framework.field_jacobian_criterion_main
open NumberField Module bounded_height_framework.One

namespace subchain_four_dependencies

variable {k : Type} [Field k] {d s : ℕ}

theorem scalar_mul_matrix_col_expand (t : k) (C : Matrix (Fin s) (Fin s) k) (v : Matrix (Fin s) (Fin d) k) (b : Fin s) :
    t • (C * v) b = fun l => ∑ b', t * C b b' * v b' l := by
  funext l
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.mul_apply, Finset.mul_sum, mul_assoc]

theorem matrix_product_entry_div {ι : Type} (C : Matrix (Fin s) (Fin s) k) (V : Matrix (Fin s) ι k) (x : ι → k)
    (b : Fin s)
    (l : ι) : (C * V) b l / x l = ∑ b', C b b' * (V b' l / x l) := by
  simp only [Matrix.mul_apply, Finset.sum_div, mul_div_assoc]

variable [NumberField k] {F : Type} [Field F] [NumberField F] [Algebra k F]

theorem evaluation_of_matrix_product (t : Fin d → k) (C : Matrix (Fin s) (Fin s) k) (v : Matrix (Fin s) (Fin d) k)
    (b : Fin s)
    (f : MvPolynomial (Fin d) ℚ) :
    partial_derivative_log_ratio t ((C * v) b) f = ∑ b', C b b' * partial_derivative_log_ratio t (v b') f := by
  simp only [partial_derivative_log_ratio, Matrix.mul_apply, Finset.mul_sum, Finset.sum_div]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun l _ => ?_
  ring

theorem place_extension_compatibility {L : Type} [Field L] [NumberField L] [Algebra k L] (hB : place_extension_ramification)
    (ψ : F →ₐ[k] L)
    (W : FinitePlace L) (w : FinitePlace k) (P : FinitePlace F) (m : ℕ)
    (hW : is_upper_bound_valuation (algebraMap k L) W w)
    (hψ : ∀ z, W (ψ z) = P z ^ m) : place_restricts_to_power P w := by
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · have h0 := hψ 0
      simp [h] at h0
    · exact h
  obtain ⟨w', m', hm', hw'⟩ := (hB k F (algebraMap k F)).1 P
  have hU : is_upper_bound_valuation (algebraMap k L) W w' := ⟨m' * m, Nat.mul_pos hm' hm, fun z => by
    rw [← AlgHom.commutes ψ z, hψ, hw', pow_mul]⟩
  rw [(hB k L (algebraMap k L)).2.1 W w w' hW hU]
  exact ⟨m', hm', hw'⟩

end subchain_four_dependencies

open subchain_four_dependencies in
theorem reexport_place_compatibility_block : subchain_four_dependencies := by
  intro h_intro_26 hB k F L ι _ _ _ _ _ _ _ _ d s e x₀ v x V ψ lift_scale_factor W w P m C hG valuation_shift hW hψ h_intro_var_18
  obtain ⟨-, -, -, -, h_min_bound, h_intro_var_12⟩ := hG
  have hentry : ∀ b a, P a (ratio_mod_p x₀ ((C * v) b)) ≤
      Real.exp (lift_scale_factor (P a)) * min (P a x₀) (P a (1 - x₀)) := by
    intro b a
    obtain ⟨c, hc, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat⟩ := h_intro_var_18 b
    refine valuation_shift (P a) w ((C * v) b) c e (place_extension_compatibility hB (ψ a) W w (P a) (m a) hW (hψ a))
        (fun t => ?_) hc ?_
    · obtain ⟨γ, hγ⟩ := h_min_bound fun b' => t * C b b'
      exact ⟨γ, by rwa [scalar_mul_matrix_col_expand]⟩
    · intro f hf rational_in_zmultiples_implies_zero
      obtain ⟨l, hxl, hVl⟩ := h_intro_var_12 f hf rational_in_zmultiples_implies_zero
      have h1 : (C * V) b l / x l = partial_derivative_log_ratio (charpoly_coeff_vector k d x₀) ((C * v) b) f := by
        rw [matrix_product_entry_div, evaluation_of_matrix_product]
        simp only [hVl]
      have h2 := nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat l
      rwa [h1, hxl] at h2
  have hna : IsNonarchimedean W.val := fun y z => W.add_le y z
  refine h_intro_26 L W.val s (Matrix.of fun b a => ψ a (ratio_mod_p x₀ ((C * v) b)))
    (fun a => (Real.exp (lift_scale_factor (P a)) * min (P a x₀) (P a (1 - x₀))) ^ m a) hna fun b a => ?_
  change W (ψ a (ratio_mod_p x₀ ((C * v) b))) ≤ _
  rw [hψ]
  exact pow_le_pow_left₀ (apply_nonneg _ _) (hentry b a) (m a)

end bounded_height_framework.field_jacobian_criterion_main

end

noncomputable section
namespace bounded_height_framework.field_jacobian_criterion_main
open NumberField

namespace finite_place_value_bounds

variable {F : Type} [Field F] [NumberField F]

theorem finite_place_from_count (P : FinitePlace F) {z : F} (hz : z ≠ 0) :
    P z = (Ideal.absNorm P.maximalIdeal.asIdeal : ℝ) ^ (-order P z) := by
  have h0 : P.maximalIdeal.valuation F z ≠ 0 := (Valuation.ne_zero_iff _).mpr hz
  conv_lhs => rw [← FinitePlace.mk_maximalIdeal P]
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding',
    WithZeroMulInt.toNNReal_neg_apply _ h0, WithZero.toAdd_unzero_eq_log, order, neg_neg]
  push_cast
  rfl

theorem finite_place_norm_gt_one_finite_place_norm_bounds_3 (P : FinitePlace F) : (1 : ℝ) < Ideal.absNorm P.maximalIdeal.asIdeal := by
  have h1 : Ideal.absNorm P.maximalIdeal.asIdeal ≠ 1 := by
    rw [Ne, Ideal.absNorm_eq_one_iff]
    exact P.maximalIdeal.isPrime.ne_top
  have h0 : Ideal.absNorm P.maximalIdeal.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    exact P.maximalIdeal.ne_bot
  exact_mod_cast (by omega : 1 < Ideal.absNorm P.maximalIdeal.asIdeal)

theorem place_value_times_norm_bound (P : FinitePlace F) {y z : F} (hz : z ≠ 0) (h : P y < P z) :
    P y * Ideal.absNorm P.maximalIdeal.asIdeal ≤ P z := by
  by_cases hy : y = 0
  · rw [hy, map_zero, zero_mul]
    exact apply_nonneg P z
  have hN := finite_place_norm_gt_one_finite_place_norm_bounds_3 P
  rw [finite_place_from_count P hz, finite_place_from_count P hy] at h ⊢
  have hlt := (zpow_lt_zpow_iff_right₀ hN).mp h
  calc (Ideal.absNorm P.maximalIdeal.asIdeal : ℝ) ^ (-order P y) * Ideal.absNorm
        P.maximalIdeal.asIdeal
      = (Ideal.absNorm P.maximalIdeal.asIdeal : ℝ) ^ (-order P y + 1) := by
        rw [zpow_add_one₀ (by positivity)]
    _ ≤ (Ideal.absNorm P.maximalIdeal.asIdeal : ℝ) ^ (-order P z) :=
        zpow_le_zpow_right₀ hN.le (by omega)

end finite_place_value_bounds

theorem reexport_place_norm_bound : finite_place_value_bounds :=
  fun _ _ _ P => ⟨fun _ hz => finite_place_value_bounds.finite_place_from_count P hz, fun _ _ hz h =>
      finite_place_value_bounds.place_value_times_norm_bound P hz h⟩

end bounded_height_framework.field_jacobian_criterion_main

end
