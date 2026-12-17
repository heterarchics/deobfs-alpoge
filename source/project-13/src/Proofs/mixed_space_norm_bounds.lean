import Proofs.minkowski_house_bound

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open NumberField NumberField.mixedEmbedding Module
open scoped Classical

variable (F : Type) [Field F] [NumberField F]

abbrev lp2_product_mixed_space := WithLp 2 (euclidean.mixedSpace F × euclidean.mixedSpace F)

def shear_map (x : mixedSpace F) (ε : ℝ) : F × F →+ lp2_product_mixed_space F where
  toFun p := WithLp.toLp 2 ((euclidean.toMixed F).symm (ε • mixedEmbedding F p.1),
    (euclidean.toMixed F).symm (ε⁻¹ • (mixedEmbedding F p.2 + x * mixedEmbedding F p.1)))
  map_zero' := by simp
  map_add' p q := by
    rw [← WithLp.toLp_add]
    congr 1
    ext1
    · simp [smul_add]
    · simp only [Prod.fst_add, Prod.snd_add, map_add, mul_add, smul_add, Prod.snd_add]
      abel

def mixed_space_inner_product_algebraic_number_theory_minkowski_3 (u v : mixedSpace F) : ℝ :=
  ∑ w : {w : InfinitePlace F // w.IsReal}, u.1 w * v.1 w + ∑ w :
      {w : InfinitePlace F // w.IsComplex}, 2 * (u.2 w * v.2 w).re

end bounded_height_framework.algebraic_number_theory_minkowski

end

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open NumberField NumberField.mixedEmbedding Module
open scoped Classical nonZeroDivisors

variable {F : Type} [Field F] [NumberField F]

private theorem euclidean_norm_squared_decomposition (m : mixedSpace F) :
    ‖(euclidean.toMixed F).symm m‖ ^ 2 = ∑ w : {w : InfinitePlace F // w.IsReal}, ‖m.1 w‖ ^ 2 +
      ∑ w : {w : InfinitePlace F // w.IsComplex}, ‖m.2 w‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp [euclidean.toMixed]

private theorem norm_at_place_le_euclidean (m : mixedSpace F) (w : InfinitePlace F) :
    normAtPlace w m ≤ ‖(euclidean.toMixed F).symm m‖ := by
  refine (pow_le_pow_iff_left₀ (normAtPlace_nonneg w m) (norm_nonneg _) two_ne_zero).1 ?_
  rw [euclidean_norm_squared_decomposition]
  by_cases hw : w.IsReal
  · rw [normAtPlace_apply_of_isReal hw]
    exact (Finset.single_le_sum (f := fun v : {w : InfinitePlace F // w.IsReal} => ‖m.1 v‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ ⟨w, hw⟩)).trans
      (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  · have hw' := InfinitePlace.not_isReal_iff_isComplex.mp hw
    rw [normAtPlace_apply_of_isComplex hw']
    exact (Finset.single_le_sum (f := fun v : {w : InfinitePlace F // w.IsComplex} => ‖m.2 v‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ ⟨w, hw'⟩)).trans
      (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => sq_nonneg _))

private theorem norm_mul_bound_by_sup (y m : mixedSpace F) {h : ℝ} (hh : 0 ≤ h)
    (hy : ∀ w, normAtPlace w y ≤ h) :
    ‖(euclidean.toMixed F).symm (y * m)‖ ≤ h * ‖(euclidean.toMixed F).symm m‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hh (norm_nonneg _)) two_ne_zero).1 ?_
  rw [mul_pow, euclidean_norm_squared_decomposition, euclidean_norm_squared_decomposition, mul_add, Finset.mul_sum, Finset.mul_sum]
  refine add_le_add (Finset.sum_le_sum fun w _ => ?_) (Finset.sum_le_sum fun w _ => ?_)
  · rw [Prod.fst_mul, Pi.mul_apply, norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
      ((normAtPlace_apply_of_isReal w.2 y).symm.le.trans (hy w.1)) 2) (sq_nonneg _)
  · rw [Prod.snd_mul, Pi.mul_apply, norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
      ((normAtPlace_apply_of_isComplex w.2 y).symm.le.trans (hy w.1)) 2) (sq_nonneg _)

private theorem mixed_space_norm_pair_bound (u v : euclidean.mixedSpace F) :
    ‖u‖ ≤ ‖(WithLp.toLp 2 (u, v) : lp2_product_mixed_space F)‖ ∧ ‖v‖ ≤
        ‖(WithLp.toLp 2 (u, v) : lp2_product_mixed_space F)‖ := by
  have h := WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 (u, v) : lp2_product_mixed_space F)
  change _ = ‖u‖ ^ 2 + ‖v‖ ^ 2 at h
  constructor <;> refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
      ?_ <;> rw [h]
  · exact le_add_of_nonneg_right (sq_nonneg _)
  · exact le_add_of_nonneg_left (sq_nonneg _)

theorem mixed_embedding_max_bound (x : mixedSpace F) {ε : ℝ} (hε : 0 < ε) (a b : F) (w : InfinitePlace F) :
    max (ε * w a) (normAtPlace w (mixedEmbedding F b + x * mixedEmbedding F a) / ε) ≤
        ‖shear_map F x ε (a, b)‖ := by
  simp only [shear_map, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  refine max_le ?_ ?_
  · calc ε * w a = normAtPlace w (ε • mixedEmbedding F a) := by
          rw [normAtPlace_smul, normAtPlace_apply, abs_of_pos hε]
      _ ≤ ‖(euclidean.toMixed F).symm (ε • mixedEmbedding F a)‖ := norm_at_place_le_euclidean _ w
      _ ≤ _ := (mixed_space_norm_pair_bound _ _).1
  · calc normAtPlace w (mixedEmbedding F b + x * mixedEmbedding F a) / ε
          = normAtPlace w (ε⁻¹ • (mixedEmbedding F b + x * mixedEmbedding F a)) := by
          rw [normAtPlace_smul, abs_of_pos (inv_pos.mpr hε), div_eq_inv_mul]
      _ ≤ ‖(euclidean.toMixed F).symm (ε⁻¹ • (mixedEmbedding F b + x * mixedEmbedding F a))‖ :=
          norm_at_place_le_euclidean _ w
      _ ≤ _ := (mixed_space_norm_pair_bound _ _).2

private theorem pair_norm_mul_bound {u v u' v' : euclidean.mixedSpace F} {h : ℝ} (hh : 0 ≤ h)
    (hu : ‖u'‖ ≤ h * ‖u‖) (boolean_component_weight : ‖v'‖ ≤ h * ‖v‖) :
    ‖(WithLp.toLp 2 (u', v') : lp2_product_mixed_space F)‖ ≤ h * ‖(WithLp.toLp 2 (u, v) : lp2_product_mixed_space F)‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hh (norm_nonneg _)) two_ne_zero).1 ?_
  rw [mul_pow, WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 (u', v')),
    WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 (u, v))]
  change ‖u'‖ ^ 2 + ‖v'‖ ^ 2 ≤ h ^ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2)
  rw [mul_add, ← mul_pow, ← mul_pow]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) hu 2) (pow_le_pow_left₀ (norm_nonneg _) boolean_component_weight 2)

theorem aux_norm_scaling_by_house (x : mixedSpace F) (ε : ℝ) (c a b : F) :
    ‖shear_map F x ε (c * a, c * b)‖ ≤ house c * ‖shear_map F x ε (a, b)‖ := by
  have hc : ∀ w, normAtPlace w (mixedEmbedding F c) ≤ house c := fun w => by
    rw [normAtPlace_apply, ← w.norm_embedding_eq]
    exact norm_embedding_le_house c _
  simp only [shear_map, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_mul]
  refine pair_norm_mul_bound (house_nonneg c) ?_ ?_
  · rw [← mul_smul_comm]
    exact norm_mul_bound_by_sup _ _ (house_nonneg c) hc
  · rw [mul_left_comm x, ← mul_add, ← mul_smul_comm]
    exact norm_mul_bound_by_sup _ _ (house_nonneg c) hc

end bounded_height_framework.algebraic_number_theory_minkowski

end

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open NumberField NumberField.mixedEmbedding Module
open scoped Classical nonZeroDivisors

variable {F : Type} [Field F] [NumberField F]

private theorem trace_as_sum_of_infinite_places (x : F) :
    ((Algebra.trace ℚ F x : ℚ) : ℝ) = ∑ w : InfinitePlace F, (w.mult : ℝ) * (w.embedding x).re := by
  have h : ((Algebra.trace ℚ F x : ℚ) : ℂ) = ∑ φ : F →+* ℂ, φ x := by
    rw [Fintype.sum_equiv (RingHom.equivRatAlgHom F ℂ) (fun φ => φ x) (fun σ => σ x) fun _ => rfl]
    exact trace_eq_sum_embeddings ℂ (K := ℚ) (L := F)
  have h' : ((Algebra.trace ℚ F x : ℚ) : ℝ) = ∑ φ : F →+* ℂ, (φ x).re := by
    rw [← Complex.re_sum, ← h, Complex.ratCast_re]
  rw [h', ← Finset.sum_fiberwise Finset.univ InfinitePlace.mk]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => (w.embedding x).re), Finset.sum_const,
    InfinitePlace.card_filter_mk_eq, nsmul_eq_mul]
  intro φ hφ
  rw [← (Finset.mem_filter.mp hφ).2]
  rcases InfinitePlace.embedding_mk_eq φ with h | h <;> simp [h, ComplexEmbedding.conjugate_coe_eq]

theorem mixed_inner_product_equals_trace (a b : F) :
    mixed_space_inner_product_algebraic_number_theory_minkowski_3 F (mixedEmbedding F a) (mixedEmbedding F b) =
        ((Algebra.trace ℚ F (a * b) : ℚ) : ℝ) := by
  rw [trace_as_sum_of_infinite_places, InfinitePlace.sum_eq_sum_add_sum, mixed_space_inner_product_algebraic_number_theory_minkowski_3]
  congr 1 <;> refine Finset.sum_congr rfl fun w _ => ?_
  · rw [InfinitePlace.mult_isReal, mixedEmbedding_apply_isReal, mixedEmbedding_apply_isReal,
      ← InfinitePlace.embedding_of_isReal_apply w.2 (a * b), map_mul, Complex.ofReal_re]
    push_cast
    ring
  · rw [InfinitePlace.mult_isComplex, mixedEmbedding_apply_isComplex,
        mixedEmbedding_apply_isComplex, map_mul]
    push_cast
    ring

private def mixed_inner_product_linear_map (u : mixedSpace F) : mixedSpace F →ₗ[ℝ] ℝ where
  toFun := mixed_space_inner_product_algebraic_number_theory_minkowski_3 F u
  map_add' v v' := by
    simp only [mixed_space_inner_product_algebraic_number_theory_minkowski_3, Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, Complex.add_re,
      Finset.sum_add_distrib]
    ring
  map_smul' c v := by
    simp only [mixed_space_inner_product_algebraic_number_theory_minkowski_3, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
        RingHom.id_apply,
      Finset.mul_sum, mul_add, Complex.real_smul]
    congr 1 <;> refine Finset.sum_congr rfl fun w _ => ?_
    · ring
    · rw [mul_left_comm, Complex.re_ofReal_mul]
      ring

private theorem mixed_pairing_sub_left (u u' v : mixedSpace F) :
    mixed_space_inner_product_algebraic_number_theory_minkowski_3 F (u - u') v = mixed_space_inner_product_algebraic_number_theory_minkowski_3 F u v - mixed_space_inner_product_algebraic_number_theory_minkowski_3 F u' v := by
  simp only [mixed_space_inner_product_algebraic_number_theory_minkowski_3, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, sub_mul, Complex.sub_re, mul_sub,
    Finset.sum_sub_distrib]
  ring

private theorem mixed_pairing_non_degenerate (z : mixedSpace F) (h : ∀ v, mixed_space_inner_product_algebraic_number_theory_minkowski_3 F z v = 0) : z = 0 := by
  have hz := h (fun w => z.1 w, fun w => (starRingEnd ℂ) (z.2 w))
  simp only [mixed_space_inner_product_algebraic_number_theory_minkowski_3, Complex.mul_conj, Complex.ofReal_re] at hz
  have h1 : ∀ w ∈ Finset.univ, 0 ≤ z.1 w * z.1 w := fun w _ => mul_self_nonneg _
  have h2 : ∀ w ∈ Finset.univ, 0 ≤ 2 * Complex.normSq (z.2 w) := fun w _ =>
    mul_nonneg zero_le_two (Complex.normSq_nonneg _)
  obtain ⟨hr, hc⟩ := (add_eq_zero_iff_of_nonneg (Finset.sum_nonneg h1) (Finset.sum_nonneg h2)).mp hz
  rw [Finset.sum_eq_zero_iff_of_nonneg h1] at hr
  rw [Finset.sum_eq_zero_iff_of_nonneg h2] at hc
  refine Prod.ext (funext fun w => ?_) (funext fun w => ?_)
  · exact mul_self_eq_zero.mp (hr w (Finset.mem_univ w))
  · have := hc w (Finset.mem_univ w)
    rw [mul_eq_zero, Complex.normSq_eq_zero] at this
    exact this.resolve_left two_ne_zero

theorem mixed_space_integral_point_characterization (u : mixedSpace F)
    (h : ∀ b : 𝓞 F, ∃ m : ℤ, mixed_space_inner_product_algebraic_number_theory_minkowski_3 F u (mixedEmbedding F (b : F)) = m) :
    ∃ α ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F), mixedEmbedding F α = u := by
  set ω := integralBasis F
  choose m hm using fun i => h (RingOfIntegers.basis F i)
  have hnd := traceForm_nondegenerate ℚ F
  set α : F := ∑ i, (m i : ℚ) • (Algebra.traceForm ℚ F).dualBasis hnd ω i
  have hα : ∀ j, Algebra.trace ℚ F (α * ω j) = m j := by
    intro j
    rw [← Algebra.traceForm_apply, map_sum, LinearMap.sum_apply]
    simp_rw [map_smul, LinearMap.smul_apply, LinearMap.BilinForm.apply_dualBasis_left]
    rw [Finset.sum_eq_single j (fun x _ hx => by rw [ite_eq_right (Ne.symm hx), smul_zero])
      (fun h => absurd (Finset.mem_univ j) h), ite_eq_left rfl, smul_eq_mul, mul_one]
  have house_zero_eq_zero_house_function_and_theta_polynomials : mixed_inner_product_linear_map (mixedEmbedding F α - u) = 0 := (latticeBasis F).ext fun i => by
    rw [LinearMap.zero_apply, mixed_inner_product_linear_map, LinearMap.coe_mk, AddHom.coe_mk, mixed_pairing_sub_left,
      latticeBasis_apply, mixed_inner_product_equals_trace, hα, integralBasis_apply, hm i]
    push_cast
    exact sub_self _
  have mixed_eq_u : mixedEmbedding F α = u := sub_eq_zero.mp <| mixed_pairing_non_degenerate _ fun v => by
    simpa [mixed_inner_product_linear_map] using LinearMap.congr_fun house_zero_eq_zero_house_function_and_theta_polynomials v
  refine ⟨α, ?_, mixed_eq_u⟩
  rw [FractionalIdeal.mem_dual one_ne_zero]
  intro a ha
  obtain ⟨b, rfl⟩ := (FractionalIdeal.mem_one_iff _).mp ha
  obtain ⟨n, hn⟩ := h b
  rw [← mixed_eq_u, mixed_inner_product_equals_trace] at hn
  exact ⟨n, by rw [Algebra.traceForm_apply]; exact_mod_cast hn.symm⟩

end bounded_height_framework.algebraic_number_theory_minkowski

end
