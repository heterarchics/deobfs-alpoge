module
public import Proofs.elliptic_integral_points

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.Integral
open NumberField Height Module Polynomial bounded_height_framework.V diophantine_approximation_height_bounds valuation_height_bounds_4.heights_valuations_kahler

section section_name_31

open InfinitePlace

private lemma embeddings_extending_to_number_field {F E : Type*} [Field F] [NumberField F] [Field E]
    [NumberField E] [Algebra F E] (σ : F →+* ℂ) :
    Nat.card {τ : E →+* ℂ // τ.comp (algebraMap F E) = σ} = finrank F E := by
  let _ : Algebra F ℂ := σ.toAlgebra
  rw [← AlgHom.card F E ℂ, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr
    { toFun := fun τ : {τ : E →+* ℂ // τ.comp (algebraMap F E) = σ} ↦
        ({ τ.1 with commutes' := fun r ↦ RingHom.congr_fun τ.2 r } : E →ₐ[F] ℂ)
      invFun := fun φ : E →ₐ[F] ℂ ↦ ⟨φ.toRingHom, RingHom.ext fun r ↦ φ.commutes r⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

private lemma infinite_place_product_to_embedding_product {K : Type*} [Field K] [NumberField K]
    (h : InfinitePlace K → ℝ) : ∏ w : InfinitePlace K, h w ^ w.mult = ∏ φ : K →+* ℂ, h (mk φ) := by
  classical
  rw [← Finset.prod_fiberwise Finset.univ mk (fun φ ↦ h (mk φ))]
  refine Finset.prod_congr rfl fun w _ ↦ ?_
  rw [Finset.prod_congr rfl (fun φ hφ ↦ by rw [(Finset.mem_filter.mp hφ).2]), Finset.prod_const]
  congr 1
  convert (card_filter_mk_eq w).symm

private lemma norm_of_infinite_place_product {F E : Type*} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] (g : InfinitePlace F → ℝ) :
    ∏ w : InfinitePlace E, g (w.comap (algebraMap F E)) ^ w.mult =
      (∏ v : InfinitePlace F, g v ^ v.mult) ^ finrank F E := by
  classical
  rw [infinite_place_product_to_embedding_product (fun w ↦ g (w.comap (algebraMap F E))),
    infinite_place_product_to_embedding_product g, ← Finset.prod_pow]
  simp_rw [comap_mk]
  rw [← Finset.prod_fiberwise Finset.univ (fun τ : E →+* ℂ ↦ τ.comp (algebraMap F E))]
  refine Finset.prod_congr rfl fun σ _ ↦ ?_
  rw [Finset.prod_congr rfl (fun τ hτ ↦ by rw [(Finset.mem_filter.mp hτ).2]), Finset.prod_const,
    ← embeddings_extending_to_number_field σ, Nat.card_eq_fintype_card, Fintype.card_subtype]

private lemma mulHeight_of_integral_tuple_formula {K : Type*} [Field K] [NumberField K] {ι : Type*} [Finite ι]
    {y : ι → 𝓞 K} (hy : y ≠ 0) :
    mulHeight (fun i ↦ (y i : K)) =
      (∏ v : InfinitePlace K, (⨆ i, v (y i)) ^ v.mult) / (Ideal.span (Set.range y)).absNorm := by
  have hy' : (fun i ↦ (y i : K)) ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
    exact Function.ne_iff.mpr ⟨i, RingOfIntegers.coe_ne_zero_iff.mpr hi⟩
  have h := absNorm_mul_finprod_finitePlace_eq_one hy
  have hn : ((Ideal.span (Set.range y)).absNorm : ℝ) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at h
    exact zero_ne_one h
  rw [NumberField.mulHeight_eq hy', eq_div_iff hn, mul_assoc,
    mul_comm _ ((Ideal.span (Set.range y)).absNorm : ℝ), h, mul_one]

private lemma mulHeight_power_under_extension {F E : Type*} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] {ι : Type*} [Finite ι] (x : ι → F) :
    mulHeight (algebraMap F E ∘ x) = mulHeight x ^ finrank F E := by
  rcases eq_or_ne x 0 with rfl | hx
  · have : algebraMap F E ∘ (0 : ι → F) = 0 := funext fun _ ↦ map_zero _
    rw [this, mulHeight_zero, mulHeight_zero, one_pow]
  have := Fintype.ofFinite ι
  obtain ⟨⟨b, hb⟩, hbx⟩ :=
    IsLocalization.exist_integer_multiples (nonZeroDivisors (𝓞 F)) Finset.univ x
  choose y hy using fun i ↦ hbx i (Finset.mem_univ i)
  have corollary_Q : (b : F) ≠ 0 :=
    RingOfIntegers.coe_ne_zero_iff.mpr (nonZeroDivisors.ne_zero hb)
  have h_dist_bound_4 : (b : F) • x = fun i ↦ (y i : F) := funext fun i ↦ by
    rw [Pi.smul_apply, RingOfIntegers.coe_eq_algebraMap (y i), hy i]
    rfl
  have h_b_le_e : algebraMap F E b ≠ 0 := by simpa using corollary_Q
  have hE : algebraMap F E (b : F) • (algebraMap F E ∘ x) =
      fun i ↦ ((algebraMap (𝓞 F) (𝓞 E) (y i) : 𝓞 E) : E) := funext fun i ↦ by
    have := congr_fun h_dist_bound_4 i
    simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply] at this ⊢
    rw [← map_mul, this]
    rfl
  rw [← mulHeight_smul_eq_mulHeight _ h_b_le_e, ← mulHeight_smul_eq_mulHeight x corollary_Q, hE, h_dist_bound_4]
  have hy0 : y ≠ 0 := by
    rintro rfl
    apply hx
    funext i
    have := congr_fun h_dist_bound_4 i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, map_zero] at this
    exact (mul_eq_zero.mp this).resolve_left corollary_Q
  have norm_nonneg_z : (fun i ↦ algebraMap (𝓞 F) (𝓞 E) (y i)) ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hy0
    refine Function.ne_iff.mpr ⟨i, ?_⟩
    simpa using hi
  have hI : (Ideal.span (Set.range fun i ↦ algebraMap (𝓞 F) (𝓞 E) (y i))).absNorm =
      (Ideal.span (Set.range y)).absNorm ^ finrank F E := by
    rw [IsFractionRing.finrank_eq (𝓞 F) F (𝓞 E) E, ← Ideal.absNorm_algebraMap, Ideal.map_span,
      ← Set.range_comp]
    rfl
  rw [mulHeight_of_integral_tuple_formula hy0, mulHeight_of_integral_tuple_formula norm_nonneg_z, div_pow, hI, Nat.cast_pow,
    ← norm_of_infinite_place_product (fun v : InfinitePlace F ↦ ⨆ i, v (y i : F))]
  rfl

end section_name_31

theorem logHeight_invariant_under_field_embedding {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] (f : F →+* E)
    {ι : Type} [Finite ι] (x : ι → F) : logHeight (f ∘ x) / finrank ℚ E = logHeight x / finrank ℚ F := by
  let _ : Algebra F E := f.toAlgebra
  have hfx : f ∘ x = algebraMap F E ∘ x := rfl
  have hd : finrank ℚ E = finrank ℚ F * finrank F E := (Module.finrank_mul_finrank ℚ F E).symm
  have hF : (finrank ℚ F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr finrank_pos.ne'
  have hFE : (finrank F E : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr finrank_pos.ne'
  rw [hfx, logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight, mulHeight_power_under_extension,
    Real.log_pow, hd, Nat.cast_mul]
  field_simp

end valuation_height_bounds_4.Integral
