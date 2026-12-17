import Proofs.scheme_valuation_cover

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.Scheme

open Module reduced_basis_valuation IntermediateField NumberField special_subvariety_dynamical_conjectures smooth_proper_integral_curve KaehlerDifferential AlgebraicGeometry
open scoped Classical TensorProduct

namespace scheme_prop_p

theorem sum_pow_le_pow_sum_finset {ι : Type*} (s : Finset ι) (f : ι → ENNReal) {e : ℝ} (he : 0 < e)
    (he1 : e ≤ 1) : (∑ j ∈ s, f j) ^ e ≤ ∑ j ∈ s, f j ^ e := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp [ENNReal.zero_rpow_of_pos he]
  · intro a s ha ih
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (ENNReal.rpow_add_le_add_rpow _ _ he.le he1).trans (add_le_add le_rfl ih)

theorem norm_sum_pow_bound {ι : Type*} [Fintype ι] (z : ι → ℂ) {m i : ℕ} (hm : 2 ≤ m) (hi : 0 < i) :
    ENNReal.ofReal (‖∑ j, z j ^ i‖ ^ (2 / (m * i) : ℝ)) ≤ ∑ j, ‖z j‖ₑ ^ (2 / m : ℝ) := by
  have exponential_inverse_for_level_two : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have hm0 : (0 : ℝ) < m := by linarith
  have kernel_preservation_bounded_height_polynomials_and_eigenform_exi : (0 : ℝ) < i := by linarith
  have he : (0 : ℝ) < 2 / (m * i) := by positivity
  have he1 : (2 / (m * i) : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith
  rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) he.le, ofReal_norm]
  calc ‖∑ j, z j ^ i‖ₑ ^ (2 / (m * i) : ℝ)
      ≤ (∑ j, ‖z j‖ₑ ^ i) ^ (2 / (m * i) : ℝ) := by
        refine ENNReal.rpow_le_rpow ?_ he.le
        exact (enorm_sum_le _ _).trans (le_of_eq (by simp [enorm_pow]))
    _ ≤ ∑ j, (‖z j‖ₑ ^ i) ^ (2 / (m * i) : ℝ) := sum_pow_le_pow_sum_finset _ _ he he1
    _ = ∑ j, ‖z j‖ₑ ^ (2 / m : ℝ) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
        congr 1
        field_simp

theorem frame_element_transcendental_transcendental_trace_bound {K : Type} [Field K] [Algebra dual_algebraic_closure_Q K] (X : Frame dual_algebraic_closure_Q K) :
    Transcendental dual_algebraic_closure_Q X.x := by
  show ¬IsAlgebraic dual_algebraic_closure_Q X.x
  intro halg
  have hint : IsIntegral dual_algebraic_closure_Q X.x := halg.isIntegral
  have total_coeff_degree := IsAlgClosed.degree_eq_one_of_irreducible dual_algebraic_closure_Q (minpoly.irreducible hint)
  obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one dual_algebraic_closure_Q X.x total_coeff_degree
  have h1 := X.hD
  rw [← hc, Derivation.map_algebraMap] at h1
  exact zero_ne_one h1

theorem eval2_injective_transcendental (σ : dual_algebraic_closure_Q →+* ℂ) {T : ℂ} (hT : ¬IsAlgebraic ℚ T) :
    Function.Injective (Polynomial.eval₂RingHom σ T) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  by_contra hp0
  let _ : Algebra dual_algebraic_closure_Q ℂ := σ.toAlgebra
  have : IsScalarTower ℚ dual_algebraic_closure_Q ℂ := IsScalarTower.of_algebraMap_eq fun r =>
    DFunLike.congr_fun (RingHom.ext_rat (algebraMap ℚ ℂ)
      ((algebraMap dual_algebraic_closure_Q ℂ).comp (algebraMap ℚ dual_algebraic_closure_Q))) r
  apply hT
  refine IsAlgebraic.restrictScalars ℚ (S := dual_algebraic_closure_Q) ⟨p, hp0, ?_⟩
  simpa [Polynomial.aeval_def, RingHom.algebraMap_toAlgebra] using hp

theorem spec_exists_dense {K : Type} [Field K] [Algebra dual_algebraic_closure_Q K] (x : K) (hx : Transcendental dual_algebraic_closure_Q x)
    (σ : dual_algebraic_closure_Q →+* ℂ) {T : ℂ} (hT : ¬IsAlgebraic ℚ T) : ∃ τ : dual_algebraic_closure_Q⟮x⟯ →+* ℂ,
      ∀ p : Polynomial dual_algebraic_closure_Q, τ (Polynomial.aeval (AdjoinSimple.gen dual_algebraic_closure_Q x) p) = p.eval₂ σ T := by
  refine ⟨(RatFunc.liftRingHom (Polynomial.eval₂RingHom σ T)
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (eval2_injective_transcendental σ hT))).comp
    ((RatFunc.algEquivOfTranscendental x hx).symm : dual_algebraic_closure_Q⟮x⟯ →+* RatFunc dual_algebraic_closure_Q), fun p => ?_⟩
  simp [RatFunc.algEquivOfTranscendental_symm_aeval, RatFunc.liftRingHom_algebraMap]

theorem eval_ratio_bound {F K₀ K : Type} [Field F] [Field K₀] [Field K] [Algebra F K₀] [Algebra F dual_algebraic_closure_Q]
    [Algebra K₀ K] [Algebra dual_algebraic_closure_Q K] [Algebra F K] [IsScalarTower F K₀ K] [IsScalarTower F dual_algebraic_closure_Q K]
    (X : Frame dual_algebraic_closure_Q K) (hadj : adjoin dual_algebraic_closure_Q (Set.range (algebraMap K₀ K)) = ⊤)
    (σ : dual_algebraic_closure_Q →+* ℂ) (m i : ℕ) (φ t : K₀) (q p : Polynomial dual_algebraic_closure_Q) (hm : 2 ≤ m) (hi : 0 < i)
    (ht : algebraMap K₀ K t = X.x)
    (hp : Polynomial.aeval (AdjoinSimple.gen dual_algebraic_closure_Q X.x) p =
      Algebra.trace dual_algebraic_closure_Q⟮X.x⟯ K ((algebraMap K₀ K φ * Polynomial.aeval X.x q ^ m) ^ i))
    (T : ℂ) (hT : ¬IsAlgebraic ℚ T) :
    ENNReal.ofReal (‖p.eval₂ σ T‖ ^ (2 / (m * i) : ℝ) / ‖q.eval₂ σ T‖ ^ 2) ≤
      ∑' χ : {χ : padic_norm_bounds K₀ (σ.comp (algebraMap F dual_algebraic_closure_Q)) // χ.1 t = T},
        ‖χ.1.1 φ‖ₑ ^ (2 / m : ℝ) := by
  classical
  have hx := frame_element_transcendental_transcendental_trace_bound X
  obtain ⟨τ, hτ⟩ := spec_exists_dense X.x hx σ hT
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have kernel_preservation_bounded_height_polynomials_and_eigenform_exi : (0 : ℝ) < i := by exact_mod_cast hi
  have he : (0 : ℝ) < 2 / (m * i) := by positivity
  by_cases hq : q.eval₂ σ T = 0
  · simp [hq]
  by_cases hfin : FiniteDimensional dual_algebraic_closure_Q⟮X.x⟯ K
  swap
  · have h0 : Algebra.trace dual_algebraic_closure_Q⟮X.x⟯ K = 0 := Algebra.trace_eq_zero_of_not_exists_basis _
      (fun ⟨s, ⟨b⟩⟩ => hfin (Module.Finite.of_basis b))
    have hp0 : p.eval₂ σ T = 0 := by rw [← hτ p, hp, h0, LinearMap.zero_apply, map_zero]
    simp [hp0, Real.zero_rpow he.ne']
  have := hfin
  let _ : Algebra dual_algebraic_closure_Q⟮X.x⟯ ℂ := τ.toAlgebra
  have : CharZero dual_algebraic_closure_Q⟮X.x⟯ :=
    charZero_of_injective_algebraMap (algebraMap dual_algebraic_closure_Q dual_algebraic_closure_Q⟮X.x⟯).injective
  have : Algebra.IsIntegral dual_algebraic_closure_Q⟮X.x⟯ K := Algebra.IsIntegral.of_finite _ _
  have : Algebra.IsSeparable dual_algebraic_closure_Q⟮X.x⟯ K := Algebra.IsSeparable.of_integral _ _
  have h_row_update_smooth : ∀ (ψ : K →ₐ[dual_algebraic_closure_Q⟮X.x⟯] ℂ) (r : Polynomial dual_algebraic_closure_Q),
      ψ (algebraMap dual_algebraic_closure_Q⟮X.x⟯ K (Polynomial.aeval (AdjoinSimple.gen dual_algebraic_closure_Q X.x) r)) =
        r.eval₂ σ T := by
    intro ψ r
    rw [ψ.commutes, RingHom.algebraMap_toAlgebra, hτ]
  have h_ideal_5 : ∀ (ψ : K →ₐ[dual_algebraic_closure_Q⟮X.x⟯] ℂ) (r : Polynomial dual_algebraic_closure_Q),
      ψ (Polynomial.aeval X.x r) = r.eval₂ σ T := by
    intro ψ r
    have h := Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom dual_algebraic_closure_Q dual_algebraic_closure_Q⟮X.x⟯ K)
      (AdjoinSimple.gen dual_algebraic_closure_Q X.x) r
    simp only [IsScalarTower.coe_toAlgHom', AdjoinSimple.algebraMap_gen] at h
    rw [h, h_row_update_smooth]
  have h_compact_support_2 : ∀ (ψ : K →ₐ[dual_algebraic_closure_Q⟮X.x⟯] ℂ) (c : dual_algebraic_closure_Q), ψ (algebraMap dual_algebraic_closure_Q K c) = σ c := by
    intro ψ c
    have h := h_ideal_5 ψ (Polynomial.C c)
    simpa using h
  have psi_eq_aeval : ∀ ψ : K →ₐ[dual_algebraic_closure_Q⟮X.x⟯] ℂ, ψ X.x = T := by
    intro ψ
    have h := h_ideal_5 ψ Polynomial.X
    simpa using h
  have pred_trace := trace_eq_sum_embeddings ℂ (K := dual_algebraic_closure_Q⟮X.x⟯) (L := K)
    (x := (algebraMap K₀ K φ * Polynomial.aeval X.x q ^ m) ^ i)
  rw [← hp, RingHom.algebraMap_toAlgebra, hτ] at pred_trace
  simp only [map_pow, map_mul, h_ideal_5] at pred_trace
  have h_selector_def : p.eval₂ σ T = q.eval₂ σ T ^ (m * i) *
      ∑ ψ : K →ₐ[dual_algebraic_closure_Q⟮X.x⟯] ℂ, ψ (algebraMap K₀ K φ) ^ i := by
    rw [pred_trace, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ψ _ => ?_
    ring
  have v_le_bound_expr : ‖p.eval₂ σ T‖ ^ (2 / (m * i) : ℝ) / ‖q.eval₂ σ T‖ ^ 2 =
      ‖∑ ψ : K →ₐ[dual_algebraic_closure_Q⟮X.x⟯] ℂ, ψ (algebraMap K₀ K φ) ^ i‖ ^ (2 / (m * i) : ℝ) := by
    have hQ : 0 < ‖q.eval₂ σ T‖ := norm_pos_iff.2 hq
    rw [h_selector_def, norm_mul, norm_pow, Real.mul_rpow (by positivity) (norm_nonneg _),
      ← Real.rpow_natCast, ← Real.rpow_mul hQ.le]
    have h2 : ((m * i : ℕ) : ℝ) * (2 / (m * i)) = 2 := by push_cast; field_simp
    rw [h2, Real.rpow_two]
    exact mul_div_cancel_left₀ _ (by positivity)
  let ι : (K →ₐ[dual_algebraic_closure_Q⟮X.x⟯] ℂ) → {χ : padic_norm_bounds K₀ (σ.comp (algebraMap F dual_algebraic_closure_Q)) // χ.1 t = T} :=
    fun ψ => ⟨⟨(ψ : K →+* ℂ).comp (algebraMap K₀ K), by
      ext a
      simp only [RingHom.comp_apply]
      rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply F dual_algebraic_closure_Q K]
      exact h_compact_support_2 ψ _⟩, by
      simp only [RingHom.comp_apply]
      rw [ht]
      exact psi_eq_aeval ψ⟩
  have hinj : Function.Injective ι := by
    intro ψ₁ ψ₂ h
    have h' : ∀ a, ψ₁ (algebraMap K₀ K a) = ψ₂ (algebraMap K₀ K a) := fun a =>
      congrArg (fun χ : {χ : padic_norm_bounds K₀ (σ.comp (algebraMap F dual_algebraic_closure_Q)) // χ.1 t = T} =>
        χ.1.1 a) h
    let E : IntermediateField dual_algebraic_closure_Q K :=
      ((ψ₁ : K →+* ℂ).eqLocusField (ψ₂ : K →+* ℂ)).toIntermediateField fun c => by
        rw [RingHom.mem_eqLocusField]
        exact (h_compact_support_2 ψ₁ c).trans (h_compact_support_2 ψ₂ c).symm
    have hle : adjoin dual_algebraic_closure_Q (Set.range (algebraMap K₀ K)) ≤ E := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨a, rfl⟩
      exact RingHom.mem_eqLocusField.2 (h' a)
    rw [hadj] at hle
    ext y
    exact RingHom.mem_eqLocusField.1 (hle (IntermediateField.mem_top (x := y)))
  rw [v_le_bound_expr]
  calc ENNReal.ofReal (‖∑ ψ : K →ₐ[dual_algebraic_closure_Q⟮X.x⟯] ℂ, ψ (algebraMap K₀ K φ) ^ i‖ ^ (2 / (m * i) : ℝ))
      ≤ ∑ ψ : K →ₐ[dual_algebraic_closure_Q⟮X.x⟯] ℂ, ‖ψ (algebraMap K₀ K φ)‖ₑ ^ (2 / m : ℝ) :=
        norm_sum_pow_bound (fun ψ : K →ₐ[dual_algebraic_closure_Q⟮X.x⟯] ℂ => ψ (algebraMap K₀ K φ)) hm hi
    _ = ∑ χ ∈ Finset.univ.image ι, ‖χ.1.1 φ‖ₑ ^ (2 / m : ℝ) := by
        rw [Finset.sum_image (fun a _ b _ hab => hinj hab)]
        rfl
    _ ≤ _ := ENNReal.sum_le_tsum _

end scheme_prop_p

theorem scheme_prop_p : scheme_prop_p_2 := by
  intro _ F K₀ _ _ _ _ _ K _ _ _ _ _ _ _ _ X d hadj _ _ σ m i φ t q p hm hi ht hp
  unfold lindelof_integral
  refine MeasureTheory.lintegral_mono_ae ?_
  have h_ideal_membership_5 : MeasureTheory.volume {T : ℂ | IsAlgebraic ℚ T} = 0 :=
    (Algebraic.countable ℚ ℂ).measure_zero _
  have hae : ∀ᵐ T : ℂ, ¬IsAlgebraic ℚ T := MeasureTheory.ae_iff.2 (by simpa using h_ideal_membership_5)
  filter_upwards [hae] with T hT
  exact scheme_prop_p.eval_ratio_bound X hadj σ m i φ t q p hm hi ht hp T hT

end bounded_height_framework.scheme_height_bounds.Scheme
