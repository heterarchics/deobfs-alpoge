module
public import Proofs.shifted_box_lattice_injectivity

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open NumberField Height

private lemma prod_infinite_places_eq_prod_embeddings {K : Type*} [Field K] [NumberField K]
    (F : InfinitePlace K → ℝ) :
    ∏ w : InfinitePlace K, F w ^ w.mult = ∏ φ : K →+* ℂ, F (InfinitePlace.mk φ) := by
  classical
  rw [← Finset.prod_fiberwise Finset.univ InfinitePlace.mk (fun φ => F (InfinitePlace.mk φ))]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [Finset.prod_congr rfl (g := fun _ => F w)
      (fun φ hφ => by rw [(Finset.mem_filter.mp hφ).2]),
    Finset.prod_const, InfinitePlace.card_filter_mk_eq]

open scoped Classical in
private lemma fiber_card_equals_finrank {L L₁ : Type*} [Field L] [NumberField L] [Field L₁]
    [NumberField L₁] [Algebra L L₁] (φ : L →+* ℂ) :
    (Finset.univ.filter fun ψ : L₁ →+* ℂ => ψ.comp (algebraMap L L₁) = φ).card =
      Module.finrank L L₁ := by
  let : Algebra L ℂ := φ.toAlgebra
  rw [← AlgHom.card L L₁ ℂ, ← Finset.card_univ]
  refine (Finset.card_nbij (fun σ : L₁ →ₐ[L] ℂ => (σ : L₁ →+* ℂ)) (fun σ _ => ?_)
    AlgHom.coe_ringHom_injective.injOn (fun ψ hψ => ?_)).symm
  · simp [RingHom.algebraMap_toAlgebra]
  · have hψ' : ψ.comp (algebraMap L L₁) = φ := (Finset.mem_filter.mp hψ).2
    refine ⟨{ toRingHom := ψ, commutes' := fun r => ?_ }, Finset.mem_coe.mpr
      (Finset.mem_univ _), rfl⟩
    rw [RingHom.algebraMap_toAlgebra, ← hψ']
    rfl

private lemma prod_embeddings_restriction_power_gaussian_theta_transformations_2 {L L₁ : Type*} [Field L] [NumberField L] [Field L₁]
    [NumberField L₁] [Algebra L L₁] (G : (L →+* ℂ) → ℝ) :
    ∏ ψ : L₁ →+* ℂ, G (ψ.comp (algebraMap L L₁)) =
      (∏ φ : L →+* ℂ, G φ) ^ Module.finrank L L₁ := by
  classical
  rw [← Finset.prod_fiberwise Finset.univ (fun ψ : L₁ →+* ℂ => ψ.comp (algebraMap L L₁))
    (fun ψ => G (ψ.comp (algebraMap L L₁))), ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun φ _ => ?_
  rw [Finset.prod_congr rfl (g := fun _ => G φ)
      (fun ψ hψ => by rw [(Finset.mem_filter.mp hψ).2]),
    Finset.prod_const]
  congr 1
  convert fiber_card_equals_finrank (L₁ := L₁) φ

private lemma sup_norm_infinite_places_extension {L L₁ : Type*} [Field L] [NumberField L] [Field L₁]
    [NumberField L₁] [Algebra L L₁] {ι : Type*} (y : ι → L) :
    ∏ w : InfinitePlace L₁, (⨆ i, w (algebraMap L L₁ (y i))) ^ w.mult =
      (∏ v : InfinitePlace L, (⨆ i, v (y i)) ^ v.mult) ^ Module.finrank L L₁ := by
  rw [prod_infinite_places_eq_prod_embeddings (fun w => ⨆ i, w (algebraMap L L₁ (y i))),
    prod_infinite_places_eq_prod_embeddings (fun v => ⨆ i, v (y i))]
  simp only [InfinitePlace.apply]
  exact prod_embeddings_restriction_power_gaussian_theta_transformations_2 (fun φ => ⨆ i, ‖φ (y i)‖)

private lemma finrank_ring_of_integers_extension {L L₁ : Type*} [Field L] [NumberField L] [Field L₁]
    [NumberField L₁] [Algebra L L₁] :
    Module.finrank (𝓞 L) (𝓞 L₁) = Module.finrank L L₁ := by
  have h₁ := Module.finrank_mul_finrank' (R := ℤ) (S := 𝓞 L) (𝓞 L₁)
  have h₂ := Module.finrank_mul_finrank ℚ L L₁
  rw [RingOfIntegers.rank, RingOfIntegers.rank, ← h₂] at h₁
  exact (Nat.eq_of_mul_eq_mul_left Module.finrank_pos h₁)

private lemma prod_finite_places_extension {L L₁ : Type*} [Field L] [NumberField L] [Field L₁]
    [NumberField L₁] [Algebra L L₁] {ι : Type*} [Finite ι] {x : ι → 𝓞 L} (hx : x ≠ 0) :
    ∏ᶠ w : FinitePlace L₁, ⨆ i, w (algebraMap L L₁ (x i)) =
      (∏ᶠ v : FinitePlace L, ⨆ i, v (x i)) ^ Module.finrank L L₁ := by
  set x₁ : ι → 𝓞 L₁ := fun i => algebraMap (𝓞 L) (𝓞 L₁) (x i)
  have x_ne_zero_x : x₁ ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    exact Function.ne_iff.mpr ⟨i, fun h => hi
      (RingOfIntegers.algebraMap.injective L L₁ (by simpa [x₁] using h))⟩
  have h₀ := absNorm_mul_finprod_finitePlace_eq_one hx
  have h₁ := absNorm_mul_finprod_finitePlace_eq_one x_ne_zero_x
  have h_deformation : Ideal.span (Set.range x₁) =
      (Ideal.span (Set.range x)).map (algebraMap (𝓞 L) (𝓞 L₁)) := by
    rw [Ideal.map_span, ← Set.range_comp]
    rfl
  rw [h_deformation, Ideal.absNorm_algebraMap, finrank_ring_of_integers_extension] at h₁
  have hcoe : ∀ i, ((x₁ i : 𝓞 L₁) : L₁) = algebraMap L L₁ (x i) := fun i => rfl
  simp only [hcoe] at h₁
  push_cast at h₁
  rw [eq_inv_of_mul_eq_one_right h₁, eq_inv_of_mul_eq_one_right h₀, inv_pow]

private lemma mul_height_integral_extension {L L₁ : Type*} [Field L] [NumberField L] [Field L₁]
    [NumberField L₁] [Algebra L L₁] {ι : Type*} [Finite ι] (x : ι → 𝓞 L) :
    mulHeight (fun i => algebraMap L L₁ (x i)) =
      mulHeight (fun i => (x i : L)) ^ Module.finrank L L₁ := by
  by_cases hx : x = 0
  · subst hx
    simp
  have hxL : (fun i => (x i : L)) ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    exact Function.ne_iff.mpr ⟨i, by simpa using hi⟩
  have h_alg_map_ne_zero : (fun i => algebraMap L L₁ (x i)) ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hxL
    exact Function.ne_iff.mpr ⟨i, by simpa using hi⟩
  rw [NumberField.mulHeight_eq hxL, NumberField.mulHeight_eq h_alg_map_ne_zero, mul_pow,
    sup_norm_infinite_places_extension (fun i => (x i : L)), prod_finite_places_extension hx]

private lemma mul_height_extension_gaussian_theta_transformations {L L₁ : Type*} [Field L] [NumberField L] [Field L₁]
    [NumberField L₁] [Algebra L L₁] {ι : Type*} [Finite ι] (y : ι → L) :
    mulHeight (algebraMap L L₁ ∘ y) = mulHeight y ^ Module.finrank L L₁ := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  set n : ℕ := ∏ i, Algebra.natDenominator (y i)
  have halg : ∀ i, IsAlgebraic ℤ (y i) := fun i =>
    IsFractionRing.isAlgebraic_iff ℤ ℚ L |>.mpr (.of_finite ℚ (y i))
  have quadratic_form_real_part_nonnegativity : n ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => (halg i).natDenominator_ne_zero
  have hint : ∀ i, IsIntegral ℤ ((n : L) * y i) := fun i => by
    rw [← nsmul_eq_mul, ← Algebra.natDenominator_dvd_iff]
    exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  set x : ι → 𝓞 L := fun i => ⟨(n : L) * y i, hint i⟩
  have hc : (n : L) ≠ 0 := Nat.cast_ne_zero.mpr quadratic_form_real_part_nonnegativity
  have hc₁ : (n : L₁) ≠ 0 := Nat.cast_ne_zero.mpr quadratic_form_real_part_nonnegativity
  have hy : (fun i => (x i : L)) = (n : L) • y := rfl
  have hy₁ : (fun i => algebraMap L L₁ (x i)) = (n : L₁) • (algebraMap L L₁ ∘ y) := by
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply]
    rw [show ((x i : 𝓞 L) : L) = n * y i from rfl, map_mul, map_natCast]
  have key := mul_height_integral_extension (L₁ := L₁) x
  rwa [hy, hy₁, mulHeight_smul_eq_mulHeight _ hc, mulHeight_smul_eq_mulHeight _ hc₁] at key

theorem log_height_scales_by_finrank_assertion : log_height_scaling_frame_height_scaling := by
  intro L L₁ _ _ _ _ _ ι _ y
  rw [logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight, mul_height_extension_gaussian_theta_transformations,
    Real.log_pow]

end bounded_height_framework_2.gaussian_theta_transformations
