import Mathlib
import Proofs.normalized_log_height

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture.G

open NumberField Height IntermediateField

noncomputable section

namespace height_field_extension

theorem product_over_infinite_places_equals_embeddings {K : Type*} [Field K] [NumberField K] (f : InfinitePlace K → ℝ) :
    ∏ w : InfinitePlace K, f w ^ w.mult = ∏ φ : K →+* ℂ, f (InfinitePlace.mk φ) := by
  classical
  rw [← Finset.prod_fiberwise Finset.univ InfinitePlace.mk (fun φ => f (InfinitePlace.mk φ))]
  refine Finset.prod_congr rfl fun w _ => ?_
  have h : ∀ φ ∈ ({φ | InfinitePlace.mk φ = w} : Finset (K →+* ℂ)),
      f (InfinitePlace.mk φ) = f w := fun φ hφ => by rw [(Finset.mem_filter.mp hφ).2]
  rw [Finset.prod_congr rfl h, Finset.prod_const, InfinitePlace.card_filter_mk_eq]

open scoped Classical in
theorem ext_embeddings_count {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    (τ : K →+* ℂ) :
    ({σ : L →+* ℂ | σ.comp (algebraMap K L) = τ} : Finset (L →+* ℂ)).card = Module.finrank K L := by
  classical
  let _ : Algebra K ℂ := τ.toAlgebra
  rw [← AlgHom.card K L ℂ, ← Finset.card_univ]
  refine (Finset.card_nbij (fun σ : L →ₐ[K] ℂ => (σ : L →+* ℂ)) (fun σ _ => ?_)
    (fun σ _ σ' _ h => AlgHom.coe_ringHom_injective h) (fun ψ hψ => ?_)).symm
  · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    ext x
    simp [RingHom.algebraMap_toAlgebra]
  · simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hψ
    refine ⟨⟨ψ, fun x => ?_⟩, by simp, rfl⟩
    rw [RingHom.algebraMap_toAlgebra, ← hψ]
    rfl

theorem product_sup_norm_field_extension {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    {ι : Type*} [Fintype ι] (x : ι → K) :
    ∏ w : InfinitePlace L, (⨆ i, w (algebraMap K L (x i))) ^ w.mult =
      (∏ v : InfinitePlace K, (⨆ i, v (x i)) ^ v.mult) ^ Module.finrank K L := by
  classical
  rw [product_over_infinite_places_equals_embeddings (fun w : InfinitePlace L => ⨆ i, w (algebraMap K L (x i))),
    product_over_infinite_places_equals_embeddings (fun v : InfinitePlace K => ⨆ i, v (x i))]
  set g : (K →+* ℂ) → ℝ := fun τ => ⨆ i, InfinitePlace.mk τ (x i) with hg
  have h1 : ∀ σ : L →+* ℂ, (⨆ i, InfinitePlace.mk σ (algebraMap K L (x i))) =
      g (σ.comp (algebraMap K L)) := fun σ => by simp [hg, InfinitePlace.apply]
  simp only [h1]
  rw [← Finset.prod_fiberwise Finset.univ (fun σ : L →+* ℂ => σ.comp (algebraMap K L))
    (fun σ => g (σ.comp (algebraMap K L))), ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun τ _ => ?_
  have h : ∀ σ ∈ ({σ : L →+* ℂ | σ.comp (algebraMap K L) = τ} : Finset (L →+* ℂ)),
      g (σ.comp (algebraMap K L)) = g τ := fun σ hσ => by rw [(Finset.mem_filter.mp hσ).2]
  rw [Finset.prod_congr rfl h, Finset.prod_const]
  congr 1
  convert ext_embeddings_count (L := L) τ

theorem index_type_constructor {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    {ι : Type*} [Fintype ι] (a : ι → 𝓞 K) (ha : a ≠ 0) :
    mulHeight (fun i => algebraMap K L (a i)) = mulHeight (fun i => (a i : K)) ^
      Module.finrank K L := by
  classical
  set b : ι → 𝓞 L := fun i => algebraMap (𝓞 K) (𝓞 L) (a i) with b_def_3
  have hcoe : ∀ i, ((b i : 𝓞 L) : L) = algebraMap K L (a i) := fun i => rfl
  have hb : b ≠ 0 := by
    intro h
    apply ha
    funext i
    have h2 : ((b i : 𝓞 L) : L) = 0 := by rw [h]; rfl
    rw [hcoe] at h2
    exact_mod_cast (map_eq_zero_iff _ (algebraMap K L).injective).mp h2
  have haK : (fun i => (a i : K)) ≠ 0 := by
    intro h; apply ha; funext i; simpa using congrFun h i
  have hbL : (fun i => ((b i : 𝓞 L) : L)) ≠ 0 := by
    intro h; apply hb; funext i; simpa using congrFun h i
  have eK := NumberField.mulHeight_eq haK
  have eL := NumberField.mulHeight_eq hbL
  have abs_norm_prod_eq_one := absNorm_mul_finprod_finitePlace_eq_one ha
  have place_ideal := absNorm_mul_finprod_finitePlace_eq_one hb
  have h_deformation : Ideal.span (Set.range b) =
      (Ideal.span (Set.range a)).map (algebraMap (𝓞 K) (𝓞 L)) := by
    rw [Ideal.map_span, ← Set.range_comp]
    rfl
  have hnorm : (Ideal.span (Set.range b)).absNorm =
      (Ideal.span (Set.range a)).absNorm ^ Module.finrank K L := by
    rw [h_deformation, Ideal.absNorm_algebraMap,
      IsFractionRing.finrank_eq (𝓞 K) K (𝓞 L) L]
  rw [hnorm] at place_ideal
  push_cast at place_ideal
  have hinf := product_sup_norm_field_extension (L := L) (fun i => (a i : K))
  have e2 : (fun i => algebraMap K L (a i)) = (fun i => ((b i : 𝓞 L) : L)) := rfl
  rw [e2, eL, eK]
  simp only [hcoe]
  rw [hinf]
  set N : ℝ := ((Ideal.span (Set.range a)).absNorm : ℝ)
  set transcendence_rank_axioms_bundle := ∏ᶠ v : FinitePlace K, ⨆ i, v (a i : K)
  set symplectic_orbit_axioms_bundle := ∏ᶠ v : FinitePlace L, ⨆ i, v ((b i : 𝓞 L) : L)
  have h_norm_bound_7 : symplectic_orbit_axioms_bundle = transcendence_rank_axioms_bundle ^ Module.finrank K L := by
    have h3 : N ^ Module.finrank K L * transcendence_rank_axioms_bundle ^ Module.finrank K L = 1 := by
      rw [← mul_pow, abs_norm_prod_eq_one, one_pow]
    have hN : N ^ Module.finrank K L ≠ 0 := by
      intro h0; rw [h0, zero_mul] at h3; exact zero_ne_one h3
    exact mul_left_cancel₀ hN (place_ideal.trans h3.symm)
  have h_prod_eq : ∏ᶠ v : FinitePlace L, ⨆ i, v (algebraMap K L (a i)) = symplectic_orbit_axioms_bundle := by
    simp only [symplectic_orbit_axioms_bundle, hcoe]
  rw [h_prod_eq, h_norm_bound_7, mul_pow]

theorem mul_height_degree {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] {ι : Type*} [Fintype ι] (x : ι → K) :
    mulHeight (fun i => algebraMap K L (x i)) = mulHeight x ^ Module.finrank K L := by
  classical
  by_cases hx : x = 0
  · subst hx
    have : (fun i => algebraMap K L ((0 : ι → K) i)) = 0 := by funext i; simp
    rw [this, mulHeight_zero, mulHeight_zero, one_pow]
  obtain ⟨c, hc⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors (𝓞 K)) x
  choose a ha using hc
  have hc0 : algebraMap (𝓞 K) K (c : 𝓞 K) ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective (𝓞 K) K)]
    exact nonZeroDivisors.coe_ne_zero c
  have hax : (fun i => (a i : K)) = (algebraMap (𝓞 K) K (c : 𝓞 K)) • x := by
    funext i
    rw [Pi.smul_apply, smul_eq_mul, ← Algebra.smul_def]
    exact ha i
  have ha0 : a ≠ 0 := by
    intro h
    apply hx
    funext i
    have := congrFun hax i
    simp only [h, Pi.zero_apply, Pi.smul_apply, smul_eq_mul] at this
    have h0 : ((0 : 𝓞 K) : K) = 0 := rfl
    rw [h0] at this
    exact (mul_eq_zero.mp this.symm).resolve_left hc0
  have h_c0_ne_zero : algebraMap K L (algebraMap (𝓞 K) K (c : 𝓞 K)) ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap K L).injective).mpr hc0
  have h_alg_map_eq : (fun i => algebraMap K L (a i)) =
      (algebraMap K L (algebraMap (𝓞 K) K (c : 𝓞 K))) • (fun i => algebraMap K L (x i)) := by
    funext i
    have h5 := congrFun hax i
    simp only [Pi.smul_apply, smul_eq_mul] at h5
    rw [Pi.smul_apply, smul_eq_mul, ← map_mul, ← h5]
  have h1 := index_type_constructor (L := L) a ha0
  rw [h_alg_map_eq, hax, mulHeight_smul_eq_mulHeight _ h_c0_ne_zero, mulHeight_smul_eq_mulHeight _ hc0] at h1
  exact h1

theorem mul_height_one_field_extension {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] (x : K) :
    mulHeight₁ (algebraMap K L x) = mulHeight₁ x ^ Module.finrank K L := by
  rw [mulHeight₁_eq_mulHeight, mulHeight₁_eq_mulHeight, ← mul_height_degree]
  congr 1
  funext i
  fin_cases i <;> simp

theorem log_height_one_embedding_formula {K E : Type*} [Field K] [NumberField K] [Field E] [CharZero E] (ψ : K →+* E)
    (y : K) : weighted_sum_sieve_parameters_and_approximation (ψ y) = logHeight₁ y / (Module.finrank ℚ K : ℝ) := by
  set z := ψ y with z_def
  let psi_cast_compat : K →ₐ[ℚ] E := ψ.toRatAlgHom
  have hz : IsIntegral ℚ z := (Algebra.IsIntegral.isIntegral (R := ℚ) y).map psi_cast_compat
  have hle : ℚ⟮z⟯ ≤ psi_cast_compat.fieldRange := adjoin_simple_le_iff.mpr ⟨y, rfl⟩
  let e := AlgEquiv.ofInjectiveField psi_cast_compat
  have hle' : (ℚ⟮z⟯).toSubalgebra ≤ psi_cast_compat.range := by
    intro w hw
    obtain ⟨t, ht⟩ := AlgHom.mem_fieldRange.mp (hle hw)
    exact ⟨t, ht⟩
  let ρ : ℚ⟮z⟯ →+* K := e.symm.toAlgHom.toRingHom.comp (Subalgebra.inclusion hle').toRingHom
  have hρ : ρ (AdjoinSimple.gen ℚ z) = y := by
    change e.symm (Subalgebra.inclusion hle' (AdjoinSimple.gen ℚ z)) = y
    rw [AlgEquiv.symm_apply_eq]
    apply Subtype.ext
    rfl
  let _ : FiniteDimensional ℚ ℚ⟮z⟯ := adjoin.finiteDimensional hz
  let _ : NumberField ℚ⟮z⟯ := {}
  let _ : Algebra ℚ⟮z⟯ K := ρ.toAlgebra
  have : IsScalarTower ℚ ℚ⟮z⟯ K := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have hM : mulHeight₁ y = mulHeight₁ (AdjoinSimple.gen ℚ z) ^ Module.finrank ℚ⟮z⟯ K := by
    rw [← mul_height_one_field_extension]
    exact congrArg mulHeight₁ hρ.symm
  have total_coeff_degree := Module.finrank_mul_finrank ℚ ℚ⟮z⟯ K
  have hpos : 0 < mulHeight₁ (AdjoinSimple.gen ℚ z) := mulHeight₁_pos _
  have hm0 : (Module.finrank ℚ⟮z⟯ K : ℝ) ≠ 0 := by
    have := Module.finrank_pos (R := ℚ⟮z⟯) (M := K); positivity
  have transition_matrix_existence : (Module.finrank ℚ ℚ⟮z⟯ : ℝ) ≠ 0 := by
    have := Module.finrank_pos (R := ℚ) (M := ℚ⟮z⟯); positivity
  unfold weighted_sum_sieve_parameters_and_approximation absLogHeight₁ absMulHeight₁
  rw [dif_pos hz]
  show Real.log (mulHeight₁ (AdjoinSimple.gen ℚ z) ^ (Module.finrank ℚ ℚ⟮z⟯ : ℝ)⁻¹) = _
  rw [Real.log_rpow hpos, logHeight₁_eq_log_mulHeight₁, hM, Real.log_pow, ← total_coeff_degree]
  push_cast
  field_simp

end height_field_extension

theorem log_height_one_eq_degree_times : ∀ (F : Type) [Field F] [NumberField F] (x : F),
    Height.logHeight₁ x = (Module.finrank ℚ F : ℝ) * weighted_sum_sieve_parameters_and_approximation x := by
  intro F _ _ x
  have h := height_field_extension.log_height_one_embedding_formula (RingHom.id F) x
  have hd : (Module.finrank ℚ F : ℝ) ≠ 0 := by
    have := Module.finrank_pos (R := ℚ) (M := F); positivity
  rw [RingHom.id_apply] at h
  rw [h]
  field_simp

theorem invariant_under_embedding_height_bounds_and_derivations : ∀ (E F : Type) [Field E] [Field F] [CharZero E] [CharZero F]
    (φ : E →+* F) (x : E), weighted_sum_sieve_parameters_and_approximation (φ x) = weighted_sum_sieve_parameters_and_approximation x := by
  intro E F _ _ _ _ φ x
  by_cases hx : IsIntegral ℚ x
  · let _ : FiniteDimensional ℚ ℚ⟮x⟯ := adjoin.finiteDimensional hx
    let _ : NumberField ℚ⟮x⟯ := {}
    have h1 := height_field_extension.log_height_one_embedding_formula (algebraMap ℚ⟮x⟯ E) (AdjoinSimple.gen ℚ x)
    have h2 := height_field_extension.log_height_one_embedding_formula (φ.comp (algebraMap ℚ⟮x⟯ E)) (AdjoinSimple.gen ℚ x)
    rw [AdjoinSimple.algebraMap_gen] at h1
    rw [RingHom.comp_apply, AdjoinSimple.algebraMap_gen] at h2
    rw [h1, h2]
  · have h_phi_eval_eq : ¬ IsIntegral ℚ (φ x) := fun h =>
      hx ((isIntegral_algHom_iff φ.toRatAlgHom φ.injective).mp h)
    unfold weighted_sum_sieve_parameters_and_approximation absLogHeight₁ absMulHeight₁
    rw [dif_neg hx, dif_neg h_phi_eval_eq]

theorem log_height_normalized_invariant_under_embedding : ∀ (E F : Type) [Field E] [Field F] [NumberField E] [NumberField F]
    (φ : E →+* F) (ι : Type) [Fintype ι] (v : ι → E), v ≠ 0 →
      Height.logHeight (fun i => φ (v i)) / (Module.finrank ℚ F : ℝ) =
        Height.logHeight v / (Module.finrank ℚ E : ℝ) := by
  intro E F _ _ _ _ φ ι _ v _
  let _ : Algebra E F := φ.toAlgebra
  have : IsScalarTower ℚ E F := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have h := height_field_extension.mul_height_degree (L := F) v
  have total_coeff_degree := Module.finrank_mul_finrank ℚ E F
  have hm0 : (Module.finrank E F : ℝ) ≠ 0 := by
    have := Module.finrank_pos (R := E) (M := F); positivity
  have transition_matrix_existence : (Module.finrank ℚ E : ℝ) ≠ 0 := by
    have := Module.finrank_pos (R := ℚ) (M := E); positivity
  show Real.log (mulHeight (fun i => algebraMap E F (v i))) / _ = Real.log (mulHeight v) / _
  rw [h, Real.log_pow, ← total_coeff_degree]
  push_cast
  field_simp

end

end elliptic_torsion_conjecture.G
