import Proofs.finite_place_constraint_basis

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open NumberField NumberField.mixedEmbedding Matrix MeasureTheory
open bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions (mixed_embedding_additive_map mixed_embedding_additive_map_apply)
open scoped Classical Kronecker

namespace integral_lattice_basis_2

variable (F : Type) [Field F] [NumberField F] (n : ℕ)

def choose_basis_index_equiv_integral_lattice_basis : Module.Free.ChooseBasisIndex ℤ (𝓞 F) ≃ index F :=
  Fintype.equivOfCardEq (by
    rw [← Module.finrank_eq_card_chooseBasisIndex, RingOfIntegers.rank,
      ← NumberField.mixedEmbedding.finrank (K := F),
      Module.finrank_eq_card_basis (mixedEmbedding.stdBasis F)])

def std_basis_reindex_matrix : Matrix (index F) (index F) ℝ :=
  (mixedEmbedding.stdBasis F).toMatrix ((latticeBasis F).reindex (choose_basis_index_equiv_integral_lattice_basis F))

theorem det_abs_formula :
    |(std_basis_reindex_matrix F).det| = (2⁻¹ : ℝ) ^ InfinitePlace.nrComplexPlaces F * Real.sqrt |(discr F : ℝ)| := by
  have h := ZSpan.measure_fundamentalDomain ((latticeBasis F).reindex (choose_basis_index_equiv_integral_lattice_basis F))
    volume (mixedEmbedding.stdBasis F)
  rw [ZSpan.fundamentalDomain_reindex, volume_fundamentalDomain_latticeBasis,
    volume_fundamentalDomain_stdBasis, mul_one] at h
  have h2 := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_ofReal (abs_nonneg _)] at h2
  rw [std_basis_reindex_matrix, ← Module.Basis.det_apply, ← h2, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_inv, ENNReal.toReal_ofNat, ENNReal.coe_toReal, Real.coe_sqrt, coe_nnnorm,
    Int.norm_eq_abs]

theorem det_nonzero_integral_lattice_basis : (std_basis_reindex_matrix F).det ≠ 0 := by
  intro h
  have h1 := det_abs_formula F
  rw [h, abs_zero] at h1
  have hD : (0 : ℝ) < |(discr F : ℝ)| :=
    abs_pos.2 (by exact_mod_cast NumberField.discr_ne_zero (K := F))
  have h2 : 0 < (2⁻¹ : ℝ) ^ InfinitePlace.nrComplexPlaces F * Real.sqrt |(discr F : ℝ)| :=
    mul_pos (pow_pos (by norm_num) _) (Real.sqrt_pos.2 hD)
  linarith

def integral_basis_vector (p : index F × Fin n) : index F × Fin n → ℝ :=
  mixed_embedding_additive_map F n (Pi.single p.2 (integralBasis F ((choose_basis_index_equiv_integral_lattice_basis F).symm p.1)))

theorem integral_basis_matrix_kronecker :
    Matrix.of (integral_basis_vector F n) = (std_basis_reindex_matrix F)ᵀ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ) := by
  ext ⟨τ, k⟩ ⟨τ', k'⟩
  simp only [Matrix.of_apply, integral_basis_vector, mixed_embedding_additive_map_apply, Matrix.kroneckerMap_apply,
    Matrix.transpose_apply, Matrix.one_apply, std_basis_reindex_matrix, Module.Basis.toMatrix_apply,
    Module.Basis.reindex_apply, latticeBasis_apply, Pi.single_apply]
  by_cases h : k' = k
  · subst h
    simp
  · simp [h, Ne.symm h]

theorem integral_basis_matrix_det : (Matrix.of (integral_basis_vector F n)).det = (std_basis_reindex_matrix F).det ^ n := by
  rw [integral_basis_matrix_kronecker, det_kronecker, det_transpose, det_one, one_pow, mul_one, Fintype.card_fin]

def integral_lattice_basis : Module.Basis (index F × Fin n) ℝ (index F × Fin n → ℝ) :=
  (Pi.basisFun ℝ _).map (Matrix.toLinearEquiv' (Matrix.of (integral_basis_vector F n))ᵀ
    (Matrix.invertibleOfIsUnitDet _ (by
      rw [det_transpose, integral_basis_matrix_det]
      exact (pow_ne_zero _ (det_nonzero_integral_lattice_basis F)).isUnit)))

theorem integral_lattice_basis_eq_vector (p : index F × Fin n) : integral_lattice_basis F n p = integral_basis_vector F n p := by
  rw [integral_lattice_basis, Module.Basis.map_apply, Pi.basisFun_apply]
  change Matrix.toLin' (Matrix.of (integral_basis_vector F n))ᵀ (Pi.single p 1) = _
  rw [Matrix.toLin'_apply, Matrix.mulVec_single_one]
  simp

theorem integral_lattice_covolume :
    ZLattice.covolume (Submodule.span ℤ (Set.range (integral_lattice_basis F n))) = |(std_basis_reindex_matrix F).det| ^ n := by
  rw [ZLattice.covolume_eq_measure_fundamentalDomain _ volume
    (ZSpan.isAddFundamentalDomain (integral_lattice_basis F n) volume), ZSpan.volume_real_fundamentalDomain]
  have h : Matrix.of ⇑(integral_lattice_basis F n) = Matrix.of (integral_basis_vector F n) := by
    ext p q
    rw [Matrix.of_apply, Matrix.of_apply, integral_lattice_basis_eq_vector]
  rw [h, integral_basis_matrix_det, abs_pow]

def algebra_to_lattice_map : (Fin n → 𝓞 F) →ₗ[ℤ] (index F × Fin n → ℝ) :=
  ((mixed_embedding_additive_map F n).comp ((algebraMap (𝓞 F) F).toAddMonoidHom.compLeft (Fin n))).toIntLinearMap

theorem algebra_to_lattice_map_apply (y : Fin n → 𝓞 F) :
    algebra_to_lattice_map F n y = mixed_embedding_additive_map F n fun k => algebraMap (𝓞 F) F (y k) := rfl

omit [NumberField F] in
theorem algebra_map_single (k : Fin n) (x : 𝓞 F) :
    (fun j => algebraMap (𝓞 F) F ((Pi.single k x : Fin n → 𝓞 F) j)) =
      Pi.single k (algebraMap (𝓞 F) F x) := by
  funext j
  by_cases h : j = k
  · subst h; simp
  · simp [h]

theorem algebra_to_lattice_range :
    LinearMap.range (algebra_to_lattice_map F n) = Submodule.span ℤ (Set.range (integral_lattice_basis F n)) := by
  apply le_antisymm
  · rintro _ ⟨y, rfl⟩
    let unit_submodule_one := Pi.basis fun _ : Fin n => RingOfIntegers.basis F
    rw [← unit_submodule_one.sum_repr y, map_sum]
    refine Submodule.sum_mem _ fun q _ => ?_
    rw [map_smul]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨(choose_basis_index_equiv_integral_lattice_basis F q.2, q.1), ?_⟩)
    rw [integral_lattice_basis_eq_vector, integral_basis_vector, algebra_to_lattice_map_apply, Pi.basis_apply, algebra_map_single,
      Equiv.symm_apply_apply, integralBasis_apply]
  · rw [Submodule.span_le]
    rintro _ ⟨p, rfl⟩
    refine ⟨Pi.single p.2 (RingOfIntegers.basis F ((choose_basis_index_equiv_integral_lattice_basis F).symm p.1)), ?_⟩
    rw [integral_lattice_basis_eq_vector, integral_basis_vector, algebra_to_lattice_map_apply, algebra_map_single, integralBasis_apply]

theorem injective_integral_lattice_basis : Function.Injective (mixed_embedding_additive_map F n) := by
  refine (injective_iff_map_eq_zero (mixed_embedding_additive_map F n)).2 fun z hz => ?_
  funext k
  have bilinear_sum_eq : mixedEmbedding F (z k) = 0 := by
    apply (mixedEmbedding.stdBasis F).repr.injective
    ext τ
    have := congrFun hz (τ, k)
    simpa [mixed_embedding_additive_map_apply] using this
  simpa using (map_eq_zero_iff _ (mixedEmbedding F).injective).1 bilinear_sum_eq

theorem lattice_span_as_add_subgroup :
    (Submodule.span ℤ (Set.range (integral_lattice_basis F n))).toAddSubgroup =
      (integral_vectors_add_subgroup F n).map (mixed_embedding_additive_map F n) := by
  rw [← algebra_to_lattice_range]
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨fun k => algebraMap (𝓞 F) F (x k), fun k => (x k).isIntegral_coe, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨fun k => ⟨z k, hz k⟩, rfl⟩

end integral_lattice_basis_2

open integral_lattice_basis_2 in
theorem integral_subgroup_lattice_bound_holds : integral_lattice_basis_2 := by
  intro F _ _ n Λ N hN hle hden
  set L₀ := Submodule.span ℤ (Set.range (integral_lattice_basis F n)) with l_nonneg
  set L := (Λ.map (mixed_embedding_additive_map F n)).toIntSubmodule with hL
  have h_le_4 : L₀ ≤ L := by
    intro y hy
    have hy' : y ∈ L₀.toAddSubgroup := hy
    rw [l_nonneg, lattice_span_as_add_subgroup] at hy'
    exact AddSubgroup.map_mono hle hy'
  have hmul : ∀ y ∈ L, (N : ℤ) • y ∈ L₀ := by
    rintro _ ⟨z, hz, rfl⟩
    have h : (N : ℤ) • mixed_embedding_additive_map F n z ∈ L₀.toAddSubgroup := by
      rw [l_nonneg, lattice_span_as_add_subgroup, ← map_zsmul]
      refine ⟨(N : ℤ) • z, fun k => ?_, rfl⟩
      simpa [Pi.smul_apply, zsmul_eq_mul] using hden z hz k
    exact h
  have : DiscreteTopology L := by
    refine DiscreteTopology.of_continuous_injective
      (f := fun y : L => (⟨(N : ℤ) • (y : index F × Fin n → ℝ), hmul y y.2⟩ : L₀))
      ((continuous_const_smul _).comp continuous_subtype_val |>.subtype_mk _) ?_
    intro y y' h
    have h' : (N : ℤ) • (y : index F × Fin n → ℝ) = (N : ℤ) • (y' : index F × Fin n → ℝ) :=
      congrArg Subtype.val h
    exact Subtype.ext (smul_right_injective _ (by exact_mod_cast hN.ne') h')
  have : IsZLattice ℝ L := ⟨by
    refine eq_top_iff.2 ?_
    rw [← (IsZLattice.span_top : Submodule.span ℝ (L₀ : Set (index F × Fin n → ℝ)) = ⊤)]
    exact Submodule.span_mono h_le_4⟩
  refine ⟨L, inferInstance, inferInstance, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨z, hz, rfl⟩
  · have hrel : L₀.toAddSubgroup.relIndex L.toAddSubgroup =
        ((integral_vectors_add_subgroup F n).addSubgroupOf Λ).index := by
      rw [lattice_span_as_add_subgroup]
      exact AddSubgroup.relIndex_map_map_of_injective _ _ (injective_integral_lattice_basis F n)
    have hcov := ZLattice.covolume_div_covolume_eq_relIndex L₀ L h_le_4
    rw [hrel, div_eq_iff (ZLattice.covolume_pos L volume).ne'] at hcov
    rw [mul_comm, ← hcov, integral_lattice_covolume, det_abs_formula]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    exact mul_le_of_le_one_left (Real.sqrt_nonneg _) (pow_le_one₀ (by norm_num) (by norm_num))

end bounded_height_framework.witt_vector_valuation_filtration

end

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open NumberField Matrix

namespace integrality_statement

variable {F : Type} [Field F] [NumberField F]

theorem integral_implies_finite_place_le_one (w : FinitePlace F) {u : F} (hu : IsIntegral ℤ u) : w u ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq]
  exact FinitePlace.norm_le_one F (FinitePlace.maximalIdeal w) (⟨u, hu⟩ : 𝓞 F)

theorem finite_place_le_one_implies_integral {u : F} (hu : ∀ w : FinitePlace F, w u ≤ 1) :
    IsIntegral ℤ u := by
  obtain ⟨a, rfl⟩ := IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one F u
    fun v => by
      have h := hu (FinitePlace.mk v)
      rw [FinitePlace.mk_apply, FinitePlace.norm_embedding', NNReal.coe_le_one] at h
      exact (WithZeroMulInt.toNNReal_le_one_iff
        (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v)).1 h
  exact RingOfIntegers.isIntegral_coe a

theorem nat_cast_submodule_le_one (w : FinitePlace F) (n : ℕ) : w (n : F) ≤ 1 := by
  simpa using integral_implies_finite_place_le_one w (isIntegral_algebraMap (R := ℤ) (A := F) (x := (n : ℤ)))

theorem finite_place_sum_le_one_finite_place_integral_bounds {κ : Type} (w : FinitePlace F) (t : Finset κ) (f : κ → F)
    (hf : ∀ j ∈ t, w (f j) ≤ 1) : w (∑ j ∈ t, f j) ≤ 1 := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert j t hj ih =>
    rw [Finset.sum_insert hj]
    refine (FinitePlace.add_le w _ _).trans (max_le (hf j (Finset.mem_insert_self j t)) ?_)
    exact ih fun i hi => hf i (Finset.mem_insert_of_mem hi)

theorem exists_common_denominator_for_finite_set_integrality_finite_place_equivalence (t : Finset F) :
    ∃ N : ℕ, 0 < N ∧ ∀ x ∈ t, IsIntegral ℤ ((N : F) * x) := by
  obtain ⟨y, hy, h⟩ := exists_integral_multiples ℤ ℚ t
  refine ⟨y.natAbs, Int.natAbs_pos.2 hy, fun x hx => ?_⟩
  have hyx : IsIntegral ℤ ((y : F) * x) := by simpa [zsmul_eq_mul] using h x hx
  rcases Int.natAbs_eq y with e | e
  · rw [e] at hyx
    simpa using hyx
  · rw [e] at hyx
    simpa using hyx.neg

omit [NumberField F] in
theorem left_inverse_of_injective_matrix {ι : Type} [Fintype ι] [DecidableEq ι] {s : ℕ} (V : Matrix ι (Fin s) F)
    (hV : Function.Injective V.mulVec) : ∃ U : Matrix (Fin s) ι F, ∀ a, U *ᵥ (V *ᵥ a) = a := by
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (Matrix.toLin' V)
    (LinearMap.ker_eq_bot.2 fun x y h => hV (by simpa [Matrix.toLin'_apply] using h))
  refine ⟨LinearMap.toMatrix' g, fun a => ?_⟩
  rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
  simpa [Matrix.toLin'_apply] using LinearMap.congr_fun hg a

theorem scaled_matrix_vector_product_bounded {ι : Type} [Fintype ι] [DecidableEq ι] {s : ℕ}
    {V : Matrix ι (Fin s) F} {Φ : FinitePlace F → Matrix ι ι F} {S : Finset (FinitePlace F)}
    (hst : admissibility_condition_witt_vector_valuation_filtration_3 V Φ S) {N : ℕ} (hN : ∀ w ∈ S, ∀ i j, IsIntegral ℤ ((N : F) * (Φ w)⁻¹ i j))
    {a : Fin s → F} (ha : a ∈ finite_place_constraint_set V Φ) (w : FinitePlace F) (l : ι) :
    w ((N : F) * (V *ᵥ a) l) ≤ 1 := by
  have ha' : ∀ (w : FinitePlace F) l, w (((Φ w * V) *ᵥ a) l) ≤ 1 := ha
  obtain ⟨det_bound_divisibility, -, hS⟩ := hst.2 w
  by_cases hw : w ∈ S
  · have e : V *ᵥ a = (Φ w)⁻¹ *ᵥ ((Φ w * V) *ᵥ a) := by
      rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
        Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 det_bound_divisibility), Matrix.one_mul]
    have hb : ∀ j, w (((Φ w * V) *ᵥ a) j) ≤ 1 := ha' w
    rw [e]
    generalize (Φ w * V) *ᵥ a = b at hb ⊢
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine finite_place_sum_le_one_finite_place_integral_bounds w _ _ fun j _ => ?_
    rw [← mul_assoc, map_mul]
    simpa using mul_le_mul (integral_implies_finite_place_le_one w (hN w hw l j)) (hb j) (apply_nonneg w _)
      zero_le_one
  · have h1 := ha' w l
    rw [hS hw, Matrix.one_mul] at h1
    rw [map_mul]
    simpa using mul_le_mul (nat_cast_submodule_le_one w N) h1 (apply_nonneg w _) zero_le_one

end integrality_statement

open integrality_statement in
theorem main_integral_finite_place_equivalence : integrality_statement := by
  intro F ι _ _ _ _ s V Φ S hst
  classical
  obtain ⟨U, hU⟩ := left_inverse_of_injective_matrix V hst.1
  obtain ⟨N, valuation_bound_submodule_2, hN⟩ := exists_common_denominator_for_finite_set_integrality_finite_place_equivalence
    (Finset.univ.image (fun p : Fin s × ι => U p.1 p.2) ∪
      S.biUnion fun w => Finset.univ.image fun p : ι × ι => (Φ w)⁻¹ p.1 p.2)
  refine ⟨N * N, Nat.mul_pos valuation_bound_submodule_2 valuation_bound_submodule_2, fun a ha k => ?_⟩
  have main_result_instance_witt_vector_weight_filtration : ∀ l, IsIntegral ℤ ((N : F) * (V *ᵥ a) l) := fun l =>
    finite_place_le_one_implies_integral fun w => scaled_matrix_vector_product_bounded hst
      (fun w hw i j => hN _ (Finset.mem_union_right _ (Finset.mem_biUnion.2
        ⟨w, hw, Finset.mem_image.2 ⟨(i, j), Finset.mem_univ _, rfl⟩⟩))) ha w l
  have h_upper_bound_2 : ∀ l, IsIntegral ℤ ((N : F) * U k l) := fun l =>
    hN _ (Finset.mem_union_left _ (Finset.mem_image.2 ⟨(k, l), Finset.mem_univ _, rfl⟩))
  have e : ((N * N : ℕ) : F) * a k = ∑ l, ((N : F) * U k l) * ((N : F) * (V *ᵥ a) l) := by
    conv_lhs => rw [← hU a]
    generalize V *ᵥ a = b
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Nat.cast_mul]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [e]
  exact IsIntegral.sum _ fun l _ => (h_upper_bound_2 l).mul (main_result_instance_witt_vector_weight_filtration l)

end bounded_height_framework.witt_vector_valuation_filtration

end

namespace bounded_height_framework.witt_vector_valuation_filtration
open NumberField Module

private lemma log_discriminant_nonneg_ideal_power_valuation_bounds_3 (F : Type) [Field F] [NumberField F] :
    0 ≤ Real.log |(NumberField.discr F : ℝ)| := by
  apply Real.log_nonneg
  have h : (1 : ℤ) ≤ |NumberField.discr F| := Int.one_le_abs (NumberField.discr_ne_zero F)
  rw [← Int.cast_abs]
  exact_mod_cast h

private lemma log_two_n_sq_pow_two_n_bound {n : ℕ} (hn : 0 < n) :
    Real.log (2 * n * n * 2 ^ n) ≤ 2 * n + 1 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; norm_num at this ⊢; linarith
  have h2' : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have log_le_log_height : Real.log n ≤ n / 2 - 1 + Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < n / 2 by positivity)
    rw [Real.log_div hn'.ne' (by norm_num)] at h
    linarith
  have exp_nilpotent_intertiner : Real.log (2 * n * n * 2 ^ n) =
      Real.log 2 + Real.log n + Real.log n + n * Real.log 2 := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) hn'.ne',
      Real.log_mul (by norm_num) hn'.ne', Real.log_pow]
  rw [exp_nilpotent_intertiner]
  nlinarith

theorem number_field_discriminant_inequality : dimension_discriminant_inequality := by
  intro F _ _ n m hn hnm
  set d : ℝ := ((finrank ℚ F : ℕ) : ℝ) with d_finrank
  set discr_log_bound_height_bound_monomial_system : ℝ := Real.log |(NumberField.discr F : ℝ)| with h_log_d_le_e
  have hd : (1 : ℝ) ≤ d := by
    have : 0 < finrank ℚ F := finrank_pos
    rw [d_finrank]; exact_mod_cast this
  have log_le_id : 0 ≤ Real.log d := Real.log_nonneg hd
  have hD : 0 ≤ discr_log_bound_height_bound_monomial_system := log_discriminant_nonneg_ideal_power_valuation_bounds_3 F
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnm' : (n : ℝ) ≤ m := by exact_mod_cast hnm
  have height_product_bound_height_invariance_and_dependence := log_two_n_sq_pow_two_n_bound hn
  have hK : (n : ℝ) * Real.log (2 * n * n * 2 ^ n) ≤ 2 * ((m : ℝ) + 1) ^ 2 := by
    have : (n : ℝ) * Real.log (2 * n * n * 2 ^ n) ≤ n * (2 * n + 1) :=
      mul_le_mul_of_nonneg_left height_product_bound_height_invariance_and_dependence (by linarith)
    nlinarith
  have hA : (n : ℝ) / 2 * discr_log_bound_height_bound_monomial_system ≤ 2 * ((m : ℝ) + 1) ^ 2 * discr_log_bound_height_bound_monomial_system :=
    mul_le_mul_of_nonneg_right (by nlinarith) hD
  have hB : d * ((n : ℝ) * Real.log (2 * n * n * 2 ^ n)) ≤ d * (2 * ((m : ℝ) + 1) ^ 2) :=
    mul_le_mul_of_nonneg_left hK (by linarith)
  have hC : 0 ≤ 2 * ((m : ℝ) + 1) ^ 2 * (d * Real.log d) := by positivity
  have hrhs : d * (2 * ((m : ℝ) + 1) ^ 2 * bounded_height_framework.algebraic_number_theory_minkowski.height_offset F) =
      d * (2 * ((m : ℝ) + 1) ^ 2) + 2 * ((m : ℝ) + 1) ^ 2 * (d * Real.log d) +
        2 * ((m : ℝ) + 1) ^ 2 * discr_log_bound_height_bound_monomial_system := by
    simp only [bounded_height_framework.algebraic_number_theory_minkowski.height_offset, bounded_height_framework.algebraic_number_theory_minkowski.normalized_log_discriminant_algebraic_number_theory_minkowski]
    rw [← d_finrank, ← h_log_d_le_e]
    field_simp
  rw [hrhs]
  linarith

end bounded_height_framework.witt_vector_valuation_filtration

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open NumberField Module Matrix
open scoped Classical

namespace subgroup_index_valuation_bound

variable {F ι : Type} [Field F] [NumberField F] [Fintype ι] {n : ℕ}

theorem unit_vector_valuation_bound {M : Matrix ι (Fin n) F} {Φ : FinitePlace F → Matrix ι ι F}
    (hunit : ∀ k, Pi.single k 1 ∈ finite_place_constraint_set M Φ) (w : FinitePlace F) (i : ι)
    (l : Fin n) : w ((Φ w * M) i l) ≤ 1 := by
  have h := hunit l w i
  simpa [mulVec_single_one] using h

variable [DecidableEq ι]

omit [NumberField F] in
theorem index_nonzero_subgroup {G G' : AddSubgroup (Fin n → F)} (hle : G' ≤ G)
    (kernel_nonzero : ((integral_vectors_add_subgroup F n).addSubgroupOf G).index ≠ 0) :
    ((integral_vectors_add_subgroup F n).addSubgroupOf G').index ≠ 0 :=
  fun h => kernel_nonzero (AddSubgroup.relIndex_eq_zero_of_le_right hle h)

theorem index_lower_bound_subgroup_index_valuation_bound (h_fiber_bound : finite_place_valuation_properties) (hfin : subgroup_chain_property)
    (sieve_exists : index_lower_bound_from_place_witt_vector_valuation_filtration_3_2) (h_finite_place_bounds : index_multiplicativity) {M : Matrix ι (Fin n) F}
    {Φ : FinitePlace F → Matrix ι ι F} {S : Finset (FinitePlace F)} (hst : admissibility_condition_witt_vector_valuation_filtration_3 M Φ S)
    (hunit : ∀ k, Pi.single k 1 ∈ finite_place_constraint_set M Φ) (G : AddSubgroup (Fin n → F))
    (hG : (G : Set (Fin n → F)) = finite_place_constraint_set M Φ) (o : FinitePlace F → ℝ) :
    ∀ T : Finset (FinitePlace F),
      (∀ w ∈ T, ∀ τ : Fin n → ι, w ((Φ w * M).submatrix τ id).det ≤ Real.exp (o w)) →
      ∀ G' : AddSubgroup (Fin n → F), (G' : Set (Fin n → F)) = bounded_set_for_places M Φ T →
        Real.exp (-∑ w ∈ T, o w) ≤ ((integral_vectors_add_subgroup F n).addSubgroupOf G').index := by
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro _ G' hG'
    obtain ⟨_, hle', kernel_nonzero⟩ := hfin F ι n M Φ S ∅ G G' hst hunit hG hG'
    have h1 : (1 : ℝ) ≤ ((integral_vectors_add_subgroup F n).addSubgroupOf G').index := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (index_nonzero_subgroup hle' kernel_nonzero)
    simpa using h1
  | insert w T hw ih =>
    intro ho G₃ g3_exists
    obtain ⟨G₁, hG₁⟩ := (h_fiber_bound F ι n M Φ T).2
    obtain ⟨G₂, hG₂⟩ := (h_fiber_bound F ι n M Φ {w}).2
    have h₁ := ih (fun v boolean_component_weight => ho v (Finset.mem_insert_of_mem boolean_component_weight)) G₁ hG₁
    have h₂ := sieve_exists F ι n M Φ G₂ w (o w) hG₂ hst.1 (hst.2 w).1 (unit_vector_valuation_bound hunit w)
      (ho w (Finset.mem_insert_self w T))
    obtain ⟨_, hle', kernel_nonzero⟩ := hfin F ι n M Φ S (insert w T) G G₃ hst hunit hG g3_exists
    have h₃ := h_finite_place_bounds F ι n M Φ T w G₁ G₂ G₃ hw (fun v _ => unit_vector_valuation_bound hunit v) hG₁ hG₂
      g3_exists (index_nonzero_subgroup hle' kernel_nonzero)
    have h₃' : (((integral_vectors_add_subgroup F n).addSubgroupOf G₁).index : ℝ) *
        ((integral_vectors_add_subgroup F n).addSubgroupOf G₂).index ≤ ((integral_vectors_add_subgroup F n).addSubgroupOf G₃).index := by
      exact_mod_cast h₃
    rw [Finset.sum_insert hw, neg_add, Real.exp_add, mul_comm]
    exact (mul_le_mul h₁ h₂ (Real.exp_pos _).le (Nat.cast_nonneg _)).trans h₃'

end subgroup_index_valuation_bound

open subgroup_index_valuation_bound in
theorem lattice_bound_derivation_witt_vector_valuation_filtration_3_3 : subgroup_index_valuation_bound := by
  intro hden h_fiber_bound hfin sieve_exists h_finite_place_bounds hcov F ι _ _ _ _ n M Φ S hst hunit T o ho
  obtain ⟨⟨G, hG⟩, G', hG'⟩ := h_fiber_bound F ι n M Φ T
  obtain ⟨N, hN, h_is_integral_4⟩ := hden F ι n M Φ S hst
  obtain ⟨hint, hle', kernel_nonzero⟩ := hfin F ι n M Φ S T G G' hst hunit hG hG'
  obtain ⟨L, hdisc, h_det_bound, hmem, hvol⟩ := hcov F n G N hN (hint.trans hle')
    (fun a ha k => h_is_integral_4 a (hG ▸ ha) k)
  refine ⟨L, hdisc, h_det_bound, fun y hy => ?_, ?_⟩
  · obtain ⟨z, hz, rfl⟩ := hmem y hy
    exact ⟨z, hG ▸ hz, rfl⟩
  · have hloc := index_lower_bound_subgroup_index_valuation_bound h_fiber_bound hfin sieve_exists h_finite_place_bounds hst hunit G hG o T ho G' hG'
    have hmono : (((integral_vectors_add_subgroup F n).addSubgroupOf G').index : ℝ) ≤
        ((integral_vectors_add_subgroup F n).addSubgroupOf G).index := by
      exact_mod_cast AddSubgroup.relIndex_le_of_le_right hle' kernel_nonzero
    have hpos := ZLattice.covolume_pos L
    have hs := Real.exp_pos (∑ w ∈ T, o w)
    have key : ZLattice.covolume L * Real.exp (-∑ w ∈ T, o w) ≤
        Real.sqrt |(NumberField.discr F : ℝ)| ^ n :=
      (mul_le_mul_of_nonneg_left (hloc.trans hmono) hpos.le).trans hvol
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ hs] at key
    exact key

end bounded_height_framework.witt_vector_valuation_filtration

end
