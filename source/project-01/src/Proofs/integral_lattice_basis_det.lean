import Proofs.lattice_basis_filtration

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration
open NumberField NumberField.mixedEmbedding Matrix MeasureTheory
open bounded_height_framework_2.diophantine_approximation_bounds_2.height_and_lattice_definitions (map_matrix_entries mixed_embedding_additive_map_apply)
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

def lattice_basis_vector (p : index F × Fin n) : index F × Fin n → ℝ :=
  map_matrix_entries F n (Pi.single p.2 (integralBasis F ((choose_basis_index_equiv_integral_lattice_basis F).symm p.1)))

theorem lattice_basis_matrix_identity :
    Matrix.of (lattice_basis_vector F n) = (std_basis_reindex_matrix F)ᵀ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ) := by
  ext ⟨τ, k⟩ ⟨τ', k'⟩
  simp only [Matrix.of_apply, lattice_basis_vector, mixed_embedding_additive_map_apply, Matrix.kroneckerMap_apply,
    Matrix.transpose_apply, Matrix.one_apply, std_basis_reindex_matrix, Module.Basis.toMatrix_apply,
    Module.Basis.reindex_apply, latticeBasis_apply, Pi.single_apply]
  by_cases h : k' = k
  · subst h
    simp
  · simp [h, Ne.symm h]

theorem lattice_basis_matrix_det : (Matrix.of (lattice_basis_vector F n)).det = (std_basis_reindex_matrix F).det ^ n := by
  rw [lattice_basis_matrix_identity, det_kronecker, det_transpose, det_one, one_pow, mul_one, Fintype.card_fin]

def integral_lattice_basis : Module.Basis (index F × Fin n) ℝ (index F × Fin n → ℝ) :=
  (Pi.basisFun ℝ _).map (Matrix.toLinearEquiv' (Matrix.of (lattice_basis_vector F n))ᵀ
    (Matrix.invertibleOfIsUnitDet _ (by
      rw [det_transpose, lattice_basis_matrix_det]
      exact (pow_ne_zero _ (det_nonzero_integral_lattice_basis F)).isUnit)))

theorem lattice_basis_apply (p : index F × Fin n) : integral_lattice_basis F n p = lattice_basis_vector F n p := by
  rw [integral_lattice_basis, Module.Basis.map_apply, Pi.basisFun_apply]
  change Matrix.toLin' (Matrix.of (lattice_basis_vector F n))ᵀ (Pi.single p 1) = _
  rw [Matrix.toLin'_apply, Matrix.mulVec_single_one]
  simp

theorem lattice_covolume :
    ZLattice.covolume (Submodule.span ℤ (Set.range (integral_lattice_basis F n))) = |(std_basis_reindex_matrix F).det| ^ n := by
  rw [ZLattice.covolume_eq_measure_fundamentalDomain _ volume
    (ZSpan.isAddFundamentalDomain (integral_lattice_basis F n) volume), ZSpan.volume_real_fundamentalDomain]
  have h : Matrix.of ⇑(integral_lattice_basis F n) = Matrix.of (lattice_basis_vector F n) := by
    ext p q
    rw [Matrix.of_apply, Matrix.of_apply, lattice_basis_apply]
  rw [h, lattice_basis_matrix_det, abs_pow]

def algebra_to_lattice_map : (Fin n → 𝓞 F) →ₗ[ℤ] (index F × Fin n → ℝ) :=
  ((map_matrix_entries F n).comp ((algebraMap (𝓞 F) F).toAddMonoidHom.compLeft (Fin n))).toIntLinearMap

theorem algebra_to_lattice_map_apply (y : Fin n → 𝓞 F) :
    algebra_to_lattice_map F n y = map_matrix_entries F n fun k => algebraMap (𝓞 F) F (y k) := rfl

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
    rw [lattice_basis_apply, lattice_basis_vector, algebra_to_lattice_map_apply, Pi.basis_apply, algebra_map_single,
      Equiv.symm_apply_apply, integralBasis_apply]
  · rw [Submodule.span_le]
    rintro _ ⟨p, rfl⟩
    refine ⟨Pi.single p.2 (RingOfIntegers.basis F ((choose_basis_index_equiv_integral_lattice_basis F).symm p.1)), ?_⟩
    rw [lattice_basis_apply, lattice_basis_vector, algebra_to_lattice_map_apply, algebra_map_single, integralBasis_apply]

theorem injective_integral_lattice_basis : Function.Injective (map_matrix_entries F n) := by
  refine (injective_iff_map_eq_zero (map_matrix_entries F n)).2 fun z hz => ?_
  funext k
  have bilinear_sum_eq : mixedEmbedding F (z k) = 0 := by
    apply (mixedEmbedding.stdBasis F).repr.injective
    ext τ
    have := congrFun hz (τ, k)
    simpa [mixed_embedding_additive_map_apply] using this
  simpa using (map_eq_zero_iff _ (mixedEmbedding F).injective).1 bilinear_sum_eq

theorem lattice_span_as_add_subgroup :
    (Submodule.span ℤ (Set.range (integral_lattice_basis F n))).toAddSubgroup =
      (integral_vectors_add_subgroup F n).map (map_matrix_entries F n) := by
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
  set L := (Λ.map (map_matrix_entries F n)).toIntSubmodule with hL
  have h_le_6 : L₀ ≤ L := by
    intro y hy
    have hy' : y ∈ L₀.toAddSubgroup := hy
    rw [l_nonneg, lattice_span_as_add_subgroup] at hy'
    exact AddSubgroup.map_mono hle hy'
  have hmul : ∀ y ∈ L, (N : ℤ) • y ∈ L₀ := by
    rintro _ ⟨z, hz, rfl⟩
    have h : (N : ℤ) • map_matrix_entries F n z ∈ L₀.toAddSubgroup := by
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
    exact Submodule.span_mono h_le_6⟩
  refine ⟨L, inferInstance, inferInstance, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨z, hz, rfl⟩
  · have hrel : L₀.toAddSubgroup.relIndex L.toAddSubgroup =
        ((integral_vectors_add_subgroup F n).addSubgroupOf Λ).index := by
      rw [lattice_span_as_add_subgroup]
      exact AddSubgroup.relIndex_map_map_of_injective _ _ (injective_integral_lattice_basis F n)
    have hcov := ZLattice.covolume_div_covolume_eq_relIndex L₀ L h_le_6
    rw [hrel, div_eq_iff (ZLattice.covolume_pos L volume).ne'] at hcov
    rw [mul_comm, ← hcov, lattice_covolume, det_abs_formula]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    exact mul_le_of_le_one_left (Real.sqrt_nonneg _) (pow_le_one₀ (by norm_num) (by norm_num))

end bounded_height_framework_2.witt_vector_valuation_filtration
