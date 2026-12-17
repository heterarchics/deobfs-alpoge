import Proofs.field_valuation_structure

noncomputable section

namespace bounded_height_framework.smooth_proper_integral_curve

open height_bound_conjectures_2

namespace dvr_smoothness

open Polynomial IsLocalRing

variable {k A : Type} [Field k] [PerfectField k] [CommRing A] [Algebra k A]
  [IsDedekindDomain A] [Algebra.FiniteType k A]

omit [PerfectField k] [IsDedekindDomain A] in
lemma residue_field_finite_over_k (m : Ideal A) [m.IsMaximal] : Module.Finite k m.ResidueField := by
  have : Algebra.FiniteType k m.ResidueField :=
    Algebra.FiniteType.of_surjective (IsScalarTower.toAlgHom k A m.ResidueField)
      (Ideal.algebraMap_residueField_surjective m)
  exact finite_of_finite_type_of_isJacobsonRing k _

lemma dvr_maximal_ideal_principal {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {x : R} (hx : x ∈ maximalIdeal R) (hx2 : x ∉ maximalIdeal R ^ 2) :
    maximalIdeal R = Ideal.span {x} := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  rw [hϖ.maximalIdeal_eq] at hx hx2 ⊢
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hx
  by_cases ha : IsUnit a
  · exact (Ideal.span_singleton_mul_left_unit ha ϖ).symm
  · exfalso
    apply hx2
    rw [pow_two]
    refine Ideal.mul_mem_mul ?_ (Ideal.mem_span_singleton_self ϖ)
    rw [← hϖ.maximalIdeal_eq]
    exact (IsLocalRing.mem_maximalIdeal a).mpr ha

lemma smooth_at_trivial_ideal (m : Ideal A) [m.IsMaximal] (hbot : m = ⊥) :
    Algebra.IsSmoothAt k m := by
  have hf : IsField A := Ring.isField_iff_maximal_bot.mpr (hbot ▸ ‹m.IsMaximal›)
  let := hf.toField
  have : Module.Finite k A := finite_of_finite_type_of_isJacobsonRing k A
  have : Algebra.IsSeparable k A := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have : Algebra.FormallyEtale k A := Algebra.FormallyEtale.of_isSeparable k A
  infer_instance

lemma smooth_at_nontrivial_ideal (m : Ideal A) [hm : m.IsMaximal] (hbot : m ≠ ⊥) : Algebra.IsSmoothAt k m := by
  classical
  set consistency_condition_masking_complexity_framework := Localization.AtPrime m
  set κ := m.ResidueField
  have : IsDiscreteValuationRing consistency_condition_masking_complexity_framework :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain A hbot consistency_condition_masking_complexity_framework
  have hmax : m.map (algebraMap A consistency_condition_masking_complexity_framework) = maximalIdeal consistency_condition_masking_complexity_framework := Localization.AtPrime.map_eq_maximalIdeal
  have hmem : ∀ x ∈ m, algebraMap A consistency_condition_masking_complexity_framework x ∈ maximalIdeal consistency_condition_masking_complexity_framework := fun x hx =>
    hmax ▸ Ideal.mem_map_of_mem _ hx
  obtain ⟨π, h_pi_in_subring, hπ⟩ : ∃ π ∈ m, algebraMap A consistency_condition_masking_complexity_framework π ∉ maximalIdeal consistency_condition_masking_complexity_framework ^ 2 := by
    by_contra! H
    have hle : maximalIdeal consistency_condition_masking_complexity_framework ≤ maximalIdeal consistency_condition_masking_complexity_framework ^ 2 := by
      conv_lhs => rw [← hmax]
      rw [Ideal.map_le_iff_le_comap]
      exact fun x hx => H x hx
    have bounded_integer_matrix_span : ¬ IsField consistency_condition_masking_complexity_framework := fun h =>
      IsDiscreteValuationRing.not_a_field consistency_condition_masking_complexity_framework (IsLocalRing.isField_iff_maximalIdeal_eq.mp h)
    exact ((IsLocalRing.maximalIdeal_sq_lt_maximalIdeal consistency_condition_masking_complexity_framework).mpr bounded_integer_matrix_span).not_ge hle
  have : Module.Finite k κ := residue_field_finite_over_k m
  have : Algebra.IsSeparable k κ := Algebra.IsAlgebraic.isSeparable_of_perfectField
  obtain ⟨α, hα⟩ := Field.exists_primitive_element k κ
  obtain ⟨a, ha⟩ := Ideal.algebraMap_residueField_surjective m α
  set h := minpoly k α
  have hsep : h.Separable := Algebra.IsSeparable.isSeparable k α
  have bounded_integral_power_and_root : aeval α h = 0 := minpoly.aeval k α
  have hres : ∀ (x : A) (f : k[X]), algebraMap A κ (aeval x f) = aeval (algebraMap A κ x) f :=
    fun x f => (Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom k A κ) x f).symm
  have existence_of_differentiable_determinant_function : ∀ x : A, algebraMap A κ x = 0 ↔ x ∈ m := fun x => by
    rw [← RingHom.mem_ker, Ideal.ker_algebraMap_residueField]
  obtain ⟨z, h_z_pow_eq_2, hz⟩ : ∃ z : A, algebraMap A κ z = α ∧
      algebraMap A consistency_condition_masking_complexity_framework (aeval z h) ∉ maximalIdeal consistency_condition_masking_complexity_framework ^ 2 := by
    by_cases main_implication_one_holds_number_theoretic_transfer : algebraMap A consistency_condition_masking_complexity_framework (aeval a h) ∈ maximalIdeal consistency_condition_masking_complexity_framework ^ 2
    · refine ⟨a + π, ?_, ?_⟩
      · rw [map_add, ha, (existence_of_differentiable_determinant_function π).mpr h_pi_in_subring, add_zero]
      · intro hc
        set g : A →ₐ[k] consistency_condition_masking_complexity_framework ⧸ maximalIdeal consistency_condition_masking_complexity_framework ^ 2 :=
          (Ideal.Quotient.mkₐ k (maximalIdeal consistency_condition_masking_complexity_framework ^ 2)).comp (IsScalarTower.toAlgHom k A consistency_condition_masking_complexity_framework)
        have hg : ∀ x, g x = 0 ↔ algebraMap A consistency_condition_masking_complexity_framework x ∈ maximalIdeal consistency_condition_masking_complexity_framework ^ 2 := fun x =>
          Ideal.Quotient.eq_zero_iff_mem
        have e2 : g π ^ 2 = 0 := by
          rw [← map_pow, hg, map_pow]
          exact Ideal.pow_mem_pow (hmem π h_pi_in_subring) 2
        have key := Polynomial.aeval_add_of_sq_eq_zero h (g a) (g π) e2
        rw [Polynomial.aeval_algHom_apply, Polynomial.aeval_algHom_apply, ← map_add,
          Polynomial.aeval_algHom_apply, (hg _).mpr hc, (hg _).mpr main_implication_one_holds_number_theoretic_transfer, zero_add,
          ← map_mul, eq_comm, hg, map_mul] at key
        have hu : IsUnit (algebraMap A consistency_condition_masking_complexity_framework (aeval a (derivative h))) := by
          rw [IsLocalization.AtPrime.isUnit_to_map_iff consistency_condition_masking_complexity_framework m]
          intro tau_maps_into_o
          apply hsep.aeval_derivative_ne_zero bounded_integral_power_and_root
          rw [← ha, ← hres]
          exact (existence_of_differentiable_determinant_function _).mpr tau_maps_into_o
        exact hπ ((Ideal.unit_mul_mem_iff_mem _ hu).mp key)
    · exact ⟨a, ha, main_implication_one_holds_number_theoretic_transfer⟩
  have house_zero_eq_zero_house_function_and_theta_polynomials : aeval z h ∈ m := (existence_of_differentiable_determinant_function _).mp (by rw [hres, h_z_pow_eq_2, bounded_integral_power_and_root])
  have norm_nonneg_z : aeval z h ≠ 0 := fun h0 => hz (by rw [h0, map_zero]; exact zero_mem _)
  let : Algebra k[X] A := (aeval z).toRingHom.toAlgebra
  have halg : ∀ f, algebraMap k[X] A f = aeval z f := fun _ => rfl
  have : IsScalarTower k k[X] A := IsScalarTower.of_algebraMap_eq fun c => by
    rw [halg, Polynomial.algebraMap_apply, Polynomial.aeval_C]
    rfl
  have : IsScalarTower k k[X] consistency_condition_masking_complexity_framework := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply k A consistency_condition_masking_complexity_framework, IsScalarTower.algebraMap_apply k k[X] A,
      ← IsScalarTower.algebraMap_apply k[X] A consistency_condition_masking_complexity_framework]
  set p := m.under k[X]
  have hp : p = Ideal.span {h} := by
    ext f
    change algebraMap k[X] A f ∈ m ↔ _
    rw [halg, ← existence_of_differentiable_determinant_function, hres, h_z_pow_eq_2, ← RingHom.mem_ker]
    exact SetLike.ext_iff.mp (minpoly.ker_aeval_eq_span_minpoly k α) f
  have hinj : Function.Injective (algebraMap k[X] A) := by
    rw [RingHom.injective_iff_ker_eq_bot]
    by_contra left_kernel_of_one_minus_eps
    have h_in_restrict_support := (RingHom.ker_isPrime (algebraMap k[X] A)).isMaximal left_kernel_of_one_minus_eps
    have h_j_le_integral : RingHom.ker (algebraMap k[X] A) ≤ p := fun f hf => by
      change algebraMap k[X] A f ∈ m
      rw [RingHom.mem_ker.mp hf]
      exact zero_mem _
    have existence_special_eigenvector : p ≠ ⊤ := Ideal.IsPrime.ne_top inferInstance
    have eval_nonzero_3 : h ∈ p := hp ▸ Ideal.subset_span rfl
    rw [← h_in_restrict_support.eq_of_le existence_special_eigenvector h_j_le_integral, RingHom.mem_ker, halg] at eval_nonzero_3
    exact norm_nonneg_z eval_nonzero_3
  have : Module.IsTorsionFree k[X] A := Module.isTorsionFree_iff_algebraMap_injective.mpr hinj
  have : Algebra.FiniteType k[X] A := .of_restrictScalars_finiteType k k[X] A
  have : Algebra.FinitePresentation k[X] A :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  let := Localization.AtPrime.algebraOfLiesOver p m
  have : Algebra.IsUnramifiedAt k[X] m := by
    rw [Algebra.isUnramifiedAt_iff_map_eq k[X] p m]
    refine ⟨?_, ?_⟩
    · exact Algebra.isSeparable_tower_top_of_isSeparable k p.ResidueField κ
    · rw [hp, Ideal.map_span, Set.image_singleton, IsScalarTower.algebraMap_apply k[X] A consistency_condition_masking_complexity_framework, halg]
      exact (dvr_maximal_ideal_principal (hmem _ house_zero_eq_zero_house_function_and_theta_polynomials) hz).symm
  have : Algebra.IsEtaleAt k[X] m := Algebra.IsEtaleAt.of_isUnramifiedAt_of_flat m
  have : Algebra.FormallySmooth k[X] consistency_condition_masking_complexity_framework := inferInstance
  exact Algebra.FormallySmooth.comp k k[X] consistency_condition_masking_complexity_framework

lemma algebra_is_smooth : Algebra.Smooth k A := by
  have : Algebra.FinitePresentation k A :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  refine ⟨?_, inferInstance⟩
  rw [← Algebra.smoothLocus_eq_univ_iff, Set.eq_univ_iff_forall]
  intro q
  obtain ⟨m, hm, hqm⟩ := Ideal.exists_le_maximal q.asIdeal q.2.ne_top
  have : Algebra.IsSmoothAt k m := by
    by_cases hb : m = ⊥
    · exact smooth_at_trivial_ideal m hb
    · exact smooth_at_nontrivial_ideal m hb
  obtain ⟨f, hf, aeval_homogeneous_scaling_span_integrality_transcendence⟩ := Algebra.IsSmoothAt.exists_notMem_smooth k m
  exact (Algebra.basicOpen_subset_smoothLocus_iff_smooth.mpr aeval_homogeneous_scaling_span_integrality_transcendence) (fun h => hf (hqm h))

omit [PerfectField k] [Algebra.FiniteType k A] in
lemma unit_matrix_sum_formula {K : Type} [Field K] [Algebra k K] [Algebra A K] [IsScalarTower k A K]
    [IsFractionRing A K] (hK : Module.rank K Ω[K⁄k] = 1) (s : A) (hs : s ≠ 0)
    [Algebra.IsStandardSmooth k (Localization.Away s)] :
    Module.rank (Localization.Away s) Ω[Localization.Away s⁄k] = 1 := by
  set B := Localization.Away s
  have hu : IsUnit (algebraMap A K s) :=
    isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr hs)
  let : Algebra B K := (IsLocalization.Away.lift s hu).toAlgebra
  have : IsScalarTower A B K := IsScalarTower.of_algebraMap_eq fun x =>
    (IsLocalization.Away.lift_eq s hu x).symm
  have : IsScalarTower k B K := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply k A K, IsScalarTower.algebraMap_apply k A B,
      ← IsScalarTower.algebraMap_apply A B K]
  have : IsFractionRing B K := IsFractionRing.isFractionRing_of_isLocalization
    (Submonoid.powers s) B K (powers_le_nonZeroDivisors_of_noZeroDivisors hs)
  have : Algebra.FormallyEtale B K := .of_isLocalization (nonZeroDivisors B)
  rw [← (KaehlerDifferential.isBaseChange_of_formallyEtale k B K).rank_eq, hK]

end dvr_smoothness

theorem dvr_smoothness : conjecture_dedekind_algebraic_implies_smooth_algebras := by
  intro hsep _ _ k K _ _ _ _ house_one_le_one_house_function_and_theta_polynomials A hA
  have := hA.is_dedekind_domain_2
  have := hA.finiteType
  have := hA.fraction
  obtain ⟨-, ⟨t, ht⟩, hbij⟩ := hsep k K house_one_le_one_house_function_and_theta_polynomials
  have hK : Module.rank K Ω[K⁄k] = 1 := by
    rw [← (LinearEquiv.ofBijective (LinearMap.toSpanSingleton K _ (KaehlerDifferential.D k K t))
      (hbij t ht)).rank_eq, Module.rank_self]
  have aeval_homogeneous_scaling_span_integrality_transcendence : Algebra.Smooth k A := dvr_smoothness.algebra_is_smooth
  refine ⟨aeval_homogeneous_scaling_span_integrality_transcendence, ?_⟩
  obtain ⟨S, hS, h_log_height_5⟩ := Algebra.Smooth.exists_span_eq_top_isStandardSmooth k A
  refine ⟨S \ {0}, by rwa [Ideal.span_sdiff_singleton_zero], fun x hx => ?_⟩
  dsimp only
  rw [← IsScalarTower.algebraMap_eq, RingHom.isStandardSmoothOfRelativeDimension_algebraMap]
  have := h_log_height_5 x hx.1
  have hx0 : x ≠ 0 := hx.2
  have : Nontrivial (Localization.Away x) := (IsLocalization.injective (Localization.Away x)
    (powers_le_nonZeroDivisors_of_noZeroDivisors hx0)).nontrivial
  rw [Algebra.IsStandardSmoothOfRelativeDimension.iff_of_isStandardSmooth]
  exact dvr_smoothness.unit_matrix_sum_formula hK x hx0

end bounded_height_framework.smooth_proper_integral_curve
