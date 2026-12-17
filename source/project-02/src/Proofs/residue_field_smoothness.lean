import Proofs.affine_chart_covering
import Proofs.tensor_finrank_kahler

noncomputable section

open bounded_height_framework.V.extended_scheme_height_properties

namespace bounded_height_framework.main_multivariable_approximation.cone_bound_implication_chain.kaehler_differential_smoothness

variable {k K : Type} [Field k] [CharZero k] [Field K] [Algebra k K]

open TensorProduct

omit [CharZero k] in
theorem finite_type_of_fiber (Y : auxiliary_polynomial_system_height_bound_transcendence k K) (b : Fin (Y.M + 1)) : Algebra.FiniteType k (Y.local_deriv_bound b) :=
  (Subalgebra.fg_iff_finiteType _).mp
    ⟨(Set.finite_range fun i => Y.x i / Y.x b).toFinset, by simp [auxiliary_polynomial_system_height_bound_transcendence.local_deriv_bound]⟩

omit [CharZero k] in
theorem residue_field_finite_module {A : Type} [CommRing A] [Algebra k A] [Algebra.FiniteType k A]
    (q : Ideal A) [q.IsMaximal] : Module.Finite k q.ResidueField := by
  have h1 : Algebra.FiniteType A q.ResidueField := inferInstance
  have h2 : Algebra.FiniteType k q.ResidueField :=
    Algebra.FiniteType.trans (inferInstance : Algebra.FiniteType k A) h1
  exact finite_of_finite_type_of_isJacobsonRing k _

theorem residue_field_formally_etale {A : Type} [CommRing A] [Algebra k A] [Algebra.FiniteType k A]
    (q : Ideal A) [q.IsMaximal] : Algebra.FormallyEtale k q.ResidueField := by
  have := residue_field_finite_module (k := k) q
  exact Algebra.FormallyEtale.of_isSeparable k _

omit [CharZero k] in
theorem kaehler_differential_span_top {L : Type} [CommRing L] [IsLocalRing L] [Algebra k L]
    [Module.Finite L Ω[L⁄k]] [Subsingleton Ω[IsLocalRing.ResidueField L⁄k]]
    {m : ℕ} (z : Fin m → L) (hz : Ideal.span (Set.range z) = IsLocalRing.maximalIdeal L) :
    Submodule.span L (Set.range fun i => KaehlerDifferential.D k L (z i)) = ⊤ := by
  classical
  rw [← IsLocalRing.map_tensorProduct_mk_eq_top, eq_top_iff]
  rintro x -
  have hx : x ∈ LinearMap.range
      (KaehlerDifferential.kerCotangentToTensor k L (IsLocalRing.ResidueField L)) := by
    rw [KaehlerDifferential.range_kerCotangentToTensor k L _ IsLocalRing.residue_surjective]
    exact Subsingleton.elim _ _
  obtain ⟨c, rfl⟩ := hx
  obtain ⟨⟨y, hy⟩, rfl⟩ := Ideal.toCotangent_surjective _ c
  rw [KaehlerDifferential.kerCotangentToTensor_toCotangent]
  have hy' : y ∈ Submodule.span L (Set.range z) := by
    have : y ∈ IsLocalRing.maximalIdeal L := by
      rw [← IsLocalRing.residue_eq_zero_iff, ← IsLocalRing.ResidueField.algebraMap_eq]
      exact hy
    rw [← hz] at this
    exact this
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun L).mp hy'
  have norm_nonneg_z : ∀ i, z i • (1 : IsLocalRing.ResidueField L) = 0 := fun i => by
    rw [Algebra.smul_def, mul_one, IsLocalRing.ResidueField.algebraMap_eq,
      IsLocalRing.residue_eq_zero_iff, ← hz]
    exact Ideal.subset_span ⟨i, rfl⟩
  refine ⟨∑ i, c i • KaehlerDifferential.D k L (z i),
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩), ?_⟩
  simp only [TensorProduct.mk_apply, map_sum, TensorProduct.tmul_sum, smul_eq_mul,
    Derivation.leibniz, TensorProduct.tmul_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← TensorProduct.smul_tmul (z i) (1 : IsLocalRing.ResidueField L), norm_nonneg_z,
    TensorProduct.zero_tmul, add_zero]

omit [CharZero k] in
theorem cotangent_finrank_eq_module {L N : Type} [CommRing L] [IsLocalRing L]
    [AddCommGroup N] [Module L N] [Module (IsLocalRing.ResidueField L) N]
    [IsScalarTower L (IsLocalRing.ResidueField L) N] (I : Ideal L)
    (hI : I = IsLocalRing.maximalIdeal L) (f : I.Cotangent →ₗ[L] N) (hf : Function.Bijective f) :
    Module.finrank (IsLocalRing.ResidueField L) (IsLocalRing.CotangentSpace L) =
      Module.finrank (IsLocalRing.ResidueField L) N := by
  subst hI
  exact ((LinearEquiv.ofBijective f hf).extendScalarsOfSurjective
    IsLocalRing.residue_surjective).finrank_eq

omit [CharZero k] in
theorem cotangent_finrank_tensor_omega {L : Type} [CommRing L] [IsLocalRing L]
    [Algebra k L] [Algebra.FormallySmooth k L]
    [Algebra.FormallySmooth k (IsLocalRing.ResidueField L)]
    [Subsingleton Ω[IsLocalRing.ResidueField L⁄k]] :
    Module.finrank (IsLocalRing.ResidueField L) (IsLocalRing.CotangentSpace L) =
      Module.finrank (IsLocalRing.ResidueField L) (IsLocalRing.ResidueField L ⊗[L] Ω[L⁄k]) := by
  have hsurj := IsLocalRing.residue_surjective (R := L)
  have hinj := (Algebra.FormallySmooth.kerCotangentToTensor_injective_iff (R := k)
    (A := IsLocalRing.ResidueField L) hsurj).mpr inferInstance
  have h_kernel_lattice : Function.Surjective
      (KaehlerDifferential.kerCotangentToTensor k L (IsLocalRing.ResidueField L)) := by
    rw [← LinearMap.range_eq_top,
      KaehlerDifferential.range_kerCotangentToTensor k _ _ hsurj, eq_top_iff]
    intro x _
    exact Subsingleton.elim _ _
  exact cotangent_finrank_eq_module _
    (by rw [IsLocalRing.ResidueField.algebraMap_eq, IsLocalRing.ker_residue]) _ ⟨hinj, h_kernel_lattice⟩

omit [CharZero k] in
theorem omega_base_change_finrank {A L F : Type} [CommRing A] [CommRing L]
    [Field F] [Algebra k A] [Algebra k L] [Algebra A L] [IsScalarTower k A L] [Algebra A F]
    [Algebra L F] [IsScalarTower A L F] [Algebra.FormallyEtale A L] :
    Module.finrank F (F ⊗[L] Ω[L⁄k]) = Module.finrank F (F ⊗[A] Ω[A⁄k]) :=
  ((LinearEquiv.baseChange L F _ _
    (KaehlerDifferential.isBaseChange_of_formallyEtale k A L).equiv).symm ≪≫ₗ
    AlgebraTensorModule.cancelBaseChange A L F F Ω[A⁄k]).finrank_eq

theorem maximal_ideal_span_finrank_eq_n (Y : auxiliary_polynomial_system_height_bound_transcendence k K) {n : ℕ} (hK : has_transcendence_basis k K n)
    (b : Fin (Y.M + 1)) [Algebra.Smooth k (Y.local_deriv_bound b)] (q : PrimeSpectrum (Y.local_deriv_bound b))
    (hq : q.asIdeal.IsMaximal) :
    (IsLocalRing.maximalIdeal (Localization.AtPrime q.asIdeal)).spanFinrank = n := by
  have := finite_type_of_fiber Y b
  have := hq
  have hfe : Algebra.FormallyEtale k (IsLocalRing.ResidueField (Localization.AtPrime q.asIdeal)) :=
    residue_field_formally_etale (k := k) q.asIdeal
  have : Algebra.FormallySmooth k (IsLocalRing.ResidueField (Localization.AtPrime q.asIdeal)) :=
    (Algebra.FormallyEtale.iff_formallyUnramified_and_formallySmooth.mp hfe).2
  have : IsNoetherianRing (Y.local_deriv_bound b) := Algebra.FiniteType.isNoetherianRing k _
  have : IsNoetherianRing (Localization.AtPrime q.asIdeal) :=
    IsLocalization.isNoetherianRing q.asIdeal.primeCompl _ inferInstance
  have : Algebra.FormallyEtale (Y.local_deriv_bound b) (Localization.AtPrime q.asIdeal) :=
    .of_isLocalization q.asIdeal.primeCompl
  have : Algebra.FormallySmooth k (Localization.AtPrime q.asIdeal) :=
    .comp k (Y.local_deriv_bound b) _
  rw [IsLocalRing.spanFinrank_maximalIdeal_eq_finrank_cotangentSpace,
    cotangent_finrank_tensor_omega (k := k),
    omega_base_change_finrank (A := Y.local_deriv_bound b)]
  exact bounded_height_framework.main_multivariable_approximation.formally_smooth_jacobian.finrank_kahler_constant_across_fields
    (bounded_height_framework.main_multivariable_approximation.formally_smooth_jacobian.tensor_finrank_eq_n Y hK b)

theorem kaehler_differential_decomposition (Y : auxiliary_polynomial_system_height_bound_transcendence k K) (b : Fin (Y.M + 1)) (q : PrimeSpectrum (Y.local_deriv_bound b))
    (hq : q.asIdeal.IsMaximal) {m : ℕ} (z : Fin m → Localization.AtPrime q.asIdeal)
    (hz : Ideal.span (Set.range z) = IsLocalRing.maximalIdeal (Localization.AtPrime q.asIdeal))
    (w : Localization.AtPrime q.asIdeal) : ∃ c : Fin m → Localization.AtPrime q.asIdeal,
      KaehlerDifferential.D k K (localization_at_prime_to_field (Y.local_deriv_bound b) q w) =
        ∑ i, localization_at_prime_to_field (Y.local_deriv_bound b) q (c i) •
          KaehlerDifferential.D k K (localization_at_prime_to_field (Y.local_deriv_bound b) q (z i)) := by
  classical
  have := finite_type_of_fiber Y b
  have := hq
  have := residue_field_formally_etale (k := k) q.asIdeal
  have h_deformation := kaehler_differential_span_top (k := k) z hz
  have hw : KaehlerDifferential.D k _ w ∈
      Submodule.span (Localization.AtPrime q.asIdeal)
        (Set.range fun i => KaehlerDifferential.D k _ (z i)) := h_deformation ▸ Submodule.mem_top
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hw
  refine ⟨c, ?_⟩
  let _ : Algebra (Localization.AtPrime q.asIdeal) K := (localization_at_prime_to_field (Y.local_deriv_bound b) q).toAlgebra
  have : IsScalarTower k (Localization.AtPrime q.asIdeal) K := IsScalarTower.of_algebraMap_eq
    fun r => by
      rw [RingHom.algebraMap_toAlgebra, IsScalarTower.algebraMap_apply k (Y.local_deriv_bound b)
        (Localization.AtPrime q.asIdeal), localization_lift_respects_algebra_map]
      rfl
  have h := congrArg (KaehlerDifferential.map k k (Localization.AtPrime q.asIdeal) K) hc
  simp only [map_sum, map_smul, KaehlerDifferential.map_D, RingHom.algebraMap_toAlgebra] at h
  rw [← h]
  exact Finset.sum_congr rfl fun i _ => (algebraMap_smul K (c i) _).symm

end bounded_height_framework.main_multivariable_approximation.cone_bound_implication_chain.kaehler_differential_smoothness
