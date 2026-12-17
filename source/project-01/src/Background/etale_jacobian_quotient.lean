import Mathlib
import Background.etale_regular_localization
import Background.affine_open_ideal_vars
import Background.kahler_differential_basis
import Background.derivation_localization
import Background.local_ring_krull_dim
import Background.normalized_blowup_sequence

universe u

namespace ideal_sheaf_smooth_resolution

noncomputable def indexed_variable_ideal (k : Type u) [Field k] (m : ℕ) (S : Type u) [CommRing S]
    [Algebra (mv_polynomial_fin k m) S] (J : Finset (Fin m)) : Ideal S :=
  Ideal.span (algebra_map_X_variable k m S '' (J : Set (Fin m)))

theorem indexed_variable_ideal_unfold (k : Type u) [Field k] (m : ℕ) (S : Type u) [CommRing S]
    [Algebra (mv_polynomial_fin k m) S] (J : Finset (Fin m)) :
    indexed_variable_ideal k m S J = Ideal.span (algebra_map_X_variable k m S '' (J : Set (Fin m))) :=
  rfl

theorem variable_in_indexed_ideal (k : Type u) [Field k] (m : ℕ) (S : Type u)
    [CommRing S] [Algebra (mv_polynomial_fin k m) S] (J : Finset (Fin m)) {j : Fin m}
    (hj : j ∈ J) : algebra_map_X_variable k m S j ∈ indexed_variable_ideal k m S J :=
  Ideal.subset_span ⟨j, Finset.mem_coe.mpr hj, rfl⟩

theorem indexed_ideal_le_of_generators (k : Type u) [Field k] (m : ℕ) (S : Type u) [CommRing S]
    [Algebra (mv_polynomial_fin k m) S] (J : Finset (Fin m)) (I : Ideal S)
    (hI : ∀ j ∈ J, algebra_map_X_variable k m S j ∈ I) : indexed_variable_ideal k m S J ≤ I := by
  refine Ideal.span_le.mpr ?_
  rintro x ⟨j, hj, rfl⟩
  exact hI j (Finset.mem_coe.mp hj)

theorem ideal_map_eq_jacobian_ideal (k : Type u) [Field k] (m : ℕ) (S : Type u)
    [CommRing S] [Algebra (mv_polynomial_fin k m) S] (J : Finset (Fin m)) :
    Ideal.map (algebraMap (mv_polynomial_fin k m) S) (ideal_spanned_by_vars_in_S k m J) =
      indexed_variable_ideal k m S J := by
  rw [indexed_variable_ideal_unfold, ideal_spanned_by_vars_in_S_unfold, Ideal.map_span, Set.image_image]
  rfl

@[reducible] noncomputable def quotient_multivariate_polynomial_algebra (k : Type u) [Field k] (m : ℕ)
    (S : Type u) [CommRing S] [Algebra (mv_polynomial_fin k m) S] (J : Finset (Fin m)) :
    Algebra (MvPolynomial (ULift.{u} (Fin (m - J.card))) k) (S ⧸ indexed_variable_ideal k m S J) :=
  RingHom.toAlgebra
    (((Ideal.Quotient.mk (indexed_variable_ideal k m S J)).comp
      (algebraMap (mv_polynomial_fin k m) S)).comp (alg_hom_inclusion_of_complement_vars k m J).toRingHom)

private theorem etale_algebra_map_over_mv_polynomial (k : Type u) [Field k] (m : ℕ) (S : Type u) [CommRing S]
    [Algebra (mv_polynomial_fin k m) S] [Algebra.Etale (mv_polynomial_fin k m) S] :
    (algebraMap (mv_polynomial_fin k m) S).Etale := by
  have hiff : (algebraMap (mv_polynomial_fin k m) S).toAlgebra
      = (inferInstance : Algebra (mv_polynomial_fin k m) S) :=
    Algebra.algebra_ext _ _ fun r => rfl
  show @Algebra.Etale _ _ _ _ (algebraMap (mv_polynomial_fin k m) S).toAlgebra
  rw [hiff]
  infer_instance

theorem quotient_by_jacobian_is_regular_local (k : Type u) [Field k] (m : ℕ)
    (S : Type u) [CommRing S] [Algebra (mv_polynomial_fin k m) S]
    [Algebra.Etale (mv_polynomial_fin k m) S] (q : Ideal S) [q.IsPrime] (A : Type u) [CommRing A]
    [Algebra S A] [IsLocalization q.primeCompl A] (J : Finset (Fin m))
    (left_kernel_of_one_minus_eps : ∀ j ∈ J, algebra_map_X_variable k m S j ∈ q) :
    IsRegularLocalRing
      (A ⧸ Ideal.map (algebraMap S A) (indexed_variable_ideal k m S J)) := by
  classical
  have hIq : indexed_variable_ideal k m S J ≤ q := indexed_ideal_le_of_generators k m S J q left_kernel_of_one_minus_eps
  have hq' : (Ideal.map (Ideal.Quotient.mk (indexed_variable_ideal k m S J)) q).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
      (by rw [Ideal.mk_ker]; exact hIq)
  let algebra_instance_13 : Algebra (mv_polynomial_fin k (m - J.card)) (S ⧸ indexed_variable_ideal k m S J) :=
    quotient_multivariate_polynomial_algebra k m S J
  have : Algebra.Etale (mv_polynomial_fin k (m - J.card)) (S ⧸ indexed_variable_ideal k m S J) :=
    composed_quotient_section_etale k m J (algebraMap (mv_polynomial_fin k m) S)
      (etale_algebra_map_over_mv_polynomial k m S) (indexed_variable_ideal k m S J)
      (ideal_map_eq_jacobian_ideal k m S J).symm
  have h2 : Submonoid.map (Ideal.Quotient.mk (indexed_variable_ideal k m S J)) q.primeCompl
      = (Ideal.map (Ideal.Quotient.mk (indexed_variable_ideal k m S J)) q).primeCompl := by
    ext x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    constructor
    · rintro ⟨b, hb, hba⟩ hcon
      refine hb ((Ideal.mem_quotient_iff_mem hIq).mp ?_)
      rw [hba]
      exact hcon
    · intro ha
      exact ⟨a, fun hq => ha ((Ideal.mem_quotient_iff_mem hIq).mpr hq), rfl⟩
  have hloc : IsLocalization
      (Submonoid.map (Ideal.Quotient.mk (indexed_variable_ideal k m S J)) q.primeCompl)
      (A ⧸ Ideal.map (algebraMap S A) (indexed_variable_ideal k m S J)) :=
    inferInstanceAs (IsLocalization
      (Algebra.algebraMapSubmonoid (S ⧸ indexed_variable_ideal k m S J) q.primeCompl)
      (A ⧸ Ideal.map (algebraMap S A) (indexed_variable_ideal k m S J)))
  have : IsLocalization (Ideal.map (Ideal.Quotient.mk (indexed_variable_ideal k m S J)) q).primeCompl
      (A ⧸ Ideal.map (algebraMap S A) (indexed_variable_ideal k m S J)) := h2 ▸ hloc
  exact etale_localization_over_poly_is_regular k (m - J.card)
    (S ⧸ indexed_variable_ideal k m S J)
    (Ideal.map (Ideal.Quotient.mk (indexed_variable_ideal k m S J)) q)
    (A ⧸ Ideal.map (algebraMap S A) (indexed_variable_ideal k m S J))

private theorem jacobian_generator_not_in_maximal_square (k : Type u) [Field k] (m : ℕ) (S : Type u) [CommRing S]
    [Algebra (mv_polynomial_fin k m) S] [Algebra.Etale (mv_polynomial_fin k m) S]
    (q : Ideal S) [q.IsPrime] (A : Type u) [CommRing A] [Algebra S A]
    [IsLocalization q.primeCompl A] [IsLocalRing A] (J' : Finset (Fin m))
    (hJ' : ∀ i ∈ J', algebra_map_X_variable k m S i ∈ q) (j : Fin m) (hj : j ∉ J') :
    algebraMap S A (algebra_map_X_variable k m S j) ∉
      IsLocalRing.maximalIdeal A ^ 2 ⊔ Ideal.map (algebraMap S A) (indexed_variable_ideal k m S J') := by
  classical
  let alg_inst_2 : Algebra k S := ((algebraMap (mv_polynomial_fin k m) S).comp
    (algebraMap k (mv_polynomial_fin k m))).toAlgebra
  have : IsScalarTower k (mv_polynomial_fin k m) S := IsScalarTower.of_algebraMap_eq' rfl
  let comp_algebra : Algebra k A := ((algebraMap S A).comp (algebraMap k S)).toAlgebra
  have : IsScalarTower k S A := IsScalarTower.of_algebraMap_eq' rfl
  let D : Derivation k S S :=
    integral_closure_kahler_differential.kaehler_differential_derivation k (ULift.{u} (Fin m)) S (ULift.up.{u} j)
  let derivative_extension_analytic : Derivation k A A := D.derivation_self_extend q.primeCompl
  have hDA : ∀ s : S, derivative_extension_analytic (algebraMap S A s) = algebraMap S A (D s) :=
    Derivation.derivation_self_extend_spec D q.primeCompl
  have rep_zero_witness : D (algebra_map_X_variable k m S j) = 1 :=
    integral_closure_kahler_differential.kaehler_differential_derivation_diagonal k (ULift.{u} (Fin m)) S (ULift.up.{u} j)
  have h_d_nonempty : ∀ i : Fin m, i ≠ j → D (algebra_map_X_variable k m S i) = 0 := by
    intro i kernel_nonzero
    have homogeneous_poly_norm_bound_variety_ideal_tools : (ULift.up.{u} j) ≠ ULift.up.{u} i := fun h => kernel_nonzero (congrArg ULift.down h).symm
    exact integral_closure_kahler_differential.kaehler_differential_derivation_off_diagonal k (ULift.{u} (Fin m)) S
      (ULift.up.{u} j) (ULift.up.{u} i) homogeneous_poly_norm_bound_variety_ideal_tools
  have ideal_map_stalk : Ideal.map (algebraMap S A) (indexed_variable_ideal k m S J')
      = Ideal.span ((fun i : Fin m => algebraMap S A (algebra_map_X_variable k m S i)) ''
        (J' : Set (Fin m))) := by
    rw [indexed_variable_ideal_unfold, Ideal.map_span, Set.image_image]
  have ideal_span_image : Ideal.span ((fun i : Fin m => algebraMap S A (algebra_map_X_variable k m S i)) ''
      (J' : Set (Fin m))) ≤ IsLocalRing.maximalIdeal A := by
    refine Ideal.span_le.mpr ?_
    rintro x ⟨i, hi, rfl⟩
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff A q (algebra_map_X_variable k m S i)
      inferInstance).mpr (hJ' i (Finset.mem_coe.mp hi))
  intro hmem
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hmem
  have hsq : IsLocalRing.maximalIdeal A ^ 2
      = IsLocalRing.maximalIdeal A * IsLocalRing.maximalIdeal A := sq _
  rw [hsq] at ha
  have algebra_map_prod : derivative_extension_analytic a ∈ IsLocalRing.maximalIdeal A := by
    refine Submodule.mul_induction_on ha ?_ ?_
    · intro p hp r hr
      rw [derivative_extension_analytic.leibniz, smul_eq_mul, smul_eq_mul]
      exact add_mem (Ideal.mul_mem_right _ _ hp) (Ideal.mul_mem_right _ _ hr)
    · intro x y hx hy
      rw [map_add]
      exact add_mem hx hy
  rw [ideal_map_stalk] at hb
  have h_param_power_bound : derivative_extension_analytic b ∈ IsLocalRing.maximalIdeal A := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hb
    · rintro z ⟨i, hi, rfl⟩
      rw [hDA, h_d_nonempty i (by rintro rfl; exact hj (Finset.mem_coe.mp hi)), map_zero]
      exact zero_mem _
    · rw [map_zero]
      exact zero_mem _
    · intro x y hx hy one_point_to_k mv_polynomial_family_pullback_morphism
      rw [map_add]
      exact add_mem one_point_to_k mv_polynomial_family_pullback_morphism
    · intro c x hx one_point_to_k
      have hxm : x ∈ IsLocalRing.maximalIdeal A := ideal_span_image hx
      rw [smul_eq_mul, derivative_extension_analytic.leibniz, smul_eq_mul, smul_eq_mul]
      exact add_mem (Ideal.mul_mem_left _ _ one_point_to_k) (Ideal.mul_mem_right _ _ hxm)
  have house_one_le_one_house_function_and_theta_polynomials : derivative_extension_analytic (algebraMap S A (algebra_map_X_variable k m S j)) = 1 := by
    rw [hDA, rep_zero_witness, map_one]
  rw [← hab, map_add] at house_one_le_one_house_function_and_theta_polynomials
  have h1 : (1 : A) ∈ IsLocalRing.maximalIdeal A := by
    rw [← house_one_le_one_house_function_and_theta_polynomials]
    exact add_mem algebra_map_prod h_param_power_bound
  exact (IsLocalRing.maximalIdeal.isMaximal A).ne_top ((Ideal.eq_top_iff_one _).mpr h1)

theorem krull_dim_quotient_plus_card_equals_krull_dim (k : Type u) [Field k] (m : ℕ)
    (S : Type u) [CommRing S] [Algebra (mv_polynomial_fin k m) S]
    [Algebra.Etale (mv_polynomial_fin k m) S] (q : Ideal S) [q.IsPrime] (A : Type u) [CommRing A]
    [Algebra S A] [IsLocalization q.primeCompl A] (J : Finset (Fin m))
    (left_kernel_of_one_minus_eps : ∀ j ∈ J, algebra_map_X_variable k m S j ∈ q) :
    ringKrullDim (A ⧸ Ideal.map (algebraMap S A) (indexed_variable_ideal k m S J)) +
        (J.card : WithBot ℕ∞) = ringKrullDim A := by
  classical
  have : IsRegularLocalRing A := etale_localization_over_poly_is_regular k m S q A
  revert left_kernel_of_one_minus_eps
  induction J using Finset.induction_on with
  | empty =>
      intro _
      have h0 : Ideal.map (algebraMap S A) (indexed_variable_ideal k m S (∅ : Finset (Fin m))) = ⊥ := by
        rw [indexed_variable_ideal_unfold]
        simp
      have existence_of_differentiable_determinant_function : (⊥ : Ideal A) = RingHom.ker (RingHom.id A) := by
        ext a
        simp [RingHom.mem_ker]
      have e : (A ⧸ (⊥ : Ideal A)) ≃+* A :=
        (Ideal.quotEquivOfEq existence_of_differentiable_determinant_function).trans
          (RingHom.quotientKerEquivOfSurjective
            (show Function.Surjective (RingHom.id A) from fun a => ⟨a, rfl⟩))
      rw [h0, ringKrullDim_eq_of_ringEquiv e]
      simp
  | @insert j J' witness_exists_2 ih =>
      intro left_kernel_of_one_minus_eps
      have hJ' : ∀ i ∈ J', algebra_map_X_variable k m S i ∈ q := fun i hi =>
        left_kernel_of_one_minus_eps i (Finset.mem_insert_of_mem hi)
      have h_j_in_q : algebra_map_X_variable k m S j ∈ q := left_kernel_of_one_minus_eps j (Finset.mem_insert_self _ _)
      set I' := Ideal.map (algebraMap S A) (indexed_variable_ideal k m S J') with hI'
      have hR : IsRegularLocalRing (A ⧸ I') :=
        quotient_by_jacobian_is_regular_local k m S q A J' hJ'
      set y : A := algebraMap S A (algebra_map_X_variable k m S j) with hy
      have h_algebraic_indep_2 : Ideal.map (algebraMap S A) (indexed_variable_ideal k m S (insert j J'))
          = I' ⊔ Ideal.span {y} := by
        rw [hI', hy, indexed_variable_ideal_unfold, indexed_variable_ideal_unfold, Finset.coe_insert,
          Set.image_insert_eq, Ideal.span_insert, Ideal.map_sup, Ideal.map_span, Ideal.map_span,
          Set.image_singleton]
        exact sup_comm _ _
      have h_deformation : Ideal.map (Ideal.Quotient.mk I') (Ideal.span {y})
          = Ideal.span {Ideal.Quotient.mk I' y} := by
        rw [Ideal.map_span, Set.image_singleton]
      have e := (Ideal.quotEquivOfEq h_deformation.symm).trans
        (DoubleQuot.quotQuotEquivQuotSup I' (Ideal.span {y}))
      have a_ge_one : ringKrullDim
          (A ⧸ Ideal.map (algebraMap S A) (indexed_variable_ideal k m S (insert j J')))
          = ringKrullDim ((A ⧸ I') ⧸ Ideal.span {Ideal.Quotient.mk I' y}) := by
        rw [h_algebraic_indep_2]
        exact (ringKrullDim_eq_of_ringEquiv e).symm
      have h_maximal_ideal_2 : IsLocalRing.maximalIdeal (A ⧸ I')
          = Ideal.map (Ideal.Quotient.mk I') (IsLocalRing.maximalIdeal A) :=
        (IsLocalRing.map_maximalIdeal_of_surjective (Ideal.Quotient.mk I')
          Ideal.Quotient.mk_surjective).symm
      have hy1 : Ideal.Quotient.mk I' y ∈ IsLocalRing.maximalIdeal (A ⧸ I') := by
        rw [h_maximal_ideal_2, hy]
        exact Ideal.mem_map_of_mem _
          ((IsLocalization.AtPrime.to_map_mem_maximal_iff A q (algebra_map_X_variable k m S j)
            inferInstance).mpr h_j_in_q)
      have hy2 : Ideal.Quotient.mk I' y ∉ IsLocalRing.maximalIdeal (A ⧸ I') ^ 2 := by
        rw [h_maximal_ideal_2, ← Ideal.map_pow]
        intro hcon
        have absurd_contradiction : y ∈ Ideal.comap (Ideal.Quotient.mk I')
            (Ideal.map (Ideal.Quotient.mk I') (IsLocalRing.maximalIdeal A ^ 2)) := hcon
        rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
          ← RingHom.ker_eq_comap_bot, Ideal.mk_ker] at absurd_contradiction
        rw [hy, hI'] at absurd_contradiction
        exact jacobian_generator_not_in_maximal_square k m S q A J' hJ' j witness_exists_2 absurd_contradiction
      have reduce_polynomial_identity_to_S :=
        IsRegularLocalRing.krull_dim_decreases_by_one_mod_non_square hy1 hy2
      rw [a_ge_one, Finset.card_insert_of_notMem witness_exists_2]
      have hcard : (((J'.card + 1 : ℕ)) : WithBot ℕ∞) = 1 + (J'.card : WithBot ℕ∞) := by
        push_cast
        ring
      rw [hcard, ← add_assoc, reduce_polynomial_identity_to_S]
      exact ih hJ'

private theorem exists_dual_optimal (Q : Type u) [CommRing Q] [IsRegularLocalRing Q] :
    ∃ (n : ℕ) (z : Fin n → Q), Ideal.span (Set.range z) = IsLocalRing.maximalIdeal Q ∧
      (n : WithBot ℕ∞) = ringKrullDim Q := by
  classical
  have : IsLocalRing Q := inferInstance
  have : IsNoetherianRing Q := inferInstance
  have : Module.Finite (IsLocalRing.ResidueField Q) (IsLocalRing.CotangentSpace Q) :=
    inferInstance
  have h_residue_surj : Function.Surjective (algebraMap Q (IsLocalRing.ResidueField Q)) := by
    intro x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨y, rfl⟩
  set b := Module.finBasis (IsLocalRing.ResidueField Q) (IsLocalRing.CotangentSpace Q) with hb
  have hsurj : Function.Surjective (IsLocalRing.maximalIdeal Q).toCotangent :=
    Ideal.toCotangent_surjective _
  choose w hw using fun i => hsurj (b i)
  have h_ib_result : Submodule.span Q (Set.range b) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ Submodule.span (IsLocalRing.ResidueField Q) (Set.range b) := by
      rw [b.span_eq]
      trivial
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · intro y hy
      exact Submodule.subset_span hy
    · exact zero_mem _
    · intro y z _ _ hy hz
      exact add_mem hy hz
    · intro c y _ hy
      obtain ⟨c', rfl⟩ := h_residue_surj c
      rw [algebraMap_smul]
      exact Submodule.smul_mem _ _ hy
  have h_zero_locus_prop : ⇑(IsLocalRing.maximalIdeal Q).toCotangent '' (Set.range w) = Set.range b := by
    rw [← Set.range_comp]
    exact congrArg Set.range (funext hw)
  have m_ne_top : Submodule.span Q (Set.range w) = ⊤ := by
    refine IsLocalRing.CotangentSpace.map_eq_top_iff.mp ?_
    rw [Submodule.map_span, h_zero_locus_prop]
    exact h_ib_result
  refine ⟨Module.finrank (IsLocalRing.ResidueField Q) (IsLocalRing.CotangentSpace Q),
    fun i => ((w i : Q)), ?_, ?_⟩
  · have h1 : Submodule.map (IsLocalRing.maximalIdeal Q).subtype
        (Submodule.span Q (Set.range w)) = Ideal.span (Set.range fun i => ((w i : Q))) := by
      rw [Submodule.map_span, ← Set.range_comp]
      rfl
    rw [← h1, m_ne_top, Submodule.map_subtype_top]
  · exact (IsRegularLocalRing.iff_finrank_cotangentSpace Q).mp ‹_›

theorem lift_system_of_parameters_from_etale (k : Type u) [Field k] (m : ℕ)
    (S : Type u) [CommRing S] [Algebra (mv_polynomial_fin k m) S]
    [Algebra.Etale (mv_polynomial_fin k m) S] (q : Ideal S) [q.IsPrime] (A : Type u) [CommRing A]
    [Algebra S A] [IsLocalization q.primeCompl A] [IsLocalRing A] (J₀ : Finset (Fin m))
    (hJ₀ : ∀ j ∈ J₀, algebra_map_X_variable k m S j ∈ q) :
    ∃ (d : ℕ) (x : Fin d → S),
      (∀ i, x i ∈ q) ∧
      (∀ j ∈ J₀, ∃ i, x i = algebra_map_X_variable k m S j) ∧
      Ideal.span (Set.range fun i => algebraMap S A (x i)) = IsLocalRing.maximalIdeal A ∧
      (d : WithBot ℕ∞) = ringKrullDim A := by
  classical
  set I := Ideal.map (algebraMap S A) (indexed_variable_ideal k m S J₀) with eq_i_def
  have hreg : IsRegularLocalRing (A ⧸ I) :=
    quotient_by_jacobian_is_regular_local k m S q A J₀ hJ₀
  have : IsLocalRing (A ⧸ I) := inferInstance
  obtain ⟨n, z, z_in_span, dual_optimal_witness⟩ := exists_dual_optimal (A ⧸ I)
  have h_choose_witness_3 : I ≤ IsLocalRing.maximalIdeal A := by
    rw [eq_i_def]
    refine Ideal.map_le_iff_le_comap.mpr ?_
    intro s hs
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff A q s inferInstance).mpr
      (indexed_ideal_le_of_generators k m S J₀ q hJ₀ hs)
  have h_maximal_ideal : IsLocalRing.maximalIdeal (A ⧸ I)
      = Ideal.map (Ideal.Quotient.mk I) (IsLocalRing.maximalIdeal A) :=
    (IsLocalRing.map_maximalIdeal_of_surjective (Ideal.Quotient.mk I)
      Ideal.Quotient.mk_surjective).symm
  choose a ha using fun i : Fin n => Ideal.Quotient.mk_surjective (z i)
  have h_adjoin_mem : ∀ i, a i ∈ IsLocalRing.maximalIdeal A := by
    intro i
    refine (Ideal.mem_quotient_iff_mem h_choose_witness_3).mp ?_
    rw [← h_maximal_ideal, ha i, ← z_in_span]
    exact Ideal.subset_span ⟨i, rfl⟩
  choose root_of_mapped_polynomial monic_root_height_bound using fun i : Fin n => IsLocalization.surj (M := q.primeCompl) (a i)
  have hsq : ∀ i : Fin n, (root_of_mapped_polynomial i).1 ∈ q := by
    intro i
    refine (IsLocalization.AtPrime.to_map_mem_maximal_iff A q (root_of_mapped_polynomial i).1 inferInstance).mp ?_
    rw [← monic_root_height_bound i]
    exact Ideal.mul_mem_right _ _ (h_adjoin_mem i)
  refine ⟨J₀.card + n,
    Fin.append
      (fun i : Fin J₀.card => algebra_map_X_variable k m S ((J₀.equivFin.symm i : {x // x ∈ J₀}) : Fin m))
      (fun i : Fin n => (root_of_mapped_polynomial i).1), ?_, ?_, ?_, ?_⟩
  · intro i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left]
      exact hJ₀ _ (J₀.equivFin.symm i).2
    · rw [Fin.append_right]
      exact hsq i
  · intro j hj
    refine ⟨Fin.castAdd n (J₀.equivFin ⟨j, hj⟩), ?_⟩
    rw [Fin.append_left, Equiv.symm_apply_apply]
  · have hxq : ∀ i : Fin (J₀.card + n),
        Fin.append
          (fun i : Fin J₀.card =>
            algebra_map_X_variable k m S ((J₀.equivFin.symm i : {x // x ∈ J₀}) : Fin m))
          (fun i : Fin n => (root_of_mapped_polynomial i).1) i ∈ q := by
      intro i
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · rw [Fin.append_left]
        exact hJ₀ _ (J₀.equivFin.symm i).2
      · rw [Fin.append_right]
        exact hsq i
    have h_t_upper_bound : Ideal.span (Set.range fun i =>
        algebraMap S A (Fin.append
          (fun i : Fin J₀.card =>
            algebra_map_X_variable k m S ((J₀.equivFin.symm i : {x // x ∈ J₀}) : Fin m))
          (fun i : Fin n => (root_of_mapped_polynomial i).1) i)) ≤ IsLocalRing.maximalIdeal A := by
      refine Ideal.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      exact (IsLocalization.AtPrime.to_map_mem_maximal_iff A q _ inferInstance).mpr (hxq i)
    have h_subset_2 : I ≤ Ideal.span (Set.range fun i =>
        algebraMap S A (Fin.append
          (fun i : Fin J₀.card =>
            algebra_map_X_variable k m S ((J₀.equivFin.symm i : {x // x ∈ J₀}) : Fin m))
          (fun i : Fin n => (root_of_mapped_polynomial i).1) i)) := by
      rw [eq_i_def, indexed_variable_ideal_unfold, Ideal.map_span, Set.image_image]
      refine Ideal.span_le.mpr ?_
      rintro _ ⟨j, hj, rfl⟩
      refine Ideal.subset_span ⟨Fin.castAdd n (J₀.equivFin ⟨j, Finset.mem_coe.mp hj⟩), ?_⟩
      refine congrArg (algebraMap S A) ?_
      rw [Fin.append_left, Equiv.symm_apply_apply]
    refine le_antisymm h_t_upper_bound ?_
    intro y hy
    refine (Ideal.mem_quotient_iff_mem h_subset_2).mp ?_
    have hz : ∀ i : Fin n, z i ∈ Ideal.map (Ideal.Quotient.mk I) (Ideal.span (Set.range fun i =>
        algebraMap S A (Fin.append
          (fun i : Fin J₀.card =>
            algebra_map_X_variable k m S ((J₀.equivFin.symm i : {x // x ∈ J₀}) : Fin m))
          (fun i : Fin n => (root_of_mapped_polynomial i).1) i))) := by
      intro i
      have hunit : IsUnit (Ideal.Quotient.mk I (algebraMap S A ((root_of_mapped_polynomial i).2 : S))) :=
        (IsLocalization.map_units A ((root_of_mapped_polynomial i).2)).map (Ideal.Quotient.mk I)
      obtain ⟨v, ratio_le_sum_cross⟩ := isUnit_iff_exists_inv.mp hunit
      have hmem : Ideal.Quotient.mk I (algebraMap S A ((root_of_mapped_polynomial i).1))
          ∈ Ideal.map (Ideal.Quotient.mk I) (Ideal.span (Set.range fun i =>
            algebraMap S A (Fin.append
              (fun i : Fin J₀.card =>
                algebra_map_X_variable k m S ((J₀.equivFin.symm i : {x // x ∈ J₀}) : Fin m))
              (fun i : Fin n => (root_of_mapped_polynomial i).1) i))) := by
        refine Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨Fin.natAdd J₀.card i, ?_⟩)
        exact congrArg (algebraMap S A) (Fin.append_right _ _ i)
      have heq : Ideal.Quotient.mk I (algebraMap S A ((root_of_mapped_polynomial i).1))
          = z i * Ideal.Quotient.mk I (algebraMap S A ((root_of_mapped_polynomial i).2 : S)) := by
        rw [← monic_root_height_bound i, map_mul, ha i]
      have hzi : z i = Ideal.Quotient.mk I (algebraMap S A ((root_of_mapped_polynomial i).1)) * v := by
        rw [heq, mul_assoc, ratio_le_sum_cross, mul_one]
      rw [hzi]
      exact Ideal.mul_mem_right _ _ hmem
    have integrality_iff_real_cast : IsLocalRing.maximalIdeal (A ⧸ I) ≤ Ideal.map (Ideal.Quotient.mk I)
        (Ideal.span (Set.range fun i =>
          algebraMap S A (Fin.append
            (fun i : Fin J₀.card =>
              algebra_map_X_variable k m S ((J₀.equivFin.symm i : {x // x ∈ J₀}) : Fin m))
            (fun i : Fin n => (root_of_mapped_polynomial i).1) i))) := by
      rw [← z_in_span]
      refine Ideal.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      exact hz i
    refine integrality_iff_real_cast ?_
    rw [h_maximal_ideal]
    exact Ideal.mem_map_of_mem _ hy
  · have h2 := krull_dim_quotient_plus_card_equals_krull_dim k m S q A J₀ hJ₀
    rw [← eq_i_def] at h2
    rw [← h2, ← dual_optimal_witness, Nat.cast_add]
    exact add_comm _ _

end ideal_sheaf_smooth_resolution
