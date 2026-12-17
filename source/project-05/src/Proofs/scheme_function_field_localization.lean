module
public import Proofs.proj_scheme_function_field

@[expose] public section

namespace bounded_height_framework.V.extended_scheme_height_properties

open AlgebraicGeometry CategoryTheory MvPolynomial HomogeneousLocalization

attribute [local instance] MvPolynomial.gradedAlgebra

private lemma affine_open_from_spec_mem {X : Scheme.{0}} {U : X.Opens} (hU : IsAffineOpen U)
    (p : PrimeSpectrum Γ(X, U)) : hU.fromSpec p ∈ U := by
  rw [← SetLike.mem_coe, ← hU.range_fromSpec]
  exact ⟨p, rfl⟩

private lemma affine_open_definedness_iff {X : Scheme.{0}} [IsIntegral X] {U : X.Opens}
    (hU : IsAffineOpen U) [Nonempty U] (p : PrimeSpectrum Γ(X, U)) (y : X.functionField) :
    formally_rational_at_point (hU.fromSpec p) y ↔
      ∃ s ∉ p.asIdeal, X.germToFunctionField U s * y ∈ Set.range (X.germToFunctionField U) := by
  have hx : hU.fromSpec p ∈ U := affine_open_from_spec_mem hU p
  let _ : Algebra Γ(X, U) (X.presheaf.stalk (hU.fromSpec p)) :=
    TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨hU.fromSpec p, hx⟩
  have : IsLocalization p.asIdeal.primeCompl (X.presheaf.stalk (hU.fromSpec p)) :=
    hU.isLocalization_stalk' p hx
  have hcomp : ∀ f : Γ(X, U), algebraMap (X.presheaf.stalk (hU.fromSpec p)) X.functionField
      (algebraMap Γ(X, U) (X.presheaf.stalk (hU.fromSpec p)) f) = X.germToFunctionField U f :=
    fun f ↦ Scheme.algebraMap_germ_eq_germToFunctionField (X := X) hx f
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective p.asIdeal.primeCompl z
    refine ⟨s, s.2, a, ?_⟩
    have h := congrArg (algebraMap (X.presheaf.stalk (hU.fromSpec p)) X.functionField)
      (IsLocalization.mk'_spec (X.presheaf.stalk (hU.fromSpec p)) a s)
    rw [map_mul, hcomp, hcomp] at h
    rw [mul_comm, h]
  · rintro ⟨s, hs, a, ha⟩
    let s' : p.asIdeal.primeCompl := ⟨s, hs⟩
    refine ⟨IsLocalization.mk' (X.presheaf.stalk (hU.fromSpec p)) a s', ?_⟩
    have h := congrArg (algebraMap (X.presheaf.stalk (hU.fromSpec p)) X.functionField)
      (IsLocalization.mk'_spec (X.presheaf.stalk (hU.fromSpec p)) a s')
    rw [map_mul, hcomp, hcomp] at h
    have hs0 : X.germToFunctionField U s ≠ 0 := by
      intro h0
      apply hs
      rw [(Scheme.germToFunctionField_injective X U).eq_iff' (map_zero _)] at h0
      rw [h0]
      exact p.asIdeal.zero_mem
    apply mul_right_cancel₀ hs0
    rw [h, ha, mul_comm]

private lemma range_membership_iff_pointwise_condition {X : Scheme.{0}} [IsIntegral X] {U : X.Opens}
    (hU : IsAffineOpen U) [Nonempty U] (y : X.functionField) :
    y ∈ Set.range (X.germToFunctionField U) ↔ ∀ x ∈ U, formally_rational_at_point x y := by
  constructor
  · rintro ⟨f, rfl⟩ x hx
    exact ⟨X.presheaf.germ U x hx f, Scheme.algebraMap_germ_eq_germToFunctionField (X := X) hx f⟩
  · intro hy
    let I : Ideal Γ(X, U) :=
      { carrier := {a | X.germToFunctionField U a * y ∈ Set.range (X.germToFunctionField U)}
        add_mem' := by
          rintro a c ⟨a', ha⟩ ⟨c', hc⟩
          exact ⟨a' + c', by simp only [map_add, ha, hc, add_mul]⟩
        zero_mem' := ⟨0, by simp⟩
        smul_mem' := by
          rintro c a ⟨a', ha⟩
          exact ⟨c * a', by simp only [smul_eq_mul, map_mul, ha, mul_assoc]⟩ }
    have hI : I = ⊤ := by
      by_contra kernel_nonzero
      obtain ⟨m, hm, hIm⟩ := Ideal.exists_le_maximal I kernel_nonzero
      obtain ⟨s, hs, hsy⟩ := (affine_open_definedness_iff hU ⟨m, hm.isPrime⟩ y).1
        (hy _ (affine_open_from_spec_mem hU _))
      exact hs (hIm hsy)
    obtain ⟨c, hc⟩ : (1 : Γ(X, U)) ∈ I := hI ▸ Submodule.mem_top
    exact ⟨c, by simpa using hc⟩

private lemma away_nontrivial {f : MvPolynomial (Fin 2) ℚ} (hf : f ≠ 0) :
    Nontrivial (Away homogeneous_submodule_fin2 f) := by
  have := IsLocalization.isDomain_localization
    (powers_le_nonZeroDivisors_of_noZeroDivisors hf)
  refine ⟨⟨0, 1, fun h ↦ ?_⟩⟩
  have h' := congrArg HomogeneousLocalization.val h
  rw [val_zero, val_one] at h'
  exact zero_ne_one h'

private lemma proj_basic_open_nonempty {f : MvPolynomial (Fin 2) ℚ} {m : ℕ} (hf : f ∈ homogeneous_submodule_fin2 m)
    (hm : 0 < m) (rational_in_zmultiples_implies_zero : f ≠ 0) : Nonempty (Proj.basicOpen homogeneous_submodule_fin2 f) := by
  have := away_nontrivial rational_in_zmultiples_implies_zero
  have hU := Proj.isAffineOpen_basicOpen homogeneous_submodule_fin2 f hf hm
  obtain ⟨q⟩ : Nonempty (PrimeSpectrum (Away homogeneous_submodule_fin2 f)) := inferInstance
  exact ⟨⟨_, affine_open_from_spec_mem hU
    (PrimeSpectrum.comap (Proj.basicOpenIsoAway homogeneous_submodule_fin2 f hf hm).inv.hom q)⟩⟩

private lemma nonempty_kahler_differential_scheme_theory_3 (i : Fin 2) : Nonempty (basic_open_of_variable i) :=
  proj_basic_open_nonempty (variable_in_degree_one_kahler_differential_scheme_theory i) one_pos (X_ne_zero i)

private noncomputable def away_to_function_field_ring_hom [IsIntegral proj_scheme] (i : Fin 2) :
    Away homogeneous_submodule_fin2 (X i) →+* proj_scheme.functionField :=
  haveI := nonempty_kahler_differential_scheme_theory_3 i
  (proj_scheme.germToFunctionField (basic_open_of_variable i)).hom.comp
    (Proj.awayToSection homogeneous_submodule_fin2 (X i)).hom

private noncomputable def away_transition_element (i j : Fin 2) : Away homogeneous_submodule_fin2 (X i) :=
  Away.mk homogeneous_submodule_fin2 (variable_in_degree_one_kahler_differential_scheme_theory i) 1 (X j) (by simpa using variable_in_degree_one_kahler_differential_scheme_theory j)

private lemma integral_instance_for_fin_two_indexed_proj_scheme [IsIntegral proj_scheme] (i : Fin 2) :
    haveI := nonempty_kahler_differential_scheme_theory_3 i
    Set.range (proj_scheme.germToFunctionField (basic_open_of_variable i)) = Set.range (away_to_function_field_ring_hom i) := by
  have := nonempty_kahler_differential_scheme_theory_3 i
  ext y
  constructor
  · rintro ⟨s, rfl⟩
    refine ⟨(Proj.basicOpenIsoAway homogeneous_submodule_fin2 (X i) (variable_in_degree_one_kahler_differential_scheme_theory i) one_pos).inv s, ?_⟩
    simp only [away_to_function_field_ring_hom, RingHom.coe_comp, Function.comp_apply]
    congr 1
    exact (Proj.basicOpenIsoAway homogeneous_submodule_fin2 (X i) (variable_in_degree_one_kahler_differential_scheme_theory i) one_pos).inv_hom_id_apply s
  · rintro ⟨x, rfl⟩
    exact ⟨_, rfl⟩

private lemma constant_coeff_recovers_rational (r : homogeneous_submodule_fin2 0) :
    r = algebraMap ℚ (homogeneous_submodule_fin2 0) ((r : MvPolynomial (Fin 2) ℚ).coeff 0) := by
  apply Subtype.ext
  have h : (r : MvPolynomial (Fin 2) ℚ).totalDegree = 0 :=
    (totalDegree_zero_iff_isHomogeneous _).2 r.2
  rw [SetLike.GradeZero.coe_algebraMap, MvPolynomial.algebraMap_eq]
  exact totalDegree_eq_zero_iff_eq_C.1 h

private lemma adjoin_variables_is_top_kahler_differential_scheme_theory :
    Algebra.adjoin (homogeneous_submodule_fin2 0) (Set.range (X : Fin 2 → MvPolynomial (Fin 2) ℚ)) = ⊤ := by
  refine Algebra.eq_top_iff.2 fun p ↦ ?_
  induction p using MvPolynomial.induction_on with
  | C c =>
    have hc : (C c : MvPolynomial (Fin 2) ℚ) ∈ homogeneous_submodule_fin2 0 := isHomogeneous_C _ c
    exact Subalgebra.algebraMap_mem _ (⟨C c, hc⟩ : homogeneous_submodule_fin2 0)
  | add p q hp hq => exact add_mem hp hq
  | mul_X p n hp => exact mul_mem hp (Algebra.subset_adjoin ⟨n, rfl⟩)

private lemma away_mk_of_monomial (i j : Fin 2) (hij : i ≠ j) (a : ℕ) (independent_2 : Fin 2 → ℕ)
    (hai : ∑ k, independent_2 k • 1 = a • 1) (hmem : (∏ k, X k ^ independent_2 k : MvPolynomial (Fin 2) ℚ) ∈
      homogeneous_submodule_fin2 (a • 1)) :
    Away.mk homogeneous_submodule_fin2 (variable_in_degree_one_kahler_differential_scheme_theory i) a (∏ k, X k ^ independent_2 k) hmem =
      away_transition_element i j ^ independent_2 j := by
  apply val_injective
  simp only [Fin.sum_univ_two, smul_eq_mul, mul_one] at hai
  rw [val_pow, away_transition_element, Away.val_mk, Away.val_mk, Localization.mk_pow,
    Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [Fin.prod_univ_two, OneMemClass.coe_one, one_mul, SubmonoidClass.coe_pow, pow_one]
  subst hai
  fin_cases i <;> fin_cases j <;> simp_all <;> ring

private lemma coordinate_in_adjoin_kahler_differential_scheme_theory [IsIntegral proj_scheme] (i j : Fin 2) (hij : i ≠ j)
    (x : Away homogeneous_submodule_fin2 (X i)) :
    away_to_function_field_ring_hom i x ∈ @Algebra.adjoin ℚ _ _ _ function_field_algebra_structure {away_to_function_field_ring_hom i (away_transition_element i j)} := by
  let := function_field_algebra_structure
  have htop := Away.adjoin_mk_prod_pow_eq_top (variable_in_degree_one_kahler_differential_scheme_theory i) (Fin 2) X
    adjoin_variables_is_top_kahler_differential_scheme_theory (fun _ ↦ 1) variable_in_degree_one_kahler_differential_scheme_theory
  have hx : x ∈ Algebra.adjoin (homogeneous_submodule_fin2 0) _ := htop ▸ Algebra.mem_top
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨a, independent_2, hai, _, rfl⟩ := hy
    rw [away_mk_of_monomial i j hij a independent_2 hai, map_pow]
    exact pow_mem (Algebra.self_mem_adjoin_singleton ℚ _) _
  | algebraMap r =>
    rw [constant_coeff_recovers_rational r]
    have h := eq_ratCast ((away_to_function_field_ring_hom i).comp ((algebraMap (homogeneous_submodule_fin2 0)
      (Away homogeneous_submodule_fin2 (X i))).comp (algebraMap ℚ (homogeneous_submodule_fin2 0))))
      ((r : MvPolynomial (Fin 2) ℚ).coeff 0)
    simp only [RingHom.coe_comp, Function.comp_apply] at h
    rw [h, ← eq_ratCast (algebraMap ℚ proj_scheme.functionField)]
    exact Subalgebra.algebraMap_mem _ _
  | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
  | mul y z _ _ hy hz => rw [map_mul]; exact mul_mem hy hz

private lemma range_iff_adjoin_characterization [IsIntegral proj_scheme] (i j : Fin 2) (hij : i ≠ j)
    (y : proj_scheme.functionField) :
    (∀ x ∈ basic_open_of_variable i, formally_rational_at_point x y) ↔
      y ∈ @Algebra.adjoin ℚ _ _ _ function_field_algebra_structure {away_to_function_field_ring_hom i (away_transition_element i j)} := by
  let := function_field_algebra_structure
  have := nonempty_kahler_differential_scheme_theory_3 i
  rw [← range_membership_iff_pointwise_condition
    (Proj.isAffineOpen_basicOpen homogeneous_submodule_fin2 (X i) (variable_in_degree_one_kahler_differential_scheme_theory i) one_pos),
    integral_instance_for_fin_two_indexed_proj_scheme]
  constructor
  · rintro ⟨x, rfl⟩
    exact coordinate_in_adjoin_kahler_differential_scheme_theory i j hij x
  · intro hy
    let T : Subalgebra ℚ proj_scheme.functionField :=
      { (away_to_function_field_ring_hom i).range with
        algebraMap_mem' := fun q ↦ by
          refine ⟨algebraMap (homogeneous_submodule_fin2 0) (Away homogeneous_submodule_fin2 (X i))
            (algebraMap ℚ (homogeneous_submodule_fin2 0) q), ?_⟩
          have h := eq_ratCast ((away_to_function_field_ring_hom i).comp ((algebraMap (homogeneous_submodule_fin2 0)
            (Away homogeneous_submodule_fin2 (X i))).comp (algebraMap ℚ (homogeneous_submodule_fin2 0)))) q
          simp only [RingHom.coe_comp, Function.comp_apply] at h
          rw [h, eq_ratCast] }
    have hle : Algebra.adjoin ℚ {away_to_function_field_ring_hom i (away_transition_element i j)} ≤ T :=
      Algebra.adjoin_le (Set.singleton_subset_iff.2 ⟨away_transition_element i j, rfl⟩)
    exact hle hy

private lemma equals_composed_map [IsIntegral proj_scheme] [Nonempty (basic_open_of_variable 0)] :
    function_field_element_from_localization = away_to_function_field_ring_hom 0 (away_transition_element 0 1) := rfl

private lemma basic_open_X0X1_nonempty_kahler_differential_scheme_theory_2 : Nonempty (Proj.basicOpen homogeneous_submodule_fin2 (X 0 * X 1)) :=
  proj_basic_open_nonempty (SetLike.mul_mem_graded (variable_in_degree_one_kahler_differential_scheme_theory 0) (variable_in_degree_one_kahler_differential_scheme_theory 1))
    (by norm_num) (mul_ne_zero (X_ne_zero 0) (X_ne_zero 1))

private lemma factorization_implies_isUnit_germ [IsIntegral proj_scheme] (i : Fin 2)
    {g : MvPolynomial (Fin 2) ℚ} (hg : g ∈ homogeneous_submodule_fin2 1) (hx : X 0 * X 1 = X i * g)
    (a : Away homogeneous_submodule_fin2 (X i)) :
    haveI := basic_open_X0X1_nonempty_kahler_differential_scheme_theory_2
    away_to_function_field_ring_hom i a = proj_scheme.germToFunctionField (Proj.basicOpen homogeneous_submodule_fin2 (X 0 * X 1))
      (Proj.awayToSection homogeneous_submodule_fin2 (X 0 * X 1) (awayMap homogeneous_submodule_fin2 hg hx a)) := by
  have h := congrArg (fun φ ↦ φ.hom a) (Proj.awayMap_awayToSection homogeneous_submodule_fin2 hg hx)
  simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply,
    CommRingCat.hom_ofHom] at h
  simp only [away_to_function_field_ring_hom, RingHom.coe_comp, Function.comp_apply]
  rw [h]
  exact (TopCat.Presheaf.germ_res_apply _ _ _ _ _).symm

private lemma away_map_product_is_one :
    awayMap homogeneous_submodule_fin2 (variable_in_degree_one_kahler_differential_scheme_theory 1) (x := X 0 * X 1) rfl (away_transition_element 0 1) *
      awayMap homogeneous_submodule_fin2 (variable_in_degree_one_kahler_differential_scheme_theory 0) (x := X 0 * X 1) (mul_comm _ _)
        (away_transition_element 1 0) = 1 := by
  apply val_injective
  rw [val_mul, away_transition_element, away_transition_element, awayMap_mk, awayMap_mk, Away.val_mk, Away.val_mk, val_one,
    Localization.mk_mul, ← Localization.mk_one, Localization.mk_eq_mk_iff,
    Localization.r_iff_exists]
  exact ⟨1, by simp; ring⟩

private lemma inverse_equals_ratio [IsIntegral proj_scheme] [Nonempty (basic_open_of_variable 0)] :
    function_field_element_from_localization⁻¹ = away_to_function_field_ring_hom 1 (away_transition_element 1 0) := by
  have := basic_open_X0X1_nonempty_kahler_differential_scheme_theory_2
  rw [equals_composed_map]
  symm
  apply eq_inv_of_mul_eq_one_right
  rw [factorization_implies_isUnit_germ 0 (variable_in_degree_one_kahler_differential_scheme_theory 1) rfl,
    factorization_implies_isUnit_germ 1 (variable_in_degree_one_kahler_differential_scheme_theory 0) (mul_comm _ _), ← map_mul, ← map_mul,
    away_map_product_is_one, map_one, map_one]

theorem main_result_15 : adjoin_characterization_of_chambers := by
  intro _ _ y
  rw [inverse_equals_ratio, equals_composed_map]
  exact ⟨range_iff_adjoin_characterization 0 1 (by decide) y, range_iff_adjoin_characterization 1 0 (by decide) y⟩

end bounded_height_framework.V.extended_scheme_height_properties
