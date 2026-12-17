module
public import Proofs.kahler_differential_scheme_3

@[expose] public section

namespace bounded_height_framework.V.extended_scheme_height_properties

open AlgebraicGeometry

attribute [-instance] V_structure.adjoinRoot_charZero

attribute [local instance] MvPolynomial.gradedAlgebra

private lemma ring_hom_eval2_formula {R : Type*} [CommRing R] (φ : Polynomial ℚ →+* R)
    (p : Polynomial ℚ) : φ p = p.eval₂ (φ.comp Polynomial.C) (φ Polynomial.X) := by
  have h : φ = Polynomial.eval₂RingHom (φ.comp Polynomial.C) (φ Polynomial.X) :=
    Polynomial.ringHom_ext (fun a => by simp) (by simp)
  exact congrArg (fun ψ : Polynomial ℚ →+* R => ψ p) h

private lemma generic_point_not_in_proper_closed (Z : TopologicalSpace.Closeds proj_scheme) (morphism_evaluation_at_points : Z ≠ ⊤) :
    genericPoint proj_scheme ∉ Z := by
  intro h
  apply morphism_evaluation_at_points
  ext x
  simp only [TopologicalSpace.Closeds.coe_top, Set.mem_univ, iff_true]
  exact (genericPoint_specializes x).mem_closed Z.isClosed h

private lemma exists_nonvanishing_section_on_proper_closed (Z : TopologicalSpace.Closeds proj_scheme)
    (morphism_evaluation_at_points : Z ≠ ⊤) : ∃ g : Γ(proj_scheme, basic_open_of_variable 0), g ≠ 0 ∧
      ∀ x ∈ basic_open_of_variable 0, x ∈ Z → x ∉ proj_scheme.basicOpen g := by
  have hU : IsAffineOpen (basic_open_of_variable 0) :=
    Proj.isAffineOpen_basicOpen _ _ (variable_in_degree_one_kahler_differential_scheme_theory 0) one_pos
  obtain ⟨I, hI⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal _).1
    (Z.isClosed.preimage hU.fromSpec.continuous)
  have hη : genericPoint proj_scheme ∈ basic_open_of_variable 0 := by
    obtain ⟨y⟩ := (inferInstance : Nonempty (basic_open_of_variable 0))
    exact (genericPoint_specializes y.1).mem_open (basic_open_of_variable 0).isOpen y.2
  have hmem : ∀ x (hx : x ∈ basic_open_of_variable 0), x ∈ Z →
      I ≤ (hU.primeIdealOf ⟨x, hx⟩).asIdeal := by
    intro x hx h_is_integral_20
    have hq : hU.primeIdealOf ⟨x, hx⟩ ∈ hU.fromSpec ⁻¹' (Z : Set proj_scheme) := by
      change hU.fromSpec _ ∈ (Z : Set proj_scheme)
      rw [hU.fromSpec_primeIdealOf]
      exact h_is_integral_20
    rw [hI] at hq
    exact (PrimeSpectrum.mem_zeroLocus _ _).1 hq
  have hI0 : I ≠ ⊥ := by
    rintro rfl
    apply generic_point_not_in_proper_closed Z morphism_evaluation_at_points
    have hq : hU.primeIdealOf ⟨_, hη⟩ ∈ hU.fromSpec ⁻¹' (Z : Set proj_scheme) := by
      rw [hI]
      simp only [Submodule.bot_coe, PrimeSpectrum.zeroLocus_singleton_zero]
      exact Set.mem_univ _
    have h2 : hU.fromSpec (hU.primeIdealOf ⟨_, hη⟩) ∈ Z := hq
    rwa [hU.fromSpec_primeIdealOf] at h2
  obtain ⟨g, h_sum_bound_5, hg0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI0
  refine ⟨g, hg0, fun x hx h_is_integral_20 hxg => ?_⟩
  have hb : hU.primeIdealOf ⟨x, hx⟩ ∈ hU.fromSpec ⁻¹ᵁ proj_scheme.basicOpen g := by
    change hU.fromSpec _ ∈ proj_scheme.basicOpen g
    rw [hU.fromSpec_primeIdealOf]
    exact hxg
  rw [hU.fromSpec_preimage_basicOpen] at hb
  exact (PrimeSpectrum.mem_basicOpen _ _).1 hb (hmem x hx h_is_integral_20 h_sum_bound_5)

private lemma aeval_vanishes_on_complement_of_basic_open (e : Γ(proj_scheme, basic_open_of_variable 0) ≃+* Polynomial ℚ)
    (he : ∀ (x : proj_scheme) (hx : x ∈ basic_open_of_variable 0),
      algebraMap _ proj_scheme.functionField
          (proj_scheme.presheaf.germ (basic_open_of_variable 0) x hx (e.symm Polynomial.X)) =
        coordinate_pair (0 + 1) / coordinate_pair 0)
    (g : Γ(proj_scheme, basic_open_of_variable 0)) (x : proj_scheme) (hx : x ∈ basic_open_of_variable 0)
    (hxg : x ∉ proj_scheme.basicOpen g) (s : proj_scheme.presheaf.stalk x)
    (hs : algebraMap _ proj_scheme.functionField s = function_field_element_from_localization)
    (F : Type) [Field F] [Algebra ℚ F] (ι : proj_scheme.residueField x ≃+* F) :
    Polynomial.aeval (ι ((proj_scheme.residue x).hom s)) (e g) = 0 := by
  have hX : proj_scheme.presheaf.germ (basic_open_of_variable 0) x hx (e.symm Polynomial.X) = s := by
    apply IsFractionRing.injective (proj_scheme.presheaf.stalk x)
      proj_scheme.functionField
    rw [he x hx, hs]
    simp [coordinate_pair]
  let φ : Polynomial ℚ →+* proj_scheme.presheaf.stalk x :=
    (proj_scheme.presheaf.germ (basic_open_of_variable 0) x hx).hom.comp e.symm.toRingHom
  let ψ : proj_scheme.presheaf.stalk x →+* F :=
    ι.toRingHom.comp (proj_scheme.residue x).hom
  have hφ : φ (e g) = proj_scheme.presheaf.germ (basic_open_of_variable 0) x hx g := by
    simp [φ]
  have norm_sq_eq_2 : ¬ IsUnit (proj_scheme.presheaf.germ (basic_open_of_variable 0) x hx g) :=
    fun h => hxg ((Scheme.mem_basicOpen _ _ _ hx).2 h)
  have hres : ψ (φ (e g)) = 0 := by
    have h0 : IsLocalRing.residue _ (proj_scheme.presheaf.germ (basic_open_of_variable 0) x hx g) = 0 :=
      (IsLocalRing.residue_eq_zero_iff _).2 norm_sq_eq_2
    simp only [ψ, RingHom.coe_comp, Function.comp_apply, hφ]
    exact (congrArg ι h0).trans (map_zero _)
  have hC : (ψ.comp φ).comp Polynomial.C = algebraMap ℚ F :=
    RingHom.ext fun q => by rw [eq_ratCast, eq_ratCast]
  have homogeneous_form_eval_diophantine_approximation_main_2 : (ψ.comp φ) Polynomial.X = ι ((proj_scheme.residue x).hom s) := by
    simp only [RingHom.coe_comp, Function.comp_apply, ψ, φ, RingEquiv.toRingHom_eq_coe,
      RingHom.coe_coe, hX]
  rw [Polynomial.aeval_def, ← hC, ← homogeneous_form_eval_diophantine_approximation_main_2, ← ring_hom_eval2_formula]
  exact hres

theorem main_result_139 : implies_monic_polynomial_vanishing := by
  intro coefficients_realizable_as_mvpolynomials Z morphism_evaluation_at_points
  obtain ⟨e, he⟩ := coefficients_realizable_as_mvpolynomials 0
  obtain ⟨g, hg0, h_u_mem⟩ := exists_nonvanishing_section_on_proper_closed Z morphism_evaluation_at_points
  have rational_in_zmultiples_implies_zero : e g ≠ 0 := (map_ne_zero_iff e e.injective).2 hg0
  refine ⟨e g * Polynomial.C (e g).leadingCoeff⁻¹, Polynomial.monic_mul_leadingCoeff_inv rational_in_zmultiples_implies_zero, ?_⟩
  intro F _ _ P s hs h_poly_cond
  let x : proj_scheme := P.pt
  let s' : proj_scheme.presheaf.stalk x := s
  have hs' : algebraMap _ proj_scheme.functionField s' = function_field_element_from_localization := hs
  have hx : x ∈ basic_open_of_variable 0 := (main_result_holds_2 x).1.2 ⟨s', hs'⟩
  have bounded_integral_power_and_root :
      Polynomial.aeval (P.iso ((instance_kahler_differential_scheme_theory_2.X.residue P.pt).hom s)) (e g) = 0 :=
    aeval_vanishes_on_complement_of_basic_open e he g x hx (h_u_mem x hx h_poly_cond) s' hs' F P.iso
  simp [bounded_integral_power_and_root]

end bounded_height_framework.V.extended_scheme_height_properties
