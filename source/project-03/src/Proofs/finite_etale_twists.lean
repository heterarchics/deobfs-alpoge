import Proofs.locally_quasi_finite_norm
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.neron_group_law_main_theorems
open CategoryTheory AlgebraicGeometry Limits MonObj CartesianMonoidalCategory NumberField IsDedekindDomain
open smooth_frame_approximation_height_bounds bounded_height_framework.gaussian_theta_transformations.Dual Module

abbrev finite_etale_group_over_spec (R : Type) [CommRing R] : Type 1 := Grp (Over (Spec (.of R)))

abbrev map_graded_complex {R S : Type} [CommRing R] [CommRing S] (e : R →+* S) (G : finite_etale_group_over_spec R) : finite_etale_group_over_spec S :=
  (Over.pullback (Spec.map (CommRingCat.ofHom e))).mapGrp.obj G

def finite_etale_cover_from_add_monoid_algebra (R : Type) [CommRing R] (r : ℕ) : finite_etale_group_over_spec R :=
  .mk ((Spec (.of (AddMonoidAlgebra R (Fin r → ℤ)))).asOver (Spec (.of R)))

variable {k : Type} [Field k]

def is_twist_of (T : finite_etale_group_over_spec k) : Prop :=
  ∃ r, Nonempty (map_graded_complex (algebraMap k (AlgebraicClosure k)) T ≅ finite_etale_cover_from_add_monoid_algebra _ r)

def is_covered_by_twist (G : finite_etale_group_over_spec k) : Prop := ∃ (T : finite_etale_group_over_spec k) (B : geometrically_integral_proper_over_spec k) (i : T ⟶ G)
  (π : G ⟶ .mk B.toOver), is_twist_of T ∧ Surjective π.hom.hom.left ∧ IsPullback i.hom.hom (toUnit _) π.hom.hom η

def has_open_immersion_cover (G : finite_etale_group_over_spec k) : Prop :=
  ∃ (G₀ : finite_etale_group_over_spec k) (j : G₀ ⟶ G), IsOpenImmersion j.hom.hom.left ∧ is_covered_by_twist G₀

variable {R : Type} [CommRing R] [Algebra R k] {A : geometrically_integral_proper_over_spec k}

def coupling_measure_structure (𝒩 : smooth_model_structure A R) (_ : GrpObj (Over.mk 𝒩.hom)) : Prop :=
  ∃ φ : Grp.mk A.toOver ⟶ map_graded_complex (algebraMap R k) (.mk (Over.mk 𝒩.hom)),
    φ.hom.hom.left ≫ pullback.fst _ _ = 𝒩.build_monic_poly

def is_good_neron (𝒩 : smooth_model_structure A R) : Prop := ∃ law : GrpObj (Over.mk 𝒩.hom), coupling_measure_structure 𝒩 law ∧
  ∀ (κ : Type) [Field κ] (e : R →+* κ), Function.Surjective e →
    has_open_immersion_cover (map_graded_complex e (.mk (Over.mk 𝒩.hom)))

def height_spectrum_set [NumberField k] (m : transcendence_basis_data_gaussian_theta_transformations k A.functionField_abelian_scheme_morphisms A.dim) : Set ℝ := {H |
  base_change_transfer k A.functionField_abelian_scheme_morphisms fun L' K' _ _ _ _ _ => height_bound_condition_smooth_frame_approximation_height_bounds m (integral_form_conductor_set L' (𝓞 L') (m.canonical_kahler_generator L' K')) H}

def minimal_height_neron_group_law_main_theorems [NumberField k] (m : transcendence_basis_data_gaussian_theta_transformations k A.functionField_abelian_scheme_morphisms A.dim) : ℝ := sInf (height_spectrum_set m)

def base_change_over_spec : Prop := ∀ (k R : Type) [Field k] [CommRing R] [Algebra R k] (A : geometrically_integral_proper_over_spec k)
  (𝒩 : smooth_model_structure A R), 𝒩.unique_extension_property_neron_model_extension_sets → ∃! law, coupling_measure_structure 𝒩 law

def good_neron_implies_property : Prop := ∀ (K : Type) [Field K] [NumberField K] (A : geometrically_integral_proper_over_spec K) (𝒩 : smooth_model_structure A (𝓞 K)),
  is_good_neron 𝒩 → valuation_independence_main_theorems.locally_quasi_finite_condition 𝒩

def height_bound_equivalence : Prop := ∀ (K L : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] [NumberField L]
  (A : geometrically_integral_proper_over_spec K) (m : transcendence_basis_data_gaussian_theta_transformations K A.functionField_abelian_scheme_morphisms A.dim) (b : K →+* L) (A' : geometrically_integral_proper_over_spec L)
  [Algebra A.functionField_abelian_scheme_morphisms A'.functionField_abelian_scheme_morphisms], m.place_good_condition →
  commuting_square_compatible b (algebraMap K _) (algebraMap L _) (algebraMap A.functionField_abelian_scheme_morphisms A'.functionField_abelian_scheme_morphisms) →
    ∀ 𝒢 𝒩 : smooth_model_structure A' (𝓞 L), is_good_neron 𝒢 → 𝒩.unique_extension_property_neron_model_extension_sets ∨ 𝒩 = 𝒢 →
      ∀ H, height_bound_condition_smooth_frame_approximation_height_bounds m (𝒩.coeff_submodule (m.canonical_kahler_generator L A'.functionField_abelian_scheme_morphisms)) H ↔ minimal_height_neron_group_law_main_theorems m ≤ H

def glb_height_condition (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  dual_height_bound_scheme C fun _ _ _ _ m H => IsGLB (height_spectrum_set m) (minimal_height_neron_group_law_main_theorems m) ∧ minimal_height_neron_group_law_main_theorems m ≤ H

def height_lower_bound_existence_neron_group_law_main_theorems : Prop := ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (g : ℕ) (a C : ℝ),
  0 < g → a < g / 2 → ∃ (A : geometrically_integral_proper_over_spec K) (S : Finset (HeightOneSpectrum (𝓞 K)))
    (m : transcendence_basis_data_gaussian_theta_transformations K A.functionField_abelian_scheme_morphisms A.dim), A.dim = g ∧ (∀ w ∉ S, A.galois_triviality_on_torsion w) ∧ m.place_good_condition ∧
      a * ((∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|) / finrank ℚ K) + C < minimal_height_neron_group_law_main_theorems m

def evaluation_continuity_factorization : Prop := ∀ (k : Type) [Field k], (∀ r, is_covered_by_twist (finite_etale_cover_from_add_monoid_algebra k r)) ∧
  ∀ B : geometrically_integral_proper_over_spec k, is_covered_by_twist (.mk B.toOver)

def existence_of_curves : Prop := ∀ g, ∃ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) (_ : NumberField K) (A : geometrically_integral_proper_over_spec K)
  (𝒩 : smooth_model_structure A (𝓞 K)), A.dim = g ∧ 𝒩.unique_extension_property_neron_model_extension_sets ∧ is_good_neron 𝒩

end bounded_height_framework.gaussian_theta_transformations.neron_group_law_main_theorems
