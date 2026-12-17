module
public import Proofs.proj_scheme_proper_smooth
public import Proofs.height_bound_conjecture_3
public import Proofs.diophantine_height_bounds

@[expose] public section

namespace bounded_height_framework.V.extended_scheme_height_properties

open AlgebraicGeometry NumberField Module V_structure

section

attribute [-instance] V_structure.charZero_instance_V_K

def implication_prop_kahler_differential_scheme_theory : Prop := height_bound_conjecture_kahler_differential_scheme_theory → diophantine_approximation_height_bounds.uniform_height_bound_exists_diophantine_approximation_height_bounds

def local_ring_iso_to_rat_poly_kahler_differential_scheme_theory_2 : Prop :=
  ∀ b : Fin 2, ∃ e : Γ(proj_scheme, basic_open_of_variable b) ≃+* Polynomial ℚ,
    ∀ (x : proj_scheme) (hx : x ∈ basic_open_of_variable b),
      algebraMap _ proj_scheme.functionField
          (proj_scheme.presheaf.germ (basic_open_of_variable b) x hx (e.symm Polynomial.X)) =
        coordinate_pair (b + 1) / coordinate_pair b

def all_stalks_regular : Prop :=
  ∀ y : proj_scheme, IsRegularLocalRing (proj_scheme.presheaf.stalk y)

def iso_implies_regular : Prop := local_ring_iso_to_rat_poly_kahler_differential_scheme_theory_2 → all_stalks_regular

def prime_element_generation : Prop :=
  ∀ b : Fin 2, ∃ h : Γ(proj_scheme, basic_open_of_variable b),
    (affine_open_cover b).2.fromSpec ⁻¹' (zero_locus_closed_set : Set proj_scheme) =
        PrimeSpectrum.zeroLocus {h} ∧
      (Ideal.span {h}).IsRadical ∧
      ∀ (x : proj_scheme) (hx : x ∈ basic_open_of_variable b),
        algebraMap _ proj_scheme.functionField
            (proj_scheme.presheaf.germ (basic_open_of_variable b) x hx h) =
          evaluate_polynomial_at_coordinates b

def implies_principal_ideal_on_two_opens : Prop := local_ring_iso_to_rat_poly_kahler_differential_scheme_theory_2 → prime_element_generation

def principal_ideal_on_two_opens : Prop :=
  ∀ b : Fin 2, ∃ h : Γ(proj_scheme, basic_open_of_variable b),
    vanishing_ideal_sheaf_data.ideal (affine_open_cover b) = Ideal.span {h} ∧
      ∀ (x : proj_scheme) (hx : x ∈ basic_open_of_variable b),
        algebraMap _ proj_scheme.functionField
            (proj_scheme.presheaf.germ (basic_open_of_variable b) x hx h) =
          evaluate_polynomial_at_coordinates b

def implies_principal_ideal_from : Prop := prime_element_generation → principal_ideal_on_two_opens

def stalk_finite_generation_ideal_factorization : Prop :=
  ∀ y : proj_scheme, ∃ (U : proj_scheme.affineOpens) (hy : y ∈ U.1) (n : ℕ)
    (f : Fin n → Γ(proj_scheme, U.1)) (J : Finset (Fin n)),
    is_standard_local_ring (proj_scheme.presheaf.stalk y) n
        (fun i => proj_scheme.presheaf.germ U.1 y hy (f i)) ∧
      vanishing_ideal_sheaf_data.ideal U = Ideal.span {∏ i ∈ J, f i}

def implies_stalk_finite_gen_chain : Prop :=
  local_ring_iso_to_rat_poly_kahler_differential_scheme_theory_2 → principal_ideal_on_two_opens → stalk_finite_generation_ideal_factorization

def principal_ideal_implies_vanishing_kahler_differential_scheme_theory_2 : Prop :=
  principal_ideal_on_two_opens →
    ∀ i, instance_kahler_differential_scheme_theory_2.ideal_sheaf_vanishing_condition vanishing_ideal_sheaf_data 0 (kaehler_differential_section i)

def coordinate_predicate_at_level : Prop :=
  instance_kahler_differential_scheme_theory_2.ideal_sheaf_polynomial_vanishing vanishing_ideal_sheaf_data cubic_polynomial_kahler_differential_scheme_theory

def implies_coordinate_predicate : Prop :=
  principal_ideal_on_two_opens → coordinate_predicate_at_level

def valuation_bound_for_number_field_elements : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [Algebra ℚ F] (x : F), x ≠ 0 → x ≠ 1 →
    instance_kahler_differential_scheme_theory_2.normalized_height_sum vanishing_ideal_sheaf_data ![1, x] ≤ diophantine_approximation_height_bounds.normalized_varying_places_height x

def implies_valuation_bound_kahler_differential_scheme_theory_2 : Prop := coordinate_predicate_at_level → valuation_bound_for_number_field_elements

def existence_of_point_with_prescribed_residue : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : F),
    ∃ (P : instance_kahler_differential_scheme_theory_2.pointed_stalk_hom (IntermediateField.adjoin ℚ {x}))
      (s : instance_kahler_differential_scheme_theory_2.X.presheaf.stalk P.pt),
      algebraMap _ instance_kahler_differential_scheme_theory_2.K s = second_coordinate_kahler_differential_scheme_theory ∧
        P.iso ((instance_kahler_differential_scheme_theory_2.X.residue P.pt).hom s) =
          ⟨x, IntermediateField.mem_adjoin_simple_self ℚ x⟩

def implies_existence_of_residue_points : Prop := local_ring_iso_to_rat_poly_kahler_differential_scheme_theory_2 → existence_of_point_with_prescribed_residue

def coordinate_membership_from_residue_kahler_differential_scheme_theory_2 : Prop :=
  ∀ (F : Type) [Field F] [Algebra ℚ F] (P : instance_kahler_differential_scheme_theory_2.pointed_stalk_hom F)
    (s : instance_kahler_differential_scheme_theory_2.X.presheaf.stalk P.pt) (x : F),
    algebraMap _ instance_kahler_differential_scheme_theory_2.K s = second_coordinate_kahler_differential_scheme_theory →
    P.iso ((instance_kahler_differential_scheme_theory_2.X.residue P.pt).hom s) = x →
    projective_coordinate_condition P instance_kahler_differential_scheme_theory_2.coord ![1, x] ∧ projective_coordinate_condition P kaehler_differential_section ![1, x]

def principal_ideal_implies_point_outside_support_kahler_differential_scheme_theory_3 : Prop :=
  principal_ideal_on_two_opens →
    ∀ (F : Type) [Field F] [Algebra ℚ F] (P : instance_kahler_differential_scheme_theory_2.pointed_stalk_hom F)
      (s : instance_kahler_differential_scheme_theory_2.X.presheaf.stalk P.pt) (x : F),
      algebraMap _ instance_kahler_differential_scheme_theory_2.K s = second_coordinate_kahler_differential_scheme_theory →
      P.iso ((instance_kahler_differential_scheme_theory_2.X.residue P.pt).hom s) = x → x ≠ 0 → x ≠ 1 →
      P.pt ∉ vanishing_ideal_sheaf_data.support

def monic_polynomial_vanishing_on_closeds : Prop :=
  ∀ Z : TopologicalSpace.Closeds instance_kahler_differential_scheme_theory_2.X, Z ≠ ⊤ →
    ∃ f : Polynomial ℚ, f.Monic ∧
      ∀ (F : Type) [Field F] [Algebra ℚ F] (P : instance_kahler_differential_scheme_theory_2.pointed_stalk_hom F)
        (s : instance_kahler_differential_scheme_theory_2.X.presheaf.stalk P.pt),
        algebraMap _ instance_kahler_differential_scheme_theory_2.K s = second_coordinate_kahler_differential_scheme_theory → P.pt ∈ Z →
        Polynomial.aeval (P.iso ((instance_kahler_differential_scheme_theory_2.X.residue P.pt).hom s)) f = 0

def implies_monic_polynomial_vanishing : Prop := local_ring_iso_to_rat_poly_kahler_differential_scheme_theory_2 → monic_polynomial_vanishing_on_closeds

def log_height_pair_eq_log_height_one_kahler_differential_scheme_theory_2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : F),
    Height.logHeight ![1, x] = Height.logHeight₁ x

def height_discriminant_monotone_in_extension_kahler_differential_scheme_theory_2 : Prop :=
  ∀ (L F : Type) [Field L] [NumberField L] [Field F] [NumberField F] [Algebra L F] (x : L),
    x ≠ 0 → x ≠ 1 →
    diophantine_approximation_height_bounds.normalized_varying_places_height x + Real.log |(discr L : ℝ)| / finrank ℚ L ≤
      diophantine_approximation_height_bounds.normalized_varying_places_height (algebraMap L F x) + Real.log |(discr F : ℝ)| / finrank ℚ F

end

end bounded_height_framework.V.extended_scheme_height_properties
