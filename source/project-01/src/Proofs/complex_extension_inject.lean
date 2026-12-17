module
public import Proofs.extended_algebra_domain
public import Proofs.automorphism_uniform_density
public import Proofs.derivation_localization_2
public import Proofs.fraction_ring_instances
public import Proofs.graded_localization_wronskian

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Matrix Complex

variable {g : ℕ}

open bounded_height_framework_2.base_hypotheses_spectral_sl2_analytic_3

abbrev complex_extension_type (g : ℕ) : Type := fraction_ring_of_comm_ring (extended_algebra_abbreviation g)

instance : Algebra ℂ (complex_extension_type g) := fraction_ring_of_comm_ring.fraction_ring_k_algebra ℂ (extended_algebra_abbreviation g)

instance : IsScalarTower ℂ (extended_algebra_abbreviation g) (complex_extension_type g) := IsScalarTower.of_algebraMap_eq fun _ => rfl

instance : CharZero (complex_extension_type g) := charZero_of_injective_algebraMap (algebraMap ℂ (complex_extension_type g)).injective

def alg_hom_to_extension (g : ℕ) : localized_ring_gaussian_theta_transformations g →ₐ[ℂ] complex_extension_type g :=
  (IsScalarTower.toAlgHom ℂ (extended_algebra_abbreviation g) (complex_extension_type g)).comp (include_algebra_map g)

theorem alg_hom_to_extension_injective : Function.Injective (alg_hom_to_extension g) :=
  (IsFractionRing.injective (extended_algebra_abbreviation g) (complex_extension_type g)).comp include_map_injective

def fraction_ring_lift_to_target (g : ℕ) : FractionRing (localized_ring_gaussian_theta_transformations g) →+* complex_extension_type g :=
  IsFractionRing.lift (g := (alg_hom_to_extension g).toRingHom) alg_hom_to_extension_injective

def algebra_map_coefficient (M : ℕ) (c : derivation_rank_kernel_structure g M) : complex_extension_type g :=
  algebraMap (extended_algebra_abbreviation g) (complex_extension_type g) (normalized_polynomial M c)

theorem algebra_map_coefficient_nonzero (M : ℕ) (c : derivation_rank_kernel_structure g M) : algebra_map_coefficient M c ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (nonzero_gaussian_theta_transformations M c)

def derivation_for_index (j : Fin g) : Derivation ℂ (complex_extension_type g) (complex_extension_type g) :=
  (derivation_extension_to_localization (nonZeroDivisors (extended_algebra_abbreviation g)) (derivation_j j)).choose

@[simp]
theorem derivation_vanishes_on_algebra_image (j : Fin g) (F : extended_algebra_abbreviation g) :
    derivation_for_index j (algebraMap (extended_algebra_abbreviation g) (complex_extension_type g) F) =
      algebraMap (extended_algebra_abbreviation g) (complex_extension_type g) (derivation_j j F) :=
  (derivation_extension_to_localization (nonZeroDivisors (extended_algebra_abbreviation g)) (derivation_j j)).choose_spec F

def evaluation_via_monomial_map (M : ℕ) (e : derivation_rank_kernel_structure g M) (j : Fin g) : complex_extension_type g :=
  alg_hom_to_extension g (scalar_at_none g * matrix_function_in_ring {j} M e)

def scaled_squared_generator (g c : ℕ) : complex_extension_type g := c * alg_hom_to_extension g (scalar_at_none g ^ 2)

structure lifting_data_structure_gaussian_theta_transformations (g M c : ℕ) (B : Type) [CommRing B] [Algebra B (complex_extension_type g)] where
  injective : Function.Injective (algebraMap B (complex_extension_type g))
  mem_range : ∀ b : B, algebraMap B (complex_extension_type g) b ∈ (fraction_ring_lift_to_target g).range
  two_is_unit_in_odd_char : IsUnit (2 : B)
  root : B
  root_map_eq : algebraMap B (complex_extension_type g) root = algebraMap ℂ (complex_extension_type g) (root_of_unity_exponential M)
  null : derivation_rank_kernel_structure g M → B
  lift_compat_3 : ∀ a, algebraMap B (complex_extension_type g) (null a) = alg_hom_to_extension g (theta_series_with_characteristic M a)
  minor : (Fin g → derivation_rank_kernel_structure g M) → B
  minor_determinant_eq : ∀ E, algebraMap B (complex_extension_type g) (minor E) = c * alg_hom_to_extension g (frame_determinant_element M E)
  h_span_eq_top : Ideal.span (Set.range minor) = ⊤
  null_span_top : ∀ s, Ideal.span (null '' {a | same_parity_mod_two a s}) = ⊤

end bounded_height_framework_2.gaussian_theta_transformations
