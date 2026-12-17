module
public import Proofs.complex_extension_inject
public import Proofs.cyclotomic_theta_transform
public import Proofs.graded_localization_algebra

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Matrix Complex

variable {g : ℕ}

open bounded_height_framework_2.base_hypotheses_spectral_sl2_analytic_3 bounded_height_framework_2.graded_localization_algebra

private theorem gaussian_sum_algebra_map_compatibility (F : localized_ring_gaussian_theta_transformations g) :
    alg_hom_to_extension g F = algebraMap (extended_algebra_abbreviation g) (complex_extension_type g) (include_algebra_map g F) := rfl

theorem numerator_vanishes_on_fraction_ring (j : Fin g) (x : FractionRing (localized_ring_gaussian_theta_transformations g)) :
    derivation_for_index j (fraction_ring_lift_to_target g x) = 0 := by
  have hb : ∀ F : localized_ring_gaussian_theta_transformations g,
      derivation_for_index j (fraction_ring_lift_to_target g (algebraMap (localized_ring_gaussian_theta_transformations g) (FractionRing (localized_ring_gaussian_theta_transformations g)) F)) = 0 := by
    intro F
    rw [fraction_ring_lift_to_target, IsFractionRing.lift_algebraMap]
    change derivation_for_index j (alg_hom_to_extension g F) = 0
    rw [gaussian_sum_algebra_map_compatibility, derivation_vanishes_on_algebra_image, derivation_j_kills_base, map_zero]
  obtain ⟨p, q, -, rfl⟩ := IsFractionRing.div_surjective (A := localized_ring_gaussian_theta_transformations g) x
  rw [map_div₀, Derivation.leibniz_div, hb, hb]
  simp

private theorem root_of_unity_power_weighted_homogeneous_main_theorem {M : ℕ} (hM : 0 < M) : root_of_unity_exponential M ^ (8 * M) = exp (2 * Real.pi * I / M) := by
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [root_of_unity_exponential, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  field_simp

theorem lifting_data_structure_gaussian_theta_transformations.ring_endomorphism_preserves_algebraic_image {M c : ℕ} {B : Type} [CommRing B] [Algebra B (complex_extension_type g)] (hM : 0 < M)
    (T : lifting_data_structure_gaussian_theta_transformations g M c B) {x : ℂ} (hx : x ∈ cyclotomic_subalgebra M) :
    ∃ b : B, algebraMap B (complex_extension_type g) b = algebraMap ℂ (complex_extension_type g) x := by
  rw [cyclotomic_subalgebra] at hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact ⟨T.root ^ (8 * M), by rw [map_pow, T.root_map_eq, ← map_pow, root_of_unity_power_weighted_homogeneous_main_theorem hM]⟩
  | algebraMap n => exact ⟨n, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨⟨b, hb⟩, b', hb'⟩ := And.intro hx hy
    exact ⟨b + b', by rw [(algebraMap B (complex_extension_type g)).map_add, (algebraMap ℂ (complex_extension_type g)).map_add, hb, hb']⟩
  | mul x y _ _ hx hy =>
    obtain ⟨⟨b, hb⟩, b', hb'⟩ := And.intro hx hy
    exact ⟨b * b', by rw [(algebraMap B (complex_extension_type g)).map_mul, (algebraMap ℂ (complex_extension_type g)).map_mul, hb, hb']⟩

private abbrev gowers_sphere_energy_bounds (g M : ℕ) :=
  derivation_rank_kernel_structure g M × derivation_rank_kernel_structure g M × derivation_rank_kernel_structure g M × derivation_rank_kernel_structure g M

private theorem ideal_span_top_membership {B V : Type} [CommRing B] [AddCommGroup V] [Module B V] {S : Submodule B V}
    {v : V} {s : Set B} (hs : Ideal.span s = ⊤) (h : ∀ β ∈ s, β • v ∈ S) : v ∈ S := by
  have hle : Ideal.span s ≤ S.comap (LinearMap.toSpanSingleton B V v) :=
    Ideal.span_le.2 fun β hβ => by simpa using h β hβ
  rw [hs] at hle
  simpa using hle (Submodule.mem_top : (1 : B) ∈ ⊤)

private theorem exists_common_divisor_for_triple {M : ℕ} (hM : 0 < M) (h2 : 2 ∣ M) (a b c : derivation_rank_kernel_structure g M) :
    ∃ s : derivation_rank_kernel_structure g M, ∀ d, same_parity_mod_two d s → even_sum_of_four_quadruples a b c d := by
  have hM2 : 2 ≤ M := Nat.le_of_dvd hM h2
  refine ⟨(fun j => ⟨((a.1 j : ℕ) + b.1 j + c.1 j) % 2, by omega⟩,
    fun j => ⟨((a.2 j : ℕ) + b.2 j + c.2 j) % 2, by omega⟩), fun d hd j => ?_⟩
  have h1 : (d.1 j : ℕ) % 2 = ((a.1 j : ℕ) + b.1 j + c.1 j) % 2 % 2 := (hd j).1
  have h_coeff_eq_13 : (d.2 j : ℕ) % 2 = ((a.2 j : ℕ) + b.2 j + c.2 j) % 2 % 2 := (hd j).2
  constructor <;> rw [Nat.even_iff] <;> omega

private theorem lifting_data_structure_gaussian_theta_transformations.power_two_scalar_in_submodule {M c₀ : ℕ} {B V : Type} [CommRing B] [Algebra B (complex_extension_type g)]
    [AddCommGroup V] [Module B V] (hM : 0 < M) (h2 : 2 ∣ M) (T : lifting_data_structure_gaussian_theta_transformations g M c₀ B) {S : Submodule B V}
    {v : V} (a b : derivation_rank_kernel_structure g M) (n : ℕ)
    (h : ∀ c d, even_sum_of_four_quadruples a b c d → ((2 : B) ^ n * T.null c * T.null d) • v ∈ S) : v ∈ S := by
  refine ideal_span_top_membership (T.null_span_top a) ?_
  rintro _ ⟨c, -, rfl⟩
  obtain ⟨s, hs⟩ := exists_common_divisor_for_triple hM h2 a b c
  refine ideal_span_top_membership (T.null_span_top s) ?_
  rintro _ ⟨d, hd, rfl⟩
  rw [smul_smul, ← Submodule.smul_mem_iff_of_isUnit S (T.two_is_unit_in_odd_char.pow n), smul_smul]
  convert h c d (hs d hd) using 2
  ring

private theorem lifting_data_structure_gaussian_theta_transformations.derivation_vanishes_on_algebra_image {M c : ℕ} {B : Type} [CommRing B]
    [Algebra B (complex_extension_type g)] (T : lifting_data_structure_gaussian_theta_transformations g M c B) (j : Fin g) (b : B) :
    derivation_for_index j (algebraMap B (complex_extension_type g) b) = 0 := by
  obtain ⟨x, hx⟩ := RingHom.mem_range.1 (T.mem_range b)
  rw [← hx, numerator_vanishes_on_fraction_ring]

private def lifting_data_structure_gaussian_theta_transformations.derivation {M c : ℕ} {B : Type} [CommRing B] [Algebra B (complex_extension_type g)]
    (T : lifting_data_structure_gaussian_theta_transformations g M c B) (j : Fin g) : Derivation B (complex_extension_type g) (complex_extension_type g) :=
  Derivation.mk'
    { toFun := derivation_for_index j
      map_add' := (derivation_for_index j).map_add
      map_smul' := fun b f => by
        simp only [RingHom.id_apply, Algebra.smul_def, Derivation.leibniz, T.derivation_vanishes_on_algebra_image,
          mul_zero, add_zero, Algebra.algebraMap_self_apply] }
    fun f f' => (derivation_for_index j).leibniz f f'

private theorem lifting_data_structure_gaussian_theta_transformations.derivation_apply_eq_underlying_map {M c : ℕ} {B : Type} [CommRing B] [Algebra B (complex_extension_type g)]
    (T : lifting_data_structure_gaussian_theta_transformations g M c B) (j : Fin g) (f : complex_extension_type g) : T.derivation j f = derivation_for_index j f := rfl

private theorem eval_commutes_with_algebra_map_simultaneous_vanishing_lift (M : ℕ) (j : Fin g) (a : derivation_rank_kernel_structure g M) :
    derivation_for_index j (algebraMap (extended_algebra_abbreviation g) (complex_extension_type g) (normalized_polynomial M a)) =
      algebraMap (extended_algebra_abbreviation g) (complex_extension_type g) (constant_one_element g * extended_polynomial {j} M 1 a) := by
  rw [derivation_vanishes_on_algebra_image, normalized_polynomial, Derivation.leibniz,
    coefficient_at_index_zero, coefficient_cons_multiset, smul_zero, add_zero, smul_eq_mul, Multiset.cons_zero]

private def scaled_algebra_map_embedding (M : ℕ) (b : derivation_rank_kernel_structure g M) : complex_extension_type g :=
  algebraMap (extended_algebra_abbreviation g) (complex_extension_type g) (constant_one_element g ^ 4 * extended_polynomial 0 M 2 b)

private theorem evaluation_determines_element {f f' : extended_algebra_abbreviation g} (h : ∀ x, smooth_function_subalgebra_ring_localization_derivation.pullback_section_to_ring x f = smooth_function_subalgebra_ring_localization_derivation.pullback_section_to_ring x f') :
    f = f' := Subtype.ext (funext h)

private theorem eval_of_scaled_sum (x : opens_sigma_g g) (s : Multiset (Fin g)) (M : ℕ) (r : ℂ)
    (c : derivation_rank_kernel_structure g M) : smooth_function_subalgebra_ring_localization_derivation.pullback_section_to_ring x (extended_polynomial s M r c) =
      rational_point_lattice_term s M (matrix_from_extended_function fun t => x.1 (.inl t)) (r • fun j => x.1 (.inr (some j))) c := rfl

private theorem constant_one_evaluation_at_right_injection (x : opens_sigma_g g) : smooth_function_subalgebra_ring_localization_derivation.pullback_section_to_ring x (constant_one_element g) = x.1 (.inr none) := rfl

private theorem eval_zero_gives_left_inl_none (x : opens_sigma_g g) :
    smooth_function_subalgebra_ring_localization_derivation.pullback_section_to_ring x (include_algebra_map g (scalar_at_none g)) = x.1 (.inl none) := rfl

private theorem eval_of_multiset_sum (x : opens_sigma_g g) (s : Multiset (Fin g)) (M : ℕ)
    (c : derivation_rank_kernel_structure g M) : smooth_function_subalgebra_ring_localization_derivation.pullback_section_to_ring x (include_algebra_map g (matrix_function_in_ring s M c)) =
      rational_point_lattice_term s M (matrix_from_extended_function fun t => x.1 (.inl t)) 0 c := rfl

private theorem commutator_identity_lift {M : ℕ} {a b c d : derivation_rank_kernel_structure g M} (l : gowers_sphere_energy_bounds g M → ℂ)
    (hl : ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ → ∀ (z : Fin g → ℂ) (j : Fin g),
      (2 : ℂ) ^ g * rational_point_lattice_term 0 M τ 0 c * rational_point_lattice_term 0 M τ 0 d *
          (rational_point_lattice_term 0 M τ z b * rational_point_lattice_term {j} M τ z a - rational_point_lattice_term 0 M τ z a * rational_point_lattice_term {j} M τ z b) =
        ∑ x : gowers_sphere_energy_bounds g M, l x * rational_point_lattice_term 0 M τ z x.1 * rational_point_lattice_term 0 M τ z x.2.1 *
          rational_point_lattice_term 0 M τ 0 x.2.2.1 * rational_point_lattice_term {j} M τ 0 x.2.2.2) (j : Fin g) :
    (2 : complex_extension_type g) ^ g * alg_hom_to_extension g (theta_series_with_characteristic M c) * alg_hom_to_extension g (theta_series_with_characteristic M d) *
        (algebra_map_coefficient M b * derivation_for_index j (algebra_map_coefficient M a) -
          algebra_map_coefficient M a * derivation_for_index j (algebra_map_coefficient M b)) =
      ∑ x : gowers_sphere_energy_bounds g M, algebraMap ℂ (complex_extension_type g) (l x) * algebra_map_coefficient M x.1 * algebra_map_coefficient M x.2.1 *
        alg_hom_to_extension g (theta_series_with_characteristic M x.2.2.1) * evaluation_via_monomial_map M x.2.2.2 j := by
  have hA :
      (2 : extended_algebra_abbreviation g) ^ g * include_algebra_map g (theta_series_with_characteristic M c) * include_algebra_map g (theta_series_with_characteristic M d) *
          (normalized_polynomial M b * (constant_one_element g * extended_polynomial {j} M 1 a) -
            normalized_polynomial M a * (constant_one_element g * extended_polynomial {j} M 1 b)) =
        ∑ x : gowers_sphere_energy_bounds g M, algebraMap ℂ (extended_algebra_abbreviation g) (l x) * normalized_polynomial M x.1 * normalized_polynomial M x.2.1 *
          include_algebra_map g (theta_series_with_characteristic M x.2.2.1) * include_algebra_map g (scalar_at_none g * matrix_function_in_ring {j} M x.2.2.2) := by
    refine evaluation_determines_element fun x => ?_
    have h := congrArg (fun t => x.1 (.inr none) ^ 2 * x.1 (.inl none) ^ 2 * t)
      (hl _ x.2 (fun j => x.1 (.inr (some j))) j)
    simp only [Finset.mul_sum] at h
    simp only [map_mul, map_sub, map_sum, map_pow, map_ofNat, AlgHom.commutes, Algebra.algebraMap_self_apply,
      normalized_polynomial, theta_series_with_characteristic, eval_of_scaled_sum, constant_one_evaluation_at_right_injection, eval_zero_gives_left_inl_none,
      eval_of_multiset_sum, one_smul]
    convert h using 1
    · ring
    · exact Finset.sum_congr rfl fun _ _ => by ring
  have h := congrArg (algebraMap (extended_algebra_abbreviation g) (complex_extension_type g)) hA
  simp only [map_mul, map_sub, map_sum, map_pow, map_ofNat,
    ← IsScalarTower.algebraMap_apply ℂ (extended_algebra_abbreviation g) (complex_extension_type g)] at h
  simp only [algebra_map_coefficient, eval_commutes_with_algebra_map_simultaneous_vanishing_lift, evaluation_via_monomial_map, gaussian_sum_algebra_map_compatibility, map_mul]
  linear_combination h

private theorem scaled_commutator_identity_lift {M : ℕ} {e b c d : derivation_rank_kernel_structure g M} (l : gowers_sphere_energy_bounds g M → ℂ)
    (hl : ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ → ∀ (z : Fin g → ℂ) (j : Fin g),
      (2 : ℂ) ^ (g + 1) * rational_point_lattice_term {j} M τ 0 e * rational_point_lattice_term 0 M τ ((2 : ℂ) • z) b *
          rational_point_lattice_term 0 M τ 0 c * rational_point_lattice_term 0 M τ 0 d =
        ∑ x : gowers_sphere_energy_bounds g M, l x * rational_point_lattice_term 0 M τ z x.1 * rational_point_lattice_term 0 M τ z x.2.1 *
          (rational_point_lattice_term 0 M τ z x.2.2.2 * rational_point_lattice_term {j} M τ z x.2.2.1 -
            rational_point_lattice_term 0 M τ z x.2.2.1 * rational_point_lattice_term {j} M τ z x.2.2.2)) (j : Fin g) :
    (2 : complex_extension_type g) ^ (g + 1) * evaluation_via_monomial_map M e j * scaled_algebra_map_embedding M b * alg_hom_to_extension g (theta_series_with_characteristic M c) *
        alg_hom_to_extension g (theta_series_with_characteristic M d) =
      alg_hom_to_extension g (scalar_at_none g) ^ 3 * ∑ x : gowers_sphere_energy_bounds g M, algebraMap ℂ (complex_extension_type g) (l x) *
        algebra_map_coefficient M x.1 * algebra_map_coefficient M x.2.1 *
        (algebra_map_coefficient M x.2.2.2 * derivation_for_index j (algebra_map_coefficient M x.2.2.1) -
          algebra_map_coefficient M x.2.2.1 * derivation_for_index j (algebra_map_coefficient M x.2.2.2)) := by
  have hA :
      (2 : extended_algebra_abbreviation g) ^ (g + 1) * include_algebra_map g (scalar_at_none g * matrix_function_in_ring {j} M e) *
          (constant_one_element g ^ 4 * extended_polynomial 0 M 2 b) * include_algebra_map g (theta_series_with_characteristic M c) *
          include_algebra_map g (theta_series_with_characteristic M d) =
        include_algebra_map g (scalar_at_none g) ^ 3 * ∑ x : gowers_sphere_energy_bounds g M, algebraMap ℂ (extended_algebra_abbreviation g) (l x) *
          normalized_polynomial M x.1 * normalized_polynomial M x.2.1 *
          (normalized_polynomial M x.2.2.2 * (constant_one_element g * extended_polynomial {j} M 1 x.2.2.1) -
            normalized_polynomial M x.2.2.1 * (constant_one_element g * extended_polynomial {j} M 1 x.2.2.2)) := by
    refine evaluation_determines_element fun x => ?_
    have h := congrArg (fun t => x.1 (.inl none) ^ 3 * x.1 (.inr none) ^ 4 * t)
      (hl _ x.2 (fun j => x.1 (.inr (some j))) j)
    simp only [Finset.mul_sum] at h
    simp only [map_mul, map_sub, map_sum, map_pow, map_ofNat, AlgHom.commutes, Algebra.algebraMap_self_apply,
      normalized_polynomial, theta_series_with_characteristic, eval_of_scaled_sum, constant_one_evaluation_at_right_injection, eval_zero_gives_left_inl_none,
      eval_of_multiset_sum, one_smul, Finset.mul_sum]
    convert h using 1
    · ring
    · exact Finset.sum_congr rfl fun _ _ => by ring
  have h := congrArg (algebraMap (extended_algebra_abbreviation g) (complex_extension_type g)) hA
  simp only [map_mul, map_sub, map_sum, map_pow, map_ofNat,
    ← IsScalarTower.algebraMap_apply ℂ (extended_algebra_abbreviation g) (complex_extension_type g)] at h
  simp only [algebra_map_coefficient, eval_commutes_with_algebra_map_simultaneous_vanishing_lift, evaluation_via_monomial_map, scaled_algebra_map_embedding, gaussian_sum_algebra_map_compatibility,
    map_mul, map_pow]
  linear_combination h

private theorem fourth_power_identity_lift {M : ℕ} {c : derivation_rank_kernel_structure g M} (l : gowers_sphere_energy_bounds g M → ℂ)
    (hl : ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ → ∀ z : Fin g → ℂ,
      (2 : ℂ) ^ g * rational_point_lattice_term 0 M τ z c ^ 4 =
        ∑ x : gowers_sphere_energy_bounds g M, l x * rational_point_lattice_term 0 M τ ((2 : ℂ) • z) x.1 * rational_point_lattice_term 0 M τ 0 x.2.1 *
          rational_point_lattice_term 0 M τ 0 x.2.2.1 * rational_point_lattice_term 0 M τ 0 x.2.2.2) :
    alg_hom_to_extension g (scalar_at_none g) ^ 3 * ((2 : complex_extension_type g) ^ g * algebra_map_coefficient M c ^ 4) =
      ∑ x : gowers_sphere_energy_bounds g M, algebraMap ℂ (complex_extension_type g) (l x) * scaled_algebra_map_embedding M x.1 * alg_hom_to_extension g (theta_series_with_characteristic M x.2.1) *
        alg_hom_to_extension g (theta_series_with_characteristic M x.2.2.1) * alg_hom_to_extension g (theta_series_with_characteristic M x.2.2.2) := by
  have hA :
      include_algebra_map g (scalar_at_none g) ^ 3 * ((2 : extended_algebra_abbreviation g) ^ g * normalized_polynomial M c ^ 4) =
        ∑ x : gowers_sphere_energy_bounds g M, algebraMap ℂ (extended_algebra_abbreviation g) (l x) * (constant_one_element g ^ 4 * extended_polynomial 0 M 2 x.1) *
          include_algebra_map g (theta_series_with_characteristic M x.2.1) * include_algebra_map g (theta_series_with_characteristic M x.2.2.1) *
          include_algebra_map g (theta_series_with_characteristic M x.2.2.2) := by
    refine evaluation_determines_element fun x => ?_
    have h := congrArg (fun t => x.1 (.inl none) ^ 3 * x.1 (.inr none) ^ 4 * t)
      (hl _ x.2 (fun j => x.1 (.inr (some j))))
    simp only [Finset.mul_sum] at h
    simp only [map_mul, map_sum, map_pow, map_ofNat, AlgHom.commutes, Algebra.algebraMap_self_apply,
      normalized_polynomial, theta_series_with_characteristic, eval_of_scaled_sum, constant_one_evaluation_at_right_injection, eval_zero_gives_left_inl_none,
      eval_of_multiset_sum, one_smul]
    convert h using 1
    · ring
    · exact Finset.sum_congr rfl fun _ _ => by ring
  have h := congrArg (algebraMap (extended_algebra_abbreviation g) (complex_extension_type g)) hA
  simp only [map_mul, map_sum, map_pow, map_ofNat,
    ← IsScalarTower.algebraMap_apply ℂ (extended_algebra_abbreviation g) (complex_extension_type g)] at h
  simp only [algebra_map_coefficient, scaled_algebra_map_embedding, gaussian_sum_algebra_map_compatibility, map_mul, map_pow]
  linear_combination h

private theorem of_nonzero : alg_hom_to_extension g (scalar_at_none g) ≠ 0 := fun h => by
  obtain ⟨t, ht⟩ := positive_definite_set_nonempty (g := g)
  exact one_ne_zero (congrArg (fun f : localized_ring_gaussian_theta_transformations g => f.1 ⟨fun o => o.elim 1 t, ht⟩)
    (alg_hom_to_extension_injective (h.trans (alg_hom_to_extension g).map_zero.symm)) : (1 : ℂ) = 0)

private theorem lifting_data_structure_gaussian_theta_transformations.commutator_in_span_of_derivations {M c : ℕ} {B : Type} [CommRing B] [Algebra B (complex_extension_type g)] (hM : 0 < M)
    (h2 : 2 ∣ M) (T : lifting_data_structure_gaussian_theta_transformations g M c B) (a b : derivation_rank_kernel_structure g M) :
    (fun j : Fin g => algebra_map_coefficient M b * T.derivation j (algebra_map_coefficient M a) -
      algebra_map_coefficient M a * T.derivation j (algebra_map_coefficient M b)) ∈
        Submodule.span B {v : Fin g → complex_extension_type g | ∃ w ∈ span_power B (algebra_map_coefficient (g := g) M) 2, ∃ e,
          v = w • evaluation_via_monomial_map M e} := by
  refine T.power_two_scalar_in_submodule hM h2 a b g fun c₁ d hcd => ?_
  obtain ⟨l, hl, hrel⟩ := quadruple_product_decomposition hM h2 hcd
  choose β hβ using fun x => T.ring_endomorphism_preserves_algebraic_image hM (hl x)
  have key : ((2 : B) ^ g * T.null c₁ * T.null d) • (fun j => algebra_map_coefficient M b *
      T.derivation j (algebra_map_coefficient M a) - algebra_map_coefficient M a * T.derivation j (algebra_map_coefficient M b)) =
      ∑ x : gowers_sphere_energy_bounds g M, (β x * T.null x.2.2.1) •
        ((algebra_map_coefficient M x.1 * algebra_map_coefficient M x.2.1) • evaluation_via_monomial_map M x.2.2.2) := by
    funext j
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    simp only [Algebra.smul_def, map_mul (algebraMap B _), map_pow (algebraMap B _), map_ofNat (algebraMap B _),
      T.lift_compat_3, hβ, lifting_data_structure_gaussian_theta_transformations.derivation_apply_eq_underlying_map]
    exact (commutator_identity_lift l hrel j).trans (Finset.sum_congr rfl fun x _ => by ring)
  rw [key]
  exact Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨_, product_in_valuation_ring_graded_localization_algebra (element_in_first_graded_piece _ x.1) (element_in_first_graded_piece _ x.2.1), x.2.2.2, rfl⟩)

private theorem lifting_data_structure_gaussian_theta_transformations.scaled_basis_in_span_of_commutators {M c : ℕ} {B : Type} [CommRing B] [Algebra B (complex_extension_type g)]
    (hM : 0 < M) (h2 : 2 ∣ M) (T : lifting_data_structure_gaussian_theta_transformations g M c B) (b e : derivation_rank_kernel_structure g M) :
    (scaled_algebra_map_embedding M b / alg_hom_to_extension g (scalar_at_none g) ^ 3) • evaluation_via_monomial_map M e ∈
      Submodule.span B {v : Fin g → complex_extension_type g | ∃ w ∈ span_power B (algebra_map_coefficient (g := g) M) 2, ∃ a b,
        v = w • fun j : Fin g =>
        algebra_map_coefficient M b * T.derivation j (algebra_map_coefficient M a) -
          algebra_map_coefficient M a * T.derivation j (algebra_map_coefficient M b)} := by
  refine T.power_two_scalar_in_submodule hM h2 e b (g + 1) fun c₁ d hcd => ?_
  obtain ⟨l, hl, hrel⟩ := scaled_product_decomposition hM h2 hcd
  choose β hβ using fun x => T.ring_endomorphism_preserves_algebraic_image hM (hl x)
  have hκ := pow_ne_zero 3 (of_nonzero (g := g))
  have key : ((2 : B) ^ (g + 1) * T.null c₁ * T.null d) •
      ((scaled_algebra_map_embedding M b / alg_hom_to_extension g (scalar_at_none g) ^ 3) • evaluation_via_monomial_map M e) =
      ∑ x : gowers_sphere_energy_bounds g M, β x • ((algebra_map_coefficient M x.1 * algebra_map_coefficient M x.2.1) • fun j =>
        algebra_map_coefficient M x.2.2.2 * T.derivation j (algebra_map_coefficient M x.2.2.1) -
          algebra_map_coefficient M x.2.2.1 * T.derivation j (algebra_map_coefficient M x.2.2.2)) := by
    funext j
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    simp only [Algebra.smul_def, map_mul (algebraMap B _), map_pow (algebraMap B _), map_ofNat (algebraMap B _),
      T.lift_compat_3, hβ, lifting_data_structure_gaussian_theta_transformations.derivation_apply_eq_underlying_map]
    calc _ = (2 : complex_extension_type g) ^ (g + 1) * evaluation_via_monomial_map M e j * scaled_algebra_map_embedding M b *
          alg_hom_to_extension g (theta_series_with_characteristic M c₁) * alg_hom_to_extension g (theta_series_with_characteristic M d) / alg_hom_to_extension g (scalar_at_none g) ^ 3 := by
          ring
      _ = alg_hom_to_extension g (scalar_at_none g) ^ 3 * (∑ x : gowers_sphere_energy_bounds g M, algebraMap ℂ (complex_extension_type g) (l x) *
          algebra_map_coefficient M x.1 * algebra_map_coefficient M x.2.1 *
          (algebra_map_coefficient M x.2.2.2 * derivation_for_index j (algebra_map_coefficient M x.2.2.1) -
            algebra_map_coefficient M x.2.2.1 * derivation_for_index j (algebra_map_coefficient M x.2.2.2))) /
            alg_hom_to_extension g (scalar_at_none g) ^ 3 := by rw [scaled_commutator_identity_lift l hrel j]
      _ = _ := by
          rw [mul_div_cancel_left₀ _ hκ]
          exact Finset.sum_congr rfl fun x _ => by ring
  rw [key]
  exact Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨_, product_in_valuation_ring_graded_localization_algebra (element_in_first_graded_piece _ x.1) (element_in_first_graded_piece _ x.2.1), x.2.2.1, x.2.2.2, rfl⟩)

private theorem lifting_data_structure_gaussian_theta_transformations.fourth_power_basis_in_span_of_commutators {M c : ℕ} {B : Type} [CommRing B] [Algebra B (complex_extension_type g)]
    (hM : 0 < M) (h2 : 2 ∣ M) (T : lifting_data_structure_gaussian_theta_transformations g M c B) (c₁ e : derivation_rank_kernel_structure g M) :
    algebra_map_coefficient M c₁ ^ 4 • evaluation_via_monomial_map M e ∈
      Submodule.span B {v : Fin g → complex_extension_type g | ∃ w ∈ span_power B (algebra_map_coefficient (g := g) M) 2, ∃ a b,
        v = w • fun j : Fin g =>
        algebra_map_coefficient M b * T.derivation j (algebra_map_coefficient M a) -
          algebra_map_coefficient M a * T.derivation j (algebra_map_coefficient M b)} := by
  obtain ⟨l, hl, hrel⟩ := fourth_power_expansion_matrix_quadratic_forms_3 hM h2 c₁
  choose β hβ using fun x => T.ring_endomorphism_preserves_algebraic_image hM (hl x)
  have hκ := pow_ne_zero 3 (of_nonzero (g := g))
  rw [← Submodule.smul_mem_iff_of_isUnit _ (T.two_is_unit_in_odd_char.pow g)]
  have key : (2 : B) ^ g • (algebra_map_coefficient M c₁ ^ 4 • evaluation_via_monomial_map M e) =
      ∑ x : gowers_sphere_energy_bounds g M, (β x * T.null x.2.1 * T.null x.2.2.1 * T.null x.2.2.2) •
        ((scaled_algebra_map_embedding M x.1 / alg_hom_to_extension g (scalar_at_none g) ^ 3) • evaluation_via_monomial_map M e) := by
    funext j
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    simp only [Algebra.smul_def, map_mul (algebraMap B _), map_pow (algebraMap B _), map_ofNat (algebraMap B _),
      T.lift_compat_3, hβ]
    calc _ = alg_hom_to_extension g (scalar_at_none g) ^ 3 * ((2 : complex_extension_type g) ^ g * algebra_map_coefficient M c₁ ^ 4) /
          alg_hom_to_extension g (scalar_at_none g) ^ 3 * evaluation_via_monomial_map M e j := by
          rw [mul_div_cancel_left₀ _ hκ]
          ring
      _ = _ := by
          rw [fourth_power_identity_lift l hrel, Finset.sum_div, Finset.sum_mul]
          exact Finset.sum_congr rfl fun x _ => by ring
  rw [key]
  exact Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ (T.scaled_basis_in_span_of_commutators hM h2 x.1 e)

private theorem lifting_data_structure_gaussian_theta_transformations.minor_equals_scaled_determinant {M c : ℕ} {B : Type} [CommRing B] [Algebra B (complex_extension_type g)]
    (T : lifting_data_structure_gaussian_theta_transformations g M c B) (E : Fin g → derivation_rank_kernel_structure g M) :
    algebraMap B (complex_extension_type g) (T.minor E) =
      scaled_squared_generator g c * (Matrix.of fun i j => evaluation_via_monomial_map M (E i) j).det := by
  have hm : (Matrix.of fun i j => evaluation_via_monomial_map M (E i) j) =
      (alg_hom_to_extension g).mapMatrix (scalar_at_none g • Matrix.of fun i j => matrix_function_in_ring {j} M (E i)) := by
    ext i j
    rfl
  rw [T.minor_determinant_eq, scaled_squared_generator, frame_determinant_element, hm, ← AlgHom.map_det, det_smul, Fintype.card_fin, mul_assoc,
    ← map_mul]
  congr 2
  ring

theorem lifting_data_structure_gaussian_theta_transformations.exists_polynomial_with_preserved_data {M c : ℕ} {B : Type} [CommRing B] [Algebra B (complex_extension_type g)] (hM : 0 < M) (h2 : 2 ∣ M)
    (T : lifting_data_structure_gaussian_theta_transformations g M c B) : ∃ P : structure_data_graded_localization_algebra B (derivation_rank_kernel_structure g M) g (algebra_map_coefficient M),
      (∀ j f, P.deriv j f = derivation_for_index j f) ∧ P.grading_map = evaluation_via_monomial_map M ∧
        P.volume = scaled_squared_generator g c ∧ P.minor = T.minor :=
  ⟨{ deriv := T.derivation
     grading_map := evaluation_via_monomial_map M
     volume := scaled_squared_generator g c
     minor := T.minor
     minor_determinant_eq := T.minor_equals_scaled_determinant
     h_span_eq_top := T.h_span_eq_top
     wronskian := T.commutator_in_span_of_derivations hM h2
     gradient := T.fourth_power_basis_in_span_of_commutators hM h2 }, fun _ _ => rfl, rfl, rfl, rfl⟩

end bounded_height_framework_2.gaussian_theta_transformations
