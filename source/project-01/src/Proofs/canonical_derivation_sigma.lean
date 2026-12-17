module
public import Proofs.cyclotomic_gaussian_subalgebra
public import Proofs.theta_function_decomposition

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Matrix Complex

variable {g : ℕ}

open bounded_height_framework_2.base_hypotheses_spectral_sl2_analytic_3 bounded_height_framework_2.graded_localization_algebra

section Lift

variable {M : ℕ}

def canonical_derivation (t : extended_domain_as_option g) : Derivation ℂ (complex_extension_type g) (complex_extension_type g) :=
  (derivation_extension_to_localization (nonZeroDivisors (extended_algebra_abbreviation g)) (derivation_t t)).choose

@[simp]
theorem derivation_on_algebra_map_gaussian_theta_transformations (t : extended_domain_as_option g) (F : extended_algebra_abbreviation g) :
    canonical_derivation t (algebraMap (extended_algebra_abbreviation g) (complex_extension_type g) F) =
      algebraMap (extended_algebra_abbreviation g) (complex_extension_type g) (derivation_t t F) :=
  (derivation_extension_to_localization (nonZeroDivisors (extended_algebra_abbreviation g)) (derivation_t t)).choose_spec F

theorem operator_as_algebra_map (F : localized_ring_gaussian_theta_transformations g) :
    alg_hom_to_extension g F = algebraMap (extended_algebra_abbreviation g) (complex_extension_type g) (include_algebra_map g F) := rfl

theorem operator_component_vanishes (j : Fin g) (F : localized_ring_gaussian_theta_transformations g) : derivation_for_index j (alg_hom_to_extension g F) = 0 := by
  rw [operator_as_algebra_map, derivation_vanishes_on_algebra_image, derivation_j_kills_base, map_zero]

theorem derivation_of_operator_formula (t : extended_domain_as_option g) (F : localized_ring_gaussian_theta_transformations g) :
    canonical_derivation t (alg_hom_to_extension g F) =
      alg_hom_to_extension g (smooth_function_subalgebra_ring_localization_derivation.derivation (invertible_matrix_opens g) (Pi.single t 1) F) := by
  rw [operator_as_algebra_map, derivation_on_algebra_map_gaussian_theta_transformations, eval_single_eq_eval_pi_single]
  rfl

def period_factor (g : ℕ) : complex_extension_type g := alg_hom_to_extension g (scalar_at_none g)

def imaginary_period (g : ℕ) : complex_extension_type g := algebraMap ℂ (complex_extension_type g) (2 * Real.pi * I)

def sigma_of_multiset (s : Multiset (Fin g)) (M : ℕ) (e : derivation_rank_kernel_structure g M) : complex_extension_type g :=
  alg_hom_to_extension g (matrix_function_in_ring s M e)

theorem sigma_quotient_identity (e : derivation_rank_kernel_structure g M) :
    alg_hom_to_extension g (theta_series_with_characteristic M e) = period_factor g * sigma_of_multiset 0 M e := by
  rw [theta_series_with_characteristic, map_mul]
  rfl

theorem period_factor_ne_zero : period_factor g ≠ 0 := by
  refine (map_ne_zero_iff (alg_hom_to_extension g) alg_hom_to_extension_injective).2 fun h => ?_
  obtain ⟨t, ht⟩ := positive_definite_set_nonempty (g := g)
  obtain ⟨x, -, hx⟩ := extend_invertible_matrix (τ := matrix_from_symmetric_function t) ht 1
  have h1 : smooth_function_subalgebra_ring_localization_derivation.pullback_section_to_ring x (scalar_at_none g) = 1 := hx
  rw [h, map_zero] at h1
  exact zero_ne_one h1

def zeta_scaled (s : Multiset (Fin g)) (M : ℕ) (e : derivation_rank_kernel_structure g M) : extended_algebra_abbreviation g :=
  constant_one_element g * extended_polynomial s M 1 e

def zeta_lifted (s : Multiset (Fin g)) (M : ℕ) (e : derivation_rank_kernel_structure g M) : complex_extension_type g :=
  algebraMap (extended_algebra_abbreviation g) (complex_extension_type g) (zeta_scaled s M e)

theorem zeta_identity (e : derivation_rank_kernel_structure g M) : algebra_map_coefficient M e = zeta_lifted 0 M e := rfl

theorem zeta_lifted_ne_zero (e : derivation_rank_kernel_structure g M) : zeta_lifted 0 M e ≠ 0 :=
  algebra_map_coefficient_nonzero M e

theorem zeta_cons_recursion (j : Fin g) (s : Multiset (Fin g)) (e : derivation_rank_kernel_structure g M) :
    derivation_for_index j (zeta_lifted s M e) = zeta_lifted (j ::ₘ s) M e := by
  rw [zeta_lifted, derivation_vanishes_on_algebra_image, zeta_scaled, Derivation.leibniz, coefficient_at_index_zero,
    coefficient_cons_multiset, smul_zero, add_zero, smul_eq_mul]
  rfl

theorem theta_none_zero (s : Multiset (Fin g)) (e : derivation_rank_kernel_structure g M) :
    canonical_derivation none (zeta_lifted s M e) = 0 := by
  rw [zeta_lifted, derivation_on_algebra_map_gaussian_theta_transformations, zeta_scaled, Derivation.leibniz, eval_at_zero_is_zero_gaussian_theta_transformations,
    eval_none_is_zero, smul_zero, smul_zero, add_zero, map_zero]

theorem theta_some_formula (p : upper_triangle_indices g) (s : Multiset (Fin g)) (e : derivation_rank_kernel_structure g M) :
    canonical_derivation (some p) (zeta_lifted s M e) = imaginary_period g * zeta_lifted (p.1.1 ::ₘ p.1.2 ::ₘ s) M e := by
  have h : derivation_t (some p) (zeta_scaled s M e) =
      algebraMap ℂ (extended_algebra_abbreviation g) (2 * Real.pi * I) * zeta_scaled (p.1.1 ::ₘ p.1.2 ::ₘ s) M e := by
    rw [zeta_scaled, zeta_scaled, Derivation.leibniz, eval_at_zero_is_zero_gaussian_theta_transformations,
      eval_some_is_complex_scalar, smul_zero, add_zero, smul_eq_mul, Algebra.smul_def]
    ring
  rw [zeta_lifted, derivation_on_algebra_map_gaussian_theta_transformations, h, map_mul, ← IsScalarTower.algebraMap_apply]
  rfl

private theorem sheaf_section_ext {ι : Type} [Fintype ι] {U : TopologicalSpace.Opens (ι → ℂ)} {F G : smooth_function_subalgebra_ring_localization_derivation U}
    (h : ∀ x, smooth_function_subalgebra_ring_localization_derivation.pullback_section_to_ring x F = smooth_function_subalgebra_ring_localization_derivation.pullback_section_to_ring x G) : F = G :=
  Subtype.ext (funext h)

private theorem zeta_scaled_eval_formula (s : Multiset (Fin g)) (e : derivation_rank_kernel_structure g M) (x : opens_sigma_g g) :
    smooth_function_subalgebra_ring_localization_derivation.pullback_section_to_ring x (zeta_scaled s M e) = x.1 (.inr none) *
      rational_point_lattice_term s M (matrix_from_extended_function fun t => x.1 (.inl t)) ((1 : ℂ) • fun j => x.1 (.inr (some j))) e := rfl

private theorem eval_of_multiset_sum (s : Multiset (Fin g)) (e : derivation_rank_kernel_structure g M) (x : opens_sigma_g g) :
    smooth_function_subalgebra_ring_localization_derivation.pullback_section_to_ring x (include_algebra_map g (matrix_function_in_ring s M e)) =
      rational_point_lattice_term s M (matrix_from_extended_function fun t => x.1 (.inl t)) 0 e := by
  rw [← zero_exponent_eq]
  show rational_point_lattice_term s M _ ((0 : ℂ) • fun j => x.1 (.inr (some j))) e = _
  rw [zero_smul]

private theorem eval_formula_gaussian_theta_transformations (s : Multiset (Fin g)) (e : derivation_rank_kernel_structure g M) (x : invertible_matrix_opens g) :
    smooth_function_subalgebra_ring_localization_derivation.pullback_section_to_ring x (matrix_function_in_ring s M e) = rational_point_lattice_term s M (matrix_from_extended_function x.1) 0 e := rfl

abbrev derivation_rank_quadruple_index (g M : ℕ) := derivation_rank_kernel_structure g M × derivation_rank_kernel_structure g M × derivation_rank_kernel_structure g M × derivation_rank_kernel_structure g M

def bracket_expression_bilinear (j k : Fin g) (a b : derivation_rank_kernel_structure g M) : complex_extension_type g :=
  zeta_lifted {j, k} M a * zeta_lifted 0 M b + zeta_lifted 0 M a * zeta_lifted {j, k} M b -
    zeta_lifted {j} M a * zeta_lifted {k} M b - zeta_lifted {k} M a * zeta_lifted {j} M b

theorem exists_complex_decomposition_quadruple (hM : 0 < M) (h2 : 2 ∣ M) {a b c d : derivation_rank_kernel_structure g M}
    (h : even_sum_of_four_quadruples a b c d) :
    ∃ l : derivation_rank_quadruple_index g M → ℂ, (∀ x, l x ∈ cyclotomic_subalgebra M) ∧
      (2 : complex_extension_type g) ^ g * sigma_of_multiset 0 M c * sigma_of_multiset 0 M d * (zeta_lifted 0 M a * zeta_lifted 0 M b) =
        ∑ x, algebraMap ℂ (complex_extension_type g) (l x) * zeta_lifted 0 M x.1 * zeta_lifted 0 M x.2.1 *
          (sigma_of_multiset 0 M x.2.2.1 * sigma_of_multiset 0 M x.2.2.2) ∧
      ∀ j k : Fin g, (2 : complex_extension_type g) ^ g * sigma_of_multiset 0 M c * sigma_of_multiset 0 M d * bracket_expression_bilinear j k a b =
        ∑ x, algebraMap ℂ (complex_extension_type g) (l x) * zeta_lifted 0 M x.1 * zeta_lifted 0 M x.2.1 *
          (sigma_of_multiset {j, k} M x.2.2.1 * sigma_of_multiset 0 M x.2.2.2 + sigma_of_multiset 0 M x.2.2.1 * sigma_of_multiset {j, k} M x.2.2.2 +
            sigma_of_multiset {j} M x.2.2.1 * sigma_of_multiset {k} M x.2.2.2 + sigma_of_multiset {k} M x.2.2.1 * sigma_of_multiset {j} M x.2.2.2) := by
  obtain ⟨l, hl, H⟩ := quadruple_theta_decomposition hM h2 h
  refine ⟨l, hl, ?_, fun j k => ?_⟩
  · have key : (2 : extended_algebra_abbreviation g) ^ g * include_algebra_map g (matrix_function_in_ring 0 M c) * include_algebra_map g (matrix_function_in_ring 0 M d) *
        (zeta_scaled 0 M a * zeta_scaled 0 M b) =
        ∑ x, algebraMap ℂ (extended_algebra_abbreviation g) (l x) * zeta_scaled 0 M x.1 * zeta_scaled 0 M x.2.1 *
          (include_algebra_map g (matrix_function_in_ring 0 M x.2.2.1) * include_algebra_map g (matrix_function_in_ring 0 M x.2.2.2)) := by
      refine sheaf_section_ext fun x => ?_
      have hx : symmetric_positive_definite_complex_matrix (matrix_from_extended_function fun t => x.1 (.inl t)) := x.2
      have H0 := congrArg (x.1 (.inr none) ^ 2 * ·)
        (H _ hx ((1 : ℂ) • fun j => x.1 (.inr (some j)))).1
      simp only [Finset.mul_sum] at H0
      simp only [map_mul, map_sum, map_pow, map_ofNat, AlgHom.commutes, Algebra.algebraMap_self_apply, zeta_scaled_eval_formula,
        eval_of_multiset_sum]
      convert H0 using 1
      · ring
      · exact Finset.sum_congr rfl fun _ _ => by ring
    have := congrArg (algebraMap (extended_algebra_abbreviation g) (complex_extension_type g)) key
    simp only [map_mul, map_sum, map_pow, map_ofNat, ← IsScalarTower.algebraMap_apply] at this
    exact this
  · have key : (2 : extended_algebra_abbreviation g) ^ g * include_algebra_map g (matrix_function_in_ring 0 M c) * include_algebra_map g (matrix_function_in_ring 0 M d) *
        (zeta_scaled {j, k} M a * zeta_scaled 0 M b + zeta_scaled 0 M a * zeta_scaled {j, k} M b -
          zeta_scaled {j} M a * zeta_scaled {k} M b - zeta_scaled {k} M a * zeta_scaled {j} M b) =
        ∑ x, algebraMap ℂ (extended_algebra_abbreviation g) (l x) * zeta_scaled 0 M x.1 * zeta_scaled 0 M x.2.1 *
          (include_algebra_map g (matrix_function_in_ring {j, k} M x.2.2.1) * include_algebra_map g (matrix_function_in_ring 0 M x.2.2.2) +
            include_algebra_map g (matrix_function_in_ring 0 M x.2.2.1) * include_algebra_map g (matrix_function_in_ring {j, k} M x.2.2.2) +
            include_algebra_map g (matrix_function_in_ring {j} M x.2.2.1) * include_algebra_map g (matrix_function_in_ring {k} M x.2.2.2) +
            include_algebra_map g (matrix_function_in_ring {k} M x.2.2.1) * include_algebra_map g (matrix_function_in_ring {j} M x.2.2.2)) := by
      refine sheaf_section_ext fun x => ?_
      have hx : symmetric_positive_definite_complex_matrix (matrix_from_extended_function fun t => x.1 (.inl t)) := x.2
      have H2 := congrArg (x.1 (.inr none) ^ 2 * ·)
        ((H _ hx ((1 : ℂ) • fun j => x.1 (.inr (some j)))).2 j k)
      simp only [Finset.mul_sum] at H2
      simp only [map_mul, map_sum, map_pow, map_ofNat, map_add, map_sub, AlgHom.commutes, Algebra.algebraMap_self_apply,
        zeta_scaled_eval_formula, eval_of_multiset_sum]
      convert H2 using 1
      · ring
      · exact Finset.sum_congr rfl fun _ _ => by ring
    have := congrArg (algebraMap (extended_algebra_abbreviation g) (complex_extension_type g)) key
    simp only [map_mul, map_sum, map_pow, map_ofNat, map_add, map_sub, ← IsScalarTower.algebraMap_apply] at this
    exact this

theorem exists_complex_decomposition_pair (hM : 0 < M) (h2 : 2 ∣ M) {a b c d : derivation_rank_kernel_structure g M}
    (h : even_sum_of_four_quadruples a b c d) :
    ∃ l : derivation_rank_quadruple_index g M → ℂ, (∀ x, l x ∈ cyclotomic_subalgebra M) ∧
      ∑ x, algebraMap ℂ (complex_extension_type g) (l x) * sigma_of_multiset 0 M x.1 * sigma_of_multiset 0 M x.2.1 * sigma_of_multiset 0 M x.2.2.1 *
        sigma_of_multiset 0 M x.2.2.2 = 0 ∧
      ∀ j k : Fin g, (2 : complex_extension_type g) ^ g * sigma_of_multiset 0 M c * sigma_of_multiset 0 M d *
          (sigma_of_multiset {j} M a * sigma_of_multiset {k} M b + sigma_of_multiset {k} M a * sigma_of_multiset {j} M b) =
        ∑ x, algebraMap ℂ (complex_extension_type g) (l x) * sigma_of_multiset 0 M x.1 * sigma_of_multiset 0 M x.2.1 * sigma_of_multiset 0 M x.2.2.1 *
          sigma_of_multiset {j, k} M x.2.2.2 := by
  obtain ⟨l, hl, H⟩ := quadruple_theta_vanishing_identity hM h2 h
  refine ⟨l, hl, ?_, fun j k => ?_⟩
  · have key : ∑ x, algebraMap ℂ (localized_ring_gaussian_theta_transformations g) (l x) * matrix_function_in_ring 0 M x.1 * matrix_function_in_ring 0 M x.2.1 *
        matrix_function_in_ring 0 M x.2.2.1 * matrix_function_in_ring 0 M x.2.2.2 = 0 := by
      refine sheaf_section_ext fun x => ?_
      simp only [map_mul, map_sum, map_zero, AlgHom.commutes, Algebra.algebraMap_self_apply, eval_formula_gaussian_theta_transformations]
      exact (H _ x.2).1
    have := congrArg (alg_hom_to_extension g) key
    simp only [map_mul, map_sum, map_zero, AlgHom.commutes] at this
    exact this
  · have key : (2 : localized_ring_gaussian_theta_transformations g) ^ g * matrix_function_in_ring 0 M c * matrix_function_in_ring 0 M d *
        (matrix_function_in_ring {j} M a * matrix_function_in_ring {k} M b + matrix_function_in_ring {k} M a * matrix_function_in_ring {j} M b) =
        ∑ x, algebraMap ℂ (localized_ring_gaussian_theta_transformations g) (l x) * matrix_function_in_ring 0 M x.1 * matrix_function_in_ring 0 M x.2.1 *
          matrix_function_in_ring 0 M x.2.2.1 * matrix_function_in_ring {j, k} M x.2.2.2 := by
      refine sheaf_section_ext fun x => ?_
      simp only [map_mul, map_sum, map_add, map_pow, map_ofNat, AlgHom.commutes, Algebra.algebraMap_self_apply,
        eval_formula_gaussian_theta_transformations]
      exact (H _ x.2).2 j k
    have := congrArg (alg_hom_to_extension g) key
    simp only [map_mul, map_sum, map_add, map_pow, map_ofNat, AlgHom.commutes] at this
    exact this

def eval_single_index_map_def (M : ℕ) (e : derivation_rank_kernel_structure g M) (t : extended_domain_as_option g) : complex_extension_type g :=
  alg_hom_to_extension g (smooth_function_subalgebra_ring_localization_derivation.derivation (invertible_matrix_opens g) (Pi.single t 1) (theta_series_with_characteristic M e))

@[simp]
theorem eval_single_index_map_none_eq_sigma (e : derivation_rank_kernel_structure g M) : eval_single_index_map_def M e none = sigma_of_multiset 0 M e := by
  rw [eval_single_index_map_def, theta_series_with_characteristic, Derivation.leibniz, bilinear_form_delta, bilinear_form_none_single_vanishes, ite_eq_left rfl,
    smul_zero, zero_add, smul_eq_mul, mul_one]
  rfl

@[simp]
theorem eval_single_index_map_some_eq_scaled_sigma (e : derivation_rank_kernel_structure g M) (p : upper_triangle_indices g) :
    eval_single_index_map_def M e (some p) = imaginary_period g * period_factor g * sigma_of_multiset {p.1.1, p.1.2} M e := by
  rw [eval_single_index_map_def, theta_series_with_characteristic, Derivation.leibniz, bilinear_form_delta, bilinear_form_some_single_shift,
    ite_eq_right (Option.some_ne_none p), smul_zero, add_zero, smul_eq_mul, map_mul, map_smul, Algebra.smul_def]
  simp only [imaginary_period, period_factor, sigma_of_multiset]
  rw [show (p.1.1 ::ₘ p.1.2 ::ₘ 0 : Multiset (Fin g)) = {p.1.1, p.1.2} from rfl]
  ring

def pair_product_function (M : ℕ) (a b : derivation_rank_kernel_structure g M) (t : extended_domain_as_option g) : complex_extension_type g :=
  t.elim (2 * zeta_lifted 0 M a * zeta_lifted 0 M b) fun p =>
    imaginary_period g * period_factor g * bracket_expression_bilinear p.1.1 p.1.2 a b

def pair_sum_function (M : ℕ) (a b : derivation_rank_kernel_structure g M) (t : extended_domain_as_option g) : complex_extension_type g :=
  t.elim 0 fun p => imaginary_period g * period_factor g *
    (sigma_of_multiset {p.1.1} M a * sigma_of_multiset {p.1.2} M b + sigma_of_multiset {p.1.2} M a * sigma_of_multiset {p.1.1} M b)

variable {B : Type} [CommRing B] [Algebra B (complex_extension_type g)]

variable (B M) in
def span_of_eval_maps : Submodule B (extended_domain_as_option g → complex_extension_type g) := Submodule.span B (Set.range (eval_single_index_map_def M))

variable (B M) in
def scaled_span_module : Submodule B (extended_domain_as_option g → complex_extension_type g) :=
  Submodule.span B {v | ∃ a b : derivation_rank_kernel_structure g M, ∃ w ∈ span_of_eval_maps M B,
    v = (zeta_lifted 0 M a * zeta_lifted 0 M b) • w}

theorem relation_preservation_gaussian_theta_transformations {r e a b : derivation_rank_kernel_structure g M} (ha : same_parity_mod_two a r) (hb : same_parity_mod_two b e) :
    even_sum_of_four_quadruples r e a b := by
  intro j
  obtain ⟨h1, h2⟩ := ha j
  obtain ⟨h3, h4⟩ := hb j
  constructor <;> rw [Nat.even_iff] <;> omega

theorem lifting_data_structure_gaussian_theta_transformations.submodule_membership_criterion {c : ℕ} {V : Type} [AddCommGroup V] [Module B V]
    (T : lifting_data_structure_gaussian_theta_transformations g M c B) {N : Submodule B V} {v : V} (r e : derivation_rank_kernel_structure g M)
    (h : ∀ a b, same_parity_mod_two a r → same_parity_mod_two b e → (2 ^ g * T.null a * T.null b) • v ∈ N) : v ∈ N := by
  have key : ∀ (s : derivation_rank_kernel_structure g M) (w : V), (∀ a, same_parity_mod_two a s → T.null a • w ∈ N) → w ∈ N := by
    intro s w hw
    have hle : Ideal.span (T.null '' {a | same_parity_mod_two a s}) ≤ N.comap (LinearMap.toSpanSingleton B V w) := by
      rw [Ideal.span_le]
      rintro _ ⟨a, ha, rfl⟩
      simpa using hw a ha
    rw [T.null_span_top s, top_le_iff] at hle
    have h1 : (1 : B) ∈ N.comap (LinearMap.toSpanSingleton B V w) := hle ▸ Submodule.mem_top
    simpa using h1
  have h2 : (2 ^ g : B) • v ∈ N := key r _ fun a ha => key e _ fun b hb => by
    rw [smul_smul, smul_smul]
    convert h a b ha hb using 2
    ring
  obtain ⟨u, hu⟩ := T.two_is_unit_in_odd_char.pow g
  have h3 := N.smul_mem (↑u⁻¹ : B) h2
  rwa [← hu, smul_smul, Units.inv_mul, one_smul] at h3

theorem lifting_data_structure_gaussian_theta_transformations.null_map_algebra_map_eq_period_sigma {c : ℕ} (T : lifting_data_structure_gaussian_theta_transformations g M c B) (a : derivation_rank_kernel_structure g M) :
    algebraMap B (complex_extension_type g) (T.null a) = period_factor g * sigma_of_multiset 0 M a := by
  rw [T.lift_compat_3, sigma_quotient_identity]

theorem lifting_data_structure_gaussian_theta_transformations.pair_sum_in_span {c : ℕ} (hM : 0 < M) (h2 : 2 ∣ M) (T : lifting_data_structure_gaussian_theta_transformations g M c B)
    (r e : derivation_rank_kernel_structure g M) : period_factor g • pair_sum_function M r e ∈ span_of_eval_maps M B := by
  refine T.submodule_membership_criterion r e fun a b ha hb => ?_
  obtain ⟨l, hl, H0, H2⟩ := exists_complex_decomposition_pair hM h2 (relation_preservation_gaussian_theta_transformations ha hb)
  choose β hβ using fun x => T.ring_endomorphism_preserves_algebraic_image hM (hl x)
  have heq : (2 ^ g * T.null a * T.null b) • (period_factor g • pair_sum_function M r e) =
      ∑ x, (β x * T.null x.1 * T.null x.2.1 * T.null x.2.2.1) • eval_single_index_map_def M x.2.2.2 := by
    funext t
    simp only [Finset.sum_apply, Pi.smul_apply]
    simp only [Algebra.smul_def, Algebra.algebraMap_self_apply, map_mul, map_pow, map_ofNat, T.null_map_algebra_map_eq_period_sigma, hβ]
    cases t with
    | none =>
      have := congrArg (period_factor g ^ 3 * ·) H0
      simp only [Finset.mul_sum, mul_zero] at this
      simp only [pair_sum_function, Option.elim_none, mul_zero, eval_single_index_map_none_eq_sigma]
      refine (Eq.trans (Finset.sum_congr rfl fun x _ => ?_) this).symm
      ring
    | some p =>
      have := congrArg (period_factor g ^ 4 * imaginary_period g * ·) (H2 p.1.1 p.1.2)
      simp only [Finset.mul_sum] at this
      simp only [pair_sum_function, Option.elim_some, eval_single_index_map_some_eq_scaled_sigma]
      convert this using 1
      · ring
      · exact Finset.sum_congr rfl fun x _ => by ring
  rw [heq]
  exact Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

theorem lifting_data_structure_gaussian_theta_transformations.pair_product_in_scaled_span {c : ℕ} (hM : 0 < M) (h2 : 2 ∣ M) (T : lifting_data_structure_gaussian_theta_transformations g M c B)
    (a b : derivation_rank_kernel_structure g M) : (period_factor g)⁻¹ • pair_product_function M a b ∈ scaled_span_module M B := by
  refine T.submodule_membership_criterion a b fun c₁ c₂ hc₁ hc₂ => ?_
  obtain ⟨l, hl, H0, H2⟩ := exists_complex_decomposition_quadruple hM h2 (relation_preservation_gaussian_theta_transformations hc₁ hc₂)
  choose β hβ using fun x => T.ring_endomorphism_preserves_algebraic_image hM (hl x)
  have hκ := period_factor_ne_zero (g := g)
  have heq : (2 ^ g * T.null c₁ * T.null c₂) • ((period_factor g)⁻¹ • pair_product_function M a b) =
      ∑ x, β x • ((zeta_lifted 0 M x.1 * zeta_lifted 0 M x.2.1) • (T.null x.2.2.1 • eval_single_index_map_def M x.2.2.2 +
        T.null x.2.2.2 • eval_single_index_map_def M x.2.2.1 + period_factor g • pair_sum_function M x.2.2.1 x.2.2.2)) := by
    funext t
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.add_apply]
    simp only [Algebra.smul_def, Algebra.algebraMap_self_apply, map_mul, map_pow, map_ofNat, T.null_map_algebra_map_eq_period_sigma, hβ]
    cases t with
    | none =>
      have := congrArg (2 * period_factor g * ·) H0
      simp only [Finset.mul_sum] at this
      simp only [pair_product_function, pair_sum_function, Option.elim_none, mul_zero, add_zero, eval_single_index_map_none_eq_sigma]
      convert this using 1
      · field_simp
      · exact Finset.sum_congr rfl fun x _ => by ring
    | some p =>
      have := congrArg (period_factor g ^ 2 * imaginary_period g * ·) (H2 p.1.1 p.1.2)
      simp only [Finset.mul_sum] at this
      simp only [pair_product_function, pair_sum_function, Option.elim_some, eval_single_index_map_some_eq_scaled_sigma]
      convert this using 1
      · field_simp
      · exact Finset.sum_congr rfl fun x _ => by ring
  rw [heq]
  refine Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨x.1, x.2.1, _, ?_, rfl⟩)
  exact add_mem (add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))) (T.pair_sum_in_span hM h2 _ _)

end Lift

end bounded_height_framework_2.gaussian_theta_transformations
