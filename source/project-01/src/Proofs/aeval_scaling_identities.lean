module
public import Proofs.nonvanishing_height_scheme
public import Proofs.canonical_derivation_sigma
public import Proofs.gauss_sum_norm_inequality

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations.single_map_equivalence_data.lift_preserves_bounded_module

open MvPolynomial bounded_height_framework_2.gaussian_theta_transformations bounded_height_framework_2.base_hypotheses_spectral_sl2_analytic_3 Matrix Complex

variable {g M : ℕ}

theorem ring_hom_commutes_aeval_hensel_witt_truncation {σ A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (x : σ → A)
    (P : MvPolynomial σ ℤ) : φ (aeval x P) = aeval (φ ∘ x) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem aeval_weighted_homogeneous_scaling_gaussian_theta_transformations_3 {σ A : Type} [CommRing A] {w : σ → ℕ} {d : ℕ}
    {P : MvPolynomial σ ℤ} (hP : P.IsWeightedHomogeneous w d) (κ : A) (x : σ → A) :
    aeval (fun l => κ ^ w l * x l) P = κ ^ d * aeval x P := by
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hw : ∑ i ∈ m.support, w i * m i = d := by
    rw [← hP (mem_support_iff.1 hm), Finsupp.weight_apply, Finsupp.sum]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul, mul_comm]
  simp only [mul_pow, Finset.prod_mul_distrib, ← pow_mul]
  rw [Finset.prod_pow_eq_pow_sum, hw]
  ring

private theorem sheaf_section_ext {ι : Type} [Fintype ι] {U : TopologicalSpace.Opens (ι → ℂ)} {F G : smooth_function_subalgebra_ring_localization_derivation U}
    (h : ∀ x, smooth_function_subalgebra_ring_localization_derivation.pullback_section_to_ring x F = smooth_function_subalgebra_ring_localization_derivation.pullback_section_to_ring x G) : F = G :=
  Subtype.ext (funext h)

def evaluate_polynomial_at_module_elements (R : derivation_rank_kernel_structure g M → even_indexed_pair_type g M → even_indexed_pair_type g M → derivation_rank_kernel_structure g M →
    MvPolynomial (Option (derivation_rank_kernel_structure g M)) ℤ) (a : derivation_rank_kernel_structure g M) (e e' : even_indexed_pair_type g M)
    (c : derivation_rank_kernel_structure g M) : complex_extension_type g :=
  aeval (fun o : Option (derivation_rank_kernel_structure g M) => o.elim (algebraMap ℂ (complex_extension_type g) (root_of_unity_exponential M)) (sigma_of_multiset 0 M))
    (R a e e' c)

theorem polynomial_family_sum_identities {s : ℕ} {R : derivation_rank_kernel_structure g M → even_indexed_pair_type g M → even_indexed_pair_type g M →
    derivation_rank_kernel_structure g M → MvPolynomial (Option (derivation_rank_kernel_structure g M)) ℤ} (hR : weighted_homogeneous_identity s R)
    (a : derivation_rank_kernel_structure g M) (e e' : even_indexed_pair_type g M) :
    ∑ c, evaluate_polynomial_at_module_elements R a e e' c * sigma_of_multiset 0 M c = 0 ∧
      ∀ j k, (2 : complex_extension_type g) ^ g * sigma_of_multiset 0 M a ^ 2 *
        (sigma_of_multiset {j} M e.1 * sigma_of_multiset {k} M e'.1 + sigma_of_multiset {k} M e.1 * sigma_of_multiset {j} M e'.1) =
          ∑ c, evaluate_polynomial_at_module_elements R a e e' c * sigma_of_multiset {j, k} M c := by
  let rank_kernel_to_theta : derivation_rank_kernel_structure g M → localized_ring_gaussian_theta_transformations g := fun c =>
    aeval (fun o : Option (derivation_rank_kernel_structure g M) => o.elim (algebraMap ℂ (localized_ring_gaussian_theta_transformations g) (root_of_unity_exponential M)) (matrix_function_in_ring 0 M))
      (R a e e' c)
  have hρ : ∀ c, evaluate_polynomial_at_module_elements R a e e' c = alg_hom_to_extension g (rank_kernel_to_theta c) := by
    intro c
    rw [evaluate_polynomial_at_module_elements, show alg_hom_to_extension g (rank_kernel_to_theta c) = (alg_hom_to_extension g).toRingHom (rank_kernel_to_theta c) from rfl]
    dsimp only [rank_kernel_to_theta]
    erw [ring_hom_commutes_aeval_hensel_witt_truncation]
    congr 2
    funext o
    cases o with
    | none => exact ((alg_hom_to_extension g).commutes _).symm
    | some b => rfl
  have complex_sign_to_zmod2 : ∀ (x : invertible_matrix_opens g) c, smooth_function_subalgebra_ring_localization_derivation.pullback_section_to_ring x (rank_kernel_to_theta c) =
      aeval (fun o : Option (derivation_rank_kernel_structure g M) => o.elim (root_of_unity_exponential M) (theta_series_zero_linear_term M (matrix_from_extended_function x.1)))
        (R a e e' c) := by
    intro x c
    rw [show smooth_function_subalgebra_ring_localization_derivation.pullback_section_to_ring x (rank_kernel_to_theta c) = (smooth_function_subalgebra_ring_localization_derivation.pullback_section_to_ring x).toRingHom (rank_kernel_to_theta c) from rfl]
    dsimp only [rank_kernel_to_theta]
    erw [ring_hom_commutes_aeval_hensel_witt_truncation]
    congr 2
    funext o
    cases o with
    | none => exact (smooth_function_subalgebra_ring_localization_derivation.pullback_section_to_ring x).commutes _
    | some b =>
      show rational_point_lattice_term 0 M (matrix_from_extended_function x.1) 0 b = theta_series_zero_linear_term M (matrix_from_extended_function x.1) b
      rw [theta_series_zero_linear_term, eq_zero_gaussian_theta_transformations]
  have h_ideal_membership_6 : ∀ (x : invertible_matrix_opens g) (s' : Multiset (Fin g)) (b : derivation_rank_kernel_structure g M),
      smooth_function_subalgebra_ring_localization_derivation.pullback_section_to_ring x (matrix_function_in_ring s' M b) = rational_point_lattice_term s' M (matrix_from_extended_function x.1) 0 b := fun _ _ _ => rfl
  obtain ⟨-, H⟩ := hR a e e'
  constructor
  · have key : ∑ c, rank_kernel_to_theta c * matrix_function_in_ring 0 M c = 0 := by
      refine sheaf_section_ext fun x => ?_
      simp only [map_sum, map_mul, map_zero, complex_sign_to_zmod2, h_ideal_membership_6]
      have h := (H _ x.2).1
      simp only [theta_series_zero_linear_term, eq_zero_gaussian_theta_transformations] at h ⊢
      exact h
    have := congrArg (alg_hom_to_extension g) key
    simp only [map_sum, map_mul, map_zero] at this
    simp only [hρ]
    exact this
  · intro j k
    have key : (2 : localized_ring_gaussian_theta_transformations g) ^ g * matrix_function_in_ring 0 M a ^ 2 *
        (matrix_function_in_ring {j} M e.1 * matrix_function_in_ring {k} M e'.1 + matrix_function_in_ring {k} M e.1 * matrix_function_in_ring {j} M e'.1) =
          ∑ c, rank_kernel_to_theta c * matrix_function_in_ring {j, k} M c := by
      refine sheaf_section_ext fun x => ?_
      simp only [map_sum, map_mul, map_add, map_pow, map_ofNat, complex_sign_to_zmod2, h_ideal_membership_6]
      have h := (H _ x.2).2 j k
      simp only [theta_series_zero_linear_term, eq_zero_gaussian_theta_transformations, eval_even_pair] at h ⊢
      exact h
    have := congrArg (alg_hom_to_extension g) key
    simp only [map_sum, map_mul, map_add, map_pow, map_ofNat] at this
    simp only [hρ]
    exact this

theorem scalar_action_sum_identity {s : ℕ} {R : derivation_rank_kernel_structure g M → even_indexed_pair_type g M →
    even_indexed_pair_type g M → derivation_rank_kernel_structure g M → MvPolynomial (Option (derivation_rank_kernel_structure g M)) ℤ}
    (hR : weighted_homogeneous_identity s R) (a : derivation_rank_kernel_structure g M) (e e' : even_indexed_pair_type g M) :
    ((2 : complex_extension_type g) ^ g * alg_hom_to_extension g (theta_series_with_characteristic M a) ^ 2) • (period_factor g • pair_sum_function M e.1 e'.1) =
      ∑ c, aeval (fun o : Option (derivation_rank_kernel_structure g M) => o.elim (algebraMap ℂ (complex_extension_type g) (root_of_unity_exponential M))
        fun b => alg_hom_to_extension g (theta_series_with_characteristic M b)) (R a e e' c) • eval_single_index_map_def M c := by
  obtain ⟨H0, H2⟩ := polynomial_family_sum_identities hR a e e'
  have hhom : ∀ c, aeval (fun o : Option (derivation_rank_kernel_structure g M) => o.elim (algebraMap ℂ (complex_extension_type g) (root_of_unity_exponential M))
      fun b => alg_hom_to_extension g (theta_series_with_characteristic M b)) (R a e e' c) = period_factor g ^ 3 * evaluate_polynomial_at_module_elements R a e e' c := by
    intro c
    rw [evaluate_polynomial_at_module_elements, ← aeval_weighted_homogeneous_scaling_gaussian_theta_transformations_3 ((hR a e e').1 c).2]
    congr 2
    funext o
    cases o with
    | none => simp
    | some b => simp [sigma_quotient_identity]
  simp only [hhom]
  simp only [sigma_quotient_identity]
  funext t
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  cases t with
  | none =>
    simp only [pair_sum_function, Option.elim_none, mul_zero, eval_single_index_map_none_eq_sigma]
    have h' : ∑ c, period_factor g ^ 3 * evaluate_polynomial_at_module_elements R a e e' c * sigma_of_multiset 0 M c = 0 := by
      rw [← mul_zero (period_factor g ^ 3), ← H0, Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ => by ring
    simp only [h', mul_zero]
  | some p =>
    simp only [pair_sum_function, Option.elim_some, eval_single_index_map_some_eq_scaled_sigma]
    have := congrArg (period_factor g ^ 4 * imaginary_period g * ·) (H2 p.1.1 p.1.2)
    simp only [Finset.mul_sum] at this
    convert this using 1
    · ring
    · exact Finset.sum_congr rfl fun c _ => by ring

end bounded_height_framework_2.gaussian_theta_transformations.single_map_equivalence_data.lift_preserves_bounded_module
