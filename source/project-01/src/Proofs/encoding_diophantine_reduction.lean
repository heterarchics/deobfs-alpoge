import Proofs.main_dichotomy_result
import Proofs.analytic_linear_factor
import Proofs.analytic_poly_evaluation
import Proofs.furstenberg_separation
import Proofs.root_of_unity_weights

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace matrix_quadratic_form_bounds.noetherian_fiberwise_analysis.D

noncomputable section

open Filter Topology ideal_geometry_conjectures.F ideal_geometry_conjectures.multivariate_system_framework ideal_geometry_conjectures.multivariate_system_framework.analytic_linear_factor_bounds ideal_geometry_conjectures.multivariate_system_framework.analytic_polynomial_strata

def is_degenerate_point (M : cone_data_transcendence_cone_existence) (m : ℕ) (p : Fin M.K → ℂ) : Prop :=
  ∃ d₀ : M.ι → ℤ, M.full_data_transcendence_bounded_freeness m d₀ p ∧ matrix_quadratic_form_bounds.noetherian_fiberwise_analysis.Germ (M.clifford_algebra_relations m) d₀ p

def diophantine_sieve_existence (M : cone_data_transcendence_cone_existence) (S : ultrafilter_limit_homomorphism M.K 0) (g : gl_poly_matrix M) : Prop :=
  is_pull_family S (fun m x => M.full_data_transcendence_bounded_freeness m (g m x) x.1 ∧ ¬ is_degenerate_point M m x.1)

structure well_posed_system (M : cone_data_transcendence_cone_existence) : Prop where
  R_zero_iff : ∀ (m : ℕ) (d : M.ι → ℂ) (ζ : Fin M.K → ℂ), M.clifford_algebra_relations m d ζ →
    ∀ l : M.L, MvPolynomial.eval d (M.R l m ζ) = 0
  swap : ∀ (m : ℕ) (d d' : M.ι → ℤ) (ζ ζ' : Fin M.K → ℂ), M.full_data_transcendence_bounded_freeness m d ζ → M.full_data_transcendence_bounded_freeness m d' ζ' →
    (∀ l : M.L, MvPolynomial.eval (int_to_complex_embedding_multivariate_system_framework d') (M.R l m ζ) = 0) → M.full_data_transcendence_bounded_freeness m d' ζ

structure encoding_data {M : cone_data_transcendence_cone_existence} (dual_basis_structure_galois_valuation_descent : embedding_data_multivariate_system_framework M) (T : ℕ → ℝ) (S : ultrafilter_limit_homomorphism M.K 0) (g : gl_poly_matrix M)
    (Λ : Submodule ℚ (Fin M.K → ℚ)) (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) : Prop where
  inj : ∀ m, Set.InjOn (dual_basis_structure_galois_valuation_descent.emb m) (S m : Set (X M.K 0))
  base : Base T (dual_basis_structure_galois_valuation_descent.pushforward_3 S)
  analytic_factorization_3 : ∀ i, has_analytic_factorization T (dual_basis_structure_galois_valuation_descent.pushforward_3 S) (dual_basis_structure_galois_valuation_descent.f i)
  is_pull_family_cond : ∀ i, is_pull_family (dual_basis_structure_galois_valuation_descent.pushforward_3 S) (fun m x => dual_basis_structure_galois_valuation_descent.f i m x = 0)
  eval_polarization : ∀ e, ∃ i, ∀ m x, dual_basis_structure_galois_valuation_descent.f i m x = MvPolynomial.eval (dual_basis_structure_galois_valuation_descent.choose_gal_lift m x) (Pm e m)
  gal_lift_eq_embedding : ∀ m, ∀ x ∈ S m, dual_basis_structure_galois_valuation_descent.choose_gal_lift m (dual_basis_structure_galois_valuation_descent.emb m x) = int_to_complex_embedding_multivariate_system_framework (g m x)
  zeta_emb_eq : ∀ m, ∀ x ∈ S m, dual_basis_structure_galois_valuation_descent.zeta m (dual_basis_structure_galois_valuation_descent.emb m x) = x.1
  eg_injective : Function.Injective dual_basis_structure_galois_valuation_descent.eg
  h_gal_lift_eq_2 : ∀ m x (e : M.ι), dual_basis_structure_galois_valuation_descent.choose_gal_lift m x e = (dual_basis_structure_galois_valuation_descent.g_at_base m e : ℂ) + ((T m : ℝ) : ℂ) * x.1 (dual_basis_structure_galois_valuation_descent.eg e)
  laurent_exists : ∃ C : ℝ, ∀ᶠ m in graded_data_structure, ∃ (obtain_laurent : Fin M.K → ℂ) (power_series_to_laurent : X dual_basis_structure_galois_valuation_descent.prime_ideal_with_homogeneous_conditions dual_basis_structure_galois_valuation_descent.ℓ →ₗ[ℂ] (Fin M.K → ℂ)),
    (∀ x, dual_basis_structure_galois_valuation_descent.zeta m x = obtain_laurent + power_series_to_laurent x) ∧ ∀ x, ‖power_series_to_laurent x‖ ≤ T m ^ C * ‖x‖
  coefficient_identity_for_G : ∀ m x, x.2 = fun i => ∑ j, ((dual_basis_structure_galois_valuation_descent.lie_algebra_homomorphism_structure i j : ℚ) : ℂ) * dual_basis_structure_galois_valuation_descent.zeta m x j
  dist_eq_drop : dual_basis_structure_galois_valuation_descent.ℓ + Module.finrank ℚ Λ = M.K
  not_in_lambda : ∀ κ : Fin dual_basis_structure_galois_valuation_descent.ℓ → ℚ, κ ≠ 0 → (∑ i, κ i • dual_basis_structure_galois_valuation_descent.lie_algebra_homomorphism_structure i) ∉ Λ
  w_bound_2 : dual_basis_structure_galois_valuation_descent.embedding_dim ≤ dual_basis_structure_galois_valuation_descent.ℓ
  h_eventually_equal : ∀ᶠ m in graded_data_structure, ∀ x ∈ dual_basis_structure_galois_valuation_descent.pushforward_3 S m, ∀ x' ∈ dual_basis_structure_galois_valuation_descent.pushforward_3 S m, dual_basis_structure_galois_valuation_descent.h m x = dual_basis_structure_galois_valuation_descent.h m x'
  encode : ∀ᶠ m in graded_data_structure, ∀ x₀ ∈ dual_basis_structure_galois_valuation_descent.pushforward_3 S m, ∀ᶠ x in 𝓝 x₀, (∀ i, dual_basis_structure_galois_valuation_descent.f i m x = 0) →
    dual_basis_structure_galois_valuation_descent.h m x = dual_basis_structure_galois_valuation_descent.h m x₀ → M.clifford_algebra_relations m (dual_basis_structure_galois_valuation_descent.choose_gal_lift m x) (dual_basis_structure_galois_valuation_descent.zeta m x)
  nsmul_kernel_card_eq : ∀ᶠ m in graded_data_structure, ∀ x₀ ∈ dual_basis_structure_galois_valuation_descent.pushforward_3 S m, ∀ᶠ x in 𝓝 x₀, (∀ i, dual_basis_structure_galois_valuation_descent.f i m x = 0) →
    dual_basis_structure_galois_valuation_descent.h m x = dual_basis_structure_galois_valuation_descent.h m x₀ → dual_basis_structure_galois_valuation_descent.choose_gal_lift m x = dual_basis_structure_galois_valuation_descent.choose_gal_lift m x₀ → dual_basis_structure_galois_valuation_descent.zeta m x = dual_basis_structure_galois_valuation_descent.zeta m x₀ → x = x₀

def reduction_exists (M : cone_data_transcendence_cone_existence) (T : ℕ → ℝ) : Prop :=
  ∀ (S : ultrafilter_limit_homomorphism M.K 0) (g : gl_poly_matrix M), ideal_geometry_conjectures.GL.spectral_decomposition_core T → diophantine_sieve_existence M S g → growth_param_conditions T S → ideal_geometry_conjectures.GL.loc_stability T S →
    ∀ (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (δ : ℕ), (∀ e m, (Pm e m).totalDegree ≤ δ) →
    (∀ e, is_pull_family S (fun m x => MvPolynomial.eval (int_to_complex_embedding_multivariate_system_framework (g m x)) (Pm e m) = 0)) →
    ∃ (S' : ultrafilter_limit_homomorphism M.K 0) (dual_basis_structure_galois_valuation_descent : embedding_data_multivariate_system_framework M), subset_sequence S' S ∧ growth_param_conditions T S' ∧ encoding_data dual_basis_structure_galois_valuation_descent T S' g (ideal_geometry_conjectures.GL.Loc T S) Pm

def encoding_pullback_properties : Prop :=
  ∀ (M : cone_data_transcendence_cone_existence) (T : ℕ → ℝ) (S : ultrafilter_limit_homomorphism M.K 0) (g : gl_poly_matrix M) (Λ : Submodule ℚ (Fin M.K → ℚ))
    (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (dual_basis_structure_galois_valuation_descent : embedding_data_multivariate_system_framework M),
    ideal_geometry_conjectures.GL.spectral_decomposition_core T → encoding_data dual_basis_structure_galois_valuation_descent T S g Λ Pm →
    (growth_param_conditions T S → growth_param_conditions T (dual_basis_structure_galois_valuation_descent.pushforward_3 S)) ∧
    (∀ (k : ℕ) (h_k_bound_3 : Fin k → M.ι), is_pull_family (dual_basis_structure_galois_valuation_descent.pushforward_3 S) (integrality_on_coordinates T (dual_basis_structure_galois_valuation_descent.eg ∘ h_k_bound_3))) ∧
    ∀ S' : ultrafilter_limit_homomorphism dual_basis_structure_galois_valuation_descent.prime_ideal_with_homogeneous_conditions dual_basis_structure_galois_valuation_descent.ℓ, subset_sequence S' (dual_basis_structure_galois_valuation_descent.pushforward_3 S) → growth_param_conditions T S' →
      subset_sequence (dual_basis_structure_galois_valuation_descent.pull S S') S ∧ growth_param_conditions T (dual_basis_structure_galois_valuation_descent.pull S S')

def encoding_local_membership : Prop :=
  ∀ (M : cone_data_transcendence_cone_existence) (T : ℕ → ℝ) (S : ultrafilter_limit_homomorphism M.K 0) (g : gl_poly_matrix M) (Λ : Submodule ℚ (Fin M.K → ℚ))
    (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (dual_basis_structure_galois_valuation_descent : embedding_data_multivariate_system_framework M),
    ideal_geometry_conjectures.GL.spectral_decomposition_core T → encoding_data dual_basis_structure_galois_valuation_descent T S g Λ Pm → ∀ S' : ultrafilter_limit_homomorphism dual_basis_structure_galois_valuation_descent.prime_ideal_with_homogeneous_conditions dual_basis_structure_galois_valuation_descent.ℓ, subset_sequence S' (dual_basis_structure_galois_valuation_descent.pushforward_3 S) → rational_linear_form_bounded T S' →
      ∃ v : Fin M.K → ℚ, v ∉ Λ ∧ v ∈ ideal_geometry_conjectures.GL.Loc T (dual_basis_structure_galois_valuation_descent.pull S S')

def encoding_degree_bound_transfer : Prop :=
  ∀ (M : cone_data_transcendence_cone_existence) (T : ℕ → ℝ) (S : ultrafilter_limit_homomorphism M.K 0) (g : gl_poly_matrix M) (Λ : Submodule ℚ (Fin M.K → ℚ))
    (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (dual_basis_structure_galois_valuation_descent : embedding_data_multivariate_system_framework M),
    ideal_geometry_conjectures.GL.spectral_decomposition_core T → encoding_data dual_basis_structure_galois_valuation_descent T S g Λ Pm → ∀ (k : ℕ) (h_k_bound_3 : Fin k → M.ι), Function.Injective h_k_bound_3 →
    ∀ S' : ultrafilter_limit_homomorphism dual_basis_structure_galois_valuation_descent.prime_ideal_with_homogeneous_conditions dual_basis_structure_galois_valuation_descent.ℓ, subset_sequence S' (dual_basis_structure_galois_valuation_descent.pushforward_3 S) →
    (∃ Dg : ℕ, ∀ᶠ m in graded_data_structure, ∃ G : MvPolynomial (Fin k) ℂ, G ≠ 0 ∧ G.totalDegree ≤ Dg ∧
      ∀ x ∈ S' m, MvPolynomial.eval (fun i => x.1 (dual_basis_structure_galois_valuation_descent.eg (h_k_bound_3 i))) G = 0) →
    some_degree_vanishing (dual_basis_structure_galois_valuation_descent.pull S S') g (Finset.univ.image h_k_bound_3)

def form_preservation_diophantine : Prop :=
  ∀ (M : cone_data_transcendence_cone_existence) (T : ℕ → ℝ) (S : ultrafilter_limit_homomorphism M.K 0) (g : gl_poly_matrix M) (Λ : Submodule ℚ (Fin M.K → ℚ))
    (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (dual_basis_structure_galois_valuation_descent : embedding_data_multivariate_system_framework M), encoding_data dual_basis_structure_galois_valuation_descent T S g Λ Pm →
    ∀ᶠ m in graded_data_structure, ∀ x ∈ S m, M.full_data_transcendence_bounded_freeness m (g m x) x.1 → ∀ y : ℂ → X dual_basis_structure_galois_valuation_descent.prime_ideal_with_homogeneous_conditions dual_basis_structure_galois_valuation_descent.ℓ, AnalyticAt ℂ y 0 → y 0 = dual_basis_structure_galois_valuation_descent.emb m x →
      (∀ᶠ s in 𝓝 (0 : ℂ), (∀ i, dual_basis_structure_galois_valuation_descent.f i m (y s) = 0) ∧ dual_basis_structure_galois_valuation_descent.h m (y s) = dual_basis_structure_galois_valuation_descent.h m (dual_basis_structure_galois_valuation_descent.emb m x)) →
      ¬ (∀ᶠ s in 𝓝 (0 : ℂ), dual_basis_structure_galois_valuation_descent.zeta m (y s) = x.1) →
      (∀ e e' : M.ι, ∃ H : MvPolynomial (Fin 2) ℂ, H ≠ 0 ∧ ∀ᶠ s in 𝓝 (0 : ℂ),
        MvPolynomial.eval ![dual_basis_structure_galois_valuation_descent.choose_gal_lift m (y s) e, dual_basis_structure_galois_valuation_descent.choose_gal_lift m (y s) e'] H = 0) →
      is_degenerate_point M m x.1

def no_encoding_contradiction : Prop :=
  form_preservation_diophantine → ∀ (M : cone_data_transcendence_cone_existence) (T : ℕ → ℝ) (S : ultrafilter_limit_homomorphism M.K 0) (g : gl_poly_matrix M) (Λ : Submodule ℚ (Fin M.K → ℚ))
    (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (dual_basis_structure_galois_valuation_descent : embedding_data_multivariate_system_framework M) (k : ℕ) (h_k_bound_3 : Fin k → M.ι),
    ideal_geometry_conjectures.GL.spectral_decomposition_core T → diophantine_sieve_existence M S g → encoding_data dual_basis_structure_galois_valuation_descent T S g Λ Pm → nonvanishing_after_removal S g Pm (Finset.univ.image h_k_bound_3) →
    ∀ S' : ultrafilter_limit_homomorphism dual_basis_structure_galois_valuation_descent.prime_ideal_with_homogeneous_conditions dual_basis_structure_galois_valuation_descent.ℓ, subset_sequence S' (dual_basis_structure_galois_valuation_descent.pushforward_3 S) → growth_param_conditions T S' →
      is_pull_family S' (ideal_geometry_conjectures.GL.analytic_curve_with_fixed_coordinates dual_basis_structure_galois_valuation_descent.f dual_basis_structure_galois_valuation_descent.h (dual_basis_structure_galois_valuation_descent.eg ∘ h_k_bound_3)) → False

def encoding_reduction_step : Prop :=
  ideal_geometry_conjectures.B.zero_set_finiteness_bound_power_series_weighted_norm_framework → form_preservation_diophantine → finite_cover_decomposition_property → ∀ (M : cone_data_transcendence_cone_existence) (T : ℕ → ℝ) (S : ultrafilter_limit_homomorphism M.K 0) (g : gl_poly_matrix M)
    (Λ : Submodule ℚ (Fin M.K → ℚ)) (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (dual_basis_structure_galois_valuation_descent : embedding_data_multivariate_system_framework M) (k : ℕ)
    (h_k_bound_3 : Fin k → M.ι) (δ : ℕ), well_posed_system M → 1 ≤ k → Function.Injective h_k_bound_3 → ideal_geometry_conjectures.GL.spectral_decomposition_core T →
    diophantine_sieve_existence M S g → encoding_data dual_basis_structure_galois_valuation_descent T S g Λ Pm → nonvanishing_after_removal S g Pm (Finset.univ.image h_k_bound_3) → 1 ≤ δ →
    (∀ e m, (Pm e m).totalDegree ≤ δ) →
    ∀ S' : ultrafilter_limit_homomorphism dual_basis_structure_galois_valuation_descent.prime_ideal_with_homogeneous_conditions dual_basis_structure_galois_valuation_descent.ℓ, subset_sequence S' (dual_basis_structure_galois_valuation_descent.pushforward_3 S) → growth_param_conditions T S' →
      is_pull_family S' (ideal_geometry_conjectures.GL.analytic_section_with_additive_coordinates dual_basis_structure_galois_valuation_descent.f dual_basis_structure_galois_valuation_descent.h (dual_basis_structure_galois_valuation_descent.eg ∘ h_k_bound_3)) →
      ∃ (S'' : ultrafilter_limit_homomorphism M.K 0) (g' : gl_poly_matrix M), subset_sequence S'' (dual_basis_structure_galois_valuation_descent.pull S S') ∧ growth_param_conditions T S'' ∧
        diophantine_sieve_existence M S'' g' ∧ eventually_constant_family S'' g'

def main_prop_definition_encoding_and_diophantine_reduction : Prop :=
  finite_cover_decomposition_property → ∀ (M : cone_data_transcendence_cone_existence) (T : ℕ → ℝ) (S : ultrafilter_limit_homomorphism M.K 0) (g : gl_poly_matrix M) (k : ℕ) (eisenstein_lambert_series : Finset M.ι),
    ideal_geometry_conjectures.GL.spectral_decomposition_core T → diophantine_sieve_existence M S g → growth_param_conditions T S → vanishing_on_large_subsets S g k → eisenstein_lambert_series.card = k →
    ∃ S' : ultrafilter_limit_homomorphism M.K 0, subset_sequence S' S ∧ growth_param_conditions T S' ∧ (some_degree_vanishing S' g eisenstein_lambert_series ∨
      ∃ (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (δ : ℕ), 1 ≤ δ ∧
        (∀ e m, (Pm e m).totalDegree ≤ δ) ∧
        (∀ e, is_pull_family S' (fun m x => MvPolynomial.eval (int_to_complex_embedding_multivariate_system_framework (g m x)) (Pm e m) = 0)) ∧
        nonvanishing_after_removal S' g Pm eisenstein_lambert_series)

section frame

variable {M : cone_data_transcendence_cone_existence} {T : ℕ → ℝ} {S : ultrafilter_limit_homomorphism M.K 0} {g : gl_poly_matrix M}
  {Λ : Submodule ℚ (Fin M.K → ℚ)} {Pm : M.ι → ℕ → MvPolynomial M.ι ℂ} {dual_basis_structure_galois_valuation_descent : embedding_data_multivariate_system_framework M}

theorem image_card_eq (hF : encoding_data dual_basis_structure_galois_valuation_descent T S g Λ Pm) (m : ℕ) : (dual_basis_structure_galois_valuation_descent.pushforward_3 S m).card = (S m).card := by
  classical
  unfold embedding_data_multivariate_system_framework.pushforward_3
  convert Finset.card_image_of_injOn (hF.inj m)

theorem g_component_formula (hF : encoding_data dual_basis_structure_galois_valuation_descent T S g Λ Pm) {m : ℕ} {x : X M.K 0} (hx : x ∈ S m) (e : M.ι) :
    int_to_complex_embedding_multivariate_system_framework (g m x) e = (dual_basis_structure_galois_valuation_descent.g_at_base m e : ℂ) + ((T m : ℝ) : ℂ) * (dual_basis_structure_galois_valuation_descent.emb m x).1 (dual_basis_structure_galois_valuation_descent.eg e) := by
  rw [← hF.gal_lift_eq_embedding m x hx]
  exact hF.h_gal_lift_eq_2 m _ e

theorem emb_second_component_formula (hF : encoding_data dual_basis_structure_galois_valuation_descent T S g Λ Pm) {m : ℕ} {x : X M.K 0} (hx : x ∈ S m) (i : Fin dual_basis_structure_galois_valuation_descent.ℓ) :
    (dual_basis_structure_galois_valuation_descent.emb m x).2 i = ∑ j, ((dual_basis_structure_galois_valuation_descent.lie_algebra_homomorphism_structure i j : ℚ) : ℂ) * x.1 j := by
  rw [hF.coefficient_identity_for_G m (dual_basis_structure_galois_valuation_descent.emb m x), hF.zeta_emb_eq m x hx]

end frame

theorem reduction_preserves_structure_result : encoding_pullback_properties := by
  intro M T S g Λ Pm dual_basis_structure_galois_valuation_descent hT hF
  refine ⟨fun hB => ?_, fun k h_k_bound_3 => ?_, fun S' hS' hB' =>
    ⟨fun m x hx => (pull_membership_iff_analytic_linear_factor_bounds.mp hx).1, ?_⟩⟩
  · obtain ⟨η, hη, h⟩ := hB
    refine ⟨η, hη, h.mono fun m hm => ?_⟩
    rw [image_card_eq hF m]
    exact hm
  · refine Filter.Eventually.of_forall fun m y hy => ?_
    obtain ⟨x, hx, rfl⟩ := image_membership_iff_analytic_linear_factor_bounds.mp hy
    intro i
    refine ⟨g m x (h_k_bound_3 i) - dual_basis_structure_galois_valuation_descent.g_at_base m (h_k_bound_3 i), ?_⟩
    have h1 := g_component_formula hF hx (h_k_bound_3 i)
    have h2 : int_to_complex_embedding_multivariate_system_framework (g m x) (h_k_bound_3 i) = ((g m x (h_k_bound_3 i) : ℤ) : ℂ) := rfl
    rw [h2] at h1
    simp only [Function.comp_apply]
    push_cast
    linear_combination -h1
  · obtain ⟨η, hη, h⟩ := hB'
    refine ⟨η, hη, h.mono fun m hm => hm.trans ?_⟩
    exact_mod_cast pull_card_lower_bound hS' m

theorem locality_transfer_result : encoding_local_membership := by
  intro M T S g Λ Pm dual_basis_structure_galois_valuation_descent hT hF S' hS' hW
  obtain ⟨κ, hκ, hw⟩ := hW
  refine ⟨∑ i, κ i • dual_basis_structure_galois_valuation_descent.lie_algebra_homomorphism_structure i, hF.not_in_lambda κ hκ, ?_⟩
  rw [local_diophantine_approximation_char]
  intro η hη
  refine ⟨4 / η ^ 2, ?_⟩
  filter_upwards [hw] with m hm
  obtain ⟨c, hc⟩ := hm
  refine ⟨c, fun x hx => ?_⟩
  obtain ⟨hxS, analytic_linear_factor_bound⟩ := pull_membership_iff_analytic_linear_factor_bounds.mp hx
  have e1 : (∑ i, ((κ i : ℚ) : ℂ) * (dual_basis_structure_galois_valuation_descent.emb m x).2 i) =
      ∑ j, (((∑ i, κ i • dual_basis_structure_galois_valuation_descent.lie_algebra_homomorphism_structure i) j : ℚ) : ℂ) * x.1 j := by
    simp only [emb_second_component_formula hF hxS, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h3 := hc _ analytic_linear_factor_bound
  rw [e1, imaginary_part_of_rational_linear_combination] at h3
  exact h3.trans (log_squared_bound_by_power_analytic_linear_factor_bounds (hT.2 m) hη)

theorem pullback_polynomial_vanishing_result : encoding_degree_bound_transfer := by
  intro M T S g Λ Pm dual_basis_structure_galois_valuation_descent hT hF k h_k_bound_3 left_kernel_of_one_minus_eps S' hS' hrel
  obtain ⟨Dg, hG⟩ := hrel
  refine ⟨Dg, ?_⟩
  filter_upwards [hG] with m hm
  obtain ⟨G, h_min_spec, h_log_height_bound_17, h_last_component_7⟩ := hm
  have hTm : ((T m : ℝ) : ℂ) ≠ 0 := by
    have h1 := hT.2 m
    exact_mod_cast (by linarith : T m ≠ 0)
  let σ : Fin k → MvPolynomial M.ι ℂ := fun i =>
    (MvPolynomial.X (h_k_bound_3 i) - MvPolynomial.C ((dual_basis_structure_galois_valuation_descent.g_at_base m (h_k_bound_3 i) : ℤ) : ℂ)) *
      MvPolynomial.C (((T m : ℝ) : ℂ)⁻¹)
  have hσ : ∀ (a : M.ι → ℂ) (i : Fin k),
      MvPolynomial.eval a (σ i) = (a (h_k_bound_3 i) - ((dual_basis_structure_galois_valuation_descent.g_at_base m (h_k_bound_3 i) : ℤ) : ℂ)) * ((T m : ℝ) : ℂ)⁻¹ := by
    intro a i
    simp only [σ, map_mul, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C]
  have hcan : ∀ (u y : ℂ), (u + ((T m : ℝ) : ℂ) * y - u) * ((T m : ℝ) : ℂ)⁻¹ = y := by
    intro u y
    rw [add_sub_cancel_left, mul_comm, ← mul_assoc, inv_mul_cancel₀ hTm, one_mul]
  refine ⟨MvPolynomial.bind₁ σ G, ?_, ?_, ?_, ?_⟩
  · intro h0
    apply h_min_spec
    apply MvPolynomial.funext
    intro b
    have h1 := congrArg (MvPolynomial.eval (Function.extend h_k_bound_3
      (fun i => ((dual_basis_structure_galois_valuation_descent.g_at_base m (h_k_bound_3 i) : ℤ) : ℂ) + ((T m : ℝ) : ℂ) * b i) 0)) h0
    rw [eval_bind_one_composition, map_zero] at h1
    rw [map_zero, ← h1]
    refine congrArg (fun a => MvPolynomial.eval a G) (funext fun i => ?_)
    rw [hσ, left_kernel_of_one_minus_eps.extend_apply, hcan]
  · intro v ratio_le_sum_cross
    have h1 := MvPolynomial.vars_bind₁ σ G ratio_le_sum_cross
    rw [Finset.mem_biUnion] at h1
    obtain ⟨i, -, hi⟩ := h1
    have h2 := linear_factor_vars_subset_analytic_linear_factor_bounds (h_k_bound_3 i) _ _ hi
    rw [Finset.mem_singleton] at h2
    rw [h2]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  · exact (bind_one_degree_bound_analytic_linear_factor_bounds σ (fun i => linear_factor_degree_le_one _ _ _) G).trans h_log_height_bound_17
  · intro x hx
    obtain ⟨hxS, analytic_linear_factor_bound⟩ := pull_membership_iff_analytic_linear_factor_bounds.mp hx
    rw [eval_bind_one_composition, ← h_last_component_7 _ analytic_linear_factor_bound]
    refine congrArg (fun a => MvPolynomial.eval a G) (funext fun i => ?_)
    rw [hσ, g_component_formula hF hxS, hcan]

theorem analytic_zeta_polynomial_dependence_holds : form_preservation_diophantine := by
  intro M T S g Λ Pm dual_basis_structure_galois_valuation_descent hF
  obtain ⟨C, hz⟩ := hF.laurent_exists
  filter_upwards [hF.encode, hz] with m h_range_encard obtain_decomp
  obtain ⟨obtain_laurent, power_series_to_laurent, hζ, -⟩ := obtain_decomp
  intro x hx hgd y hy hy0 aeval_homogeneous_scaling_independence_valuation hnc hH
  have hx' : dual_basis_structure_galois_valuation_descent.emb m x ∈ dual_basis_structure_galois_valuation_descent.pushforward_3 S m := Finset.mem_image_of_mem _ hx
  have ht : Tendsto y (𝓝 0) (𝓝 (dual_basis_structure_galois_valuation_descent.emb m x)) := by
    rw [← hy0]
    exact hy.continuousAt.tendsto
  refine ⟨g m x, hgd, fun s => dual_basis_structure_galois_valuation_descent.choose_gal_lift m (y s), fun s => dual_basis_structure_galois_valuation_descent.zeta m (y s), ?_, ?_, ?_, ?_, hnc, ?_, hH⟩
  · refine AnalyticAt.pi fun e => ?_
    have e1 : (fun s => dual_basis_structure_galois_valuation_descent.choose_gal_lift m (y s) e) = fun s =>
        (dual_basis_structure_galois_valuation_descent.g_at_base m e : ℂ) + ((T m : ℝ) : ℂ) * (y s).1 (dual_basis_structure_galois_valuation_descent.eg e) :=
      funext fun s => hF.h_gal_lift_eq_2 m _ e
    rw [e1]
    exact analyticAt_const.add (analyticAt_const.mul (analytic_component _ hy))
  · have e1 : (fun s => dual_basis_structure_galois_valuation_descent.zeta m (y s)) = fun s => obtain_laurent + power_series_to_laurent (y s) :=
      funext fun s => hζ (y s)
    rw [e1]
    exact analyticAt_const.add (analytic_comp_linear_map_analytic_linear_factor_bounds power_series_to_laurent hy)
  · show dual_basis_structure_galois_valuation_descent.zeta m (y 0) = x.1
    rw [hy0, hF.zeta_emb_eq m x hx]
  · show dual_basis_structure_galois_valuation_descent.choose_gal_lift m (y 0) = int_to_complex_embedding_multivariate_system_framework (g m x)
    rw [hy0, hF.gal_lift_eq_embedding m x hx]
  · filter_upwards [ht.eventually (h_range_encard _ hx'), aeval_homogeneous_scaling_independence_valuation] with s h1 h2
    exact h1 h2.1 h2.2

section frame

variable {M : cone_data_transcendence_cone_existence} {T : ℕ → ℝ} {S : ultrafilter_limit_homomorphism M.K 0} {g : gl_poly_matrix M}
  {Λ : Submodule ℚ (Fin M.K → ℚ)} {Pm : M.ι → ℕ → MvPolynomial M.ι ℂ} {dual_basis_structure_galois_valuation_descent : embedding_data_multivariate_system_framework M}

theorem analyticAt_composed_coefficient {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] (hF : encoding_data dual_basis_structure_galois_valuation_descent T S g Λ Pm)
    (m : ℕ) {u : W → X dual_basis_structure_galois_valuation_descent.prime_ideal_with_homogeneous_conditions dual_basis_structure_galois_valuation_descent.ℓ} {w : W} (hu : AnalyticAt ℂ u w) (e : M.ι) :
    AnalyticAt ℂ (fun s => dual_basis_structure_galois_valuation_descent.choose_gal_lift m (u s) e) w := by
  have e_anticommutation : (fun s => dual_basis_structure_galois_valuation_descent.choose_gal_lift m (u s) e) =
      fun s => (dual_basis_structure_galois_valuation_descent.g_at_base m e : ℂ) + ((T m : ℝ) : ℂ) * (u s).1 (dual_basis_structure_galois_valuation_descent.eg e) :=
    funext fun s => hF.h_gal_lift_eq_2 m _ e
  rw [e_anticommutation]
  exact analyticAt_const.add (analyticAt_const.mul (analyticAt_fst_component _ hu))

theorem local_uniqueness_on_constraints (hF : encoding_data dual_basis_structure_galois_valuation_descent T S g Λ Pm) :
    ∀ᶠ m in graded_data_structure, ∀ x ∈ S m, ∀ y : ℂ → X dual_basis_structure_galois_valuation_descent.prime_ideal_with_homogeneous_conditions dual_basis_structure_galois_valuation_descent.ℓ, ContinuousAt y 0 → y 0 = dual_basis_structure_galois_valuation_descent.emb m x →
      (∀ᶠ s in 𝓝 (0 : ℂ), (∀ i, dual_basis_structure_galois_valuation_descent.f i m (y s) = 0) ∧ dual_basis_structure_galois_valuation_descent.h m (y s) = dual_basis_structure_galois_valuation_descent.h m (dual_basis_structure_galois_valuation_descent.emb m x) ∧
        dual_basis_structure_galois_valuation_descent.choose_gal_lift m (y s) = dual_basis_structure_galois_valuation_descent.choose_gal_lift m (dual_basis_structure_galois_valuation_descent.emb m x) ∧ dual_basis_structure_galois_valuation_descent.zeta m (y s) = dual_basis_structure_galois_valuation_descent.zeta m (dual_basis_structure_galois_valuation_descent.emb m x)) →
      ∀ᶠ s in 𝓝 (0 : ℂ), y s = dual_basis_structure_galois_valuation_descent.emb m x := by
  filter_upwards [hF.nsmul_kernel_card_eq] with m hm
  intro x hx y hy hy0 aeval_homogeneous_scaling_independence_valuation
  have hx' : dual_basis_structure_galois_valuation_descent.emb m x ∈ dual_basis_structure_galois_valuation_descent.pushforward_3 S m := by
    unfold embedding_data_multivariate_system_framework.pushforward_3
    exact Finset.mem_image_of_mem _ hx
  have ht : Tendsto y (𝓝 0) (𝓝 (dual_basis_structure_galois_valuation_descent.emb m x)) := by
    rw [← hy0]
    exact hy.tendsto
  filter_upwards [ht.eventually (hm _ hx'), aeval_homogeneous_scaling_independence_valuation] with s hs1 pfaffian_as_determinant_of_submatrix
  exact hs1 pfaffian_as_determinant_of_submatrix.1 pfaffian_as_determinant_of_submatrix.2.1 pfaffian_as_determinant_of_submatrix.2.2.1 pfaffian_as_determinant_of_submatrix.2.2.2

theorem existence_of_algebraic_relation (hF : encoding_data dual_basis_structure_galois_valuation_descent T S g Λ Pm) (m : ℕ) (x : X M.K 0) (hx : x ∈ S m) (k : ℕ)
    (h_k_bound_3 : Fin k → M.ι) (hinj : Function.Injective h_k_bound_3) (y : ℂ → X dual_basis_structure_galois_valuation_descent.prime_ideal_with_homogeneous_conditions dual_basis_structure_galois_valuation_descent.ℓ)
    (v : Fin k → ℂ)
    (h_eventually_dual_zero : ∀ᶠ s in 𝓝 (0 : ℂ), (∀ i, dual_basis_structure_galois_valuation_descent.f i m (y s) = 0) ∧
      ∀ i, (y s).1 (dual_basis_structure_galois_valuation_descent.eg (h_k_bound_3 i)) = (dual_basis_structure_galois_valuation_descent.emb m x).1 (dual_basis_structure_galois_valuation_descent.eg (h_k_bound_3 i)) + s * v i)
    (hLc : ∀ j, j ∉ Finset.univ.image h_k_bound_3 → (Pm j m).vars ⊆ insert j (Finset.univ.image h_k_bound_3) ∧
      MvPolynomial.eval (int_to_complex_embedding_multivariate_system_framework (g m x)) (remove_variable_part j (Pm j m)) ≠ 0)
    (e : M.ι) : ∃ P : MvPolynomial (Fin 2) ℂ, P ≠ 0 ∧
      ∀ᶠ s in 𝓝 (0 : ℂ), MvPolynomial.eval ![s, dual_basis_structure_galois_valuation_descent.choose_gal_lift m (y s) e] P = 0 := by
  classical
  set eisenstein_lambert_series := Finset.univ.image h_k_bound_3 with j_squared_eq_neg_one
  set c := dual_basis_structure_galois_valuation_descent.choose_gal_lift m (dual_basis_structure_galois_valuation_descent.emb m x) with hc
  have hcx : c = int_to_complex_embedding_multivariate_system_framework (g m x) := by rw [hc, hF.gal_lift_eq_embedding m x hx]
  let β : M.ι → ℂ := fun e' =>
    if h : ∃ i, h_k_bound_3 i = e' then ((T m : ℝ) : ℂ) * v h.choose else 0
  have hβ : ∀ i, β (h_k_bound_3 i) = ((T m : ℝ) : ℂ) * v i := by
    intro i
    have h : ∃ i', h_k_bound_3 i' = h_k_bound_3 i := ⟨i, rfl⟩
    simp only [β, dif_pos h]
    rw [hinj h.choose_spec]
  have left_kernel_of_one_minus_eps : ∀ᶠ s in 𝓝 (0 : ℂ), ∀ e' ∈ eisenstein_lambert_series, dual_basis_structure_galois_valuation_descent.choose_gal_lift m (y s) e' = c e' + β e' * s := by
    filter_upwards [h_eventually_dual_zero] with s hs
    intro e' coroot_commutes_with_other_e
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 coroot_commutes_with_other_e
    rw [hc, hF.h_gal_lift_eq_2, hF.h_gal_lift_eq_2, hs.2 i, hβ]
    ring
  by_cases he : e ∈ eisenstein_lambert_series
  · refine ⟨MvPolynomial.X 1 - MvPolynomial.C (c e) - MvPolynomial.C (β e) * MvPolynomial.X 0,
      ?_, ?_⟩
    · intro h0
      have h1 := congrArg (MvPolynomial.eval ![0, c e + 1]) h0
      simp at h1
    · filter_upwards [left_kernel_of_one_minus_eps] with s hs
      simp [hs e he]
  · obtain ⟨vars_subset_s, hlc⟩ := hLc e he
    let ψ : M.ι → MvPolynomial (Fin 2) ℂ := fun e' =>
      if e' = e then MvPolynomial.X 1 else MvPolynomial.C (c e') + MvPolynomial.C (β e') * MvPolynomial.X 0
    refine ⟨MvPolynomial.aeval ψ (Pm e m), ?_, ?_⟩
    · intro h0
      have h1 := congrArg (MvPolynomial.aeval (R := ℂ) ![(0 : Polynomial ℂ), Polynomial.X]) h0
      rw [aeval_aeval_comp, map_zero] at h1
      have e2 : (fun e' => MvPolynomial.aeval ![(0 : Polynomial ℂ), Polynomial.X] (ψ e')) =
          fun e' => if e' = e then (Polynomial.X : Polynomial ℂ) else Polynomial.C (c e') := by
        funext e'
        by_cases h : e' = e
        · simp [ψ, h]
        · simp [ψ, h]
      rw [e2] at h1
      apply hlc
      rw [← hcx, ← aeval_coeff_eq_eval_derivative, h1, Polynomial.coeff_zero]
    · filter_upwards [h_eventually_dual_zero, left_kernel_of_one_minus_eps] with s hs hJs
      rw [eval_aeval_commutes_analytic_polynomial_strata]
      obtain ⟨i0, kernel_preservation_bounded_height_polynomials_and_eigenform_exi⟩ := hF.eval_polarization e
      rw [← hs.1 i0, kernel_preservation_bounded_height_polynomials_and_eigenform_exi]
      apply eval_congr_of_vars_agree
      intro e' coroot_commutes_with_other_e
      rcases Finset.mem_insert.1 (vars_subset_s coroot_commutes_with_other_e) with h | h
      · subst h
        simp [ψ]
      · by_cases h' : e' = e
        · subst h'
          simp [ψ]
        · simp only [ψ, if_neg h']
          rw [hJs e' h]
          simp [mul_comm]

theorem zeta_constancy_under_negation (hF : encoding_data dual_basis_structure_galois_valuation_descent T S g Λ Pm) (m : ℕ) (x : X M.K 0) (hx : x ∈ S m) (k : ℕ)
    (h_k_bound_3 : Fin k → M.ι) (hinj : Function.Injective h_k_bound_3) (Θ : (Fin k → ℂ) → X dual_basis_structure_galois_valuation_descent.prime_ideal_with_homogeneous_conditions dual_basis_structure_galois_valuation_descent.ℓ)
    (hΘ : AnalyticAt ℂ Θ 0) (h_cast_nonneg_4 : Θ 0 = dual_basis_structure_galois_valuation_descent.emb m x)
    (h_eventually_dual : ∀ᶠ v in 𝓝 (0 : Fin k → ℂ), (∀ i, dual_basis_structure_galois_valuation_descent.f i m (Θ v) = 0) ∧
      dual_basis_structure_galois_valuation_descent.h m (Θ v) = dual_basis_structure_galois_valuation_descent.h m (dual_basis_structure_galois_valuation_descent.emb m x) ∧
      ∀ i, (Θ v).1 (dual_basis_structure_galois_valuation_descent.eg (h_k_bound_3 i)) = (dual_basis_structure_galois_valuation_descent.emb m x).1 (dual_basis_structure_galois_valuation_descent.eg (h_k_bound_3 i)) + v i)
    (hLc : ∀ j, j ∉ Finset.univ.image h_k_bound_3 → (Pm j m).vars ⊆ insert j (Finset.univ.image h_k_bound_3) ∧
      MvPolynomial.eval (int_to_complex_embedding_multivariate_system_framework (g m x)) (remove_variable_part j (Pm j m)) ≠ 0)
    (h_laurent_exists : ∃ (obtain_laurent : Fin M.K → ℂ) (power_series_to_laurent : X dual_basis_structure_galois_valuation_descent.prime_ideal_with_homogeneous_conditions dual_basis_structure_galois_valuation_descent.ℓ →ₗ[ℂ] (Fin M.K → ℂ)),
      ∀ x, dual_basis_structure_galois_valuation_descent.zeta m x = obtain_laurent + power_series_to_laurent x)
    (h_analytic_at_vanishing : ∀ y : ℂ → X dual_basis_structure_galois_valuation_descent.prime_ideal_with_homogeneous_conditions dual_basis_structure_galois_valuation_descent.ℓ, AnalyticAt ℂ y 0 → y 0 = dual_basis_structure_galois_valuation_descent.emb m x →
      (∀ᶠ s in 𝓝 (0 : ℂ), (∀ i, dual_basis_structure_galois_valuation_descent.f i m (y s) = 0) ∧ dual_basis_structure_galois_valuation_descent.h m (y s) = dual_basis_structure_galois_valuation_descent.h m (dual_basis_structure_galois_valuation_descent.emb m x)) →
      ¬ (∀ᶠ s in 𝓝 (0 : ℂ), dual_basis_structure_galois_valuation_descent.zeta m (y s) = x.1) →
      (∀ e e' : M.ι, ∃ H : MvPolynomial (Fin 2) ℂ, H ≠ 0 ∧ ∀ᶠ s in 𝓝 (0 : ℂ),
        MvPolynomial.eval ![dual_basis_structure_galois_valuation_descent.choose_gal_lift m (y s) e, dual_basis_structure_galois_valuation_descent.choose_gal_lift m (y s) e'] H = 0) →
      is_degenerate_point M m x.1)
    (hnA : ¬ is_degenerate_point M m x.1) :
    ∀ᶠ v in 𝓝 (0 : Fin k → ℂ), dual_basis_structure_galois_valuation_descent.zeta m (Θ v) = x.1 := by
  obtain ⟨obtain_laurent, power_series_to_laurent, hζ⟩ := h_laurent_exists
  by_contra hnc
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hΘ.eventually_analyticAt.and h_eventually_dual)
  have hex : ∃ v ∈ Metric.ball (0 : Fin k → ℂ) (ε / 2), dual_basis_structure_galois_valuation_descent.zeta m (Θ v) ≠ x.1 := by
    by_contra h
    push Not at h
    exact hnc (Metric.eventually_nhds_iff_ball.2 ⟨ε / 2, by linarith, h⟩)
  obtain ⟨v, ratio_le_sum_cross, evaluation_degree_bound_weighted_homogeneity_evaluation_integral⟩ := hex
  let y : ℂ → X dual_basis_structure_galois_valuation_descent.prime_ideal_with_homogeneous_conditions dual_basis_structure_galois_valuation_descent.ℓ := fun s => Θ (s • v)
  have hmem : ∀ s ∈ Metric.ball (0 : ℂ) 2, s • v ∈ Metric.ball (0 : Fin k → ℂ) ε := by
    intro s hs
    rw [Metric.mem_ball, dist_zero_right] at hs ratio_le_sum_cross ⊢
    rw [norm_smul]
    nlinarith [norm_nonneg s, norm_nonneg v]
  have hyA : ∀ s ∈ Metric.ball (0 : ℂ) 2, AnalyticAt ℂ y s := fun s hs =>
    AnalyticAt.comp (g := Θ) (f := fun s : ℂ => s • v) (hball _ (hmem s hs)).1
      (analyticAt_id.smul analyticAt_const)
  have hy0 : y 0 = dual_basis_structure_galois_valuation_descent.emb m x := by simp [y, h_cast_nonneg_4]
  have h_linear_map : Tendsto (fun s : ℂ => s • v) (𝓝 0) (𝓝 0) := by
    have hc : Continuous fun s : ℂ => s • v := continuous_id.smul continuous_const
    simpa only [zero_smul] using hc.tendsto 0
  have h_eventually_dual_zero := h_linear_map.eventually h_eventually_dual
  have zero_in_ball_3 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 2 := Metric.mem_ball_self (by norm_num)
  apply hnA
  refine h_analytic_at_vanishing y (hyA 0 zero_in_ball_3) hy0 (h_eventually_dual_zero.mono fun s hs => ⟨hs.1, hs.2.1⟩) ?_ ?_
  · intro coeff_complex_height_bound
    have h_z_in_analytic : AnalyticOnNhd ℂ (fun s => dual_basis_structure_galois_valuation_descent.zeta m (y s)) (Metric.ball 0 2) := by
      intro s hs
      have e : (fun s => dual_basis_structure_galois_valuation_descent.zeta m (y s)) = fun s => obtain_laurent + power_series_to_laurent (y s) := funext fun s => hζ _
      rw [e]
      exact analyticAt_const.add (analyticAt_comp_linearMap power_series_to_laurent (hyA s hs))
    have q_exists := h_z_in_analytic.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      (convex_ball (0 : ℂ) 2).isPreconnected zero_in_ball_3 coeff_complex_height_bound
    have h1 : (1 : ℂ) ∈ Metric.ball (0 : ℂ) 2 := by
      rw [Metric.mem_ball, dist_zero_right, norm_one]
      norm_num
    apply evaluation_degree_bound_weighted_homogeneity_evaluation_integral
    have := q_exists h1
    simpa [y] using this
  · intro e e'
    have h_eventually_6 : ∀ᶠ s in 𝓝 (0 : ℂ), (∀ i, dual_basis_structure_galois_valuation_descent.f i m (y s) = 0) ∧
        ∀ i, (y s).1 (dual_basis_structure_galois_valuation_descent.eg (h_k_bound_3 i)) = (dual_basis_structure_galois_valuation_descent.emb m x).1 (dual_basis_structure_galois_valuation_descent.eg (h_k_bound_3 i)) + s * v i := by
      filter_upwards [h_eventually_dual_zero] with s hs
      refine ⟨hs.1, fun i => ?_⟩
      have := hs.2.2 i
      simpa [y] using this
    obtain ⟨P, hP, hPe⟩ := existence_of_algebraic_relation hF m x hx k h_k_bound_3 hinj y v h_eventually_6 hLc e
    obtain ⟨Q, hQ, hQe⟩ := existence_of_algebraic_relation hF m x hx k h_k_bound_3 hinj y v h_eventually_6 hLc e'
    exact analytic_curve_intersection (analyticAt_composed_coefficient hF m (hyA 0 zero_in_ball_3) e) (analyticAt_composed_coefficient hF m (hyA 0 zero_in_ball_3) e') hP hQ hPe hQe

theorem prime_ideal_membership_properties (hM : well_posed_system M) (hF : encoding_data dual_basis_structure_galois_valuation_descent T S g Λ Pm) (m : ℕ) (x : X M.K 0) (hx : x ∈ S m)
    (k : ℕ) (h_k_bound_3 : Fin k → M.ι) (hinj : Function.Injective h_k_bound_3) (hTm : T m ≠ 0)
    (Θ : (Fin k → ℂ) → X dual_basis_structure_galois_valuation_descent.prime_ideal_with_homogeneous_conditions dual_basis_structure_galois_valuation_descent.ℓ) (hΘ : AnalyticAt ℂ Θ 0) (h_cast_nonneg_4 : Θ 0 = dual_basis_structure_galois_valuation_descent.emb m x)
    (h_eventually_dual : ∀ᶠ v in 𝓝 (0 : Fin k → ℂ), (∀ i, dual_basis_structure_galois_valuation_descent.f i m (Θ v) = 0) ∧
      dual_basis_structure_galois_valuation_descent.h m (Θ v) = dual_basis_structure_galois_valuation_descent.h m (dual_basis_structure_galois_valuation_descent.emb m x) ∧
      ∀ i, (Θ v).1 (dual_basis_structure_galois_valuation_descent.eg (h_k_bound_3 i)) = (dual_basis_structure_galois_valuation_descent.emb m x).1 (dual_basis_structure_galois_valuation_descent.eg (h_k_bound_3 i)) + v i)
    (coeff_complex_height_bound : ∀ᶠ v in 𝓝 (0 : Fin k → ℂ), dual_basis_structure_galois_valuation_descent.zeta m (Θ v) = x.1)
    (h_range_encard : ∀ᶠ x'' in 𝓝 (dual_basis_structure_galois_valuation_descent.emb m x), (∀ i, dual_basis_structure_galois_valuation_descent.f i m x'' = 0) →
      dual_basis_structure_galois_valuation_descent.h m x'' = dual_basis_structure_galois_valuation_descent.h m (dual_basis_structure_galois_valuation_descent.emb m x) → M.clifford_algebra_relations m (dual_basis_structure_galois_valuation_descent.choose_gal_lift m x'') (dual_basis_structure_galois_valuation_descent.zeta m x'')) :
    (vanishing_ideal_analytic_polynomial_strata (fun v => dual_basis_structure_galois_valuation_descent.choose_gal_lift m (Θ v)) 0).IsPrime ∧
    (∀ e, Pm e m ∈ vanishing_ideal_analytic_polynomial_strata (fun v => dual_basis_structure_galois_valuation_descent.choose_gal_lift m (Θ v)) 0) ∧
    (∀ F : MvPolynomial M.ι ℂ, F.vars ⊆ Finset.univ.image h_k_bound_3 →
      F ∈ vanishing_ideal_analytic_polynomial_strata (fun v => dual_basis_structure_galois_valuation_descent.choose_gal_lift m (Θ v)) 0 → F = 0) ∧
    (∀ l, M.R l m x.1 ∈ vanishing_ideal_analytic_polynomial_strata (fun v => dual_basis_structure_galois_valuation_descent.choose_gal_lift m (Θ v)) 0) ∧
    (∀ F ∈ vanishing_ideal_analytic_polynomial_strata (fun v => dual_basis_structure_galois_valuation_descent.choose_gal_lift m (Θ v)) 0,
      MvPolynomial.eval (int_to_complex_embedding_multivariate_system_framework (g m x)) F = 0) := by
  refine ⟨vanishing_ideal_isPrime fun e => analyticAt_composed_coefficient hF m hΘ e, ?_, ?_, ?_, ?_⟩
  · intro e
    obtain ⟨i0, kernel_preservation_bounded_height_polynomials_and_eigenform_exi⟩ := hF.eval_polarization e
    rw [vanishing_ideal_mem_iff_analytic_polynomial_strata]
    filter_upwards [h_eventually_dual] with v ratio_le_sum_cross
    show MvPolynomial.eval (dual_basis_structure_galois_valuation_descent.choose_gal_lift m (Θ v)) (Pm e m) = 0
    rw [← kernel_preservation_bounded_height_polynomials_and_eigenform_exi]
    exact ratio_le_sum_cross.1 i0
  · intro F h_f h_measurable_2
    refine vanishing_polynomial_is_zero hTm hinj (fun e => (dual_basis_structure_galois_valuation_descent.g_at_base m e : ℂ)) (fun e => (dual_basis_structure_galois_valuation_descent.emb m x).1 (dual_basis_structure_galois_valuation_descent.eg e))
      ?_ h_f h_measurable_2
    filter_upwards [h_eventually_dual] with v ratio_le_sum_cross
    intro i
    show dual_basis_structure_galois_valuation_descent.choose_gal_lift m (Θ v) (h_k_bound_3 i) = (dual_basis_structure_galois_valuation_descent.g_at_base m (h_k_bound_3 i) : ℂ) +
      ((T m : ℝ) : ℂ) * ((dual_basis_structure_galois_valuation_descent.emb m x).1 (dual_basis_structure_galois_valuation_descent.eg (h_k_bound_3 i)) + v i)
    rw [hF.h_gal_lift_eq_2, ratio_le_sum_cross.2.2 i]
  · intro l
    rw [vanishing_ideal_mem_iff_analytic_polynomial_strata]
    have ht : Tendsto Θ (𝓝 0) (𝓝 (dual_basis_structure_galois_valuation_descent.emb m x)) := by
      rw [← h_cast_nonneg_4]
      exact hΘ.continuousAt.tendsto
    filter_upwards [h_eventually_dual, coeff_complex_height_bound, ht.eventually h_range_encard] with v ratio_le_sum_cross hz hA
    have hR := hM.R_zero_iff m _ _ (hA ratio_le_sum_cross.1 ratio_le_sum_cross.2.1) l
    rw [hz] at hR
    exact hR
  · intro F h_measurable_2
    have h0 : MvPolynomial.eval (dual_basis_structure_galois_valuation_descent.choose_gal_lift m (Θ 0)) F = 0 := (vanishing_ideal_mem_iff_analytic_polynomial_strata.1 h_measurable_2).self_of_nhds
    rw [h_cast_nonneg_4, hF.gal_lift_eq_embedding m x hx] at h0
    exact h0

end frame

theorem no_analytic_curve_contradiction_holds : no_encoding_contradiction := by
  intro h_implication_3 M T S g Λ Pm dual_basis_structure_galois_valuation_descent k h_k_bound_3 hT h_extra_66 hF hLc S' hS' h_growth_conditions_2 h_poly_comb_prop
  set eisenstein_lambert_series := Finset.univ.image h_k_bound_3 with j_squared_eq_neg_one
  have h_eventually_vars : ∀ᶠ m in graded_data_structure, ∀ j : M.ι, j ∉ eisenstein_lambert_series → ((Pm j m).vars ⊆ insert j eisenstein_lambert_series ∧
      ∀ x ∈ S m, MvPolynomial.eval (int_to_complex_embedding_multivariate_system_framework (g m x)) (remove_variable_part j (Pm j m)) ≠ 0) := by
    refine Filter.eventually_all.2 fun j => ?_
    by_cases hj : j ∈ eisenstein_lambert_series
    · exact Filter.Eventually.of_forall fun _ h => absurd hj h
    · exact (hLc j hj).mono fun m hm _ => hm
  obtain ⟨η, -, hcard⟩ := h_growth_conditions_2
  obtain ⟨m, h1, h2, h3, h4, h5, reduction_coordinate_height_dichotomy⟩ := ((h_implication_3 M T S g Λ Pm dual_basis_structure_galois_valuation_descent hF).and (h_extra_66.and (h_eventually_vars.and
    (h_poly_comb_prop.and (hcard.and (local_uniqueness_on_constraints hF)))))).exists
  have hpos : 0 < ((S' m).card : ℝ) :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith [hT.2 m]) η) h5
  obtain ⟨x', hx'⟩ := Finset.card_pos.1 (by exact_mod_cast hpos)
  have x_prime_in_s_or_one := hS' m hx'
  unfold embedding_data_multivariate_system_framework.pushforward_3 at x_prime_in_s_or_one
  obtain ⟨x, hx, hxe⟩ := Finset.mem_image.1 x_prime_in_s_or_one
  obtain ⟨y, hyA, hy0, h_directed, h_eventually_dual_zero⟩ := h4 x' hx'
  subst hxe
  have hyc : ContinuousAt y 0 := hyA.continuousAt
  set c := dual_basis_structure_galois_valuation_descent.choose_gal_lift m (dual_basis_structure_galois_valuation_descent.emb m x) with hc
  have hcx : c = int_to_complex_embedding_multivariate_system_framework (g m x) := by rw [hc, hF.gal_lift_eq_embedding m x hx]
  have h_gal_lift_eq : ∀ᶠ u in 𝓝 (0 : ℂ), ∀ e ∈ eisenstein_lambert_series, dual_basis_structure_galois_valuation_descent.choose_gal_lift m (y u) e = c e := by
    filter_upwards [h_eventually_dual_zero] with u hu
    intro e he
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 he
    rw [hc, hF.h_gal_lift_eq_2, hF.h_gal_lift_eq_2]
    have := congrFun hu.2.2 i
    simp only [Function.comp] at this
    rw [this]
  have h_p_divides : ∀ e : M.ι, ∀ᶠ u in 𝓝 (0 : ℂ), dual_basis_structure_galois_valuation_descent.choose_gal_lift m (y u) e = c e := by
    intro e
    by_cases he : e ∈ eisenstein_lambert_series
    · exact h_gal_lift_eq.mono fun u hu => hu e he
    · obtain ⟨vars_subset_s, hlc⟩ := h3 e he
      have h_lc_apply := hlc x hx
      set Q : Polynomial ℂ := MvPolynomial.aeval (fun e' => if e' = e then (Polynomial.X : Polynomial ℂ)
        else Polynomial.C (c e')) (Pm e m) with q_zero_eq
      have hQ : Q ≠ 0 := by
        intro h0
        apply h_lc_apply
        rw [← hcx, ← aeval_coeff_eq_eval_derivative, ← q_zero_eq, h0, Polynomial.coeff_zero]
      have hφc : ContinuousAt (fun u => dual_basis_structure_galois_valuation_descent.choose_gal_lift m (y u) e) 0 := by
        have : (fun u => dual_basis_structure_galois_valuation_descent.choose_gal_lift m (y u) e) =
            fun u => (dual_basis_structure_galois_valuation_descent.g_at_base m e : ℂ) + ((T m : ℝ) : ℂ) * (y u).1 (dual_basis_structure_galois_valuation_descent.eg e) :=
          funext fun u => hF.h_gal_lift_eq_2 m _ e
        rw [this]
        exact continuousAt_const.add (continuousAt_const.mul
          ((continuous_apply _).continuousAt.comp (continuous_fst.continuousAt.comp hyc)))
      have bounded_integral_power_and_root : ∀ᶠ u in 𝓝 (0 : ℂ), dual_basis_structure_galois_valuation_descent.choose_gal_lift m (y u) e ∈ {a : ℂ | Q.IsRoot a} := by
        filter_upwards [h_eventually_dual_zero, h_gal_lift_eq] with u hu left_kernel_of_one_minus_eps
        obtain ⟨i0, kernel_preservation_bounded_height_polynomials_and_eigenform_exi⟩ := hF.eval_polarization e
        have h0 : MvPolynomial.eval (dual_basis_structure_galois_valuation_descent.choose_gal_lift m (y u)) (Pm e m) = 0 := by
          rw [← kernel_preservation_bounded_height_polynomials_and_eigenform_exi]
          exact hu.1 i0
        show Polynomial.eval _ Q = 0
        rw [← Polynomial.coe_aeval_eq_eval, q_zero_eq, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
        rw [← h0, ← MvPolynomial.coe_aeval_eq_eval]
        apply eval_congr_of_vars_agree
        intro i hi
        rcases Finset.mem_insert.1 (vars_subset_s hi) with h | h
        · subst h
          simp
        · by_cases h_level_bound_3 : i = e
          · subst h_level_bound_3
            simp
          · simp only [if_neg h_level_bound_3, Polynomial.coe_aeval_eq_eval, Polynomial.eval_C]
            exact (left_kernel_of_one_minus_eps i h).symm
      have := continuousAt_finite_range_locally_constant hφc (Polynomial.finite_setOfPred_isRoot hQ) bounded_integral_power_and_root
      refine this.mono fun u hu => ?_
      rw [hu, hy0]
  have alg_elem_in_bot_over_alg_closed : ∀ᶠ u in 𝓝 (0 : ℂ), dual_basis_structure_galois_valuation_descent.choose_gal_lift m (y u) = dual_basis_structure_galois_valuation_descent.choose_gal_lift m (dual_basis_structure_galois_valuation_descent.emb m x) := by
    filter_upwards [Filter.eventually_all.2 h_p_divides] with u hu
    funext e
    exact hu e
  apply (h2 x hx).2
  refine h1 x hx (h2 x hx).1 y hyA hy0 ?_ ?_ ?_
  · exact h_eventually_dual_zero.mono fun u hu => ⟨hu.1, hu.2.1⟩
  · intro hz
    have h_eval_pair := reduction_coordinate_height_dichotomy x hx y hyc hy0 ((h_eventually_dual_zero.and (alg_elem_in_bot_over_alg_closed.and hz)).mono fun u hu =>
      ⟨hu.1.1, hu.1.2.1, hu.2.1, by rw [hu.2.2, hF.zeta_emb_eq m x hx]⟩)
    apply h_directed
    rw [Filter.EventuallyEq.deriv_eq (f := fun _ => dual_basis_structure_galois_valuation_descent.emb m x) h_eval_pair]
    exact deriv_const _ _
  · intro e e'
    refine ⟨MvPolynomial.X 0 - MvPolynomial.C (c e), ?_, alg_elem_in_bot_over_alg_closed.mono fun u hu => by simp [hu, hc]⟩
    intro h0
    have h1 := congrArg (MvPolynomial.eval (fun _ => c e + 1)) h0
    simp at h1

theorem proves_main_prop : main_prop_definition_encoding_and_diophantine_reduction := by
  intro finite_cover_decomp M T S g k eisenstein_lambert_series hT h_extra_66 h_growth_conditions_2 h_intro_62 hcard
  classical
  obtain ⟨δ, hδ, hrel⟩ := h_intro_62
  let proportional_homogeneous_family : M.ι → ℕ → MvPolynomial M.ι ℂ → Prop := fun j m G =>
    G ≠ 0 ∧ G.vars ⊆ insert j eisenstein_lambert_series ∧ G.totalDegree ≤ δ ∧
      ∀ x ∈ S m, MvPolynomial.eval (int_to_complex_embedding_multivariate_system_framework (g m x)) G = 0
  let type_g : M.ι → ℕ → MvPolynomial M.ι ℂ := fun j m =>
    if h : j ∉ eisenstein_lambert_series ∧ ∃ G, proportional_homogeneous_family j m G then h.2.choose else 0
  have measurable_g : ∀ j, j ∉ eisenstein_lambert_series → ∀ᶠ m in graded_data_structure, proportional_homogeneous_family j m (type_g j m) := by
    intro j hj
    have left_kernel_of_one_minus_eps : bounded_degree_vanishing_gluing_data_and_stability δ S g (insert j eisenstein_lambert_series) := hrel _ (by rw [Finset.card_insert_of_notMem hj, hcard])
    refine left_kernel_of_one_minus_eps.mono fun m hm => ?_
    have hh : j ∉ eisenstein_lambert_series ∧ ∃ G, proportional_homogeneous_family j m G := ⟨hj, hm⟩
    simp only [type_g, dif_pos hh]
    exact hh.2.choose_spec
  have total_coeff_degree : ∀ e m, (type_g e m).totalDegree ≤ δ := by
    intro e m
    by_cases hh : e ∉ eisenstein_lambert_series ∧ ∃ G, proportional_homogeneous_family e m G
    · simp only [type_g, dif_pos hh]
      exact hh.2.choose_spec.2.2.1
    · simp only [type_g, dif_neg hh, MvPolynomial.totalDegree_zero]
      exact Nat.zero_le _
  let F : Option M.ι → finite_set_sequence (X M.K 0) := fun o m =>
    match o with
    | none => (S m).filter fun x => ∀ j, j ∉ eisenstein_lambert_series →
        MvPolynomial.eval (int_to_complex_embedding_multivariate_system_framework (g m x)) (remove_variable_part j (type_g j m)) ≠ 0
    | some j => (S m).filter fun x => j ∉ eisenstein_lambert_series ∧
        MvPolynomial.eval (int_to_complex_embedding_multivariate_system_framework (g m x)) (remove_variable_part j (type_g j m)) = 0
  have hcov : ∀ᶠ m in graded_data_structure, ∀ x ∈ S m, ∃ o, x ∈ F o m := by
    refine Filter.Eventually.of_forall fun m x hx => ?_
    by_cases h : ∀ j, j ∉ eisenstein_lambert_series → MvPolynomial.eval (int_to_complex_embedding_multivariate_system_framework (g m x)) (remove_variable_part j (type_g j m)) ≠ 0
    · exact ⟨none, Finset.mem_filter.2 ⟨hx, h⟩⟩
    · push Not at h
      obtain ⟨j, hj, h0⟩ := h
      exact ⟨some j, Finset.mem_filter.2 ⟨hx, hj, h0⟩⟩
  obtain ⟨o, S', hsub, h_cover_bound_2, hF⟩ := finite_cover_decomp (X M.K 0) T hT.1 S (Option M.ι) F h_growth_conditions_2 hcov
  refine ⟨S', hsub, h_cover_bound_2, ?_⟩
  cases o with
  | none =>
    right
    refine ⟨type_g, δ, hδ, total_coeff_degree, ?_, ?_⟩
    · intro e
      by_cases he : e ∈ eisenstein_lambert_series
      · refine Filter.Eventually.of_forall fun m x _ => ?_
        have hh : ¬ (e ∉ eisenstein_lambert_series ∧ ∃ G, proportional_homogeneous_family e m G) := fun h => h.1 he
        simp only [type_g, dif_neg hh, map_zero]
      · exact (measurable_g e he).mono fun m hm x hx => hm.2.2.2 x (hsub m hx)
    · intro j hj
      refine (measurable_g j hj).mono fun m hm => ⟨hm.2.1, fun x hx => ?_⟩
      exact (Finset.mem_filter.1 (hF m hx)).2 j hj
  | some j =>
    left
    by_cases hj : j ∈ eisenstein_lambert_series
    · exfalso
      have h_empty_finset : S' = fun _ => (∅ : Finset (X M.K 0)) := by
        funext m
        refine Finset.eq_empty_of_forall_notMem fun x hx => ?_
        exact (Finset.mem_filter.1 (hF m hx)).2.1 hj
      rw [h_empty_finset] at h_cover_bound_2
      exact not_holds_empty_finset T hT.1 h_cover_bound_2
    · refine ⟨δ, (measurable_g j hj).mono fun m hm => ?_⟩
      refine ⟨remove_variable_part j (type_g j m), decompose_j_nonzero j hm.1, ?_, (derivative_total_degree_le j _).trans hm.2.2.1,
        fun x hx => (Finset.mem_filter.1 (hF m hx)).2.2⟩
      intro i hi
      have hi' := derivative_vars_subset j _ hi
      rw [Finset.mem_erase] at hi'
      rcases Finset.mem_insert.1 (hm.2.1 hi'.2) with h | h
      · exact absurd h hi'.1
      · exact h

theorem pullback_descent_with_analytic_section_proved : encoding_reduction_step := by
  intro hC h_implication_3 finite_cover_decomp M T S g Λ Pm dual_basis_structure_galois_valuation_descent k h_k_bound_3 δ hM hk hinj hT h_extra_66 hF hLc hδ total_coeff_degree S' hS' h_growth_conditions_2 h_poly_comb_prop
  classical
  set eisenstein_lambert_series := Finset.univ.image h_k_bound_3 with j_squared_eq_neg_one
  have h_eventually_vars : ∀ᶠ m in graded_data_structure, ∀ j : M.ι, j ∉ eisenstein_lambert_series → ((Pm j m).vars ⊆ insert j eisenstein_lambert_series ∧
      ∀ x ∈ S m, MvPolynomial.eval (int_to_complex_embedding_multivariate_system_framework (g m x)) (remove_variable_part j (Pm j m)) ≠ 0) := by
    refine Filter.eventually_all.2 fun j => ?_
    by_cases hj : j ∈ eisenstein_lambert_series
    · exact Filter.Eventually.of_forall fun _ h => absurd hj h
    · exact (hLc j hj).mono fun m hm _ => hm
  obtain ⟨C0, hz⟩ := hF.laurent_exists
  have hz' : ∀ᶠ m in graded_data_structure, ∃ (obtain_laurent : Fin M.K → ℂ) (power_series_to_laurent : X dual_basis_structure_galois_valuation_descent.prime_ideal_with_homogeneous_conditions dual_basis_structure_galois_valuation_descent.ℓ →ₗ[ℂ] (Fin M.K → ℂ)),
      ∀ x, dual_basis_structure_galois_valuation_descent.zeta m x = obtain_laurent + power_series_to_laurent x :=
    hz.mono fun m hm => by
      obtain ⟨obtain_laurent, power_series_to_laurent, h1, -⟩ := hm
      exact ⟨obtain_laurent, power_series_to_laurent, h1⟩
  let dual_map_x : ℕ → X dual_basis_structure_galois_valuation_descent.prime_ideal_with_homogeneous_conditions dual_basis_structure_galois_valuation_descent.ℓ → (Fin k → ℂ) → X dual_basis_structure_galois_valuation_descent.prime_ideal_with_homogeneous_conditions dual_basis_structure_galois_valuation_descent.ℓ := fun m x' =>
    if h : ideal_geometry_conjectures.GL.analytic_section_with_additive_coordinates dual_basis_structure_galois_valuation_descent.f dual_basis_structure_galois_valuation_descent.h (dual_basis_structure_galois_valuation_descent.eg ∘ h_k_bound_3) m x' then h.choose else fun _ => x'
  let pc : ℕ → X dual_basis_structure_galois_valuation_descent.prime_ideal_with_homogeneous_conditions dual_basis_structure_galois_valuation_descent.ℓ → Ideal (MvPolynomial M.ι ℂ) := fun m x' =>
    vanishing_ideal_analytic_polynomial_strata (fun v => dual_basis_structure_galois_valuation_descent.choose_gal_lift m (dual_map_x m x' v)) 0
  have h_subseq : subset_sequence (dual_basis_structure_galois_valuation_descent.pull S S') S := fun m x hx => (Finset.mem_filter.1 hx).1
  have existence_special_eigenvector : ∀ᶠ m in graded_data_structure, ∀ x ∈ dual_basis_structure_galois_valuation_descent.pull S S' m,
      (pc m (dual_basis_structure_galois_valuation_descent.emb m x)).IsPrime ∧ (∀ e, Pm e m ∈ pc m (dual_basis_structure_galois_valuation_descent.emb m x)) ∧
      (∀ F : MvPolynomial M.ι ℂ, F.vars ⊆ eisenstein_lambert_series → F ∈ pc m (dual_basis_structure_galois_valuation_descent.emb m x) → F = 0) ∧
      (∀ l, M.R l m x.1 ∈ pc m (dual_basis_structure_galois_valuation_descent.emb m x)) ∧
      (∀ F ∈ pc m (dual_basis_structure_galois_valuation_descent.emb m x), MvPolynomial.eval (int_to_complex_embedding_multivariate_system_framework (g m x)) F = 0) := by
    filter_upwards [h_implication_3 M T S g Λ Pm dual_basis_structure_galois_valuation_descent hF, h_extra_66, h_eventually_vars, h_poly_comb_prop, hF.encode, hz'] with m h1 h2 h3 h4 h5 reduction_coordinate_height_dichotomy
    intro x hx
    obtain ⟨hxS, analytic_linear_factor_bound⟩ := Finset.mem_filter.1 hx
    have valuation_integrality_spectral_2 : ideal_geometry_conjectures.GL.analytic_section_with_additive_coordinates dual_basis_structure_galois_valuation_descent.f dual_basis_structure_galois_valuation_descent.h (dual_basis_structure_galois_valuation_descent.eg ∘ h_k_bound_3) m (dual_basis_structure_galois_valuation_descent.emb m x) := h4 _ analytic_linear_factor_bound
    have hΘ : dual_map_x m (dual_basis_structure_galois_valuation_descent.emb m x) = valuation_integrality_spectral_2.choose := by simp only [dual_map_x, dif_pos valuation_integrality_spectral_2]
    have hs := valuation_integrality_spectral_2.choose_spec
    rw [← hΘ] at hs
    obtain ⟨hA, h_poly_coeff_nonneg, h_remainder_19⟩ := hs
    have dual_pair_vanish : ∀ᶠ v in 𝓝 (0 : Fin k → ℂ), (∀ i, dual_basis_structure_galois_valuation_descent.f i m (dual_map_x m (dual_basis_structure_galois_valuation_descent.emb m x) v) = 0) ∧
        dual_basis_structure_galois_valuation_descent.h m (dual_map_x m (dual_basis_structure_galois_valuation_descent.emb m x) v) = dual_basis_structure_galois_valuation_descent.h m (dual_basis_structure_galois_valuation_descent.emb m x) ∧
        ∀ i, (dual_map_x m (dual_basis_structure_galois_valuation_descent.emb m x) v).1 (dual_basis_structure_galois_valuation_descent.eg (h_k_bound_3 i)) = (dual_basis_structure_galois_valuation_descent.emb m x).1 (dual_basis_structure_galois_valuation_descent.eg (h_k_bound_3 i)) + v i :=
      h_remainder_19.mono fun v ratio_le_sum_cross => ⟨ratio_le_sum_cross.1, ratio_le_sum_cross.2.1, fun i => by
        have := congrFun ratio_le_sum_cross.2.2 i
        simpa using this⟩
    have h_vars_subset_3 : ∀ j, j ∉ eisenstein_lambert_series → (Pm j m).vars ⊆ insert j eisenstein_lambert_series ∧
        MvPolynomial.eval (int_to_complex_embedding_multivariate_system_framework (g m x)) (remove_variable_part j (Pm j m)) ≠ 0 :=
      fun j hj => ⟨(h3 j hj).1, (h3 j hj).2 x hxS⟩
    have coeff_complex_height_bound := zeta_constancy_under_negation hF m x hxS k h_k_bound_3 hinj (dual_map_x m (dual_basis_structure_galois_valuation_descent.emb m x)) hA h_poly_coeff_nonneg dual_pair_vanish h_vars_subset_3 reduction_coordinate_height_dichotomy
      (h1 x hxS (h2 x hxS).1) (h2 x hxS).2
    have hx' : dual_basis_structure_galois_valuation_descent.emb m x ∈ dual_basis_structure_galois_valuation_descent.pushforward_3 S m := Finset.mem_image_of_mem _ hxS
    have hTm : T m ≠ 0 := (by linarith [hT.2 m] : (0 : ℝ) < T m).ne'
    exact prime_ideal_membership_properties hM hF m x hxS k h_k_bound_3 hinj hTm (dual_map_x m (dual_basis_structure_galois_valuation_descent.emb m x)) hA h_poly_coeff_nonneg dual_pair_vanish coeff_complex_height_bound
      (h5 _ hx')
  have hne' : ∀ᶠ m in graded_data_structure, (S' m).Nonempty := by
    obtain ⟨η, -, hc⟩ := h_growth_conditions_2
    filter_upwards [hc] with m hm
    have hpos : 0 < ((S' m).card : ℝ) :=
      lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith [hT.2 m]) η) hm
    exact Finset.card_pos.1 (by exact_mod_cast hpos)
  let Ps : ℕ → Finset (Ideal (MvPolynomial M.ι ℂ)) := fun m =>
    (dual_basis_structure_galois_valuation_descent.pull S S' m).image fun x => pc m (dual_basis_structure_galois_valuation_descent.emb m x)
  have hcard : ∀ᶠ m in graded_data_structure, (Ps m).card ≤ δ ^ (Fintype.card M.ι) := by
    filter_upwards [existence_special_eigenvector, h_eventually_vars, hne'] with m hm hlc hnm
    obtain ⟨x', hx'⟩ := hnm
    have x_prime_in_s_or_one := hS' m hx'
    unfold embedding_data_multivariate_system_framework.pushforward_3 at x_prime_in_s_or_one
    obtain ⟨x0, mem_image_witness, -⟩ := Finset.mem_image.1 x_prime_in_s_or_one
    refine prime_ideal_cardinality_bound_analytic_polynomial_strata hC eisenstein_lambert_series δ hδ (fun j => Pm j m) ?_ (Ps m) ?_
    · intro j hj
      refine ⟨?_, (hlc j hj).1, total_coeff_degree j m⟩
      intro h0
      have k_nonneg_2 : Pm j m = 0 := h0
      apply (hlc j hj).2 x0 mem_image_witness
      rw [k_nonneg_2]
      simp [remove_variable_part]
    · intro P hP
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hP
      obtain ⟨hp1, hp2, hp3, -, -⟩ := hm x hx
      exact ⟨hp1, fun j _ => hp2 j, fun F h_f h_measurable_2 => hp3 F h_f h_measurable_2⟩
  set K := δ ^ (Fintype.card M.ι) with hK
  let col : ℕ → X M.K 0 → ℕ := fun m x => min ((Ps m).toList.idxOf (pc m (dual_basis_structure_galois_valuation_descent.emb m x))) K
  let simultaneous_diagonalization_data : Fin (K + 1) → finite_set_sequence (X M.K 0) := fun i m =>
    (dual_basis_structure_galois_valuation_descent.pull S S' m).filter fun x => col m x = i.val
  have hcov : ∀ᶠ m in graded_data_structure, ∀ x ∈ dual_basis_structure_galois_valuation_descent.pull S S' m, ∃ i, x ∈ simultaneous_diagonalization_data i m :=
    Filter.Eventually.of_forall fun m x hx =>
      ⟨⟨col m x, Nat.lt_succ_of_le (min_le_right _ _)⟩, Finset.mem_filter.2 ⟨hx, rfl⟩⟩
  have h_growth_conditions : growth_param_conditions T (dual_basis_structure_galois_valuation_descent.pull S S') := by
    obtain ⟨η, hη, hc⟩ := h_growth_conditions_2
    refine ⟨η, hη, hc.mono fun m hm => le_trans hm ?_⟩
    have hsub : S' m ⊆ (dual_basis_structure_galois_valuation_descent.pull S S' m).image (dual_basis_structure_galois_valuation_descent.emb m) := by
      intro x' hx'
      have x_prime_in_s_or_one := hS' m hx'
      unfold embedding_data_multivariate_system_framework.pushforward_3 at x_prime_in_s_or_one
      obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.1 x_prime_in_s_or_one
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hxS, hx'⟩)
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_image_le
  obtain ⟨i, S'', hsub, h_index_bound_6, hFi⟩ :=
    finite_cover_decomp (X M.K 0) T hT.1 (dual_basis_structure_galois_valuation_descent.pull S S') (Fin (K + 1)) simultaneous_diagonalization_data h_growth_conditions hcov
  have h_eventually_nonempty : ∀ᶠ m in graded_data_structure, (S'' m).Nonempty := by
    obtain ⟨η, -, hc⟩ := h_index_bound_6
    filter_upwards [hc] with m hm
    have hpos : 0 < ((S'' m).card : ℝ) :=
      lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith [hT.2 m]) η) hm
    exact Finset.card_pos.1 (by exact_mod_cast hpos)
  let p0 : ℕ → X M.K 0 := fun m => if h : (S'' m).Nonempty then h.choose else 0
  refine ⟨S'', fun m _ => g m (p0 m), hsub, h_index_bound_6, ?_, ?_⟩
  · filter_upwards [existence_special_eigenvector, h_extra_66, hcard, h_eventually_nonempty] with m hm hR hc hn
    intro x hx
    have hp0 : p0 m ∈ S'' m := by
      simp only [p0, dif_pos hn]
      exact hn.choose_spec
    have hxP := hsub m hx
    have p0_in_filtered_set := hsub m hp0
    have hxS := h_subseq m hxP
    have h_applied_5 := h_subseq m p0_in_filtered_set
    have h_deriv_on_ratfunc : pc m (dual_basis_structure_galois_valuation_descent.emb m x) ∈ (Ps m).toList :=
      Finset.mem_toList.2 (Finset.mem_image_of_mem _ hxP)
    have hm0 : pc m (dual_basis_structure_galois_valuation_descent.emb m (p0 m)) ∈ (Ps m).toList :=
      Finset.mem_toList.2 (Finset.mem_image_of_mem _ p0_in_filtered_set)
    have hlt : ∀ P ∈ (Ps m).toList, (Ps m).toList.idxOf P ≤ K := fun P hP =>
      (List.idxOf_lt_length_of_mem hP).le.trans (by rw [Finset.length_toList]; exact hc)
    have c1 := (Finset.mem_filter.1 (hFi m hx)).2
    have c2 := (Finset.mem_filter.1 (hFi m hp0)).2
    simp only [col, min_eq_left (hlt _ h_deriv_on_ratfunc), min_eq_left (hlt _ hm0)] at c1 c2
    have h_c_prime_4 : pc m (dual_basis_structure_galois_valuation_descent.emb m x) = pc m (dual_basis_structure_galois_valuation_descent.emb m (p0 m)) :=
      (List.idxOf_inj h_deriv_on_ratfunc).1 (c1.trans c2.symm)
    obtain ⟨h_result_12, -⟩ := hR _ h_applied_5
    obtain ⟨h_rx_pair, hr_result_2⟩ := hR x hxS
    refine ⟨?_, hr_result_2⟩
    refine hM.swap m (g m x) (g m (p0 m)) x.1 (p0 m).1 h_rx_pair h_result_12 fun l => ?_
    have hmem := (hm x hxP).2.2.2.1 l
    rw [h_c_prime_4] at hmem
    exact (hm _ p0_in_filtered_set).2.2.2.2 _ hmem
  · filter_upwards [h_eventually_nonempty] with m hn
    exact ⟨g m (p0 m), fun x _ => rfl⟩

theorem diophantine_approximation_pullback {M : cone_data_transcendence_cone_existence} {T : ℕ → ℝ} {S : ultrafilter_limit_homomorphism M.K 0} {g : gl_poly_matrix M}
    {Λ : Submodule ℚ (Fin M.K → ℚ)} {Pm : M.ι → ℕ → MvPolynomial M.ι ℂ} {dual_basis_structure_galois_valuation_descent : embedding_data_multivariate_system_framework M}
    (hT : ideal_geometry_conjectures.GL.spectral_decomposition_core T) (hF : encoding_data dual_basis_structure_galois_valuation_descent T S g Λ Pm) (S' : ultrafilter_limit_homomorphism dual_basis_structure_galois_valuation_descent.prime_ideal_with_homogeneous_conditions dual_basis_structure_galois_valuation_descent.ℓ)
    (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : ∀ C : ℝ, ∀ᶠ m in graded_data_structure, ∃ t0 : Fin dual_basis_structure_galois_valuation_descent.prime_ideal_with_homogeneous_conditions → ℂ, ∀ x ∈ S' m, ‖x.1 - t0‖ ≤ T m ^ (-C)) :
    eventually_constant_family (dual_basis_structure_galois_valuation_descent.pull S S') g := by
  filter_upwards [nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat 2, hT.1.eventually_ge_atTop 3] with m hm h3
  obtain ⟨t0, height_of_finite_family_nonneg⟩ := hm
  have h_cd_positive : 0 < T m := by linarith
  have key : ∀ x ∈ dual_basis_structure_galois_valuation_descent.pull S S' m, ∀ x' ∈ dual_basis_structure_galois_valuation_descent.pull S S' m, g m x = g m x' := by
    intro x hx x' hx'
    obtain ⟨h1, h2⟩ := pull_membership_iff_analytic_linear_factor_bounds.mp hx
    obtain ⟨h_coeff_eq_13, h2'⟩ := pull_membership_iff_analytic_linear_factor_bounds.mp hx'
    funext e
    have e1 := g_component_formula hF h1 e
    have e2 := g_component_formula hF h_coeff_eq_13 e
    have box_power := (norm_le_pi_norm _ (dual_basis_structure_galois_valuation_descent.eg e)).trans (height_of_finite_family_nonneg _ h2)
    have box_scalar_multiple := (norm_le_pi_norm _ (dual_basis_structure_galois_valuation_descent.eg e)).trans (height_of_finite_family_nonneg _ h2')
    have phi_preserves_sum_condition : (((g m x e - g m x' e : ℤ)) : ℂ) = ((T m : ℝ) : ℂ) *
        (((dual_basis_structure_galois_valuation_descent.emb m x).1 - t0) (dual_basis_structure_galois_valuation_descent.eg e) - ((dual_basis_structure_galois_valuation_descent.emb m x').1 - t0) (dual_basis_structure_galois_valuation_descent.eg e)) := by
      simp only [int_to_complex_embedding_multivariate_system_framework] at e1 e2
      simp only [Pi.sub_apply]
      push_cast
      linear_combination e1 - e2
    have bounded_rational_projection_from_linear_map : T m ^ (-(2 : ℝ)) = (T m * T m)⁻¹ := by
      rw [Real.rpow_neg h_cd_positive.le, Real.rpow_two, sq]
    have card_le_two_pow_threshold : ‖(((g m x e - g m x' e : ℤ)) : ℂ)‖ < 1 := by
      rw [phi_preserves_sum_condition, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h_cd_positive]
      have := (norm_sub_le _ _).trans (add_le_add box_power box_scalar_multiple)
      rw [bounded_rational_projection_from_linear_map] at this
      calc T m * _ ≤ T m * ((T m * T m)⁻¹ + (T m * T m)⁻¹) := mul_le_mul_of_nonneg_left this h_cd_positive.le
        _ = 2 / T m := by field_simp; ring
        _ < 1 := by rw [div_lt_one h_cd_positive]; linarith
    rw [Complex.norm_intCast] at card_le_two_pow_threshold
    have complex_expression_le_bound : |g m x e - g m x' e| < 1 := by exact_mod_cast card_le_two_pow_threshold
    have := Int.abs_lt_one_iff.mp complex_expression_le_bound
    omega
  by_cases hn : (dual_basis_structure_galois_valuation_descent.pull S S' m).Nonempty
  · obtain ⟨x0, hx0⟩ := hn
    exact ⟨g m x0, fun x hx => key x hx x0 hx0⟩
  · exact ⟨0, fun x hx => absurd ⟨x, hx⟩ hn⟩

def no_good_approximation_encoding_and_diophantine_reduction (M : cone_data_transcendence_cone_existence) (T : ℕ → ℝ) : Prop :=
  ∀ (S : ultrafilter_limit_homomorphism M.K 0) (g : gl_poly_matrix M), diophantine_sieve_existence M S g → growth_param_conditions T S → eventually_constant_family S g → False

theorem quadratic_integral_bound (M : cone_data_transcendence_cone_existence) (T : ℕ → ℝ) (hM : well_posed_system M) (fr : reduction_exists M T) (kill : no_good_approximation_encoding_and_diophantine_reduction M T)
    (S : ultrafilter_limit_homomorphism M.K 0) (g : gl_poly_matrix M) (eisenstein_lambert_series : Finset M.ι) (hT : ideal_geometry_conjectures.GL.spectral_decomposition_core T) (hR : diophantine_sieve_existence M S g)
    (hB : growth_param_conditions T S) (hK : vanishing_on_large_subsets S g eisenstein_lambert_series.card) :
    ∃ S' : ultrafilter_limit_homomorphism M.K 0, subset_sequence S' S ∧ growth_param_conditions T S' ∧ some_degree_vanishing S' g eisenstein_lambert_series := by
  classical
  have pf := ideal_geometry_conjectures.F.analytic_extension_and_refinement_transfer.finite_cover_decomposition_property_holds
  obtain ⟨S1, hs1, hB1, hc1⟩ := proves_main_prop pf M T S g eisenstein_lambert_series.card eisenstein_lambert_series hT hR hB hK rfl
  have hR1 : diophantine_sieve_existence M S1 g := holds_respects_refinement hR hs1
  rcases hc1 with hrel | ⟨Pm, δ, hδ, total_coeff_degree, h_homogeneous_in_set, hlc⟩
  · exact ⟨S1, hs1, hB1, hrel⟩
  obtain ⟨root_counting_bound, h_matroid_closure, integrality_adjoint_kernel, h_matroid_closure_2⟩ := ideal_geometry_conjectures.GL.gl_separation_existence.local_stability_under_furstenberg_existence M.K T S1 hB1
  have r_ge_four : diophantine_sieve_existence M root_counting_bound g := holds_respects_refinement hR1 h_matroid_closure
  obtain ⟨finite_orbit_finiteness, dual_basis_structure_galois_valuation_descent, h_dual_pair_2, h_dual_bound, hF⟩ := fr root_counting_bound g hT r_ge_four integrality_adjoint_kernel h_matroid_closure_2 Pm δ total_coeff_degree
    (fun e => holds_respects_refinement (h_homogeneous_in_set e) h_matroid_closure)
  have valuation_compat_state_2 : diophantine_sieve_existence M finite_orbit_finiteness g := holds_respects_refinement r_ge_four h_dual_pair_2
  have subset_seq_transitive : subset_sequence finite_orbit_finiteness S1 := relation_transitive_subset_sequence_equivalence_properties h_dual_pair_2 h_matroid_closure
  have h_subset_seq : subset_sequence finite_orbit_finiteness S := relation_transitive_subset_sequence_equivalence_properties subset_seq_transitive hs1
  let h_k_bound_3 : Fin eisenstein_lambert_series.card → M.ι := fun i => ((eisenstein_lambert_series.equivFin.symm i : eisenstein_lambert_series) : M.ι)
  have hJi : Function.Injective h_k_bound_3 := Subtype.val_injective.comp eisenstein_lambert_series.equivFin.symm.injective
  have h_image_eq_series : Finset.univ.image h_k_bound_3 = eisenstein_lambert_series := by
    ext e
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      exact (eisenstein_lambert_series.equivFin.symm i).2
    · intro he
      exact ⟨eisenstein_lambert_series.equivFin ⟨e, he⟩, by simp [h_k_bound_3]⟩
  have h_nonvanishing_15 : nonvanishing_after_removal finite_orbit_finiteness g Pm (Finset.univ.image h_k_bound_3) := by
    rw [h_image_eq_series]
    exact relation_preserved_under_substructure hlc subset_seq_transitive
  obtain ⟨hb_ne_zero, hInt, pullback_pos_def_instance⟩ := reduction_preserves_structure_result M T finite_orbit_finiteness g (ideal_geometry_conjectures.GL.Loc T root_counting_bound) Pm dual_basis_structure_galois_valuation_descent hT hF
  obtain ⟨S', hs', hB', hex⟩ := ideal_geometry_conjectures.transcendental_integrability.main_dichotomy_holds dual_basis_structure_galois_valuation_descent.prime_ideal_with_homogeneous_conditions dual_basis_structure_galois_valuation_descent.ℓ dual_basis_structure_galois_valuation_descent.nonarchimedean_valuation_sum_bound dual_basis_structure_galois_valuation_descent.embedding_dim eisenstein_lambert_series.card T hT.1
    (dual_basis_structure_galois_valuation_descent.pushforward_3 finite_orbit_finiteness) (hb_ne_zero h_dual_bound)
    hF.base dual_basis_structure_galois_valuation_descent.f hF.analytic_factorization_3 hF.is_pull_family_cond dual_basis_structure_galois_valuation_descent.h hF.w_bound_2 (dual_basis_structure_galois_valuation_descent.eg ∘ h_k_bound_3) (hF.eg_injective.comp hJi)
    (hInt eisenstein_lambert_series.card h_k_bound_3)
  obtain ⟨hps, h_not_in_ball⟩ := pullback_pos_def_instance S' hs' hB'
  have hpS : subset_sequence (dual_basis_structure_galois_valuation_descent.pull finite_orbit_finiteness S') S := relation_transitive_subset_sequence_equivalence_properties hps h_subset_seq
  rcases hex with hw | ⟨from_membership, hrel⟩ | ⟨-, -, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat⟩ | h4 | ⟨from_membership, h5⟩
  · obtain ⟨v, v_none_eq_x, ratio_le_sum_cross⟩ := locality_transfer_result M T finite_orbit_finiteness g (ideal_geometry_conjectures.GL.Loc T root_counting_bound) Pm dual_basis_structure_galois_valuation_descent hT hF S' hs' hw
    rw [h_matroid_closure_2 _ (relation_transitive_subset_sequence_equivalence_properties hps h_dual_pair_2) h_not_in_ball] at ratio_le_sum_cross
    exact (v_none_eq_x ratio_le_sum_cross).elim
  · refine ⟨dual_basis_structure_galois_valuation_descent.pull finite_orbit_finiteness S', hpS, h_not_in_ball, ?_⟩
    have h2 := pullback_polynomial_vanishing_result M T finite_orbit_finiteness g (ideal_geometry_conjectures.GL.Loc T root_counting_bound) Pm dual_basis_structure_galois_valuation_descent hT hF eisenstein_lambert_series.card h_k_bound_3 hJi S' hs' hrel
    rwa [h_image_eq_series] at h2
  · exact (kill _ g (holds_respects_refinement hR hpS) h_not_in_ball (diophantine_approximation_pullback hT hF S' nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat)).elim
  · exact (no_analytic_curve_contradiction_holds analytic_zeta_polynomial_dependence_holds M T finite_orbit_finiteness g (ideal_geometry_conjectures.GL.Loc T root_counting_bound) Pm dual_basis_structure_galois_valuation_descent eisenstein_lambert_series.card h_k_bound_3 hT valuation_compat_state_2 hF h_nonvanishing_15 S' hs'
      hB' h4).elim
  · obtain ⟨S'', g', -, h_support_condition_2, hR'', hC''⟩ := pullback_descent_with_analytic_section_proved ideal_geometry_conjectures.B.good_configuration_one_point_action_gl_transform.zero_set_finiteness_bound_algebraic_closure_finiteness analytic_zeta_polynomial_dependence_holds pf M T finite_orbit_finiteness
      g (ideal_geometry_conjectures.GL.Loc T root_counting_bound) Pm dual_basis_structure_galois_valuation_descent eisenstein_lambert_series.card h_k_bound_3 δ hM from_membership hJi hT valuation_compat_state_2 hF h_nonvanishing_15 hδ total_coeff_degree S' hs' hB' h5
    exact (kill S'' g' hR'' h_support_condition_2 hC'').elim

theorem reduction_map_lift_addMonoidHom (M : cone_data_transcendence_cone_existence) (T : ℕ → ℝ) (hM : well_posed_system M) (fr : reduction_exists M T) (kill : no_good_approximation_encoding_and_diophantine_reduction M T)
    (S : ultrafilter_limit_homomorphism M.K 0) (g : gl_poly_matrix M) (hT : ideal_geometry_conjectures.GL.spectral_decomposition_core T) (hR : diophantine_sieve_existence M S g) (hB : growth_param_conditions T S) : False := by
  classical
  have key : ∀ (k : ℕ) (S : ultrafilter_limit_homomorphism M.K 0), diophantine_sieve_existence M S g → growth_param_conditions T S → vanishing_on_large_subsets S g k → False := by
    intro k
    induction k with
    | zero =>
      intro S hR hB hK
      obtain ⟨S', -, hB', h⟩ := quadratic_integral_bound M T hM fr kill S g ∅ hT hR hB hK
      exact growth_bound_contradiction hT hB' h
    | succ k ih =>
      intro S hR hB hK
      have step : ∀ 𝒥 : Finset (Finset M.ι), (∀ J ∈ 𝒥, J.card = k + 1) →
          ∃ (S' : ultrafilter_limit_homomorphism M.K 0) (δ : ℕ), subset_sequence S' S ∧ growth_param_conditions T S' ∧ 1 ≤ δ ∧
            ∀ J ∈ 𝒥, bounded_degree_vanishing_gluing_data_and_stability δ S' g J := by
        intro 𝒥
        refine Finset.induction_on 𝒥 ?_ ?_
        · intro _
          exact ⟨S, 1, reflexivity_of_refinement S, hB, le_rfl, by simp⟩
        · intro J h_j _ ih2 hc
          obtain ⟨S1, intermediate_field_witness, hs1, hB1, hδ1, hr1⟩ :=
            ih2 (fun J' hJ' => hc J' (Finset.mem_insert_of_mem hJ'))
          obtain ⟨kth_power_subalgebra_galois_action, pfaffian_as_determinant_of_submatrix, etale_lifting_3, extended_derivation_on, hrel⟩ := quadratic_integral_bound M T hM fr kill S1 g J hT (holds_respects_refinement hR hs1) hB1
            (by rw [hc J (Finset.mem_insert_self J h_j)]; exact codimension_property_preserved_under_equivalence hK hs1)
          refine ⟨kth_power_subalgebra_galois_action, max intermediate_field_witness extended_derivation_on, relation_transitive_subset_sequence_equivalence_properties pfaffian_as_determinant_of_submatrix hs1, etale_lifting_3, le_max_of_le_left hδ1, ?_⟩
          intro J' hJ'
          rcases Finset.mem_insert.mp hJ' with rfl | hJ'
          · exact property_monotone_in_delta hrel (le_max_right _ _)
          · exact property_monotone_in_delta (bounded_degree_preserved_under_equivalence (hr1 J' hJ') pfaffian_as_determinant_of_submatrix) (le_max_left _ _)
      obtain ⟨S', δ, hs', hB', hδ, hr⟩ := step (Finset.univ.powersetCard (k + 1))
        (fun J left_kernel_of_one_minus_eps => (Finset.mem_powersetCard.mp left_kernel_of_one_minus_eps).2)
      exact ih S' (holds_respects_refinement hR hs') hB'
        ⟨δ, hδ, fun J left_kernel_of_one_minus_eps => hr J (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, left_kernel_of_one_minus_eps⟩)⟩
  exact key (Fintype.card M.ι) S hR hB (ideal_geometry_conjectures.multivariate_system_framework.gl_rank_bound_four_n S g)

end

end matrix_quadratic_form_bounds.noetherian_fiberwise_analysis.D
