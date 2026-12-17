import Mathlib
import Proofs.ideal_transcendence_geometry
import Proofs.hyperfilter_growth_bounds
import Proofs.analytic_cover_properties
import Proofs.weighted_norm_convergence
import Proofs.galois_matrix_data

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ideal_geometry_conjectures.multivariate_system_framework

noncomputable section

open Filter Topology ideal_geometry_conjectures.F

def int_to_complex_embedding_multivariate_system_framework {ι : Type} (d : ι → ℤ) : ι → ℂ := fun e => ((d e : ℤ) : ℂ)

structure cone_data_transcendence_cone_existence where
  K : ℕ
  ι : Type
  [fin : Fintype ι]
  [equality_decidable : DecidableEq ι]
  L : Type
  clifford_algebra_relations : ℕ → (ι → ℂ) → (Fin K → ℂ) → Prop
  full_data_transcendence_bounded_freeness : ℕ → (ι → ℤ) → (Fin K → ℂ) → Prop
  R : L → ℕ → (Fin K → ℂ) → MvPolynomial ι ℂ

attribute [instance] cone_data_transcendence_cone_existence.fin cone_data_transcendence_cone_existence.equality_decidable

structure cone_data_transcendence_cone_existence.density_condition_good_points_density (M : cone_data_transcendence_cone_existence) : Prop where
  total_degree_le_4 : ∀ (l : M.L) (m : ℕ) (ζ : Fin M.K → ℂ), (M.R l m ζ).totalDegree ≤ 1
  R_zero_iff : ∀ (m : ℕ) (d : M.ι → ℂ) (ζ : Fin M.K → ℂ), M.clifford_algebra_relations m d ζ →
    ∀ l : M.L, MvPolynomial.eval d (M.R l m ζ) = 0
  swap : ∀ (m : ℕ) (d d' : M.ι → ℤ) (ζ ζ' : Fin M.K → ℂ), M.full_data_transcendence_bounded_freeness m d ζ → M.full_data_transcendence_bounded_freeness m d' ζ' →
    (∀ l : M.L, MvPolynomial.eval (int_to_complex_embedding_multivariate_system_framework d') (M.R l m ζ) = 0) → M.full_data_transcendence_bounded_freeness m d' ζ

def is_degenerate_point (M : cone_data_transcendence_cone_existence) (m : ℕ) (p : Fin M.K → ℂ) : Prop :=
  ∃ (d : ℂ → M.ι → ℂ) (ζ : ℂ → Fin M.K → ℂ), AnalyticAt ℂ d 0 ∧ AnalyticAt ℂ ζ 0 ∧ ζ 0 = p ∧
    ¬ (∀ᶠ s in 𝓝 (0 : ℂ), ζ s = p) ∧ (∀ᶠ s in 𝓝 (0 : ℂ), M.clifford_algebra_relations m (d s) (ζ s)) ∧
    ∀ e e' : M.ι, ∃ H : MvPolynomial (Fin 2) ℂ, H ≠ 0 ∧
      ∀ᶠ s in 𝓝 (0 : ℂ), MvPolynomial.eval ![d s e, d s e'] H = 0

abbrev gl_poly_matrix (M : cone_data_transcendence_cone_existence) : Type := ℕ → X M.K 0 → (M.ι → ℤ)

def diophantine_sieve_existence (M : cone_data_transcendence_cone_existence) (S : ultrafilter_limit_homomorphism M.K 0) (g : gl_poly_matrix M) : Prop :=
  is_pull_family S (fun m x => M.full_data_transcendence_bounded_freeness m (g m x) x.1 ∧ ¬ is_degenerate_point M m x.1)

def eventually_constant_family {M : cone_data_transcendence_cone_existence} (S : ultrafilter_limit_homomorphism M.K 0) (g : gl_poly_matrix M) : Prop :=
  ∀ᶠ m in graded_data_structure, ∃ g₀ : M.ι → ℤ, ∀ x ∈ S m, g m x = g₀

def bounded_degree_vanishing_gluing_data_and_stability {M : cone_data_transcendence_cone_existence} (δ : ℕ) (S : ultrafilter_limit_homomorphism M.K 0) (g : gl_poly_matrix M) (J : Finset M.ι) : Prop :=
  ∀ᶠ m in graded_data_structure, ∃ G : MvPolynomial M.ι ℂ, G ≠ 0 ∧ G.vars ⊆ J ∧ G.totalDegree ≤ δ ∧
    ∀ x ∈ S m, MvPolynomial.eval (int_to_complex_embedding_multivariate_system_framework (g m x)) G = 0

def some_degree_vanishing {M : cone_data_transcendence_cone_existence} (S : ultrafilter_limit_homomorphism M.K 0) (g : gl_poly_matrix M) (J : Finset M.ι) : Prop :=
  ∃ δ : ℕ, bounded_degree_vanishing_gluing_data_and_stability δ S g J

def vanishing_on_large_subsets {M : cone_data_transcendence_cone_existence} (S : ultrafilter_limit_homomorphism M.K 0) (g : gl_poly_matrix M) (k : ℕ) : Prop :=
  ∃ δ : ℕ, 1 ≤ δ ∧ ∀ J : Finset M.ι, J.card = k + 1 → bounded_degree_vanishing_gluing_data_and_stability δ S g J

def remove_variable_part {ι : Type} [DecidableEq ι] (j : ι) (G : MvPolynomial ι ℂ) : MvPolynomial ι ℂ :=
  ∑ μ ∈ G.support.filter (fun μ => μ j = G.degreeOf j),
    MvPolynomial.monomial (Finsupp.update μ j 0) (G.coeff μ)

theorem remove_variable_part_specialized {n : ℕ} (j : ideal_geometry_conjectures.GL.holomorphic_function n) (G : MvPolynomial (ideal_geometry_conjectures.GL.holomorphic_function n) ℂ) :
    ideal_geometry_conjectures.GL.remove_variable_part j G = remove_variable_part j G := rfl

def nonvanishing_after_removal {M : cone_data_transcendence_cone_existence} (S : ultrafilter_limit_homomorphism M.K 0) (g : gl_poly_matrix M) (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ)
    (eisenstein_lambert_series : Finset M.ι) : Prop :=
  ∀ j, j ∉ eisenstein_lambert_series → ∀ᶠ m in graded_data_structure, (Pm j m).vars ⊆ insert j eisenstein_lambert_series ∧
    ∀ x ∈ S m, MvPolynomial.eval (int_to_complex_embedding_multivariate_system_framework (g m x)) (remove_variable_part j (Pm j m)) ≠ 0

structure embedding_data_multivariate_system_framework (M : cone_data_transcendence_cone_existence) where
  prime_ideal_with_homogeneous_conditions : ℕ
  ℓ : ℕ
  embedding_dim : ℕ
  nonarchimedean_valuation_sum_bound : ℕ
  emb : ℕ → X M.K 0 → X prime_ideal_with_homogeneous_conditions ℓ
  choose_gal_lift : ℕ → X prime_ideal_with_homogeneous_conditions ℓ → M.ι → ℂ
  zeta : ℕ → X prime_ideal_with_homogeneous_conditions ℓ → Fin M.K → ℂ
  f : Fin nonarchimedean_valuation_sum_bound → ℕ → X prime_ideal_with_homogeneous_conditions ℓ → ℂ
  h : ℕ → X prime_ideal_with_homogeneous_conditions ℓ →ₗ[ℂ] (Fin embedding_dim → ℂ)
  eg : M.ι → Fin prime_ideal_with_homogeneous_conditions
  g_at_base : ℕ → M.ι → ℤ
  lie_algebra_homomorphism_structure : Fin ℓ → Fin M.K → ℚ

open Classical in
def embedding_data_multivariate_system_framework.pushforward_3 {M : cone_data_transcendence_cone_existence} (dual_basis_structure_galois_valuation_descent : embedding_data_multivariate_system_framework M) (S : ultrafilter_limit_homomorphism M.K 0) : ultrafilter_limit_homomorphism dual_basis_structure_galois_valuation_descent.prime_ideal_with_homogeneous_conditions dual_basis_structure_galois_valuation_descent.ℓ :=
  fun m => (S m).image (dual_basis_structure_galois_valuation_descent.emb m)

open Classical in
def embedding_data_multivariate_system_framework.pull {M : cone_data_transcendence_cone_existence} (dual_basis_structure_galois_valuation_descent : embedding_data_multivariate_system_framework M) (S : ultrafilter_limit_homomorphism M.K 0) (S' : ultrafilter_limit_homomorphism dual_basis_structure_galois_valuation_descent.prime_ideal_with_homogeneous_conditions dual_basis_structure_galois_valuation_descent.ℓ) : ultrafilter_limit_homomorphism M.K 0 :=
  fun m => (S m).filter (fun x => dual_basis_structure_galois_valuation_descent.emb m x ∈ S' m)

structure embedding_data_multivariate_system_framework.Spec {M : cone_data_transcendence_cone_existence} (dual_basis_structure_galois_valuation_descent : embedding_data_multivariate_system_framework M) (T : ℕ → ℝ) (S : ultrafilter_limit_homomorphism M.K 0) (g : gl_poly_matrix M)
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
  h_bound : dual_basis_structure_galois_valuation_descent.embedding_dim = dual_basis_structure_galois_valuation_descent.ℓ → ∃ C : ℝ, ∀ᶠ m in graded_data_structure, ∀ x x' : X dual_basis_structure_galois_valuation_descent.prime_ideal_with_homogeneous_conditions dual_basis_structure_galois_valuation_descent.ℓ,
    ‖x.2 - x'.2‖ ≤ T m ^ C * (‖x.1 - x'.1‖ + ‖dual_basis_structure_galois_valuation_descent.h m x - dual_basis_structure_galois_valuation_descent.h m x'‖)
  encode : ∀ᶠ m in graded_data_structure, ∀ x₀ ∈ dual_basis_structure_galois_valuation_descent.pushforward_3 S m, ∀ᶠ x in 𝓝 x₀, (∀ i, dual_basis_structure_galois_valuation_descent.f i m x = 0) →
    dual_basis_structure_galois_valuation_descent.h m x = dual_basis_structure_galois_valuation_descent.h m x₀ → M.clifford_algebra_relations m (dual_basis_structure_galois_valuation_descent.choose_gal_lift m x) (dual_basis_structure_galois_valuation_descent.zeta m x)
  nsmul_kernel_card_eq : ∀ᶠ m in graded_data_structure, ∀ x₀ ∈ dual_basis_structure_galois_valuation_descent.pushforward_3 S m, ∀ᶠ x in 𝓝 x₀, (∀ i, dual_basis_structure_galois_valuation_descent.f i m x = 0) →
    dual_basis_structure_galois_valuation_descent.h m x = dual_basis_structure_galois_valuation_descent.h m x₀ → dual_basis_structure_galois_valuation_descent.choose_gal_lift m x = dual_basis_structure_galois_valuation_descent.choose_gal_lift m x₀ → dual_basis_structure_galois_valuation_descent.zeta m x = dual_basis_structure_galois_valuation_descent.zeta m x₀ → x = x₀

def reduction_exists (M : cone_data_transcendence_cone_existence) (T : ℕ → ℝ) : Prop :=
  ∀ (S : ultrafilter_limit_homomorphism M.K 0) (g : gl_poly_matrix M), ideal_geometry_conjectures.GL.spectral_decomposition_core T → diophantine_sieve_existence M S g → growth_param_conditions T S → ideal_geometry_conjectures.GL.loc_stability T S →
    ∀ (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (δ : ℕ), (∀ e m, (Pm e m).totalDegree ≤ δ) →
    (∀ e, is_pull_family S (fun m x => MvPolynomial.eval (int_to_complex_embedding_multivariate_system_framework (g m x)) (Pm e m) = 0)) →
    ∃ (S' : ultrafilter_limit_homomorphism M.K 0) (dual_basis_structure_galois_valuation_descent : embedding_data_multivariate_system_framework M), subset_sequence S' S ∧ growth_param_conditions T S' ∧ dual_basis_structure_galois_valuation_descent.Spec T S' g (ideal_geometry_conjectures.GL.Loc T S) Pm

def encoding_pullback_properties : Prop :=
  ∀ (M : cone_data_transcendence_cone_existence) (T : ℕ → ℝ) (S : ultrafilter_limit_homomorphism M.K 0) (g : gl_poly_matrix M) (Λ : Submodule ℚ (Fin M.K → ℚ))
    (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (dual_basis_structure_galois_valuation_descent : embedding_data_multivariate_system_framework M),
    ideal_geometry_conjectures.GL.spectral_decomposition_core T → dual_basis_structure_galois_valuation_descent.Spec T S g Λ Pm →
    (growth_param_conditions T S → growth_param_conditions T (dual_basis_structure_galois_valuation_descent.pushforward_3 S)) ∧
    (∀ (k : ℕ) (h_k_bound_3 : Fin k → M.ι), is_pull_family (dual_basis_structure_galois_valuation_descent.pushforward_3 S) (integrality_on_coordinates T (dual_basis_structure_galois_valuation_descent.eg ∘ h_k_bound_3))) ∧
    ∀ S' : ultrafilter_limit_homomorphism dual_basis_structure_galois_valuation_descent.prime_ideal_with_homogeneous_conditions dual_basis_structure_galois_valuation_descent.ℓ, subset_sequence S' (dual_basis_structure_galois_valuation_descent.pushforward_3 S) → growth_param_conditions T S' →
      subset_sequence (dual_basis_structure_galois_valuation_descent.pull S S') S ∧ growth_param_conditions T (dual_basis_structure_galois_valuation_descent.pull S S')

def encoding_local_membership : Prop :=
  ∀ (M : cone_data_transcendence_cone_existence) (T : ℕ → ℝ) (S : ultrafilter_limit_homomorphism M.K 0) (g : gl_poly_matrix M) (Λ : Submodule ℚ (Fin M.K → ℚ))
    (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (dual_basis_structure_galois_valuation_descent : embedding_data_multivariate_system_framework M),
    ideal_geometry_conjectures.GL.spectral_decomposition_core T → dual_basis_structure_galois_valuation_descent.Spec T S g Λ Pm → ∀ S' : ultrafilter_limit_homomorphism dual_basis_structure_galois_valuation_descent.prime_ideal_with_homogeneous_conditions dual_basis_structure_galois_valuation_descent.ℓ, subset_sequence S' (dual_basis_structure_galois_valuation_descent.pushforward_3 S) → rational_linear_form_bounded T S' →
      ∃ v : Fin M.K → ℚ, v ∉ Λ ∧ v ∈ ideal_geometry_conjectures.GL.Loc T (dual_basis_structure_galois_valuation_descent.pull S S')

def concentration_implies_locality : Prop :=
  ∀ (M : cone_data_transcendence_cone_existence) (T : ℕ → ℝ) (S : ultrafilter_limit_homomorphism M.K 0) (g : gl_poly_matrix M) (Λ : Submodule ℚ (Fin M.K → ℚ))
    (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (dual_basis_structure_galois_valuation_descent : embedding_data_multivariate_system_framework M),
    ideal_geometry_conjectures.GL.spectral_decomposition_core T → dual_basis_structure_galois_valuation_descent.Spec T S g Λ Pm → dual_basis_structure_galois_valuation_descent.embedding_dim = dual_basis_structure_galois_valuation_descent.ℓ → 0 < dual_basis_structure_galois_valuation_descent.ℓ →
    ∀ S' : ultrafilter_limit_homomorphism dual_basis_structure_galois_valuation_descent.prime_ideal_with_homogeneous_conditions dual_basis_structure_galois_valuation_descent.ℓ, subset_sequence S' (dual_basis_structure_galois_valuation_descent.pushforward_3 S) →
    (∀ C : ℝ, ∀ᶠ m in graded_data_structure, ∃ t0 : Fin dual_basis_structure_galois_valuation_descent.prime_ideal_with_homogeneous_conditions → ℂ, ∀ x ∈ S' m, ‖x.1 - t0‖ ≤ T m ^ (-C)) →
      ∃ v : Fin M.K → ℚ, v ∉ Λ ∧ v ∈ ideal_geometry_conjectures.GL.Loc T (dual_basis_structure_galois_valuation_descent.pull S S')

def encoding_degree_bound_transfer : Prop :=
  ∀ (M : cone_data_transcendence_cone_existence) (T : ℕ → ℝ) (S : ultrafilter_limit_homomorphism M.K 0) (g : gl_poly_matrix M) (Λ : Submodule ℚ (Fin M.K → ℚ))
    (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (dual_basis_structure_galois_valuation_descent : embedding_data_multivariate_system_framework M),
    ideal_geometry_conjectures.GL.spectral_decomposition_core T → dual_basis_structure_galois_valuation_descent.Spec T S g Λ Pm → ∀ (k : ℕ) (h_k_bound_3 : Fin k → M.ι), Function.Injective h_k_bound_3 →
    ∀ S' : ultrafilter_limit_homomorphism dual_basis_structure_galois_valuation_descent.prime_ideal_with_homogeneous_conditions dual_basis_structure_galois_valuation_descent.ℓ, subset_sequence S' (dual_basis_structure_galois_valuation_descent.pushforward_3 S) →
    (∃ Dg : ℕ, ∀ᶠ m in graded_data_structure, ∃ G : MvPolynomial (Fin k) ℂ, G ≠ 0 ∧ G.totalDegree ≤ Dg ∧
      ∀ x ∈ S' m, MvPolynomial.eval (fun i => x.1 (dual_basis_structure_galois_valuation_descent.eg (h_k_bound_3 i))) G = 0) →
    some_degree_vanishing (dual_basis_structure_galois_valuation_descent.pull S S') g (Finset.univ.image h_k_bound_3)

def form_preservation_diophantine : Prop :=
  ∀ (M : cone_data_transcendence_cone_existence) (T : ℕ → ℝ) (S : ultrafilter_limit_homomorphism M.K 0) (g : gl_poly_matrix M) (Λ : Submodule ℚ (Fin M.K → ℚ))
    (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (dual_basis_structure_galois_valuation_descent : embedding_data_multivariate_system_framework M), dual_basis_structure_galois_valuation_descent.Spec T S g Λ Pm →
    ∀ᶠ m in graded_data_structure, ∀ x ∈ S m, ∀ y : ℂ → X dual_basis_structure_galois_valuation_descent.prime_ideal_with_homogeneous_conditions dual_basis_structure_galois_valuation_descent.ℓ, AnalyticAt ℂ y 0 → y 0 = dual_basis_structure_galois_valuation_descent.emb m x →
      (∀ᶠ s in 𝓝 (0 : ℂ), (∀ i, dual_basis_structure_galois_valuation_descent.f i m (y s) = 0) ∧ dual_basis_structure_galois_valuation_descent.h m (y s) = dual_basis_structure_galois_valuation_descent.h m (dual_basis_structure_galois_valuation_descent.emb m x)) →
      ¬ (∀ᶠ s in 𝓝 (0 : ℂ), dual_basis_structure_galois_valuation_descent.zeta m (y s) = x.1) →
      (∀ e e' : M.ι, ∃ H : MvPolynomial (Fin 2) ℂ, H ≠ 0 ∧ ∀ᶠ s in 𝓝 (0 : ℂ),
        MvPolynomial.eval ![dual_basis_structure_galois_valuation_descent.choose_gal_lift m (y s) e, dual_basis_structure_galois_valuation_descent.choose_gal_lift m (y s) e'] H = 0) →
      is_degenerate_point M m x.1

def no_encoding_contradiction : Prop :=
  form_preservation_diophantine → ∀ (M : cone_data_transcendence_cone_existence) (T : ℕ → ℝ) (S : ultrafilter_limit_homomorphism M.K 0) (g : gl_poly_matrix M) (Λ : Submodule ℚ (Fin M.K → ℚ))
    (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (dual_basis_structure_galois_valuation_descent : embedding_data_multivariate_system_framework M) (k : ℕ) (h_k_bound_3 : Fin k → M.ι),
    ideal_geometry_conjectures.GL.spectral_decomposition_core T → diophantine_sieve_existence M S g → dual_basis_structure_galois_valuation_descent.Spec T S g Λ Pm → nonvanishing_after_removal S g Pm (Finset.univ.image h_k_bound_3) →
    ∀ S' : ultrafilter_limit_homomorphism dual_basis_structure_galois_valuation_descent.prime_ideal_with_homogeneous_conditions dual_basis_structure_galois_valuation_descent.ℓ, subset_sequence S' (dual_basis_structure_galois_valuation_descent.pushforward_3 S) → growth_param_conditions T S' →
      is_pull_family S' (ideal_geometry_conjectures.GL.analytic_curve_with_fixed_coordinates dual_basis_structure_galois_valuation_descent.f dual_basis_structure_galois_valuation_descent.h (dual_basis_structure_galois_valuation_descent.eg ∘ h_k_bound_3)) → False

def encoding_reduction_step : Prop :=
  ideal_geometry_conjectures.B.zero_set_finiteness_bound_power_series_weighted_norm_framework → form_preservation_diophantine → finite_cover_decomposition_property → ∀ (M : cone_data_transcendence_cone_existence) (T : ℕ → ℝ) (S : ultrafilter_limit_homomorphism M.K 0) (g : gl_poly_matrix M)
    (Λ : Submodule ℚ (Fin M.K → ℚ)) (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (dual_basis_structure_galois_valuation_descent : embedding_data_multivariate_system_framework M) (k : ℕ)
    (h_k_bound_3 : Fin k → M.ι) (δ : ℕ), M.density_condition_good_points_density → 1 ≤ k → Function.Injective h_k_bound_3 → ideal_geometry_conjectures.GL.spectral_decomposition_core T →
    diophantine_sieve_existence M S g → dual_basis_structure_galois_valuation_descent.Spec T S g Λ Pm → nonvanishing_after_removal S g Pm (Finset.univ.image h_k_bound_3) → 1 ≤ δ →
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

def gl_main_step_with_alternative (M : cone_data_transcendence_cone_existence) (T : ℕ → ℝ) : Prop :=
  ∀ (S : ultrafilter_limit_homomorphism M.K 0) (g : gl_poly_matrix M) (k : ℕ) (eisenstein_lambert_series : Finset M.ι), ideal_geometry_conjectures.GL.spectral_decomposition_core T → diophantine_sieve_existence M S g → growth_param_conditions T S →
    vanishing_on_large_subsets S g k → eisenstein_lambert_series.card = k →
    ∃ S' : ultrafilter_limit_homomorphism M.K 0, subset_sequence S' S ∧ growth_param_conditions T S' ∧ 1 ≤ k ∧
      (some_degree_vanishing S' g eisenstein_lambert_series ∨ ∃ g' : gl_poly_matrix M, diophantine_sieve_existence M S' g' ∧ eventually_constant_family S' g')

def gl_main_implication : Prop :=
  ideal_geometry_conjectures.F.main_dichotomy_analytic_properties_cover_refinement → ideal_geometry_conjectures.B.zero_set_finiteness_bound_power_series_weighted_norm_framework → finite_cover_decomposition_property → small_cover_decomposition_property → ideal_geometry_conjectures.GL.loc_stability_existence → encoding_pullback_properties → encoding_local_membership → form_preservation_diophantine → no_encoding_contradiction → encoding_reduction_step →
    main_prop_definition_encoding_and_diophantine_reduction → encoding_degree_bound_transfer → concentration_implies_locality → ∀ (M : cone_data_transcendence_cone_existence) (T : ℕ → ℝ), M.density_condition_good_points_density → reduction_exists M T → gl_main_step_with_alternative M T

theorem gl_rank_bound_four_n {M : cone_data_transcendence_cone_existence} (S : ultrafilter_limit_homomorphism M.K 0) (g : gl_poly_matrix M) : vanishing_on_large_subsets S g (Fintype.card M.ι) := by
  refine ⟨1, le_rfl, fun J left_kernel_of_one_minus_eps => ?_⟩
  exfalso
  have h1 := Finset.card_le_univ J
  omega

theorem zero_card_satisfies_condition {M : cone_data_transcendence_cone_existence} (S : ultrafilter_limit_homomorphism M.K 0) (g : gl_poly_matrix M) (hc : eventually_constant_family S g) :
    vanishing_on_large_subsets S g 0 := by
  refine ⟨1, le_rfl, fun J left_kernel_of_one_minus_eps => ?_⟩
  obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp (by simpa using left_kernel_of_one_minus_eps)
  filter_upwards [hc] with m hm
  obtain ⟨g₀, hg₀⟩ := hm
  refine ⟨MvPolynomial.X e - MvPolynomial.C (int_to_complex_embedding_multivariate_system_framework g₀ e), ?_, ?_, ?_, ?_⟩
  · intro h0
    have h1 := congrArg (MvPolynomial.eval (fun _ => int_to_complex_embedding_multivariate_system_framework g₀ e + 1)) h0
    simp at h1
  · intro i hi
    have h1 := MvPolynomial.vars_sub_subset _ hi
    rw [MvPolynomial.vars_X, MvPolynomial.vars_C, Finset.union_empty] at h1
    exact h1
  · calc (MvPolynomial.X e - MvPolynomial.C (int_to_complex_embedding_multivariate_system_framework g₀ e) : MvPolynomial M.ι ℂ).totalDegree
        ≤ max (MvPolynomial.X e : MvPolynomial M.ι ℂ).totalDegree
            (MvPolynomial.C (int_to_complex_embedding_multivariate_system_framework g₀ e) : MvPolynomial M.ι ℂ).totalDegree :=
          MvPolynomial.totalDegree_sub _ _
      _ ≤ 1 := by simp [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_C]
  · intro x hx
    simp [hg₀ x hx]

def analytic_coordinate_subalgebra : Prop :=
  ∀ (M : cone_data_transcendence_cone_existence) (T : ℕ → ℝ), gl_main_step_with_alternative M T → ∀ (S : ultrafilter_limit_homomorphism M.K 0) (g : gl_poly_matrix M),
    ideal_geometry_conjectures.GL.spectral_decomposition_core T → diophantine_sieve_existence M S g → growth_param_conditions T S → False

def iterated_height_bound_statement : Prop :=
  ∀ (M : cone_data_transcendence_cone_existence) (T : ℕ → ℝ), M.density_condition_good_points_density → ideal_geometry_conjectures.F.main_dichotomy_analytic_properties_cover_refinement → ideal_geometry_conjectures.B.zero_set_finiteness_bound_power_series_weighted_norm_framework → finite_cover_decomposition_property → small_cover_decomposition_property → reduction_exists M T →
    ∀ (S : ultrafilter_limit_homomorphism M.K 0) (g : gl_poly_matrix M), ideal_geometry_conjectures.GL.spectral_decomposition_core T → diophantine_sieve_existence M S g → growth_param_conditions T S → False

theorem final_consequence_chain (n1 : ideal_geometry_conjectures.GL.loc_stability_existence) (h_param_21 : encoding_pullback_properties) (h_zeta_dependence : encoding_local_membership) (analytic_zeta_polynomial_dependence_result : form_preservation_diophantine) (zeta_dependence_2 : no_encoding_contradiction) (h_extra_hypothesis_7 : encoding_reduction_step)
    (zeta_dependence : main_prop_definition_encoding_and_diophantine_reduction) (h_extra_param_4 : encoding_degree_bound_transfer) (h_main_result_15 : concentration_implies_locality) (li : gl_main_implication) (cp_log_q_times_H1_pi_le_q_times : analytic_coordinate_subalgebra) : iterated_height_bound_statement := by
  intro M T hM iterated_power_tower_bounded_height_finiteness double_commutator_map pf pc fr S g hT hR hB
  exact cp_log_q_times_H1_pi_le_q_times M T (li iterated_power_tower_bounded_height_finiteness double_commutator_map pf pc n1 h_param_21 h_zeta_dependence analytic_zeta_polynomial_dependence_result zeta_dependence_2 h_extra_hypothesis_7 zeta_dependence h_extra_param_4 h_main_result_15 M T hM fr) S g hT hR hB

abbrev sum_index_type (n k : ℕ) : Type := Fin n ⊕ Fin k

abbrev matrix_linear_index_type (c c' : ℕ) : Type := (Fin c × Fin 2 × Fin 2) ⊕ Fin c'

def unit_is_type_fn {n k : ℕ} (ζ : sum_index_type n k → ℂ) : sum_index_type n k → ℂ :=
  Sum.elim (fun i => ideal_geometry_conjectures.upper_half_part (ζ (Sum.inl i))) (fun j => e_anticommutation (ζ (Sum.inr j)))

def next_n_formula {c c' : ℕ} (d : matrix_linear_index_type c c' → ℂ) (e : Fin c) (r s : Fin 2) : ℂ := d (Sum.inl (e, r, s))

def mixture_condition {n k c c' : ℕ} (pr : Fin c → Fin n × Fin n) (ValuationDivisibilityCondition : Finset (MvPolynomial (sum_index_type n k) ℂ))
    (a : Fin c' → Fin k → ℤ) (d : matrix_linear_index_type c c' → ℂ) (ζ : sum_index_type n k → ℂ) : Prop :=
  (∀ F ∈ ValuationDivisibilityCondition, MvPolynomial.eval (unit_is_type_fn ζ) F = 0) ∧ (∀ i : Fin n, 0 < (ζ (Sum.inl i)).im) ∧
    (∀ e : Fin c, next_n_formula d e 0 0 * next_n_formula d e 1 1 - next_n_formula d e 0 1 * next_n_formula d e 1 0 ≠ 0 ∧
      next_n_formula d e 0 0 * ζ (Sum.inl (pr e).1) + next_n_formula d e 0 1 =
        ζ (Sum.inl (pr e).2) * (next_n_formula d e 1 0 * ζ (Sum.inl (pr e).1) + next_n_formula d e 1 1) ∧
      ((pr e).1 = (pr e).2 → next_n_formula d e 1 0 ≠ 0)) ∧
    ∀ l : Fin c', ∑ j, ((a l j : ℤ) : ℂ) * ζ (Sum.inr j) = d (Sum.inr l)

def bounded_mixture_condition {n k c c' : ℕ} (pr : Fin c → Fin n × Fin n) (ValuationDivisibilityCondition : Finset (MvPolynomial (sum_index_type n k) ℂ))
    (T : ℝ) (a : Fin c' → Fin k → ℤ) (d : matrix_linear_index_type c c' → ℤ) (ζ : sum_index_type n k → ℂ) : Prop :=
  mixture_condition pr ValuationDivisibilityCondition a (int_to_complex_embedding_multivariate_system_framework d) ζ ∧ (∀ e, |((d e : ℤ) : ℝ)| ≤ T) ∧ (∀ v, ‖ζ v‖ ≤ T) ∧
    (∀ v, |(ζ v).re| ≤ 1) ∧ ∀ i : Fin n, 1 / 2 ≤ (ζ (Sum.inl i)).im

def analytic_degeneration_multivariate_system_framework {n k c c' : ℕ} (pr : Fin c → Fin n × Fin n) (ValuationDivisibilityCondition : Finset (MvPolynomial (sum_index_type n k) ℂ))
    (a : Fin c' → Fin k → ℤ) (p : sum_index_type n k → ℂ) : Prop :=
  ∃ (d : ℂ → matrix_linear_index_type c c' → ℂ) (ζ : ℂ → sum_index_type n k → ℂ), AnalyticAt ℂ d 0 ∧ AnalyticAt ℂ ζ 0 ∧
    ζ 0 = p ∧ ¬ (∀ᶠ s in 𝓝 (0 : ℂ), ζ s = p) ∧ (∀ᶠ s in 𝓝 (0 : ℂ), mixture_condition pr ValuationDivisibilityCondition a (d s) (ζ s)) ∧
    ∀ e e' : matrix_linear_index_type c c', ∃ H : MvPolynomial (Fin 2) ℂ, H ≠ 0 ∧
      ∀ᶠ s in 𝓝 (0 : ℂ), MvPolynomial.eval ![d s e, d s e'] H = 0

def pigeonhole_analytic_degeneration : Prop :=
  ∀ (n k c c' : ℕ) (pr : Fin c → Fin n × Fin n) (ValuationDivisibilityCondition : Finset (MvPolynomial (sum_index_type n k) ℂ))
    (ε : ℝ), 0 < ε → ∃ c0 : ℝ, ∀ T : ℝ, 1 ≤ T → ∀ (a : Fin c' → Fin k → ℤ)
      (symmetric_positive_definite_imaginary : Finset (sum_index_type n k → ℂ)), (∀ ζ ∈ symmetric_positive_definite_imaginary, ∃ d : matrix_linear_index_type c c' → ℤ, bounded_mixture_condition pr ValuationDivisibilityCondition T a d ζ) →
      c0 * T ^ ε < (symmetric_positive_definite_imaginary.card : ℝ) → ∃ p ∈ symmetric_positive_definite_imaginary, analytic_degeneration_multivariate_system_framework pr ValuationDivisibilityCondition a p

def eval_at_fin_sum_equiv {n k : ℕ} (x : Fin (n + k) → ℂ) : sum_index_type n k → ℂ := fun v => x (finSumFinEquiv v)

def constraint_polynomial_multivariate_system_framework {n k c c' : ℕ} (pr : Fin c → Fin n × Fin n) (a : Fin c' → Fin k → ℤ)
    (ζ : sum_index_type n k → ℂ) : Fin c ⊕ Fin c' → MvPolynomial (matrix_linear_index_type c c') ℂ :=
  Sum.elim
    (fun e => MvPolynomial.X (Sum.inl (e, 0, 0) : matrix_linear_index_type c c') * MvPolynomial.C (ζ (Sum.inl (pr e).1)) +
      MvPolynomial.X (Sum.inl (e, 0, 1) : matrix_linear_index_type c c') - MvPolynomial.C (ζ (Sum.inl (pr e).2)) *
        (MvPolynomial.X (Sum.inl (e, 1, 0) : matrix_linear_index_type c c') * MvPolynomial.C (ζ (Sum.inl (pr e).1)) +
          MvPolynomial.X (Sum.inl (e, 1, 1) : matrix_linear_index_type c c')))
    (fun l => MvPolynomial.C (∑ j, ((a l j : ℤ) : ℂ) * ζ (Sum.inr j)) -
      MvPolynomial.X (Sum.inr l : matrix_linear_index_type c c'))

def make_system {n k c c' : ℕ} (pr : Fin c → Fin n × Fin n) (ValuationDivisibilityCondition : Finset (MvPolynomial (sum_index_type n k) ℂ))
    (T : ℕ → ℝ) (a : ℕ → Fin c' → Fin k → ℤ) : cone_data_transcendence_cone_existence where
  K := n + k
  ι := matrix_linear_index_type c c'
  L := Fin c ⊕ Fin c'
  clifford_algebra_relations m d x := mixture_condition pr ValuationDivisibilityCondition (a m) d (eval_at_fin_sum_equiv x)
  full_data_transcendence_bounded_freeness m d x := bounded_mixture_condition pr ValuationDivisibilityCondition (T m) (a m) d (eval_at_fin_sum_equiv x)
  R l m x := constraint_polynomial_multivariate_system_framework pr (a m) (eval_at_fin_sum_equiv x) l

def all_constraints_degree_one : Prop :=
  ∀ (n k c c' : ℕ) (pr : Fin c → Fin n × Fin n) (a : Fin c' → Fin k → ℤ) (ζ : sum_index_type n k → ℂ)
    (l : Fin c ⊕ Fin c'), (constraint_polynomial_multivariate_system_framework pr a ζ l).totalDegree ≤ 1

def constraints_satisfied_at_solution : Prop :=
  ∀ (n k c c' : ℕ) (pr : Fin c → Fin n × Fin n) (ValuationDivisibilityCondition : Finset (MvPolynomial (sum_index_type n k) ℂ))
    (a : Fin c' → Fin k → ℤ) (d : matrix_linear_index_type c c' → ℂ) (ζ : sum_index_type n k → ℂ), mixture_condition pr ValuationDivisibilityCondition a d ζ →
    ∀ l, MvPolynomial.eval d (constraint_polynomial_multivariate_system_framework pr a ζ l) = 0

def constraint_transfer : Prop :=
  ∀ (n k c c' : ℕ) (pr : Fin c → Fin n × Fin n) (ValuationDivisibilityCondition : Finset (MvPolynomial (sum_index_type n k) ℂ))
    (T : ℝ) (a : Fin c' → Fin k → ℤ) (d d' : matrix_linear_index_type c c' → ℤ) (ζ ζ' : sum_index_type n k → ℂ),
    bounded_mixture_condition pr ValuationDivisibilityCondition T a d ζ → bounded_mixture_condition pr ValuationDivisibilityCondition T a d' ζ' → (∀ l, MvPolynomial.eval (int_to_complex_embedding_multivariate_system_framework d') (constraint_polynomial_multivariate_system_framework pr a ζ l) = 0) →
    bounded_mixture_condition pr ValuationDivisibilityCondition T a d' ζ

theorem system_has_property_multivariate_system_framework_2 (h1 : all_constraints_degree_one) (h2 : constraints_satisfied_at_solution) (h3 : constraint_transfer) {n k c c' : ℕ}
    (pr : Fin c → Fin n × Fin n) (ValuationDivisibilityCondition : Finset (MvPolynomial (sum_index_type n k) ℂ)) (T : ℕ → ℝ)
    (a : ℕ → Fin c' → Fin k → ℤ) : (make_system pr ValuationDivisibilityCondition T a).density_condition_good_points_density :=
  ⟨fun l m x => h1 n k c c' pr (a m) (eval_at_fin_sum_equiv x) l,
    fun m d x hR l => h2 n k c c' pr ValuationDivisibilityCondition (a m) d (eval_at_fin_sum_equiv x) hR l,
    fun m d d' x x' h h' hr => h3 n k c c' pr ValuationDivisibilityCondition (T m) (a m) d d' (eval_at_fin_sum_equiv x) (eval_at_fin_sum_equiv x') h h' hr⟩

def no_good_solution_implies_main : Prop :=
  (∀ (n k c c' : ℕ) (pr : Fin c → Fin n × Fin n) (ValuationDivisibilityCondition : Finset (MvPolynomial (sum_index_type n k) ℂ))
    (T : ℕ → ℝ) (a : ℕ → Fin c' → Fin k → ℤ) (S : ultrafilter_limit_homomorphism (n + k) 0) (g : gl_poly_matrix (make_system pr ValuationDivisibilityCondition T a)),
    ideal_geometry_conjectures.GL.spectral_decomposition_core T → diophantine_sieve_existence (make_system pr ValuationDivisibilityCondition T a) S g → growth_param_conditions T S → False) → pigeonhole_analytic_degeneration

def sign_vector_existence : Prop :=
  finite_cover_decomposition_property → ∀ (n k c c' : ℕ) (pr : Fin c → Fin n × Fin n) (ValuationDivisibilityCondition : Finset (MvPolynomial (sum_index_type n k) ℂ))
    (T : ℕ → ℝ) (a : ℕ → Fin c' → Fin k → ℤ) (S : ultrafilter_limit_homomorphism (n + k) 0) (g : gl_poly_matrix (make_system pr ValuationDivisibilityCondition T a)),
    ideal_geometry_conjectures.GL.spectral_decomposition_core T → diophantine_sieve_existence (make_system pr ValuationDivisibilityCondition T a) S g → growth_param_conditions T S → ideal_geometry_conjectures.GL.loc_stability T S →
    ∃ (S' : ultrafilter_limit_homomorphism (n + k) 0) (σ : Fin (n + k) → ℝ), subset_sequence S' S ∧ growth_param_conditions T S' ∧
      (∀ j, σ j = 1 ∨ σ j = -1) ∧ (∀ i : Fin n, σ (Fin.castAdd k i) = 1) ∧
      ∀ j : Fin (n + k), (Pi.single j (1 : ℚ) : Fin (n + k) → ℚ) ∉ ideal_geometry_conjectures.GL.Loc T S →
        is_pull_family S' (fun m x => delta_integrality_condition T m < σ j * (x.1 j).im)

def embedding_data_multivariate_system_framework.spec_linear_form {M : cone_data_transcendence_cone_existence} (dual_basis_structure_galois_valuation_descent : embedding_data_multivariate_system_framework M) (T : ℕ → ℝ) : Prop :=
  ∃ (hl : dual_basis_structure_galois_valuation_descent.embedding_dim = dual_basis_structure_galois_valuation_descent.ℓ) (h_proj_onto_lie : Fin dual_basis_structure_galois_valuation_descent.ℓ → Fin dual_basis_structure_galois_valuation_descent.prime_ideal_with_homogeneous_conditions), ∀ (m : ℕ) (x : X dual_basis_structure_galois_valuation_descent.prime_ideal_with_homogeneous_conditions dual_basis_structure_galois_valuation_descent.ℓ) (l : Fin dual_basis_structure_galois_valuation_descent.ℓ),
    dual_basis_structure_galois_valuation_descent.h m x (Fin.cast hl.symm l) = x.2 l - ((T m : ℝ) : ℂ) * x.1 (h_proj_onto_lie l)

def degree_bounded_specification : Prop :=
  finite_cover_decomposition_property → small_cover_decomposition_property → ∀ (n k c c' : ℕ) (pr : Fin c → Fin n × Fin n)
    (ValuationDivisibilityCondition : Finset (MvPolynomial (sum_index_type n k) ℂ)) (T : ℕ → ℝ) (a : ℕ → Fin c' → Fin k → ℤ)
    (S : ultrafilter_limit_homomorphism (n + k) 0) (g : gl_poly_matrix (make_system pr ValuationDivisibilityCondition T a)) (σ : Fin (n + k) → ℝ),
    ideal_geometry_conjectures.GL.spectral_decomposition_core T → diophantine_sieve_existence (make_system pr ValuationDivisibilityCondition T a) S g → growth_param_conditions T S →
    (∀ j, σ j = 1 ∨ σ j = -1) → (∀ i : Fin n, σ (Fin.castAdd k i) = 1) →
    (∀ j : Fin (n + k), (Pi.single j (1 : ℚ) : Fin (n + k) → ℚ) ∉ ideal_geometry_conjectures.GL.Loc T S →
      is_pull_family S (fun m x => delta_integrality_condition T m < σ j * (x.1 j).im)) →
    ∀ (Pm : matrix_linear_index_type c c' → ℕ → MvPolynomial (matrix_linear_index_type c c') ℂ) (δ : ℕ),
      (∀ e m, (Pm e m).totalDegree ≤ δ) →
      (∀ e, is_pull_family S (fun m x => MvPolynomial.eval (int_to_complex_embedding_multivariate_system_framework (g m x)) (Pm e m) = 0)) →
      ∃ (S' : ultrafilter_limit_homomorphism (n + k) 0) (dual_basis_structure_galois_valuation_descent : embedding_data_multivariate_system_framework (make_system pr ValuationDivisibilityCondition T a)), subset_sequence S' S ∧ growth_param_conditions T S' ∧
        dual_basis_structure_galois_valuation_descent.Spec T S' g (ideal_geometry_conjectures.GL.Loc T S) Pm ∧ dual_basis_structure_galois_valuation_descent.spec_linear_form T

def main_hypotheses_imply_degree_bounded : Prop :=
  ideal_geometry_conjectures.GL.concentration_statement → ideal_geometry_conjectures.GL.analytic_composition_statement → ideal_geometry_conjectures.GL.rational_submodule_basis_decomposition_gluing_data_and_stability → ideal_geometry_conjectures.F.sum_closure_property_analytic_properties_cover_refinement → ideal_geometry_conjectures.F.main_theorem_chain_1_elliptic_curve_torsion_height_bounds → ideal_geometry_conjectures.F.closure_under_scalar_mult_analytic_properties_cover_refinement → ideal_geometry_conjectures.F.constants_and_coordinates_in_class_analytic_properties_cover_refinement →
    ideal_geometry_conjectures.F.invariance_under_refinement → degree_bounded_specification

theorem system_has_property_multivariate_system_framework_3 (degree_triple : sign_vector_existence) (eta2_over_eta3_cubed : degree_bounded_specification) (pf : finite_cover_decomposition_property) (pc : small_cover_decomposition_property) {n k c c' : ℕ}
    (pr : Fin c → Fin n × Fin n) (ValuationDivisibilityCondition : Finset (MvPolynomial (sum_index_type n k) ℂ)) (T : ℕ → ℝ)
    (a : ℕ → Fin c' → Fin k → ℤ) : reduction_exists (make_system pr ValuationDivisibilityCondition T a) T := by
  intro S g hT hR hB hM Pm δ total_coeff_degree h_homogeneous_in_set
  obtain ⟨S1, σ, hs1, hB1, hσ, h_sigma_cond, hL⟩ := degree_triple pf n k c c' pr ValuationDivisibilityCondition T a S g hT hR hB hM
  have q_exists : ideal_geometry_conjectures.GL.Loc T S1 = ideal_geometry_conjectures.GL.Loc T S := hM S1 hs1 hB1
  obtain ⟨kth_power_subalgebra_galois_action, dual_basis_structure_galois_valuation_descent, pfaffian_as_determinant_of_submatrix, etale_lifting_3, hF, -⟩ := eta2_over_eta3_cubed pf pc n k c c' pr ValuationDivisibilityCondition T a S1 g σ hT (holds_respects_refinement hR hs1) hB1
    hσ h_sigma_cond (fun j hj => hL j (by rwa [q_exists] at hj)) Pm δ total_coeff_degree (fun e => holds_respects_refinement (h_homogeneous_in_set e) hs1)
  refine ⟨kth_power_subalgebra_galois_action, dual_basis_structure_galois_valuation_descent, fun m => (pfaffian_as_determinant_of_submatrix m).trans (hs1 m), etale_lifting_3, ?_⟩
  rw [← q_exists]
  exact hF

theorem main_theorem_multivariate_system_framework (iterated_power_tower_bounded_height_finiteness : ideal_geometry_conjectures.F.main_dichotomy_analytic_properties_cover_refinement) (double_commutator_map : ideal_geometry_conjectures.B.zero_set_finiteness_bound_power_series_weighted_norm_framework) (pf : finite_cover_decomposition_property) (pc : small_cover_decomposition_property) (desc : iterated_height_bound_statement)
    (st : no_good_solution_implies_main) (h1 : all_constraints_degree_one) (h2 : constraints_satisfied_at_solution) (h3 : constraint_transfer) (degree_triple : sign_vector_existence) (eta2_over_eta3_cubed : degree_bounded_specification) : pigeonhole_analytic_degeneration :=
  st fun _ _ _ _ pr ValuationDivisibilityCondition T a S g hT hR hB =>
    desc (make_system pr ValuationDivisibilityCondition T a) T (system_has_property_multivariate_system_framework_2 h1 h2 h3 pr ValuationDivisibilityCondition T a) iterated_power_tower_bounded_height_finiteness double_commutator_map pf pc
      (system_has_property_multivariate_system_framework_3 degree_triple eta2_over_eta3_cubed pf pc pr ValuationDivisibilityCondition T a) S g hT hR hB

def full_hypothesis_chain_multivariate_system_framework : Prop :=
  ideal_geometry_conjectures.F.main_dichotomy_analytic_properties_cover_refinement → ideal_geometry_conjectures.B.zero_set_finiteness_bound_power_series_weighted_norm_framework → finite_cover_decomposition_property → small_cover_decomposition_property → ideal_geometry_conjectures.GL.loc_stability_existence → encoding_pullback_properties → encoding_local_membership → form_preservation_diophantine → no_encoding_contradiction → encoding_reduction_step →
    main_prop_definition_encoding_and_diophantine_reduction → encoding_degree_bound_transfer → concentration_implies_locality → gl_main_implication → analytic_coordinate_subalgebra → no_good_solution_implies_main → all_constraints_degree_one → constraints_satisfied_at_solution → constraint_transfer → sign_vector_existence → degree_bounded_specification → pigeonhole_analytic_degeneration

theorem full_hypothesis_chain_proved : full_hypothesis_chain_multivariate_system_framework := by
  intro iterated_power_tower_bounded_height_finiteness double_commutator_map pf pc n1 h_param_21 h_zeta_dependence analytic_zeta_polynomial_dependence_result zeta_dependence_2 h_extra_hypothesis_7 zeta_dependence h_extra_param_4 h_main_result_15 li cp_log_q_times_H1_pi_le_q_times st h1 h2 h3 degree_triple eta2_over_eta3_cubed
  exact main_theorem_multivariate_system_framework iterated_power_tower_bounded_height_finiteness double_commutator_map pf pc (final_consequence_chain n1 h_param_21 h_zeta_dependence analytic_zeta_polynomial_dependence_result zeta_dependence_2 h_extra_hypothesis_7 zeta_dependence h_extra_param_4 h_main_result_15 li cp_log_q_times_H1_pi_le_q_times) st h1 h2 h3 degree_triple eta2_over_eta3_cubed

end

end ideal_geometry_conjectures.multivariate_system_framework
