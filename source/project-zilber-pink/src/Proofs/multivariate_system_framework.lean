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

def nat_matrix_to_int {ι : Type} (d : ι → ℤ) : ι → ℂ := fun e => ((d e : ℤ) : ℂ)

structure presentation_data_descent_data_frobenius_lifting where
  K : ℕ
  ι : Type
  [fin : Fintype ι]
  [equal_dim_implies_equal_subspace : DecidableEq ι]
  L : Type
  respects_quadratic_scaling : ℕ → (ι → ℂ) → (Fin K → ℂ) → Prop
  hypothesis_structure_nonzero_weights : ℕ → (ι → ℤ) → (Fin K → ℂ) → Prop
  R : L → ℕ → (Fin K → ℂ) → MvPolynomial ι ℂ

attribute [instance] presentation_data_descent_data_frobenius_lifting.fin presentation_data_descent_data_frobenius_lifting.equal_dim_implies_equal_subspace

structure presentation_data_descent_data_frobenius_lifting.base_change_data (M : presentation_data_descent_data_frobenius_lifting) : Prop where
  total_degree_le_4 : ∀ (l : M.L) (m : ℕ) (ζ : Fin M.K → ℂ), (M.R l m ζ).totalDegree ≤ 1
  rat_to_real_matrix_zero : ∀ (m : ℕ) (d : M.ι → ℂ) (ζ : Fin M.K → ℂ), M.respects_quadratic_scaling m d ζ →
    ∀ l : M.L, MvPolynomial.eval d (M.R l m ζ) = 0
  swap : ∀ (m : ℕ) (d d' : M.ι → ℤ) (ζ ζ' : Fin M.K → ℂ), M.hypothesis_structure_nonzero_weights m d ζ → M.hypothesis_structure_nonzero_weights m d' ζ' →
    (∀ l : M.L, MvPolynomial.eval (nat_matrix_to_int d') (M.R l m ζ) = 0) → M.hypothesis_structure_nonzero_weights m d' ζ

def is_degenerate_point (M : presentation_data_descent_data_frobenius_lifting) (m : ℕ) (p : Fin M.K → ℂ) : Prop :=
  ∃ (d : ℂ → M.ι → ℂ) (ζ : ℂ → Fin M.K → ℂ), AnalyticAt ℂ d 0 ∧ AnalyticAt ℂ ζ 0 ∧ ζ 0 = p ∧
    ¬ (∀ᶠ s in 𝓝 (0 : ℂ), ζ s = p) ∧ (∀ᶠ s in 𝓝 (0 : ℂ), M.respects_quadratic_scaling m (d s) (ζ s)) ∧
    ∀ e e' : M.ι, ∃ H : MvPolynomial (Fin 2) ℂ, H ≠ 0 ∧
      ∀ᶠ s in 𝓝 (0 : ℂ), MvPolynomial.eval ![d s e, d s e'] H = 0

abbrev gl_poly_matrix (M : presentation_data_descent_data_frobenius_lifting) : Type := ℕ → X M.K 0 → (M.ι → ℤ)

def diophantine_sieve_existence (M : presentation_data_descent_data_frobenius_lifting) (S : finite_set_sequence_pair M.K 0) (g : gl_poly_matrix M) : Prop :=
  is_pull_family S (fun m x => M.hypothesis_structure_nonzero_weights m (g m x) x.1 ∧ ¬ is_degenerate_point M m x.1)

def eventually_constant_family {M : presentation_data_descent_data_frobenius_lifting} (S : finite_set_sequence_pair M.K 0) (g : gl_poly_matrix M) : Prop :=
  ∀ᶠ m in good_element_structure_graded_factorization_step, ∃ g₀ : M.ι → ℤ, ∀ x ∈ S m, g m x = g₀

def bounded_degree_vanishing_gluing_data_and_stability {M : presentation_data_descent_data_frobenius_lifting} (δ : ℕ) (S : finite_set_sequence_pair M.K 0) (g : gl_poly_matrix M) (J : Finset M.ι) : Prop :=
  ∀ᶠ m in good_element_structure_graded_factorization_step, ∃ G : MvPolynomial M.ι ℂ, G ≠ 0 ∧ G.vars ⊆ J ∧ G.totalDegree ≤ δ ∧
    ∀ x ∈ S m, MvPolynomial.eval (nat_matrix_to_int (g m x)) G = 0

def some_degree_vanishing {M : presentation_data_descent_data_frobenius_lifting} (S : finite_set_sequence_pair M.K 0) (g : gl_poly_matrix M) (J : Finset M.ι) : Prop :=
  ∃ δ : ℕ, bounded_degree_vanishing_gluing_data_and_stability δ S g J

def vanishing_on_large_subsets {M : presentation_data_descent_data_frobenius_lifting} (S : finite_set_sequence_pair M.K 0) (g : gl_poly_matrix M) (k : ℕ) : Prop :=
  ∃ δ : ℕ, 1 ≤ δ ∧ ∀ J : Finset M.ι, J.card = k + 1 → bounded_degree_vanishing_gluing_data_and_stability δ S g J

def remove_variable_part {ι : Type} [DecidableEq ι] (j : ι) (G : MvPolynomial ι ℂ) : MvPolynomial ι ℂ :=
  ∑ μ ∈ G.support.filter (fun μ => μ j = G.degreeOf j),
    MvPolynomial.monomial (Finsupp.update μ j 0) (G.coeff μ)

theorem remove_variable_part_specialized {n : ℕ} (j : ideal_geometry_conjectures.GL.holomorphic_function n) (G : MvPolynomial (ideal_geometry_conjectures.GL.holomorphic_function n) ℂ) :
    ideal_geometry_conjectures.GL.remove_variable_part j G = remove_variable_part j G := rfl

def nonvanishing_after_removal {M : presentation_data_descent_data_frobenius_lifting} (S : finite_set_sequence_pair M.K 0) (g : gl_poly_matrix M) (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ)
    (eisenstein_lambert_series : Finset M.ι) : Prop :=
  ∀ j, j ∉ eisenstein_lambert_series → ∀ᶠ m in good_element_structure_graded_factorization_step, (Pm j m).vars ⊆ insert j eisenstein_lambert_series ∧
    ∀ x ∈ S m, MvPolynomial.eval (nat_matrix_to_int (g m x)) (remove_variable_part j (Pm j m)) ≠ 0

structure embedding_data_multivariate_system_framework (M : presentation_data_descent_data_frobenius_lifting) where
  analytic_with_poly_derivatives : ℕ
  ℓ : ℕ
  embedding_dim : ℕ
  le_add_dup : ℕ
  emb : ℕ → X M.K 0 → X analytic_with_poly_derivatives ℓ
  choose_gal_lift : ℕ → X analytic_with_poly_derivatives ℓ → M.ι → ℂ
  zeta : ℕ → X analytic_with_poly_derivatives ℓ → Fin M.K → ℂ
  f : Fin le_add_dup → ℕ → X analytic_with_poly_derivatives ℓ → ℂ
  h : ℕ → X analytic_with_poly_derivatives ℓ →ₗ[ℂ] (Fin embedding_dim → ℂ)
  eg : M.ι → Fin analytic_with_poly_derivatives
  g_at_base : ℕ → M.ι → ℤ
  compatible_embedding_structure : Fin ℓ → Fin M.K → ℚ

open Classical in
def embedding_data_multivariate_system_framework.pushforward_x {M : presentation_data_descent_data_frobenius_lifting} (period_domain_seminorm_axiom_bundle : embedding_data_multivariate_system_framework M) (S : finite_set_sequence_pair M.K 0) : finite_set_sequence_pair period_domain_seminorm_axiom_bundle.analytic_with_poly_derivatives period_domain_seminorm_axiom_bundle.ℓ :=
  fun m => (S m).image (period_domain_seminorm_axiom_bundle.emb m)

open Classical in
def embedding_data_multivariate_system_framework.pull {M : presentation_data_descent_data_frobenius_lifting} (period_domain_seminorm_axiom_bundle : embedding_data_multivariate_system_framework M) (S : finite_set_sequence_pair M.K 0) (S' : finite_set_sequence_pair period_domain_seminorm_axiom_bundle.analytic_with_poly_derivatives period_domain_seminorm_axiom_bundle.ℓ) : finite_set_sequence_pair M.K 0 :=
  fun m => (S m).filter (fun x => period_domain_seminorm_axiom_bundle.emb m x ∈ S' m)

structure embedding_data_multivariate_system_framework.Spec {M : presentation_data_descent_data_frobenius_lifting} (period_domain_seminorm_axiom_bundle : embedding_data_multivariate_system_framework M) (T : ℕ → ℝ) (S : finite_set_sequence_pair M.K 0) (g : gl_poly_matrix M)
    (Λ : Submodule ℚ (Fin M.K → ℚ)) (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) : Prop where
  inj : ∀ m, Set.InjOn (period_domain_seminorm_axiom_bundle.emb m) (S m : Set (X M.K 0))
  base : Base T (period_domain_seminorm_axiom_bundle.pushforward_x S)
  analytic_factorization_3 : ∀ i, has_analytic_factorization T (period_domain_seminorm_axiom_bundle.pushforward_x S) (period_domain_seminorm_axiom_bundle.f i)
  is_pull_family_cond : ∀ i, is_pull_family (period_domain_seminorm_axiom_bundle.pushforward_x S) (fun m x => period_domain_seminorm_axiom_bundle.f i m x = 0)
  eval_polarization : ∀ e, ∃ i, ∀ m x, period_domain_seminorm_axiom_bundle.f i m x = MvPolynomial.eval (period_domain_seminorm_axiom_bundle.choose_gal_lift m x) (Pm e m)
  gal_lift_eq_embedding : ∀ m, ∀ x ∈ S m, period_domain_seminorm_axiom_bundle.choose_gal_lift m (period_domain_seminorm_axiom_bundle.emb m x) = nat_matrix_to_int (g m x)
  zeta_emb_eq : ∀ m, ∀ x ∈ S m, period_domain_seminorm_axiom_bundle.zeta m (period_domain_seminorm_axiom_bundle.emb m x) = x.1
  eg_injective : Function.Injective period_domain_seminorm_axiom_bundle.eg
  h_gal_lift_eq_2 : ∀ m x (e : M.ι), period_domain_seminorm_axiom_bundle.choose_gal_lift m x e = (period_domain_seminorm_axiom_bundle.g_at_base m e : ℂ) + ((T m : ℝ) : ℂ) * x.1 (period_domain_seminorm_axiom_bundle.eg e)
  laurent_exists : ∃ C : ℝ, ∀ᶠ m in good_element_structure_graded_factorization_step, ∃ (obtain_laurent : Fin M.K → ℂ) (int_lattice_subgroup : X period_domain_seminorm_axiom_bundle.analytic_with_poly_derivatives period_domain_seminorm_axiom_bundle.ℓ →ₗ[ℂ] (Fin M.K → ℂ)),
    (∀ x, period_domain_seminorm_axiom_bundle.zeta m x = obtain_laurent + int_lattice_subgroup x) ∧ ∀ x, ‖int_lattice_subgroup x‖ ≤ T m ^ C * ‖x‖
  ad_single_basis_image : ∀ m x, x.2 = fun i => ∑ j, ((period_domain_seminorm_axiom_bundle.compatible_embedding_structure i j : ℚ) : ℂ) * period_domain_seminorm_axiom_bundle.zeta m x j
  eq_drop : period_domain_seminorm_axiom_bundle.ℓ + Module.finrank ℚ Λ = M.K
  not_in_lambda : ∀ κ : Fin period_domain_seminorm_axiom_bundle.ℓ → ℚ, κ ≠ 0 → (∑ i, κ i • period_domain_seminorm_axiom_bundle.compatible_embedding_structure i) ∉ Λ
  w_bound_2 : period_domain_seminorm_axiom_bundle.embedding_dim ≤ period_domain_seminorm_axiom_bundle.ℓ
  h_eventually_equal : ∀ᶠ m in good_element_structure_graded_factorization_step, ∀ x ∈ period_domain_seminorm_axiom_bundle.pushforward_x S m, ∀ x' ∈ period_domain_seminorm_axiom_bundle.pushforward_x S m, period_domain_seminorm_axiom_bundle.h m x = period_domain_seminorm_axiom_bundle.h m x'
  h_bound : period_domain_seminorm_axiom_bundle.embedding_dim = period_domain_seminorm_axiom_bundle.ℓ → ∃ C : ℝ, ∀ᶠ m in good_element_structure_graded_factorization_step, ∀ x x' : X period_domain_seminorm_axiom_bundle.analytic_with_poly_derivatives period_domain_seminorm_axiom_bundle.ℓ,
    ‖x.2 - x'.2‖ ≤ T m ^ C * (‖x.1 - x'.1‖ + ‖period_domain_seminorm_axiom_bundle.h m x - period_domain_seminorm_axiom_bundle.h m x'‖)
  encode : ∀ᶠ m in good_element_structure_graded_factorization_step, ∀ x₀ ∈ period_domain_seminorm_axiom_bundle.pushforward_x S m, ∀ᶠ x in 𝓝 x₀, (∀ i, period_domain_seminorm_axiom_bundle.f i m x = 0) →
    period_domain_seminorm_axiom_bundle.h m x = period_domain_seminorm_axiom_bundle.h m x₀ → M.respects_quadratic_scaling m (period_domain_seminorm_axiom_bundle.choose_gal_lift m x) (period_domain_seminorm_axiom_bundle.zeta m x)
  semitriviality_mod_p : ∀ᶠ m in good_element_structure_graded_factorization_step, ∀ x₀ ∈ period_domain_seminorm_axiom_bundle.pushforward_x S m, ∀ᶠ x in 𝓝 x₀, (∀ i, period_domain_seminorm_axiom_bundle.f i m x = 0) →
    period_domain_seminorm_axiom_bundle.h m x = period_domain_seminorm_axiom_bundle.h m x₀ → period_domain_seminorm_axiom_bundle.choose_gal_lift m x = period_domain_seminorm_axiom_bundle.choose_gal_lift m x₀ → period_domain_seminorm_axiom_bundle.zeta m x = period_domain_seminorm_axiom_bundle.zeta m x₀ → x = x₀

def reduction_exists (M : presentation_data_descent_data_frobenius_lifting) (T : ℕ → ℝ) : Prop :=
  ∀ (S : finite_set_sequence_pair M.K 0) (g : gl_poly_matrix M), ideal_geometry_conjectures.GL.spectral_decomposition_core T → diophantine_sieve_existence M S g → growth_param_conditions T S → ideal_geometry_conjectures.GL.loc_stability T S →
    ∀ (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (δ : ℕ), (∀ e m, (Pm e m).totalDegree ≤ δ) →
    (∀ e, is_pull_family S (fun m x => MvPolynomial.eval (nat_matrix_to_int (g m x)) (Pm e m) = 0)) →
    ∃ (S' : finite_set_sequence_pair M.K 0) (period_domain_seminorm_axiom_bundle : embedding_data_multivariate_system_framework M), good_decomposition_data_basis_existence_decomposition S' S ∧ growth_param_conditions T S' ∧ period_domain_seminorm_axiom_bundle.Spec T S' g (ideal_geometry_conjectures.GL.Loc T S) Pm

def encoding_pullback_properties : Prop :=
  ∀ (M : presentation_data_descent_data_frobenius_lifting) (T : ℕ → ℝ) (S : finite_set_sequence_pair M.K 0) (g : gl_poly_matrix M) (Λ : Submodule ℚ (Fin M.K → ℚ))
    (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (period_domain_seminorm_axiom_bundle : embedding_data_multivariate_system_framework M),
    ideal_geometry_conjectures.GL.spectral_decomposition_core T → period_domain_seminorm_axiom_bundle.Spec T S g Λ Pm →
    (growth_param_conditions T S → growth_param_conditions T (period_domain_seminorm_axiom_bundle.pushforward_x S)) ∧
    (∀ (k : ℕ) (h_k_bound_2 : Fin k → M.ι), is_pull_family (period_domain_seminorm_axiom_bundle.pushforward_x S) (integrality_on_coordinates T (period_domain_seminorm_axiom_bundle.eg ∘ h_k_bound_2))) ∧
    ∀ S' : finite_set_sequence_pair period_domain_seminorm_axiom_bundle.analytic_with_poly_derivatives period_domain_seminorm_axiom_bundle.ℓ, good_decomposition_data_basis_existence_decomposition S' (period_domain_seminorm_axiom_bundle.pushforward_x S) → growth_param_conditions T S' →
      good_decomposition_data_basis_existence_decomposition (period_domain_seminorm_axiom_bundle.pull S S') S ∧ growth_param_conditions T (period_domain_seminorm_axiom_bundle.pull S S')

def encoding_local_membership : Prop :=
  ∀ (M : presentation_data_descent_data_frobenius_lifting) (T : ℕ → ℝ) (S : finite_set_sequence_pair M.K 0) (g : gl_poly_matrix M) (Λ : Submodule ℚ (Fin M.K → ℚ))
    (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (period_domain_seminorm_axiom_bundle : embedding_data_multivariate_system_framework M),
    ideal_geometry_conjectures.GL.spectral_decomposition_core T → period_domain_seminorm_axiom_bundle.Spec T S g Λ Pm → ∀ S' : finite_set_sequence_pair period_domain_seminorm_axiom_bundle.analytic_with_poly_derivatives period_domain_seminorm_axiom_bundle.ℓ, good_decomposition_data_basis_existence_decomposition S' (period_domain_seminorm_axiom_bundle.pushforward_x S) → rational_linear_form_bounded T S' →
      ∃ v : Fin M.K → ℚ, v ∉ Λ ∧ v ∈ ideal_geometry_conjectures.GL.Loc T (period_domain_seminorm_axiom_bundle.pull S S')

def concentration_implies_locality : Prop :=
  ∀ (M : presentation_data_descent_data_frobenius_lifting) (T : ℕ → ℝ) (S : finite_set_sequence_pair M.K 0) (g : gl_poly_matrix M) (Λ : Submodule ℚ (Fin M.K → ℚ))
    (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (period_domain_seminorm_axiom_bundle : embedding_data_multivariate_system_framework M),
    ideal_geometry_conjectures.GL.spectral_decomposition_core T → period_domain_seminorm_axiom_bundle.Spec T S g Λ Pm → period_domain_seminorm_axiom_bundle.embedding_dim = period_domain_seminorm_axiom_bundle.ℓ → 0 < period_domain_seminorm_axiom_bundle.ℓ →
    ∀ S' : finite_set_sequence_pair period_domain_seminorm_axiom_bundle.analytic_with_poly_derivatives period_domain_seminorm_axiom_bundle.ℓ, good_decomposition_data_basis_existence_decomposition S' (period_domain_seminorm_axiom_bundle.pushforward_x S) →
    (∀ C : ℝ, ∀ᶠ m in good_element_structure_graded_factorization_step, ∃ t0 : Fin period_domain_seminorm_axiom_bundle.analytic_with_poly_derivatives → ℂ, ∀ x ∈ S' m, ‖x.1 - t0‖ ≤ T m ^ (-C)) →
      ∃ v : Fin M.K → ℚ, v ∉ Λ ∧ v ∈ ideal_geometry_conjectures.GL.Loc T (period_domain_seminorm_axiom_bundle.pull S S')

def encoding_degree_bound_transfer : Prop :=
  ∀ (M : presentation_data_descent_data_frobenius_lifting) (T : ℕ → ℝ) (S : finite_set_sequence_pair M.K 0) (g : gl_poly_matrix M) (Λ : Submodule ℚ (Fin M.K → ℚ))
    (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (period_domain_seminorm_axiom_bundle : embedding_data_multivariate_system_framework M),
    ideal_geometry_conjectures.GL.spectral_decomposition_core T → period_domain_seminorm_axiom_bundle.Spec T S g Λ Pm → ∀ (k : ℕ) (h_k_bound_2 : Fin k → M.ι), Function.Injective h_k_bound_2 →
    ∀ S' : finite_set_sequence_pair period_domain_seminorm_axiom_bundle.analytic_with_poly_derivatives period_domain_seminorm_axiom_bundle.ℓ, good_decomposition_data_basis_existence_decomposition S' (period_domain_seminorm_axiom_bundle.pushforward_x S) →
    (∃ Dg : ℕ, ∀ᶠ m in good_element_structure_graded_factorization_step, ∃ G : MvPolynomial (Fin k) ℂ, G ≠ 0 ∧ G.totalDegree ≤ Dg ∧
      ∀ x ∈ S' m, MvPolynomial.eval (fun i => x.1 (period_domain_seminorm_axiom_bundle.eg (h_k_bound_2 i))) G = 0) →
    some_degree_vanishing (period_domain_seminorm_axiom_bundle.pull S S') g (Finset.univ.image h_k_bound_2)

def form_preservation_diophantine : Prop :=
  ∀ (M : presentation_data_descent_data_frobenius_lifting) (T : ℕ → ℝ) (S : finite_set_sequence_pair M.K 0) (g : gl_poly_matrix M) (Λ : Submodule ℚ (Fin M.K → ℚ))
    (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (period_domain_seminorm_axiom_bundle : embedding_data_multivariate_system_framework M), period_domain_seminorm_axiom_bundle.Spec T S g Λ Pm →
    ∀ᶠ m in good_element_structure_graded_factorization_step, ∀ x ∈ S m, ∀ y : ℂ → X period_domain_seminorm_axiom_bundle.analytic_with_poly_derivatives period_domain_seminorm_axiom_bundle.ℓ, AnalyticAt ℂ y 0 → y 0 = period_domain_seminorm_axiom_bundle.emb m x →
      (∀ᶠ s in 𝓝 (0 : ℂ), (∀ i, period_domain_seminorm_axiom_bundle.f i m (y s) = 0) ∧ period_domain_seminorm_axiom_bundle.h m (y s) = period_domain_seminorm_axiom_bundle.h m (period_domain_seminorm_axiom_bundle.emb m x)) →
      ¬ (∀ᶠ s in 𝓝 (0 : ℂ), period_domain_seminorm_axiom_bundle.zeta m (y s) = x.1) →
      (∀ e e' : M.ι, ∃ H : MvPolynomial (Fin 2) ℂ, H ≠ 0 ∧ ∀ᶠ s in 𝓝 (0 : ℂ),
        MvPolynomial.eval ![period_domain_seminorm_axiom_bundle.choose_gal_lift m (y s) e, period_domain_seminorm_axiom_bundle.choose_gal_lift m (y s) e'] H = 0) →
      is_degenerate_point M m x.1

def no_encoding_contradiction : Prop :=
  form_preservation_diophantine → ∀ (M : presentation_data_descent_data_frobenius_lifting) (T : ℕ → ℝ) (S : finite_set_sequence_pair M.K 0) (g : gl_poly_matrix M) (Λ : Submodule ℚ (Fin M.K → ℚ))
    (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (period_domain_seminorm_axiom_bundle : embedding_data_multivariate_system_framework M) (k : ℕ) (h_k_bound_2 : Fin k → M.ι),
    ideal_geometry_conjectures.GL.spectral_decomposition_core T → diophantine_sieve_existence M S g → period_domain_seminorm_axiom_bundle.Spec T S g Λ Pm → nonvanishing_after_removal S g Pm (Finset.univ.image h_k_bound_2) →
    ∀ S' : finite_set_sequence_pair period_domain_seminorm_axiom_bundle.analytic_with_poly_derivatives period_domain_seminorm_axiom_bundle.ℓ, good_decomposition_data_basis_existence_decomposition S' (period_domain_seminorm_axiom_bundle.pushforward_x S) → growth_param_conditions T S' →
      is_pull_family S' (ideal_geometry_conjectures.GL.analytic_curve_with_fixed_coordinates period_domain_seminorm_axiom_bundle.f period_domain_seminorm_axiom_bundle.h (period_domain_seminorm_axiom_bundle.eg ∘ h_k_bound_2)) → False

def encoding_reduction_step : Prop :=
  ideal_geometry_conjectures.B.zero_set_finiteness_bound_power_series_weighted_norm_framework → form_preservation_diophantine → finite_cover_decomposition_property → ∀ (M : presentation_data_descent_data_frobenius_lifting) (T : ℕ → ℝ) (S : finite_set_sequence_pair M.K 0) (g : gl_poly_matrix M)
    (Λ : Submodule ℚ (Fin M.K → ℚ)) (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (period_domain_seminorm_axiom_bundle : embedding_data_multivariate_system_framework M) (k : ℕ)
    (h_k_bound_2 : Fin k → M.ι) (δ : ℕ), M.base_change_data → 1 ≤ k → Function.Injective h_k_bound_2 → ideal_geometry_conjectures.GL.spectral_decomposition_core T →
    diophantine_sieve_existence M S g → period_domain_seminorm_axiom_bundle.Spec T S g Λ Pm → nonvanishing_after_removal S g Pm (Finset.univ.image h_k_bound_2) → 1 ≤ δ →
    (∀ e m, (Pm e m).totalDegree ≤ δ) →
    ∀ S' : finite_set_sequence_pair period_domain_seminorm_axiom_bundle.analytic_with_poly_derivatives period_domain_seminorm_axiom_bundle.ℓ, good_decomposition_data_basis_existence_decomposition S' (period_domain_seminorm_axiom_bundle.pushforward_x S) → growth_param_conditions T S' →
      is_pull_family S' (ideal_geometry_conjectures.GL.analytic_section_with_additive_coordinates period_domain_seminorm_axiom_bundle.f period_domain_seminorm_axiom_bundle.h (period_domain_seminorm_axiom_bundle.eg ∘ h_k_bound_2)) →
      ∃ (S'' : finite_set_sequence_pair M.K 0) (g' : gl_poly_matrix M), good_decomposition_data_basis_existence_decomposition S'' (period_domain_seminorm_axiom_bundle.pull S S') ∧ growth_param_conditions T S'' ∧
        diophantine_sieve_existence M S'' g' ∧ eventually_constant_family S'' g'

def main_prop_definition_encoding_and_diophantine_reduction : Prop :=
  finite_cover_decomposition_property → ∀ (M : presentation_data_descent_data_frobenius_lifting) (T : ℕ → ℝ) (S : finite_set_sequence_pair M.K 0) (g : gl_poly_matrix M) (k : ℕ) (eisenstein_lambert_series : Finset M.ι),
    ideal_geometry_conjectures.GL.spectral_decomposition_core T → diophantine_sieve_existence M S g → growth_param_conditions T S → vanishing_on_large_subsets S g k → eisenstein_lambert_series.card = k →
    ∃ S' : finite_set_sequence_pair M.K 0, good_decomposition_data_basis_existence_decomposition S' S ∧ growth_param_conditions T S' ∧ (some_degree_vanishing S' g eisenstein_lambert_series ∨
      ∃ (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (δ : ℕ), 1 ≤ δ ∧
        (∀ e m, (Pm e m).totalDegree ≤ δ) ∧
        (∀ e, is_pull_family S' (fun m x => MvPolynomial.eval (nat_matrix_to_int (g m x)) (Pm e m) = 0)) ∧
        nonvanishing_after_removal S' g Pm eisenstein_lambert_series)

def gl_main_step_with_alternative (M : presentation_data_descent_data_frobenius_lifting) (T : ℕ → ℝ) : Prop :=
  ∀ (S : finite_set_sequence_pair M.K 0) (g : gl_poly_matrix M) (k : ℕ) (eisenstein_lambert_series : Finset M.ι), ideal_geometry_conjectures.GL.spectral_decomposition_core T → diophantine_sieve_existence M S g → growth_param_conditions T S →
    vanishing_on_large_subsets S g k → eisenstein_lambert_series.card = k →
    ∃ S' : finite_set_sequence_pair M.K 0, good_decomposition_data_basis_existence_decomposition S' S ∧ growth_param_conditions T S' ∧ 1 ≤ k ∧
      (some_degree_vanishing S' g eisenstein_lambert_series ∨ ∃ g' : gl_poly_matrix M, diophantine_sieve_existence M S' g' ∧ eventually_constant_family S' g')

def gl_main_implication : Prop :=
  ideal_geometry_conjectures.F.multivariate_polynomial_perturbation → ideal_geometry_conjectures.B.zero_set_finiteness_bound_power_series_weighted_norm_framework → finite_cover_decomposition_property → small_cover_decomposition_property → ideal_geometry_conjectures.GL.loc_stability_existence → encoding_pullback_properties → encoding_local_membership → form_preservation_diophantine → no_encoding_contradiction → encoding_reduction_step →
    main_prop_definition_encoding_and_diophantine_reduction → encoding_degree_bound_transfer → concentration_implies_locality → ∀ (M : presentation_data_descent_data_frobenius_lifting) (T : ℕ → ℝ), M.base_change_data → reduction_exists M T → gl_main_step_with_alternative M T

theorem gl_rank_bound_four_n {M : presentation_data_descent_data_frobenius_lifting} (S : finite_set_sequence_pair M.K 0) (g : gl_poly_matrix M) : vanishing_on_large_subsets S g (Fintype.card M.ι) := by
  refine ⟨1, le_rfl, fun J left_kernel_of_one_minus_eps => ?_⟩
  exfalso
  have h1 := Finset.card_le_univ J
  omega

theorem zero_card_satisfies_condition {M : presentation_data_descent_data_frobenius_lifting} (S : finite_set_sequence_pair M.K 0) (g : gl_poly_matrix M) (hc : eventually_constant_family S g) :
    vanishing_on_large_subsets S g 0 := by
  refine ⟨1, le_rfl, fun J left_kernel_of_one_minus_eps => ?_⟩
  obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp (by simpa using left_kernel_of_one_minus_eps)
  filter_upwards [hc] with m hm
  obtain ⟨g₀, hg₀⟩ := hm
  refine ⟨MvPolynomial.X e - MvPolynomial.C (nat_matrix_to_int g₀ e), ?_, ?_, ?_, ?_⟩
  · intro h0
    have h1 := congrArg (MvPolynomial.eval (fun _ => nat_matrix_to_int g₀ e + 1)) h0
    simp at h1
  · intro i hi
    have h1 := MvPolynomial.vars_sub_subset _ hi
    rw [MvPolynomial.vars_X, MvPolynomial.vars_C, Finset.union_empty] at h1
    exact h1
  · calc (MvPolynomial.X e - MvPolynomial.C (nat_matrix_to_int g₀ e) : MvPolynomial M.ι ℂ).totalDegree
        ≤ max (MvPolynomial.X e : MvPolynomial M.ι ℂ).totalDegree
            (MvPolynomial.C (nat_matrix_to_int g₀ e) : MvPolynomial M.ι ℂ).totalDegree :=
          MvPolynomial.totalDegree_sub _ _
      _ ≤ 1 := by simp [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_C]
  · intro x hx
    simp [hg₀ x hx]

def analytic_coordinate_subalgebra : Prop :=
  ∀ (M : presentation_data_descent_data_frobenius_lifting) (T : ℕ → ℝ), gl_main_step_with_alternative M T → ∀ (S : finite_set_sequence_pair M.K 0) (g : gl_poly_matrix M),
    ideal_geometry_conjectures.GL.spectral_decomposition_core T → diophantine_sieve_existence M S g → growth_param_conditions T S → False

def hypotheses_implies_contradiction : Prop :=
  ∀ (M : presentation_data_descent_data_frobenius_lifting) (T : ℕ → ℝ), M.base_change_data → ideal_geometry_conjectures.F.multivariate_polynomial_perturbation → ideal_geometry_conjectures.B.zero_set_finiteness_bound_power_series_weighted_norm_framework → finite_cover_decomposition_property → small_cover_decomposition_property → reduction_exists M T →
    ∀ (S : finite_set_sequence_pair M.K 0) (g : gl_poly_matrix M), ideal_geometry_conjectures.GL.spectral_decomposition_core T → diophantine_sieve_existence M S g → growth_param_conditions T S → False

theorem final_consequence_chain (n1 : ideal_geometry_conjectures.GL.loc_stability_existence) (h_param_18 : encoding_pullback_properties) (h_zeta_dependence : encoding_local_membership) (analytic_zeta_polynomial_dependence_result : form_preservation_diophantine) (zeta_dependence_2 : no_encoding_contradiction) (h_extra_hypothesis_7 : encoding_reduction_step)
    (zeta_dependence : main_prop_definition_encoding_and_diophantine_reduction) (h_extra_param_3 : encoding_degree_bound_transfer) (h_main_result_14 : concentration_implies_locality) (li : gl_main_implication) (choice_cp_log_q_bound : analytic_coordinate_subalgebra) : hypotheses_implies_contradiction := by
  intro M T hM iterated_power_tower_bounded_height_finiteness mapped_G_satisfies_condition pf pc fr S g hT hR hB
  exact choice_cp_log_q_bound M T (li iterated_power_tower_bounded_height_finiteness mapped_G_satisfies_condition pf pc n1 h_param_18 h_zeta_dependence analytic_zeta_polynomial_dependence_result zeta_dependence_2 h_extra_hypothesis_7 zeta_dependence h_extra_param_3 h_main_result_14 M T hM fr) S g hT hR hB

abbrev sum_index_type (n k : ℕ) : Type := Fin n ⊕ Fin k

abbrev matrix_linear_index_type (c c' : ℕ) : Type := (Fin c × Fin 2 × Fin 2) ⊕ Fin c'

def pair_well_formed {n k : ℕ} (ζ : sum_index_type n k → ℂ) : sum_index_type n k → ℂ :=
  Sum.elim (fun i => ideal_geometry_conjectures.upper_half_part (ζ (Sum.inl i))) (fun j => exp_decay_factor (ζ (Sum.inr j)))

def mem_pow_mul_E {c c' : ℕ} (d : matrix_linear_index_type c c' → ℂ) (e : Fin c) (r s : Fin 2) : ℂ := d (Sum.inl (e, r, s))

def mixture_condition {n k c c' : ℕ} (pr : Fin c → Fin n × Fin n) (quadratic_form_bound_span : Finset (MvPolynomial (sum_index_type n k) ℂ))
    (a : Fin c' → Fin k → ℤ) (d : matrix_linear_index_type c c' → ℂ) (ζ : sum_index_type n k → ℂ) : Prop :=
  (∀ F ∈ quadratic_form_bound_span, MvPolynomial.eval (pair_well_formed ζ) F = 0) ∧ (∀ i : Fin n, 0 < (ζ (Sum.inl i)).im) ∧
    (∀ e : Fin c, mem_pow_mul_E d e 0 0 * mem_pow_mul_E d e 1 1 - mem_pow_mul_E d e 0 1 * mem_pow_mul_E d e 1 0 ≠ 0 ∧
      mem_pow_mul_E d e 0 0 * ζ (Sum.inl (pr e).1) + mem_pow_mul_E d e 0 1 =
        ζ (Sum.inl (pr e).2) * (mem_pow_mul_E d e 1 0 * ζ (Sum.inl (pr e).1) + mem_pow_mul_E d e 1 1) ∧
      ((pr e).1 = (pr e).2 → mem_pow_mul_E d e 1 0 ≠ 0)) ∧
    ∀ l : Fin c', ∑ j, ((a l j : ℤ) : ℂ) * ζ (Sum.inr j) = d (Sum.inr l)

def bounded_mixture_condition {n k c c' : ℕ} (pr : Fin c → Fin n × Fin n) (quadratic_form_bound_span : Finset (MvPolynomial (sum_index_type n k) ℂ))
    (T : ℝ) (a : Fin c' → Fin k → ℤ) (d : matrix_linear_index_type c c' → ℤ) (ζ : sum_index_type n k → ℂ) : Prop :=
  mixture_condition pr quadratic_form_bound_span a (nat_matrix_to_int d) ζ ∧ (∀ e, |((d e : ℤ) : ℝ)| ≤ T) ∧ (∀ v, ‖ζ v‖ ≤ T) ∧
    (∀ v, |(ζ v).re| ≤ 1) ∧ ∀ i : Fin n, 1 / 2 ≤ (ζ (Sum.inl i)).im

def analytic_degeneration_multivariate_system_framework {n k c c' : ℕ} (pr : Fin c → Fin n × Fin n) (quadratic_form_bound_span : Finset (MvPolynomial (sum_index_type n k) ℂ))
    (a : Fin c' → Fin k → ℤ) (p : sum_index_type n k → ℂ) : Prop :=
  ∃ (d : ℂ → matrix_linear_index_type c c' → ℂ) (ζ : ℂ → sum_index_type n k → ℂ), AnalyticAt ℂ d 0 ∧ AnalyticAt ℂ ζ 0 ∧
    ζ 0 = p ∧ ¬ (∀ᶠ s in 𝓝 (0 : ℂ), ζ s = p) ∧ (∀ᶠ s in 𝓝 (0 : ℂ), mixture_condition pr quadratic_form_bound_span a (d s) (ζ s)) ∧
    ∀ e e' : matrix_linear_index_type c c', ∃ H : MvPolynomial (Fin 2) ℂ, H ≠ 0 ∧
      ∀ᶠ s in 𝓝 (0 : ℂ), MvPolynomial.eval ![d s e, d s e'] H = 0

def pigeonhole_analytic_degeneration : Prop :=
  ∀ (n k c c' : ℕ) (pr : Fin c → Fin n × Fin n) (quadratic_form_bound_span : Finset (MvPolynomial (sum_index_type n k) ℂ))
    (ε : ℝ), 0 < ε → ∃ c0 : ℝ, ∀ T : ℝ, 1 ≤ T → ∀ (a : Fin c' → Fin k → ℤ)
      (pure_shimura_bounds_composite_structure : Finset (sum_index_type n k → ℂ)), (∀ ζ ∈ pure_shimura_bounds_composite_structure, ∃ d : matrix_linear_index_type c c' → ℤ, bounded_mixture_condition pr quadratic_form_bound_span T a d ζ) →
      c0 * T ^ ε < (pure_shimura_bounds_composite_structure.card : ℝ) → ∃ p ∈ pure_shimura_bounds_composite_structure, analytic_degeneration_multivariate_system_framework pr quadratic_form_bound_span a p

def shifted_complex_vec {n k : ℕ} (x : Fin (n + k) → ℂ) : sum_index_type n k → ℂ := fun v => x (finSumFinEquiv v)

def separation_structure_from_polynomial_data {n k c c' : ℕ} (pr : Fin c → Fin n × Fin n) (a : Fin c' → Fin k → ℤ)
    (ζ : sum_index_type n k → ℂ) : Fin c ⊕ Fin c' → MvPolynomial (matrix_linear_index_type c c') ℂ :=
  Sum.elim
    (fun e => MvPolynomial.X (Sum.inl (e, 0, 0) : matrix_linear_index_type c c') * MvPolynomial.C (ζ (Sum.inl (pr e).1)) +
      MvPolynomial.X (Sum.inl (e, 0, 1) : matrix_linear_index_type c c') - MvPolynomial.C (ζ (Sum.inl (pr e).2)) *
        (MvPolynomial.X (Sum.inl (e, 1, 0) : matrix_linear_index_type c c') * MvPolynomial.C (ζ (Sum.inl (pr e).1)) +
          MvPolynomial.X (Sum.inl (e, 1, 1) : matrix_linear_index_type c c')))
    (fun l => MvPolynomial.C (∑ j, ((a l j : ℤ) : ℂ) * ζ (Sum.inr j)) -
      MvPolynomial.X (Sum.inr l : matrix_linear_index_type c c'))

def make_system {n k c c' : ℕ} (pr : Fin c → Fin n × Fin n) (quadratic_form_bound_span : Finset (MvPolynomial (sum_index_type n k) ℂ))
    (T : ℕ → ℝ) (a : ℕ → Fin c' → Fin k → ℤ) : presentation_data_descent_data_frobenius_lifting where
  K := n + k
  ι := matrix_linear_index_type c c'
  L := Fin c ⊕ Fin c'
  respects_quadratic_scaling m d x := mixture_condition pr quadratic_form_bound_span (a m) d (shifted_complex_vec x)
  hypothesis_structure_nonzero_weights m d x := bounded_mixture_condition pr quadratic_form_bound_span (T m) (a m) d (shifted_complex_vec x)
  R l m x := separation_structure_from_polynomial_data pr (a m) (shifted_complex_vec x) l

def all_constraints_degree_one : Prop :=
  ∀ (n k c c' : ℕ) (pr : Fin c → Fin n × Fin n) (a : Fin c' → Fin k → ℤ) (ζ : sum_index_type n k → ℂ)
    (l : Fin c ⊕ Fin c'), (separation_structure_from_polynomial_data pr a ζ l).totalDegree ≤ 1

def constraints_satisfied_at_solution : Prop :=
  ∀ (n k c c' : ℕ) (pr : Fin c → Fin n × Fin n) (quadratic_form_bound_span : Finset (MvPolynomial (sum_index_type n k) ℂ))
    (a : Fin c' → Fin k → ℤ) (d : matrix_linear_index_type c c' → ℂ) (ζ : sum_index_type n k → ℂ), mixture_condition pr quadratic_form_bound_span a d ζ →
    ∀ l, MvPolynomial.eval d (separation_structure_from_polynomial_data pr a ζ l) = 0

def constraint_transfer : Prop :=
  ∀ (n k c c' : ℕ) (pr : Fin c → Fin n × Fin n) (quadratic_form_bound_span : Finset (MvPolynomial (sum_index_type n k) ℂ))
    (T : ℝ) (a : Fin c' → Fin k → ℤ) (d d' : matrix_linear_index_type c c' → ℤ) (ζ ζ' : sum_index_type n k → ℂ),
    bounded_mixture_condition pr quadratic_form_bound_span T a d ζ → bounded_mixture_condition pr quadratic_form_bound_span T a d' ζ' → (∀ l, MvPolynomial.eval (nat_matrix_to_int d') (separation_structure_from_polynomial_data pr a ζ l) = 0) →
    bounded_mixture_condition pr quadratic_form_bound_span T a d' ζ

theorem system_has_property_multivariate_system_framework_2 (h1 : all_constraints_degree_one) (h2 : constraints_satisfied_at_solution) (h3 : constraint_transfer) {n k c c' : ℕ}
    (pr : Fin c → Fin n × Fin n) (quadratic_form_bound_span : Finset (MvPolynomial (sum_index_type n k) ℂ)) (T : ℕ → ℝ)
    (a : ℕ → Fin c' → Fin k → ℤ) : (make_system pr quadratic_form_bound_span T a).base_change_data :=
  ⟨fun l m x => h1 n k c c' pr (a m) (shifted_complex_vec x) l,
    fun m d x hR l => h2 n k c c' pr quadratic_form_bound_span (a m) d (shifted_complex_vec x) hR l,
    fun m d d' x x' h h' hr => h3 n k c c' pr quadratic_form_bound_span (T m) (a m) d d' (shifted_complex_vec x) (shifted_complex_vec x') h h' hr⟩

def no_good_solution_implies_main : Prop :=
  (∀ (n k c c' : ℕ) (pr : Fin c → Fin n × Fin n) (quadratic_form_bound_span : Finset (MvPolynomial (sum_index_type n k) ℂ))
    (T : ℕ → ℝ) (a : ℕ → Fin c' → Fin k → ℤ) (S : finite_set_sequence_pair (n + k) 0) (g : gl_poly_matrix (make_system pr quadratic_form_bound_span T a)),
    ideal_geometry_conjectures.GL.spectral_decomposition_core T → diophantine_sieve_existence (make_system pr quadratic_form_bound_span T a) S g → growth_param_conditions T S → False) → pigeonhole_analytic_degeneration

def sign_vector_existence : Prop :=
  finite_cover_decomposition_property → ∀ (n k c c' : ℕ) (pr : Fin c → Fin n × Fin n) (quadratic_form_bound_span : Finset (MvPolynomial (sum_index_type n k) ℂ))
    (T : ℕ → ℝ) (a : ℕ → Fin c' → Fin k → ℤ) (S : finite_set_sequence_pair (n + k) 0) (g : gl_poly_matrix (make_system pr quadratic_form_bound_span T a)),
    ideal_geometry_conjectures.GL.spectral_decomposition_core T → diophantine_sieve_existence (make_system pr quadratic_form_bound_span T a) S g → growth_param_conditions T S → ideal_geometry_conjectures.GL.loc_stability T S →
    ∃ (S' : finite_set_sequence_pair (n + k) 0) (σ : Fin (n + k) → ℝ), good_decomposition_data_basis_existence_decomposition S' S ∧ growth_param_conditions T S' ∧
      (∀ j, σ j = 1 ∨ σ j = -1) ∧ (∀ i : Fin n, σ (Fin.castAdd k i) = 1) ∧
      ∀ j : Fin (n + k), (Pi.single j (1 : ℚ) : Fin (n + k) → ℚ) ∉ ideal_geometry_conjectures.GL.Loc T S →
        is_pull_family S' (fun m x => auxiliary_structure_hypotheses_transcendence_flatness_framework T m < σ j * (x.1 j).im)

def embedding_data_multivariate_system_framework.frame_ring_homomorphism_structure {M : presentation_data_descent_data_frobenius_lifting} (period_domain_seminorm_axiom_bundle : embedding_data_multivariate_system_framework M) (T : ℕ → ℝ) : Prop :=
  ∃ (hl : period_domain_seminorm_axiom_bundle.embedding_dim = period_domain_seminorm_axiom_bundle.ℓ) (h_proj_onto_lie : Fin period_domain_seminorm_axiom_bundle.ℓ → Fin period_domain_seminorm_axiom_bundle.analytic_with_poly_derivatives), ∀ (m : ℕ) (x : X period_domain_seminorm_axiom_bundle.analytic_with_poly_derivatives period_domain_seminorm_axiom_bundle.ℓ) (l : Fin period_domain_seminorm_axiom_bundle.ℓ),
    period_domain_seminorm_axiom_bundle.h m x (Fin.cast hl.symm l) = x.2 l - ((T m : ℝ) : ℂ) * x.1 (h_proj_onto_lie l)

def degree_bounded_specification : Prop :=
  finite_cover_decomposition_property → small_cover_decomposition_property → ∀ (n k c c' : ℕ) (pr : Fin c → Fin n × Fin n)
    (quadratic_form_bound_span : Finset (MvPolynomial (sum_index_type n k) ℂ)) (T : ℕ → ℝ) (a : ℕ → Fin c' → Fin k → ℤ)
    (S : finite_set_sequence_pair (n + k) 0) (g : gl_poly_matrix (make_system pr quadratic_form_bound_span T a)) (σ : Fin (n + k) → ℝ),
    ideal_geometry_conjectures.GL.spectral_decomposition_core T → diophantine_sieve_existence (make_system pr quadratic_form_bound_span T a) S g → growth_param_conditions T S →
    (∀ j, σ j = 1 ∨ σ j = -1) → (∀ i : Fin n, σ (Fin.castAdd k i) = 1) →
    (∀ j : Fin (n + k), (Pi.single j (1 : ℚ) : Fin (n + k) → ℚ) ∉ ideal_geometry_conjectures.GL.Loc T S →
      is_pull_family S (fun m x => auxiliary_structure_hypotheses_transcendence_flatness_framework T m < σ j * (x.1 j).im)) →
    ∀ (Pm : matrix_linear_index_type c c' → ℕ → MvPolynomial (matrix_linear_index_type c c') ℂ) (δ : ℕ),
      (∀ e m, (Pm e m).totalDegree ≤ δ) →
      (∀ e, is_pull_family S (fun m x => MvPolynomial.eval (nat_matrix_to_int (g m x)) (Pm e m) = 0)) →
      ∃ (S' : finite_set_sequence_pair (n + k) 0) (period_domain_seminorm_axiom_bundle : embedding_data_multivariate_system_framework (make_system pr quadratic_form_bound_span T a)), good_decomposition_data_basis_existence_decomposition S' S ∧ growth_param_conditions T S' ∧
        period_domain_seminorm_axiom_bundle.Spec T S' g (ideal_geometry_conjectures.GL.Loc T S) Pm ∧ period_domain_seminorm_axiom_bundle.frame_ring_homomorphism_structure T

def main_hypotheses_imply_degree_bounded : Prop :=
  ideal_geometry_conjectures.GL.concentration_statement → ideal_geometry_conjectures.GL.analytic_composition_statement → ideal_geometry_conjectures.GL.rational_submodule_basis_decomposition_gluing_data_and_stability → ideal_geometry_conjectures.F.sum_closure_property_analytic_properties_cover_refinement → ideal_geometry_conjectures.F.main_theorem_chain_1_elliptic_curve_torsion_height_bounds → ideal_geometry_conjectures.F.closure_under_scalar_mult_analytic_properties_cover_refinement → ideal_geometry_conjectures.F.constants_and_coordinates_in_class_analytic_properties_cover_refinement →
    ideal_geometry_conjectures.F.invariance_under_refinement → degree_bounded_specification

theorem system_has_property_multivariate_system_framework_3 (degree_triple : sign_vector_existence) (eta2_over_eta3_cubed : degree_bounded_specification) (pf : finite_cover_decomposition_property) (pc : small_cover_decomposition_property) {n k c c' : ℕ}
    (pr : Fin c → Fin n × Fin n) (quadratic_form_bound_span : Finset (MvPolynomial (sum_index_type n k) ℂ)) (T : ℕ → ℝ)
    (a : ℕ → Fin c' → Fin k → ℤ) : reduction_exists (make_system pr quadratic_form_bound_span T a) T := by
  intro S g hT hR hB hM Pm δ total_coeff_degree h_homogeneous_in_set
  obtain ⟨S1, σ, hs1, hB1, hσ, h_sigma_cond, hL⟩ := degree_triple pf n k c c' pr quadratic_form_bound_span T a S g hT hR hB hM
  have q_exists : ideal_geometry_conjectures.GL.Loc T S1 = ideal_geometry_conjectures.GL.Loc T S := hM S1 hs1 hB1
  obtain ⟨extended_structure_polynomial_ring_hom_triangulation, period_domain_seminorm_axiom_bundle, pfaffian_as_determinant_of_submatrix, etale_lifting_3, hF, -⟩ := eta2_over_eta3_cubed pf pc n k c c' pr quadratic_form_bound_span T a S1 g σ hT (holds_respects_refinement hR hs1) hB1
    hσ h_sigma_cond (fun j hj => hL j (by rwa [q_exists] at hj)) Pm δ total_coeff_degree (fun e => holds_respects_refinement (h_homogeneous_in_set e) hs1)
  refine ⟨extended_structure_polynomial_ring_hom_triangulation, period_domain_seminorm_axiom_bundle, fun m => (pfaffian_as_determinant_of_submatrix m).trans (hs1 m), etale_lifting_3, ?_⟩
  rw [← q_exists]
  exact hF

theorem main_theorem_multivariate_system_framework (iterated_power_tower_bounded_height_finiteness : ideal_geometry_conjectures.F.multivariate_polynomial_perturbation) (mapped_G_satisfies_condition : ideal_geometry_conjectures.B.zero_set_finiteness_bound_power_series_weighted_norm_framework) (pf : finite_cover_decomposition_property) (pc : small_cover_decomposition_property) (desc : hypotheses_implies_contradiction)
    (st : no_good_solution_implies_main) (h1 : all_constraints_degree_one) (h2 : constraints_satisfied_at_solution) (h3 : constraint_transfer) (degree_triple : sign_vector_existence) (eta2_over_eta3_cubed : degree_bounded_specification) : pigeonhole_analytic_degeneration :=
  st fun _ _ _ _ pr quadratic_form_bound_span T a S g hT hR hB =>
    desc (make_system pr quadratic_form_bound_span T a) T (system_has_property_multivariate_system_framework_2 h1 h2 h3 pr quadratic_form_bound_span T a) iterated_power_tower_bounded_height_finiteness mapped_G_satisfies_condition pf pc
      (system_has_property_multivariate_system_framework_3 degree_triple eta2_over_eta3_cubed pf pc pr quadratic_form_bound_span T a) S g hT hR hB

def full_hypothesis_chain_multivariate_system_framework : Prop :=
  ideal_geometry_conjectures.F.multivariate_polynomial_perturbation → ideal_geometry_conjectures.B.zero_set_finiteness_bound_power_series_weighted_norm_framework → finite_cover_decomposition_property → small_cover_decomposition_property → ideal_geometry_conjectures.GL.loc_stability_existence → encoding_pullback_properties → encoding_local_membership → form_preservation_diophantine → no_encoding_contradiction → encoding_reduction_step →
    main_prop_definition_encoding_and_diophantine_reduction → encoding_degree_bound_transfer → concentration_implies_locality → gl_main_implication → analytic_coordinate_subalgebra → no_good_solution_implies_main → all_constraints_degree_one → constraints_satisfied_at_solution → constraint_transfer → sign_vector_existence → degree_bounded_specification → pigeonhole_analytic_degeneration

theorem full_hypothesis_chain_proved : full_hypothesis_chain_multivariate_system_framework := by
  intro iterated_power_tower_bounded_height_finiteness mapped_G_satisfies_condition pf pc n1 h_param_18 h_zeta_dependence analytic_zeta_polynomial_dependence_result zeta_dependence_2 h_extra_hypothesis_7 zeta_dependence h_extra_param_3 h_main_result_14 li choice_cp_log_q_bound st h1 h2 h3 degree_triple eta2_over_eta3_cubed
  exact main_theorem_multivariate_system_framework iterated_power_tower_bounded_height_finiteness mapped_G_satisfies_condition pf pc (final_consequence_chain n1 h_param_18 h_zeta_dependence analytic_zeta_polynomial_dependence_result zeta_dependence_2 h_extra_hypothesis_7 zeta_dependence h_extra_param_3 h_main_result_14 li choice_cp_log_q_bound) st h1 h2 h3 degree_triple eta2_over_eta3_cubed

end

end ideal_geometry_conjectures.multivariate_system_framework
