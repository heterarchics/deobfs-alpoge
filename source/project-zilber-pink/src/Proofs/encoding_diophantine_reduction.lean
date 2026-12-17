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

def is_degenerate_point (M : presentation_data_descent_data_frobenius_lifting) (m : ℕ) (p : Fin M.K → ℂ) : Prop :=
  ∃ d₀ : M.ι → ℤ, M.hypothesis_structure_nonzero_weights m d₀ p ∧ matrix_quadratic_form_bounds.noetherian_fiberwise_analysis.Germ (M.respects_quadratic_scaling m) d₀ p

def diophantine_sieve_existence (M : presentation_data_descent_data_frobenius_lifting) (S : finite_set_sequence_pair M.K 0) (g : gl_poly_matrix M) : Prop :=
  is_pull_family S (fun m x => M.hypothesis_structure_nonzero_weights m (g m x) x.1 ∧ ¬ is_degenerate_point M m x.1)

structure well_posed_system (M : presentation_data_descent_data_frobenius_lifting) : Prop where
  rat_to_real_matrix_zero : ∀ (m : ℕ) (d : M.ι → ℂ) (ζ : Fin M.K → ℂ), M.respects_quadratic_scaling m d ζ →
    ∀ l : M.L, MvPolynomial.eval d (M.R l m ζ) = 0
  swap : ∀ (m : ℕ) (d d' : M.ι → ℤ) (ζ ζ' : Fin M.K → ℂ), M.hypothesis_structure_nonzero_weights m d ζ → M.hypothesis_structure_nonzero_weights m d' ζ' →
    (∀ l : M.L, MvPolynomial.eval (nat_matrix_to_int d') (M.R l m ζ) = 0) → M.hypothesis_structure_nonzero_weights m d' ζ

structure encoding_data {M : presentation_data_descent_data_frobenius_lifting} (period_domain_seminorm_axiom_bundle : embedding_data_multivariate_system_framework M) (T : ℕ → ℝ) (S : finite_set_sequence_pair M.K 0) (g : gl_poly_matrix M)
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
  encode : ∀ᶠ m in good_element_structure_graded_factorization_step, ∀ x₀ ∈ period_domain_seminorm_axiom_bundle.pushforward_x S m, ∀ᶠ x in 𝓝 x₀, (∀ i, period_domain_seminorm_axiom_bundle.f i m x = 0) →
    period_domain_seminorm_axiom_bundle.h m x = period_domain_seminorm_axiom_bundle.h m x₀ → M.respects_quadratic_scaling m (period_domain_seminorm_axiom_bundle.choose_gal_lift m x) (period_domain_seminorm_axiom_bundle.zeta m x)
  semitriviality_mod_p : ∀ᶠ m in good_element_structure_graded_factorization_step, ∀ x₀ ∈ period_domain_seminorm_axiom_bundle.pushforward_x S m, ∀ᶠ x in 𝓝 x₀, (∀ i, period_domain_seminorm_axiom_bundle.f i m x = 0) →
    period_domain_seminorm_axiom_bundle.h m x = period_domain_seminorm_axiom_bundle.h m x₀ → period_domain_seminorm_axiom_bundle.choose_gal_lift m x = period_domain_seminorm_axiom_bundle.choose_gal_lift m x₀ → period_domain_seminorm_axiom_bundle.zeta m x = period_domain_seminorm_axiom_bundle.zeta m x₀ → x = x₀

def reduction_exists (M : presentation_data_descent_data_frobenius_lifting) (T : ℕ → ℝ) : Prop :=
  ∀ (S : finite_set_sequence_pair M.K 0) (g : gl_poly_matrix M), ideal_geometry_conjectures.GL.spectral_decomposition_core T → diophantine_sieve_existence M S g → growth_param_conditions T S → ideal_geometry_conjectures.GL.loc_stability T S →
    ∀ (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (δ : ℕ), (∀ e m, (Pm e m).totalDegree ≤ δ) →
    (∀ e, is_pull_family S (fun m x => MvPolynomial.eval (nat_matrix_to_int (g m x)) (Pm e m) = 0)) →
    ∃ (S' : finite_set_sequence_pair M.K 0) (period_domain_seminorm_axiom_bundle : embedding_data_multivariate_system_framework M), good_decomposition_data_basis_existence_decomposition S' S ∧ growth_param_conditions T S' ∧ encoding_data period_domain_seminorm_axiom_bundle T S' g (ideal_geometry_conjectures.GL.Loc T S) Pm

def encoding_pullback_properties : Prop :=
  ∀ (M : presentation_data_descent_data_frobenius_lifting) (T : ℕ → ℝ) (S : finite_set_sequence_pair M.K 0) (g : gl_poly_matrix M) (Λ : Submodule ℚ (Fin M.K → ℚ))
    (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (period_domain_seminorm_axiom_bundle : embedding_data_multivariate_system_framework M),
    ideal_geometry_conjectures.GL.spectral_decomposition_core T → encoding_data period_domain_seminorm_axiom_bundle T S g Λ Pm →
    (growth_param_conditions T S → growth_param_conditions T (period_domain_seminorm_axiom_bundle.pushforward_x S)) ∧
    (∀ (k : ℕ) (h_k_bound_2 : Fin k → M.ι), is_pull_family (period_domain_seminorm_axiom_bundle.pushforward_x S) (integrality_on_coordinates T (period_domain_seminorm_axiom_bundle.eg ∘ h_k_bound_2))) ∧
    ∀ S' : finite_set_sequence_pair period_domain_seminorm_axiom_bundle.analytic_with_poly_derivatives period_domain_seminorm_axiom_bundle.ℓ, good_decomposition_data_basis_existence_decomposition S' (period_domain_seminorm_axiom_bundle.pushforward_x S) → growth_param_conditions T S' →
      good_decomposition_data_basis_existence_decomposition (period_domain_seminorm_axiom_bundle.pull S S') S ∧ growth_param_conditions T (period_domain_seminorm_axiom_bundle.pull S S')

def encoding_local_membership : Prop :=
  ∀ (M : presentation_data_descent_data_frobenius_lifting) (T : ℕ → ℝ) (S : finite_set_sequence_pair M.K 0) (g : gl_poly_matrix M) (Λ : Submodule ℚ (Fin M.K → ℚ))
    (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (period_domain_seminorm_axiom_bundle : embedding_data_multivariate_system_framework M),
    ideal_geometry_conjectures.GL.spectral_decomposition_core T → encoding_data period_domain_seminorm_axiom_bundle T S g Λ Pm → ∀ S' : finite_set_sequence_pair period_domain_seminorm_axiom_bundle.analytic_with_poly_derivatives period_domain_seminorm_axiom_bundle.ℓ, good_decomposition_data_basis_existence_decomposition S' (period_domain_seminorm_axiom_bundle.pushforward_x S) → rational_linear_form_bounded T S' →
      ∃ v : Fin M.K → ℚ, v ∉ Λ ∧ v ∈ ideal_geometry_conjectures.GL.Loc T (period_domain_seminorm_axiom_bundle.pull S S')

def encoding_degree_bound_transfer : Prop :=
  ∀ (M : presentation_data_descent_data_frobenius_lifting) (T : ℕ → ℝ) (S : finite_set_sequence_pair M.K 0) (g : gl_poly_matrix M) (Λ : Submodule ℚ (Fin M.K → ℚ))
    (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (period_domain_seminorm_axiom_bundle : embedding_data_multivariate_system_framework M),
    ideal_geometry_conjectures.GL.spectral_decomposition_core T → encoding_data period_domain_seminorm_axiom_bundle T S g Λ Pm → ∀ (k : ℕ) (h_k_bound_2 : Fin k → M.ι), Function.Injective h_k_bound_2 →
    ∀ S' : finite_set_sequence_pair period_domain_seminorm_axiom_bundle.analytic_with_poly_derivatives period_domain_seminorm_axiom_bundle.ℓ, good_decomposition_data_basis_existence_decomposition S' (period_domain_seminorm_axiom_bundle.pushforward_x S) →
    (∃ Dg : ℕ, ∀ᶠ m in good_element_structure_graded_factorization_step, ∃ G : MvPolynomial (Fin k) ℂ, G ≠ 0 ∧ G.totalDegree ≤ Dg ∧
      ∀ x ∈ S' m, MvPolynomial.eval (fun i => x.1 (period_domain_seminorm_axiom_bundle.eg (h_k_bound_2 i))) G = 0) →
    some_degree_vanishing (period_domain_seminorm_axiom_bundle.pull S S') g (Finset.univ.image h_k_bound_2)

def form_preservation_diophantine : Prop :=
  ∀ (M : presentation_data_descent_data_frobenius_lifting) (T : ℕ → ℝ) (S : finite_set_sequence_pair M.K 0) (g : gl_poly_matrix M) (Λ : Submodule ℚ (Fin M.K → ℚ))
    (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (period_domain_seminorm_axiom_bundle : embedding_data_multivariate_system_framework M), encoding_data period_domain_seminorm_axiom_bundle T S g Λ Pm →
    ∀ᶠ m in good_element_structure_graded_factorization_step, ∀ x ∈ S m, M.hypothesis_structure_nonzero_weights m (g m x) x.1 → ∀ y : ℂ → X period_domain_seminorm_axiom_bundle.analytic_with_poly_derivatives period_domain_seminorm_axiom_bundle.ℓ, AnalyticAt ℂ y 0 → y 0 = period_domain_seminorm_axiom_bundle.emb m x →
      (∀ᶠ s in 𝓝 (0 : ℂ), (∀ i, period_domain_seminorm_axiom_bundle.f i m (y s) = 0) ∧ period_domain_seminorm_axiom_bundle.h m (y s) = period_domain_seminorm_axiom_bundle.h m (period_domain_seminorm_axiom_bundle.emb m x)) →
      ¬ (∀ᶠ s in 𝓝 (0 : ℂ), period_domain_seminorm_axiom_bundle.zeta m (y s) = x.1) →
      (∀ e e' : M.ι, ∃ H : MvPolynomial (Fin 2) ℂ, H ≠ 0 ∧ ∀ᶠ s in 𝓝 (0 : ℂ),
        MvPolynomial.eval ![period_domain_seminorm_axiom_bundle.choose_gal_lift m (y s) e, period_domain_seminorm_axiom_bundle.choose_gal_lift m (y s) e'] H = 0) →
      is_degenerate_point M m x.1

def no_encoding_contradiction : Prop :=
  form_preservation_diophantine → ∀ (M : presentation_data_descent_data_frobenius_lifting) (T : ℕ → ℝ) (S : finite_set_sequence_pair M.K 0) (g : gl_poly_matrix M) (Λ : Submodule ℚ (Fin M.K → ℚ))
    (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (period_domain_seminorm_axiom_bundle : embedding_data_multivariate_system_framework M) (k : ℕ) (h_k_bound_2 : Fin k → M.ι),
    ideal_geometry_conjectures.GL.spectral_decomposition_core T → diophantine_sieve_existence M S g → encoding_data period_domain_seminorm_axiom_bundle T S g Λ Pm → nonvanishing_after_removal S g Pm (Finset.univ.image h_k_bound_2) →
    ∀ S' : finite_set_sequence_pair period_domain_seminorm_axiom_bundle.analytic_with_poly_derivatives period_domain_seminorm_axiom_bundle.ℓ, good_decomposition_data_basis_existence_decomposition S' (period_domain_seminorm_axiom_bundle.pushforward_x S) → growth_param_conditions T S' →
      is_pull_family S' (ideal_geometry_conjectures.GL.analytic_curve_with_fixed_coordinates period_domain_seminorm_axiom_bundle.f period_domain_seminorm_axiom_bundle.h (period_domain_seminorm_axiom_bundle.eg ∘ h_k_bound_2)) → False

def encoding_reduction_step : Prop :=
  ideal_geometry_conjectures.B.zero_set_finiteness_bound_power_series_weighted_norm_framework → form_preservation_diophantine → finite_cover_decomposition_property → ∀ (M : presentation_data_descent_data_frobenius_lifting) (T : ℕ → ℝ) (S : finite_set_sequence_pair M.K 0) (g : gl_poly_matrix M)
    (Λ : Submodule ℚ (Fin M.K → ℚ)) (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (period_domain_seminorm_axiom_bundle : embedding_data_multivariate_system_framework M) (k : ℕ)
    (h_k_bound_2 : Fin k → M.ι) (δ : ℕ), well_posed_system M → 1 ≤ k → Function.Injective h_k_bound_2 → ideal_geometry_conjectures.GL.spectral_decomposition_core T →
    diophantine_sieve_existence M S g → encoding_data period_domain_seminorm_axiom_bundle T S g Λ Pm → nonvanishing_after_removal S g Pm (Finset.univ.image h_k_bound_2) → 1 ≤ δ →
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

section frame

variable {M : presentation_data_descent_data_frobenius_lifting} {T : ℕ → ℝ} {S : finite_set_sequence_pair M.K 0} {g : gl_poly_matrix M}
  {Λ : Submodule ℚ (Fin M.K → ℚ)} {Pm : M.ι → ℕ → MvPolynomial M.ι ℂ} {period_domain_seminorm_axiom_bundle : embedding_data_multivariate_system_framework M}

theorem image_card_eq (hF : encoding_data period_domain_seminorm_axiom_bundle T S g Λ Pm) (m : ℕ) : (period_domain_seminorm_axiom_bundle.pushforward_x S m).card = (S m).card := by
  classical
  unfold embedding_data_multivariate_system_framework.pushforward_x
  convert Finset.card_image_of_injOn (hF.inj m)

theorem g_component_formula (hF : encoding_data period_domain_seminorm_axiom_bundle T S g Λ Pm) {m : ℕ} {x : X M.K 0} (hx : x ∈ S m) (e : M.ι) :
    nat_matrix_to_int (g m x) e = (period_domain_seminorm_axiom_bundle.g_at_base m e : ℂ) + ((T m : ℝ) : ℂ) * (period_domain_seminorm_axiom_bundle.emb m x).1 (period_domain_seminorm_axiom_bundle.eg e) := by
  rw [← hF.gal_lift_eq_embedding m x hx]
  exact hF.h_gal_lift_eq_2 m _ e

theorem emb_second_component_formula (hF : encoding_data period_domain_seminorm_axiom_bundle T S g Λ Pm) {m : ℕ} {x : X M.K 0} (hx : x ∈ S m) (i : Fin period_domain_seminorm_axiom_bundle.ℓ) :
    (period_domain_seminorm_axiom_bundle.emb m x).2 i = ∑ j, ((period_domain_seminorm_axiom_bundle.compatible_embedding_structure i j : ℚ) : ℂ) * x.1 j := by
  rw [hF.ad_single_basis_image m (period_domain_seminorm_axiom_bundle.emb m x), hF.zeta_emb_eq m x hx]

end frame

theorem reduction_preserves_structure_result : encoding_pullback_properties := by
  intro M T S g Λ Pm period_domain_seminorm_axiom_bundle hT hF
  refine ⟨fun hB => ?_, fun k h_k_bound_2 => ?_, fun S' hS' hB' =>
    ⟨fun m x hx => (pull_membership_iff_analytic_linear_factor_bounds.mp hx).1, ?_⟩⟩
  · obtain ⟨η, hη, h⟩ := hB
    refine ⟨η, hη, h.mono fun m hm => ?_⟩
    rw [image_card_eq hF m]
    exact hm
  · refine Filter.Eventually.of_forall fun m y hy => ?_
    obtain ⟨x, hx, rfl⟩ := image_membership_iff_analytic_linear_factor_bounds.mp hy
    intro i
    refine ⟨g m x (h_k_bound_2 i) - period_domain_seminorm_axiom_bundle.g_at_base m (h_k_bound_2 i), ?_⟩
    have h1 := g_component_formula hF hx (h_k_bound_2 i)
    have h2 : nat_matrix_to_int (g m x) (h_k_bound_2 i) = ((g m x (h_k_bound_2 i) : ℤ) : ℂ) := rfl
    rw [h2] at h1
    simp only [Function.comp_apply]
    push_cast
    linear_combination -h1
  · obtain ⟨η, hη, h⟩ := hB'
    refine ⟨η, hη, h.mono fun m hm => hm.trans ?_⟩
    exact_mod_cast pull_card_lower_bound hS' m

theorem locality_transfer_result : encoding_local_membership := by
  intro M T S g Λ Pm period_domain_seminorm_axiom_bundle hT hF S' hS' hW
  obtain ⟨κ, hκ, hw⟩ := hW
  refine ⟨∑ i, κ i • period_domain_seminorm_axiom_bundle.compatible_embedding_structure i, hF.not_in_lambda κ hκ, ?_⟩
  rw [local_diophantine_approximation_char]
  intro η hη
  refine ⟨4 / η ^ 2, ?_⟩
  filter_upwards [hw] with m hm
  obtain ⟨c, hc⟩ := hm
  refine ⟨c, fun x hx => ?_⟩
  obtain ⟨hxS, analytic_linear_factor_bound⟩ := pull_membership_iff_analytic_linear_factor_bounds.mp hx
  have e1 : (∑ i, ((κ i : ℚ) : ℂ) * (period_domain_seminorm_axiom_bundle.emb m x).2 i) =
      ∑ j, (((∑ i, κ i • period_domain_seminorm_axiom_bundle.compatible_embedding_structure i) j : ℚ) : ℂ) * x.1 j := by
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
  intro M T S g Λ Pm period_domain_seminorm_axiom_bundle hT hF k h_k_bound_2 left_kernel_of_one_minus_eps S' hS' hrel
  obtain ⟨Dg, hG⟩ := hrel
  refine ⟨Dg, ?_⟩
  filter_upwards [hG] with m hm
  obtain ⟨G, h_min_spec, h_log_height_bound_11, h_last_component_5⟩ := hm
  have hTm : ((T m : ℝ) : ℂ) ≠ 0 := by
    have h1 := hT.2 m
    exact_mod_cast (by linarith : T m ≠ 0)
  let σ : Fin k → MvPolynomial M.ι ℂ := fun i =>
    (MvPolynomial.X (h_k_bound_2 i) - MvPolynomial.C ((period_domain_seminorm_axiom_bundle.g_at_base m (h_k_bound_2 i) : ℤ) : ℂ)) *
      MvPolynomial.C (((T m : ℝ) : ℂ)⁻¹)
  have hσ : ∀ (a : M.ι → ℂ) (i : Fin k),
      MvPolynomial.eval a (σ i) = (a (h_k_bound_2 i) - ((period_domain_seminorm_axiom_bundle.g_at_base m (h_k_bound_2 i) : ℤ) : ℂ)) * ((T m : ℝ) : ℂ)⁻¹ := by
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
    have h1 := congrArg (MvPolynomial.eval (Function.extend h_k_bound_2
      (fun i => ((period_domain_seminorm_axiom_bundle.g_at_base m (h_k_bound_2 i) : ℤ) : ℂ) + ((T m : ℝ) : ℂ) * b i) 0)) h0
    rw [eval_bind_one_composition, map_zero] at h1
    rw [map_zero, ← h1]
    refine congrArg (fun a => MvPolynomial.eval a G) (funext fun i => ?_)
    rw [hσ, left_kernel_of_one_minus_eps.extend_apply, hcan]
  · intro v boolean_component_weight
    have h1 := MvPolynomial.vars_bind₁ σ G boolean_component_weight
    rw [Finset.mem_biUnion] at h1
    obtain ⟨i, -, hi⟩ := h1
    have h2 := linear_factor_vars_subset_analytic_linear_factor_bounds (h_k_bound_2 i) _ _ hi
    rw [Finset.mem_singleton] at h2
    rw [h2]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  · exact (bind_one_degree_bound_analytic_linear_factor_bounds σ (fun i => linear_factor_degree_le_one _ _ _) G).trans h_log_height_bound_11
  · intro x hx
    obtain ⟨hxS, analytic_linear_factor_bound⟩ := pull_membership_iff_analytic_linear_factor_bounds.mp hx
    rw [eval_bind_one_composition, ← h_last_component_5 _ analytic_linear_factor_bound]
    refine congrArg (fun a => MvPolynomial.eval a G) (funext fun i => ?_)
    rw [hσ, g_component_formula hF hxS, hcan]

theorem analytic_zeta_polynomial_dependence_holds : form_preservation_diophantine := by
  intro M T S g Λ Pm period_domain_seminorm_axiom_bundle hF
  obtain ⟨C, hz⟩ := hF.laurent_exists
  filter_upwards [hF.encode, hz] with m h_range_encard obtain_decomp
  obtain ⟨obtain_laurent, int_lattice_subgroup, hζ, -⟩ := obtain_decomp
  intro x hx hgd y hy hy0 homogeneous_form_eval_diophantine_approximation_main_2 hnc hH
  have hx' : period_domain_seminorm_axiom_bundle.emb m x ∈ period_domain_seminorm_axiom_bundle.pushforward_x S m := Finset.mem_image_of_mem _ hx
  have ht : Tendsto y (𝓝 0) (𝓝 (period_domain_seminorm_axiom_bundle.emb m x)) := by
    rw [← hy0]
    exact hy.continuousAt.tendsto
  refine ⟨g m x, hgd, fun s => period_domain_seminorm_axiom_bundle.choose_gal_lift m (y s), fun s => period_domain_seminorm_axiom_bundle.zeta m (y s), ?_, ?_, ?_, ?_, hnc, ?_, hH⟩
  · refine AnalyticAt.pi fun e => ?_
    have e1 : (fun s => period_domain_seminorm_axiom_bundle.choose_gal_lift m (y s) e) = fun s =>
        (period_domain_seminorm_axiom_bundle.g_at_base m e : ℂ) + ((T m : ℝ) : ℂ) * (y s).1 (period_domain_seminorm_axiom_bundle.eg e) :=
      funext fun s => hF.h_gal_lift_eq_2 m _ e
    rw [e1]
    exact analyticAt_const.add (analyticAt_const.mul (analytic_component _ hy))
  · have e1 : (fun s => period_domain_seminorm_axiom_bundle.zeta m (y s)) = fun s => obtain_laurent + int_lattice_subgroup (y s) :=
      funext fun s => hζ (y s)
    rw [e1]
    exact analyticAt_const.add (analytic_comp_linear_map_analytic_linear_factor_bounds int_lattice_subgroup hy)
  · show period_domain_seminorm_axiom_bundle.zeta m (y 0) = x.1
    rw [hy0, hF.zeta_emb_eq m x hx]
  · show period_domain_seminorm_axiom_bundle.choose_gal_lift m (y 0) = nat_matrix_to_int (g m x)
    rw [hy0, hF.gal_lift_eq_embedding m x hx]
  · filter_upwards [ht.eventually (h_range_encard _ hx'), homogeneous_form_eval_diophantine_approximation_main_2] with s h1 h2
    exact h1 h2.1 h2.2

section frame

variable {M : presentation_data_descent_data_frobenius_lifting} {T : ℕ → ℝ} {S : finite_set_sequence_pair M.K 0} {g : gl_poly_matrix M}
  {Λ : Submodule ℚ (Fin M.K → ℚ)} {Pm : M.ι → ℕ → MvPolynomial M.ι ℂ} {period_domain_seminorm_axiom_bundle : embedding_data_multivariate_system_framework M}

theorem analyticAt_composed_coefficient {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] (hF : encoding_data period_domain_seminorm_axiom_bundle T S g Λ Pm)
    (m : ℕ) {u : W → X period_domain_seminorm_axiom_bundle.analytic_with_poly_derivatives period_domain_seminorm_axiom_bundle.ℓ} {w : W} (hu : AnalyticAt ℂ u w) (e : M.ι) :
    AnalyticAt ℂ (fun s => period_domain_seminorm_axiom_bundle.choose_gal_lift m (u s) e) w := by
  have exp_decay_factor : (fun s => period_domain_seminorm_axiom_bundle.choose_gal_lift m (u s) e) =
      fun s => (period_domain_seminorm_axiom_bundle.g_at_base m e : ℂ) + ((T m : ℝ) : ℂ) * (u s).1 (period_domain_seminorm_axiom_bundle.eg e) :=
    funext fun s => hF.h_gal_lift_eq_2 m _ e
  rw [exp_decay_factor]
  exact analyticAt_const.add (analyticAt_const.mul (analyticAt_fst_component _ hu))

theorem local_uniqueness_on_constraints (hF : encoding_data period_domain_seminorm_axiom_bundle T S g Λ Pm) :
    ∀ᶠ m in good_element_structure_graded_factorization_step, ∀ x ∈ S m, ∀ y : ℂ → X period_domain_seminorm_axiom_bundle.analytic_with_poly_derivatives period_domain_seminorm_axiom_bundle.ℓ, ContinuousAt y 0 → y 0 = period_domain_seminorm_axiom_bundle.emb m x →
      (∀ᶠ s in 𝓝 (0 : ℂ), (∀ i, period_domain_seminorm_axiom_bundle.f i m (y s) = 0) ∧ period_domain_seminorm_axiom_bundle.h m (y s) = period_domain_seminorm_axiom_bundle.h m (period_domain_seminorm_axiom_bundle.emb m x) ∧
        period_domain_seminorm_axiom_bundle.choose_gal_lift m (y s) = period_domain_seminorm_axiom_bundle.choose_gal_lift m (period_domain_seminorm_axiom_bundle.emb m x) ∧ period_domain_seminorm_axiom_bundle.zeta m (y s) = period_domain_seminorm_axiom_bundle.zeta m (period_domain_seminorm_axiom_bundle.emb m x)) →
      ∀ᶠ s in 𝓝 (0 : ℂ), y s = period_domain_seminorm_axiom_bundle.emb m x := by
  filter_upwards [hF.semitriviality_mod_p] with m hm
  intro x hx y hy hy0 homogeneous_form_eval_diophantine_approximation_main_2
  have hx' : period_domain_seminorm_axiom_bundle.emb m x ∈ period_domain_seminorm_axiom_bundle.pushforward_x S m := by
    unfold embedding_data_multivariate_system_framework.pushforward_x
    exact Finset.mem_image_of_mem _ hx
  have ht : Tendsto y (𝓝 0) (𝓝 (period_domain_seminorm_axiom_bundle.emb m x)) := by
    rw [← hy0]
    exact hy.tendsto
  filter_upwards [ht.eventually (hm _ hx'), homogeneous_form_eval_diophantine_approximation_main_2] with s hs1 pfaffian_as_determinant_of_submatrix
  exact hs1 pfaffian_as_determinant_of_submatrix.1 pfaffian_as_determinant_of_submatrix.2.1 pfaffian_as_determinant_of_submatrix.2.2.1 pfaffian_as_determinant_of_submatrix.2.2.2

theorem existence_of_algebraic_relation (hF : encoding_data period_domain_seminorm_axiom_bundle T S g Λ Pm) (m : ℕ) (x : X M.K 0) (hx : x ∈ S m) (k : ℕ)
    (h_k_bound_2 : Fin k → M.ι) (hinj : Function.Injective h_k_bound_2) (y : ℂ → X period_domain_seminorm_axiom_bundle.analytic_with_poly_derivatives period_domain_seminorm_axiom_bundle.ℓ)
    (v : Fin k → ℂ)
    (h_eventually_dual_zero : ∀ᶠ s in 𝓝 (0 : ℂ), (∀ i, period_domain_seminorm_axiom_bundle.f i m (y s) = 0) ∧
      ∀ i, (y s).1 (period_domain_seminorm_axiom_bundle.eg (h_k_bound_2 i)) = (period_domain_seminorm_axiom_bundle.emb m x).1 (period_domain_seminorm_axiom_bundle.eg (h_k_bound_2 i)) + s * v i)
    (hLc : ∀ j, j ∉ Finset.univ.image h_k_bound_2 → (Pm j m).vars ⊆ insert j (Finset.univ.image h_k_bound_2) ∧
      MvPolynomial.eval (nat_matrix_to_int (g m x)) (remove_variable_part j (Pm j m)) ≠ 0)
    (e : M.ι) : ∃ P : MvPolynomial (Fin 2) ℂ, P ≠ 0 ∧
      ∀ᶠ s in 𝓝 (0 : ℂ), MvPolynomial.eval ![s, period_domain_seminorm_axiom_bundle.choose_gal_lift m (y s) e] P = 0 := by
  classical
  set eisenstein_lambert_series := Finset.univ.image h_k_bound_2 with j_squared_eq_neg_one
  set c := period_domain_seminorm_axiom_bundle.choose_gal_lift m (period_domain_seminorm_axiom_bundle.emb m x) with hc
  have hcx : c = nat_matrix_to_int (g m x) := by rw [hc, hF.gal_lift_eq_embedding m x hx]
  let β : M.ι → ℂ := fun e' =>
    if h : ∃ i, h_k_bound_2 i = e' then ((T m : ℝ) : ℂ) * v h.choose else 0
  have hβ : ∀ i, β (h_k_bound_2 i) = ((T m : ℝ) : ℂ) * v i := by
    intro i
    have h : ∃ i', h_k_bound_2 i' = h_k_bound_2 i := ⟨i, rfl⟩
    simp only [β, dif_pos h]
    rw [hinj h.choose_spec]
  have left_kernel_of_one_minus_eps : ∀ᶠ s in 𝓝 (0 : ℂ), ∀ e' ∈ eisenstein_lambert_series, period_domain_seminorm_axiom_bundle.choose_gal_lift m (y s) e' = c e' + β e' * s := by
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
      obtain ⟨i0, kernel_preservation_bounded_height_polynomials_and_eigenform_existence⟩ := hF.eval_polarization e
      rw [← hs.1 i0, kernel_preservation_bounded_height_polynomials_and_eigenform_existence]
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

theorem zeta_constancy_under_negation (hF : encoding_data period_domain_seminorm_axiom_bundle T S g Λ Pm) (m : ℕ) (x : X M.K 0) (hx : x ∈ S m) (k : ℕ)
    (h_k_bound_2 : Fin k → M.ι) (hinj : Function.Injective h_k_bound_2) (Θ : (Fin k → ℂ) → X period_domain_seminorm_axiom_bundle.analytic_with_poly_derivatives period_domain_seminorm_axiom_bundle.ℓ)
    (hΘ : AnalyticAt ℂ Θ 0) (h_cast_nonneg_4 : Θ 0 = period_domain_seminorm_axiom_bundle.emb m x)
    (h_eventually_dual : ∀ᶠ v in 𝓝 (0 : Fin k → ℂ), (∀ i, period_domain_seminorm_axiom_bundle.f i m (Θ v) = 0) ∧
      period_domain_seminorm_axiom_bundle.h m (Θ v) = period_domain_seminorm_axiom_bundle.h m (period_domain_seminorm_axiom_bundle.emb m x) ∧
      ∀ i, (Θ v).1 (period_domain_seminorm_axiom_bundle.eg (h_k_bound_2 i)) = (period_domain_seminorm_axiom_bundle.emb m x).1 (period_domain_seminorm_axiom_bundle.eg (h_k_bound_2 i)) + v i)
    (hLc : ∀ j, j ∉ Finset.univ.image h_k_bound_2 → (Pm j m).vars ⊆ insert j (Finset.univ.image h_k_bound_2) ∧
      MvPolynomial.eval (nat_matrix_to_int (g m x)) (remove_variable_part j (Pm j m)) ≠ 0)
    (h_laurent_exists : ∃ (obtain_laurent : Fin M.K → ℂ) (int_lattice_subgroup : X period_domain_seminorm_axiom_bundle.analytic_with_poly_derivatives period_domain_seminorm_axiom_bundle.ℓ →ₗ[ℂ] (Fin M.K → ℂ)),
      ∀ x, period_domain_seminorm_axiom_bundle.zeta m x = obtain_laurent + int_lattice_subgroup x)
    (h_analytic_at_vanishing : ∀ y : ℂ → X period_domain_seminorm_axiom_bundle.analytic_with_poly_derivatives period_domain_seminorm_axiom_bundle.ℓ, AnalyticAt ℂ y 0 → y 0 = period_domain_seminorm_axiom_bundle.emb m x →
      (∀ᶠ s in 𝓝 (0 : ℂ), (∀ i, period_domain_seminorm_axiom_bundle.f i m (y s) = 0) ∧ period_domain_seminorm_axiom_bundle.h m (y s) = period_domain_seminorm_axiom_bundle.h m (period_domain_seminorm_axiom_bundle.emb m x)) →
      ¬ (∀ᶠ s in 𝓝 (0 : ℂ), period_domain_seminorm_axiom_bundle.zeta m (y s) = x.1) →
      (∀ e e' : M.ι, ∃ H : MvPolynomial (Fin 2) ℂ, H ≠ 0 ∧ ∀ᶠ s in 𝓝 (0 : ℂ),
        MvPolynomial.eval ![period_domain_seminorm_axiom_bundle.choose_gal_lift m (y s) e, period_domain_seminorm_axiom_bundle.choose_gal_lift m (y s) e'] H = 0) →
      is_degenerate_point M m x.1)
    (hnA : ¬ is_degenerate_point M m x.1) :
    ∀ᶠ v in 𝓝 (0 : Fin k → ℂ), period_domain_seminorm_axiom_bundle.zeta m (Θ v) = x.1 := by
  obtain ⟨obtain_laurent, int_lattice_subgroup, hζ⟩ := h_laurent_exists
  by_contra hnc
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hΘ.eventually_analyticAt.and h_eventually_dual)
  have hex : ∃ v ∈ Metric.ball (0 : Fin k → ℂ) (ε / 2), period_domain_seminorm_axiom_bundle.zeta m (Θ v) ≠ x.1 := by
    by_contra h
    push Not at h
    exact hnc (Metric.eventually_nhds_iff_ball.2 ⟨ε / 2, by linarith, h⟩)
  obtain ⟨v, boolean_component_weight, evaluation_degree_bound_weighted_homogeneity_evaluation_integrality⟩ := hex
  let y : ℂ → X period_domain_seminorm_axiom_bundle.analytic_with_poly_derivatives period_domain_seminorm_axiom_bundle.ℓ := fun s => Θ (s • v)
  have hmem : ∀ s ∈ Metric.ball (0 : ℂ) 2, s • v ∈ Metric.ball (0 : Fin k → ℂ) ε := by
    intro s hs
    rw [Metric.mem_ball, dist_zero_right] at hs boolean_component_weight ⊢
    rw [norm_smul]
    nlinarith [norm_nonneg s, norm_nonneg v]
  have hyA : ∀ s ∈ Metric.ball (0 : ℂ) 2, AnalyticAt ℂ y s := fun s hs =>
    AnalyticAt.comp (g := Θ) (f := fun s : ℂ => s • v) (hball _ (hmem s hs)).1
      (analyticAt_id.smul analyticAt_const)
  have hy0 : y 0 = period_domain_seminorm_axiom_bundle.emb m x := by simp [y, h_cast_nonneg_4]
  have h_linear_map : Tendsto (fun s : ℂ => s • v) (𝓝 0) (𝓝 0) := by
    have hc : Continuous fun s : ℂ => s • v := continuous_id.smul continuous_const
    simpa only [zero_smul] using hc.tendsto 0
  have h_eventually_dual_zero := h_linear_map.eventually h_eventually_dual
  have zero_in_ball : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 2 := Metric.mem_ball_self (by norm_num)
  apply hnA
  refine h_analytic_at_vanishing y (hyA 0 zero_in_ball) hy0 (h_eventually_dual_zero.mono fun s hs => ⟨hs.1, hs.2.1⟩) ?_ ?_
  · intro coeff_complex_height_bound
    have h_z_in_analytic : AnalyticOnNhd ℂ (fun s => period_domain_seminorm_axiom_bundle.zeta m (y s)) (Metric.ball 0 2) := by
      intro s hs
      have e : (fun s => period_domain_seminorm_axiom_bundle.zeta m (y s)) = fun s => obtain_laurent + int_lattice_subgroup (y s) := funext fun s => hζ _
      rw [e]
      exact analyticAt_const.add (analyticAt_comp_linearMap int_lattice_subgroup (hyA s hs))
    have q_exists := h_z_in_analytic.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      (convex_ball (0 : ℂ) 2).isPreconnected zero_in_ball coeff_complex_height_bound
    have h1 : (1 : ℂ) ∈ Metric.ball (0 : ℂ) 2 := by
      rw [Metric.mem_ball, dist_zero_right, norm_one]
      norm_num
    apply evaluation_degree_bound_weighted_homogeneity_evaluation_integrality
    have := q_exists h1
    simpa [y] using this
  · intro e e'
    have h_eventually_6 : ∀ᶠ s in 𝓝 (0 : ℂ), (∀ i, period_domain_seminorm_axiom_bundle.f i m (y s) = 0) ∧
        ∀ i, (y s).1 (period_domain_seminorm_axiom_bundle.eg (h_k_bound_2 i)) = (period_domain_seminorm_axiom_bundle.emb m x).1 (period_domain_seminorm_axiom_bundle.eg (h_k_bound_2 i)) + s * v i := by
      filter_upwards [h_eventually_dual_zero] with s hs
      refine ⟨hs.1, fun i => ?_⟩
      have := hs.2.2 i
      simpa [y] using this
    obtain ⟨P, hP, hPe⟩ := existence_of_algebraic_relation hF m x hx k h_k_bound_2 hinj y v h_eventually_6 hLc e
    obtain ⟨Q, hQ, hQe⟩ := existence_of_algebraic_relation hF m x hx k h_k_bound_2 hinj y v h_eventually_6 hLc e'
    exact analytic_curve_intersection (analyticAt_composed_coefficient hF m (hyA 0 zero_in_ball) e) (analyticAt_composed_coefficient hF m (hyA 0 zero_in_ball) e') hP hQ hPe hQe

theorem prime_ideal_membership_properties (hM : well_posed_system M) (hF : encoding_data period_domain_seminorm_axiom_bundle T S g Λ Pm) (m : ℕ) (x : X M.K 0) (hx : x ∈ S m)
    (k : ℕ) (h_k_bound_2 : Fin k → M.ι) (hinj : Function.Injective h_k_bound_2) (hTm : T m ≠ 0)
    (Θ : (Fin k → ℂ) → X period_domain_seminorm_axiom_bundle.analytic_with_poly_derivatives period_domain_seminorm_axiom_bundle.ℓ) (hΘ : AnalyticAt ℂ Θ 0) (h_cast_nonneg_4 : Θ 0 = period_domain_seminorm_axiom_bundle.emb m x)
    (h_eventually_dual : ∀ᶠ v in 𝓝 (0 : Fin k → ℂ), (∀ i, period_domain_seminorm_axiom_bundle.f i m (Θ v) = 0) ∧
      period_domain_seminorm_axiom_bundle.h m (Θ v) = period_domain_seminorm_axiom_bundle.h m (period_domain_seminorm_axiom_bundle.emb m x) ∧
      ∀ i, (Θ v).1 (period_domain_seminorm_axiom_bundle.eg (h_k_bound_2 i)) = (period_domain_seminorm_axiom_bundle.emb m x).1 (period_domain_seminorm_axiom_bundle.eg (h_k_bound_2 i)) + v i)
    (coeff_complex_height_bound : ∀ᶠ v in 𝓝 (0 : Fin k → ℂ), period_domain_seminorm_axiom_bundle.zeta m (Θ v) = x.1)
    (h_range_encard : ∀ᶠ x'' in 𝓝 (period_domain_seminorm_axiom_bundle.emb m x), (∀ i, period_domain_seminorm_axiom_bundle.f i m x'' = 0) →
      period_domain_seminorm_axiom_bundle.h m x'' = period_domain_seminorm_axiom_bundle.h m (period_domain_seminorm_axiom_bundle.emb m x) → M.respects_quadratic_scaling m (period_domain_seminorm_axiom_bundle.choose_gal_lift m x'') (period_domain_seminorm_axiom_bundle.zeta m x'')) :
    (vanishing_ideal_analytic_polynomial_strata (fun v => period_domain_seminorm_axiom_bundle.choose_gal_lift m (Θ v)) 0).IsPrime ∧
    (∀ e, Pm e m ∈ vanishing_ideal_analytic_polynomial_strata (fun v => period_domain_seminorm_axiom_bundle.choose_gal_lift m (Θ v)) 0) ∧
    (∀ F : MvPolynomial M.ι ℂ, F.vars ⊆ Finset.univ.image h_k_bound_2 →
      F ∈ vanishing_ideal_analytic_polynomial_strata (fun v => period_domain_seminorm_axiom_bundle.choose_gal_lift m (Θ v)) 0 → F = 0) ∧
    (∀ l, M.R l m x.1 ∈ vanishing_ideal_analytic_polynomial_strata (fun v => period_domain_seminorm_axiom_bundle.choose_gal_lift m (Θ v)) 0) ∧
    (∀ F ∈ vanishing_ideal_analytic_polynomial_strata (fun v => period_domain_seminorm_axiom_bundle.choose_gal_lift m (Θ v)) 0,
      MvPolynomial.eval (nat_matrix_to_int (g m x)) F = 0) := by
  refine ⟨vanishing_ideal_isPrime fun e => analyticAt_composed_coefficient hF m hΘ e, ?_, ?_, ?_, ?_⟩
  · intro e
    obtain ⟨i0, kernel_preservation_bounded_height_polynomials_and_eigenform_existence⟩ := hF.eval_polarization e
    rw [vanishing_ideal_mem_iff_analytic_polynomial_strata]
    filter_upwards [h_eventually_dual] with v boolean_component_weight
    show MvPolynomial.eval (period_domain_seminorm_axiom_bundle.choose_gal_lift m (Θ v)) (Pm e m) = 0
    rw [← kernel_preservation_bounded_height_polynomials_and_eigenform_existence]
    exact boolean_component_weight.1 i0
  · intro F h_f h_measurable_3
    refine vanishing_polynomial_is_zero hTm hinj (fun e => (period_domain_seminorm_axiom_bundle.g_at_base m e : ℂ)) (fun e => (period_domain_seminorm_axiom_bundle.emb m x).1 (period_domain_seminorm_axiom_bundle.eg e))
      ?_ h_f h_measurable_3
    filter_upwards [h_eventually_dual] with v boolean_component_weight
    intro i
    show period_domain_seminorm_axiom_bundle.choose_gal_lift m (Θ v) (h_k_bound_2 i) = (period_domain_seminorm_axiom_bundle.g_at_base m (h_k_bound_2 i) : ℂ) +
      ((T m : ℝ) : ℂ) * ((period_domain_seminorm_axiom_bundle.emb m x).1 (period_domain_seminorm_axiom_bundle.eg (h_k_bound_2 i)) + v i)
    rw [hF.h_gal_lift_eq_2, boolean_component_weight.2.2 i]
  · intro l
    rw [vanishing_ideal_mem_iff_analytic_polynomial_strata]
    have ht : Tendsto Θ (𝓝 0) (𝓝 (period_domain_seminorm_axiom_bundle.emb m x)) := by
      rw [← h_cast_nonneg_4]
      exact hΘ.continuousAt.tendsto
    filter_upwards [h_eventually_dual, coeff_complex_height_bound, ht.eventually h_range_encard] with v boolean_component_weight hz hA
    have hR := hM.rat_to_real_matrix_zero m _ _ (hA boolean_component_weight.1 boolean_component_weight.2.1) l
    rw [hz] at hR
    exact hR
  · intro F h_measurable_3
    have h0 : MvPolynomial.eval (period_domain_seminorm_axiom_bundle.choose_gal_lift m (Θ 0)) F = 0 := (vanishing_ideal_mem_iff_analytic_polynomial_strata.1 h_measurable_3).self_of_nhds
    rw [h_cast_nonneg_4, hF.gal_lift_eq_embedding m x hx] at h0
    exact h0

end frame

theorem no_analytic_curve_contradiction_holds : no_encoding_contradiction := by
  intro h_implication_3 M T S g Λ Pm period_domain_seminorm_axiom_bundle k h_k_bound_2 hT h_extra_50 hF hLc S' hS' h_growth_conditions_2 h_poly_comb_prop
  set eisenstein_lambert_series := Finset.univ.image h_k_bound_2 with j_squared_eq_neg_one
  have h_eventually_vars : ∀ᶠ m in good_element_structure_graded_factorization_step, ∀ j : M.ι, j ∉ eisenstein_lambert_series → ((Pm j m).vars ⊆ insert j eisenstein_lambert_series ∧
      ∀ x ∈ S m, MvPolynomial.eval (nat_matrix_to_int (g m x)) (remove_variable_part j (Pm j m)) ≠ 0) := by
    refine Filter.eventually_all.2 fun j => ?_
    by_cases hj : j ∈ eisenstein_lambert_series
    · exact Filter.Eventually.of_forall fun _ h => absurd hj h
    · exact (hLc j hj).mono fun m hm _ => hm
  obtain ⟨η, -, hcard⟩ := h_growth_conditions_2
  obtain ⟨m, h1, h2, h3, h4, h5, reduction_coordinate_height_dichotomy⟩ := ((h_implication_3 M T S g Λ Pm period_domain_seminorm_axiom_bundle hF).and (h_extra_50.and (h_eventually_vars.and
    (h_poly_comb_prop.and (hcard.and (local_uniqueness_on_constraints hF)))))).exists
  have hpos : 0 < ((S' m).card : ℝ) :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith [hT.2 m]) η) h5
  obtain ⟨x', hx'⟩ := Finset.card_pos.1 (by exact_mod_cast hpos)
  have x_prime_in_s_or_one := hS' m hx'
  unfold embedding_data_multivariate_system_framework.pushforward_x at x_prime_in_s_or_one
  obtain ⟨x, hx, hxe⟩ := Finset.mem_image.1 x_prime_in_s_or_one
  obtain ⟨y, hyA, hy0, h_directed, h_eventually_dual_zero⟩ := h4 x' hx'
  subst hxe
  have hyc : ContinuousAt y 0 := hyA.continuousAt
  set c := period_domain_seminorm_axiom_bundle.choose_gal_lift m (period_domain_seminorm_axiom_bundle.emb m x) with hc
  have hcx : c = nat_matrix_to_int (g m x) := by rw [hc, hF.gal_lift_eq_embedding m x hx]
  have h_gal_lift_eq : ∀ᶠ u in 𝓝 (0 : ℂ), ∀ e ∈ eisenstein_lambert_series, period_domain_seminorm_axiom_bundle.choose_gal_lift m (y u) e = c e := by
    filter_upwards [h_eventually_dual_zero] with u hu
    intro e he
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 he
    rw [hc, hF.h_gal_lift_eq_2, hF.h_gal_lift_eq_2]
    have := congrFun hu.2.2 i
    simp only [Function.comp] at this
    rw [this]
  have h_p_divides : ∀ e : M.ι, ∀ᶠ u in 𝓝 (0 : ℂ), period_domain_seminorm_axiom_bundle.choose_gal_lift m (y u) e = c e := by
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
      have hφc : ContinuousAt (fun u => period_domain_seminorm_axiom_bundle.choose_gal_lift m (y u) e) 0 := by
        have : (fun u => period_domain_seminorm_axiom_bundle.choose_gal_lift m (y u) e) =
            fun u => (period_domain_seminorm_axiom_bundle.g_at_base m e : ℂ) + ((T m : ℝ) : ℂ) * (y u).1 (period_domain_seminorm_axiom_bundle.eg e) :=
          funext fun u => hF.h_gal_lift_eq_2 m _ e
        rw [this]
        exact continuousAt_const.add (continuousAt_const.mul
          ((continuous_apply _).continuousAt.comp (continuous_fst.continuousAt.comp hyc)))
      have bounded_integral_power_and_root : ∀ᶠ u in 𝓝 (0 : ℂ), period_domain_seminorm_axiom_bundle.choose_gal_lift m (y u) e ∈ {a : ℂ | Q.IsRoot a} := by
        filter_upwards [h_eventually_dual_zero, h_gal_lift_eq] with u hu left_kernel_of_one_minus_eps
        obtain ⟨i0, kernel_preservation_bounded_height_polynomials_and_eigenform_existence⟩ := hF.eval_polarization e
        have h0 : MvPolynomial.eval (period_domain_seminorm_axiom_bundle.choose_gal_lift m (y u)) (Pm e m) = 0 := by
          rw [← kernel_preservation_bounded_height_polynomials_and_eigenform_existence]
          exact hu.1 i0
        show Polynomial.eval _ Q = 0
        rw [← Polynomial.coe_aeval_eq_eval, q_zero_eq, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
        rw [← h0, ← MvPolynomial.coe_aeval_eq_eval]
        apply eval_congr_of_vars_agree
        intro i hi
        rcases Finset.mem_insert.1 (vars_subset_s hi) with h | h
        · subst h
          simp
        · by_cases h_level_bound_2 : i = e
          · subst h_level_bound_2
            simp
          · simp only [if_neg h_level_bound_2, Polynomial.coe_aeval_eq_eval, Polynomial.eval_C]
            exact (left_kernel_of_one_minus_eps i h).symm
      have := continuousAt_finite_range_locally_constant hφc (Polynomial.finite_setOfPred_isRoot hQ) bounded_integral_power_and_root
      refine this.mono fun u hu => ?_
      rw [hu, hy0]
  have alg_elem_in_bot_over_alg_closed : ∀ᶠ u in 𝓝 (0 : ℂ), period_domain_seminorm_axiom_bundle.choose_gal_lift m (y u) = period_domain_seminorm_axiom_bundle.choose_gal_lift m (period_domain_seminorm_axiom_bundle.emb m x) := by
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
    rw [Filter.EventuallyEq.deriv_eq (f := fun _ => period_domain_seminorm_axiom_bundle.emb m x) h_eval_pair]
    exact deriv_const _ _
  · intro e e'
    refine ⟨MvPolynomial.X 0 - MvPolynomial.C (c e), ?_, alg_elem_in_bot_over_alg_closed.mono fun u hu => by simp [hu, hc]⟩
    intro h0
    have h1 := congrArg (MvPolynomial.eval (fun _ => c e + 1)) h0
    simp at h1

theorem proves_main_prop : main_prop_definition_encoding_and_diophantine_reduction := by
  intro finite_cover_decomp M T S g k eisenstein_lambert_series hT h_extra_50 h_growth_conditions_2 h_intro_53 hcard
  classical
  obtain ⟨δ, hδ, hrel⟩ := h_intro_53
  let proportional_homogeneous_family : M.ι → ℕ → MvPolynomial M.ι ℂ → Prop := fun j m G =>
    G ≠ 0 ∧ G.vars ⊆ insert j eisenstein_lambert_series ∧ G.totalDegree ≤ δ ∧
      ∀ x ∈ S m, MvPolynomial.eval (nat_matrix_to_int (g m x)) G = 0
  let isomorphism_data_affine_map_intertwining : M.ι → ℕ → MvPolynomial M.ι ℂ := fun j m =>
    if h : j ∉ eisenstein_lambert_series ∧ ∃ G, proportional_homogeneous_family j m G then h.2.choose else 0
  have measurable_g : ∀ j, j ∉ eisenstein_lambert_series → ∀ᶠ m in good_element_structure_graded_factorization_step, proportional_homogeneous_family j m (isomorphism_data_affine_map_intertwining j m) := by
    intro j hj
    have left_kernel_of_one_minus_eps : bounded_degree_vanishing_gluing_data_and_stability δ S g (insert j eisenstein_lambert_series) := hrel _ (by rw [Finset.card_insert_of_notMem hj, hcard])
    refine left_kernel_of_one_minus_eps.mono fun m hm => ?_
    have hh : j ∉ eisenstein_lambert_series ∧ ∃ G, proportional_homogeneous_family j m G := ⟨hj, hm⟩
    simp only [isomorphism_data_affine_map_intertwining, dif_pos hh]
    exact hh.2.choose_spec
  have total_coeff_degree : ∀ e m, (isomorphism_data_affine_map_intertwining e m).totalDegree ≤ δ := by
    intro e m
    by_cases hh : e ∉ eisenstein_lambert_series ∧ ∃ G, proportional_homogeneous_family e m G
    · simp only [isomorphism_data_affine_map_intertwining, dif_pos hh]
      exact hh.2.choose_spec.2.2.1
    · simp only [isomorphism_data_affine_map_intertwining, dif_neg hh, MvPolynomial.totalDegree_zero]
      exact Nat.zero_le _
  let F : Option M.ι → finite_set_sequence (X M.K 0) := fun o m =>
    match o with
    | none => (S m).filter fun x => ∀ j, j ∉ eisenstein_lambert_series →
        MvPolynomial.eval (nat_matrix_to_int (g m x)) (remove_variable_part j (isomorphism_data_affine_map_intertwining j m)) ≠ 0
    | some j => (S m).filter fun x => j ∉ eisenstein_lambert_series ∧
        MvPolynomial.eval (nat_matrix_to_int (g m x)) (remove_variable_part j (isomorphism_data_affine_map_intertwining j m)) = 0
  have hcov : ∀ᶠ m in good_element_structure_graded_factorization_step, ∀ x ∈ S m, ∃ o, x ∈ F o m := by
    refine Filter.Eventually.of_forall fun m x hx => ?_
    by_cases h : ∀ j, j ∉ eisenstein_lambert_series → MvPolynomial.eval (nat_matrix_to_int (g m x)) (remove_variable_part j (isomorphism_data_affine_map_intertwining j m)) ≠ 0
    · exact ⟨none, Finset.mem_filter.2 ⟨hx, h⟩⟩
    · push Not at h
      obtain ⟨j, hj, h0⟩ := h
      exact ⟨some j, Finset.mem_filter.2 ⟨hx, hj, h0⟩⟩
  obtain ⟨o, S', hsub, h_cover_bound_2, hF⟩ := finite_cover_decomp (X M.K 0) T hT.1 S (Option M.ι) F h_growth_conditions_2 hcov
  refine ⟨S', hsub, h_cover_bound_2, ?_⟩
  cases o with
  | none =>
    right
    refine ⟨isomorphism_data_affine_map_intertwining, δ, hδ, total_coeff_degree, ?_, ?_⟩
    · intro e
      by_cases he : e ∈ eisenstein_lambert_series
      · refine Filter.Eventually.of_forall fun m x _ => ?_
        have hh : ¬ (e ∉ eisenstein_lambert_series ∧ ∃ G, proportional_homogeneous_family e m G) := fun h => h.1 he
        simp only [isomorphism_data_affine_map_intertwining, dif_neg hh, map_zero]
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
      refine ⟨remove_variable_part j (isomorphism_data_affine_map_intertwining j m), decompose_j_nonzero j hm.1, ?_, (derivative_total_degree_le j _).trans hm.2.2.1,
        fun x hx => (Finset.mem_filter.1 (hF m hx)).2.2⟩
      intro i hi
      have hi' := derivative_vars_subset j _ hi
      rw [Finset.mem_erase] at hi'
      rcases Finset.mem_insert.1 (hm.2.1 hi'.2) with h | h
      · exact absurd h hi'.1
      · exact h

theorem pullback_descent_with_analytic_section_proved : encoding_reduction_step := by
  intro hC h_implication_3 finite_cover_decomp M T S g Λ Pm period_domain_seminorm_axiom_bundle k h_k_bound_2 δ hM hk hinj hT h_extra_50 hF hLc hδ total_coeff_degree S' hS' h_growth_conditions_2 h_poly_comb_prop
  classical
  set eisenstein_lambert_series := Finset.univ.image h_k_bound_2 with j_squared_eq_neg_one
  have h_eventually_vars : ∀ᶠ m in good_element_structure_graded_factorization_step, ∀ j : M.ι, j ∉ eisenstein_lambert_series → ((Pm j m).vars ⊆ insert j eisenstein_lambert_series ∧
      ∀ x ∈ S m, MvPolynomial.eval (nat_matrix_to_int (g m x)) (remove_variable_part j (Pm j m)) ≠ 0) := by
    refine Filter.eventually_all.2 fun j => ?_
    by_cases hj : j ∈ eisenstein_lambert_series
    · exact Filter.Eventually.of_forall fun _ h => absurd hj h
    · exact (hLc j hj).mono fun m hm _ => hm
  obtain ⟨C0, hz⟩ := hF.laurent_exists
  have hz' : ∀ᶠ m in good_element_structure_graded_factorization_step, ∃ (obtain_laurent : Fin M.K → ℂ) (int_lattice_subgroup : X period_domain_seminorm_axiom_bundle.analytic_with_poly_derivatives period_domain_seminorm_axiom_bundle.ℓ →ₗ[ℂ] (Fin M.K → ℂ)),
      ∀ x, period_domain_seminorm_axiom_bundle.zeta m x = obtain_laurent + int_lattice_subgroup x :=
    hz.mono fun m hm => by
      obtain ⟨obtain_laurent, int_lattice_subgroup, h1, -⟩ := hm
      exact ⟨obtain_laurent, int_lattice_subgroup, h1⟩
  let dual_map_x : ℕ → X period_domain_seminorm_axiom_bundle.analytic_with_poly_derivatives period_domain_seminorm_axiom_bundle.ℓ → (Fin k → ℂ) → X period_domain_seminorm_axiom_bundle.analytic_with_poly_derivatives period_domain_seminorm_axiom_bundle.ℓ := fun m x' =>
    if h : ideal_geometry_conjectures.GL.analytic_section_with_additive_coordinates period_domain_seminorm_axiom_bundle.f period_domain_seminorm_axiom_bundle.h (period_domain_seminorm_axiom_bundle.eg ∘ h_k_bound_2) m x' then h.choose else fun _ => x'
  let pc : ℕ → X period_domain_seminorm_axiom_bundle.analytic_with_poly_derivatives period_domain_seminorm_axiom_bundle.ℓ → Ideal (MvPolynomial M.ι ℂ) := fun m x' =>
    vanishing_ideal_analytic_polynomial_strata (fun v => period_domain_seminorm_axiom_bundle.choose_gal_lift m (dual_map_x m x' v)) 0
  have h_subseq : good_decomposition_data_basis_existence_decomposition (period_domain_seminorm_axiom_bundle.pull S S') S := fun m x hx => (Finset.mem_filter.1 hx).1
  have existence_special_eigenvector : ∀ᶠ m in good_element_structure_graded_factorization_step, ∀ x ∈ period_domain_seminorm_axiom_bundle.pull S S' m,
      (pc m (period_domain_seminorm_axiom_bundle.emb m x)).IsPrime ∧ (∀ e, Pm e m ∈ pc m (period_domain_seminorm_axiom_bundle.emb m x)) ∧
      (∀ F : MvPolynomial M.ι ℂ, F.vars ⊆ eisenstein_lambert_series → F ∈ pc m (period_domain_seminorm_axiom_bundle.emb m x) → F = 0) ∧
      (∀ l, M.R l m x.1 ∈ pc m (period_domain_seminorm_axiom_bundle.emb m x)) ∧
      (∀ F ∈ pc m (period_domain_seminorm_axiom_bundle.emb m x), MvPolynomial.eval (nat_matrix_to_int (g m x)) F = 0) := by
    filter_upwards [h_implication_3 M T S g Λ Pm period_domain_seminorm_axiom_bundle hF, h_extra_50, h_eventually_vars, h_poly_comb_prop, hF.encode, hz'] with m h1 h2 h3 h4 h5 reduction_coordinate_height_dichotomy
    intro x hx
    obtain ⟨hxS, analytic_linear_factor_bound⟩ := Finset.mem_filter.1 hx
    have valuation_integrality_spectral_2 : ideal_geometry_conjectures.GL.analytic_section_with_additive_coordinates period_domain_seminorm_axiom_bundle.f period_domain_seminorm_axiom_bundle.h (period_domain_seminorm_axiom_bundle.eg ∘ h_k_bound_2) m (period_domain_seminorm_axiom_bundle.emb m x) := h4 _ analytic_linear_factor_bound
    have hΘ : dual_map_x m (period_domain_seminorm_axiom_bundle.emb m x) = valuation_integrality_spectral_2.choose := by simp only [dual_map_x, dif_pos valuation_integrality_spectral_2]
    have hs := valuation_integrality_spectral_2.choose_spec
    rw [← hΘ] at hs
    obtain ⟨hA, h_poly_coeff_nonneg, h_remainder_13⟩ := hs
    have dual_pair_vanish : ∀ᶠ v in 𝓝 (0 : Fin k → ℂ), (∀ i, period_domain_seminorm_axiom_bundle.f i m (dual_map_x m (period_domain_seminorm_axiom_bundle.emb m x) v) = 0) ∧
        period_domain_seminorm_axiom_bundle.h m (dual_map_x m (period_domain_seminorm_axiom_bundle.emb m x) v) = period_domain_seminorm_axiom_bundle.h m (period_domain_seminorm_axiom_bundle.emb m x) ∧
        ∀ i, (dual_map_x m (period_domain_seminorm_axiom_bundle.emb m x) v).1 (period_domain_seminorm_axiom_bundle.eg (h_k_bound_2 i)) = (period_domain_seminorm_axiom_bundle.emb m x).1 (period_domain_seminorm_axiom_bundle.eg (h_k_bound_2 i)) + v i :=
      h_remainder_13.mono fun v boolean_component_weight => ⟨boolean_component_weight.1, boolean_component_weight.2.1, fun i => by
        have := congrFun boolean_component_weight.2.2 i
        simpa using this⟩
    have h_vars_subset_3 : ∀ j, j ∉ eisenstein_lambert_series → (Pm j m).vars ⊆ insert j eisenstein_lambert_series ∧
        MvPolynomial.eval (nat_matrix_to_int (g m x)) (remove_variable_part j (Pm j m)) ≠ 0 :=
      fun j hj => ⟨(h3 j hj).1, (h3 j hj).2 x hxS⟩
    have coeff_complex_height_bound := zeta_constancy_under_negation hF m x hxS k h_k_bound_2 hinj (dual_map_x m (period_domain_seminorm_axiom_bundle.emb m x)) hA h_poly_coeff_nonneg dual_pair_vanish h_vars_subset_3 reduction_coordinate_height_dichotomy
      (h1 x hxS (h2 x hxS).1) (h2 x hxS).2
    have hx' : period_domain_seminorm_axiom_bundle.emb m x ∈ period_domain_seminorm_axiom_bundle.pushforward_x S m := Finset.mem_image_of_mem _ hxS
    have hTm : T m ≠ 0 := (by linarith [hT.2 m] : (0 : ℝ) < T m).ne'
    exact prime_ideal_membership_properties hM hF m x hxS k h_k_bound_2 hinj hTm (dual_map_x m (period_domain_seminorm_axiom_bundle.emb m x)) hA h_poly_coeff_nonneg dual_pair_vanish coeff_complex_height_bound
      (h5 _ hx')
  have hne' : ∀ᶠ m in good_element_structure_graded_factorization_step, (S' m).Nonempty := by
    obtain ⟨η, -, hc⟩ := h_growth_conditions_2
    filter_upwards [hc] with m hm
    have hpos : 0 < ((S' m).card : ℝ) :=
      lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith [hT.2 m]) η) hm
    exact Finset.card_pos.1 (by exact_mod_cast hpos)
  let Ps : ℕ → Finset (Ideal (MvPolynomial M.ι ℂ)) := fun m =>
    (period_domain_seminorm_axiom_bundle.pull S S' m).image fun x => pc m (period_domain_seminorm_axiom_bundle.emb m x)
  have hcard : ∀ᶠ m in good_element_structure_graded_factorization_step, (Ps m).card ≤ δ ^ (Fintype.card M.ι) := by
    filter_upwards [existence_special_eigenvector, h_eventually_vars, hne'] with m hm hlc hnm
    obtain ⟨x', hx'⟩ := hnm
    have x_prime_in_s_or_one := hS' m hx'
    unfold embedding_data_multivariate_system_framework.pushforward_x at x_prime_in_s_or_one
    obtain ⟨x0, mem_image_witness, -⟩ := Finset.mem_image.1 x_prime_in_s_or_one
    refine prime_ideal_cardinality_bound_analytic_polynomial_strata hC eisenstein_lambert_series δ hδ (fun j => Pm j m) ?_ (Ps m) ?_
    · intro j hj
      refine ⟨?_, (hlc j hj).1, total_coeff_degree j m⟩
      intro h0
      have k_nonneg : Pm j m = 0 := h0
      apply (hlc j hj).2 x0 mem_image_witness
      rw [k_nonneg]
      simp [remove_variable_part]
    · intro P hP
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hP
      obtain ⟨hp1, hp2, hp3, -, -⟩ := hm x hx
      exact ⟨hp1, fun j _ => hp2 j, fun F h_f h_measurable_3 => hp3 F h_f h_measurable_3⟩
  set K := δ ^ (Fintype.card M.ι) with hK
  let col : ℕ → X M.K 0 → ℕ := fun m x => min ((Ps m).toList.idxOf (pc m (period_domain_seminorm_axiom_bundle.emb m x))) K
  let idempotent_projection_properties : Fin (K + 1) → finite_set_sequence (X M.K 0) := fun i m =>
    (period_domain_seminorm_axiom_bundle.pull S S' m).filter fun x => col m x = i.val
  have hcov : ∀ᶠ m in good_element_structure_graded_factorization_step, ∀ x ∈ period_domain_seminorm_axiom_bundle.pull S S' m, ∃ i, x ∈ idempotent_projection_properties i m :=
    Filter.Eventually.of_forall fun m x hx =>
      ⟨⟨col m x, Nat.lt_succ_of_le (min_le_right _ _)⟩, Finset.mem_filter.2 ⟨hx, rfl⟩⟩
  have h_growth_conditions : growth_param_conditions T (period_domain_seminorm_axiom_bundle.pull S S') := by
    obtain ⟨η, hη, hc⟩ := h_growth_conditions_2
    refine ⟨η, hη, hc.mono fun m hm => le_trans hm ?_⟩
    have hsub : S' m ⊆ (period_domain_seminorm_axiom_bundle.pull S S' m).image (period_domain_seminorm_axiom_bundle.emb m) := by
      intro x' hx'
      have x_prime_in_s_or_one := hS' m hx'
      unfold embedding_data_multivariate_system_framework.pushforward_x at x_prime_in_s_or_one
      obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.1 x_prime_in_s_or_one
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hxS, hx'⟩)
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_image_le
  obtain ⟨i, S'', hsub, h_index_bound_5, hFi⟩ :=
    finite_cover_decomp (X M.K 0) T hT.1 (period_domain_seminorm_axiom_bundle.pull S S') (Fin (K + 1)) idempotent_projection_properties h_growth_conditions hcov
  have h_eventually_nonempty : ∀ᶠ m in good_element_structure_graded_factorization_step, (S'' m).Nonempty := by
    obtain ⟨η, -, hc⟩ := h_index_bound_5
    filter_upwards [hc] with m hm
    have hpos : 0 < ((S'' m).card : ℝ) :=
      lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith [hT.2 m]) η) hm
    exact Finset.card_pos.1 (by exact_mod_cast hpos)
  let p0 : ℕ → X M.K 0 := fun m => if h : (S'' m).Nonempty then h.choose else 0
  refine ⟨S'', fun m _ => g m (p0 m), hsub, h_index_bound_5, ?_, ?_⟩
  · filter_upwards [existence_special_eigenvector, h_extra_50, hcard, h_eventually_nonempty] with m hm hR hc hn
    intro x hx
    have hp0 : p0 m ∈ S'' m := by
      simp only [p0, dif_pos hn]
      exact hn.choose_spec
    have hxP := hsub m hx
    have p0_in_filtered_set := hsub m hp0
    have hxS := h_subseq m hxP
    have h_applied_5 := h_subseq m p0_in_filtered_set
    have h_deriv_on_ratfunc : pc m (period_domain_seminorm_axiom_bundle.emb m x) ∈ (Ps m).toList :=
      Finset.mem_toList.2 (Finset.mem_image_of_mem _ hxP)
    have hm0 : pc m (period_domain_seminorm_axiom_bundle.emb m (p0 m)) ∈ (Ps m).toList :=
      Finset.mem_toList.2 (Finset.mem_image_of_mem _ p0_in_filtered_set)
    have hlt : ∀ P ∈ (Ps m).toList, (Ps m).toList.idxOf P ≤ K := fun P hP =>
      (List.idxOf_lt_length_of_mem hP).le.trans (by rw [Finset.length_toList]; exact hc)
    have c1 := (Finset.mem_filter.1 (hFi m hx)).2
    have c2 := (Finset.mem_filter.1 (hFi m hp0)).2
    simp only [col, min_eq_left (hlt _ h_deriv_on_ratfunc), min_eq_left (hlt _ hm0)] at c1 c2
    have h_c_prime_2 : pc m (period_domain_seminorm_axiom_bundle.emb m x) = pc m (period_domain_seminorm_axiom_bundle.emb m (p0 m)) :=
      (List.idxOf_inj h_deriv_on_ratfunc).1 (c1.trans c2.symm)
    obtain ⟨h_result_8, -⟩ := hR _ h_applied_5
    obtain ⟨h_rx_pair, hr_result⟩ := hR x hxS
    refine ⟨?_, hr_result⟩
    refine hM.swap m (g m x) (g m (p0 m)) x.1 (p0 m).1 h_rx_pair h_result_8 fun l => ?_
    have hmem := (hm x hxP).2.2.2.1 l
    rw [h_c_prime_2] at hmem
    exact (hm _ p0_in_filtered_set).2.2.2.2 _ hmem
  · filter_upwards [h_eventually_nonempty] with m hn
    exact ⟨g m (p0 m), fun x _ => rfl⟩

theorem diophantine_approximation_pullback {M : presentation_data_descent_data_frobenius_lifting} {T : ℕ → ℝ} {S : finite_set_sequence_pair M.K 0} {g : gl_poly_matrix M}
    {Λ : Submodule ℚ (Fin M.K → ℚ)} {Pm : M.ι → ℕ → MvPolynomial M.ι ℂ} {period_domain_seminorm_axiom_bundle : embedding_data_multivariate_system_framework M}
    (hT : ideal_geometry_conjectures.GL.spectral_decomposition_core T) (hF : encoding_data period_domain_seminorm_axiom_bundle T S g Λ Pm) (S' : finite_set_sequence_pair period_domain_seminorm_axiom_bundle.analytic_with_poly_derivatives period_domain_seminorm_axiom_bundle.ℓ)
    (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation : ∀ C : ℝ, ∀ᶠ m in good_element_structure_graded_factorization_step, ∃ t0 : Fin period_domain_seminorm_axiom_bundle.analytic_with_poly_derivatives → ℂ, ∀ x ∈ S' m, ‖x.1 - t0‖ ≤ T m ^ (-C)) :
    eventually_constant_family (period_domain_seminorm_axiom_bundle.pull S S') g := by
  filter_upwards [nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation 2, hT.1.eventually_ge_atTop 3] with m hm h3
  obtain ⟨t0, height_of_finite_family_nonneg⟩ := hm
  have h_cd_positive : 0 < T m := by linarith
  have key : ∀ x ∈ period_domain_seminorm_axiom_bundle.pull S S' m, ∀ x' ∈ period_domain_seminorm_axiom_bundle.pull S S' m, g m x = g m x' := by
    intro x hx x' hx'
    obtain ⟨h1, h2⟩ := pull_membership_iff_analytic_linear_factor_bounds.mp hx
    obtain ⟨h_coeff_eq_15, h2'⟩ := pull_membership_iff_analytic_linear_factor_bounds.mp hx'
    funext e
    have e1 := g_component_formula hF h1 e
    have e2 := g_component_formula hF h_coeff_eq_15 e
    have bound_iterated := (norm_le_pi_norm _ (period_domain_seminorm_axiom_bundle.eg e)).trans (height_of_finite_family_nonneg _ h2)
    have k_leq_R_bound := (norm_le_pi_norm _ (period_domain_seminorm_axiom_bundle.eg e)).trans (height_of_finite_family_nonneg _ h2')
    have g_inverse_lipschitz : (((g m x e - g m x' e : ℤ)) : ℂ) = ((T m : ℝ) : ℂ) *
        (((period_domain_seminorm_axiom_bundle.emb m x).1 - t0) (period_domain_seminorm_axiom_bundle.eg e) - ((period_domain_seminorm_axiom_bundle.emb m x').1 - t0) (period_domain_seminorm_axiom_bundle.eg e)) := by
      simp only [nat_matrix_to_int] at e1 e2
      simp only [Pi.sub_apply]
      push_cast
      linear_combination e1 - e2
    have eventually_property_c_at_top : T m ^ (-(2 : ℝ)) = (T m * T m)⁻¹ := by
      rw [Real.rpow_neg h_cd_positive.le, Real.rpow_two, sq]
    have card_le_two_pow_T : ‖(((g m x e - g m x' e : ℤ)) : ℂ)‖ < 1 := by
      rw [g_inverse_lipschitz, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h_cd_positive]
      have := (norm_sub_le _ _).trans (add_le_add bound_iterated k_leq_R_bound)
      rw [eventually_property_c_at_top] at this
      calc T m * _ ≤ T m * ((T m * T m)⁻¹ + (T m * T m)⁻¹) := mul_le_mul_of_nonneg_left this h_cd_positive.le
        _ = 2 / T m := by field_simp; ring
        _ < 1 := by rw [div_lt_one h_cd_positive]; linarith
    rw [Complex.norm_intCast] at card_le_two_pow_T
    have block_matrix_assembly : |g m x e - g m x' e| < 1 := by exact_mod_cast card_le_two_pow_T
    have := Int.abs_lt_one_iff.mp block_matrix_assembly
    omega
  by_cases hn : (period_domain_seminorm_axiom_bundle.pull S S' m).Nonempty
  · obtain ⟨x0, hx0⟩ := hn
    exact ⟨g m x0, fun x hx => key x hx x0 hx0⟩
  · exact ⟨0, fun x hx => absurd ⟨x, hx⟩ hn⟩

def no_good_approximation_encoding_and_diophantine_reduction (M : presentation_data_descent_data_frobenius_lifting) (T : ℕ → ℝ) : Prop :=
  ∀ (S : finite_set_sequence_pair M.K 0) (g : gl_poly_matrix M), diophantine_sieve_existence M S g → growth_param_conditions T S → eventually_constant_family S g → False

theorem indicator_energy_bound (M : presentation_data_descent_data_frobenius_lifting) (T : ℕ → ℝ) (hM : well_posed_system M) (fr : reduction_exists M T) (kill : no_good_approximation_encoding_and_diophantine_reduction M T)
    (S : finite_set_sequence_pair M.K 0) (g : gl_poly_matrix M) (eisenstein_lambert_series : Finset M.ι) (hT : ideal_geometry_conjectures.GL.spectral_decomposition_core T) (hR : diophantine_sieve_existence M S g)
    (hB : growth_param_conditions T S) (hK : vanishing_on_large_subsets S g eisenstein_lambert_series.card) :
    ∃ S' : finite_set_sequence_pair M.K 0, good_decomposition_data_basis_existence_decomposition S' S ∧ growth_param_conditions T S' ∧ some_degree_vanishing S' g eisenstein_lambert_series := by
  classical
  have pf := ideal_geometry_conjectures.F.analytic_extension_and_refinement_transfer.finite_cover_decomposition_property_holds
  obtain ⟨S1, hs1, hB1, hc1⟩ := proves_main_prop pf M T S g eisenstein_lambert_series.card eisenstein_lambert_series hT hR hB hK rfl
  have hR1 : diophantine_sieve_existence M S1 g := holds_respects_refinement hR hs1
  rcases hc1 with hrel | ⟨Pm, δ, hδ, total_coeff_degree, h_homogeneous_in_set, hlc⟩
  · exact ⟨S1, hs1, hB1, hrel⟩
  obtain ⟨group_element_matrix_bound, h_matroid_closure, integrality_adjoint_kernel, h_matroid_closure_2⟩ := ideal_geometry_conjectures.GL.gl_separation_existence.local_stability_under_furstenberg_existence M.K T S1 hB1
  have r_ge_four : diophantine_sieve_existence M group_element_matrix_bound g := holds_respects_refinement hR1 h_matroid_closure
  obtain ⟨ackermann_dominating_class, period_domain_seminorm_axiom_bundle, h_dual_pair_2, h_dual_bound, hF⟩ := fr group_element_matrix_bound g hT r_ge_four integrality_adjoint_kernel h_matroid_closure_2 Pm δ total_coeff_degree
    (fun e => holds_respects_refinement (h_homogeneous_in_set e) h_matroid_closure)
  have valuation_compat_state : diophantine_sieve_existence M ackermann_dominating_class g := holds_respects_refinement r_ge_four h_dual_pair_2
  have subset_seq_transitive : good_decomposition_data_basis_existence_decomposition ackermann_dominating_class S1 := relation_transitive_subset_sequence_equivalence_properties h_dual_pair_2 h_matroid_closure
  have h_subset_seq : good_decomposition_data_basis_existence_decomposition ackermann_dominating_class S := relation_transitive_subset_sequence_equivalence_properties subset_seq_transitive hs1
  let h_k_bound_2 : Fin eisenstein_lambert_series.card → M.ι := fun i => ((eisenstein_lambert_series.equivFin.symm i : eisenstein_lambert_series) : M.ι)
  have hJi : Function.Injective h_k_bound_2 := Subtype.val_injective.comp eisenstein_lambert_series.equivFin.symm.injective
  have h_image_eq_series : Finset.univ.image h_k_bound_2 = eisenstein_lambert_series := by
    ext e
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      exact (eisenstein_lambert_series.equivFin.symm i).2
    · intro he
      exact ⟨eisenstein_lambert_series.equivFin ⟨e, he⟩, by simp [h_k_bound_2]⟩
  have h_nonvanishing_14 : nonvanishing_after_removal ackermann_dominating_class g Pm (Finset.univ.image h_k_bound_2) := by
    rw [h_image_eq_series]
    exact relation_preserved_under_substructure hlc subset_seq_transitive
  obtain ⟨hb_ne_zero, hInt, pullback_pos_def_instance⟩ := reduction_preserves_structure_result M T ackermann_dominating_class g (ideal_geometry_conjectures.GL.Loc T group_element_matrix_bound) Pm period_domain_seminorm_axiom_bundle hT hF
  obtain ⟨S', hs', hB', hex⟩ := ideal_geometry_conjectures.transcendental_integrability.main_dichotomy_holds period_domain_seminorm_axiom_bundle.analytic_with_poly_derivatives period_domain_seminorm_axiom_bundle.ℓ period_domain_seminorm_axiom_bundle.le_add_dup period_domain_seminorm_axiom_bundle.embedding_dim eisenstein_lambert_series.card T hT.1
    (period_domain_seminorm_axiom_bundle.pushforward_x ackermann_dominating_class) (hb_ne_zero h_dual_bound)
    hF.base period_domain_seminorm_axiom_bundle.f hF.analytic_factorization_3 hF.is_pull_family_cond period_domain_seminorm_axiom_bundle.h hF.w_bound_2 (period_domain_seminorm_axiom_bundle.eg ∘ h_k_bound_2) (hF.eg_injective.comp hJi)
    (hInt eisenstein_lambert_series.card h_k_bound_2)
  obtain ⟨hps, h_not_in_ball⟩ := pullback_pos_def_instance S' hs' hB'
  have hpS : good_decomposition_data_basis_existence_decomposition (period_domain_seminorm_axiom_bundle.pull ackermann_dominating_class S') S := relation_transitive_subset_sequence_equivalence_properties hps h_subset_seq
  rcases hex with hw | ⟨from_membership, hrel⟩ | ⟨-, -, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation⟩ | h4 | ⟨from_membership, h5⟩
  · obtain ⟨v, v_none_eq_x, boolean_component_weight⟩ := locality_transfer_result M T ackermann_dominating_class g (ideal_geometry_conjectures.GL.Loc T group_element_matrix_bound) Pm period_domain_seminorm_axiom_bundle hT hF S' hs' hw
    rw [h_matroid_closure_2 _ (relation_transitive_subset_sequence_equivalence_properties hps h_dual_pair_2) h_not_in_ball] at boolean_component_weight
    exact (v_none_eq_x boolean_component_weight).elim
  · refine ⟨period_domain_seminorm_axiom_bundle.pull ackermann_dominating_class S', hpS, h_not_in_ball, ?_⟩
    have h2 := pullback_polynomial_vanishing_result M T ackermann_dominating_class g (ideal_geometry_conjectures.GL.Loc T group_element_matrix_bound) Pm period_domain_seminorm_axiom_bundle hT hF eisenstein_lambert_series.card h_k_bound_2 hJi S' hs' hrel
    rwa [h_image_eq_series] at h2
  · exact (kill _ g (holds_respects_refinement hR hpS) h_not_in_ball (diophantine_approximation_pullback hT hF S' nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation)).elim
  · exact (no_analytic_curve_contradiction_holds analytic_zeta_polynomial_dependence_holds M T ackermann_dominating_class g (ideal_geometry_conjectures.GL.Loc T group_element_matrix_bound) Pm period_domain_seminorm_axiom_bundle eisenstein_lambert_series.card h_k_bound_2 hT valuation_compat_state hF h_nonvanishing_14 S' hs'
      hB' h4).elim
  · obtain ⟨S'', g', -, h_support_condition, hR'', hC''⟩ := pullback_descent_with_analytic_section_proved ideal_geometry_conjectures.B.good_configuration_one_point_action_gl_transform.zero_set_finiteness_bound_algebraic_closure_finiteness analytic_zeta_polynomial_dependence_holds pf M T ackermann_dominating_class
      g (ideal_geometry_conjectures.GL.Loc T group_element_matrix_bound) Pm period_domain_seminorm_axiom_bundle eisenstein_lambert_series.card h_k_bound_2 δ hM from_membership hJi hT valuation_compat_state hF h_nonvanishing_14 hδ total_coeff_degree S' hs' hB' h5
    exact (kill S'' g' hR'' h_support_condition hC'').elim

theorem hensel_lemma_style (M : presentation_data_descent_data_frobenius_lifting) (T : ℕ → ℝ) (hM : well_posed_system M) (fr : reduction_exists M T) (kill : no_good_approximation_encoding_and_diophantine_reduction M T)
    (S : finite_set_sequence_pair M.K 0) (g : gl_poly_matrix M) (hT : ideal_geometry_conjectures.GL.spectral_decomposition_core T) (hR : diophantine_sieve_existence M S g) (hB : growth_param_conditions T S) : False := by
  classical
  have key : ∀ (k : ℕ) (S : finite_set_sequence_pair M.K 0), diophantine_sieve_existence M S g → growth_param_conditions T S → vanishing_on_large_subsets S g k → False := by
    intro k
    induction k with
    | zero =>
      intro S hR hB hK
      obtain ⟨S', -, hB', h⟩ := indicator_energy_bound M T hM fr kill S g ∅ hT hR hB hK
      exact growth_bound_contradiction hT hB' h
    | succ k ih =>
      intro S hR hB hK
      have step : ∀ 𝒥 : Finset (Finset M.ι), (∀ J ∈ 𝒥, J.card = k + 1) →
          ∃ (S' : finite_set_sequence_pair M.K 0) (δ : ℕ), good_decomposition_data_basis_existence_decomposition S' S ∧ growth_param_conditions T S' ∧ 1 ≤ δ ∧
            ∀ J ∈ 𝒥, bounded_degree_vanishing_gluing_data_and_stability δ S' g J := by
        intro 𝒥
        refine Finset.induction_on 𝒥 ?_ ?_
        · intro _
          exact ⟨S, 1, reflexivity_of_refinement S, hB, le_rfl, by simp⟩
        · intro J h_j_2 _ ih2 hc
          obtain ⟨S1, intermediate_field_witness, hs1, hB1, hδ1, hr1⟩ :=
            ih2 (fun J' hJ' => hc J' (Finset.mem_insert_of_mem hJ'))
          obtain ⟨extended_structure_polynomial_ring_hom_triangulation, pfaffian_as_determinant_of_submatrix, etale_lifting_3, extended_derivation_on, hrel⟩ := indicator_energy_bound M T hM fr kill S1 g J hT (holds_respects_refinement hR hs1) hB1
            (by rw [hc J (Finset.mem_insert_self J h_j_2)]; exact codimension_property_preserved_under_equivalence hK hs1)
          refine ⟨extended_structure_polynomial_ring_hom_triangulation, max intermediate_field_witness extended_derivation_on, relation_transitive_subset_sequence_equivalence_properties pfaffian_as_determinant_of_submatrix hs1, etale_lifting_3, le_max_of_le_left hδ1, ?_⟩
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
