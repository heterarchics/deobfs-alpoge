import Proofs.manifold_chart_structure
import Proofs.fisher_metric_correction

noncomputable section

open MvPolynomial Filter Topology Metric UniformSpace
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open derivation_frame_existence derivation_frame_existence.spectral_sl2_analytic

namespace ideal_saturation_main_theorems.spectral_sl2_analytic

variable {n : ℕ}

def det_power_times_gamma (a : ℕ) {Z : compact_riemannian_manifold_data n} (Γ : Z.M → ℂ) (c : refined_local_solution_data n Z.M) (y : E n) : ℂ := (to_matrix (toP c y)).det ^ a * Γ (c.symm y)

def nonvanishing_det_condition (a : ℕ) (Z : compact_riemannian_manifold_data n) (Γ : Z.M → ℂ) : Prop :=
  0 < a ∧ ∀ x, Γ x ≠ 0 ∧ ∃ c : refined_local_solution_data n Z.M, complex_differentiable_chart c ∧ x ∈ c.source ∧ eventually_differentiable (det_power_times_gamma a Γ c) (c x)

def le_pow_two {Y Z : compact_riemannian_manifold_data n} (π : Y.M → Z.M) (c' : refined_local_solution_data n Y.M) (c : refined_local_solution_data n Z.M) : Prop :=
  ∀ y ∈ c'.source, π y ∈ c.source ∧ c' y = c (π y)

structure covering_structure (a : ℕ) (Z : compact_riemannian_manifold_data n) (Γ : Z.M → ℂ) (Y : compact_riemannian_manifold_data n) (π : Y.M → Z.M) (Ω : Y.M → ℂ) : Prop where
  matrix_determinant_polynomial_ideal_saturation_main_theorems : nonvanishing_det_condition a Z Γ
  fin2_decompose : ∀ y : Y.M, le_pow_two π (chartAt (E n) y) (chartAt (E n) (π y))
  g : ∀ y, Y.g y = Z.g (π y)
  top : good_configuration_coupling_entropy_bounds (n := n) Ω
  pow : ∀ y, Ω y ^ a = Γ (π y)
  bij : ∀ x ζ, ζ ^ a = Γ x → ∃! y, π y = x ∧ Ω y = ζ

def equivalence_with_jacobian_condition (a : ℕ) {Z₀ Z : compact_riemannian_manifold_data n} (Γ₀ : Z₀.M → ℂ) (Γ : Z.M → ℂ) (Φ : Z₀.M ≃ₜ Z.M) : Prop := ∃ ρ : Z₀.M → ℂ, ∀ x,
  ρ x ^ a * Γ₀ x = Γ (Φ x) ∧ ∃ (c₀ : refined_local_solution_data n Z₀.M) (c : refined_local_solution_data n Z.M), complex_differentiable_chart c₀ ∧ complex_differentiable_chart c ∧ x ∈ c₀.source ∧ Φ x ∈ c.source ∧
    ContinuousAt (fun x' => (to_matrix (toP c (c (Φ x')))).det * ρ x' / (to_matrix (toP c₀ (c₀ x'))).det) x

def tangent_bundle_smooth_section (Z : compact_riemannian_manifold_data n) (μ : Z.M → E n →L[ℝ] E n) : Prop := ∀ x, ∃ c W θ, ∃ φ : E n → ℂ, schanuel_constants μ c W x ∧
  local_smooth_frame_condition (pull_map Z.g c) θ (c x) ∧ ∀ᶠ y in 𝓝 (c x), ContDiffAt ℝ ∞ φ y ∧ ∀ k, power_basis_from_adjoin k φ y = ∑ j, W y j * pull_map Z.g c y j k
def tangent_bundle_global_section (Z : compact_riemannian_manifold_data n) (μ : Z.M → E n →L[ℝ] E n) : Prop := ∃ (w : Z.M → E n) (f : Z.M → ℂ), ∀ c x, complex_differentiable_chart c → x ∈ c.source →
  schanuel_constants μ c (pullback_vector_field w c) x ∧ ContDiffAt ℝ ∞ (f ∘ c.symm) (c x) ∧
    ∀ k, power_basis_from_adjoin k (f ∘ c.symm) (c x) = ∑ j, pullback_vector_field w c (c x) j * pull_map Z.g c (c x) j k

def universal_patching_property (p : ∀ (n _a : ℕ) (Z : compact_riemannian_manifold_data n) (h_property_3 : Z.M → ℂ) (Y : compact_riemannian_manifold_data n) (h_perm : Y.M → Z.M) (h_induction_prop : Y.M → ℂ), Prop) : Prop :=
  ∀ (n a : ℕ) (Z : compact_riemannian_manifold_data n) (Γ : Z.M → ℂ) (Y : compact_riemannian_manifold_data n) (π : Y.M → Z.M) (Ω : Y.M → ℂ), covering_structure a Z Γ Y π Ω → p n a Z Γ Y π Ω

def local_root_existence_and_uniqueness_spectral_sl2_analytic : Prop := ∀ (n a : ℕ) (Z : compact_riemannian_manifold_data n) (Γ : Z.M → ℂ), nonvanishing_det_condition a Z Γ →
  (∀ (c : refined_local_solution_data n Z.M) x, complex_differentiable_chart c → x ∈ c.source → eventually_differentiable (det_power_times_gamma a Γ c) (c x) ∧ det_power_times_gamma a Γ c (c x) ≠ 0 ∧
    (∀ c' : refined_local_solution_data n Z.M, complex_differentiable_chart c' → x ∈ c'.source → (to_matrix (toP c (c x))).det = (to_matrix (toP c' (c' x))).det *
      (to_matrix (sqrt_eight_lambda_eta c c' (c x))).det ∧ eventually_differentiable (fun y => (to_matrix (sqrt_eight_lambda_eta c c' y)).det) (c x)) ∧
    ∀ ζ, ζ ^ a = det_power_times_gamma a Γ c (c x) → ∃ r : E n → ℂ, r (c x) = ζ ∧ eventually_differentiable r (c x) ∧ ∀ᶠ y in 𝓝 (c x), r y ^ a = det_power_times_gamma a Γ c y) ∧
  ∀ Γ', nonvanishing_det_condition a Z Γ' → IsLocallyConstant fun x => Γ' x / Γ x

def covering_space_lift_exists : Prop := ∀ (n a : ℕ) (Z : compact_riemannian_manifold_data n) (Γ : Z.M → ℂ), nonvanishing_det_condition a Z Γ →
  ∃ (Y : compact_riemannian_manifold_data n) (π : Y.M → Z.M) (Ω : Y.M → ℂ), covering_structure a Z Γ Y π Ω

def dual_map_properties : Prop := universal_patching_property fun n a Z _ Y π _ => Continuous π ∧ Function.Surjective π ∧
  (∀ (c : refined_local_solution_data n Z.M) y, π y ∈ c.source → ∃ c', y ∈ c'.source ∧ le_pow_two π c' c) ∧
  (∀ c' (c : refined_local_solution_data n Z.M), le_pow_two π c' c → (complex_differentiable_chart c → complex_differentiable_chart c') ∧
    (∀ z ∈ c'.target, z ∈ c.target ∧ π (c'.symm z) = c.symm z ∧ toP c' z = toP c z ∧ continuous_linear_map c' z = continuous_linear_map c z) ∧
    ∀ μ W, ∀ y ∈ c'.source, schanuel_constants μ c W (π y) → schanuel_constants (μ ∘ π) c' W y) ∧
  (∀ μ : Z.M → E n →L[ℝ] E n, (connection_exists_locally μ → connection_exists_locally (μ ∘ π)) ∧ (global_connection_exists μ → global_connection_exists (μ ∘ π)) ∧ (tangent_bundle_smooth_section Z μ → tangent_bundle_smooth_section Y (μ ∘ π))) ∧
  ∀ (c : refined_local_solution_data n Z.M), ∀ x ∈ c.source, ∃ c' : Fin a → refined_local_solution_data n Y.M, (∀ i, le_pow_two π (c' i) c) ∧ ∀ᶠ z in 𝓝 (c x),
    (∀ i, z ∈ (c' i).target) ∧ Set.BijOn (fun i => (c' i).symm z) Set.univ (π ⁻¹' {c.symm z})

def covering_uniqueness_existence : Prop := universal_patching_property fun n a Z Γ Y π _ => ∀ (Z₀ : compact_riemannian_manifold_data n) Γ₀ (Y₀ : compact_riemannian_manifold_data n) (π₀ : Y₀.M → Z₀.M) Ω₀
    (Φ : Z₀.M ≃ₜ Z.M),
  covering_structure a Z₀ Γ₀ Y₀ π₀ Ω₀ → equivalence_with_jacobian_condition a Γ₀ Γ Φ → ∃ Ψ : Y₀.M ≃ₜ Y.M, ∀ y, π (Ψ y) = Φ (π₀ y)
def covering_uniqueness_transfer : Prop := universal_patching_property fun n a Z _ Y π _ => ∀ (Z₀ : compact_riemannian_manifold_data n) Γ₀ (Y₀ : compact_riemannian_manifold_data n) (π₀ : Y₀.M → Z₀.M) Ω₀
    (Φ : Z₀.M ≃ₜ Z.M) (Ψ : Y₀.M ≃ₜ Y.M),
  covering_structure a Z₀ Γ₀ Y₀ π₀ Ω₀ → (∀ y, π (Ψ y) = Φ (π₀ y)) → (all_charts_smooth Φ → all_charts_smooth Ψ) ∧ (congruent_mod_M_over_N Φ → congruent_mod_M_over_N Ψ) ∧
    ∀ μ μ₀, (∀ x, ∃ c W, schanuel_constants μ c W (Φ x) ∧ schanuel_constants μ₀ (lift_2 Φ c) W x) →
      ∀ y, ∃ c W, schanuel_constants (μ ∘ π) c W (Ψ y) ∧ schanuel_constants (μ₀ ∘ π₀) (lift_2 Ψ c) W y

def root_function_equivalence_preservation : Prop := ∀ (n a : ℕ) (Z₀ Z : compact_riemannian_manifold_data n) (Γ₀ : Z₀.M → ℂ) (Γ : Z.M → ℂ) (Φ : Z₀.M ≃ₜ Z.M), nonvanishing_det_condition a Z₀ Γ₀ →
  nonvanishing_det_condition a Z Γ → (all_charts_smooth Φ → equivalence_with_jacobian_condition a Γ₀ Γ Φ) ∧
    ∀ Γ₀' Γ', nonvanishing_det_condition a Z₀ Γ₀' → nonvanishing_det_condition a Z Γ' → equivalence_with_jacobian_condition a Γ₀' Γ' Φ → equivalence_with_jacobian_condition a Γ₀ Γ Φ

def hensel_lemma_root_existence : Prop := ∀ n a : ℕ, holds_for_all_complex_spaces fun B _ _ _ => ∀ (O : Set B) (Z : B → compact_riemannian_manifold_data n) (s : O)
  (Φ : ∀ t : O, (Z s).M ≃ₜ (Z t).M) (Γ : ∀ t, (Z t).M → ℂ), Φ s = Homeomorph.refl _ → (∀ t ∈ O, nonvanishing_det_condition a (Z t) (Γ t)) →
  (∀ x, ∃ (D : Set (E n × B)) (c₀ : refined_local_solution_data n (Z s).M) (c : ∀ t : O, refined_local_solution_data n (Z t).M) (φ : E n × B → E n) (F : E n × B → ℂ),
    IsOpen D ∧ D ⊆ c₀.target ×ˢ O ∧ complex_differentiable_chart c₀ ∧ (∀ t, complex_differentiable_chart (c t)) ∧ ContDiffOn ℝ ∞ φ D ∧ ContinuousOn F D ∧
    x ∈ c₀.source ∧ (c₀ x, s.1) ∈ D ∧ ∀ (t : O) y, (y, t.1) ∈ D → Φ t (c₀.symm y) ∈ (c t).source ∧
      c t (Φ t (c₀.symm y)) = φ (y, t) ∧ det_power_times_gamma a (Γ t) (c t) (φ (y, t)) = F (y, t)) →
    ∀ᶠ t in 𝓝 s.1, ∀ ht : t ∈ O, equivalence_with_jacobian_condition a (Γ s) (Γ t) (Φ ⟨t, ht⟩)

def covering_functoriality : Prop := ∀ (n : ℕ) (Z₀ : compact_riemannian_manifold_data n), holds_for_all_complex_spaces fun B _ _ _ => ∀ (O : Set B) (Z : B → compact_riemannian_manifold_data n) Φ μ,
  local_chart_family O Z Z₀ Φ μ ∅ → (∀ (O' : Set B) (h : O' ⊆ O), IsOpen O' → local_chart_family O' Z Z₀ (fun t => Φ ⟨t.1, h t.2⟩) μ ∅) ∧
    ∀ (a : ℕ) Γ₀ (Y₀ : compact_riemannian_manifold_data n) (π₀ : Y₀.M → Z₀.M) Ω₀
    (Γ : ∀ t, (Z t).M → ℂ) (Y : B → compact_riemannian_manifold_data n) (π : ∀ t, (Y t).M → (Z t).M) (Ω : ∀ t, (Y t).M → ℂ)
      (Ψ : ∀ t : O, Y₀.M ≃ₜ (Y t).M), covering_structure a Z₀ Γ₀ Y₀ π₀ Ω₀ → (∀ t ∈ O, covering_structure a (Z t) (Γ t) (Y t) (π t) (Ω t)) →
      (∀ (t : O) y, π t (Ψ t y) = Φ t (π₀ y)) → local_chart_family O Y Y₀ Ψ (fun t v => μ t v ∘ π t) ∅

def operator_class_pullback : Prop := universal_patching_property fun _ _ Z _ Y π _ => ∀ μ, tangent_bundle_global_section Y (μ ∘ π) → tangent_bundle_global_section Z μ

variable {N : ℕ} {J : Type}

def evaluation_determinant_identity (a e : ℕ) (G : J → hermitian_complex_structure N) (γ : Fin N → (Fin a → Fin (n + 1) → Fin N) → hermitian_complex_structure N) {Z : compact_riemannian_manifold_data n} (ε : Z.M → sq_matrix N)
    (Γ : Z.M → ℂ) : Prop := ∀ (c : refined_local_solution_data n Z.M) p x, complex_differentiable_chart c → sieve_parameter_conditions G ε c p x →
  (∃ l S, eval (p (c x)) (γ l S) ≠ 0) ∧ ∀ l S, det_power_times_gamma a Γ c (c x) * eval (p (c x)) (γ l S) = p (c x) l ^ e *
    ∏ t, (Matrix.of fun i j => (Fin.cons (p (c x)) (primrec_encode_pair_iff p (c x)) : Fin (n + 1) → E N) i (S t j)).det

def root_function_construction_from_ideal : Prop := ∀ (n N d a e : ℕ) (J : Type) (G : J → hermitian_complex_structure N) (Z : compact_riemannian_manifold_data n) (ε : Z.M → sq_matrix N) γ, 0 < a → projection_structure_step_filtration_projection d G Z ε →
  exists_good_kahler_form n a 0 e (Ideal.span (Set.range G)) γ → ∃ Γ : Z.M → ℂ, nonvanishing_det_condition a Z Γ ∧ evaluation_determinant_identity a e G γ ε Γ

def local_chart_extension_property : Prop := universal_quantifier_over_field_tower fun _ _ k _ _ _ _ _ U G Z ε => ∀ s ∈ U, ∃ (O : Set (E k)) (hs : s ∈ O), IsOpen O ∧ O ⊆ U ∧
  ∃ Φ : ∀ t : O, (Z s).M ≃ₜ (Z t).M, Φ ⟨s, hs⟩ = Homeomorph.refl _ ∧
    ∀ x, ∀ t ∈ O, ∃ D c₀ c φ P, trivialization_compatibility_data G O Z ε s Φ D c₀ c φ P ∧ x ∈ c₀.source ∧ (c₀ x, t) ∈ D
def operator_approximation_property : Prop := universal_quantifier_over_field_tower fun n _ k d _ _ _ _ U G Z ε => ∀ (s : E k) (O : Set (E k)) Φ, IsOpen O → s ∈ O → O ⊆ U →
  (∀ x, ∀ t ∈ O, ∃ D c₀ c φ P, trivialization_compatibility_data G O Z ε s Φ D c₀ c φ P ∧ x ∈ c₀.source ∧ (c₀ x, t) ∈ D) →
    ∃ μ', local_chart_family O Z (Z s) Φ μ' ∅ ∧ ∀ t ∈ O, ∀ v μ, homogeneous_ideal_vanishing_condition (n := n) d (G t) (tuple_l_a_P_Q_R d G t v) (ε t) μ → global_connection_exists (μ' t v - μ)

def root_equivalence_local_extension : Prop := universal_quantifier_over_field_tower fun n _ k d a b _ _ U G Z ε => b = 0 → ∀ Γ : ∀ t, (Z t).M → ℂ,
  (∀ t ∈ U, nonvanishing_det_condition a (Z t) (Γ t)) → ∀ s ∈ U, ∃ O : Set (E k), s ∈ O ∧ O ⊆ U ∧ ∃ Φ μ', local_chart_family O Z (Z s) Φ μ' ∅ ∧
    (∀ t ∈ O, ∀ v μ, homogeneous_ideal_vanishing_condition (n := n) d (G t) (tuple_l_a_P_Q_R d G t v) (ε t) μ → global_connection_exists (μ' t v - μ)) ∧
      ∀ t : O, equivalence_with_jacobian_condition a (Γ s) (Γ t) (Φ t)

def quantum_embedding_existence (n d a : ℕ) (θ : V_sum N J) : Prop := ∃ (m : ℕ) (𝒢 : clifford_module_structure n (Fin m → ℂ)) (Z Y : (J → hermitian_complex_structure N) → compact_riemannian_manifold_data n)
  (ε : ∀ G, (Z G).M → sq_matrix N) (Γ : ∀ G, (Z G).M → ℂ) (π : ∀ G, (Y G).M → (Z G).M) (Ω : ∀ G, (Y G).M → ℂ)
  (K : ∀ G, cone_data_transcendence_cone_existence 𝒢 (Y G)), ∀ G, (∃ (Z' : compact_riemannian_manifold_data n) (ε' : Z'.M → sq_matrix N) (Γ' : Z'.M → ℂ), projection_structure_step_filtration_projection d G Z' ε' ∧ nonvanishing_det_condition a Z' Γ') →
    projection_structure_step_filtration_projection d G (Z G) (ε G) ∧ covering_structure a (Z G) (Γ G) (Y G) (π G) (Ω G) ∧ ∀ r, (K G).rank_in_subset = r →
      ∃ (b : Fin r → Completion (K G).S) (ι : EuclideanSpace ℂ (Fin r × Fin r) →ₗᵢ[ℂ] lp_two_complex), (K G).P.matrix_submodule_retraction b ∧
        ∀ ξ μ, homogeneous_ideal_vanishing_condition d G ξ (ε G) μ → θ G ξ = ((√(r : ℝ) : ℝ) : ℂ)⁻¹ • ι (to_int_finsupp (self_matrix_representation b ((K G).a_component (μ ∘ π G))))

def inductive_implication_from_embedding (q : ∀ (_n N _d _a : ℕ) (J : Type) [Fintype J] (h_embedding_2 : V_sum N J), Prop) : Prop :=
  ∀ (n N d a : ℕ) (J : Type) [Fintype J] (θ : V_sum N J), 0 < a → quantum_embedding_existence n d a θ → q n N d a J θ

def existence_of_approximant_spectral_sl2_analytic : Prop := ∀ (n N d a : ℕ) (J : Type), ∃ θ : V_sum N J, quantum_embedding_existence n d a θ
def local_isometry_decomposition : Prop := inductive_implication_from_embedding fun n _ d a _ _ θ => ∀ (k : ℕ) (U : Set (E k)) G, ideal_saturation_main_theorems.good_family_structure n d a 0 U G → ∀ s ∈ U,
  ∃ (r : ℕ) (O : Set (E k)) (θ' : E k → E k →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ) (𝓗 : _), s ∈ O ∧ gauge_frame_existence n r O θ' 𝓗 ∧
    ∀ t ∈ O, ∀ v w, ⟪coefficient_true_branch d θ G t v, coefficient_true_branch d θ G t w⟫_ℂ = (r : ℂ)⁻¹ * ⟪to_int_finsupp (θ' t v), to_int_finsupp (θ' t w)⟫_ℂ
def existence_of_constant_spectral_sl2_analytic : Prop := inductive_implication_from_embedding fun n _ d a _ _ θ => ∃ c, ideal_saturation_main_theorems.admissible_form_structure n d a 0 c θ
def condition_spectral_sl2_analytic : Prop := inductive_implication_from_embedding fun n _ d a _ _ θ => syzygy_condition n d a 0 θ

structure base_hypotheses_spectral_sl2_analytic_2 : Prop extends conclusion_hypotheses where
  (zero_not_in_domain_I : local_frame_properties) (torsion_bound_explicit : chart_transition_homogeneous) (valuation_shifted_count : local_trivialization_existence_spectral_sl2_analytic_3) (place_wise_height_bound : chart_construction_from_trivialization_spectral_sl2_analytic_3) (zeta_theta_valuation_subring : fibered_manifold_structure) (final_height_dichotomy : cochain_uniqueness) (Box_g6_eval : characteristic_class_existence)
  (growth_bounds_and_analytic_tools : implicit_function_local_solution) (affine_map_intertwining : compact_correspondence_stability_spectral_sl2_analytic_2) (derivation_integral_extension : property_equivalence_existence) (directional_deriv_poly_homogeneous : analytic_family_equivalence) (homogeneous_poly_estimates : bounded_coefficient_estimate_spectral_sl2_analytic) (valuation_integrality_bounds : fraction_ring_of_integral) (torus_integral_analyticity : meromorphic_implies_analytic_spectral_sl2_analytic_2)

structure extended_hypotheses_spectral_sl2_analytic_2 : Prop extends base_hypotheses_spectral_sl2_analytic_2 where
  (tau_le_W : covering_space_lift_exists) (matrix_determinant_diophantine_approximation : dual_map_properties) (descent_approximation_framework : covering_uniqueness_existence) (smoothness_elimination_density : covering_uniqueness_transfer) (lie_algebra_analytic : root_function_equivalence_preservation) (chart_transition_maps : covering_functoriality) (ideal_theory_prime : operator_class_pullback)
  (eigenvalue_condition_pullback : root_function_construction_from_ideal) (second_derivative_analysis : root_equivalence_local_extension)

structure main_implication_bundle : Prop where
  trivial_type_class : extended_hypotheses_spectral_sl2_analytic_3 → local_root_existence_and_uniqueness_spectral_sl2_analytic
  tau_le_W : extended_hypotheses_spectral_sl2_analytic_3 → local_root_existence_and_uniqueness_spectral_sl2_analytic → covering_space_lift_exists
  matrix_determinant_diophantine_approximation : extended_hypotheses_spectral_sl2_analytic_3 → dual_map_properties
  descent_approximation_framework : extended_hypotheses_spectral_sl2_analytic_3 → local_root_existence_and_uniqueness_spectral_sl2_analytic → dual_map_properties → covering_uniqueness_existence
  smoothness_elimination_density : extended_hypotheses_spectral_sl2_analytic_3 → dual_map_properties → covering_uniqueness_transfer
  lie_algebra_analytic : extended_hypotheses_spectral_sl2_analytic_3 → local_root_existence_and_uniqueness_spectral_sl2_analytic → root_function_equivalence_preservation
  polynomial_growth_bound : extended_hypotheses_spectral_sl2_analytic_3 → local_root_existence_and_uniqueness_spectral_sl2_analytic → hensel_lemma_root_existence
  chart_transition_maps : extended_hypotheses_spectral_sl2_analytic_3 → dual_map_properties → covering_uniqueness_transfer → covering_functoriality
  ideal_theory_prime : extended_hypotheses_spectral_sl2_analytic_3 → dual_map_properties → operator_class_pullback
  eigenvalue_condition_pullback : base_hypotheses_spectral_sl2_analytic_2 → root_function_construction_from_ideal
  homogeneous_valuation_norm_bounds : base_hypotheses_spectral_sl2_analytic_2 → local_chart_extension_property
  algebra_tower_analytic_eval : base_hypotheses_spectral_sl2_analytic_2 → operator_approximation_property
  second_derivative_analysis : base_hypotheses_spectral_sl2_analytic_2 → root_function_construction_from_ideal → local_chart_extension_property → operator_approximation_property → root_function_equivalence_preservation → hensel_lemma_root_existence → covering_functoriality → root_equivalence_local_extension
  polynomial_scalar_norm_bounds : extended_hypotheses_spectral_sl2_analytic_2 → existence_of_approximant_spectral_sl2_analytic
  local_isometry_decomposition_2 : extended_hypotheses_spectral_sl2_analytic_2 → local_isometry_decomposition
  surjection_and_height_transfer : extended_hypotheses_spectral_sl2_analytic_2 → local_isometry_decomposition → existence_of_constant_spectral_sl2_analytic
  valuation_subring_ratio_cover : extended_hypotheses_spectral_sl2_analytic_2 → condition_spectral_sl2_analytic

theorem main_theorem_hypotheses_spectral_sl2_analytic.construct_base_hypotheses (R : main_theorem_hypotheses_spectral_sl2_analytic) (o : conclusion_hypotheses) : base_hypotheses_spectral_sl2_analytic_2 :=
  have co := R.final_height_dichotomy R.torus_integral_analyticity
  have family_restrict_to_inl := R.Box_g6_eval R.zero_not_in_domain_I R.torsion_bound_explicit R.valuation_shifted_count R.place_wise_height_bound co
  have cl := R.derivation_integral_extension R.zero_not_in_domain_I R.torsion_bound_explicit
  ⟨o, R.zero_not_in_domain_I, R.torsion_bound_explicit, R.valuation_shifted_count, R.place_wise_height_bound, R.zeta_theta_valuation_subring R.torus_integral_analyticity R.zero_not_in_domain_I R.torsion_bound_explicit R.valuation_shifted_count R.place_wise_height_bound, co, family_restrict_to_inl, R.growth_bounds_and_analytic_tools, R.affine_map_intertwining, cl,
    R.directional_deriv_poly_homogeneous R.zero_not_in_domain_I R.torsion_bound_explicit R.valuation_shifted_count R.place_wise_height_bound co family_restrict_to_inl (R.matrix_approximation_estimates R.torsion_bound_explicit cl), R.homogeneous_poly_estimates R.zero_not_in_domain_I (R.symplectic_intertwining R.zero_not_in_domain_I), R.valuation_integrality_bounds R.torus_integral_analyticity R.zero_not_in_domain_I R.torsion_bound_explicit R.valuation_shifted_count R.place_wise_height_bound, R.torus_integral_analyticity⟩

theorem main_implication_bundle.cons_one_prefix (R : main_implication_bundle) (o : base_hypotheses_spectral_sl2_analytic_2) (a : ℕ) (ha : 0 < a) : ideal_saturation_main_theorems.height_bounds_and_homogenization a 0 := by
  intro N n d J _
  have c : extended_hypotheses_spectral_sl2_analytic_3 := o.toconclusion_hypotheses.tofull_hypotheses.toextended_hypotheses_spectral_sl2_analytic_3
  have kronecker_delta_index := R.trivial_type_class c
  have period_matrix_col1 := R.matrix_determinant_diophantine_approximation c
  have weight_two_lt_one_implies_seven_and_six_seven := R.chart_transition_maps c period_matrix_col1 (R.smoothness_elimination_density c period_matrix_col1)
  have w : extended_hypotheses_spectral_sl2_analytic_2 := ⟨o, R.tau_le_W c kronecker_delta_index, period_matrix_col1, R.descent_approximation_framework c kronecker_delta_index period_matrix_col1, R.smoothness_elimination_density c period_matrix_col1, R.lie_algebra_analytic c kronecker_delta_index, weight_two_lt_one_implies_seven_and_six_seven, R.ideal_theory_prime c period_matrix_col1, R.eigenvalue_condition_pullback o,
    R.second_derivative_analysis o (R.eigenvalue_condition_pullback o) (R.homogeneous_valuation_norm_bounds o) (R.algebra_tower_analytic_eval o) (R.lie_algebra_analytic c kronecker_delta_index) (R.polynomial_growth_bound c kronecker_delta_index) weight_two_lt_one_implies_seven_and_six_seven⟩
  obtain ⟨θ, hθ⟩ := R.polynomial_scalar_norm_bounds w n N d a J
  obtain ⟨κ, hκ⟩ := R.surjection_and_height_transfer w (R.local_isometry_decomposition_2 w) n N d a J θ ha hθ
  exact ⟨κ, θ, hκ, R.valuation_subring_ratio_cover w n N d a J θ ha hθ⟩

end ideal_saturation_main_theorems.spectral_sl2_analytic
