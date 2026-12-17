import Proofs.group_action_analytic_solution
import Proofs.height_growth_bounded
import Proofs.cayley_transform_lie_algebra
import Proofs.uniformization_admissibility
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.group_action_analytic_solution
open Matrix Complex Filter Topology Metric matrix_quadratic_form_bounds.good_uniformization_hypotheses theta_series_lie_algebra.good_uniformization_hypotheses
open almost_complex_lattice_automorphic.height_growth_analytic (integer_matrix_cocycle)

structure represented_structure (g : main_structure_unitary_approximation_setup) (p : Type) [Fintype p] [DecidableEq p] where
  ρ : multiplicative_submultiplicative g →* Matrix p p ℤ
  K : upper_triangle_function g → Matrix p p ℝ
  H : upper_triangle_function g → Matrix p p ℝ
  and_of_pred : matrix_analytic_on ℝ K g.X ∧ matrix_analytic_on ℝ H g.X
  pos : ∀ v ∈ g.X, (H v).PosDef ∧ ∀ w, matrix_fderiv ℝ H v w = H v * matrix_fderiv ℝ K v (I • w)
  inv : ∀ γ, ∀ v ∈ g.X, (int_matrix_to_real_approximation_roots_threshold (ρ γ))ᵀ * H (extend_action γ v) * int_matrix_to_real_approximation_roots_threshold (ρ γ) = H v
  grow_function : ∀ β, AnalyticOnNhd ℂ β upper_half_plane_abc_analytic_foundation → Set.MapsTo β upper_half_plane_abc_analytic_foundation g.X → ∃ (C : ℝ) (c : ℕ), ∀ u ∈ upper_half_plane_abc_analytic_foundation, ∀ i j,
    |H (β u) i j| ≤ C * sum_lo_sq_times u ^ c ∧ |(H (β u))⁻¹ i j| ≤ C * sum_lo_sq_times u ^ c
structure is_full_data_package (D : flatness_data) where
  N : ℕ
  B : Matrix (Fin D.n) (Fin N) ℂ
  Ω : Set (Fin N → ℂ)
  pt : (Fin N → ℂ) → vec_2 D.n ℝ
  cd : vec_2 D.n ℝ → Fin N → ℂ
  op : IsOpen Ω ∧ Convex ℝ Ω ∧ Bornology.IsBounded Ω ∧ Function.Injective B.mulVec ∧ D.pm D.y₀ * B = B
  bij : (∀ v ∈ Ω, pt v ∈ D.X ∧ cd (pt v) = v) ∧ ∀ y ∈ D.X, cd y ∈ Ω ∧ pt (cd y) = y ∧ B *ᵥ cd y = D.co D.y₀ y
  and_of_pred : AnalyticOnNhd ℝ pt Ω ∧ ContinuousOn cd D.X
  cr : ∀ v ∈ Ω, ∀ w, fderiv ℝ pt v (I • w) = -(ad D.L ℝ (pt v) *ᵥ fderiv ℝ pt v w)
  c_prime_is_valid : ∀ γ, preserves_structure D.L D.y₀ γ → AnalyticOnNhd ℂ (fun v => cd (H_det_one γ (pt v))) Ω
def good_polynomial_structure_ideal_saturation_main_theorems {D : flatness_data} (c : is_full_data_package D) (M : ℕ) (a : D.tag_of M → (Fin c.N → ℂ) → Fin c.N → ℂ) (ρ : D.tag_of M →* sq_matrix D.n ℤ)
    (prime_valuation_condition_valuation_integrality_bounds_5 bounded_degree_condition_witness_weighted_valuation : sq_matrix D.n (MvPolynomial (Fin c.N) ℂ)) : Prop := (∀ γ v, a γ v = c.cd (H_det_one γ.1 (c.pt v)) ∧ ρ γ = γ.1.1) ∧
  ∀ v, prime_valuation_condition_valuation_integrality_bounds_5.map (MvPolynomial.eval v) = D.e2 (c.B *ᵥ v) ∧ bounded_degree_condition_witness_weighted_valuation.map (MvPolynomial.eval v) = D.e2 (-(c.B *ᵥ v))
def universal_property_holds_for_all_ab (P : ∀ (D : flatness_data) (M : ℕ) (g : main_structure_unitary_approximation_setup), (upper_triangle_function g → vec_2 D.n ℝ) → (multiplicative_submultiplicative g → D.tag_of M) → (sq_matrix D.n ℂ → real_matrix g ℂ) → Prop) : Prop :=
  ∀ (D : flatness_data) (c : is_full_data_package D) (M : ℕ) a ρ prime_valuation_condition_valuation_integrality_bounds_5 bounded_degree_condition_witness_weighted_valuation h₁ h₂, good_polynomial_structure_ideal_saturation_main_theorems c M a ρ prime_valuation_condition_valuation_integrality_bounds_5 bounded_degree_condition_witness_weighted_valuation →
    P D M ⟨Fin c.N, Fin D.n, D.tag_of M, c.Ω, a, ρ, prime_valuation_condition_valuation_integrality_bounds_5, bounded_degree_condition_witness_weighted_valuation, D.prime_subgroup D.y₀, c.op.1, h₁, h₂⟩ c.pt id id
structure spanning_communicator_condition (D : flatness_data) (B : Set (vec_2 D.n ℝ)) (Γ : Set (gl_int D.n)) (U : rational_submodule D.n) : Prop where
  kernel_trivial_on_subspace : ∀ y ∈ B, D.stewart_theorem_identity U y ∧ B ⊆ D.shifted_set U y
  span : ∀ x ∈ U, ∃ (m : ℕ) (c : Fin m → ℚ) (γ : Fin m → gl_int D.n), (∀ i, γ i ∈ Γ) ∧ ∀ b : sq_matrix D.n ℚ,
    ad D.L ℚ x * b - b * ad D.L ℚ x = ∑ i, c i • ((γ i).1.map Int.cast * b * (γ i)⁻¹.1.map Int.cast - b)

def stratification_existence : Prop := ∀ D : flatness_data, ∃ c : is_full_data_package D, ∀ M, ∃ a ρ prime_valuation_condition_valuation_integrality_bounds_5 bounded_degree_condition_witness_weighted_valuation, good_polynomial_structure_ideal_saturation_main_theorems c M a ρ prime_valuation_condition_valuation_integrality_bounds_5 bounded_degree_condition_witness_weighted_valuation ∧ (∀ v ∈ c.Ω, a 1 v = v ∧ ∀ γ, a γ v ∈ c.Ω ∧
  AnalyticAt ℂ (a γ) v ∧ ∀ δ, a (δ * γ) v = a δ (a γ v)) ∧ bounded_degree_condition_witness_weighted_valuation * prime_valuation_condition_valuation_integrality_bounds_5 = 1 ∧ D.prime_subgroup D.y₀ * D.prime_subgroup D.y₀ = D.prime_subgroup D.y₀
def main_implication_to_good_charts : Prop := subfield_containment_prop → Lie.main_structural_properties → Lie.gaussian_integral_decomposition → stratification_existence
def derivation_spanning_property : Prop := ∀ (g : main_structure_unitary_approximation_setup) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (product_formula_admissible g d e)) Γ,
  good_set_conditions h S Γ → IsConnected S → ∀ (p : Type) [Fintype p] [DecidableEq p] (R : represented_structure g p) (Λ : Submodule ℤ (p → ℤ)),
    (∀ γ ∈ Γ, ∀ b ∈ Λ, R.ρ γ *ᵥ b ∈ Λ) → ∀ q ∈ S, ∀ q' ∈ S, ∀ b ∈ Λ, (R.K q.2.1 - R.K q'.2.1) *ᵥ (fun i => (b i : ℝ)) ∈
      Submodule.span ℝ ((fun (b : p → ℤ) i => (b i : ℝ)) '' (Λ : Set (p → ℤ)))
def implication_to_submodule_condition : Prop := subfield_containment_prop → threshold_at_least_one_diophantine_approximation → local_diffeomorphism_consequences → invariant_function_constancy_good_uniformization_hypotheses → constant_on_preconnected_set → derivation_spanning_property
def commutator_decomposition_condition : Prop := ∀ (g : main_structure_unitary_approximation_setup) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (product_formula_admissible g d e)) Γ,
  good_set_conditions h S Γ → IsConnected S → ∀ (p : Type) [Fintype p] [DecidableEq p] (R : represented_structure g p), ∀ q ∈ S, ∀ q' ∈ S,
    ∃ (s : Finset (multiplicative_submultiplicative g)) (c : multiplicative_submultiplicative g → ℝ), (∀ γ ∈ s, γ ∈ Γ) ∧ ∀ b, (R.K q.2.1 - R.K q'.2.1) * b - b * (R.K q.2.1 - R.K q'.2.1) =
      ∑ γ ∈ s, c γ • (int_matrix_to_real_approximation_roots_threshold (R.ρ γ) * b * int_matrix_to_real_approximation_roots_threshold (R.ρ γ⁻¹) - b)
def implication_to_commutator_decomposition : Prop := subfield_containment_prop → derivation_integrality → derivation_spanning_property → commutator_decomposition_condition
def pair_transition_existence : Prop := universal_property_holds_for_all_ab fun D _ g pt π _ => ∃ R : represented_structure g (Fin D.n), (∀ γ, R.ρ γ = (π γ).1.1) ∧ ∀ v, R.K v = (2 : ℝ) • ad D.L ℝ (pt v)
def implication_to_specialized_chart : Prop := height_growth_analytic.analytic_growth_bound_height_growth_analytic → pair_transition_existence
def height_bound_period : Prop := universal_property_holds_for_all_ab fun D _ g pt π _ => ∀ (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (product_formula_admissible g d e)) Γ, good_set_conditions h S Γ → IsConnected S → ∃ U, spanning_communicator_condition D ((fun p => pt p.2.1) '' S) ((fun γ => (π γ).1) '' Γ) U
def analytic_continuation_implies_height_additivity : Prop := constant_on_preconnected_set → commutator_decomposition_condition → pair_transition_existence → height_bound_period
def final_contradiction : Prop := universal_property_holds_for_all_ab fun D _ g pt π ι => ∀ B (Γ : Subgroup (multiplicative_submultiplicative g)) U 𝔥 (E : Submodule ℂ (real_matrix g ℂ)), ∀ v ∈ g.X, pt v ∈ B →
  spanning_communicator_condition D B ((fun γ => (π γ).1) '' Γ) U → submodule_is_closed_under_commutator 𝔥 → (∀ γ ∈ Γ, inner_derivation_mod 𝔥 (conjugate_by_gamma_group_action_analytic_solution ℂ γ)) → (∀ b ∈ 𝔥, ev v b ∈ E) → ι 1 = 1 →
    D.ex_mem_degree_sum U (pt v) ≤ Module.finrank ℂ E
def analytic_disc_continuation : Prop := ∀ (D : flatness_data) U y t₀, D.germ_structure_main_theorem y → t₀ ∈ ball (0 : ℂ) 1 → D.compatible_tau_lie U (y t₀) → (∀ᶠ t in 𝓝 t₀, y t ∈ D.shifted_set U (y t₀)) →
  D.compatible_tau_lie U (y 0) ∧ D.ex_mem_degree_sum U (y 0) = D.ex_mem_degree_sum U (y t₀) ∧ ∀ t ∈ ball (0 : ℂ) 1, y t ∈ D.shifted_set U (y 0)
def exists_reduction_family : Prop := ∀ (D : flatness_data) (c : is_full_data_package D), ∃ 𝓗 : Subalgebra ℂ ((Fin c.N → ℂ) → ℂ),
  (∀ F, F ∈ 𝓗 ↔ (fun y => F (c.cd y)) ∈ D.tempered_analytic_functions) ∧ (∀ F ∈ 𝓗, ∀ z, (fun v => fderiv ℂ F v z) ∈ 𝓗) ∧ (∀ p, (fun v => v p) ∈ 𝓗) ∧
    ∀ f, D.structure_differentiable_at_zero f ↔ AnalyticOnNhd ℂ (fun v => f (c.pt v)) c.Ω
def implies_to_2 : Prop := differentiable_implies_analytic_good_uniformization_hypotheses → Lie.main_structural_properties → height_growth_analytic.master_hypothesis → exists_reduction_family
def jacobian_determinant_bound_group_action_analytic_solution : Prop := ∀ (D : flatness_data) (c : is_full_data_package D) (M k : ℕ) (f : Fin (c.N + 1) → vec_2 D.n ℝ → ℂ), (∀ i, D.tangent_space_structure M k (f i)) →
  D.tangent_space_structure M ((c.N + 1) * k + 1) fun y => (Matrix.of fun i => Fin.cons (f i y) fun p =>
    fderiv ℂ (fun v => f i (c.pt v)) (c.cd y) (Pi.single p 1) : Matrix (Fin (c.N + 1)) (Fin (c.N + 1)) ℂ).det
def jacobian_bound_from_structural : Prop := N.arc_relation_property → N.structural_axioms → N.spectral_data_statement → F.theta_abelian_variety_heights → height_growth_analytic.master_hypothesis → exists_reduction_family → jacobian_determinant_bound_group_action_analytic_solution
def derivation_approximation_framework : Prop := universal_property_holds_for_all_ab fun D M g pt _ _ => ∀ (κ : Type) [Fintype κ] (θ : vec_2 D.n ℝ → κ → ℂ) 𝒯, 0 < M → D.Base M θ 𝒯 →
  ∀ T ∈ 𝒯, ∀ 𝒰, T ⊆ 𝒰 → ∀ c₀ ∈ 𝒰, ∃ U : proper_analytic_action_data g (Option κ), U.Γ = ⊤ ∧ U.Ω = g.X ∩ pt ⁻¹' nonvanishing_product_set D.X θ 𝒰 ∧
    (U.x = fun v => weighted_ratio_with_option_fallback θ c₀ 𝒰 (pt v)) ∧ separates_points_by_algebra_maps U ∧ IsPreconnected U.Ω ∧ (U.Ω.Nonempty → ∃ P, ideal_is_prime_zero_locus U P) ∧
    ∀ v ∈ U.Ω, ∃ f : finset_inr_univ g → κ, Function.Injective (fderiv ℂ (fun y p => U.x y (some (f p))) v)
def local_embedding_from_algebra : Prop := nonzero_set_preconnected → prime_ideal_zero_locus_existence → exists_reduction_family → derivation_approximation_framework
def chart_coordinate_separation : Prop := ∀ (g : main_structure_unitary_approximation_setup) (m : Type) [Fintype m] (U : proper_analytic_action_data g m) P (f : finset_inr_univ g → m), ideal_is_prime_zero_locus U P →
  ∀ j, algebraic_dependence_symmetric_matrix_foundation U.Ω (fun v p => U.x v (f p)) fun v => U.x v j
def coordinate_separation_from_structural : Prop := prime_ideal_chart_decomposition → iterate_property_transfer → chart_coordinate_separation
def local_chart_construction : Prop := universal_property_holds_for_all_ab fun D M g pt _ _ => ∀ (κ : Type) [Fintype κ] (θ : vec_2 D.n ℝ → κ → ℂ) 𝒯 (U : proper_analytic_action_data g (Option κ)) P c₀
  (f : finset_inr_univ g → κ), 0 < M → 3 ∣ M → D.Base M θ 𝒯 → ideal_is_prime_zero_locus U P →
    (∀ v ∈ U.Ω, θ (pt v) c₀ ≠ 0 ∧ ∀ k, U.x v (some k) = matrix_quadratic_form_bounds.F.ratio_in_field θ c₀ (pt v) k) → ∀ v1 ∈ U.Ω,
      Function.Injective (fderiv ℂ (fun y p => U.x y (some (f p))) v1) → ∃ C : analytic_connection_data U v1, C.f = fun p => some (f p)
def hypotheses_h_implies_local_chart_const : Prop := subfield_containment_prop → derivation_integrality → theta_nonvanishing_bound → N.arc_relation_property → N.structural_axioms → height_growth_analytic.uniform_property_transfer → exists_reduction_family → jacobian_determinant_bound_group_action_analytic_solution → chart_coordinate_separation → local_chart_construction
def main_theorem_hypothesis_conjunction : Prop := stratification_existence → prime_ideal_divisibility_tools → nonempty_extension_existence_symmetric_matrix_foundation → nonempty_second_extension_existence → parametric_bounded_length → height_bound_period → final_contradiction → analytic_disc_continuation → derivation_approximation_framework → local_chart_construction → good_uniformization_hypotheses
def alternative_conclusion : Prop := stratification_existence → exists_reduction_family → prime_ideal_zero_locus_existence → identity_principle_on_preconnected → prime_ideal_chart_decomposition → height_bound_period → derivation_approximation_framework → proper_valuation_subring
def separation_implies : Prop := F.theta_abelian_variety_heights → height_growth_analytic.T_structure → zero_set_volume_bound

end almost_complex_lattice_automorphic.group_action_analytic_solution
