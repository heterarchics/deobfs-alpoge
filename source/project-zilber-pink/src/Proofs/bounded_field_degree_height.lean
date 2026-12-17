import Proofs.bounded_resolution
import Proofs.algebraic_transfer_localization
import Proofs.lie_algebra_weight_support
import Proofs.adjugate_intertwining

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.bounded_field_degree_framework
open Matrix almost_complex_lattice_automorphic almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2 almost_complex_lattice_automorphic.transfer_data_structure_lie_adjugation_intertwining
open almost_complex_lattice_automorphic.frobenius_lift_framework (rule_entry)

def quadratic_form_bound_span (R : ℕ) {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} (g : local_data_structure_weight_decomposition_proximity D C) : Prop := bounded_integral_element_bounded_integrality D R ∧ C.r 3 ≤ R ∧ choice_admissibility g.s.L R ∧ choice_admissibility g.H₀.L R ∧
  (∀ i j, vanishing_ideal_cone_geometry R (g.P₀ i j)) ∧ g.N₀ ≤ R ∧ ∀ a ∈ g.𝒢, fast_growing_bounds_algebraic.C.valuation_matrix_data R a
variable (F : ℕ → ℕ)
def uniform_liftability (S : zeta_measure_structure) : Prop := ∀ D R, bounded_integral_element_bounded_integrality D R → Top.is_zero_or_monomial D → ∃ (g : local_data_structure_weight_decomposition_proximity D (S.C D)) (ζ : ℂ), quadratic_form_bound_span (F R) g ∧ vanishing_ideal_cone_geometry (F R) ζ ∧
  ∀ (p : ℕ) [Fact p.Prime] (v : rule_entry p), F R < p → diophantine_valuation_approximation.has_relatively_compact_range v → v.σ ζ = ζ → ∃ e : p_adic_data_structure D (S.C D) p, e.v = v ∧ e.tolocal_data_structure_weight_decomposition_proximity = g
def pair_to_lie_eval : Prop := ∀ (σ τ : Type) [Fintype σ] [Fintype τ] R (x : σ → ℂ) (z : τ → ℂ) (X : ℝ), growth_param_conditions R → Fintype.card σ ≤ R → 2 ≤ X →
  (∀ i, bounded_rational_scaling X (x i)) → triangular_group_structure ℂ R x z → ∀ i, bounded_rational_scaling (X ^ A 1 R) (z i)
def field_extension_degree_bound_field_extension_approximation : Prop := ∀ (κ κ' : Type) [Fintype κ] [Fintype κ'] R (𝓡 : Set (MvPolynomial (κ ⊕ κ') ℚ)), growth_param_conditions R → Fintype.card κ ≤ R →
  Fintype.card κ' ≤ R → (∀ f ∈ 𝓡, analytic_path_structure R f) → ∀ (x : κ → ℂ) (k : H.vector_field_and_frame_conditions) (X : ℝ), FiniteDimensional ℚ k → 2 ≤ X →
  (∀ i, x i ∈ k ∧ bounded_rational_scaling X (x i)) → (∃ z : κ' → ℂ, ∀ f ∈ 𝓡, MvPolynomial.aeval (Sum.elim x z) f = 0) →
  ∃ (z : κ' → ℂ) (k' : H.vector_field_and_frame_conditions), k ≤ k' ∧ FiniteDimensional ℚ k' ∧ Module.finrank ℚ k' ≤ A 3 R * Module.finrank ℚ k ∧
    (∀ i, z i ∈ k' ∧ bounded_rational_scaling (X ^ A 3 R) (z i)) ∧ ∀ f ∈ 𝓡, MvPolynomial.aeval (Sum.elim x z) f = 0
def minimal_model_quantifier (Q : ∀ {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} (s : approx_condition_A) {K N}, matrix_degree_bounded.tale_data_structure C s.s K N → ℕ → Prop) : Prop :=
  ∀ (D : data_bundle_almost_complex_lattice_automorphic) (C : D.galois_descent_data_approximation_admissibility) (s : approx_condition_A) K N (g : matrix_degree_bounded.tale_data_structure C s.s K N) R, FiniteDimensional ℚ K → growth_param_conditions R → C.r 3 ≤ R → choice_admissibility s.s.L R → Q s g R
def hodge_locus_property : Prop := minimal_model_quantifier fun _ _ _ g R => ∀ n (υ : Fin n → g.R), fast_growing_bounds_algebraic.C.valuation_subring_compatibility_p_adic_valuation_galois_3 R υ → (∀ l, fast_growing_bounds_algebraic.C.bounded_by_iterated R υ (g.f l)) →
  ∀ x : g.R →+* ℂ, triangular_group_structure ℂ (A 4 R) (x ∘ g.f) (x ∘ υ)
def adjoin_closure_property : Prop := minimal_model_quantifier fun {_ C} _ _ _ g R => ∀ ζ : ℂ, fast_growing_bounds_algebraic.C.valuation_matrix_data R g → vanishing_ideal_cone_geometry R ζ → ∃ n ≤ R, ∃ r : Fin n → g.R,
  (∀ S : Subring g.R, (∀ i, r i ∈ S) → ∀ a, a ∈ S) ∧ ∀ x y E k η, g.is_pull_family x y E → C.monotone_predicate_le k y → C.bounded_growth_embeddings k y η →
    ∃ k' : H.vector_field_and_frame_conditions, k ≤ k' ∧ FiniteDimensional ℚ k' ∧ Module.finrank ℚ k' ≤ A 5 R * Module.finrank ℚ k ∧
      ∀ i : Option _, i.elim ζ (x ∘ r) ∈ k' ∧ bounded_rational_scaling (A 5 R * (η + 1)) (i.elim ζ (x ∘ r))
def weight_bound_on_solution_coefficients : Prop := minimal_model_quantifier fun s K _ g R => ∀ d J, fast_growing_bounds_algebraic.C.valuation_matrix_data R g → d ≤ R → J ≤ R →
  ∀ (X : ℝ) (x : g.R →+* ℂ) (ψ : g.R →+* MvPowerSeries (Fin d) ℂ) (W : vec_2 s.s.N (MvPowerSeries (Fin d) ℂ)), 2 ≤ X →
    (∀ a, x (g.o a) = (a : K)) → power_series_solution_structure (d := d) s g x ψ W →
    (∀ j (ν : _ →₀ ℕ), ν.degree ≤ J → bounded_rational_scaling X ((ψ (g.f j)).coeff ν)) → ∀ i (ν : _ →₀ ℕ), ν.degree ≤ J → bounded_rational_scaling (X ^ A 7 R) ((W i).coeff ν)
def cont_diff_power_series : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (C : D.galois_descent_data_approximation_admissibility) (g : local_data_structure_weight_decomposition_proximity D C) R, quadratic_form_bound_span R g → ∀ (q : ℕ) [Fact q.Prime], F R < q → ∀ a b : (sq_matrix D.n ℚ_[q])ˣ,
  (∀ x ∈ ({a, b} : Set _), x.1.map (algebraMap _ (PadicAlgCl q)) ∈ almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.B.U D.L (PadicAlgCl q)) → (a * b * a⁻¹ * b⁻¹).1 ∈ almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.B.U D.L ℚ_[q]

end fast_growing_bounds_algebraic.bounded_field_degree_framework
