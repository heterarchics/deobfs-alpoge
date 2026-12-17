import Proofs.bounded_witness_structure
import Proofs.approximation_data_valuation
import Proofs.approximation_data_main
import Proofs.derivation_flatness
import Proofs.bounded_integrality

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.transcendence_flatness_framework
open Matrix MvPolynomial almost_complex_lattice_automorphic almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic almost_complex_lattice_automorphic.H gl_scaling_invariance
open almost_complex_lattice_automorphic.transcendence_flatness_framework hiding vanishing_ideal_cone_geometry
open fast_growing_bounds_algebraic.H (Le)
open fast_growing_bounds_algebraic.irreducible_triple_structure (main_structure_valuation_subgroup_factorization contraction_like_map transcendence_period_bounds)
open matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds (monic_bounded_coeff_condition eval_ring_hom_transcendence_valuation_bounds_3)
open almost_complex_lattice_automorphic.group_action_analytic_solution (chart_data_structure)
open almost_complex_lattice_automorphic.group_action_analytic_solution.bordered_matrix_and_killing_form (fromBlocks_2)
open almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.P (symplectic_family_condition)
open scoped IntermediateField
abbrev is_symplectic_form := almost_complex_lattice_automorphic.N.bounded_integrality.bounded_integral_element_bounded_integrality
def cyclotomic_field_class (R : ℕ) : vector_field_and_frame_conditions := .adjoin ℚ {z | vanishing_ideal_cone_geometry R z}
def enhanced_hypothesis_with_factorial_unit (K : vector_field_and_frame_conditions) (R : ℕ) : Prop := FiniteDimensional ℚ K ∧ Module.finrank ℚ K ≤ R ∧
  ∃ d ≤ R, 0 < d ∧ ∀ z ∈ K, z ∈ Submodule.span ℚ {ω | is_symplectic_form K d ω}

def cyclotomic_field_properties : Prop := ∀ R, growth_param_conditions R → enhanced_hypothesis_with_factorial_unit (cyclotomic_field_class R) (A 9 R) ∧ IsGalois ℚ (cyclotomic_field_class R) ∧ (∀ z, vanishing_ideal_cone_geometry R z → is_symplectic_form (cyclotomic_field_class R) (R + 1).factorial z) ∧
  ∃ θ, vanishing_ideal_cone_geometry (A 1 R) θ ∧ IsIntegral ℤ θ ∧ ℚ⟮θ⟯ = cyclotomic_field_class R
def prime_nondivisor_existence : Prop := ∀ R (f : Polynomial ℤ), growth_param_conditions R → f.natDegree ≤ R → (∀ i, |f.coeff i| ≤ R) → f.Monic → 0 < f.natDegree →
  Le R 30 (extract_witness_from_existential_bounded_field_degree_framework fun h : monic_separable_prime_divisibility ∧ f.Monic ∧ 0 < f.natDegree ∧ (f.map (Int.castRingHom ℚ)).Separable => h.1 f h.2.1 h.2.2.1 h.2.2.2)
def derivative_evaluation_bound : Prop := uniform_property_across_locals fun Ω _ _ N normalized_valuation_ratio_diophantine_approximation_and_valuation => ∀ (ι : Type) [Fintype ι] (n : ℕ) (G : ι → Ω) (b b' : Fin n → ι) (P : MvPolynomial ι ℂ)
  (Q : ι → Fin n → MvPolynomial ι ℂ) (l : ℂ) (Λ : Fin N → ℂ) (K : vector_field_and_frame_conditions) (R d : ℕ), growth_param_conditions R → enhanced_hypothesis_with_factorial_unit K R → Fintype.card ι + n + N ≤ R →
  0 < d → d ≤ R → (P.totalDegree ≤ R ∧ ∀ t r, (Q t r).totalDegree ≤ R) → (∀ ν, is_symplectic_form K d (P.coeff ν) ∧ ∀ t r, is_symplectic_form K d ((Q t r).coeff ν)) →
  is_symplectic_form K d l → (∀ a, is_symplectic_form K d (Λ a) ∧ ∀ r, is_symplectic_form K d (normalized_valuation_ratio_diophantine_approximation_and_valuation.cons_vector [a] (G (b r)))) → (∀ t, is_symplectic_form K d (normalized_valuation_ratio_diophantine_approximation_and_valuation.ev (G t))) → normalized_valuation_ratio_diophantine_approximation_and_valuation.ev (aeval G P) = 1 →
  (∀ a t, aeval G P * normalized_valuation_ratio_diophantine_approximation_and_valuation.d a (G t) = ∑ r, aeval G (Q t r) * normalized_valuation_ratio_diophantine_approximation_and_valuation.d a (G (b r))) →
  (∀ w r, normalized_valuation_ratio_diophantine_approximation_and_valuation.cons_vector w (G (b' r)) = l * (w.map Λ).prod * normalized_valuation_ratio_diophantine_approximation_and_valuation.cons_vector w (G (b r))) →
  (∀ w : List (Fin N), 2 ≤ w.length →
    ((l * (w.map Λ).prod) • (1 : sq_matrix n ℂ) - of fun r s => normalized_valuation_ratio_diophantine_approximation_and_valuation.ev (aeval G (Q (b' r) s))).det ≠ 0) →
  Le R 40 fun c => ∀ M, almost_complex_lattice_automorphic.N.spectral_gap_data K (normalized_valuation_ratio_diophantine_approximation_and_valuation.derivation_orbit_set G M) (2 ^ (M + 2) ^ c)
def flatness_vanishing_criterion : Prop := uniform_property_across_locals fun Ω _ _ N normalized_valuation_ratio_diophantine_approximation_and_valuation => IsDomain Ω → normalized_valuation_ratio_diophantine_approximation_and_valuation.Loc → ∀ (κ : Type) [Fintype κ] (φ : κ → Ω) (I : Fin (N + 1) → κ) R, growth_param_conditions R →
  Fintype.card κ + N ≤ R → normalized_valuation_ratio_diophantine_approximation_and_valuation.ev (normalized_valuation_ratio_diophantine_approximation_and_valuation.ideal_map_preservation (φ ∘ I)).det ≠ 0 → (∀ a, ∃ e ≤ R, ∃ P : MvPolynomial (Option (Fin (N + 1))) ℂ, P ≠ 0 ∧
    P.IsHomogeneous e ∧ aeval (fun o : Option _ => φ (o.elim a I)) P = 0) →
  Le R 30 fun c => ∀ e (P : MvPolynomial κ ℂ), P.IsHomogeneous e → normalized_valuation_ratio_diophantine_approximation_and_valuation.Flat (c * e) (aeval φ P) → aeval φ P = 0
def integral_lift_result : Prop := ∀ R K r, growth_param_conditions R → enhanced_hypothesis_with_factorial_unit K R → r ≤ R → Le R 30 (extract_witness_from_existential_bounded_field_degree_framework fun h : almost_complex_lattice_automorphic.transcendence_flatness_framework.integral_lift_result ∧ FiniteDimensional ℚ K => h.1 K r h.2)
def self_referential_le_bound_2 : Prop := ∀ R K N k, growth_param_conditions R → N + k ≤ R → Le R 30 (extract_witness_from_existential_bounded_field_degree_framework fun h : almost_complex_lattice_automorphic.transcendence_flatness_framework.self_referential_le_bound_2 => h K N k)

def nonsingular_matrix_diagonalization : Prop := ∀ (R N : ℕ) (J W : sq_matrix (N + 1) ℂ) (T : sq_matrix N ℂ), growth_param_conditions R → N < R → (∀ i j, vanishing_ideal_cone_geometry R (J i j)) → (∀ i, vanishing_ideal_cone_geometry R (W i 0)) → W.det ≠ 0 →
  J * W = W * fromBlocks_2 1 0 T → ⨆ μ, Module.End.eigenspace T.mulVecLin μ = ⊤ → (T - 1).det ≠ 0 →
  ∃ (P : sq_matrix N ℂ) (Λ : Fin N → ℂ), P.det ≠ 0 ∧ T * P = P * diagonal Λ ∧ (∀ a, vanishing_ideal_cone_geometry (A 30 R) (Λ a)) ∧ ∀ i j, vanishing_ideal_cone_geometry (A 30 R) ((W * fromBlocks_2 1 0 P) i j)
def differential_matrix_data {κ : Type} (Z : (κ → ℂ) → Prop) : Prop := ∀ p, Z p → ∀ s : ℂ, s ≠ 0 → Z (s • p)
def definable_lattice_transfer : Prop := ∀ (κ τ : Type) [Fintype κ] [Fintype τ] (Z : (κ → ℂ) → Prop) (u : τ → κ) R, growth_param_conditions R → Fintype.card κ + Fintype.card τ ≤ R →
  complex_invariance R Z → differential_matrix_data Z → (∃ P ≠ 0, ∀ p, Z p → eval (p ∘ u) P = 0) → Le R 20 fun e => ∃ P ≠ 0, P.IsHomogeneous e ∧ ∀ p, Z p → eval (p ∘ u) P = 0
def valuation_ring_membership_criterion : Prop := ∀ (σ : Type) [Fintype σ] (𝓕 : Set ((σ → ℂ) → ℂ)) (g : (σ → ℂ) → ℂ) R, growth_param_conditions R → Fintype.card σ ≤ R →
  (∀ f ∈ insert g 𝓕, hermitian_complex_structure ℂ R f) → (∀ x, (∀ i, IsAlgebraic ℚ (x i)) → (∀ f ∈ 𝓕, f x = 0) → g x = 0) →
  ∀ O : ValuationSubring ℂ, O.valuation ((A 9 R).factorial : ℂ) = 1 → ∀ x, (∀ i, x i ∈ O) → (∀ f ∈ 𝓕, O.valuation (f x) < 1) →
    O.valuation (g x) < 1
def derivation_multiplication_rule {Ω ι : Type} [CommRing Ω] [Algebra ℂ Ω] {N : ℕ} (normalized_valuation_ratio_diophantine_approximation_and_valuation : almost_complex_lattice_automorphic.transcendence_flatness_framework.derivation_eval_structure Ω N) (G : ι → Ω) (b : Fin (N + 1) → ι) (P : MvPolynomial ι ℂ)
    (Q : ι → Fin (N + 1) → MvPolynomial ι ℂ) : Prop := normalized_valuation_ratio_diophantine_approximation_and_valuation.ev (aeval G P) = 1 ∧ ∀ t, aeval G P * G t = ∑ r, aeval G (Q t r) * G (b r) ∧
  ∀ a, aeval G P * normalized_valuation_ratio_diophantine_approximation_and_valuation.d a (G t) = ∑ r, aeval G (Q t r) * normalized_valuation_ratio_diophantine_approximation_and_valuation.d a (G (b r))
def degree_reduction_with_derivation : Prop := uniform_property_across_locals fun Ω _ _ N normalized_valuation_ratio_diophantine_approximation_and_valuation => IsDomain Ω → ∀ (ι : Type) [Fintype ι] (G : ι → Ω) (b : Fin (N + 1) → ι) (Z : (ι → ℂ) → Prop) R j P Q,
  growth_param_conditions R → Fintype.card ι + N + j < R → complex_invariance R Z → differential_matrix_data Z →
  (∀ e (f : MvPolynomial ι ℂ), f.IsHomogeneous e → (aeval G f = 0 ↔ ∀ p, Z p → eval p f = 0)) → (normalized_valuation_ratio_diophantine_approximation_and_valuation.ideal_map_preservation (G ∘ b)).det ≠ 0 →
  (∀ t, ∃ e, ∃ f : MvPolynomial (Option (Fin (N + 1))) ℂ, f ≠ 0 ∧ f.IsHomogeneous e ∧ aeval (fun o : Option _ => G (o.elim t b)) f = 0) →
  (∀ t, vanishing_ideal_cone_geometry R (normalized_valuation_ratio_diophantine_approximation_and_valuation.ev (G t))) → (P.IsHomogeneous j ∧ ∀ t r, (Q t r).IsHomogeneous j) → derivation_multiplication_rule normalized_valuation_ratio_diophantine_approximation_and_valuation G b P Q →
  ∃ P' Q', (analytic_path_structure (A 40 R) P' ∧ ∀ t r, analytic_path_structure (A 40 R) (Q' t r)) ∧ derivation_multiplication_rule normalized_valuation_ratio_diophantine_approximation_and_valuation G b P' Q'

def cyclic_vector_property_cartan_subalgebra_spectral {n : ℕ} (K : vector_field_and_frame_conditions) (q : ℕ) (α g : sq_matrix n ℚ) : Prop := ∀ v (μ : ℂ), le_pow_base_bound α *ᵥ v = μ • v → ∃ l, is_symplectic_form K q l ∧ le_pow_base_bound g *ᵥ v = l • v
def diophantine_witness_extraction (D : data_bundle_almost_complex_lattice_automorphic) (y : vec_2 D.n ℝ) := extract_witness_from_existential_bounded_field_degree_framework fun h : eigenspace_valuation_result ∧ D.matrix_entrywise_bounded_analytic y => h.1 D y h.2
def valuation_subring_approximation_data (D : data_bundle_almost_complex_lattice_automorphic) (y : vec_2 D.n ℝ) (K : vector_field_and_frame_conditions) (α : sq_matrix D.n ℚ) (N₀ c : ℕ) : Prop := ∀ Z N : ℕ, 2 ≤ Z → 0 < N → N ≤ 2 ^ Z →
  ∃ (l q : ℕ) (O : ValuationSubring ℂ), l.Prime ∧ Z < l ∧ ¬ l ∣ N ∧ l ∣ q ∧ 0 < q ∧ q ≤ Z ^ c ∧ O.valuation (l : ℂ) < 1 ∧
    O.valuation (N₀ : ℂ) = 1 ∧ ∀ σ : ℂ ≃+* ℂ, ∃ g, diophantine_approx_class D q g ∧ (map_submodule_by_linear D g y = y ∧ cyclic_vector_property_cartan_subalgebra_spectral K q α g) ∧ ∀ i j,
      O.valuation ((le_pow_base_bound g * (D.filter_add_step y).map σ : sq_matrix D.n ℂ) i j) < 1 ∧ ((1 - (D.filter_add_step y).map σ) * le_pow_base_bound g⁻¹ : sq_matrix D.n ℂ) i j ∈ O
def step_two_vanishing_transfer : Prop := ∀ D R y N₀, bounded_integral_element_bounded_integrality D R → main_structure_valuation_subgroup_factorization D R y → 0 < N₀ → N₀ ≤ R → ∃ α, (Le R 80 fun q => 0 < q ∧ diophantine_approx_class D q α) ∧ neighborhood_structure (A 80 R) α ∧
  diophantine_witness_extraction D y α ∧ Le R 80 (valuation_subring_approximation_data D y (cyclotomic_field_class R) α N₀)
def reduction_and_galois_descent : Prop := ∀ D R, ∀ y ∈ D.X, bounded_integral_element_bounded_integrality D R → bounded_group_generation D 3 R → coordinate_integrality ℝ R y → Le R 60 fun N₀ => ∃ Δ,
  extract_witness_from_exists_bounded_complexity_and_field_extension (fun h : almost_complex_lattice_automorphic.H.reduction_and_galois_descent ∧ y ∈ D.X ∧ ∀ i j, IsAlgebraic ℚ (D.filter_add_step y i j) => h.1 D y h.2.1 h.2.2) N₀ Δ

def theta_span_condition_cyclotomic_field_height_bounds {κ : Type} (D : data_bundle_almost_complex_lattice_automorphic) (θ : vec_2 D.n ℝ → κ → ℂ) (p : κ → ℂ) : Prop := ∃ x ∈ D.X, ∃ s : ℂ, s ≠ 0 ∧ p = s • θ x
section
variable {D : data_bundle_almost_complex_lattice_automorphic} (C : D.galois_descent_data_approximation_admissibility) (c : chart_data_structure D) (k R : ℕ)
def height_pi_product (z : ℂ) : Prop := z ≠ 0 ∧ ∀ I : Fin (c.N + 1) → _, ∃ Q : MvPolynomial _ ℂ, Q.IsHomogeneous ((c.N + 1) * k + 1) ∧
  (∀ ν, vanishing_ideal_cone_geometry R (Q.coeff ν)) ∧ ∀ x ∈ D.X, z * transfer_structure_congruence.taylor_determinant c (coefficient_true_branch C ∘ I) x ^ k = eval (C.θ 3 x) Q
def theta_moment_conditions (y : vec_2 D.n ℝ) (α : sq_matrix D.n ℚ) : Prop := ∃ M k', 0 < M ∧ 3 ∣ M ∧ good_tuple_structure_polynomial_representation_and_determinant_solvers.p_adic_condition D M (C.θ M) k' ∧ k' + C.r M ≤ R ∧
  (∀ i, D.symplectic_change_of_basis M k (e_is_idempotent α k (coefficient_true_branch C i))) ∧ complex_invariance R (theta_span_condition_cyclotomic_field_height_bounds D (C.θ M)) ∧ contraction_like_map R (C.θ M y) ∧ contraction_like_map R (C.θ 3 y) ∧ ∀ i,
    transcendence_period_bounds D (vanishing_ideal_cone_geometry R) k (C.θ M) (fun x j => coefficient_true_branch C i x ^ (k' - 1) * coefficient_true_branch C j x) ∧
    transcendence_period_bounds D (vanishing_ideal_cone_geometry R) k (C.θ M) fun x j => coefficient_true_branch C i x ^ (k' - 1) * e_is_idempotent α k (coefficient_true_branch C j) x
structure main_hypothesis_bundle_cyclotomic_field_height_bounds (ζ z : ℂ) (y : vec_2 D.n ℝ) (α : sq_matrix D.n ℚ) : Prop where
  sd : bounded_integral_element_bounded_integrality D R ∧ main_structure_valuation_subgroup_factorization D R y ∧ neighborhood_structure R α ∧ c.N + k + C.r 3 ≤ R
  eqv_scaling : diophantine_approximation_condition_form_preservation_diophantine C c k ζ z ∧ height_pi_product C c k R z
  fiber_norm_scaling : diophantine_witness_extraction D y α
  one_point_to_pair_snd : theta_moment_conditions C k R y α
end
def scaling_existence_property : Prop := induction_scheme_wrapper_transcendence_flatness_framework fun _ C c k => ∀ R z ζ, height_pi_product C c k R z → is_admissible_algebraic_number C ζ → cyclotomic_field_class R ≤ ℚ⟮ζ⟯ → diophantine_approximation_condition_form_preservation_diophantine C c k ζ z
def integral_domain_embedding_with_height_bound : Prop := induction_scheme_wrapper_transcendence_flatness_framework fun D C c k => ∀ R ζ z y α, main_hypothesis_bundle_cyclotomic_field_height_bounds C c k R ζ z y α → ∃ (Ω : Type) (_ : CommRing Ω) (_ : Algebra ℂ Ω) (normalized_valuation_ratio_diophantine_approximation_and_valuation : almost_complex_lattice_automorphic.transcendence_flatness_framework.derivation_eval_structure Ω c.N)
  (τ : symplectic_family_condition D →ₐ[ℂ] Ω) (e : Ω) (K : vector_field_and_frame_conditions) (c₀ : ℕ) (t : Fin (C.r 3) → symplectic_family_condition D), IsDomain Ω ∧ normalized_valuation_ratio_diophantine_approximation_and_valuation.Loc ∧ e ≠ 0 ∧ (enhanced_hypothesis_with_factorial_unit K (A 250 R) ∧ c₀ ≤ A 250 R) ∧
  (∀ f, τ f = 0 ↔ ∀ x ∈ D.X, f.1 x = 0) ∧ (∀ i, (t i).1 = coefficient_true_branch C i) ∧ (∃ I, normalized_valuation_ratio_diophantine_approximation_and_valuation.ev (normalized_valuation_ratio_diophantine_approximation_and_valuation.ideal_map_preservation ((fun i => e * τ (t i)) ∘ I)).det ≠ 0) ∧
  ∀ q M, 0 < q → almost_complex_lattice_automorphic.N.spectral_gap_data K (normalized_valuation_ratio_diophantine_approximation_and_valuation.derivation_orbit_set (fun i => e * τ (t i)) M ∪ normalized_valuation_ratio_diophantine_approximation_and_valuation.derivation_orbit_set (fun f : {f : symplectic_family_condition D // ∃ g a, character_span_and_polynomial_separation D q g ∧ (map_submodule_by_linear D g y = y ∧
    cyclic_vector_property_cartan_subalgebra_spectral (cyclotomic_field_class R) q α g) ∧ f.1 = z • sign_form C c k g a} => e ^ ((c.N + 1) * k + 1) * τ f.1) M) (2 ^ (M + q + 2) ^ c₀)
def main_claim_60_from : Prop := induction_scheme_wrapper_transcendence_flatness_framework fun D C c k => ∀ R ζ z y α, main_hypothesis_bundle_cyclotomic_field_height_bounds C c k R ζ z y α → complex_invariance R (theta_span_condition_cyclotomic_field_height_bounds D (C.θ 3)) → Le R 320 fun c₀ => ∀ q, 0 < q →
  ∃ (n : ℕ) (p : Polynomial _), 0 < n ∧ monic_bounded_coeff_condition p ((q + 2) ^ c₀) ∧ homogeneous_scaling_property ((c.N + 1) * k + 1) p ∧ ∀ g, diophantine_approx_class D q g →
    (map_submodule_by_linear D g y = y ∧ cyclic_vector_property_cartan_subalgebra_spectral (cyclotomic_field_class R) q α g) → ∀ a, ∀ x ∈ D.X, p.eval₂ (eval_ring_hom_transcendence_valuation_bounds_3 (C.θ 3 x)) (n * (z * sign_form C c k g a x)) = 0
variable (F : ℕ → ℕ)
def both_parts_in_set {D : data_bundle_almost_complex_lattice_automorphic} (C : D.galois_descent_data_approximation_admissibility) (R : ℕ) : Prop := bounded_integral_element_bounded_integrality D R ∧ bounded_group_generation D 3 R ∧ vanishing_ideal_cone_geometry R (C.ζ 3) ∧ complex_invariance R (theta_span_condition_cyclotomic_field_height_bounds D (C.θ 3)) ∧ ∃ c k z y,
  good_tuple_structure_polynomial_representation_and_determinant_solvers.p_adic_condition D 3 (C.θ 3) k ∧ c.N + k + C.r 3 ≤ R ∧ height_pi_product C c k R z ∧ main_structure_valuation_subgroup_factorization D R y ∧
    ∀ B ≥ R, ∀ q ≤ B, ∀ α, 0 < q → diophantine_approx_class D q α → neighborhood_structure B α → theta_moment_conditions C k (F B) y α
def Ab_condition_def : Prop := ∀ F, fast_growing_structure F → ∀ (D : data_bundle_almost_complex_lattice_automorphic) (C : D.galois_descent_data_approximation_admissibility) R, both_parts_in_set F C R → fast_growing_bounds_algebraic.H.existence_of_zeta_m_c (iterate_99 F R) C
def triple_iterated_tower_condition : Prop := ∀ F, fast_growing_structure F → ∀ S, uniform_filtration_lift_structure F S → diophantine_approximation_and_covering.matrix_entrywise_bounded_analytic F → approximation_data_main.valuation_pair_statement F → approximation_data_main.main_axiom_system F S → approximation_data_main.coefficient_bound_instance F S → irreducible_triple_structure.valuation_extension_with_polynomial_constraints (iterate_99 F) →
  ∀ D R, bounded_integral_element_bounded_integrality D R → both_parts_in_set (iterate_99^[3] F) (S.C D) (iterate_99^[3] F R)
def m_def_14 : Prop := ∀ F (D : data_bundle_almost_complex_lattice_automorphic) (C : D.galois_descent_data_approximation_admissibility) R k, both_parts_in_set F C R → (∀ i, D.symplectic_change_of_basis 3 k fun y => C.θ 3 y i) →
  ∃ ζ, vanishing_ideal_cone_geometry (A 1 R) ζ ∧ extract_witness_from_existential_bounded_field_degree_framework (fun h : almost_complex_lattice_automorphic.H.m_def_14 ∧ ∀ i, D.symplectic_change_of_basis 3 k fun y => C.θ 3 y i => h.1 D C k h.2) ζ
end fast_growing_bounds_algebraic.transcendence_flatness_framework
