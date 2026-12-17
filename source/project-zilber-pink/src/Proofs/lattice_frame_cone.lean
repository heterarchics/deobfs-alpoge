import Proofs.good_pair_p_adic_structure
import Proofs.derivation_flatness

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.transfer_data_structure_lie_adjugation_intertwining
open Matrix almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2 Filter Topology
open frobenius_lift_framework (rule_entry OpSubgroupStructure Eqv map_int_to_rat complex_structure_matrix integrated trace_JAJA)

def power_series_expansion_field_extension_approximation (φ : ℂ → ℂ) (S : PowerSeries ℂ) : Prop :=
  AnalyticAt ℂ φ 0 ∧ ∀ n, PowerSeries.coeff n S = iteratedDeriv n φ 0 / n.factorial
section
variable {D : data_bundle_almost_complex_lattice_automorphic} (s : approx_condition_A)
abbrev period_domain_seminorm_axiom_bundle (D : data_bundle_almost_complex_lattice_automorphic) := Matrix (Fin s.s.N) (Fin D.n) ℂ
def analytic_path_structure (E : period_domain_seminorm_axiom_bundle s D) (Z : vec_2 s.s.N ℂ) (x : vec_2 D.n ℝ) : Prop := x ∈ D.X ∧ matrix_degree_bounded.Frame s.s x (ex s.H (-Z) * E)
def structure_factorization_bound (E : period_domain_seminorm_axiom_bundle s D) (Z : vec_2 s.s.N ℂ) (w : ℂ → vec_2 D.n ℝ) : Prop := ad s.H.L ℂ Z ^ 3 = 0 ∧ ∀ᶠ z in 𝓝 (0 : ℂ), analytic_path_structure s E (z • Z) (w z)
def filtration_structure_filtration_weight_decomposition (Λ : algebraic_group_decomposition.lie_algebra_basis_structure s.l) (E : period_domain_seminorm_axiom_bundle s D) : Set (vec_2 D.n ℝ) := {x | ∃ Z, main_arithmetic_geometry_results s.H s.μ Λ Z ∧ analytic_path_structure s E Z x}
def isomorphism_data_affine_map_intertwining (Λ : algebraic_group_decomposition.lie_algebra_basis_structure s.l) (E : period_domain_seminorm_axiom_bundle s D) (S : Set (vec_2 D.n ℝ)) : Prop :=
  ∀ Z w, main_arithmetic_geometry_results s.H s.μ Λ Z → structure_factorization_bound s E Z w → ∀ᶠ z in 𝓝 (0 : ℂ), w z ∈ S
def weight_support_set (Λ : algebraic_group_decomposition.lie_algebra_basis_structure s.l) : Set (vec_2 s.s.N ℂ) := {a | ∀ i, a i ≠ 0 → s.H.wt i ∈ Λ}
def cone_image_property (U : nat_le_mul_class D.n) (t : vec_2 D.n ℤ) (y : vec_2 D.n ℝ) (Λ : algebraic_group_decomposition.lie_algebra_basis_structure s.l) (E : period_domain_seminorm_axiom_bundle s D) : Prop :=
  field_data D U t y ∧ analytic_path_structure s E 0 y ∧ E.mulVec '' product_at_index_definition D U t y = weight_support_set s Λ
def evaluate_group_homomorphism_at_point (Λ : algebraic_group_decomposition.lie_algebra_basis_structure s.l) : ℕ := Nat.card {i // s.H.wt i ⬝ᵥ s.μ = -1 ∧ s.H.wt i ∈ Λ}
end
def universal_frame_implication (Q : ∀ (D : data_bundle_almost_complex_lattice_automorphic) (s : approx_condition_A), period_domain_seminorm_axiom_bundle s D → vec_2 D.n ℝ → Prop) : Prop := ∀ D s E y, analytic_path_structure s E 0 y → Q D s E y
def exponential_map_uniqueness_condition : Prop := universal_frame_implication fun D s E y => (∀ x, analytic_path_structure s E 0 x → x = y) ∧ (∀ q, Lie.is_good_transform s.H.L q → strict_weight_vanishing s.H s.μ q → analytic_path_structure s (q * E) 0 y) ∧
  (∀ E', analytic_path_structure s E' 0 y → ∃ q, Lie.is_good_transform s.H.L q ∧ strict_weight_vanishing s.H s.μ q ∧ E' = q * E) ∧
  (∀ d α E', matrix_degree_bounded.multiplier_structure D D d α → E' * matrix_degree_bounded.le_pow_base_bound α = E → analytic_path_structure s E' 0 (matrix_degree_bounded.transpose_2 α y)) ∧ ∀ Z, ad s.H.L ℂ Z ^ 3 = 0 → (∃ w, structure_factorization_bound s E Z w) ∧
    ∀ w, structure_factorization_bound s E Z w → AnalyticAt ℂ (fun z => D.co D.y₀ (w z)) 0 ∧ (fun z => w z - y) =O[𝓝 0] fun z => z
def orbit_separated_by_polynomials : Prop := universal_frame_implication fun D s E _ => ∀ V y₁, D.compatible_tau_lie V y₁ → ∃ T : Set (MvPolynomial (Fin s.s.N) ℂ), ∀ Z x,
  main_arithmetic_geometry_results s.H s.μ ⊤ Z → analytic_path_structure s E Z x → (x ∈ D.shifted_set V y₁ ↔ ∀ P ∈ T, MvPolynomial.eval Z P = 0)
def orbit_covered_by_translates : Prop := universal_frame_implication fun D s E _ => ∀ Λ M U y₀, D.compatible_tau_lie U y₀ → isomorphism_data_affine_map_intertwining s Λ E (jet_universe_contains_special_set (D.tag_of M) (D.shifted_set U y₀)) →
  ∃ γ ∈ D.tag_of M, filtration_structure_filtration_weight_decomposition s Λ E ⊆ multiplicative_action_instance γ '' D.shifted_set U y₀
def orbit_stability_under_group_elements : Prop := universal_frame_implication fun _ s E _ => ∀ Λ, ∀ q ∈ algebraic_group_decomposition.G s.H Λ ⊤, strict_weight_vanishing s.H s.μ q → isomorphism_data_affine_map_intertwining s Λ (q * E) (filtration_structure_filtration_weight_decomposition s Λ E)
def orbit_local_density_condition : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) s U t y Λ (E : period_domain_seminorm_axiom_bundle s D), cone_image_property s U t y Λ E → filtration_structure_filtration_weight_decomposition s Λ E ⊆ D.shifted_set U y ∧ evaluate_group_homomorphism_at_point s Λ = D.product_height U y ∧
  ∀ᶠ x in 𝓝[D.shifted_set U y] y, x ∈ filtration_structure_filtration_weight_decomposition s Λ E

variable {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {p : ℕ}
def weight_function_sieve_bilinear_intersection_axioms (C : D.galois_descent_data_approximation_admissibility) (v : rule_entry p) (κ : ℕ) (f : vec_2 D.n ℝ → ℂ) (y : vec_2 D.n ℝ) : ℝ := v.ν (f y) / trace_JAJA C v y ^ κ
def lattice_reindexing_linear_maps (D : data_bundle_almost_complex_lattice_automorphic) {p : ℕ} (j M : ℕ) (k : sq_matrix D.n (contraction_like_map p)) : Set (sq_matrix D.n ℚ) := {α | matrix_degree_bounded.multiplier_structure D D (p ^ j) α ∧ p_adic_approximation_p_adic_valuation_galois_2 M (semiconj_map p α) k}
def function_space_approximation_property : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (C : D.galois_descent_data_approximation_admissibility) p (v : rule_entry p) k M, good_tuple_structure_polynomial_representation_and_determinant_solvers.p_adic_condition D 3 (C.θ 3) k → 0 < M → 3 ∣ M →
  (∀ κ f, (complex_structure_matrix C v M κ f → D.symplectic_change_of_basis M (k * κ) f) ∧ (D.symplectic_change_of_basis M (k * κ) f → ∃ a : ℂ, a ≠ 0 ∧ complex_structure_matrix C v M κ (a • f))) ∧
  (∀ y ∈ D.X, ∃ (κ : ℕ) (g : vec_2 D.n ℝ → ℂ), g y ≠ 0 ∧ ∀ a, complex_structure_matrix C v M κ fun x => g x * C.θ M x a) ∧
  (∀ S, transfer_structure_congruence.compatible_subring_structure D M S → ∀ y ∈ D.X, y ∉ S → ∃ κ f, complex_structure_matrix C v M κ f ∧ f y ≠ 0 ∧ ∀ x ∈ S, f x = 0) ∧
  ∀ (w : matrix_degree_bounded.transcendental_witness p) κ f i, (∀ x, x ∈ w.V ↔ v.ν x ≤ 1) → complex_structure_matrix C v M κ f → matrix_degree_bounded.shift_le_out w C M i fun x => f x / C.θ 3 x i ^ κ
def function_splitting_with_polynomial_annihilator : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (C : D.galois_descent_data_approximation_admissibility) k M κ f i, Top.is_zero_or_monomial D → good_tuple_structure_polynomial_representation_and_determinant_solvers.p_adic_condition D 3 (C.θ 3) k → 0 < M → 3 ∣ M → D.symplectic_change_of_basis M (k * κ) f →
  ∀ y ∈ D.X, C.θ 3 y i ≠ 0 → ∃ (n : ℕ) (g : Bool → vec_2 D.n ℝ → ℂ), (∀ x ∈ D.X, f x * C.θ 3 x i ^ n = g true x - g false x) ∧
    ∀ b, D.symplectic_change_of_basis M (k * (κ + n)) (g b) ∧ ∃ P : Polynomial (MvPolynomial (Fin (C.r 3)) ℂ),
      (∀ x ∈ D.X, C.θ 3 x i ≠ 0 → P.eval₂ (MvPolynomial.eval (matrix_quadratic_form_bounds.F.proportional_entries_from (C.θ 3) i x)) (g b x / C.θ 3 x i ^ (κ + n)) = 0) ∧
      P.derivative.eval₂ (MvPolynomial.eval (matrix_quadratic_form_bounds.F.proportional_entries_from (C.θ 3) i y)) (g b y / C.θ 3 y i ^ (κ + n)) ≠ 0
def finite_basis_and_unique_decomposition : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (d M : ℕ), 0 < M → (∃ T : Finset (sq_matrix D.n ℚ), ∀ α, matrix_degree_bounded.multiplier_structure D D d α → ∃ β ∈ T, ∃ γ ∈ D.tag_of M,
    α = int_vec_to_rat γ * β) ∧ ∀ (p j : ℕ) (k : sq_matrix D.n (contraction_like_map p)), M.Coprime p → ∃ T : Finset (sq_matrix D.n ℚ), T.card ≤ p ^ (2 * j * D.n ^ 2) ∧
    ↑T ⊆ lattice_reindexing_linear_maps D j M k ∧ ∀ α ∈ lattice_reindexing_linear_maps D j M k, ∃! β, β ∈ T ∧ ∃ γ ∈ D.tag_of M, α = int_vec_to_rat γ * β
def direct_sum_construction : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (C : D.galois_descent_data_approximation_admissibility) (p : ℕ) [Fact p.Prime] (v : rule_entry p) j a M κ f (k : sq_matrix D.n (contraction_like_map p)), OpSubgroupStructure p M → height_bound_condition_valuation_equivalence_asymptotics C v j a →
  complex_structure_matrix C v M κ f → (lattice_reindexing_linear_maps D j M k).Nonempty →
  ∃ (n : ℕ) (Ψ : vec_2 D.n ℝ → ℂ), 0 < n ∧ n ≤ p ^ (2 * j * D.n ^ 2) ∧ complex_structure_matrix C v M (n * κ) Ψ ∧ ∀ y ∈ D.X,
    (∀ β ∈ lattice_reindexing_linear_maps D j M k, weight_function_sieve_bilinear_intersection_axioms C v (n * κ) Ψ y ≤ weight_function_sieve_bilinear_intersection_axioms C v κ f (matrix_degree_bounded.transpose_2 β y) ∧ ∀ m, integrated D f (matrix_degree_bounded.transpose_2 β y) m → integrated D Ψ y m) ∧
    ∃ β ∈ lattice_reindexing_linear_maps D j M k, weight_function_sieve_bilinear_intersection_axioms C v κ f (matrix_degree_bounded.transpose_2 β y) ^ n ≤ p ^ ((a + 1) * κ * n) * weight_function_sieve_bilinear_intersection_axioms C v (n * κ) Ψ y
def main_implication_chain_field_extension_approximation_2 : Prop := function_space_approximation_property → finite_basis_and_unique_decomposition → valuation_bound_existence_p_adic_valuation_galois_2

def sub_equiv_inductive (s : approx_condition_A) {m : ℕ} {R A : Type} [CommRing R] [CommRing A] (t : Fin m → R) (B : Fin m → vec_2 s.s.N R)
    (ψ : R →+* PowerSeries A) (Z : vec_2 s.s.N A) : Prop := ∃ Y : sq_matrix s.s.N (PowerSeries A),
  Y.map PowerSeries.constantCoeff = 1 ∧ strict_weight_vanishing s.H s.μ (Y * ex s.H fun i => .X * .C (Z i)) ∧
    Y.map PowerSeries.derivativeFun = ad s.H.L _ (∑ j, (ψ (t j)).derivativeFun • fun c => ψ (B j c)) * Y
def power_series_uniqueness_field_extension_approximation : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (C : D.galois_descent_data_approximation_admissibility) (s : approx_condition_A) K N (g : matrix_degree_bounded.tale_data_structure C s.s K N) (ψ ψ' : g.R →+* PowerSeries ℂ) Z,
  (∀ r, (ψ r).constantCoeff = (ψ' r).constantCoeff) → (∀ a, ψ (g.o a) = ψ' (g.o a)) → sub_equiv_inductive s g.t g.A ψ Z → sub_equiv_inductive s g.t g.A ψ' Z → ψ = ψ'
def power_series_existence_with_meromorphic_condition : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (C : D.galois_descent_data_approximation_admissibility) (s : approx_condition_A) K N (g : matrix_degree_bounded.tale_data_structure C s.s K N) x y E Z w, g.is_pull_family x y E → structure_factorization_bound s E Z w →
  ∃ ψ : g.R →+* PowerSeries ℂ, (∀ r, (ψ r).constantCoeff = x r) ∧ (∀ a, ψ (g.o a) = .C (x (g.o a))) ∧ sub_equiv_inductive s g.t g.A ψ Z ∧
    ∀ j, power_series_expansion_field_extension_approximation (fun z => matrix_quadratic_form_bounds.F.proportional_entries_from (C.θ 3) g.i (w z) j) (ψ (g.f j))
def p_adic_power_series_lift_with_evaluation : Prop := universal_property_over_primes fun {p} e _ => ∀ (R : Type) [CommRing R] (a : matrix_inverse_data e.s.N e.s.m R) (x : R →+* e.w.V) (Z : vec_2 e.s.N e.w.V),
  a.base_change_data p e.H e.μ ⊤ → ad e.H.L _ Z ^ 3 = 0 → ∃ ψ : R →+* PowerSeries e.w.V, PowerSeries.constantCoeff.comp ψ = x ∧
    (∀ c, (∀ i, a.d i c = 0) → ψ c = .C (x c)) ∧ sub_equiv_inductive e.toapprox_condition_A a.t a.A ψ ((p : e.w.V) • Z) ∧
    ∀ ev : PowerSeries e.w.V →ₐ[e.w.V] e.w.V, ∃ Y, weight_decomposition_data e.H a (Ideal.span {(p : e.w.V)}) x (ev.toRingHom.comp ψ) Y ∧
      strict_weight_vanishing e.H e.μ (Y * ex e.H ((ev .X * p) • Z))
def multivariate_evaluation_existence_and_valuation_bound : Prop := ∀ p (e : Loc p) (m : ℕ), (∀ τ : Fin m → e.w.V, (∀ i, e.v.ν (τ i).1 < 1) →
    ∃! ev : MvPowerSeries (Fin m) e.w.V →ₐ[e.w.V] e.w.V, ∀ i, ev (.X i) = τ i) ∧
  (∀ ring_hom_3 : MvPowerSeries (Fin m) e.W →+* e.w.V, (∀ x, ring_hom_3 (.C x) = e.ι x) →
    ∃ ev : MvPowerSeries (Fin m) e.w.V →ₐ[e.w.V] e.w.V, ev.toRingHom.comp (MvPowerSeries.map e.ι) = ring_hom_3) ∧
  ∀ (G : MvPowerSeries (Fin m) e.w.V) (ev eval2_vanishing_specialized : MvPowerSeries (Fin m) e.w.V →ₐ[e.w.V] e.w.V) (A ρ : ℝ) (B : ℕ), 0 < B →
    (p : ℝ)⁻¹ ^ B ≤ ρ → ρ < 1 → (∀ i, e.v.ν (eval2_vanishing_specialized (.X i) - ev (.X i)).1 ≤ ρ) → (∀ alg_hom_var : _ →ₐ[e.w.V] e.w.V,
      (∀ i, e.v.ν (alg_hom_var (.X i) - ev (.X i)).1 ≤ (p : ℝ)⁻¹ ^ B) → e.v.ν (alg_hom_var G).1 ≤ p ^ (-A)) → e.v.ν (eval2_vanishing_specialized G).1 ≤ ρ ^ (A / B)

variable [Fact p.Prime] {e : p_adic_data_structure D C p}
def lie_algebra_data (M : ℕ) (k : sq_matrix D.n (contraction_like_map p)) (P : triplet_structure e) (y : vec_2 D.n ℝ) (E : symplectic_change_of_basis e) : Prop :=
  k ∈ unit_approximation_set D p 3 ∧ ∃ a ∈ unit_approximation_set D p M, filtration_structure_module_map_teichmuller_2.Eq P ⟨y, a * k, E⟩
def morphism_data_spectral_diophantine_framework (P : triplet_structure e) (h : sq_matrix e.s.N ℂ) : Prop := IsUnit h ∧ ∃ c x, ∃ k : sq_matrix e.s.N e.w.V, Lie.is_good_transform e.H.L k ∧ strict_weight_vanishing e.H e.μ k ∧
  shift_le_x P c x (h * k.map e.w.V.subtype)
def transcendence_setup_transcendence_approximation_main (P : triplet_structure e) (h : sq_matrix e.s.N ℂ) (Z : vec_2 e.s.N ℂ) (Q : triplet_structure e) : Prop := approx_pair_polynomial_approximation_bounds_2 P Q ∧ analytic_path_structure e.toapprox_condition_A (h⁻¹ * Q.E) Z Q.y
variable (e) in
def theta_function_properties_trace_identities_and_valuation_bounds (B : ℕ) (Z : vec_2 e.s.N ℂ) : Prop := ad e.H.L ℂ Z ^ 3 = 0 ∧ ∀ i, e.v.ν (Z i) ≤ (p : ℝ)⁻¹ ^ B
def antitone_cone_extension : Prop := uniformly_eventually_holds_p_adic_valuation_galois_2 fun {D _ p _} e _ => (∀ P : triplet_structure e, P.base_change_data → ∃ k y E, ∀ M, lie_algebra_data M k P y E) ∧
  (∀ M k (P : triplet_structure e) y E, OpSubgroupStructure p M → lie_algebra_data M k P y E →
    (∀ y' E', lie_algebra_data M k P y' E' ↔ ∃ γ ∈ D.tag_of M, y' = multiplicative_action_instance γ y ∧ E' * matrix_degree_bounded.le_pow_base_bound (int_vec_to_rat γ) = E) ∧
    (∀ Q, approximable_by_witness P Q → Q.base_change_data → ∃ y' E', lie_algebra_data M k Q y' E') ∧ ∀ j Q k' y' E', projector_pair_structure (p ^ j) P Q → lie_algebra_data M k' Q y' E' →
      ∃ α ∈ lattice_reindexing_linear_maps D j M (k' * k⁻¹), y' = matrix_degree_bounded.transpose_2 α y ∧ E' * matrix_degree_bounded.le_pow_base_bound α = E) ∧
  ∀ (P : triplet_structure e) h, morphism_data_spectral_diophantine_framework P h → (∀ M k y E, lie_algebra_data M k P y E → analytic_path_structure e.toapprox_condition_A (h⁻¹ * E) 0 y) ∧ ∀ Z, theta_function_properties_trace_identities_and_valuation_bounds e 1 Z →
    (∃ Q, transcendence_setup_transcendence_approximation_main P h Z Q) ∧ ∀ Q, transcendence_setup_transcendence_approximation_main P h Z Q → morphism_data_spectral_diophantine_framework Q (h * ex e.H Z) ∧ ∀ Q', transcendence_setup_transcendence_approximation_main P h Z Q' → filtration_structure_module_map_teichmuller_2.Eq Q Q'
def series_convergence_and_nonvanishing : Prop := uniformly_eventually_holds_p_adic_valuation_galois_2 fun {_ C p _} e _ => ∀ M k (P : triplet_structure e) c h (σ : Type) [Finite σ] (F : c.R →+* MvPowerSeries σ e.w.V), OpSubgroupStructure p M →
  shift_le_x P c (MvPowerSeries.constantCoeff.comp F) h → ∀ i f₀, matrix_degree_bounded.total_variable_type c i f₀ → ∀ κ f, complex_structure_matrix C e.v M κ f →
    ∃ G : MvPowerSeries σ e.w.V, ∀ (ev : MvPowerSeries σ e.w.V →ₐ[e.w.V] e.w.V) Q h' y E, approximable_by_witness P Q →
      shift_le_x Q c (ev.toRingHom.comp F) h' → lie_algebra_data M k Q y E → matrix_degree_bounded.matrix_inverse_data e.w C i y ∧ f y / C.θ 3 y i ^ κ = (ev G).1
def auxiliary_linear_relation : Prop := uniformly_eventually_holds_p_adic_valuation_galois_2 fun {_ C p _} e _ => ∀ M k (P : triplet_structure e) h y E Z w, OpSubgroupStructure p M → morphism_data_spectral_diophantine_framework P h → lie_algebra_data M k P y E → theta_function_properties_trace_identities_and_valuation_bounds e 1 Z →
  structure_factorization_bound e.toapprox_condition_A (h⁻¹ * E) Z w → ∃ i, matrix_degree_bounded.matrix_inverse_data e.w C i y ∧ ∀ κ f, complex_structure_matrix C e.v M κ f → ∃ S : PowerSeries e.w.V,
    power_series_expansion_field_extension_approximation (fun z => f (w z) / C.θ 3 (w z) i ^ κ) (S.map e.w.V.subtype) ∧ ∀ (ev : PowerSeries e.w.V →ₐ[e.w.V] e.w.V) Q y' E',
      transcendence_setup_transcendence_approximation_main P h ((ev .X).1 • Z) Q → lie_algebra_data M k Q y' E' → matrix_degree_bounded.matrix_inverse_data e.w C i y' ∧ f y' / C.θ 3 y' i ^ κ = (ev S).1
def goal_a : Prop := filtration_structure_module_map_teichmuller_2.self_referential_property → coherence_axiom → lift_uniqueness_condition → exponential_map_uniqueness_condition → function_space_approximation_property → function_splitting_with_polynomial_annihilator → power_series_uniqueness_field_extension_approximation → power_series_existence_with_meromorphic_condition → p_adic_power_series_lift_with_evaluation → multivariate_evaluation_existence_and_valuation_bound → antitone_cone_extension → series_convergence_and_nonvanishing → auxiliary_linear_relation
def deformation_convergence_property : Prop := uniformly_eventually_holds_p_adic_valuation_galois_2 fun {_ _ p _} e _ => ∀ Λ (P : triplet_structure e) (Δ : uniformizer_structure Λ P), (morphism_data_spectral_diophantine_framework P (e.C Δ.h) → ∃ ev, Δ.is_pull_family 0 P ev (e.C Δ.h)) ∧
  ∀ ρ U ev g, Δ.is_pull_family ρ U ev g → morphism_data_spectral_diophantine_framework U g ∧ ((p : ℝ)⁻¹ ≤ ρ → (∀ Z Q, theta_function_properties_trace_identities_and_valuation_bounds e 1 Z → transcendence_setup_transcendence_approximation_main U g Z Q → Z ∈ weight_support_set e.toapprox_condition_A Λ →
    ∃ eval2_vanishing_specialized g', Δ.is_pull_family ρ Q eval2_vanishing_specialized g') ∧ ∀ (B : ℕ) (eval2_vanishing_specialized : _ →+* e.w.V), 0 < B → (∀ x, eval2_vanishing_specialized (.C x) = e.ι x) →
      (∀ i, e.v.ν (eval2_vanishing_specialized (.X i) - ev (.X i)).1 ≤ (p : ℝ)⁻¹ ^ B) → ∃ Z Q g', main_arithmetic_geometry_results e.H e.μ Λ Z ∧ theta_function_properties_trace_identities_and_valuation_bounds e B Z ∧ transcendence_setup_transcendence_approximation_main U g Z Q ∧ Δ.is_pull_family ρ Q eval2_vanishing_specialized g')
def valuation_comparison_across_deformations : Prop := uniformly_eventually_holds_p_adic_valuation_galois_2 fun {D C p _} e _ => ∀ M k Λ (P : triplet_structure e) (Δ : uniformizer_structure Λ P) ρ U ev g y E U' eval2_vanishing_specialized g' y' E', OpSubgroupStructure p M → (p : ℝ)⁻¹ ≤ ρ →
  Δ.is_pull_family ρ U ev g → lie_algebra_data M k U y E → Δ.is_pull_family ρ U' eval2_vanishing_specialized g' → lie_algebra_data M k U' y' E' →
  (∀ S, transfer_structure_congruence.compatible_subring_structure D M S → isomorphism_data_affine_map_intertwining e.toapprox_condition_A Λ (g⁻¹ * E) S → isomorphism_data_affine_map_intertwining e.toapprox_condition_A Λ (g'⁻¹ * E') S) ∧ ∀ κ f, complex_structure_matrix C e.v M κ f →
    (∀ m, integrated D f y m → weight_function_sieve_bilinear_intersection_axioms C e.v κ f y' ≤ ρ ^ m) ∧ ∀ (A : ℝ) (B : ℕ), 0 < B → (∀ Z Q x F, main_arithmetic_geometry_results e.H e.μ Λ Z → theta_function_properties_trace_identities_and_valuation_bounds e B Z →
      transcendence_setup_transcendence_approximation_main U g Z Q → lie_algebra_data M k Q x F → weight_function_sieve_bilinear_intersection_axioms C e.v κ f x ≤ p ^ (-A)) → weight_function_sieve_bilinear_intersection_axioms C e.v κ f y' ≤ ρ ^ (A / B)
def theorem_package_B : Prop := filtration_structure_module_map_teichmuller_2.self_referential_property → exponential_map_uniqueness_condition → function_space_approximation_property → multivariate_evaluation_existence_and_valuation_bound → antitone_cone_extension → series_convergence_and_nonvanishing → auxiliary_linear_relation → deformation_convergence_property → valuation_comparison_across_deformations
def compatibility_of_approximation_chains : Prop := uniformly_eventually_holds_p_adic_valuation_galois_2 fun {D _ p _} e _ => ∀ M k k' (U U' Q Q' : triplet_structure e) h h' y E y' E' d α Z x F x' F', OpSubgroupStructure p M → morphism_data_spectral_diophantine_framework U h → morphism_data_spectral_diophantine_framework U' h' →
  lie_algebra_data M k U y E → lie_algebra_data M k' U' y' E' → matrix_degree_bounded.multiplier_structure D D d α → y' = matrix_degree_bounded.transpose_2 α y → E' * matrix_degree_bounded.le_pow_base_bound α = E → theta_function_properties_trace_identities_and_valuation_bounds e 2 Z → theta_function_properties_trace_identities_and_valuation_bounds e 2 ((h'⁻¹ * h) *ᵥ Z) →
  transcendence_setup_transcendence_approximation_main U h Z Q → transcendence_setup_transcendence_approximation_main U' h' ((h'⁻¹ * h) *ᵥ Z) Q' → lie_algebra_data M k Q x F → lie_algebra_data M k' Q' x' F' →
    ∃ γ ∈ D.tag_of M, ∃ γ' ∈ D.tag_of M, x' = multiplicative_action_instance γ' (matrix_degree_bounded.transpose_2 α (multiplicative_action_instance γ x))
def theorem_package_C : Prop := exponential_map_uniqueness_condition → function_space_approximation_property → multivariate_evaluation_existence_and_valuation_bound → antitone_cone_extension → auxiliary_linear_relation → compatibility_of_approximation_chains
def higher_order_valuation_estimate : Prop := uniformly_eventually_holds_p_adic_valuation_galois_2 fun {D C p _} e c => ∀ M k k' Λ (P P' : triplet_structure e) (Δ : uniformizer_structure Λ P) (Δ' : uniformizer_structure Λ P') (r j a : ℕ) A U U' A' h_dense hv_snd dioph_approx_bound
  h_pull_family_cond g₁ g₂ g₃ g₄ y E y' E', OpSubgroupStructure p M → 0 < r → height_bound_condition_valuation_equivalence_asymptotics C e.v j a → Δ.is_pull_family (p ^ (-1 / r : ℝ)) A h_dense g₁ → Δ.is_pull_family (p ^ (-1 / r : ℝ)) U hv_snd g₂ →
  Δ'.is_pull_family (p ^ (-1 / r : ℝ)) U' dioph_approx_bound g₃ → Δ'.is_pull_family (p ^ (-1 / r : ℝ)) A' h_pull_family_cond g₄ → projector_pair_structure (p ^ j) U' U →
  (∀ i i', e.v.ν ((g₂⁻¹ * g₃) i i') ≤ p ^ j) → lie_algebra_data M k A y E → lie_algebra_data M k' A' y' E' → ∀ κ f m, complex_structure_matrix C e.v M κ f → integrated D f y m →
    ∃ β ∈ lattice_reindexing_linear_maps D j M (k * k'⁻¹), weight_function_sieve_bilinear_intersection_axioms C e.v κ f (matrix_degree_bounded.transpose_2 β y') ≤ p ^ (((a + 1) * κ : ℝ) - m / (r ^ 2 * p ^ (c * (j + 1))))
def theorem_package_D : Prop := filtration_structure_module_map_teichmuller_2.self_referential_property → exponential_map_uniqueness_condition → direct_sum_construction → antitone_cone_extension → deformation_convergence_property → valuation_comparison_across_deformations → compatibility_of_approximation_chains → higher_order_valuation_estimate
def lifting_property_main_field_extension_approximation : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (p : ℕ) [Fact p.Prime] U t y j z, ∀ k ∈ unit_approximation_set D p 3, 3 < p → field_data D U t y →
  (∀ M, OpSubgroupStructure p M → ∃ x ∈ D.shifted_set U y, ∃ β ∈ lattice_reindexing_linear_maps D j M k, z = matrix_degree_bounded.transpose_2 β x) →
  ∃ x ∈ D.shifted_set U y, ∃ (w : ℕ → gl_int D.n), ∃ β₀ ∈ lattice_reindexing_linear_maps D j 3 k, z = matrix_degree_bounded.transpose_2 β₀ x ∧ structure_good_function (fun M => (w M).1) (k⁻¹ * semiconj_map p β₀) ∧
    ∀ M, OpSubgroupStructure p M → (w M ∈ D.tag_of 3 ∧ (w M).1 *ᵥ t = t ∧ ∀ a ∈ U, map_int_to_rat (w M).1 *ᵥ a ∈ U) ∧
      ∃ β ∈ lattice_reindexing_linear_maps D j M k, z = matrix_degree_bounded.transpose_2 β (multiplicative_action_instance (w M) x)
def implies_pseudo_eigencondition : Prop := filtration_structure_module_map_teichmuller_2.self_referential_property → extension_existence_property → coherence_axiom → exponential_map_uniqueness_condition → orbit_covered_by_translates → orbit_stability_under_group_elements → orbit_local_density_condition → direct_sum_construction → antitone_cone_extension → deformation_convergence_property → valuation_comparison_across_deformations → higher_order_valuation_estimate → lifting_property_main_field_extension_approximation → power_series_order_bound

end almost_complex_lattice_automorphic.transfer_data_structure_lie_adjugation_intertwining
