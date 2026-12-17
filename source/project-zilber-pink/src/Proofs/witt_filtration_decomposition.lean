import Proofs.integral_closure_basis
import Proofs.valuation_ring_lift
import Proofs.galois_descent_valuation_6

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.basis_existence_decomposition
open almost_complex_lattice_automorphic Matrix
open almost_complex_lattice_automorphic.W (integrality_conditions_main irreducibility_and_nonzero)
theorem rank_condition_equiv {σ K : Type} [Fintype σ] [Field K] {R : ℕ} {x : σ → K} : coordinate_integrality K R x ↔ vector_weight_support R x := ⟨fun h i => h (i, ()), fun h j => h j.1⟩
variable (F : Sc)
def frame_rank_factorization : Prop := ∀ R (σ : Type) [Fintype σ] (S : Set (σ → ℂ)), growth_param_conditions R → Fintype.card σ ≤ R → (∀ x ∈ S, vector_weight_support R x) →
  ∃ m ≤ F R, ∃ b : Module.Basis (Fin m) ℤ (Submodule.span ℤ S), ∀ i, vector_weight_support (F R) (b i).1
def subvariety_rank_equivalence : Prop := ∀ R n (U : nat_le_mul_class n), growth_param_conditions R → n ≤ R → (bounded_sum_inductive R U → transfer_structure_congruence.bounded_rational_submodule U (F R)) ∧ (transfer_structure_congruence.bounded_rational_submodule U R → bounded_sum_inductive R U)
def decomposition_conjecture : Prop := ∀ D R, bounded_integral_element_bounded_integrality D R → ∃ m ≤ D.n, ∃ (E : Fin m → data_bundle_almost_complex_lattice_automorphic) (π : ∀ j, Matrix (Fin (E j).n) (Fin D.n) ℚ)
  (ι : ∀ j, Matrix (Fin D.n) (Fin (E j).n) ℚ), (∀ j, bounded_integral_element_bounded_integrality (E j) (F R) ∧ irreducibility_and_nonzero (E j) ∧ neighborhood_structure (F R) (π j) ∧ neighborhood_structure (F R) (ι j) ∧ D.Hom (E j) (π j) ∧
    π j * ι j = 1 ∧ ∀ i, i ≠ j → π i * ι j = 0) ∧ (∀ y ∈ D.X, ∑ j, integrality_conditions_main (ι j * π j) y = y) ∧
    ∀ x, (∀ j, π j *ᵥ x = 0) → ∀ y ∈ D.X, ad D.L ℝ y *ᵥ int_to_rat_coe x = 0
def one_implies_rho : Prop := ∀ D 𝔱 R, bounded_integral_element_bounded_integrality D R → bounded_sum_inductive R 𝔱 → derivations_valuations_frobenius.One D 𝔱 → ∃ ρ : derivations_valuations_frobenius.triangular_group_structure D 𝔱, (∀ i, vector_weight_support (F R) (ρ.e i)) ∧ theta_function_properties_trace_identities_and_valuation_bounds (F R) ρ.ω
def universal_U_decomposition : Prop := ∀ D c 𝔱 U R, good_trivialization_at_R R D c 𝔱 → matrix_degree_bounded.good_submodule_condition c 𝔱 U → ∃ D₁ h_analytic_decomp φ z, valuation_frobenius_approximation.torus_chart_compatibility c 𝔱 U D₁ h_analytic_decomp φ z ∧ bounded_integral_element_bounded_integrality D₁ (F R) ∧ bounded_sum_inductive (F R) h_analytic_decomp ∧
  theta_function_properties_trace_identities_and_valuation_bounds (F R) φ ∧ vector_weight_support (F R) z
def uniqueness_via_bilinear_form : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) 𝔱 x R, bounded_by_s_class R D.L → bounded_sum_inductive R 𝔱 → filtration_structure_module_map_teichmuller_2.is_maximal_toroidal_subalgebra D 𝔱 x → ∃ δ₀, expressible_by_small_shifted_circuit.good_element_structure_valuation_integral_closure_convergence D 𝔱 δ₀ ∧ neighborhood_structure (F R) δ₀ ∧
  (∀ δ, filtration_structure_module_map_teichmuller_2.is_toroidal_homomorphism D 𝔱 δ → ∃ P : Polynomial ℚ, δ = Polynomial.aeval δ₀ P) ∧ ∃ P : Polynomial ℂ, D.embed_right_real x = Polynomial.aeval (matrix_degree_bounded.le_pow_base_bound δ₀) P
end fast_growing_bounds_algebraic.basis_existence_decomposition
