import Proofs.almost_complex_structure
import Proofs.irreducible_component_dimension

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic
open Matrix Complex MvPolynomial
open matrix_quadratic_form_bounds (sieve_parameter_conditions chain_threshold_structure is_algebraically_dependent zero_adjoined_range ex)

abbrev vec_2 (n : ℕ) (R : Type) := Fin n → R
abbrev sq_matrix (n : ℕ) (R : Type) := Matrix (Fin n) (Fin n) R
abbrev rational_submodule (n : ℕ) := Submodule ℚ (vec_2 n ℚ)
abbrev gl_int (n : ℕ) := GL (Fin n) ℤ
structure flatness_data where
  n : ℕ
  L : structure_alt_jac n
  y₀ : vec_2 n ℝ
  mem : y₀ ∈ matrix_factorization_consequence L
section
variable {n n' : ℕ}
def int_to_rat_coe (x : vec_2 n ℚ) : vec_2 n ℝ := fun i => x i
def mv_poly_zero_coeff (x : vec_2 n ℤ) : vec_2 n ℚ := fun i => x i
def aeval_comp_C_eq_algebraMap (y : vec_2 n ℝ) : vec_2 n ℂ := fun i => y i
def real_span_lie (U : rational_submodule n) : Submodule ℝ (vec_2 n ℝ) := Submodule.span ℝ (int_to_rat_coe '' (U : Set (vec_2 n ℚ)))
def analytic_group_data (N : ℕ) (A B : Matrix (Fin n') (Fin n) ℤ) : Prop := ∀ i j, (N : ℤ) ∣ (A - B) i j
def orbit_action (Γ : Subgroup (gl_int n)) (S : Set (vec_2 n ℝ)) : Set (vec_2 n ℝ) := {y | ∃ γ ∈ Γ, ∃ y' ∈ S, y = H_det_one γ y'}
def shift_invariant_data (u₁ : ℕ → sq_matrix n ℤ) (sum_problem_instance_parameters : ℕ → sq_matrix n' ℤ) (α β : Matrix (Fin n') (Fin n) ℚ) : Prop :=
  ∃ (d : ℕ) (A B : Matrix (Fin n') (Fin n) ℤ), 0 < d ∧ A.map (Int.cast : ℤ → ℚ) = (d : ℚ) • α ∧
    B.map (Int.cast : ℤ → ℚ) = (d : ℚ) • β ∧ ∀ N, 0 < N → analytic_group_data N (sum_problem_instance_parameters N * A) (B * u₁ N)
def permutation_agreement_data (u : ℕ → sq_matrix n ℤ) (U U' : rational_submodule n) : Prop :=
  ∀ N : ℕ, 0 < N → ∀ a, mv_poly_zero_coeff a ∈ U → ∃ b, mv_poly_zero_coeff b ∈ U' ∧ ∀ i, (N : ℤ) ∣ (u N *ᵥ a - b) i
end

namespace flatness_data
variable (D : flatness_data)
abbrev X : Set (vec_2 D.n ℝ) := affine_set D.L D.y₀
def Sub (U : rational_submodule D.n) : Prop := ∀ x ∈ U, ∀ x' ∈ U, ad D.L ℚ x *ᵥ x' ∈ U
def compatible_tau_lie (U : rational_submodule D.n) (y : vec_2 D.n ℝ) : Prop := y ∈ D.X ∧ D.Sub U ∧ ∀ x ∈ U, ad D.L ℝ y *ᵥ int_to_rat_coe x ∈ real_span_lie U
def good_sequence_properties (U : rational_submodule D.n) (y : vec_2 D.n ℝ) : Prop := y ∈ D.X ∧ D.Sub U ∧ y ∈ real_span_lie U
def shifted_set (U : rational_submodule D.n) (y : vec_2 D.n ℝ) : Set (vec_2 D.n ℝ) := {y' ∈ D.X | y' - y ∈ real_span_lie U}
def pp (y : vec_2 D.n ℝ) : Submodule ℝ (vec_2 D.n ℝ) := LinearMap.range (ad D.L ℝ y).mulVecLin
def ex_mem_degree_sum (U : rational_submodule D.n) (y : vec_2 D.n ℝ) : ℕ := Module.finrank ℝ ↥(real_span_lie U ⊓ D.pp y) / 2
def stewart_theorem_identity (U : rational_submodule D.n) (y : vec_2 D.n ℝ) : Prop := D.compatible_tau_lie U y ∧ ∀ U', D.Sub U' → real_span_lie U ⊓ D.pp y ≤ real_span_lie U' → U ≤ U'
def minimal_sub_object (y : vec_2 D.n ℝ) : rational_submodule D.n := sInf {U | D.Sub U ∧ y ∈ real_span_lie U}
def sd (y : vec_2 D.n ℝ) : ℕ := D.ex_mem_degree_sum (D.minimal_sub_object y) y
def is_dense_orbit_condition (U : rational_submodule D.n) (N : ℕ) : Prop := 0 < N ∧ ∀ a, ∃ b, mv_poly_zero_coeff b ∈ U ∧
  ∀ x ∈ U, ((N : ℚ) • mv_poly_zero_coeff a - mv_poly_zero_coeff b) ⬝ᵥ kernel_span_preserved D.L ℚ *ᵥ x = 0
def tag_of (M : ℕ) : Subgroup (gl_int D.n) := Subgroup.closure {γ | preserves_structure D.L D.y₀ γ ∧ analytic_group_data M γ.1 1}
def real_quadratic_operator (y : vec_2 D.n ℝ) : sq_matrix D.n ℝ := -(kernel_span_preserved D.L ℝ * (1 + (2 : ℝ) • ad D.L ℝ y ^ 2))
def complex_adjoint_map (y : vec_2 D.n ℝ) : sq_matrix D.n ℂ := ad D.L ℂ (aeval_comp_C_eq_algebraMap y)
def pm (y : vec_2 D.n ℝ) : sq_matrix D.n ℂ := (2 : ℂ)⁻¹ • (I • D.complex_adjoint_map y - D.complex_adjoint_map y ^ 2)
def prime_subgroup (y : vec_2 D.n ℝ) : sq_matrix D.n ℂ := -((2 : ℂ)⁻¹ • (I • D.complex_adjoint_map y + D.complex_adjoint_map y ^ 2))
def co (y₁ y : vec_2 D.n ℝ) : vec_2 D.n ℂ :=
  I • ((D.pm y * D.pm y₁ + (1 - D.pm y) * (1 - D.pm y₁))⁻¹ *ᵥ (D.pm y *ᵥ aeval_comp_C_eq_algebraMap y₁))
def e2 (Z : vec_2 D.n ℂ) : sq_matrix D.n ℂ := 1 + ad D.L ℂ Z + (2 : ℂ)⁻¹ • ad D.L ℂ Z ^ 2
def periodicity_data_structure (Z : vec_2 D.n ℂ) (x y : vec_2 D.n ℝ) : Prop :=
  y ∈ D.X ∧ D.prime_subgroup y *ᵥ (aeval_comp_C_eq_algebraMap y - D.e2 Z *ᵥ aeval_comp_C_eq_algebraMap x) = aeval_comp_C_eq_algebraMap y - D.e2 Z *ᵥ aeval_comp_C_eq_algebraMap x
def structure_differentiable_at_zero (f : vec_2 D.n ℝ → ℂ) : Prop :=
  ∃ φ : vec_2 D.n ℂ → ℂ, DifferentiableOn ℂ φ (D.co D.y₀ '' D.X) ∧ ∀ y ∈ D.X, f y = φ (D.co D.y₀ y)
def germ_structure_main_theorem (y : ℂ → vec_2 D.n ℝ) : Prop := matrix_quadratic_form_bounds.structure_differentiable_at_zero (fun t => D.co D.y₀ (y t)) ∧ (∀ t ∈ Metric.ball (0 : ℂ) 1, y t ∈ D.X) ∧
  ∃ t ∈ Metric.ball (0 : ℂ) 1, y t ≠ y 0
def good_matrix_predicate (v : sq_matrix D.n ℂ) (y : vec_2 D.n ℝ) : Prop := D.pm y * v * (1 - D.pm y) = 0 ∧ (1 - D.prime_subgroup y) * v * D.prime_subgroup y = 0
def tempered_analytic_functions : Set (vec_2 D.n ℝ → ℂ) := {f | D.structure_differentiable_at_zero f ∧ ∃ (C : ℝ) (k : ℕ), ∀ y ∈ D.X, ‖f y‖ ≤ C * (1 + ‖y‖) ^ k}
def twisted_determinant (g : sq_matrix D.n ℂ) (y : vec_2 D.n ℝ) : ℂ := (D.prime_subgroup D.y₀ * g * D.e2 (D.co D.y₀ y) * D.prime_subgroup D.y₀ + (1 - D.prime_subgroup D.y₀)).det
def tangent_space_structure (M k : ℕ) (f : vec_2 D.n ℝ → ℂ) : Prop := f ∈ D.tempered_analytic_functions ∧
  ∀ γ ∈ D.tag_of M, ∀ y ∈ D.X, f (H_det_one γ y) = D.twisted_determinant (γ.1.map (Int.cast : ℤ → ℂ)) y ^ k * f y
def Hom (D' : flatness_data) (α : Matrix (Fin D'.n) (Fin D.n) ℚ) : Prop :=
  (∀ x, α * ad D.L ℚ x = ad D'.L ℚ (α *ᵥ x) * α) ∧ ∀ y ∈ D.X, α.map (Rat.cast : ℚ → ℝ) *ᵥ y ∈ D'.X
def structure_sigma_decomposition_and_lattice (D' : flatness_data) (α : Matrix (Fin D'.n) (Fin D.n) ℚ) : Prop := α.rank = D.n ∧ D.n = D'.n ∧ D.Hom D' α

structure cone_data_approximation_admissibility where
  m : ℕ
  N : Fin m → vec_2 D.n ℤ
  K : Set (vec_2 D.n ℝ)
  compact_set_of_matrices : IsCompact K ∧ K ⊆ D.X
  ind : LinearIndependent ℤ N
  double_commutator_map : ∀ i j k, ad D.L ℤ (N i) *ᵥ N j = 0 ∧ ad D.L ℤ (N i) * ad D.L ℤ (N j) * ad D.L ℤ (N k) = 0
  pos : ∀ z : Fin m → ℂ, (∀ j, 0 ≤ (z j).im) → ∀ x ∈ D.X, ∃ y, D.periodicity_data_structure (∑ j, z j • fun i => (N j i : ℂ)) x y
  mollified_bound : ∃ B : ℝ, ∀ t : Fin m → ℝ, (∀ j, 0 ≤ t j) → ∀ x ∈ K, ∀ y,
    D.periodicity_data_structure (∑ j, (I * t j) • fun i => (N j i : ℂ)) x y → ‖y + ∑ j, (t j / 2) • fun i => (N j i : ℝ)‖ ≤ B
variable {D}
def cone_data_approximation_admissibility.cone_vector (c : D.cone_data_approximation_admissibility) (z : Fin c.m → ℂ) : vec_2 D.n ℂ := ∑ j, z j • fun i => (c.N j i : ℂ)
def cone_data_approximation_admissibility.set (c : D.cone_data_approximation_admissibility) : Set (vec_2 D.n ℝ) :=
  {y | ∃ t : Fin c.m → ℝ, (∀ j, 0 ≤ t j) ∧ ∃ x ∈ c.K, D.periodicity_data_structure (c.cone_vector fun j => I * t j) x y}
def cone_data_approximation_admissibility.Ext (c : D.cone_data_approximation_admissibility) (M : ℕ) {κ : Type} [Fintype κ] (θ : vec_2 D.n ℝ → κ → ℂ) (𝒯 : Finset (Finset κ))
    (Θ : (Fin c.m → ℂ) × vec_2 D.n ℂ → κ → ℂ) : Prop :=
  AnalyticOnNhd ℂ Θ (Metric.closedBall 0 1 ×ˢ (D.co D.y₀ '' c.K)) ∧
    (∀ p ∈ Metric.closedBall (0 : Fin c.m → ℂ) 1 ×ˢ (D.co D.y₀ '' c.K), ∀ T ∈ 𝒯, (∃ j, p.1 j = 0) → ∏ i ∈ T, Θ p i = 0) ∧
    ∃ η : ℝ, 0 < η ∧ ∀ x₀ ∈ c.K, ∀ᶠ x in nhdsWithin x₀ D.X, ∀ z y, (∀ j, -η < (z j).im) → D.periodicity_data_structure (c.cone_vector z) x y →
      sieve_parameter_conditions (Θ (fun j => ex (z j / (2 * M)), D.co D.y₀ x)) (θ y)
variable (D)
structure Base (M : ℕ) {κ : Type} [Fintype κ] (θ : vec_2 D.n ℝ → κ → ℂ) (𝒯 : Finset (Finset κ)) : Prop where
  c_prime_is_valid : ∀ i, (fun y => θ y i) ∈ D.tempered_analytic_functions
  full : ∃ k, 0 < k ∧ ∀ j f, D.tangent_space_structure M (k * j) f ↔
    ∃ P : MvPolynomial κ ℂ, P.IsHomogeneous j ∧ ∀ y ∈ D.X, f y = eval (θ y) P
  model : matrix_quadratic_form_bounds.F.cone_data_transcendence_cone_existence D.X θ 𝒯
  sep : ∀ y ∈ D.X, ∀ y' ∈ D.X, sieve_parameter_conditions (θ y) (θ y') ↔ ∃ γ ∈ D.tag_of M, y' = H_det_one γ y
  injective_linear_preserves_rank : ∀ y, D.germ_structure_main_theorem y → ∀ s : ℂ, (∀ i, deriv (fun t => θ (y t) i) 0 = s * θ (y 0) i) →
    ∀ i, deriv (fun t => D.co D.y₀ (y t) i) 0 = 0
  ext : ∀ c : D.cone_data_approximation_admissibility, ∃ Θ, c.Ext M θ 𝒯 Θ
  low : ∃ 𝒞 : Set D.cone_data_approximation_admissibility, 𝒞.Finite ∧ (∀ y ∈ D.X, ∃ γ ∈ D.tag_of M, ∃ c ∈ 𝒞, H_det_one γ y ∈ c.set) ∧
    ∀ c ∈ 𝒞, ∃ Θ, c.Ext M θ 𝒯 Θ ∧ ∀ p ∈ Metric.closedBall 0 1 ×ˢ (D.co D.y₀ '' c.K), Θ p ≠ 0
abbrev nested_sum_type_x := (ℂ ≃+* ℂ) → vec_2 D.n ℝ → vec_2 D.n ℝ → (ℕ → sq_matrix D.n ℤ) → Prop
structure galois_descent_data_approximation_admissibility where
  r : ℕ → ℕ
  θ : ∀ M, vec_2 D.n ℝ → Fin (r M) → ℂ
  𝒯 : ∀ M, Finset (Finset (Fin (r M)))
  ζ : ℕ → ℂ
  is_Galois_equivariant_pair : D.nested_sum_type_x
  base : ∀ M, 0 < M → 3 ∣ M → D.Base M (θ M) (𝒯 M) ∧ IsAlgebraic ℚ (ζ M)
  wf : ∀ σ y y' u, is_Galois_equivariant_pair σ y y' u → y ∈ D.X ∧ y' ∈ D.X ∧ analytic_group_data 3 (u 3) 1 ∧
    (∀ N N', 0 < N' → N ∣ N' → analytic_group_data N (u N) (u N')) ∧ ∀ N : ℕ, 0 < N → ∀ a,
      analytic_group_data N (u N * ad D.L ℤ a) (ad D.L ℤ (u N *ᵥ a) * u N) ∧
        ((∀ x ∈ D.X, ad D.L ℝ x *ᵥ int_to_rat_coe (mv_poly_zero_coeff a) = 0) → ∀ i, (N : ℤ) ∣ (u N *ᵥ a - a) i)
  ex : ∀ M σ, 0 < M → 3 ∣ M → σ (ζ M) = ζ M → (∀ y ∈ D.X, ∃ y' u, is_Galois_equivariant_pair σ y y' u ∧ analytic_group_data M (u M) 1) ∧
    ∀ y y' u, is_Galois_equivariant_pair σ y y' u → analytic_group_data M (u M) 1 → matrix_quadratic_form_bounds.F.frobenius_data_unitary_approximation_setup D.X (θ M) σ y y'
  one : ∀ y ∈ D.X, ∀ y' u, is_Galois_equivariant_pair (RingEquiv.refl ℂ) y y' u ↔
    ∃ γ ∈ D.tag_of 3, y' = H_det_one γ y ∧ ∀ N, 0 < N → analytic_group_data N (u N) γ.1
  inv : ∀ σ y y' u, is_Galois_equivariant_pair σ y y' u → ∃ u', is_Galois_equivariant_pair σ.symm y' y u' ∧ ∀ N, 0 < N → analytic_group_data N (u' N * u N) 1
  mul : ∀ σ σ' y y' y'' u u', is_Galois_equivariant_pair σ y y' u → is_Galois_equivariant_pair σ' y' y'' u' → is_Galois_equivariant_pair (σ.trans σ') y y'' fun N => u' N * u N
  lin : ∀ M σ y y' u, 0 < M → 3 ∣ M → is_Galois_equivariant_pair σ y y' u → ∃ A : Matrix (Fin (r M)) (Fin (r M)) ℂ, A.det ≠ 0 ∧
    ∀ x ∈ D.X, (∃ x' v, is_Galois_equivariant_pair σ x x' v ∧ analytic_group_data M (v M) (u M)) ∧
      ∀ x' v, is_Galois_equivariant_pair σ x x' v → analytic_group_data M (v M) (u M) → sieve_parameter_conditions (fun i => σ (θ M x i)) (A *ᵥ θ M x')
end flatness_data

structure graded_system where
  C : ∀ D : flatness_data, D.galois_descent_data_approximation_admissibility

end almost_complex_lattice_automorphic
