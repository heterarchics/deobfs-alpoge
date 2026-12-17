import Proofs.almost_complex_structure
import Proofs.irreducible_component_dimension

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic
open Matrix Complex MvPolynomial
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds chain_threshold_structure is_algebraically_dependent matrix_eq_entrywise ex)

abbrev vec_2 (n : ℕ) (R : Type) := Fin n → R
abbrev sq_matrix (n : ℕ) (R : Type) := Matrix (Fin n) (Fin n) R
abbrev nat_le_mul_class (n : ℕ) := Submodule ℚ (vec_2 n ℚ)
abbrev gl_int (n : ℕ) := GL (Fin n) ℤ
structure data_bundle_almost_complex_lattice_automorphic where
  n : ℕ
  L : structure_alt_jac n
  y₀ : vec_2 n ℝ
  mem : y₀ ∈ special_mu_set L
section
variable {n n' : ℕ}
def int_to_rat_coe (x : vec_2 n ℚ) : vec_2 n ℝ := fun i => x i
def cast_vec_int_to_rat (x : vec_2 n ℤ) : vec_2 n ℚ := fun i => x i
def unit_conjugate (y : vec_2 n ℝ) : vec_2 n ℂ := fun i => y i
def real_span_lie (U : nat_le_mul_class n) : Submodule ℝ (vec_2 n ℝ) := Submodule.span ℝ (int_to_rat_coe '' (U : Set (vec_2 n ℚ)))
def congruent_mod_n (N : ℕ) (A B : Matrix (Fin n') (Fin n) ℤ) : Prop := ∀ i j, (N : ℤ) ∣ (A - B) i j
def jet_universe_contains_special_set (Γ : Subgroup (gl_int n)) (S : Set (vec_2 n ℝ)) : Set (vec_2 n ℝ) := {y | ∃ γ ∈ Γ, ∃ y' ∈ S, y = multiplicative_action_instance γ y'}
def canonical_submodule_pair (u₁ : ℕ → sq_matrix n ℤ) (sum_problem_instance_parameters : ℕ → sq_matrix n' ℤ) (α β : Matrix (Fin n') (Fin n) ℚ) : Prop :=
  ∃ (d : ℕ) (A B : Matrix (Fin n') (Fin n) ℤ), 0 < d ∧ A.map (Int.cast : ℤ → ℚ) = (d : ℚ) • α ∧
    B.map (Int.cast : ℤ → ℚ) = (d : ℚ) • β ∧ ∀ N, 0 < N → congruent_mod_n N (sum_problem_instance_parameters N * A) (B * u₁ N)
def perm_agreeing_below (u : ℕ → sq_matrix n ℤ) (U U' : nat_le_mul_class n) : Prop :=
  ∀ N : ℕ, 0 < N → ∀ a, cast_vec_int_to_rat a ∈ U → ∃ b, cast_vec_int_to_rat b ∈ U' ∧ ∀ i, (N : ℤ) ∣ (u N *ᵥ a - b) i
end

namespace data_bundle_almost_complex_lattice_automorphic
variable (D : data_bundle_almost_complex_lattice_automorphic)
abbrev X : Set (vec_2 D.n ℝ) := affine_set D.L D.y₀
def Sub (U : nat_le_mul_class D.n) : Prop := ∀ x ∈ U, ∀ x' ∈ U, ad D.L ℚ x *ᵥ x' ∈ U
def compatible_tau_lie (U : nat_le_mul_class D.n) (y : vec_2 D.n ℝ) : Prop := y ∈ D.X ∧ D.Sub U ∧ ∀ x ∈ U, ad D.L ℝ y *ᵥ int_to_rat_coe x ∈ real_span_lie U
def good_sequence_properties (U : nat_le_mul_class D.n) (y : vec_2 D.n ℝ) : Prop := y ∈ D.X ∧ D.Sub U ∧ y ∈ real_span_lie U
def shifted_set (U : nat_le_mul_class D.n) (y : vec_2 D.n ℝ) : Set (vec_2 D.n ℝ) := {y' ∈ D.X | y' - y ∈ real_span_lie U}
def pp (y : vec_2 D.n ℝ) : Submodule ℝ (vec_2 D.n ℝ) := LinearMap.range (ad D.L ℝ y).mulVecLin
def product_height (U : nat_le_mul_class D.n) (y : vec_2 D.n ℝ) : ℕ := Module.finrank ℝ ↥(real_span_lie U ⊓ D.pp y) / 2
def stewart_theorem_identity (U : nat_le_mul_class D.n) (y : vec_2 D.n ℝ) : Prop := D.compatible_tau_lie U y ∧ ∀ U', D.Sub U' → real_span_lie U ⊓ D.pp y ≤ real_span_lie U' → U ≤ U'
def minimal_sub_object (y : vec_2 D.n ℝ) : nat_le_mul_class D.n := sInf {U | D.Sub U ∧ y ∈ real_span_lie U}
def sd (y : vec_2 D.n ℝ) : ℕ := D.product_height (D.minimal_sub_object y) y
def valuation_divisibility_property_bounded_integer_matrix_constructions (U : nat_le_mul_class D.n) (N : ℕ) : Prop := 0 < N ∧ ∀ a, ∃ b, cast_vec_int_to_rat b ∈ U ∧
  ∀ x ∈ U, ((N : ℚ) • cast_vec_int_to_rat a - cast_vec_int_to_rat b) ⬝ᵥ transpose_relation D.L ℚ *ᵥ x = 0
def tag_of (M : ℕ) : Subgroup (gl_int D.n) := Subgroup.closure {γ | preserves_structure D.L D.y₀ γ ∧ congruent_mod_n M γ.1 1}
def real_quadratic_operator (y : vec_2 D.n ℝ) : sq_matrix D.n ℝ := -(transpose_relation D.L ℝ * (1 + (2 : ℝ) • ad D.L ℝ y ^ 2))
def embed_right_real (y : vec_2 D.n ℝ) : sq_matrix D.n ℂ := ad D.L ℂ (unit_conjugate y)
def pm (y : vec_2 D.n ℝ) : sq_matrix D.n ℂ := (2 : ℂ)⁻¹ • (I • D.embed_right_real y - D.embed_right_real y ^ 2)
def filter_add_step (y : vec_2 D.n ℝ) : sq_matrix D.n ℂ := -((2 : ℂ)⁻¹ • (I • D.embed_right_real y + D.embed_right_real y ^ 2))
def co (y₁ y : vec_2 D.n ℝ) : vec_2 D.n ℂ :=
  I • ((D.pm y * D.pm y₁ + (1 - D.pm y) * (1 - D.pm y₁))⁻¹ *ᵥ (D.pm y *ᵥ unit_conjugate y₁))
def e2 (Z : vec_2 D.n ℂ) : sq_matrix D.n ℂ := 1 + ad D.L ℂ Z + (2 : ℂ)⁻¹ • ad D.L ℂ Z ^ 2
def structure_morphism_data (Z : vec_2 D.n ℂ) (x y : vec_2 D.n ℝ) : Prop :=
  y ∈ D.X ∧ D.filter_add_step y *ᵥ (unit_conjugate y - D.e2 Z *ᵥ unit_conjugate x) = unit_conjugate y - D.e2 Z *ᵥ unit_conjugate x
def smooth_decay_condition (f : vec_2 D.n ℝ → ℂ) : Prop :=
  ∃ φ : vec_2 D.n ℂ → ℂ, DifferentiableOn ℂ φ (D.co D.y₀ '' D.X) ∧ ∀ y ∈ D.X, f y = φ (D.co D.y₀ y)
def is_good_embedding_p_adic_galois_framework (y : ℂ → vec_2 D.n ℝ) : Prop := matrix_quadratic_form_bounds.smooth_decay_condition (fun t => D.co D.y₀ (y t)) ∧ (∀ t ∈ Metric.ball (0 : ℂ) 1, y t ∈ D.X) ∧
  ∃ t ∈ Metric.ball (0 : ℂ) 1, y t ≠ y 0
def good_matrix_predicate (v : sq_matrix D.n ℂ) (y : vec_2 D.n ℝ) : Prop := D.pm y * v * (1 - D.pm y) = 0 ∧ (1 - D.filter_add_step y) * v * D.filter_add_step y = 0
def tempered_analytic_functions : Set (vec_2 D.n ℝ → ℂ) := {f | D.smooth_decay_condition f ∧ ∃ (C : ℝ) (k : ℕ), ∀ y ∈ D.X, ‖f y‖ ≤ C * (1 + ‖y‖) ^ k}
def twisted_determinant (g : sq_matrix D.n ℂ) (y : vec_2 D.n ℝ) : ℂ := (D.filter_add_step D.y₀ * g * D.e2 (D.co D.y₀ y) * D.filter_add_step D.y₀ + (1 - D.filter_add_step D.y₀)).det
def symplectic_change_of_basis (M k : ℕ) (f : vec_2 D.n ℝ → ℂ) : Prop := f ∈ D.tempered_analytic_functions ∧
  ∀ γ ∈ D.tag_of M, ∀ y ∈ D.X, f (multiplicative_action_instance γ y) = D.twisted_determinant (γ.1.map (Int.cast : ℤ → ℂ)) y ^ k * f y
def Hom (D' : data_bundle_almost_complex_lattice_automorphic) (α : Matrix (Fin D'.n) (Fin D.n) ℚ) : Prop :=
  (∀ x, α * ad D.L ℚ x = ad D'.L ℚ (α *ᵥ x) * α) ∧ ∀ y ∈ D.X, α.map (Rat.cast : ℚ → ℝ) *ᵥ y ∈ D'.X
def matroid_isomorphism (D' : data_bundle_almost_complex_lattice_automorphic) (α : Matrix (Fin D'.n) (Fin D.n) ℚ) : Prop := α.rank = D.n ∧ D.n = D'.n ∧ D.Hom D' α

structure cone_data_approximation_admissibility where
  m : ℕ
  N : Fin m → vec_2 D.n ℤ
  K : Set (vec_2 D.n ℝ)
  annihilator_is_zero : IsCompact K ∧ K ⊆ D.X
  ind : LinearIndependent ℤ N
  mapped_G_satisfies_condition : ∀ i j k, ad D.L ℤ (N i) *ᵥ N j = 0 ∧ ad D.L ℤ (N i) * ad D.L ℤ (N j) * ad D.L ℤ (N k) = 0
  pos : ∀ z : Fin m → ℂ, (∀ j, 0 ≤ (z j).im) → ∀ x ∈ D.X, ∃ y, D.structure_morphism_data (∑ j, z j • fun i => (N j i : ℂ)) x y
  extract_witness_from_existential_bounded_field_degree_framework : ∃ B : ℝ, ∀ t : Fin m → ℝ, (∀ j, 0 ≤ t j) → ∀ x ∈ K, ∀ y,
    D.structure_morphism_data (∑ j, (I * t j) • fun i => (N j i : ℂ)) x y → ‖y + ∑ j, (t j / 2) • fun i => (N j i : ℝ)‖ ≤ B
variable {D}
def cone_data_approximation_admissibility.cone_vector (c : D.cone_data_approximation_admissibility) (z : Fin c.m → ℂ) : vec_2 D.n ℂ := ∑ j, z j • fun i => (c.N j i : ℂ)
def cone_data_approximation_admissibility.set (c : D.cone_data_approximation_admissibility) : Set (vec_2 D.n ℝ) :=
  {y | ∃ t : Fin c.m → ℝ, (∀ j, 0 ≤ t j) ∧ ∃ x ∈ c.K, D.structure_morphism_data (c.cone_vector fun j => I * t j) x y}
def cone_data_approximation_admissibility.Ext (c : D.cone_data_approximation_admissibility) (M : ℕ) {κ : Type} [Fintype κ] (θ : vec_2 D.n ℝ → κ → ℂ) (𝒯 : Finset (Finset κ))
    (Θ : (Fin c.m → ℂ) × vec_2 D.n ℂ → κ → ℂ) : Prop :=
  AnalyticOnNhd ℂ Θ (Metric.closedBall 0 1 ×ˢ (D.co D.y₀ '' c.K)) ∧
    (∀ p ∈ Metric.closedBall (0 : Fin c.m → ℂ) 1 ×ˢ (D.co D.y₀ '' c.K), ∀ T ∈ 𝒯, (∃ j, p.1 j = 0) → ∏ i ∈ T, Θ p i = 0) ∧
    ∃ η : ℝ, 0 < η ∧ ∀ x₀ ∈ c.K, ∀ᶠ x in nhdsWithin x₀ D.X, ∀ z y, (∀ j, -η < (z j).im) → D.structure_morphism_data (c.cone_vector z) x y →
      valid_params_probabilistic_independence_bounds (Θ (fun j => ex (z j / (2 * M)), D.co D.y₀ x)) (θ y)
variable (D)
structure Base (M : ℕ) {κ : Type} [Fintype κ] (θ : vec_2 D.n ℝ → κ → ℂ) (𝒯 : Finset (Finset κ)) : Prop where
  jet_implies : ∀ i, (fun y => θ y i) ∈ D.tempered_analytic_functions
  full : ∃ k, 0 < k ∧ ∀ j f, D.symplectic_change_of_basis M (k * j) f ↔
    ∃ P : MvPolynomial κ ℂ, P.IsHomogeneous j ∧ ∀ y ∈ D.X, f y = eval (θ y) P
  model : matrix_quadratic_form_bounds.F.presentation_data_descent_data_frobenius_lifting D.X θ 𝒯
  sep : ∀ y ∈ D.X, ∀ y' ∈ D.X, valid_params_probabilistic_independence_bounds (θ y) (θ y') ↔ ∃ γ ∈ D.tag_of M, y' = multiplicative_action_instance γ y
  derivative_injectivity : ∀ y, D.is_good_embedding_p_adic_galois_framework y → ∀ s : ℂ, (∀ i, deriv (fun t => θ (y t) i) 0 = s * θ (y 0) i) →
    ∀ i, deriv (fun t => D.co D.y₀ (y t) i) 0 = 0
  ext : ∀ c : D.cone_data_approximation_admissibility, ∃ Θ, c.Ext M θ 𝒯 Θ
  low : ∃ 𝒞 : Set D.cone_data_approximation_admissibility, 𝒞.Finite ∧ (∀ y ∈ D.X, ∃ γ ∈ D.tag_of M, ∃ c ∈ 𝒞, multiplicative_action_instance γ y ∈ c.set) ∧
    ∀ c ∈ 𝒞, ∃ Θ, c.Ext M θ 𝒯 Θ ∧ ∀ p ∈ Metric.closedBall 0 1 ×ˢ (D.co D.y₀ '' c.K), Θ p ≠ 0
abbrev structure_special_element_closure_congruence := (ℂ ≃+* ℂ) → vec_2 D.n ℝ → vec_2 D.n ℝ → (ℕ → sq_matrix D.n ℤ) → Prop
structure galois_descent_data_approximation_admissibility where
  r : ℕ → ℕ
  θ : ∀ M, vec_2 D.n ℝ → Fin (r M) → ℂ
  𝒯 : ∀ M, Finset (Finset (Fin (r M)))
  ζ : ℕ → ℂ
  is_Galois_equivariant_pair : D.structure_special_element_closure_congruence
  base : ∀ M, 0 < M → 3 ∣ M → D.Base M (θ M) (𝒯 M) ∧ IsAlgebraic ℚ (ζ M)
  wf : ∀ σ y y' u, is_Galois_equivariant_pair σ y y' u → y ∈ D.X ∧ y' ∈ D.X ∧ congruent_mod_n 3 (u 3) 1 ∧
    (∀ N N', 0 < N' → N ∣ N' → congruent_mod_n N (u N) (u N')) ∧ ∀ N : ℕ, 0 < N → ∀ a,
      congruent_mod_n N (u N * ad D.L ℤ a) (ad D.L ℤ (u N *ᵥ a) * u N) ∧
        ((∀ x ∈ D.X, ad D.L ℝ x *ᵥ int_to_rat_coe (cast_vec_int_to_rat a) = 0) → ∀ i, (N : ℤ) ∣ (u N *ᵥ a - a) i)
  ex : ∀ M σ, 0 < M → 3 ∣ M → σ (ζ M) = ζ M → (∀ y ∈ D.X, ∃ y' u, is_Galois_equivariant_pair σ y y' u ∧ congruent_mod_n M (u M) 1) ∧
    ∀ y y' u, is_Galois_equivariant_pair σ y y' u → congruent_mod_n M (u M) 1 → matrix_quadratic_form_bounds.F.filtered_module_data D.X (θ M) σ y y'
  one : ∀ y ∈ D.X, ∀ y' u, is_Galois_equivariant_pair (RingEquiv.refl ℂ) y y' u ↔
    ∃ γ ∈ D.tag_of 3, y' = multiplicative_action_instance γ y ∧ ∀ N, 0 < N → congruent_mod_n N (u N) γ.1
  inv : ∀ σ y y' u, is_Galois_equivariant_pair σ y y' u → ∃ u', is_Galois_equivariant_pair σ.symm y' y u' ∧ ∀ N, 0 < N → congruent_mod_n N (u' N * u N) 1
  mul : ∀ σ σ' y y' y'' u u', is_Galois_equivariant_pair σ y y' u → is_Galois_equivariant_pair σ' y' y'' u' → is_Galois_equivariant_pair (σ.trans σ') y y'' fun N => u' N * u N
  lin : ∀ M σ y y' u, 0 < M → 3 ∣ M → is_Galois_equivariant_pair σ y y' u → ∃ A : Matrix (Fin (r M)) (Fin (r M)) ℂ, A.det ≠ 0 ∧
    ∀ x ∈ D.X, (∃ x' v, is_Galois_equivariant_pair σ x x' v ∧ congruent_mod_n M (v M) (u M)) ∧
      ∀ x' v, is_Galois_equivariant_pair σ x x' v → congruent_mod_n M (v M) (u M) → valid_params_probabilistic_independence_bounds (fun i => σ (θ M x i)) (A *ᵥ θ M x')
end data_bundle_almost_complex_lattice_automorphic

structure zeta_measure_structure where
  C : ∀ D : data_bundle_almost_complex_lattice_automorphic, D.galois_descent_data_approximation_admissibility

end almost_complex_lattice_automorphic
