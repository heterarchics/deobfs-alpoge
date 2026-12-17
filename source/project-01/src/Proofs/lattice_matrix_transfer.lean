import Proofs.profinite_integer_matrix

set_option autoImplicit false
noncomputable section
namespace complex_torus_lattice
open Matrix Module
open matrix_quadratic_form_bounds (valuation_ring_structure real_matrix fin_g_coproduct symm_implies cast_to_complex is_Galois_equivariant_pair weight_data)
open matrix_quadratic_form_bounds.matrix_bound_from_data (field_structure_def)
open approximation_growth_bounds (growth_param_conditions)
open Fintype (card)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def restricted_product_properties : Prop := (∀ x, x ∈ modular_family_torsion ↔ ∀ (N N' : ℕ+) (m : ℤ), (N : ℕ) ∣ N' → x N' = m → x N = m) ∧
  (∀ (m : ℤ) (x : modular_family_torsion), m ≠ 0 → m • x = 0 → x = 0) ∧ (∀ (n : ℕ+) (x : modular_family_torsion), x.1 n = 0 ↔ ∃ y, x = (n : ℕ) • y) ∧
  (∀ (a b : ℤ) (x : modular_family_torsion), a • x = b → a ∣ b) ∧ ∀ x : modular_family_torsion, (∀ n, IsUnit (x.1 n)) → IsUnit x
def elliptic_torsion_conjecture : Prop := paired_orthogonality fun {Γ ι κ} _ _ _ _ _ L L' => (∀ Δ, truncation_cone_approximation (Hom L L' Δ)) ∧ isometry_condition_complex_torus_lattice L L ∧
  (isometry_condition_complex_torus_lattice L L' → isometry_condition_complex_torus_lattice L' L ∧ (∀ L₁ : graded_system Γ ι, isometry_condition_complex_torus_lattice L₁ L → isometry_condition_complex_torus_lattice L₁ L') ∧ ∀ χ, hermitian_complex_structure χ L' → hermitian_complex_structure χ L) ∧
  (∀ (L₁ : graded_system Γ ι) (L₁' : graded_system Γ κ), isometry_condition_complex_torus_lattice L₁ L → isometry_condition_complex_torus_lattice L₁' L' → isometry_condition_complex_torus_lattice (L₁.G_sum L₁') (L.G_sum L')) ∧
  ∀ χ E E', structure_involution_properties χ L E → structure_involution_properties χ L' E' → structure_involution_properties χ (L.G_sum L') (fromBlocks E 0 0 E')
def positive_definite_transfer : Prop := paired_orthogonality fun L L' => (isometry_condition_complex_torus_lattice L L' → compatible_tau_lie L' L' → compatible_tau_lie L L) ∧
  (compatible_tau_lie L L → compatible_tau_lie L L' → compatible_tau_lie L' L → compatible_tau_lie L' L' → compatible_tau_lie (L.G_sum L') (L.G_sum L')) ∧
  ∀ (μ : Type) [Fintype μ] [DecidableEq μ], (compatible_tau_lie L L → compatible_tau_lie (L.pow μ) (L.pow μ)) ∧ ∀ χ, hermitian_complex_structure χ L → hermitian_complex_structure χ (L.pow μ)
def list_extension_degree_bound : Prop := One fun L => ∀ χ E Δ, structure_involution_properties χ L E → auxiliary_data_transcendence_bounded_freeness (L.jᵀ * integer_matrix_cocycle ℝ E) (Hom L L Δ) ∧
  ∀ y ∈ Hom L L Δ, (∀ z ∈ Hom L L Δ, (y * z).trace = 0) → y = 0
def projection_scalar_bound : Prop := One fun {_ ι} _ _ _ L => ∀ χ N Δ, hermitian_complex_structure χ L → compatible_tau_lie L L → Proj (Hom L L ⊥) N →
  ∃ m ≤ 4 ^ (card ι * card ι), Proj (Hom L L Δ) (m * N)
def stabilizer_factorization : Prop := One fun {Γ ι} _ _ _ L => ∀ n H, Stab L n H → ∃ L₁ : graded_system Γ ι, ∃ T ∈ Hom L₁ L ⊤, ∃ T' ∈ Hom L L₁ ⊤,
  T' * T = (n : ℕ) • 1 ∧ T * T' = (n : ℕ) • 1 ∧ ∀ m : ι → ℤ, (fun i => (m i : ZMod n)) ∈ H ↔ ∃ q, m = T *ᵥ q
def derivation_spanning_property : Prop := One fun L => ∀ Δ X, normalization_structure L Δ X → bounded_lift_condition L Δ X
def pairwise_condition_transfer : Prop := paired_orthogonality fun L L' => ∀ χ X, hermitian_complex_structure χ L → hermitian_complex_structure χ L' → bounded_lift_condition (L.G_sum L') ⊤ X → uniform_intertwining_mod_n L L' X
def self_product_condition : Prop := One fun L => ∀ χ X, hermitian_complex_structure χ L → bounded_lift_condition (L.G_sum L) ⊤ X → condition_P L X
def dimension_one_membership : Prop := One fun L => ∀ c X, L.j * L.j = -1 → bounded_lift_condition (L.G_sum (L.d_minus c)) ⊥ X → complex_analytic_structure L c X
def subgroup_from_local_data : Prop := One fun {Γ ι} _ _ _ L => ∀ X, (∀ L₁ : graded_system Γ ι, isometry_condition_complex_torus_lattice L₁ L → structure_sigma_decomposition_and_lattice L L₁ ⊤ X) → Sub L X
def power_subgroup_lift : Prop := One fun {_ ι} _ _ _ L => ∀ X, Sub (L.pow ι) X → structure_dominance_transitive_closure L X

def positive_definite_lattice_reduction : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Q : Matrix ι ι ℝ), Q.PosDef → ∃ (γ : GL ι ℤ) (w : ι → ℝ),
  weight_data (1 / (card ι + 1).factorial) ((integer_matrix_cocycle ℝ γ.1)ᵀ * Q * integer_matrix_cocycle ℝ γ.1) w
def approximation_bound_from_weight : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (R N : ℕ) (c : ℝ) (Q : Matrix ι ι ℝ) (w : ι → ℝ)
  (U : AddSubgroup (Matrix ι ι ℤ)), growth_param_conditions R → card ι ≤ R → 0 < c → c⁻¹ ≤ R → weight_data c Q w → auxiliary_data_transcendence_bounded_freeness Q U → Proj U N →
    choice_admissibility (power_sum_product_bound 12 R N) (U : Set (Matrix ι ι ℤ))
def torus_shift_covering : Prop := One fun {Γ ι} _ _ _ L => ∀ χ, hermitian_complex_structure χ L → ∃ (γ : GL ι ℤ) (L₁ : graded_system Γ ι) (E : _) (w : _),
  γ.1 ∈ Hom L₁ L ⊤ ∧ γ⁻¹.1 ∈ Hom L L₁ ⊤ ∧ structure_involution_properties χ L₁ E ∧ weight_data (1 / (card ι + 1).factorial) (L₁.jᵀ * integer_matrix_cocycle ℝ E) w
def pairwise_projection_bound : Prop := paired_orthogonality fun {_ ι κ} _ _ _ _ _ L L' => ∀ (R N : ℕ) (c : ℝ) χ E E' w w' Δ, growth_param_conditions R → card ι + card κ ≤ R →
  0 < c → c⁻¹ ≤ R → structure_involution_properties χ L E → structure_involution_properties χ L' E' → weight_data c (L.jᵀ * integer_matrix_cocycle ℝ E) w → weight_data c (L'.jᵀ * integer_matrix_cocycle ℝ E') w' →
    Proj (Hom (L.G_sum L') (L.G_sum L') Δ) N → choice_admissibility (power_sum_product_bound 12 R N) (Hom L L' Δ : Set (Matrix κ ι ℤ))
def property_extension : Prop := ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (R X : ℕ)
  (U : AddSubgroup (Matrix κ ι ℤ)), growth_param_conditions R → card ι + card κ ≤ R → choice_admissibility X (U : Set (Matrix κ ι ℤ)) →
    (∃ a ∈ U, ∃ δ, vanishing_degree_property a δ) → ∃ a ∈ U, ∃ δ ≤ power_sum_product_bound 1 R X, ∃ a' : Matrix ι κ ℤ, 0 < δ ∧ a' * a = δ • 1 ∧
      ∀ i j, |a i j| ≤ power_sum_product_bound 1 R X ∧ |a' j i| ≤ power_sum_product_bound 1 R X
def lattice_pair_bound : Prop := paired_orthogonality fun {_ ι κ} _ _ _ _ _ L L' => ∀ R X χ Δ, growth_param_conditions R → card ι + card κ ≤ R → hermitian_complex_structure χ L → hermitian_complex_structure χ L' →
  normalization_structure (L.G_sum L') Δ X → structure_sigma_decomposition_and_lattice L L' Δ (power_sum_product_bound 16 R X)
def fixed_field_degree_bound : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (R X : ℕ) (Q : Matrix ι ι ℝ) (O : Subring (Matrix ι ι ℤ)),
  growth_param_conditions R → card ι ≤ R → Q.PosDef → auxiliary_data_transcendence_bounded_freeness Q O.toAddSubgroup → choice_admissibility X (O : Set (Matrix ι ι ℤ)) → Order (power_sum_product_bound 2 R X) O
def single_lattice_bound : Prop := One fun {_ ι} _ _ _ L => ∀ R X χ Δ, growth_param_conditions R → card ι ≤ R → hermitian_complex_structure χ L → normalization_structure L Δ X → conjugate_ring_condition L Δ (power_sum_product_bound 16 R X)
def property_with_bound : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (R X : ℕ), growth_param_conditions R → card ι ≤ R →
  {O : Subring (Matrix ι ι ℤ) | choice_admissibility X (O : Set (Matrix ι ι ℤ)) ∧ truncation_cone_approximation O.toAddSubgroup}.encard ≤ power_sum_product_bound 1 R X ∧
    {x : LieSubalgebra ℚ (Matrix ι ι ℚ) × Matrix ι ι ℤ | theta_structure_torus_fourier_theta_series X x}.encard ≤ power_sum_product_bound 1 R X
def axiom_height_growth_bound : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] g Λ (P : Matrix (Fin g) ι ℂ) j j₁ (γ : GL ι ℤ), dual_tangent_basis_schmidt_evertse_ferretti_toolkit_2 Λ P j →
  integer_matrix_cocycle ℝ γ.1 * j₁ = j * integer_matrix_cocycle ℝ γ.1 → dual_tangent_basis_schmidt_evertse_ferretti_toolkit_2 Λ (P * integer_matrix_cocycle ℂ γ.1) j₁
def ackermann_growth_bounds_3 : Prop := (∀ a b c R X Y, growth_param_conditions R → a < c → b < c → X ≤ power_sum_product_bound b R Y → power_sum_product_bound a R X ≤ power_sum_product_bound c R Y) ∧
  (∀ a R X, growth_param_conditions R → X ≤ power_sum_product_bound a R X ∧ power_sum_product_bound a (approximation_growth_bounds.E 1 R) X = power_sum_product_bound (a + 1) R X ∧
    ∀ n ≤ R, 4 ^ (n * n) * X ≤ power_sum_product_bound 1 R X ∧ X ^ n ≤ power_sum_product_bound 1 R X ∧ (approximation_growth_bounds.E 1 R * X * (approximation_growth_bounds.E 1 R * X)) ^ 2 ≤ power_sum_product_bound 2 R X) ∧
  ∀ g, ∃ R, Sc (32 * (g + 1) ^ 2) R ∧ ∀ d, 0 < d → power_sum_product_bound 99 R d ≤ bound g d

def order_bound_under_map : Prop := ∀ h R (k : field_structure_def) (τ : valuation_ring_structure h), Sc h R → FiniteDimensional ℚ k → Over k τ →
  ∃ (γ : matrix_quadratic_form_bounds.multiplicative_submultiplicative h) (𝔥 : matrix_quadratic_form_bounds.Lie h), matrix_quadratic_form_bounds.hermite_reduction_conditions (1 / matrix_quadratic_form_bounds.N.subgroup_map h) (matrix_quadratic_form_bounds.H_det_one γ.1 τ) ∧ matrix_quadratic_form_bounds.matrix_bound_from_data.lie_subalgebra_closed_under_commutators 𝔥 (matrix_quadratic_form_bounds.H_det_one γ.1 τ) ∧
    bilinear_form_shift_operator.choice_admissibility (matrix_quadratic_form_bounds.matrix_bound_from_data.succ_from_bound 𝔥) (power_sum_product_bound 16 R (finrank ℚ k))
def poly_property_implication : Prop := ∀ h R X (τ : valuation_ring_structure h) (U : Submodule ℚ (real_matrix h ℚ)), growth_param_conditions R → 4 * h ≤ R → τ ∈ symm_implies h →
  (∀ z ∈ U, matrix_quadratic_form_bounds.subring_second_projection_condition z ∧ cast_to_complex τ * matrix_quadratic_form_bounds.toR z = matrix_quadratic_form_bounds.toR z * cast_to_complex τ) → bilinear_form_shift_operator.choice_admissibility (U : Set (real_matrix h ℚ)) (X : ℕ) →
    bilinear_form_shift_operator.choice_admissibility {z | z ∈ U ∧ (cast_to_complex τ * matrix_quadratic_form_bounds.toR z).trace = 0} (power_sum_product_bound 5 R X)
def dual_lattice_covering_bound : Prop := ∀ h R X (τ : valuation_ring_structure h) 𝔥, growth_param_conditions R → 4 * h ≤ R → matrix_quadratic_form_bounds.matrix_bound_from_data.lie_subalgebra_closed_under_commutators 𝔥 τ → bilinear_form_shift_operator.choice_admissibility (matrix_quadratic_form_bounds.matrix_bound_from_data.succ_from_bound 𝔥) (X : ℕ) →
  bilinear_form_shift_operator.choice_admissibility (matrix_quadratic_form_bounds.matrix_bound_from_data.succ_from_bound (matrix_quadratic_form_bounds.minimal_sub_object τ)) (power_sum_product_bound 9 R X)
def invariant_diagonal_intersection : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] h R X (τ : valuation_ring_structure h) (j : Matrix ι ι ℝ), growth_param_conditions R → 4 * h ≤ R →
  circuit_element j τ → τ ∈ symm_implies h → (∀ γ : matrix_quadratic_form_bounds.multiplicative_submultiplicative h, circuit_element j (matrix_quadratic_form_bounds.H_det_one γ.1 τ)) ∧ (Core τ X → ∃ N ≤ power_sum_product_bound 4 R X,
    Proj (Hom (.orthogonal_rep_trivial j) (.orthogonal_rep_trivial j) ⊥) N ∧
      Proj (Hom ((graded_system.orthogonal_rep_trivial j).G_sum (.orthogonal_rep_trivial (-cast_to_complex τ))) ((graded_system.orthogonal_rep_trivial j).G_sum (.orthogonal_rep_trivial (-cast_to_complex τ))) ⊥) N)
def adjoint_preserves_lattice_membership : Prop := ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (j : Matrix ι ι ℝ)
  (j' : Matrix κ κ ℝ) (a : Matrix κ ι ℤ) (a' : Matrix ι κ ℤ) (δ : ℕ), 0 < δ → a' * a = δ • 1 →
    integer_matrix_cocycle ℝ a * j = j' * integer_matrix_cocycle ℝ a → ∀ y, y ∈ rational_lie_subalgebra_of_real_matrix j ↔ ∃ x ∈ rational_lie_subalgebra_of_real_matrix j', y = integer_matrix_cocycle ℚ a' * x * integer_matrix_cocycle ℚ a
def core_implies_bound : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] h R X (τ : valuation_ring_structure h) (j : Matrix ι ι ℝ), Sc h R →
  circuit_element j τ → Core τ X → full_hypotheses j (power_sum_product_bound 24 R X)

def lattice_join_preserves_property : Prop := ∀ (k : field_structure_def) (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (L : graded_system (lie_algebra_slice_axioms_bundle k) ι)
  (L' : graded_system (lie_algebra_slice_axioms_bundle k) κ), nested_sum_type_x k L → nested_sum_type_x k L' → nested_sum_type_x k (L.G_sum L')
def lattice_scaling_preserves_property : Prop := ∀ (k : field_structure_def) (ι : Type) [Fintype ι] [DecidableEq ι] (L : graded_system (lie_algebra_slice_axioms_bundle k) ι) c, star_compatible_homomorphism c → nested_sum_type_x k L →
  nested_sum_type_x k (L.d_minus c)
def lattice_sublattice_and_power_closure : Prop := ∀ (k : field_structure_def) (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (L : graded_system (lie_algebra_slice_axioms_bundle k) ι),
  (∀ L' : graded_system (lie_algebra_slice_axioms_bundle k) κ, isometry_condition_complex_torus_lattice L' L → nested_sum_type_x k L → nested_sum_type_x k L') ∧ (nested_sum_type_x k L → nested_sum_type_x k (L.pow κ))
def extended_data_nonempty : Prop := ∀ (k : field_structure_def) (ι : Type) [Fintype ι] [DecidableEq ι] (L : graded_system (lie_algebra_slice_axioms_bundle k) ι), nested_sum_type_x k L →
  ∃ τ : valuation_ring_structure (4 * card ι), Over k τ ∧ circuit_element L.j τ
def bounded_set_finiteness : Prop := ∀ k₁ k₂ : field_structure_def, FiniteDimensional ℚ k₁ → FiniteDimensional ℚ k₂ → ∃ k : field_structure_def, k₁ ≤ k ∧ k₂ ≤ k ∧
  FiniteDimensional ℚ k ∧ finrank ℚ k ≤ (finrank ℚ k₁ * finrank ℚ k₂) ^ 2 ∧ ∃ c : lie_algebra_slice_axioms_bundle k →* lie_algebra_slice_axioms_bundle k, star_compatible_homomorphism c

def bounded_isomorphism_conjecture : Prop := paired_orthogonality fun {Γ ι κ} _ _ _ _ _ L L' => ∀ (g R : ℕ) (k : field_structure_def) (r : lie_algebra_slice_axioms_bundle k →* Γ) c χ, card ι ≤ 2 * g →
  card κ ≤ 2 * g → Sc (32 * (g + 1) ^ 2) R → FiniteDimensional ℚ k → star_compatible_homomorphism c → good_basis_data k r χ L → good_basis_data k r χ L' →
    compatible_tau_lie L L' → compatible_tau_lie L' L → full_data_structure_complex_torus_lattice L L' r c (power_sum_product_bound 60 R (finrank ℚ k))

end complex_torus_lattice
