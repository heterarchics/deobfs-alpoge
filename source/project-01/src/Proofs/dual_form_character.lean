import Proofs.uniform_bound_properties
import Proofs.abelian_variety_l_function
import Proofs.bounded_torsion_lifting

set_option autoImplicit false
noncomputable section
namespace complex_torus_lattice
open abelian_variety_computability CategoryTheory AlgebraicGeometry MonObj Module Matrix
open matrix_quadratic_form_bounds.matrix_bound_from_data (field_structure_def)

def orbit_structure {K : intermediate_field_Q_abelian_variety_classification} (χ : stabilizer_of_intermediate_field K → modular_family_torsion) : Prop :=
  ∀ s (N : ℕ+) (ζ : algebraic_closure_Q_abelian_variety_classification), ζ ^ (N : ℕ) = 1 → s ζ = ζ ^ ((χ s).1 N).val
abbrev dual_pair_of_forms {K : intermediate_field_Q_abelian_variety_classification} {A B : proper_integral_group_scheme K} {g g' : ℕ} (Φ : dual_basis_structure_galois_valuation_descent A g) (Φ' : dual_basis_structure_galois_valuation_descent B g') : Prop :=
  Dual (G := A.toGrp) (H := B.toGrp) Φ.t Φ'.t (Hom Φ.L Φ'.L ⊤)

def list_extension_existence : Prop := tree_node_tree_pullback_submodule fun {K} _ A _ => ∀ e g (Φ : dual_basis_structure_galois_valuation_descent A g) X Y, Real e Φ → (X + 1) ^ (4 * g ^ 2 + 1) ≤ Y →
  (∀ (B : proper_integral_group_scheme K) (Φ' : dual_basis_structure_galois_valuation_descent B B.topological_krull_dim_nat_ramification_uniformization), B.topological_krull_dim_nat_ramification_uniformization = A.topological_krull_dim_nat_ramification_uniformization → Real e Φ' → structure_sigma_decomposition_and_lattice Φ.L Φ'.L ⊤ X) → computation_structure Y A
def bidirectional_dual_form_property : Prop := tree_node_tree_pullback_submodule fun A B => ∀ g g' (Φ : dual_basis_structure_galois_valuation_descent A g) (Φ' : dual_basis_structure_galois_valuation_descent B g') X, dual_pair_of_forms Φ Φ' →
  (dual_pair_of_forms Φ' Φ → dual_pair_of_forms Φ Φ → integral_span_condition Φ.L Φ'.L X → splitting_with_power_property X A B) ∧ (torsion_map_power_factorization X A B → congruent_mod_lattice_matrix_quadratic_forms_2 X A B)
def bounded_polynomial_box_construction : Prop := complex_structure_uniqueness → complex_structure_equivalence → uniform_lie_algebra_bound → finite_set_of_vectors_bound
def exists_character_satisfying_root_condition : Prop := ∀ (K : intermediate_field_Q_abelian_variety_classification) [NumberField K], ∃ χ, orbit_structure χ ∧
  ∀ (A : proper_integral_group_scheme K) e g (Φ : dual_basis_structure_galois_valuation_descent A g), Real e Φ → hermitian_complex_structure χ Φ.L
def kernel_splitting_property : Prop := tree_node_tree_pullback_submodule fun {K} _ A _ => ∀ e g (Φ : dual_basis_structure_galois_valuation_descent A g) χ E (u : _ →+ Additive (A.pointed_stalk_hom (e.comp (algebraMap K _)))),
  Real e Φ → orbit_structure χ → structure_involution_properties χ Φ.L E → holomorphic_frame_condition u → ∃ P, dual_tangent_basis_schmidt_evertse_ferretti_toolkit_2 u.ker P Φ.L.j ∧ good_constant u P E
def embedding_continuity : Prop := tree_node_tree_pullback_submodule fun {K} _ A _ => ∀ e g (Φ : dual_basis_structure_galois_valuation_descent A g) Δ, Real e Φ → congruence_subgroup_kernel Φ.L Δ → ∃ k : field_structure_def, FiniteDimensional ℚ k ∧
  finrank ℚ k ≤ finrank ℚ K * Δ.index ∧ ∀ s : stabilizer_of_intermediate_field K, (∀ x, e x ∈ k → s x = x) → s ∈ Δ
def dual_element_is_integer_multiple : Prop := ∀ (F α : Type) [Field F] [Fintype α] [DecidableEq α] (i : F →+* algebraic_closure_Q_abelian_variety_classification) (G : matrix_minor F) (t : character_type α (torus_embedding_data i G))
  U, exact_character_property t → Dual t t U → anti_isomorphism_exists G ℤ → ∀ a ∈ U, ∃ k : ℤ, a = k • 1
def trivial_genus_form_bound : Prop := tree_node_tree_pullback_submodule fun A _ => ∀ g (Φ : dual_basis_structure_galois_valuation_descent A g) M X, g = 1 → 0 < M → M ≤ X → filtration_pair Φ.L M → index_data_structure Φ.L X → bounded_congruence_condition X A
def polynomial_growth_bound_complex_torus_lattice : Prop := ∀ R X m, approximation_growth_bounds.growth_param_conditions R → (∀ n ≤ R, (X + 1) ^ (n ^ 2 + 1) ≤ power_sum_product_bound 1 R X) ∧ X * X ^ 4 ≤ power_sum_product_bound 1 R X ∧
  approximation_growth_bounds.E 1 R * X * X ≤ power_sum_product_bound 2 R X ∧ approximation_growth_bounds.E 1 R * X ≤ power_sum_product_bound 2 R X ∧
    power_sum_product_bound 60 R ((approximation_growth_bounds.E 1 R * X * (X * m)) ^ 2) ≤ (approximation_growth_bounds.E 1 R * X * X * m + 2) ^ approximation_growth_bounds.E 61 R

end complex_torus_lattice
