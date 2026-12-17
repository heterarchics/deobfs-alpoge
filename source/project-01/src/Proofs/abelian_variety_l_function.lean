import Proofs.galois_action_dual_pair
import Proofs.torsion_compatibility_morphisms

set_option autoImplicit false
noncomputable section
namespace complex_torus_lattice
open abelian_variety_computability CategoryTheory AlgebraicGeometry MonObj Module Matrix Multiplicative
open matrix_quadratic_forms_2 (abelian_variety_multiplicative_structure frobenius_energy_measure is_isomorphism_of_additive_map)
open matrix_quadratic_form_bounds.matrix_bound_from_data (field_structure_def)

variable {K : intermediate_field_Q_abelian_variety_classification}
abbrev to_algebra_object (A : proper_integral_group_scheme K) : galois_stabilizer_spec.proper_integral_group_object_galois_stabilizer_arithmetic K := ⟨A.X, A.grp, A.proper, A.integral⟩
def implies_4 (s : stabilizer_of_intermediate_field K) : galois_stabilizer_spec.stabilizer_of_intermediate_field K := ⟨s.toRingEquiv, fun z m => s.commutes ⟨z, m⟩⟩
variable {A B : proper_integral_group_scheme K} {g g' : ℕ}
def Real (e : algebraic_closure_Q_abelian_variety_classification →+* ℂ) (Φ : dual_basis_structure_galois_valuation_descent A g) : Prop := ∃ F : abelian_variety_multiplicative_structure (to_algebra_object A) e g, Φ.L.j = F.complex ∧
  (∀ s, (Φ.L.ρ s).map Subtype.val = F.law (implies_4 s)) ∧
    ∀ (n : ℕ+) (m : frobenius_energy_measure g → ℤ), Φ.t n (ofAdd fun i => (m i : ZMod n)) = (F.torsion fun i => m i / n).hom
def lower_bound_set {e : algebraic_closure_Q_abelian_variety_classification →+* ℂ} (F : abelian_variety_multiplicative_structure (to_algebra_object A) e g) (F' : abelian_variety_multiplicative_structure (to_algebra_object B) e g')
    (φ : galois_stabilizer_spec.main_structure_unitary_approximation_setup (to_algebra_object A) →+ galois_stabilizer_spec.main_structure_unitary_approximation_setup (to_algebra_object B)) (a : Matrix (frobenius_energy_measure g') (frobenius_energy_measure g) ℤ) : Prop :=
  ∀ P (x : frobenius_energy_measure g → ℝ), galois_stabilizer_spec.valuation_ring_structure.map (to_algebra_object A) e rfl P = F.exp (F.period *ᵥ fun i => (x i : ℂ)) →
    galois_stabilizer_spec.valuation_ring_structure.map (to_algebra_object B) e rfl (φ P) = F'.exp (F'.period *ᵥ fun i => ((integer_matrix_cocycle ℝ a *ᵥ x) i : ℂ))

def dense_implies_nonempty_extension : Prop := tree_node_tree_pullback_submodule fun A _ => ∀ e, ∃ Φ : dual_basis_structure_galois_valuation_descent A A.topological_krull_dim_nat_ramification_uniformization, Real e Φ
def ranking_property : Prop := ∀ (K : intermediate_field_Q_abelian_variety_classification) [NumberField K], ∃ χ, ∀ (A : proper_integral_group_scheme K) e g (Φ : dual_basis_structure_galois_valuation_descent A g), Real e Φ → hermitian_complex_structure χ Φ.L
def matrix_extension_degree_bound : Prop := tree_node_tree_pullback_submodule fun A B => ∀ e g g' (F : abelian_variety_multiplicative_structure (to_algebra_object A) e g) (F' : abelian_variety_multiplicative_structure (to_algebra_object B) e g'),
  (∀ a, integer_matrix_cocycle ℝ a * F.complex = F'.complex * integer_matrix_cocycle ℝ a → ∃ φ, is_isomorphism_of_additive_map φ ∧ lower_bound_set F F' φ a) ∧
    ∀ φ, is_isomorphism_of_additive_map φ → ∃ a, integer_matrix_cocycle ℝ a * F.complex = F'.complex * integer_matrix_cocycle ℝ a ∧ lower_bound_set F F' φ a
def L_function_equivalence : Prop := tree_node_tree_pullback_submodule fun A B => ∀ e g g' (Φ : dual_basis_structure_galois_valuation_descent A g) (Φ' : dual_basis_structure_galois_valuation_descent B g'), Real e Φ → Real e Φ' → compatible_tau_lie Φ.L Φ'.L
def dual_torsion_pairing : Prop := tree_node_tree_pullback_submodule fun A B => ∀ e g g' (Φ : dual_basis_structure_galois_valuation_descent A g) (Φ' : dual_basis_structure_galois_valuation_descent B g'), Real e Φ → Real e Φ' →
  Dual (G := A.toGrp) (H := B.toGrp) Φ.t Φ'.t (Hom Φ.L Φ'.L ⊤)
def dual_universal_cover_pairing : Prop := tree_node_tree_pullback_submodule fun A B => ∀ e g g' (Φ : dual_basis_structure_galois_valuation_descent A g) (Φ' : dual_basis_structure_galois_valuation_descent B g') u u', Real e Φ → Real e Φ' → split_isomorphism u → split_isomorphism u' →
  Dual (Φ.up u) (Φ'.up u') (Hom Φ.L Φ'.L ⊥)
def bounded_finite_dimensional_field : Prop := tree_node_tree_pullback_submodule fun {K} _ A _ => ∀ e g (Φ : dual_basis_structure_galois_valuation_descent A g) R, Real e Φ → approximation_growth_bounds.growth_param_conditions R → g ≤ R → ∃ k : field_structure_def,
  FiniteDimensional ℚ k ∧ finrank ℚ k ≤ approximation_growth_bounds.E 1 R * finrank ℚ K ∧ (∀ x : K, e x ∈ k) ∧
    ∀ k', k ≤ k' → ∀ r : lie_algebra_slice_axioms_bundle k' →* stabilizer_of_intermediate_field K, approximation_data_structure_inner_product_convergence e r → nested_sum_type_x k' (Φ.L.reindex_T r)
def existence_of_Hodge_point : Prop := tree_node_tree_pullback_submodule fun {K} _ A _ => ∀ σ, (∃ e : algebraic_closure_Q_abelian_variety_classification →+* ℂ, e.comp (algebraMap K _) = σ) ∧ (∃ Λ, A.uniformization_condition σ Λ) ∧
  ∀ e g (Φ : dual_basis_structure_galois_valuation_descent A g) Λ, Real e Φ → A.uniformization_condition (e.comp (algebraMap K _)) Λ → ∃ P, dual_tangent_basis_schmidt_evertse_ferretti_toolkit_2 Λ P Φ.L.j

end complex_torus_lattice
