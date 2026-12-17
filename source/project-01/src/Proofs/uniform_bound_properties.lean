import Proofs.abelian_torsion_points

set_option autoImplicit false
noncomputable section
namespace complex_torus_lattice
open abelian_variety_computability CategoryTheory AlgebraicGeometry MonObj Module Matrix Multiplicative
open scoped MatrixGroups
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {K : intermediate_field_Q_abelian_variety_classification} (X : ℕ) (A B : proper_integral_group_scheme K)

def computation_structure : Prop := ∃ l : List (proper_integral_group_scheme K), l.length ≤ X ∧ ∀ B : proper_integral_group_scheme K, B.topological_krull_dim_nat_ramification_uniformization = A.topological_krull_dim_nat_ramification_uniformization →
  (∃ f : A.toGrp ⟶ B.toGrp, (kernel (algebraMap K algebraic_closure_Q_abelian_variety_classification) f).Finite) → ∃ C ∈ l, Nonempty (B.toGrp ≅ C.toGrp)

def splitting_with_power_property : Prop := ∃ N, 0 < N ∧ N ≤ X ∧ ∀ f : A.toGrp ⟶ B.toGrp, kernel (algebraMap K algebraic_closure_Q_abelian_variety_classification) f ⊆ {1} →
  ∃ f' : B.toGrp ⟶ A.toGrp, (f ≫ f').hom.hom = 𝟙 A.X ^ N

def congruent_mod_lattice_matrix_quadratic_forms_2 : Prop := ∀ n, X < n → ∀ φ : main_structure_unitary_approximation_setup A → main_structure_unitary_approximation_setup B, is_multiplicative_on_n_torsion n φ →
  (∀ s P, P ^ n = 1 → φ (H_det_one s P) = H_det_one s (φ P)) → (∀ P, P ^ n = 1 → φ P = 1 → P = 1) →
    ∃ f : A.toGrp ⟶ B.toGrp, (kernel (algebraMap K algebraic_closure_Q_abelian_variety_classification) f).Finite

section
variable {A} {σ : K →+* ℂ} (u : (Fin A.topological_krull_dim_nat_ramification_uniformization → ℂ) →+ Additive (A.pointed_stalk_hom σ))
def holomorphic_frame_condition : Prop := ∃ (U : _) (t : Fin A.topological_krull_dim_nat_ramification_uniformization → Γ(A.X.left, U)), Function.Surjective u ∧
  (∀ V s, IsOpen {z | ⊤ ≤ (u z).toMul.left ⁻¹ᵁ V} ∧
    DifferentiableOn ℂ (fun z => pullback_section_to_ring (u z).toMul.left V s) {z | ⊤ ≤ (u z).toMul.left ⁻¹ᵁ V}) ∧
  ⊤ ≤ (u 0).toMul.left ⁻¹ᵁ U ∧ HasFDerivAt (fun z i => pullback_section_to_ring (u z).toMul.left U (t i)) (ContinuousLinearMap.id ℂ _) 0

theorem kernel_characterization_computable_enumeration_number_fields (Λ) : A.uniformization_condition σ Λ ↔
    ∃ u : _ →+ Additive (A.pointed_stalk_hom σ), u.ker = Λ ∧ holomorphic_frame_condition u :=
  ⟨fun ⟨u, U, t, a, b⟩ => ⟨u, a, U, t, b⟩, fun ⟨u, a, U, t, b⟩ => ⟨u, U, t, a, b⟩⟩

def good_constant {I : Type} [Fintype I] (P : Matrix (Fin A.topological_krull_dim_nat_ramification_uniformization) I ℂ) (E : Matrix I I ℤ) : Prop :=
  ∀ τ : ℂ ≃+* ℂ, (∀ x, τ (σ x) = σ x) → ∀ n : ℕ, n ≠ 0 → ∀ m q : Fin 2 → I → ℤ,
    (∀ k, (u (P *ᵥ fun i => q k i / n)).toMul.left = spec_map_of_ring_hom_abelian_variety_classification (τ : ℂ →+* ℂ) ≫ (u (P *ᵥ fun i => m k i / n)).toMul.left) →
      τ (Complex.exp (2 * Real.pi * Complex.I * ((m 0 ⬝ᵥ E *ᵥ m 1 : ℤ) / n))) =
        Complex.exp (2 * Real.pi * Complex.I * ((q 0 ⬝ᵥ E *ᵥ q 1 : ℤ) / n))
end

def periodic_points_height_bound : Prop := ∀ σ (u : _ →+ Additive (A.pointed_stalk_hom σ)), holomorphic_frame_condition u →
  ∃ (P : _) (j : degree_bound_structure A.topological_krull_dim_nat_ramification_uniformization ℝ) (E : _), dual_tangent_basis_schmidt_evertse_ferretti_toolkit_2 u.ker P j ∧ is_polarization_pair j E ∧ E.det ≤ X ∧ good_constant u P E

def uniform_bound_properties : Prop := ∀ g d (K : intermediate_field_Q_abelian_variety_classification) [NumberField K] (A B : proper_integral_group_scheme K), finrank ℚ K ≤ d → A.topological_krull_dim_nat_ramification_uniformization ≤ g →
  B.topological_krull_dim_nat_ramification_uniformization ≤ g → computation_structure (bound g d) A ∧ splitting_with_power_property (bound g d) A B ∧ congruent_mod_lattice_matrix_quadratic_forms_2 (bound g d) A B ∧
    periodic_points_height_bound (bound g d) A

def finite_set_of_vectors_bound : Prop := ∀ g d, ∃ S : Finset (degree_bound_structure g ℝ), S.card ≤ bound g d ∧
  ∀ (K : intermediate_field_Q_abelian_variety_classification) [NumberField K] (A : proper_integral_group_scheme K), finrank ℚ K ≤ d → A.topological_krull_dim_nat_ramification_uniformization = g → ∀ σ Λ P (j : degree_bound_structure g ℝ),
    A.uniformization_condition σ Λ → dual_tangent_basis_schmidt_evertse_ferretti_toolkit_2 Λ P j → IsLieAbelian (rational_lie_subalgebra_of_real_matrix j) → ∃ P', ∃ j' ∈ S, dual_tangent_basis_schmidt_evertse_ferretti_toolkit_2 Λ P' j'

variable {A} in
def galois_action_matrix_compatibility {n : ℕ} (e : Multiplicative (Fin 2 → ZMod n) →* main_structure_unitary_approximation_setup A) (s : algebraic_closure_Q_abelian_variety_classification ≃ₐ[K] algebraic_closure_Q_abelian_variety_classification)
    (a : Matrix (Fin 2) (Fin 2) (ZMod n)) : Prop := ∀ v, H_det_one s (e (ofAdd v)) = e (ofAdd (a *ᵥ v))

def bounded_congruence_condition : Prop := ∃ M, 0 < M ∧ M ≤ X ∧ ∀ n ≠ 0, ∀ e : Multiplicative (Fin 2 → ZMod n) →* main_structure_unitary_approximation_setup A, Function.Injective e →
  (∀ a : SL(2, ZMod n), (∃ Y : Matrix (Fin 2) (Fin 2) (ZMod n), a.1 = 1 + M • Y) → ∃ s ∈ commutator _, galois_action_matrix_compatibility e s a.1) ∧
    Nat.card (GL (Fin 2) (ZMod n)) ≤ X * Nat.card {a : GL (Fin 2) (ZMod n) | ∃ s, galois_action_matrix_compatibility e s a.1}

def dimension_one_bounded_condition : Prop := ∀ d (K : intermediate_field_Q_abelian_variety_classification) [NumberField K] (A : proper_integral_group_scheme K), finrank ℚ K ≤ d → A.topological_krull_dim_nat_ramification_uniformization = 1 →
  anti_isomorphism_exists (d_minus A) ℤ → bounded_congruence_condition (bound 1 d) A

end complex_torus_lattice
