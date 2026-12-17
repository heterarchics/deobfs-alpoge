import Proofs.lattice_matrix_transfer

set_option autoImplicit false
noncomputable section
namespace complex_torus_lattice
open Matrix Module
open matrix_quadratic_form_bounds (valuation_ring_structure weight_data)
open matrix_quadratic_form_bounds.matrix_bound_from_data (field_structure_def)
open approximation_growth_bounds (growth_param_conditions)
open Fintype (card)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

section
variable {Γ ι κ : Type} [Group Γ] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (L : graded_system Γ ι) (L' : graded_system Γ κ)
def integral_span_condition (X : ℕ) : Prop := ∃ N, 0 < N ∧ N ≤ X ∧ ∀ a ∈ Hom L L' ⊤, vanishing_degree_property a 1 → ∃ a' ∈ Hom L' L ⊤, a' * a = N • 1
def congruence_subgroup_kernel (Δ : Subgroup Γ) : Prop := ∃ n, ∀ s, decode_index n (L.ρ s) = 1 → s ∈ Δ
def has_rational_expansion (c D : ℕ) : Prop := ∀ Δ, congruence_subgroup_kernel L Δ → ∀ n : ℕ+, ∃ N, 0 < N ∧ N ≤ (D * Δ.index + 2) ^ c ∧
  ∀ φ : Matrix ι ι (ZMod n), ∃ l : List Δ, N • φ = (l.map fun s => decode_index n (L.ρ s)).sum
def filtration_pair (M : ℕ) : Prop := ∀ (n : ℕ+) (a : Matrix ι ι (ZMod n)), a.det = 1 → (∃ Y : Matrix ι ι (ZMod n), a = 1 + M • Y) →
  ∃ s ∈ commutator Γ, decode_index n (L.ρ s) = a
def bounded_determinant_range (D : ℕ) : Prop := ∀ n : ℕ+, (n : ℕ).totient ≤ D * Nat.card (Set.range fun s => (decode_index n (L.ρ s)).det)
def index_data_structure (X : ℕ) : Prop := ∀ n : ℕ+, Nat.card (GL ι (ZMod n)) ≤ X * Nat.card (Set.range fun s => decode_index n (L.ρ s))
end

def uniform_bounded_torsion_property : Prop := paired_orthogonality fun L L' => ∀ χ N, hermitian_complex_structure χ L → Proj (Hom (L.G_sum L') (L.G_sum L') ⊤) N → integral_span_condition L L' N
def injective_implies_surjective_mod : Prop := ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] (a : Matrix κ ι ℤ),
  (∀ (n : ℕ+) p, integer_matrix_cocycle (ZMod n) a *ᵥ p = 0 → p = 0) → vanishing_degree_property a 1
def complex_structure_uniqueness : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (j j' : Matrix ι ι ℝ) E, j * j = -1 → j' * j' = -1 →
  is_polarization_pair j E → is_polarization_pair j' E → rational_lie_subalgebra_of_real_matrix j = rational_lie_subalgebra_of_real_matrix j' → IsLieAbelian (rational_lie_subalgebra_of_real_matrix j) → j = j'
def complex_structure_equivalence : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] g Λ (P P' : Matrix (Fin g) ι ℂ) j j', dual_tangent_basis_schmidt_evertse_ferretti_toolkit_2 Λ P j →
  dual_tangent_basis_schmidt_evertse_ferretti_toolkit_2 Λ P' j' → j * j = -1 ∧ (IsLieAbelian (rational_lie_subalgebra_of_real_matrix j) → IsLieAbelian (rational_lie_subalgebra_of_real_matrix j'))
def dual_lattice_existence : Prop := One fun {Γ ι} _ _ _ L => ∀ χ E, structure_involution_properties χ L E → ∃ (L' : graded_system Γ ι) (E' : _) (t : ℕ), L'.j = -L.jᵀ ∧
  (∀ s, (L.ρ s)ᵀ * L'.ρ s = χ s • 1) ∧ structure_involution_properties χ L' E' ∧ E ∈ Hom L L' ⊤ ∧ E' ∈ Hom L' L ⊤ ∧ 0 < t ∧ -E' * E = t • 1 ∧
    L'.jᵀ * integer_matrix_cocycle ℝ E' = (t : ℝ) • (L.jᵀ * integer_matrix_cocycle ℝ E)⁻¹
def antitone_cone_extension : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Q b c : Matrix ι ι ℝ), Q.PosDef → (Q * b).PosDef →
  (Q * c).IsSymm → (∀ k : ℕ, (c * c ^ k).trace = (b * c ^ k).trace) → (Q * c).PosDef
def integer_matrix_approximation_bound_complex_torus_lattice : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (R X : ℕ) (U : AddSubgroup (Matrix ι ι ℤ)) (x : Matrix ι ι ℤ),
  growth_param_conditions R → card ι ≤ R → choice_admissibility X (U : Set (Matrix ι ι ℤ)) → (∀ y ∈ U, (∀ z ∈ U, (y * z).trace = 0) → y = 0) →
    (∀ i j, |x i j| ≤ X) → ∃ N : ℕ, ∃ y ∈ U, 0 < N ∧ (∀ i j, |y i j| ≤ power_sum_product_bound 1 R X) ∧ ∀ z ∈ U, ((N • x - y) * z).trace = 0
def exponential_sum_error_bound_complex_torus_lattice : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] h R X (τ : valuation_ring_structure h) (j : Matrix ι ι ℝ) E w, Sc h R → circuit_element j τ →
  Core τ X → is_polarization_pair j E → weight_data (1 / (card ι + 1).factorial) (jᵀ * integer_matrix_cocycle ℝ E) w →
    ∃ E₀, is_polarization_pair j E₀ ∧ ∀ a b, |E₀ a b| ≤ power_sum_product_bound 24 R X
def determinant_bound_for_core : Prop := One fun L => ∀ h R X (τ : valuation_ring_structure h) χ, Sc h R → circuit_element L.j τ → Core τ X → hermitian_complex_structure χ L → normalization_structure (L.G_sum L) ⊤ X →
  ∃ E, structure_involution_properties χ L E ∧ E.det ≤ power_sum_product_bound 30 R X
def hypothesis_a : Prop := ∀ (k : field_structure_def) (ι : Type) [Fintype ι] [DecidableEq ι] (L : graded_system (lie_algebra_slice_axioms_bundle k) ι), card ι = 2 →
  FiniteDimensional ℚ k → nested_sum_type_x k L → bounded_determinant_range L (finrank ℚ k)
def lattice_scaling_bound_dim2 : Prop := One fun {_ ι} _ _ _ L => ∀ M D, card ι = 2 → 0 < M → filtration_pair L M → bounded_determinant_range L D → index_data_structure L (D * M ^ 4)
def lattice_existence_bound_dim2 : Prop := One fun {_ ι} _ _ _ L => ∀ R k D, card ι = 2 → growth_param_conditions R → has_rational_expansion L (approximation_growth_bounds.E k R) D →
  ∃ M, 0 < M ∧ M ≤ power_sum_product_bound (k + 5) R D ∧ filtration_pair L M

end complex_torus_lattice
