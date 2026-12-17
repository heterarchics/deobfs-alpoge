import Mathlib
import Proofs.representation_invariant_mean
import Proofs.symplectic_block_matrix_2
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace theta_series_lie_algebra.good_uniformization_hypotheses
open Matrix Complex Filter Topology Metric matrix_quadratic_form_bounds matrix_quadratic_form_bounds.good_uniformization_hypotheses
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
section
variable {G g r : ℕ} {d e : Type} [Fintype d] [Fintype e]
structure epsilon_function_data {Γ : Type} [Group Γ] (π : Γ →* multiplicative_submultiplicative g) (b : Γ → index_type_full_coefficient_valuation_bounds g r ℚ) (c : Γ → degree_bound_structure r ℚ) : Prop where
  cross_term_matrix : ∀ γ, (c γ).IsSymm
  height_of_mul : ∀ γ δ, b (γ * δ) = b γ + gamma_matrix_over_ring ℚ (π γ) * b δ
  mu_smul : ∀ γ δ, c (γ * δ) = c γ + c δ + (2 : ℚ)⁻¹ • make_tuple (b γ) (gamma_matrix_over_ring ℚ (π γ) * b δ)
def trace_quadratic_form_good_uniformization_hypotheses (H : real_matrix g ℝ) (x y : index_type_full_coefficient_valuation_bounds g r ℝ) : ℝ := (xᵀ * H * y).trace
structure extended_data_structure (h : MvPolynomial d ℂ) (S : Set (product_formula_admissible G d e)) (Γ : Subgroup (multiplicative_submultiplicative G)) (g r : ℕ) extends equivariant_projection S Γ g where
  v : upper_triangle_function G → index_type_full_coefficient_valuation_bounds g r ℝ
  s₁ : upper_triangle_function G → degree_bound_structure r ℝ
  s₂ : upper_triangle_function G → degree_bound_structure r ℝ
  b : Γ → index_type_full_coefficient_valuation_bounds g r ℚ
  c : Γ → degree_bound_structure r ℚ
  matrix_cocycle : epsilon_function_data π b c
  ran : ∀ p ∈ S, matrix_analytic_on ℝ v {p.2.1} ∧ matrix_analytic_on ℝ s₁ {p.2.1} ∧ matrix_analytic_on ℝ s₂ {p.2.1} ∧ (s₁ p.2.1).IsSymm ∧ (s₂ p.2.1).IsSymm
  law : ∀ γ : Γ, ∀ p ∈ S, v (extend_action γ.1 p.2.1) = gamma_matrix_over_ring ℝ (π γ) * v p.2.1 + rational_to_real_matrix (b γ) ∧ s₂ (extend_action γ.1 p.2.1) = s₂ p.2.1 ∧
    s₁ (extend_action γ.1 p.2.1) = s₁ p.2.1 + rational_to_real_matrix (c γ) + (2 : ℝ)⁻¹ • make_tuple (rational_to_real_matrix (b γ)) (gamma_matrix_over_ring ℝ (π γ) * v p.2.1)
  cr : ∀ p ∈ S, ∀ z, matrix_fderiv ℝ v p.2.1 (I • z) = -(upper_to_real_block (pr p.2.1) * matrix_fderiv ℝ v p.2.1 z) ∧
    matrix_fderiv ℝ s₂ p.2.1 (I • z) = matrix_fderiv ℝ s₁ p.2.1 z - (2 : ℝ)⁻¹ • make_tuple (v p.2.1) (matrix_fderiv ℝ v p.2.1 z)
  grow_function : ∀ β, Lift h S β → ∃ C : ℝ, ∀ u ∈ upper_half_plane_abc_analytic_foundation, trace_quadratic_form_good_uniformization_hypotheses (bounded_height_property_algebraic_independence_heights_3 (pr (β u).2.1)) (v (β u).2.1) (v (β u).2.1) ≤ C * sum_lo_sq_times u ∧
    ∀ i j, |s₂ (β u).2.1 i j| ≤ C * (1 + u.im)
def Stab {Γ : Type} [Group Γ] (π : Γ →* multiplicative_submultiplicative g) (B : Submodule ℚ (index_type_full_coefficient_valuation_bounds g r ℚ)) : Prop := ∀ γ, ∀ x ∈ B, gamma_matrix_over_ring ℚ (π γ) * x ∈ B
def cocycle_orthogonality {Γ : Type} [Group Γ] (π : Γ →* multiplicative_submultiplicative g) (b : Γ → index_type_full_coefficient_valuation_bounds g r ℚ) (B : Submodule ℚ (index_type_full_coefficient_valuation_bounds g r ℚ)) : Prop :=
  ∀ μ : index_type_full_coefficient_valuation_bounds g r ℚ →ₗ[ℚ] ℚ, (fun γ => μ (b γ)) ∈ basis_enum π → ∀ x ∈ B, μ x = 0
def pairing_vanishing_condition {Γ : Type} (b : Γ → index_type_full_coefficient_valuation_bounds g r ℚ) (c : Γ → degree_bound_structure r ℚ) (B : Submodule ℚ (index_type_full_coefficient_valuation_bounds g r ℚ)) (L : Sub r) : Prop :=
  ∀ (l : degree_bound_structure r ℚ →ₗ[ℚ] ℚ) (μ : index_type_full_coefficient_valuation_bounds g r ℚ →ₗ[ℚ] ℚ), (∀ x ∈ B, ∀ y ∈ B, l (make_tuple x y) = 0) →
    (∀ γ, l (c γ) + μ (b γ) = 0) → ∀ A ∈ L, l A = 0
structure full_data_structure_good_uniformization_hypotheses {Γ : Type} [Group Γ] (π : Γ →* multiplicative_submultiplicative g) (b : Γ → index_type_full_coefficient_valuation_bounds g r ℚ) (c : Γ → degree_bound_structure r ℚ)
    (B : Submodule ℚ (index_type_full_coefficient_valuation_bounds g r ℚ)) (L : Sub r) : Prop where
  matrix_cocycle : epsilon_function_data π b c
  mean : height_data_structure_algebraic_independence_heights_3 π
  stab_u : Stab π B
  mem : ∀ γ, b γ ∈ B ∧ c γ ∈ L
  preservation_under_map_congruence_adic_lifting : cocycle_orthogonality π b B
  commutator_idempotent_decomposition : pairing_vanishing_condition b c B L
variable {h : MvPolynomial d ℂ} {S : Set (product_formula_admissible G d e)} {Γ : Subgroup (multiplicative_submultiplicative G)}
structure fixed_point_extension_data (X : extended_data_structure h S Γ g r) (B : Submodule ℚ (index_type_full_coefficient_valuation_bounds g r ℚ)) (y : index_type_full_coefficient_valuation_bounds g r ℝ) : Prop where
  stab_u : Stab X.π B
  mem : ∀ γ, X.b γ ∈ B
  preservation_under_map_congruence_adic_lifting : cocycle_orthogonality X.π X.b B
  inv : ∀ γ, gamma_matrix_over_ring ℝ (X.π γ) * y = y
  pt : ∀ p ∈ S, X.v p.2.1 - y ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ B ∧ ∀ x ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ B, upper_to_real_block (X.pr p.2.1) * x ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ B
def periodicity_data_structure (X Y : extended_data_structure h S Γ g r) (v₀ : index_type_full_coefficient_valuation_bounds g r ℚ) : Prop := Y.toequivariant_projection = X.toequivariant_projection ∧ (∀ x, Y.v x = X.v x - rational_to_real_matrix v₀ ∧
    Y.s₁ x = X.s₁ x - (2 : ℝ)⁻¹ • make_tuple (rational_to_real_matrix v₀) (X.v x) ∧ Y.s₂ x = X.s₂ x) ∧
  ∀ γ, Y.b γ = X.b γ + gamma_matrix_over_ring ℚ (X.π γ) * v₀ - v₀ ∧ Y.c γ = X.c γ + (2 : ℚ)⁻¹ • make_tuple (X.b γ) (gamma_matrix_over_ring ℚ (X.π γ) * v₀) -
    (2 : ℚ)⁻¹ • make_tuple v₀ (X.b γ + gamma_matrix_over_ring ℚ (X.π γ) * v₀)
structure lie_algebra_compatibility (X : extended_data_structure h S Γ g r) (𝔫 : Lie g) (B : Submodule ℚ (index_type_full_coefficient_valuation_bounds g r ℚ)) (L : Sub r) : Prop where
  mon : minimal_lie_subalgebra_condition ((fun p => X.pr p.2.1) '' S) X.π.range 𝔫
  triangular_map : derivation_on_polynomial_ring 𝔫 B L
  independence_transfer : full_data_structure_good_uniformization_hypotheses X.π X.b X.c B L
  triple_span_set : ∀ p ∈ S, ∀ q ∈ S, X.v p.2.1 - X.v q.2.1 ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ B ∧ X.s₁ p.2.1 - X.s₁ q.2.1 ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ L ∧
    X.s₂ p.2.1 - X.s₂ q.2.1 ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ L
  nilpotent_ideal_membership : ∀ p ∈ S, (∀ x ∈ B, upper_to_real_block (X.pr p.2.1) * rational_to_real_matrix x ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ B ∧ make_tuple (X.v p.2.1) (rational_to_real_matrix x) ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ L) ∧
    ∀ a ∈ 𝔫, toR a * X.v p.2.1 ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ B
end
def induction_on_setup (P : ∀ {G g r : ℕ} {d e : Type} [Fintype d] [Fintype e] {h : MvPolynomial d ℂ} {S : Set (product_formula_admissible G d e)}
    {Γ : Subgroup (multiplicative_submultiplicative G)}, extended_data_structure h S Γ g r → Prop) : Prop :=
  ∀ (G g r : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (product_formula_admissible G d e))
    (Γ : Subgroup (multiplicative_submultiplicative G)), good_set_conditions h S Γ → IsConnected S → ∀ X : extended_data_structure h S Γ g r, P X

def rational_submodule_extension_property : Prop := ∀ (m n : Type) [Fintype m] [Fintype n],
  (∀ (K : Submodule ℚ (Matrix m n ℚ)) (x : Matrix m n ℝ), x ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ K ↔ ∀ l : ℝ →ₗ[ℚ] ℚ, x.map l ∈ K) ∧
  ∀ N : Submodule ℝ (Matrix m n ℝ), (∀ μ : Matrix m n ℝ, (∀ x ∈ N, (μᵀ * x).trace = 0) → ∀ l : ℝ →ₗ[ℚ] ℚ,
    ∀ x ∈ N, ((rational_to_real_matrix (μ.map l))ᵀ * x).trace = 0) → ∃ K : Submodule ℚ (Matrix m n ℚ), extend_scalars_submodule_theta_series_lie_algebra ℝ K = N
def coboundary_shift_existence : Prop := induction_on_setup fun X => ∀ v₀, ∃ Y, periodicity_data_structure X Y v₀
def main_implication_chain_1_good_uniformization_hypotheses_2 : Prop := galois_sum_bound → matrix_entry_growth_bound → coboundary_shift_existence
def equivariant_projection_existence : Prop := induction_on_setup fun {_ g r _ _ _ _ _ S _} X => ∀ K, Stab X.π K → ∃ P : index_type_full_coefficient_valuation_bounds g r ℝ →ₗ[ℝ] index_type_full_coefficient_valuation_bounds g r ℝ,
  (∀ x, P x ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ K) ∧ (∀ x ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ K, P x = x) ∧ (∀ γ x, P (gamma_matrix_over_ring ℝ (X.π γ) * x) = gamma_matrix_over_ring ℝ (X.π γ) * P x) ∧
    ∀ p ∈ S, ∀ x y, trace_quadratic_form_good_uniformization_hypotheses (bounded_height_property_algebraic_independence_heights_3 (X.pr p.2.1)) (P x) y = trace_quadratic_form_good_uniformization_hypotheses (bounded_height_property_algebraic_independence_heights_3 (X.pr p.2.1)) x (P y)
def main_implication_chain_2_good_uniformization_hypotheses_2 : Prop := transcendence_prop_statement → number_theoretic_transfer → triple_interaction_limit → equivariant_projection_existence
def fixed_point_in_stable_submodule : Prop := induction_on_setup fun {_ g r _ _ _ _ _ S _} X => ∀ K, Stab X.π K → (∀ γ, X.b γ ∈ K) →
  ∃ y : index_type_full_coefficient_valuation_bounds g r ℝ, (∀ γ, gamma_matrix_over_ring ℝ (X.π γ) * y = y) ∧ ∀ p ∈ S, X.v p.2.1 - y ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ K
def main_implication_chain_3_good_uniformization_hypotheses_2 : Prop := subfield_containment_prop → galois_sum_bound → strip_domain_existence → conjecture_main → invariant_function_constancy_good_uniformization_hypotheses → sqrt_trace_subharmonic → constant_on_preconnected_set → equivariant_projection_existence → fixed_point_in_stable_submodule
def coboundary_representative_existence : Prop := ∀ (g r : ℕ) (Γ : Type) [Group Γ] (π : Γ →* multiplicative_submultiplicative g) (b : Γ → index_type_full_coefficient_valuation_bounds g r ℚ) (K : Submodule ℚ (index_type_full_coefficient_valuation_bounds g r ℚ)),
  height_data_structure_algebraic_independence_heights_3 π → (∀ γ δ, b (γ * δ) = b γ + gamma_matrix_over_ring ℚ (π γ) * b δ) →
    (∀ μ : index_type_full_coefficient_valuation_bounds g r ℚ →ₗ[ℚ] ℚ, (∀ x ∈ K, μ x = 0) → (fun γ => μ (b γ)) ∈ basis_enum π) →
    ∃ v₀ : index_type_full_coefficient_valuation_bounds g r ℚ, ∀ γ, b γ + gamma_matrix_over_ring ℚ (π γ) * v₀ - v₀ ∈ K
def norm_quotient_bound : Prop := induction_on_setup fun {_ g r _ _ _ _ _ S _} X =>
  (∀ μ : index_type_full_coefficient_valuation_bounds g r ℚ, (fun γ => (μᵀ * X.b γ).trace) ∈ basis_enum X.π →
    ∀ p ∈ S, ∀ q ∈ S, ((rational_to_real_matrix μ)ᵀ * (X.v p.2.1 - X.v q.2.1)).trace = 0) ∧
  ∀ μ : index_type_full_coefficient_valuation_bounds g r ℝ, (∀ p ∈ S, ∀ q ∈ S, (μᵀ * (X.v p.2.1 - X.v q.2.1)).trace = 0) → ∀ l : ℝ →ₗ[ℚ] ℚ,
    (fun γ => ((μ.map l)ᵀ * X.b γ).trace) ∈ basis_enum X.π
def trace_orthogonality_main_hypotheses : Prop := complex_torus_lattice → connected_periodicity_implies_pi_condition → coboundary_representative_existence → coboundary_shift_existence → fixed_point_in_stable_submodule → norm_quotient_bound
def difference_span_invariance : Prop := induction_on_setup fun {_ _ _ _ _ _ _ _ S _} X =>
  ∀ x ∈ Submodule.span ℝ {x | ∃ p ∈ S, ∃ q ∈ S, x = X.v p.2.1 - X.v q.2.1},
    (∀ γ, gamma_matrix_over_ring ℝ (X.π γ) * x ∈ Submodule.span ℝ {x | ∃ p ∈ S, ∃ q ∈ S, x = X.v p.2.1 - X.v q.2.1}) ∧
    ∀ p ∈ S, upper_to_real_block (X.pr p.2.1) * x ∈ Submodule.span ℝ {x | ∃ p ∈ S, ∃ q ∈ S, x = X.v p.2.1 - X.v q.2.1}
def difference_span_invariance_hypotheses : Prop := constant_on_preconnected_set → main_conclusion_two → difference_span_invariance
def tau_le_W : Prop := induction_on_setup fun X => ∃ v₀ Y B y, periodicity_data_structure X Y v₀ ∧ fixed_point_extension_data Y B y
def decomposition_main_hypotheses : Prop := connected_periodicity_implies_pi_condition → rational_submodule_extension_property → coboundary_representative_existence → coboundary_shift_existence → fixed_point_in_stable_submodule → norm_quotient_bound → difference_span_invariance → tau_le_W
def stabilizer_quadratic_bound : Prop := induction_on_setup fun {_ g r _ _ _ _ _ S _} X => ∀ B, Stab X.π B → ∀ χ : index_type_full_coefficient_valuation_bounds g r ℝ →ₗ[ℝ] ℝ,
  (∀ γ, ∀ x ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ B, χ (gamma_matrix_over_ring ℝ (X.π γ) * x) = χ x) →
    ∃ C : ℝ, ∀ p ∈ S, ∀ x ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ B, χ x ^ 2 ≤ C * trace_quadratic_form_good_uniformization_hypotheses (bounded_height_property_algebraic_independence_heights_3 (X.pr p.2.1)) x x
def stabilizer_bound_hypotheses_good_uniformization_hypotheses_2 : Prop := galois_sum_bound → main_conclusion_two → equivariant_projection_existence → stabilizer_quadratic_bound
def bilinear_form_vanishing : Prop := induction_on_setup fun {_ g r _ _ _ _ _ S _} X => ∀ B y, fixed_point_extension_data X B y → ∀ (l : degree_bound_structure r ℝ →ₗ[ℝ] ℝ) (χ : index_type_full_coefficient_valuation_bounds g r ℝ →ₗ[ℝ] ℝ),
  (∀ x ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ B, ∀ x' ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ B, l (make_tuple x x') = 0) → (∀ γ, l (rational_to_real_matrix (X.c γ) + make_tuple (rational_to_real_matrix (X.b γ)) y) = χ (rational_to_real_matrix (X.b γ))) →
    (∀ x ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ B, χ x = 0) ∧ ∀ p ∈ S, ∀ q ∈ S, l (X.s₂ p.2.1 - X.s₂ q.2.1) = 0 ∧
      l (X.s₁ p.2.1 - X.s₁ q.2.1 + (2 : ℝ)⁻¹ • make_tuple (X.v p.2.1 - X.v q.2.1) y) = 0
def bilinear_vanishing_main_hypotheses : Prop := subfield_containment_prop → galois_sum_bound → strip_domain_existence → matrix_entry_growth_bound → invariant_function_constancy_good_uniformization_hypotheses → imaginary_linear_growth_implies_negligible_real → constant_on_preconnected_set → main_conclusion_two → stabilizer_quadratic_bound → bilinear_form_vanishing
def matrix_determinant_diophantine_approximation : Prop := induction_on_setup fun {_ _ _ _ _ _ _ _ S _} X => ∀ B y, fixed_point_extension_data X B y →
  ∀ 𝔫, minimal_lie_subalgebra_condition ((fun p => X.pr p.2.1) '' S) X.π.range 𝔫 →
    ∃ v₁ Y L, periodicity_data_structure X Y v₁ ∧ lie_algebra_compatibility Y 𝔫 B L ∧ ∀ γ, gamma_matrix_over_ring ℚ (X.π γ) * v₁ = v₁
def invariant_decomposition_hypotheses : Prop := connected_periodicity_implies_pi_condition → main_conclusion_two → rational_submodule_extension_property → coboundary_shift_existence → bilinear_form_vanishing → matrix_determinant_diophantine_approximation
def cocycle_vanishing : Prop := ∀ (g r : ℕ) (Γ : Type) [Group Γ] (π : Γ →* multiplicative_submultiplicative g) (b : Γ → index_type_full_coefficient_valuation_bounds g r ℚ) c B L, full_data_structure_good_uniformization_hypotheses π b c B L →
  ∀ (l : Γ → degree_bound_structure r ℚ →ₗ[ℚ] ℚ) (q : Γ → index_type_full_coefficient_valuation_bounds g r ℚ →ₗ[ℚ] index_type_full_coefficient_valuation_bounds g r ℚ →ₗ[ℚ] ℚ) (μ : Γ → index_type_full_coefficient_valuation_bounds g r ℚ →ₗ[ℚ] ℚ) (m : Γ → ℚ),
    (∀ A, (fun γ => l γ A) ∈ basis_enum π) → (∀ x y, (fun γ => q γ x y) ∈ basis_enum π) → (∀ x, (fun γ => μ γ x) ∈ basis_enum π) →
    m ∈ basis_enum π → (∀ γ, l γ (c γ) + q γ (b γ) (b γ) + μ γ (b γ) + m γ = 0) →
    ∀ γ, (∀ A ∈ L, l γ A = 0) ∧ (∀ x ∈ B, q γ x x = 0 ∧ μ γ x = 0) ∧ m γ = 0
def cocycle_vanishing_hypotheses : Prop := complex_torus_lattice → submodule_shift_invariance_good_uniformization_hypotheses → cocycle_vanishing
def normal_subgroup_with_representation_property : Prop := ∀ (g r : ℕ) (Γ : Type) [Group Γ] (π : Γ →* multiplicative_submultiplicative g) (b : Γ → index_type_full_coefficient_valuation_bounds g r ℚ) c B L, full_data_structure_good_uniformization_hypotheses π b c B L →
  ∀ a, subring_second_projection_condition a → derivation_element π ℚ a → ∀ x ∈ B, ∀ A ∈ L, ∃ (s : Finset Γ) (t : Γ → ℚ), ∀ Y : real_matrix (g + r) ℚ, is_block_upper_triangular Y →
    sum_elim_preserves_family 0 a x A * Y - Y * sum_elim_preserves_family 0 a x A =
      ∑ γ ∈ s, t γ • (exp_image (gamma_matrix_over_ring ℚ (π γ)) (b γ) (c γ) * Y * (exp_image (gamma_matrix_over_ring ℚ (π γ)) (b γ) (c γ))⁻¹ - Y)
def commutator_decomposition_hypotheses : Prop := seminorm_axioms → symplectic_embedding_axioms → complex_torus_lattice → cocycle_vanishing → normal_subgroup_with_representation_property

end theta_series_lie_algebra.good_uniformization_hypotheses
