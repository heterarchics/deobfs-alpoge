import Mathlib
import Proofs.representation_invariant_mean
import Proofs.symplectic_block_matrix_3
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace theta_series_lie_algebra.good_uniformization_hypotheses
open Matrix Complex Filter Topology Metric matrix_quadratic_form_bounds matrix_quadratic_form_bounds.good_uniformization_hypotheses
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
section
variable {G g r : ℕ} {d e : Type} [Fintype d] [Fintype e]
structure cocycle_condition_structure {Γ : Type} [Group Γ] (π : Γ →* multiplicative_submultiplicative g) (b : Γ → is_product_function g r ℚ) (c : Γ → neighborhood_structure r ℚ) : Prop where
  witt_trunc_lift : ∀ γ, (c γ).IsSymm
  big_o_mul_continuous_at : ∀ γ δ, b (γ * δ) = b γ + coord_is_special ℚ (π γ) * b δ
  sandwich_mul_distrib : ∀ γ δ, c (γ * δ) = c γ + c δ + (2 : ℚ)⁻¹ • make_tuple (b γ) (coord_is_special ℚ (π γ) * b δ)
def trace_quadratic_form_good_uniformization_hypotheses (H : matrix_over g ℝ) (x y : is_product_function g r ℝ) : ℝ := (xᵀ * H * y).trace
structure extended_data_structure (h : MvPolynomial d ℂ) (S : Set (full_point G d e)) (Γ : Subgroup (multiplicative_submultiplicative G)) (g r : ℕ) extends equivariant_projection S Γ g where
  v : upper_triangle_function G → is_product_function g r ℝ
  s₁ : upper_triangle_function G → neighborhood_structure r ℝ
  s₂ : upper_triangle_function G → neighborhood_structure r ℝ
  b : Γ → is_product_function g r ℚ
  c : Γ → neighborhood_structure r ℚ
  cocycle_property : cocycle_condition_structure π b c
  ran : ∀ p ∈ S, matrix_analytic_on ℝ v {p.2.1} ∧ matrix_analytic_on ℝ s₁ {p.2.1} ∧ matrix_analytic_on ℝ s₂ {p.2.1} ∧ (s₁ p.2.1).IsSymm ∧ (s₂ p.2.1).IsSymm
  law : ∀ γ : Γ, ∀ p ∈ S, v (extend_action γ.1 p.2.1) = coord_is_special ℝ (π γ) * v p.2.1 + map_to_real_x (b γ) ∧ s₂ (extend_action γ.1 p.2.1) = s₂ p.2.1 ∧
    s₁ (extend_action γ.1 p.2.1) = s₁ p.2.1 + map_to_real_x (c γ) + (2 : ℝ)⁻¹ • make_tuple (map_to_real_x (b γ)) (coord_is_special ℝ (π γ) * v p.2.1)
  cr : ∀ p ∈ S, ∀ z, matrix_fderiv ℝ v p.2.1 (I • z) = -(upper_to_real_block (pr p.2.1) * matrix_fderiv ℝ v p.2.1 z) ∧
    matrix_fderiv ℝ s₂ p.2.1 (I • z) = matrix_fderiv ℝ s₁ p.2.1 z - (2 : ℝ)⁻¹ • make_tuple (v p.2.1) (matrix_fderiv ℝ v p.2.1 z)
  grow_function : ∀ β, Lift h S β → ∃ C : ℝ, ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, trace_quadratic_form_good_uniformization_hypotheses (col_dual_map (pr (β u).2.1)) (v (β u).2.1) (v (β u).2.1) ≤ C * entropy_bound_function u ∧
    ∀ i j, |s₂ (β u).2.1 i j| ≤ C * (1 + u.im)
def Stab {Γ : Type} [Group Γ] (π : Γ →* multiplicative_submultiplicative g) (B : Submodule ℚ (is_product_function g r ℚ)) : Prop := ∀ γ, ∀ x ∈ B, coord_is_special ℚ (π γ) * x ∈ B
def cocycle_orthogonality {Γ : Type} [Group Γ] (π : Γ →* multiplicative_submultiplicative g) (b : Γ → is_product_function g r ℚ) (B : Submodule ℚ (is_product_function g r ℚ)) : Prop :=
  ∀ μ : is_product_function g r ℚ →ₗ[ℚ] ℚ, (fun γ => μ (b γ)) ∈ coeff_existence_over_K π → ∀ x ∈ B, μ x = 0
def pairing_vanishing_condition {Γ : Type} (b : Γ → is_product_function g r ℚ) (c : Γ → neighborhood_structure r ℚ) (B : Submodule ℚ (is_product_function g r ℚ)) (L : Sub r) : Prop :=
  ∀ (l : neighborhood_structure r ℚ →ₗ[ℚ] ℚ) (μ : is_product_function g r ℚ →ₗ[ℚ] ℚ), (∀ x ∈ B, ∀ y ∈ B, l (make_tuple x y) = 0) →
    (∀ γ, l (c γ) + μ (b γ) = 0) → ∀ A ∈ L, l A = 0
structure full_data_structure_good_uniformization_hypotheses {Γ : Type} [Group Γ] (π : Γ →* multiplicative_submultiplicative g) (b : Γ → is_product_function g r ℚ) (c : Γ → neighborhood_structure r ℚ)
    (B : Submodule ℚ (is_product_function g r ℚ)) (L : Sub r) : Prop where
  cocycle_property : cocycle_condition_structure π b c
  mean : invariant_mean_property π
  lift_matrix_invariance : Stab π B
  mem : ∀ γ, b γ ∈ B ∧ c γ ∈ L
  preservation_under_map_congruence_adic_lifting : cocycle_orthogonality π b B
  commutator_idempotent_decomposition : pairing_vanishing_condition b c B L
variable {h : MvPolynomial d ℂ} {S : Set (full_point G d e)} {Γ : Subgroup (multiplicative_submultiplicative G)}
structure fixed_point_extension_data (X : extended_data_structure h S Γ g r) (B : Submodule ℚ (is_product_function g r ℚ)) (y : is_product_function g r ℝ) : Prop where
  lift_matrix_invariance : Stab X.π B
  mem : ∀ γ, X.b γ ∈ B
  preservation_under_map_congruence_adic_lifting : cocycle_orthogonality X.π X.b B
  inv : ∀ γ, coord_is_special ℝ (X.π γ) * y = y
  pt : ∀ p ∈ S, X.v p.2.1 - y ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ B ∧ ∀ x ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ B, upper_to_real_block (X.pr p.2.1) * x ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ B
def structure_morphism_data (X Y : extended_data_structure h S Γ g r) (v₀ : is_product_function g r ℚ) : Prop := Y.toequivariant_projection = X.toequivariant_projection ∧ (∀ x, Y.v x = X.v x - map_to_real_x v₀ ∧
    Y.s₁ x = X.s₁ x - (2 : ℝ)⁻¹ • make_tuple (map_to_real_x v₀) (X.v x) ∧ Y.s₂ x = X.s₂ x) ∧
  ∀ γ, Y.b γ = X.b γ + coord_is_special ℚ (X.π γ) * v₀ - v₀ ∧ Y.c γ = X.c γ + (2 : ℚ)⁻¹ • make_tuple (X.b γ) (coord_is_special ℚ (X.π γ) * v₀) -
    (2 : ℚ)⁻¹ • make_tuple v₀ (X.b γ + coord_is_special ℚ (X.π γ) * v₀)
structure orthogonal_idempotent_decomposition_spectral_decomposition_core (X : extended_data_structure h S Γ g r) (𝔫 : Lie g) (B : Submodule ℚ (is_product_function g r ℚ)) (L : Sub r) : Prop where
  mon : minimal_lie_subalgebra_condition ((fun p => X.pr p.2.1) '' S) X.π.range 𝔫
  three_way_shifted_sum : principal_element_conditions 𝔫 B L
  direct_sum_submodule_correspondence_instance : full_data_structure_good_uniformization_hypotheses X.π X.b X.c B L
  tau_difference_formula : ∀ p ∈ S, ∀ q ∈ S, X.v p.2.1 - X.v q.2.1 ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ B ∧ X.s₁ p.2.1 - X.s₁ q.2.1 ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ L ∧
    X.s₂ p.2.1 - X.s₂ q.2.1 ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ L
  top_divides_y0 : ∀ p ∈ S, (∀ x ∈ B, upper_to_real_block (X.pr p.2.1) * map_to_real_x x ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ B ∧ make_tuple (X.v p.2.1) (map_to_real_x x) ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ L) ∧
    ∀ a ∈ 𝔫, toR a * X.v p.2.1 ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ B
end
def conclusion_holds (P : ∀ {G g r : ℕ} {d e : Type} [Fintype d] [Fintype e] {h : MvPolynomial d ℂ} {S : Set (full_point G d e)}
    {Γ : Subgroup (multiplicative_submultiplicative G)}, extended_data_structure h S Γ g r → Prop) : Prop :=
  ∀ (G g r : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (full_point G d e))
    (Γ : Subgroup (multiplicative_submultiplicative G)), good_set_conditions h S Γ → IsConnected S → ∀ X : extended_data_structure h S Γ g r, P X

def pair_to_lie_eval : Prop := ∀ (m n : Type) [Fintype m] [Fintype n],
  (∀ (K : Submodule ℚ (Matrix m n ℚ)) (x : Matrix m n ℝ), x ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ K ↔ ∀ l : ℝ →ₗ[ℚ] ℚ, x.map l ∈ K) ∧
  ∀ N : Submodule ℝ (Matrix m n ℝ), (∀ μ : Matrix m n ℝ, (∀ x ∈ N, (μᵀ * x).trace = 0) → ∀ l : ℝ →ₗ[ℚ] ℚ,
    ∀ x ∈ N, ((map_to_real_x (μ.map l))ᵀ * x).trace = 0) → ∃ K : Submodule ℚ (Matrix m n ℚ), extend_scalars_submodule_theta_series_lie_algebra ℝ K = N
def coboundary_shift_existence : Prop := conclusion_holds fun X => ∀ v₀, ∃ Y, structure_morphism_data X Y v₀
def main_implication_chain_1_good_uniformization_hypotheses_2 : Prop := galois_sum_bound → matrix_entry_growth_bound → coboundary_shift_existence
def equivariant_projection_existence : Prop := conclusion_holds fun {_ g r _ _ _ _ _ S _} X => ∀ K, Stab X.π K → ∃ P : is_product_function g r ℝ →ₗ[ℝ] is_product_function g r ℝ,
  (∀ x, P x ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ K) ∧ (∀ x ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ K, P x = x) ∧ (∀ γ x, P (coord_is_special ℝ (X.π γ) * x) = coord_is_special ℝ (X.π γ) * P x) ∧
    ∀ p ∈ S, ∀ x y, trace_quadratic_form_good_uniformization_hypotheses (col_dual_map (X.pr p.2.1)) (P x) y = trace_quadratic_form_good_uniformization_hypotheses (col_dual_map (X.pr p.2.1)) x (P y)
def main_implication_chain_2_good_uniformization_hypotheses_2 : Prop := existence_of_special_representations → number_theoretic_transfer → separable_element → equivariant_projection_existence
def fixed_point_in_stable_submodule : Prop := conclusion_holds fun {_ g r _ _ _ _ _ S _} X => ∀ K, Stab X.π K → (∀ γ, X.b γ ∈ K) →
  ∃ y : is_product_function g r ℝ, (∀ γ, coord_is_special ℝ (X.π γ) * y = y) ∧ ∀ p ∈ S, X.v p.2.1 - y ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ K
def main_implication_chain_3_good_uniformization_hypotheses_2 : Prop := beta_representation_prop → galois_sum_bound → strip_domain_existence → conjecture_main → invariant_function_constancy_good_uniformization_hypotheses → sqrt_trace_subharmonic → combined_property_def → equivariant_projection_existence → fixed_point_in_stable_submodule
def coboundary_representative_existence : Prop := ∀ (g r : ℕ) (Γ : Type) [Group Γ] (π : Γ →* multiplicative_submultiplicative g) (b : Γ → is_product_function g r ℚ) (K : Submodule ℚ (is_product_function g r ℚ)),
  invariant_mean_property π → (∀ γ δ, b (γ * δ) = b γ + coord_is_special ℚ (π γ) * b δ) →
    (∀ μ : is_product_function g r ℚ →ₗ[ℚ] ℚ, (∀ x ∈ K, μ x = 0) → (fun γ => μ (b γ)) ∈ coeff_existence_over_K π) →
    ∃ v₀ : is_product_function g r ℚ, ∀ γ, b γ + coord_is_special ℚ (π γ) * v₀ - v₀ ∈ K
def zero_pos_def : Prop := conclusion_holds fun {_ g r _ _ _ _ _ S _} X =>
  (∀ μ : is_product_function g r ℚ, (fun γ => (μᵀ * X.b γ).trace) ∈ coeff_existence_over_K X.π →
    ∀ p ∈ S, ∀ q ∈ S, ((map_to_real_x μ)ᵀ * (X.v p.2.1 - X.v q.2.1)).trace = 0) ∧
  ∀ μ : is_product_function g r ℝ, (∀ p ∈ S, ∀ q ∈ S, (μᵀ * (X.v p.2.1 - X.v q.2.1)).trace = 0) → ∀ l : ℝ →ₗ[ℚ] ℚ,
    (fun γ => ((μ.map l)ᵀ * X.b γ).trace) ∈ coeff_existence_over_K X.π
def trace_orthogonality_main_hypotheses : Prop := complex_torus_lattice → connected_periodicity_implies_pi_condition → coboundary_representative_existence → coboundary_shift_existence → fixed_point_in_stable_submodule → zero_pos_def
def difference_span_invariance : Prop := conclusion_holds fun {_ _ _ _ _ _ _ _ S _} X =>
  ∀ x ∈ Submodule.span ℝ {x | ∃ p ∈ S, ∃ q ∈ S, x = X.v p.2.1 - X.v q.2.1},
    (∀ γ, coord_is_special ℝ (X.π γ) * x ∈ Submodule.span ℝ {x | ∃ p ∈ S, ∃ q ∈ S, x = X.v p.2.1 - X.v q.2.1}) ∧
    ∀ p ∈ S, upper_to_real_block (X.pr p.2.1) * x ∈ Submodule.span ℝ {x | ∃ p ∈ S, ∃ q ∈ S, x = X.v p.2.1 - X.v q.2.1}
def difference_span_invariance_hypotheses : Prop := combined_property_def → rational_and_real_valuation_conditions → difference_span_invariance
def ax_schining_main : Prop := conclusion_holds fun X => ∃ v₀ Y B y, structure_morphism_data X Y v₀ ∧ fixed_point_extension_data Y B y
def decomposition_main_hypotheses : Prop := connected_periodicity_implies_pi_condition → pair_to_lie_eval → coboundary_representative_existence → coboundary_shift_existence → fixed_point_in_stable_submodule → zero_pos_def → difference_span_invariance → ax_schining_main
def stabilizer_quadratic_bound : Prop := conclusion_holds fun {_ g r _ _ _ _ _ S _} X => ∀ B, Stab X.π B → ∀ χ : is_product_function g r ℝ →ₗ[ℝ] ℝ,
  (∀ γ, ∀ x ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ B, χ (coord_is_special ℝ (X.π γ) * x) = χ x) →
    ∃ C : ℝ, ∀ p ∈ S, ∀ x ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ B, χ x ^ 2 ≤ C * trace_quadratic_form_good_uniformization_hypotheses (col_dual_map (X.pr p.2.1)) x x
def stabilizer_bound_hypotheses_good_uniformization_hypotheses_2 : Prop := galois_sum_bound → rational_and_real_valuation_conditions → equivariant_projection_existence → stabilizer_quadratic_bound
def bilinear_form_vanishing : Prop := conclusion_holds fun {_ g r _ _ _ _ _ S _} X => ∀ B y, fixed_point_extension_data X B y → ∀ (l : neighborhood_structure r ℝ →ₗ[ℝ] ℝ) (χ : is_product_function g r ℝ →ₗ[ℝ] ℝ),
  (∀ x ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ B, ∀ x' ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ B, l (make_tuple x x') = 0) → (∀ γ, l (map_to_real_x (X.c γ) + make_tuple (map_to_real_x (X.b γ)) y) = χ (map_to_real_x (X.b γ))) →
    (∀ x ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ B, χ x = 0) ∧ ∀ p ∈ S, ∀ q ∈ S, l (X.s₂ p.2.1 - X.s₂ q.2.1) = 0 ∧
      l (X.s₁ p.2.1 - X.s₁ q.2.1 + (2 : ℝ)⁻¹ • make_tuple (X.v p.2.1 - X.v q.2.1) y) = 0
def bilinear_vanishing_main_hypotheses : Prop := beta_representation_prop → galois_sum_bound → strip_domain_existence → matrix_entry_growth_bound → invariant_function_constancy_good_uniformization_hypotheses → imaginary_linear_growth_implies_negligible_real → combined_property_def → rational_and_real_valuation_conditions → stabilizer_quadratic_bound → bilinear_form_vanishing
def matrix_determinant_diophantine_approximation : Prop := conclusion_holds fun {_ _ _ _ _ _ _ _ S _} X => ∀ B y, fixed_point_extension_data X B y →
  ∀ 𝔫, minimal_lie_subalgebra_condition ((fun p => X.pr p.2.1) '' S) X.π.range 𝔫 →
    ∃ v₁ Y L, structure_morphism_data X Y v₁ ∧ orthogonal_idempotent_decomposition_spectral_decomposition_core Y 𝔫 B L ∧ ∀ γ, coord_is_special ℚ (X.π γ) * v₁ = v₁
def invariant_decomposition_hypotheses : Prop := connected_periodicity_implies_pi_condition → rational_and_real_valuation_conditions → pair_to_lie_eval → coboundary_shift_existence → bilinear_form_vanishing → matrix_determinant_diophantine_approximation
def cocycle_vanishing : Prop := ∀ (g r : ℕ) (Γ : Type) [Group Γ] (π : Γ →* multiplicative_submultiplicative g) (b : Γ → is_product_function g r ℚ) c B L, full_data_structure_good_uniformization_hypotheses π b c B L →
  ∀ (l : Γ → neighborhood_structure r ℚ →ₗ[ℚ] ℚ) (q : Γ → is_product_function g r ℚ →ₗ[ℚ] is_product_function g r ℚ →ₗ[ℚ] ℚ) (μ : Γ → is_product_function g r ℚ →ₗ[ℚ] ℚ) (m : Γ → ℚ),
    (∀ A, (fun γ => l γ A) ∈ coeff_existence_over_K π) → (∀ x y, (fun γ => q γ x y) ∈ coeff_existence_over_K π) → (∀ x, (fun γ => μ γ x) ∈ coeff_existence_over_K π) →
    m ∈ coeff_existence_over_K π → (∀ γ, l γ (c γ) + q γ (b γ) (b γ) + μ γ (b γ) + m γ = 0) →
    ∀ γ, (∀ A ∈ L, l γ A = 0) ∧ (∀ x ∈ B, q γ x x = 0 ∧ μ γ x = 0) ∧ m γ = 0
def cocycle_vanishing_hypotheses : Prop := complex_torus_lattice → submodule_shift_invariance_good_uniformization_hypotheses → cocycle_vanishing
def hypothesis_pairwise : Prop := ∀ (g r : ℕ) (Γ : Type) [Group Γ] (π : Γ →* multiplicative_submultiplicative g) (b : Γ → is_product_function g r ℚ) c B L, full_data_structure_good_uniformization_hypotheses π b c B L →
  ∀ a, anti_commutes_with_J a → derivation_element π ℚ a → ∀ x ∈ B, ∀ A ∈ L, ∃ (s : Finset Γ) (t : Γ → ℚ), ∀ Y : matrix_over (g + r) ℚ, is_block_upper_triangular Y →
    submodule_of_sub 0 a x A * Y - Y * submodule_of_sub 0 a x A =
      ∑ γ ∈ s, t γ • (six_zero_instance (coord_is_special ℚ (π γ)) (b γ) (c γ) * Y * (six_zero_instance (coord_is_special ℚ (π γ)) (b γ) (c γ))⁻¹ - Y)
def commutator_decomposition_hypotheses : Prop := seminorm_axioms → symplectic_embedding_axioms → complex_torus_lattice → cocycle_vanishing → hypothesis_pairwise

end theta_series_lie_algebra.good_uniformization_hypotheses
