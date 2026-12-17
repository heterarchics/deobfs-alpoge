import Proofs.frame_approximation_bounds
import Proofs.schmidt_frame_properties

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.main_arithmetic_geometry_results.pairing_pattern_structure

open Module reduced_basis_valuation binary_tree ultraproduct_transfer_framework matrix_step_function_data_structure

variable {k k' K K' : Type} [Field k] [Field K] [Algebra k K] [Field k'] [Field K'] [Algebra k' K'] {g s M r : ℕ}

abbrev eventually_in_submodule (r M : ℕ) : Type := (Fin r → Fin M) × Fin r

def submatrix_update_col_det (A A' : Matrix (Fin r) (Fin M) k) (x : eventually_in_submodule r M) (j : Fin M) : k :=
  ((A.submatrix id x.1).updateCol x.2 fun l => A' l j).det

def submatrix_adjugate_row (A : Matrix (Fin r) (Fin M) k) (x : eventually_in_submodule r M) : Fin r → k := (A.submatrix id x.1).adjugate x.2

def inverse_weighted_sup (v : k → ℝ) (A : Matrix (Fin r) (Fin M) k) (ω : Fin M → ℝ) (x : eventually_in_submodule r M) : ℝ := (⨆ j, v (submatrix_update_col_det A A x j) * ω j)⁻¹

abbrev derivation_on_polynomial_ring (g M : ℕ) : Type := eventually_in_submodule (dim g 7) M × eventually_in_submodule (dim g 7) M × eventually_in_submodule (dim g 17) M

variable (k g s M) in
structure matrix_system_data where
  b : Fin s → k
  ξ : Fin M → k
  V₁ : Matrix (Fin g) (Fin M) k
  V₂ : Matrix (Fin (dim g 2)) (Fin M) k
  (B B' : Matrix (Fin (dim g 7)) (Fin M) k)
  C : Matrix (Fin (dim g 17)) (Fin M) k

namespace matrix_system_data

variable (z : matrix_system_data k g s M) (v : k → ℝ)

def map (φ : k → k') : matrix_system_data k' g s M :=
  ⟨fun i => φ (z.b i), fun j => φ (z.ξ j), z.V₁.map φ, z.V₂.map φ, z.B.map φ, z.B'.map φ, z.C.map φ⟩

def row : Matrix (derivation_on_polynomial_ring g M) (Fin M) k := .of fun t j =>
  (submatrix_update_col_det z.B z.B t.1 j * submatrix_update_col_det z.B z.B' t.2.1 j - submatrix_update_col_det z.B z.B t.2.1 j * submatrix_update_col_det z.B z.B' t.1 j) * submatrix_update_col_det z.C z.C t.2.2 j

def log_base_ratio (t : derivation_on_polynomial_ring g M) : ℝ :=
  inverse_weighted_sup v z.B (wt v z.b z.ξ 7) t.1 * inverse_weighted_sup v z.B (wt v z.b z.ξ 7) t.2.1 * inverse_weighted_sup v z.C (wt v z.b z.ξ 17) t.2.2

def sigma_tendsto_at_top : ℝ := ⨆ a : Fin (dim g 32) → derivation_on_polynomial_ring g M, top_determinant_sup v (z.row.submatrix a id) (wt v z.b z.ξ 32) * ∏ i, z.log_base_ratio v (a i)

def top_index : ℝ := max 0 (-Real.log (z.sigma_tendsto_at_top v))

def neg_log_V1_weight : ℝ := -Real.log (top_determinant_sup v z.V₁ (wt v z.b z.ξ 1))

def neg_log_V2_weight : ℝ := -Real.log (top_determinant_sup v z.V₂ (wt v z.b z.ξ 2))

end matrix_system_data

variable (k K g s M) in
structure frame_data_structure_frame_volume_and_valuation_bounds where
  X : Frame k K
  b : Fin s → k
  Q : Fin M → valuation_subring_data_reduced_basis_valuation k K
  f₁ : Fin g → K
  f₂ : Fin (dim g 2) → K
  p : Fin (dim g 7) → K
  q : Fin (dim g 17) → K

namespace frame_data_structure_frame_volume_and_valuation_bounds

variable (D : frame_data_structure_frame_volume_and_valuation_bounds k K g s M)

def local_factor_poly : matrix_system_data k g s M := ⟨D.b, fun j => (D.Q j).val D.X.x, exponential_weight_set D.Q D.f₁, exponential_weight_set D.Q D.f₂, exponential_weight_set D.Q D.p,
  exponential_weight_set D.Q fun i => D.X.D (D.p i), exponential_weight_set D.Q D.q⟩

def push (X : Frame k' K') (φ : k → k') (Φ : K → K') (sp : valuation_subring_data_reduced_basis_valuation k K → valuation_subring_data_reduced_basis_valuation k' K') : frame_data_structure_frame_volume_and_valuation_bounds k' K' g s M :=
  ⟨X, fun i => φ (D.b i), fun j => sp (D.Q j), fun i => Φ (D.f₁ i), fun i => Φ (D.f₂ i), fun i => Φ (D.p i),
    fun i => Φ (D.q i)⟩

structure frame_data_conditions (N : ℕ) : Prop where
  two : 2 ≤ g
  genus_2 : genus_2 k K = g
  branch : tower_solution D.X D.b
  clamped_quantized_step : Set.range D.Q = clamped_quantized_step D.X D.b N
  submodule_family_from_aux : approximation_conditions_one_point_action_gl_transform D.X s 32 N
  one : dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3 D.X 1 D.f₁
  quadratic_poly_def : dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3 D.X 2 D.f₂
  p : dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3 D.X 7 D.p
  q : dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3 D.X 17 D.q

def bracket_expression (a a' : Fin (dim g 7) → k) (c : Fin (dim g 17) → k) : K :=
  ((∑ i, a i • D.p i) * D.X.D (∑ i, a' i • D.p i) - (∑ i, a' i • D.p i) * D.X.D (∑ i, a i • D.p i)) * ∑ i, c i • D.q i

def gen (t : derivation_on_polynomial_ring g M) : K := D.bracket_expression (submatrix_adjugate_row D.local_factor_poly.B t.1) (submatrix_adjugate_row D.local_factor_poly.B t.2.1) (submatrix_adjugate_row D.local_factor_poly.C t.2.2)

end frame_data_structure_frame_volume_and_valuation_bounds

end bounded_height_framework.scheme_height_bounds.main_arithmetic_geometry_results.pairing_pattern_structure
