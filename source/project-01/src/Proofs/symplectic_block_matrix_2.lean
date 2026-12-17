import Proofs.complexified_matrix_lie
import Proofs.quadratic_form_bounds_8

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra
open Matrix Complex matrix_quadratic_form_bounds Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

abbrev index_type_full_coefficient_valuation_bounds (g r : ℕ) (R : Type) := Matrix (fin_g_coproduct g) (Fin r) R
abbrev degree_bound_structure (r : ℕ) (R : Type) := Matrix (Fin r) (Fin r) R
def phi_preserves_sum_condition (g r : ℕ) : fin_g_coproduct g ⊕ (Fin r ⊕ Fin r) ≃ fin_g_coproduct (g + r) :=
  (Equiv.sumSumSumComm _ _ _ _).trans (finSumFinEquiv.sumCongr finSumFinEquiv)
section
variable {R : Type} [Field R]
def main_existence_theorem_homogeneous_approximation_4 (a : real_matrix g R) (v : index_type_full_coefficient_valuation_bounds g r R) (v' : Matrix (Fin r) (fin_g_coproduct g) R) (S c d : degree_bound_structure r R) : real_matrix (g + r) R :=
  reindex (phi_preserves_sum_condition g r) (phi_preserves_sum_condition g r) (fromBlocks a (fromCols 0 v) (fromRows v' 0) (fromBlocks c S 0 d))
def sum_elim_preserves_family (c : R) (a : real_matrix g R) (v : index_type_full_coefficient_valuation_bounds g r R) (S : degree_bound_structure r R) : real_matrix (g + r) R :=
  main_existence_theorem_homogeneous_approximation_4 a v (-(vᵀ * J (Fin g) R)) S (-c • 1) (c • 1)
def make_tuple (p q : index_type_full_coefficient_valuation_bounds g r R) : degree_bound_structure r R := qᵀ * J (Fin g) R * p - pᵀ * J (Fin g) R * q
def exp_image (γ : real_matrix g R) (b : index_type_full_coefficient_valuation_bounds g r R) (c : degree_bound_structure r R) : real_matrix (g + r) R :=
  main_existence_theorem_homogeneous_approximation_4 γ b (-(bᵀ * J (Fin g) R * γ)) (c - (2 : R)⁻¹ • (bᵀ * J (Fin g) R * b)) 1 1
def extend_scalars_submodule_theta_series_lie_algebra (K : Type) [Field K] {m n : Type} (U : Submodule ℚ (Matrix m n ℚ)) : Submodule K (Matrix m n K) :=
  Submodule.span K ((fun A => A.map (Rat.cast : ℚ → K)) '' (U : Set (Matrix m n ℚ)))
end
def frobenius_power_apply {m n : Type} (A : Matrix m n ℝ) : Matrix m n ℂ := A.map ofReal
def rational_to_real_matrix {m n : Type} (A : Matrix m n ℚ) : Matrix m n ℝ := A.map (Rat.cast : ℚ → ℝ)
def scaled_y0 (τ : valuation_ring_structure g) (v : index_type_full_coefficient_valuation_bounds g r ℝ) (s : valuation_ring_structure r) : valuation_ring_structure (g + r) :=
  reindex finSumFinEquiv finSumFinEquiv (fromBlocks τ (tau_matrix τ * frobenius_power_apply v) (tau_matrix τ * frobenius_power_apply v)ᵀ
    (s - (2 : ℂ)⁻¹ • ((frobenius_power_apply v.toRows₂)ᵀ * (tau_matrix τ * frobenius_power_apply v) + (tau_matrix τ * frobenius_power_apply v)ᵀ * frobenius_power_apply v.toRows₂)))
def off_diagonal_block (T : valuation_ring_structure (g + r)) : Matrix (Fin g) (Fin r) ℂ := T.submatrix (Fin.castAdd r) (Fin.natAdd g)
def second_projection_is_family (T : valuation_ring_structure (g + r)) : index_type_full_coefficient_valuation_bounds g r ℝ :=
  fromRows ((off_diagonal_block T).map re - (moment_matrix T).map re * (((moment_matrix T).map im)⁻¹ * (off_diagonal_block T).map im))
    (-(((moment_matrix T).map im)⁻¹ * (off_diagonal_block T).map im))
def d_tau_bound_inequality (T : valuation_ring_structure (g + r)) : valuation_ring_structure r := T.submatrix (Fin.natAdd g) (Fin.natAdd g) +
  (2 : ℂ)⁻¹ • ((frobenius_power_apply (second_projection_is_family T).toRows₂)ᵀ * off_diagonal_block T + (off_diagonal_block T)ᵀ * frobenius_power_apply (second_projection_is_family T).toRows₂)
def stabilizes_low_vectors (α : real_matrix (g + r) ℚ) : Prop := α ∈ symplecticGroup (Fin (g + r)) ℚ ∧ ∀ j, α *ᵥ low ℚ g j = low ℚ g j
def zeta_eval_pair (𝔩 : Lie (g + r)) : Lie g := LieSubalgebra.lieSpan ℚ _ {a | sum_elim_preserves_family 0 a (0 : index_type_full_coefficient_valuation_bounds g r ℚ) 0 ∈ 𝔩}
def poly_q_is (𝔩 : Lie (g + r)) : Submodule ℚ (index_type_full_coefficient_valuation_bounds g r ℚ) := Submodule.span ℚ {v | sum_elim_preserves_family 0 0 v 0 ∈ 𝔩}
def primrec2_double_plus_one (𝔩 : Lie (g + r)) : Sub r := Submodule.span ℚ {S | sum_elim_preserves_family 0 0 (0 : index_type_full_coefficient_valuation_bounds g r ℚ) S ∈ 𝔩}
def central_element (g r : ℕ) : real_matrix (g + r) ℚ := sum_elim_preserves_family 1 0 (0 : index_type_full_coefficient_valuation_bounds g r ℚ) 0
def mk (ε : Bool) (𝔥 : Lie g) (B : Submodule ℚ (index_type_full_coefficient_valuation_bounds g r ℚ)) (L : Sub r) : Lie (g + r) :=
  LieSubalgebra.lieSpan ℚ _ {A | ∃ c, (ε = false → c = 0) ∧ ∃ a ∈ 𝔥, ∃ v ∈ B, ∃ S ∈ L, A = sum_elim_preserves_family c a v S}
def derivation_on_polynomial_ring (𝔥 : Lie g) (B : Submodule ℚ (index_type_full_coefficient_valuation_bounds g r ℚ)) (L : Sub r) : Prop := anti_commuting_with_J 𝔥 ∧ (∀ S ∈ L, S.IsSymm) ∧
  (∀ a ∈ 𝔥, ∀ v ∈ B, a * v ∈ B) ∧ ∀ v ∈ B, ∀ v' ∈ B, make_tuple v v' ∈ L
def lie_tangent_space {G : ℕ} (𝔩 : Lie G) (T : valuation_ring_structure G) : Submodule ℂ (valuation_ring_structure G) :=
  Submodule.span ℂ ((fun A => tau_matrix T * toC A * extract_row_from_torus T) '' (𝔩 : Set (real_matrix G ℚ)))
def bounded_element_condition (c : ℝ) (T : valuation_ring_structure (g + r)) : Prop :=
  T ∈ extended_siegel_domain g r ∧ hermite_reduction_conditions c (moment_matrix T) ∧ (∀ i j, |second_projection_is_family T i j| ≤ 1) ∧ ∀ i j, |(d_tau_bound_inequality T i j).re| ≤ 1
def bounded_rational_submodule {m n : Type} (U : Submodule ℚ (Matrix m n ℚ)) (N : ℕ) : Prop :=
  U ≤ Submodule.span ℚ {A ∈ U | ∃ B : Matrix m n ℤ, (∀ i j, |B i j| ≤ N) ∧ B.map (Int.cast : ℤ → ℚ) = A}
structure analytic_chart_structure (𝔩 : Lie (g + r)) (T : valuation_ring_structure (g + r)) (D : Set (Fin (ex_mem_degree_sum 𝔩 T) → ℂ))
    (Φ : (Fin (ex_mem_degree_sum 𝔩 T) → ℂ) → valuation_ring_structure (g + r)) (Ξ : Fin (ex_mem_degree_sum 𝔩 T) → valuation_ring_structure (g + r)) : Prop where
  op : IsOpen D ∧ Convex ℝ D ∧ 0 ∈ D ∧ Φ 0 = T ∧ Φ '' D = shifted_set 𝔩 T
  and_of_pred : ∀ i j, AnalyticOnNhd ℂ (fun w => Φ w i j) D
  ind : LinearIndependent ℂ Ξ
  rat : ∀ w ∈ D, ∃ k : valuation_ring_structure (g + r), k.det ≠ 0 ∧ extract_row_from_torus (Φ w) * k = main_result_6_2 T * fromRows 1 (∑ i, w i • Ξ i)
  tan : ∀ w ∈ D, Function.Injective (fderiv ℂ (fun w i j => Φ w i j) w) ∧
    ∀ Δ : valuation_ring_structure (g + r), Δ ∈ lie_tangent_space 𝔩 (Φ w) ↔ ∃ y, Δ = Matrix.of (fderiv ℂ (fun w i j => Φ w i j) w y)
  sub : ∀ 𝔨, compatible_tau_lie 𝔨 T → ∃ U : Submodule ℂ (Fin (ex_mem_degree_sum 𝔩 T) → ℂ), Module.finrank ℂ U = ex_mem_degree_sum (𝔩 ⊓ 𝔨) T ∧
    (∀ w ∈ D, Φ w ∈ shifted_set 𝔨 T ↔ w ∈ U) ∧ ∀ y, Matrix.of (fderiv ℂ (fun w i j => Φ w i j) 0 y) ∈ lie_tangent_space 𝔨 T ↔ y ∈ U
def block_matrix_reindex_holds {g₁ r₁ : ℕ} {R : Type} [Zero R] (A : real_matrix (g₁ + r₁) R) (B : real_matrix (g + r) R) : real_matrix ((g₁ + g) + (r₁ + r)) R :=
  let e := (Equiv.sumSumSumComm _ _ _ _).trans ((fin_sum_reindex_equiv g₁ r₁ g r).sumCongr (fin_sum_reindex_equiv g₁ r₁ g r))
  reindex e e (fromBlocks A 0 0 B)
def pull {r' : ℕ} (D : Matrix (Fin r) (Fin r') ℚ) (T : valuation_ring_structure (g + r)) : valuation_ring_structure (g + r') :=
  scaled_y0 (moment_matrix T) (second_projection_is_family T * rational_to_real_matrix D) ((frobenius_power_apply (rational_to_real_matrix D))ᵀ * d_tau_bound_inequality T * frobenius_power_apply (rational_to_real_matrix D))
def prime_subgroup {r' : ℕ} (D : Matrix (Fin r) (Fin r') ℚ) (𝔩 : Lie (g + r)) : Lie (g + r') :=
  LieSubalgebra.lieSpan ℚ _ {A | ∃ c a v S, sum_elim_preserves_family c a v S ∈ 𝔩 ∧ A = sum_elim_preserves_family c a (v * D) (Dᵀ * S * D)}

def seminorm_axioms : Prop := ∀ g r, (∀ (R : Type) [Field R] (c c' t : R) (a a' : real_matrix g R) (v v' : index_type_full_coefficient_valuation_bounds g r R) (S S' : degree_bound_structure r R),
    sum_elim_preserves_family c a v S + t • sum_elim_preserves_family c' a' v' S' = sum_elim_preserves_family (c + t * c') (a + t • a') (v + t • v') (S + t • S') ∧
    (sum_elim_preserves_family c a v S = sum_elim_preserves_family c' a' v' S' ↔ (r = 0 ∨ c = c') ∧ a = a' ∧ v = v' ∧ S = S') ∧ submatrix_top_left_sum_type (sum_elim_preserves_family c a v S) = a ∧
    (make_tuple v v').IsSymm ∧ (subring_second_projection_condition a → subring_second_projection_condition a' → sum_elim_preserves_family c a v S * sum_elim_preserves_family c' a' v' S' - sum_elim_preserves_family c' a' v' S' * sum_elim_preserves_family c a v S =
      sum_elim_preserves_family 0 (a * a' - a' * a) (a * v' - a' * v + c' • v - c • v') (make_tuple v v' + (2 * c') • S - (2 * c) • S'))) ∧
  (∀ (R : Type) [Field R] (A : real_matrix (g + r) R) (c : R), (subring_second_projection_condition A ∧ ∀ j, A *ᵥ low R g j = -c • low R g j) ↔
    ∃ a v S, subring_second_projection_condition a ∧ S.IsSymm ∧ A = sum_elim_preserves_family c a v S) ∧
  (∀ 𝔲 : Sub r, ∀ A, A ∈ unit_is_type_fn g 𝔲 ↔ ∃ S ∈ 𝔲, A = sum_elim_preserves_family 0 0 0 S) ∧
  ∀ ε 𝔥 (B : Submodule ℚ (index_type_full_coefficient_valuation_bounds g r ℚ)) L, derivation_on_polynomial_ring 𝔥 B L → (∀ A, A ∈ mk ε 𝔥 B L ↔
    ∃ c, (ε = false → c = 0) ∧ ∃ a ∈ 𝔥, ∃ v ∈ B, ∃ S ∈ L, A = sum_elim_preserves_family c a v S) ∧
    zeta_eval_pair (mk ε 𝔥 B L) = 𝔥 ∧ poly_q_is (mk ε 𝔥 B L) = B ∧ primrec2_double_plus_one (mk ε 𝔥 B L) = L
def symplectic_embedding_axioms : Prop := ∀ g r, (∀ (R : Type) [Field R] [CharZero R],
    (∀ α : real_matrix (g + r) R, (α ∈ symplecticGroup (Fin (g + r)) R ∧ ∀ j, α *ᵥ low R g j = low R g j) ↔
      ∃ γ ∈ symplecticGroup (Fin g) R, ∃ b c, c.IsSymm ∧ α = exp_image γ b c) ∧ exp_image 1 (0 : index_type_full_coefficient_valuation_bounds g r R) 0 = 1 ∧
    ∀ γ ∈ symplecticGroup (Fin g) R, ∀ (b : index_type_full_coefficient_valuation_bounds g r R) c, submatrix_top_left_sum_type (exp_image γ b c) = γ ∧
      (∀ γ' b' c', exp_image γ b c * exp_image γ' b' c' = exp_image (γ * γ') (b + γ * b') (c + c' + (2 : R)⁻¹ • make_tuple b (γ * b'))) ∧
      ∀ t a v S, subring_second_projection_condition a → exp_image γ b c * sum_elim_preserves_family t a v S = sum_elim_preserves_family t (γ * a * γ⁻¹) (γ * v - γ * a * γ⁻¹ * b + t • b)
        (S + make_tuple b (γ * v) - (2 : R)⁻¹ • make_tuple b (γ * a * γ⁻¹ * b) + (2 * t) • c) * exp_image γ b c) ∧
  (∃ P : Subgroup (multiplicative_submultiplicative (g + r)), ∀ γ, γ ∈ P ↔ fixes_low_vectors γ) ∧
  (∀ γ : multiplicative_submultiplicative (g + r), fixes_low_vectors γ → stabilizes_low_vectors (int_to_rat_matrix γ.1) ∧ ∃ (γ₀ : multiplicative_submultiplicative g) (b : index_type_full_coefficient_valuation_bounds g r ℤ) (c : degree_bound_structure r ℤ), γ₀.1 = submatrix_top_left_sum_type γ.1 ∧
    int_to_rat_matrix γ.1 = exp_image (int_to_rat_matrix γ₀.1) (b.map Int.cast) ((2 : ℚ)⁻¹ • c.map Int.cast)) ∧
  ∀ (γ₀ : multiplicative_submultiplicative g) (b : index_type_full_coefficient_valuation_bounds g r ℤ) (x : degree_bound_structure r ℝ), x.IsSymm → ∃ γ : multiplicative_submultiplicative (g + r), fixes_low_vectors γ ∧ ∃ c : degree_bound_structure r ℚ,
    int_to_rat_matrix γ.1 = exp_image (int_to_rat_matrix γ₀.1) (b.map Int.cast) c ∧ ∀ i j, |x i j + c i j| ≤ 1 / 2
def orbit_decomposition_axioms : Prop := ∀ g r, (∀ T ∈ extended_siegel_domain g r, scaled_y0 (moment_matrix T) (second_projection_is_family T) (d_tau_bound_inequality T) = T ∧ (d_tau_bound_inequality T).IsSymm ∧
    (T ∈ symm_implies (g + r) ↔ ((d_tau_bound_inequality T).map im).PosDef) ∧ ∀ S, T + corner_pair g S = scaled_y0 (moment_matrix T) (second_projection_is_family T) (d_tau_bound_inequality T + S)) ∧
  (∀ τ ∈ symm_implies g, ∀ (v : index_type_full_coefficient_valuation_bounds g r ℝ) s, s.IsSymm → scaled_y0 τ v s ∈ extended_siegel_domain g r ∧ moment_matrix (scaled_y0 τ v s) = τ ∧ second_projection_is_family (scaled_y0 τ v s) = v ∧
    d_tau_bound_inequality (scaled_y0 τ v s) = s ∧ ∀ γ ∈ symplecticGroup (Fin g) ℚ, ∀ b c, c.IsSymm → mobius_transform_matrix_quadratic_form_bounds (exp_image γ b c) (scaled_y0 τ v s) =
      scaled_y0 (mobius_transform_matrix_quadratic_form_bounds γ τ) (toR γ * v + rational_to_real_matrix b) (s + frobenius_power_apply (rational_to_real_matrix c + (2 : ℝ)⁻¹ • make_tuple (rational_to_real_matrix b) (toR γ * v)))) ∧
  (∀ γ : multiplicative_submultiplicative (g + r), fixes_low_vectors γ → ∀ T, (den γ.1 T).det = (den (submatrix_top_left_sum_type γ.1) (moment_matrix T)).det) ∧
  ContinuousOn second_projection_is_family (extended_siegel_domain g r) ∧ ContinuousOn d_tau_bound_inequality (extended_siegel_domain g r) ∧
  (Continuous fun p : valuation_ring_structure g × index_type_full_coefficient_valuation_bounds g r ℝ × valuation_ring_structure r => scaled_y0 p.1 p.2.1 p.2.2) ∧
  ∀ c, (∀ τ ∈ symm_implies g, ∃ γ : multiplicative_submultiplicative g, hermite_reduction_conditions c (H_det_one γ.1 τ)) → ∀ T ∈ extended_siegel_domain g r, ∃ γ, fixes_low_vectors γ ∧ bounded_element_condition c (H_det_one γ.1 T)
def complex_conjugation_axioms : Prop := ∀ g r, ∀ T ∈ extended_siegel_domain g r, (main_result_6_2 T).det ≠ 0 ∧ (∀ A, almost_complex_structure_condition T A ↔ A = subring_of_pairs T) ∧
  subring_of_pairs T = sum_elim_preserves_family I (frobenius_power_apply (cast_to_complex (moment_matrix T))) (I • frobenius_power_apply (second_projection_is_family T) - frobenius_power_apply (cast_to_complex (moment_matrix T) * second_projection_is_family T))
    ((2 * I) • d_tau_bound_inequality T - (2 : ℂ)⁻¹ • frobenius_power_apply (make_tuple (second_projection_is_family T) (cast_to_complex (moment_matrix T) * second_projection_is_family T))) ∧
  ∀ α, stabilizes_low_vectors α → mobius_transform_matrix_quadratic_form_bounds α T ∈ extended_siegel_domain g r ∧ subring_of_pairs (mobius_transform_matrix_quadratic_form_bounds α T) = toC α * subring_of_pairs T * (toC α)⁻¹ ∧
    ∀ β, stabilizes_low_vectors β → mobius_transform_matrix_quadratic_form_bounds (β * α) T = mobius_transform_matrix_quadratic_form_bounds β (mobius_transform_matrix_quadratic_form_bounds α T)
def orbit_stabilizer_axioms : Prop := ∀ g r, (∀ 𝒮 : Set (Lie (g + r)), cons_bit (sInf 𝒮) = ⨅ 𝔥 ∈ 𝒮, cons_bit 𝔥) ∧
  (∃ 𝔭 : Lie (g + r), (∀ A, A ∈ 𝔭 ↔ is_block_upper_triangular A) ∧ ∀ T ∈ extended_siegel_domain g r, good_sequence_properties 𝔭 T ∧ shifted_set 𝔭 T = extended_siegel_domain g r ∧
    ex_mem_degree_sum 𝔭 T = (g + r) * (g + r + 1) / 2) ∧
  ∀ T ∈ extended_siegel_domain g r, good_sequence_properties (minimal_sub_object T) T ∧ (∀ 𝔥, subring_of_pairs T ∈ cons_bit 𝔥 → minimal_sub_object T ≤ 𝔥) ∧ (∀ 𝔥, good_sequence_properties 𝔥 T → compatible_tau_lie 𝔥 T ∧ shifted_set 𝔥 T = lie_algebra_compatible_domain 𝔥) ∧
    (∀ 𝔩 : Lie (g + r), (∀ A ∈ 𝔩, is_block_upper_triangular A) → (compatible_tau_lie 𝔩 T ↔ minimal_sub_object T ≤ 𝔩.normalizer)) ∧
    (∀ 𝔥, T ∈ lie_algebra_compatible_domain 𝔥 → ∃ witness_lie, good_sequence_properties witness_lie T ∧ lie_algebra_compatible_domain witness_lie = lie_algebra_compatible_domain 𝔥) ∧
    ∀ 𝔲 : Sub r, (∀ S ∈ 𝔲, S.IsSymm) → good_sequence_properties (combined_lie_algebra 𝔲 T) T ∧ compatible_tau_lie (unit_is_type_fn g 𝔲) T ∧ ex_mem_degree_sum (unit_is_type_fn g 𝔲) T = Module.finrank ℚ 𝔲 ∧
      shifted_set (unit_is_type_fn g 𝔲) T = {T' | ∃ S ∈ extend_scalars_submodule_theta_series_lie_algebra ℂ 𝔲, T' = T + corner_pair g S}
def symplectic_action_axioms_theta_series_lie_algebra : Prop := ∀ g r (α : real_matrix (g + r) ℚ), stabilizes_low_vectors α → stabilizes_low_vectors α⁻¹ ∧ (∀ 𝔲 : Sub r, galois_descent_data_galois_descent_framework α (unit_is_type_fn g 𝔲) (unit_is_type_fn g 𝔲)) ∧
  (∀ 𝔲, ∀ T ∈ extended_siegel_domain g r, galois_descent_data_galois_descent_framework α (combined_lie_algebra 𝔲 T) (combined_lie_algebra 𝔲 (mobius_transform_matrix_quadratic_form_bounds α T))) ∧ ∀ 𝔩 coset_elem, galois_descent_data_galois_descent_framework α 𝔩 coset_elem →
    (∀ γ : multiplicative_submultiplicative (g + r), α = int_to_rat_matrix γ.1 → ∀ N, poly_bound_inductive 𝔩 N → poly_bound_inductive coset_elem N) ∧ (∀ A, A ∈ index_type_constructor 𝔩 → (∀ B ∈ 𝔩, is_block_upper_triangular B) → α * A * α⁻¹ ∈ index_type_constructor coset_elem) ∧
    ∀ T ∈ extended_siegel_domain g r, (compatible_tau_lie 𝔩 T → compatible_tau_lie coset_elem (mobius_transform_matrix_quadratic_form_bounds α T)) ∧ (good_sequence_properties 𝔩 T → good_sequence_properties coset_elem (mobius_transform_matrix_quadratic_form_bounds α T)) ∧
      mobius_transform_matrix_quadratic_form_bounds α '' shifted_set 𝔩 T = shifted_set coset_elem (mobius_transform_matrix_quadratic_form_bounds α T) ∧ ex_mem_degree_sum coset_elem (mobius_transform_matrix_quadratic_form_bounds α T) = ex_mem_degree_sum 𝔩 T
def stabilizer_classification_axioms : Prop := ∀ g r, ∀ T ∈ extended_siegel_domain g r, (∃ v₀ s₀, s₀.IsSymm ∧ central_element g r ∈ minimal_sub_object (mobius_transform_matrix_quadratic_form_bounds (exp_image 1 v₀ s₀) T)) ∧
  (∀ 𝔥 B L, derivation_on_polynomial_ring 𝔥 B L → (good_sequence_properties (mk true 𝔥 B L) T ↔ matrix_quadratic_form_bounds.good_sequence_properties 𝔥 (moment_matrix T) ∧ second_projection_is_family T ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ B ∧ d_tau_bound_inequality T ∈ extend_scalars_submodule_theta_series_lie_algebra ℂ L) ∧
    (compatible_tau_lie (mk false 𝔥 B L) T ↔ matrix_quadratic_form_bounds.compatible_tau_lie 𝔥 (moment_matrix T) ∧ (∀ b ∈ B, cast_to_complex (moment_matrix T) * rational_to_real_matrix b ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ B ∧ make_tuple (second_projection_is_family T) (rational_to_real_matrix b) ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ L) ∧
      ∀ a ∈ 𝔥, toR a * second_projection_is_family T ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ B)) ∧
  (∀ 𝔩 : Lie (g + r), (∀ A ∈ 𝔩, is_block_upper_triangular A) → central_element g r ∈ 𝔩.normalizer → derivation_on_polynomial_ring (zeta_eval_pair 𝔩) (poly_q_is 𝔩) (primrec2_double_plus_one 𝔩) ∧
    mk false (zeta_eval_pair 𝔩) (poly_q_is 𝔩) (primrec2_double_plus_one 𝔩) ≤ 𝔩 ∧ (central_element g r ∈ 𝔩 → 𝔩 = mk true (zeta_eval_pair 𝔩) (poly_q_is 𝔩) (primrec2_double_plus_one 𝔩)) ∧
    (compatible_tau_lie 𝔩 T → compatible_tau_lie (mk false (zeta_eval_pair 𝔩) (poly_q_is 𝔩) (primrec2_double_plus_one 𝔩)) T ∧
      shifted_set 𝔩 T = {T' ∈ extended_siegel_domain g r | moment_matrix T' ∈ matrix_quadratic_form_bounds.shifted_set (zeta_eval_pair 𝔩) (moment_matrix T) ∧ second_projection_is_family T' - second_projection_is_family T ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ (poly_q_is 𝔩) ∧
        d_tau_bound_inequality T' - d_tau_bound_inequality T ∈ extend_scalars_submodule_theta_series_lie_algebra ℂ (primrec2_double_plus_one 𝔩)} ∧
      2 * ex_mem_degree_sum 𝔩 T = 2 * matrix_quadratic_form_bounds.ex_mem_degree_sum (zeta_eval_pair 𝔩) (moment_matrix T) + Module.finrank ℚ (poly_q_is 𝔩) + 2 * Module.finrank ℚ (primrec2_double_plus_one 𝔩))) ∧
  (central_element g r ∈ minimal_sub_object T → zeta_eval_pair (minimal_sub_object T) = matrix_quadratic_form_bounds.minimal_sub_object (moment_matrix T))
def chart_existence_theta_series_lie_algebra : Prop := ∀ g r (𝔩 : Lie (g + r)) T, compatible_tau_lie 𝔩 T → ∃ D Φ Ξ, analytic_chart_structure 𝔩 T D Φ Ξ
def orbit_topology_axioms : Prop := ∀ g r (𝔩 : Lie (g + r)) T, compatible_tau_lie 𝔩 T → T ∈ shifted_set 𝔩 T ∧
  (∀ T' ∈ shifted_set 𝔩 T, compatible_tau_lie 𝔩 T' ∧ shifted_set 𝔩 T' = shifted_set 𝔩 T ∧ ex_mem_degree_sum 𝔩 T' = ex_mem_degree_sum 𝔩 T) ∧
  (∀ T' ∈ extended_siegel_domain g r, T' ∈ closure (shifted_set 𝔩 T) → T' ∈ shifted_set 𝔩 T) ∧
  (∀ 𝔨, compatible_tau_lie 𝔨 T → compatible_tau_lie (𝔩 ⊓ 𝔨) T ∧ shifted_set (𝔩 ⊓ 𝔨) T = shifted_set 𝔩 T ∩ shifted_set 𝔨 T ∧ lie_tangent_space (𝔩 ⊓ 𝔨) T = lie_tangent_space 𝔩 T ⊓ lie_tangent_space 𝔨 T ∧
    (shifted_set 𝔩 T ⊆ shifted_set 𝔨 T ↔ ex_mem_degree_sum 𝔩 T ≤ ex_mem_degree_sum (𝔩 ⊓ 𝔨) T) ∧ (𝔨 ≤ 𝔩.normalizer → compatible_tau_lie (𝔩 ⊔ 𝔨) T ∧
      ex_mem_degree_sum (𝔩 ⊔ 𝔨) T + ex_mem_degree_sum (𝔩 ⊓ 𝔨) T = ex_mem_degree_sum 𝔩 T + ex_mem_degree_sum 𝔨 T)) ∧
  (∀ S : degree_bound_structure r ℚ, corner_pair g (frobenius_power_apply (rational_to_real_matrix S)) ∈ lie_tangent_space 𝔩 T → sum_elim_preserves_family 0 0 0 S ∈ 𝔩)
def analytic_range_containment : Prop := ∀ g r (κ : Type) [Fintype κ] (D : Set (κ → ℂ)) (β : (κ → ℂ) → valuation_ring_structure (g + r))
  (𝒳 : Set (Set (valuation_ring_structure (g + r)))), IsOpen D → IsConnected D → (∀ i j, AnalyticOnNhd ℂ (fun w => β w i j) D) →
    𝒳.Countable → (∀ X ∈ 𝒳, ∃ 𝔩 T, compatible_tau_lie 𝔩 T ∧ X = shifted_set 𝔩 T) → β '' D ⊆ extended_siegel_domain g r →
    (∃ w ∈ D, ∀ᶠ w' in 𝓝 w, β w' ∈ ⋃₀ 𝒳) → ∃ X ∈ 𝒳, β '' D ⊆ X
def pair_product_compatibility_axioms : Prop := ∀ g₁ r₁ g r, (∀ (s : valuation_ring_structure (g₁ + r₁)) (T : valuation_ring_structure (g + r)),
    (product_D_functional s T ∈ extended_siegel_domain _ _ ↔ s ∈ extended_siegel_domain g₁ r₁ ∧ T ∈ extended_siegel_domain g r) ∧ (∀ c, bounded_element_condition c s → bounded_element_condition c T → bounded_element_condition c (product_D_functional s T)) ∧
    (product_D_functional s T ∈ extended_siegel_domain _ _ → subring_of_pairs (product_D_functional s T) = block_matrix_reindex_holds (subring_of_pairs s) (subring_of_pairs T))) ∧
  (∀ (γ₁ : multiplicative_submultiplicative (g₁ + r₁)) (γ : multiplicative_submultiplicative (g + r)), fixes_low_vectors γ₁ → fixes_low_vectors γ → ∃ δ, fixes_low_vectors δ ∧ δ.1 = block_matrix_reindex_holds γ₁.1 γ.1 ∧
    ∀ s ∈ extended_siegel_domain g₁ r₁, ∀ T ∈ extended_siegel_domain g r, H_det_one δ.1 (product_D_functional s T) = product_D_functional (H_det_one γ₁.1 s) (H_det_one γ.1 T)) ∧
  (∀ 𝔥 (s : valuation_ring_structure (g₁ + r₁)) (T : valuation_ring_structure (g + r)), good_sequence_properties 𝔥 (product_D_functional s T) → ∃ 𝔨, compatible_tau_lie 𝔨 T ∧
    shifted_set 𝔨 T = {T' | good_sequence_properties 𝔥 (product_D_functional s T')} ∧ ∀ Δ, Δ ∈ lie_tangent_space 𝔨 T ↔ product_D_functional 0 Δ ∈ lie_tangent_space 𝔥 (product_D_functional s T)) ∧
  ∀ 𝔮 𝔟 h_lie_subalgebra : Lie (g + r), (∀ A ∈ 𝔮, is_block_upper_triangular A) → 𝔟 ≤ 𝔮 → 𝔮 ≤ 𝔟.normalizer → h_lie_subalgebra ≤ 𝔮 → ∃ 𝔥 : Lie ((g + g) + (r + r)),
    ∀ X, good_sequence_properties 𝔥 X ↔ ∃ T T', X = product_D_functional T T' ∧ good_sequence_properties 𝔮 T ∧ good_sequence_properties h_lie_subalgebra T' ∧ T' ∈ shifted_set 𝔟 T
def rational_pullback_bounds_axioms : Prop := ∀ g r r' (D : Matrix (Fin r) (Fin r') ℚ), (∀ T ∈ extended_siegel_domain g r, pull D T ∈ extended_siegel_domain g r' ∧
    minimal_sub_object (pull D T) = prime_subgroup D (minimal_sub_object T) ∧ off_diagonal_block (pull D T) = off_diagonal_block T * frobenius_power_apply (rational_to_real_matrix D) ∧
    (pull D T).submatrix (Fin.natAdd g) (Fin.natAdd g) =
      (frobenius_power_apply (rational_to_real_matrix D))ᵀ * T.submatrix (Fin.natAdd g) (Fin.natAdd g) * frobenius_power_apply (rational_to_real_matrix D) ∧
    ∀ 𝔩, compatible_tau_lie 𝔩 T → compatible_tau_lie (prime_subgroup D 𝔩) (pull D T) ∧ pull D '' shifted_set 𝔩 T = shifted_set (prime_subgroup D 𝔩) (pull D T) ∧
      ∀ 𝔢 : Sub r, unit_is_type_fn g 𝔢 ≤ 𝔩 → (∀ S ∈ 𝔢, Dᵀ * S * D = 0) →
        ex_mem_degree_sum (prime_subgroup D 𝔩) (pull D T) + Module.finrank ℚ 𝔢 ≤ ex_mem_degree_sum 𝔩 T) ∧
  ∀ 𝔩 : Lie (g + r), (∀ A ∈ 𝔩, is_block_upper_triangular A) → ∀ A, A ∈ prime_subgroup D 𝔩 ↔ ∃ c a v S, sum_elim_preserves_family c a v S ∈ 𝔩 ∧ A = sum_elim_preserves_family c a (v * D) (Dᵀ * S * D)

def bounded_integer_linear_systems : Prop := ∀ (κ : Type) [Fintype κ], ∃ e : ℕ, ∀ (ι : Type) (N : ℕ) (A : ι → κ → ℤ) (b : ι → ℤ),
  (∀ i, |b i| ≤ N ∧ ∀ k, |A i k| ≤ N) →
  (∀ x : κ → ℚ, (∀ i, ∑ k, (A i k : ℚ) * x k = 0) → x ∈ Submodule.span ℚ
    {y | ∃ z : κ → ℤ, (∀ k, |z k| ≤ (N + 2) ^ e) ∧ (∀ i, ∑ k, A i k * z k = 0) ∧ y = fun k => (z k : ℚ)}) ∧
  ((∃ x : κ → ℝ, ∀ i, ∑ k, (A i k : ℝ) * x k = b i) → ∃ (q : ℕ) (z : κ → ℤ), 0 < q ∧ q ≤ (N + 2) ^ e ∧
    (∀ k, |z k| ≤ (N + 2) ^ e) ∧ ∀ i, ∑ k, A i k * z k = q * b i)
def bounded_lie_approximation : Prop := ∀ g r (c : ℝ), 0 < c → ∃ e : ℕ, ∀ (𝔩 : Lie (g + r)) T N, bounded_element_condition c T → compatible_tau_lie 𝔩 T → poly_bound_inductive 𝔩 N →
  ∃ (q : ℕ) (v₀ : index_type_full_coefficient_valuation_bounds g r ℤ) (s₀ : degree_bound_structure r ℤ) (coset_elem : Lie (g + r)), 0 < q ∧ q ≤ (N + 2) ^ e ∧ s₀.IsSymm ∧
    (∀ i j, |v₀ i j| ≤ (N + 2) ^ e) ∧ (∀ i j, |s₀ i j| ≤ (N + 2) ^ e) ∧
    galois_descent_data_galois_descent_framework (exp_image 1 ((q : ℚ)⁻¹ • v₀.map Int.cast) ((q : ℚ)⁻¹ • s₀.map Int.cast)) coset_elem 𝔩 ∧ central_element g r ∈ coset_elem.normalizer ∧
    (good_sequence_properties 𝔩 T → central_element g r ∈ coset_elem) ∧ bounded_rational_submodule (zeta_eval_pair coset_elem).toSubmodule ((N + 2) ^ e) ∧ bounded_rational_submodule (poly_q_is coset_elem) ((N + 2) ^ e) ∧
    bounded_rational_submodule (primrec2_double_plus_one coset_elem) ((N + 2) ^ e)
def approximate_eigen_valuation : Prop := ∀ g r, (∀ 𝔩 : Lie (g + r), ∃ N, poly_bound_inductive 𝔩 N) ∧
  (∀ (c : ℝ) N, 0 < c → ∃ 𝒩 : Set (Lie (g + r)), 𝒩.Finite ∧ ∀ 𝔩 T, bounded_element_condition c T → poly_bound_inductive 𝔩 N →
    (good_sequence_properties 𝔩 T → 𝔩 ∈ 𝒩) ∧ (compatible_tau_lie 𝔩 T → ∃ coset_elem ∈ 𝒩, coset_elem ≤ 𝔩 ∧ compatible_tau_lie coset_elem T ∧ shifted_set coset_elem T = shifted_set 𝔩 T ∧ ∀ 𝔲, unit_is_type_fn g 𝔲 ≤ 𝔩 → unit_is_type_fn g 𝔲 ≤ coset_elem)) ∧
  ∀ (Γ : Subgroup (multiplicative_submultiplicative (g + r))) 𝔥 T, (∀ γ ∈ Γ, fixes_low_vectors γ) → good_sequence_properties 𝔥 T →
    ∀ T' ∈ extended_siegel_domain g r, T' ∈ closure (orbit_action Γ (shifted_set 𝔥 T)) → T' ∈ orbit_action Γ (shifted_set 𝔥 T)
def spec_condition_a : Prop := ∀ g (𝔫 : Lie g), ∃ t ∈ 𝔫, ∀ τ, matrix_quadratic_form_bounds.compatible_tau_lie 𝔫 τ → ∃ τ' ∈ matrix_quadratic_form_bounds.shifted_set 𝔫 τ, cast_to_complex τ' * toR t = toR t * cast_to_complex τ' ∧
  ∀ A ∈ 𝔫, A * t = t * A → cast_to_complex τ' * toR A = toR A * cast_to_complex τ'
def rank_exchange_identity : Prop := ∀ g r (𝔮 𝔟 h_lie_subalgebra : Lie (g + r)) (𝔲 theta_series_sub : Sub r) a a', lie_algebra_extension_property 𝔮 𝔟 h_lie_subalgebra theta_series_sub → unit_is_type_fn g 𝔲 ≤ 𝔟 → good_sequence_properties 𝔮 a →
  a' ∈ shifted_set 𝔟 a → good_sequence_properties h_lie_subalgebra a' →
    ex_mem_degree_sum (combined_lie_algebra theta_series_sub a') a' + ex_mem_degree_sum (𝔟 ⊓ combined_lie_algebra 𝔲 a) a = ex_mem_degree_sum (combined_lie_algebra 𝔲 a) a + Module.finrank ℚ theta_series_sub ∧
    ex_mem_degree_sum h_lie_subalgebra a' + ex_mem_degree_sum 𝔟 a = ex_mem_degree_sum 𝔮 a + Module.finrank ℚ theta_series_sub ∧ shifted_set 𝔟 a ∩ shifted_set h_lie_subalgebra a' = shifted_set (unit_is_type_fn g theta_series_sub) a'
end theta_series_lie_algebra
