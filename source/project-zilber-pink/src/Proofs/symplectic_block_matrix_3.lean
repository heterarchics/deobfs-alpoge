import Proofs.complexified_matrix_lie
import Proofs.quadratic_form_bounds_7

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra
open Matrix Complex matrix_quadratic_form_bounds Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

abbrev is_product_function (g r : ℕ) (R : Type) := Matrix (fin_g_coproduct g) (Fin r) R
abbrev neighborhood_structure (r : ℕ) (R : Type) := Matrix (Fin r) (Fin r) R
def g_inverse_lipschitz (g r : ℕ) : fin_g_coproduct g ⊕ (Fin r ⊕ Fin r) ≃ fin_g_coproduct (g + r) :=
  (Equiv.sumSumSumComm _ _ _ _).trans (finSumFinEquiv.sumCongr finSumFinEquiv)
section
variable {R : Type} [Field R]
def fromBlocks_2 (a : matrix_over g R) (v : is_product_function g r R) (v' : Matrix (Fin r) (fin_g_coproduct g) R) (S c d : neighborhood_structure r R) : matrix_over (g + r) R :=
  reindex (g_inverse_lipschitz g r) (g_inverse_lipschitz g r) (fromBlocks a (fromCols 0 v) (fromRows v' 0) (fromBlocks c S 0 d))
def submodule_of_sub (c : R) (a : matrix_over g R) (v : is_product_function g r R) (S : neighborhood_structure r R) : matrix_over (g + r) R :=
  fromBlocks_2 a v (-(vᵀ * J (Fin g) R)) S (-c • 1) (c • 1)
def make_tuple (p q : is_product_function g r R) : neighborhood_structure r R := qᵀ * J (Fin g) R * p - pᵀ * J (Fin g) R * q
def six_zero_instance (γ : matrix_over g R) (b : is_product_function g r R) (c : neighborhood_structure r R) : matrix_over (g + r) R :=
  fromBlocks_2 γ b (-(bᵀ * J (Fin g) R * γ)) (c - (2 : R)⁻¹ • (bᵀ * J (Fin g) R * b)) 1 1
def extend_scalars_submodule_theta_series_lie_algebra (K : Type) [Field K] {m n : Type} (U : Submodule ℚ (Matrix m n ℚ)) : Submodule K (Matrix m n K) :=
  Submodule.span K ((fun A => A.map (Rat.cast : ℚ → K)) '' (U : Set (Matrix m n ℚ)))
end
def real_cast_bound_at_level {m n : Type} (A : Matrix m n ℝ) : Matrix m n ℂ := A.map ofReal
def map_to_real_x {m n : Type} (A : Matrix m n ℚ) : Matrix m n ℝ := A.map (Rat.cast : ℚ → ℝ)
def scaled_y0 (τ : triplet_structure g) (v : is_product_function g r ℝ) (s : triplet_structure r) : triplet_structure (g + r) :=
  reindex finSumFinEquiv finSumFinEquiv (fromBlocks τ (tau_matrix τ * real_cast_bound_at_level v) (tau_matrix τ * real_cast_bound_at_level v)ᵀ
    (s - (2 : ℂ)⁻¹ • ((real_cast_bound_at_level v.toRows₂)ᵀ * (tau_matrix τ * real_cast_bound_at_level v) + (tau_matrix τ * real_cast_bound_at_level v)ᵀ * real_cast_bound_at_level v.toRows₂)))
def twist_unit (T : triplet_structure (g + r)) : Matrix (Fin g) (Fin r) ℂ := T.submatrix (Fin.castAdd r) (Fin.natAdd g)
def abs_ev (T : triplet_structure (g + r)) : is_product_function g r ℝ :=
  fromRows ((twist_unit T).map re - (delta_i T).map re * (((delta_i T).map im)⁻¹ * (twist_unit T).map im))
    (-(((delta_i T).map im)⁻¹ * (twist_unit T).map im))
def at_5 (T : triplet_structure (g + r)) : triplet_structure r := T.submatrix (Fin.natAdd g) (Fin.natAdd g) +
  (2 : ℂ)⁻¹ • ((real_cast_bound_at_level (abs_ev T).toRows₂)ᵀ * twist_unit T + (twist_unit T)ᵀ * real_cast_bound_at_level (abs_ev T).toRows₂)
def stabilizes_low_vectors (α : matrix_over (g + r) ℚ) : Prop := α ∈ symplecticGroup (Fin (g + r)) ℚ ∧ ∀ j, α *ᵥ low ℚ g j = low ℚ g j
def zeta_eval_pair (𝔩 : Lie (g + r)) : Lie g := LieSubalgebra.lieSpan ℚ _ {a | submodule_of_sub 0 a (0 : is_product_function g r ℚ) 0 ∈ 𝔩}
def poly_q_is (𝔩 : Lie (g + r)) : Submodule ℚ (is_product_function g r ℚ) := Submodule.span ℚ {v | submodule_of_sub 0 0 v 0 ∈ 𝔩}
def p_ne_two_jet_integral_uniqueness (𝔩 : Lie (g + r)) : Sub r := Submodule.span ℚ {S | submodule_of_sub 0 0 (0 : is_product_function g r ℚ) S ∈ 𝔩}
def central_element (g r : ℕ) : matrix_over (g + r) ℚ := submodule_of_sub 1 0 (0 : is_product_function g r ℚ) 0
def mk (ε : Bool) (𝔥 : Lie g) (B : Submodule ℚ (is_product_function g r ℚ)) (L : Sub r) : Lie (g + r) :=
  LieSubalgebra.lieSpan ℚ _ {A | ∃ c, (ε = false → c = 0) ∧ ∃ a ∈ 𝔥, ∃ v ∈ B, ∃ S ∈ L, A = submodule_of_sub c a v S}
def principal_element_conditions (𝔥 : Lie g) (B : Submodule ℚ (is_product_function g r ℚ)) (L : Sub r) : Prop := anti_commuting_with_J 𝔥 ∧ (∀ S ∈ L, S.IsSymm) ∧
  (∀ a ∈ 𝔥, ∀ v ∈ B, a * v ∈ B) ∧ ∀ v ∈ B, ∀ v' ∈ B, make_tuple v v' ∈ L
def idempotent_trace_decomposition {G : ℕ} (𝔩 : Lie G) (T : triplet_structure G) : Submodule ℂ (triplet_structure G) :=
  Submodule.span ℂ ((fun A => tau_matrix T * toC A * extract_row_from_torus T) '' (𝔩 : Set (matrix_over G ℚ)))
def bounded_element_condition (c : ℝ) (T : triplet_structure (g + r)) : Prop :=
  T ∈ extended_siegel_domain g r ∧ hermite_reduction_conditions c (delta_i T) ∧ (∀ i j, |abs_ev T i j| ≤ 1) ∧ ∀ i j, |(at_5 T i j).re| ≤ 1
def bounded_rational_submodule {m n : Type} (U : Submodule ℚ (Matrix m n ℚ)) (N : ℕ) : Prop :=
  U ≤ Submodule.span ℚ {A ∈ U | ∃ B : Matrix m n ℤ, (∀ i j, |B i j| ≤ N) ∧ B.map (Int.cast : ℤ → ℚ) = A}
structure analytic_chart_structure (𝔩 : Lie (g + r)) (T : triplet_structure (g + r)) (D : Set (Fin (product_height 𝔩 T) → ℂ))
    (Φ : (Fin (product_height 𝔩 T) → ℂ) → triplet_structure (g + r)) (Ξ : Fin (product_height 𝔩 T) → triplet_structure (g + r)) : Prop where
  op : IsOpen D ∧ Convex ℝ D ∧ 0 ∈ D ∧ Φ 0 = T ∧ Φ '' D = shifted_set 𝔩 T
  analytic : ∀ i j, AnalyticOnNhd ℂ (fun w => Φ w i j) D
  ind : LinearIndependent ℂ Ξ
  rat : ∀ w ∈ D, ∃ k : triplet_structure (g + r), k.det ≠ 0 ∧ extract_row_from_torus (Φ w) * k = lifted_char_poly_eval T * fromRows 1 (∑ i, w i • Ξ i)
  tan : ∀ w ∈ D, Function.Injective (fderiv ℂ (fun w i j => Φ w i j) w) ∧
    ∀ Δ : triplet_structure (g + r), Δ ∈ idempotent_trace_decomposition 𝔩 (Φ w) ↔ ∃ y, Δ = Matrix.of (fderiv ℂ (fun w i j => Φ w i j) w y)
  sub : ∀ 𝔨, compatible_tau_lie 𝔨 T → ∃ U : Submodule ℂ (Fin (product_height 𝔩 T) → ℂ), Module.finrank ℂ U = product_height (𝔩 ⊓ 𝔨) T ∧
    (∀ w ∈ D, Φ w ∈ shifted_set 𝔨 T ↔ w ∈ U) ∧ ∀ y, Matrix.of (fderiv ℂ (fun w i j => Φ w i j) 0 y) ∈ idempotent_trace_decomposition 𝔨 T ↔ y ∈ U
def map_finset_sum_matrix {g₁ r₁ : ℕ} {R : Type} [Zero R] (A : matrix_over (g₁ + r₁) R) (B : matrix_over (g + r) R) : matrix_over ((g₁ + g) + (r₁ + r)) R :=
  let e := (Equiv.sumSumSumComm _ _ _ _).trans ((box_add_rearrangement g₁ r₁ g r).sumCongr (box_add_rearrangement g₁ r₁ g r))
  reindex e e (fromBlocks A 0 0 B)
def pull {r' : ℕ} (D : Matrix (Fin r) (Fin r') ℚ) (T : triplet_structure (g + r)) : triplet_structure (g + r') :=
  scaled_y0 (delta_i T) (abs_ev T * map_to_real_x D) ((real_cast_bound_at_level (map_to_real_x D))ᵀ * at_5 T * real_cast_bound_at_level (map_to_real_x D))
def filter_add_step {r' : ℕ} (D : Matrix (Fin r) (Fin r') ℚ) (𝔩 : Lie (g + r)) : Lie (g + r') :=
  LieSubalgebra.lieSpan ℚ _ {A | ∃ c a v S, submodule_of_sub c a v S ∈ 𝔩 ∧ A = submodule_of_sub c a (v * D) (Dᵀ * S * D)}

def seminorm_axioms : Prop := ∀ g r, (∀ (R : Type) [Field R] (c c' t : R) (a a' : matrix_over g R) (v v' : is_product_function g r R) (S S' : neighborhood_structure r R),
    submodule_of_sub c a v S + t • submodule_of_sub c' a' v' S' = submodule_of_sub (c + t * c') (a + t • a') (v + t • v') (S + t • S') ∧
    (submodule_of_sub c a v S = submodule_of_sub c' a' v' S' ↔ (r = 0 ∨ c = c') ∧ a = a' ∧ v = v' ∧ S = S') ∧ submatrix_top_left_sum_type (submodule_of_sub c a v S) = a ∧
    (make_tuple v v').IsSymm ∧ (anti_commutes_with_J a → anti_commutes_with_J a' → submodule_of_sub c a v S * submodule_of_sub c' a' v' S' - submodule_of_sub c' a' v' S' * submodule_of_sub c a v S =
      submodule_of_sub 0 (a * a' - a' * a) (a * v' - a' * v + c' • v - c • v') (make_tuple v v' + (2 * c') • S - (2 * c) • S'))) ∧
  (∀ (R : Type) [Field R] (A : matrix_over (g + r) R) (c : R), (anti_commutes_with_J A ∧ ∀ j, A *ᵥ low R g j = -c • low R g j) ↔
    ∃ a v S, anti_commutes_with_J a ∧ S.IsSymm ∧ A = submodule_of_sub c a v S) ∧
  (∀ 𝔲 : Sub r, ∀ A, A ∈ pair_well_formed g 𝔲 ↔ ∃ S ∈ 𝔲, A = submodule_of_sub 0 0 0 S) ∧
  ∀ ε 𝔥 (B : Submodule ℚ (is_product_function g r ℚ)) L, principal_element_conditions 𝔥 B L → (∀ A, A ∈ mk ε 𝔥 B L ↔
    ∃ c, (ε = false → c = 0) ∧ ∃ a ∈ 𝔥, ∃ v ∈ B, ∃ S ∈ L, A = submodule_of_sub c a v S) ∧
    zeta_eval_pair (mk ε 𝔥 B L) = 𝔥 ∧ poly_q_is (mk ε 𝔥 B L) = B ∧ p_ne_two_jet_integral_uniqueness (mk ε 𝔥 B L) = L
def symplectic_embedding_axioms : Prop := ∀ g r, (∀ (R : Type) [Field R] [CharZero R],
    (∀ α : matrix_over (g + r) R, (α ∈ symplecticGroup (Fin (g + r)) R ∧ ∀ j, α *ᵥ low R g j = low R g j) ↔
      ∃ γ ∈ symplecticGroup (Fin g) R, ∃ b c, c.IsSymm ∧ α = six_zero_instance γ b c) ∧ six_zero_instance 1 (0 : is_product_function g r R) 0 = 1 ∧
    ∀ γ ∈ symplecticGroup (Fin g) R, ∀ (b : is_product_function g r R) c, submatrix_top_left_sum_type (six_zero_instance γ b c) = γ ∧
      (∀ γ' b' c', six_zero_instance γ b c * six_zero_instance γ' b' c' = six_zero_instance (γ * γ') (b + γ * b') (c + c' + (2 : R)⁻¹ • make_tuple b (γ * b'))) ∧
      ∀ t a v S, anti_commutes_with_J a → six_zero_instance γ b c * submodule_of_sub t a v S = submodule_of_sub t (γ * a * γ⁻¹) (γ * v - γ * a * γ⁻¹ * b + t • b)
        (S + make_tuple b (γ * v) - (2 : R)⁻¹ • make_tuple b (γ * a * γ⁻¹ * b) + (2 * t) • c) * six_zero_instance γ b c) ∧
  (∃ P : Subgroup (multiplicative_submultiplicative (g + r)), ∀ γ, γ ∈ P ↔ fixes_low_vectors γ) ∧
  (∀ γ : multiplicative_submultiplicative (g + r), fixes_low_vectors γ → stabilizes_low_vectors (omega_is_good γ.1) ∧ ∃ (γ₀ : multiplicative_submultiplicative g) (b : is_product_function g r ℤ) (c : neighborhood_structure r ℤ), γ₀.1 = submatrix_top_left_sum_type γ.1 ∧
    omega_is_good γ.1 = six_zero_instance (omega_is_good γ₀.1) (b.map Int.cast) ((2 : ℚ)⁻¹ • c.map Int.cast)) ∧
  ∀ (γ₀ : multiplicative_submultiplicative g) (b : is_product_function g r ℤ) (x : neighborhood_structure r ℝ), x.IsSymm → ∃ γ : multiplicative_submultiplicative (g + r), fixes_low_vectors γ ∧ ∃ c : neighborhood_structure r ℚ,
    omega_is_good γ.1 = six_zero_instance (omega_is_good γ₀.1) (b.map Int.cast) c ∧ ∀ i j, |x i j + c i j| ≤ 1 / 2
def orbit_decomposition_axioms : Prop := ∀ g r, (∀ T ∈ extended_siegel_domain g r, scaled_y0 (delta_i T) (abs_ev T) (at_5 T) = T ∧ (at_5 T).IsSymm ∧
    (T ∈ symm_implies (g + r) ↔ ((at_5 T).map im).PosDef) ∧ ∀ S, T + corner_pair g S = scaled_y0 (delta_i T) (abs_ev T) (at_5 T + S)) ∧
  (∀ τ ∈ symm_implies g, ∀ (v : is_product_function g r ℝ) s, s.IsSymm → scaled_y0 τ v s ∈ extended_siegel_domain g r ∧ delta_i (scaled_y0 τ v s) = τ ∧ abs_ev (scaled_y0 τ v s) = v ∧
    at_5 (scaled_y0 τ v s) = s ∧ ∀ γ ∈ symplecticGroup (Fin g) ℚ, ∀ b c, c.IsSymm → mobius_transform_matrix_quadratic_form_bounds (six_zero_instance γ b c) (scaled_y0 τ v s) =
      scaled_y0 (mobius_transform_matrix_quadratic_form_bounds γ τ) (toR γ * v + map_to_real_x b) (s + real_cast_bound_at_level (map_to_real_x c + (2 : ℝ)⁻¹ • make_tuple (map_to_real_x b) (toR γ * v)))) ∧
  (∀ γ : multiplicative_submultiplicative (g + r), fixes_low_vectors γ → ∀ T, (den γ.1 T).det = (den (submatrix_top_left_sum_type γ.1) (delta_i T)).det) ∧
  ContinuousOn abs_ev (extended_siegel_domain g r) ∧ ContinuousOn at_5 (extended_siegel_domain g r) ∧
  (Continuous fun p : triplet_structure g × is_product_function g r ℝ × triplet_structure r => scaled_y0 p.1 p.2.1 p.2.2) ∧
  ∀ c, (∀ τ ∈ symm_implies g, ∃ γ : multiplicative_submultiplicative g, hermite_reduction_conditions c (multiplicative_action_instance γ.1 τ)) → ∀ T ∈ extended_siegel_domain g r, ∃ γ, fixes_low_vectors γ ∧ bounded_element_condition c (multiplicative_action_instance γ.1 T)
def complex_conjugation_axioms : Prop := ∀ g r, ∀ T ∈ extended_siegel_domain g r, (lifted_char_poly_eval T).det ≠ 0 ∧ (∀ A, almost_complex_structure_condition T A ↔ A = to_onnf_abbrev T) ∧
  to_onnf_abbrev T = submodule_of_sub I (real_cast_bound_at_level (cast_to_complex (delta_i T))) (I • real_cast_bound_at_level (abs_ev T) - real_cast_bound_at_level (cast_to_complex (delta_i T) * abs_ev T))
    ((2 * I) • at_5 T - (2 : ℂ)⁻¹ • real_cast_bound_at_level (make_tuple (abs_ev T) (cast_to_complex (delta_i T) * abs_ev T))) ∧
  ∀ α, stabilizes_low_vectors α → mobius_transform_matrix_quadratic_form_bounds α T ∈ extended_siegel_domain g r ∧ to_onnf_abbrev (mobius_transform_matrix_quadratic_form_bounds α T) = toC α * to_onnf_abbrev T * (toC α)⁻¹ ∧
    ∀ β, stabilizes_low_vectors β → mobius_transform_matrix_quadratic_form_bounds (β * α) T = mobius_transform_matrix_quadratic_form_bounds β (mobius_transform_matrix_quadratic_form_bounds α T)
def orbit_stabilizer_axioms : Prop := ∀ g r, (∀ 𝒮 : Set (Lie (g + r)), cons_bit (sInf 𝒮) = ⨅ 𝔥 ∈ 𝒮, cons_bit 𝔥) ∧
  (∃ 𝔭 : Lie (g + r), (∀ A, A ∈ 𝔭 ↔ is_block_upper_triangular A) ∧ ∀ T ∈ extended_siegel_domain g r, good_sequence_properties 𝔭 T ∧ shifted_set 𝔭 T = extended_siegel_domain g r ∧
    product_height 𝔭 T = (g + r) * (g + r + 1) / 2) ∧
  ∀ T ∈ extended_siegel_domain g r, good_sequence_properties (minimal_sub_object T) T ∧ (∀ 𝔥, to_onnf_abbrev T ∈ cons_bit 𝔥 → minimal_sub_object T ≤ 𝔥) ∧ (∀ 𝔥, good_sequence_properties 𝔥 T → compatible_tau_lie 𝔥 T ∧ shifted_set 𝔥 T = lie_algebra_compatible_domain 𝔥) ∧
    (∀ 𝔩 : Lie (g + r), (∀ A ∈ 𝔩, is_block_upper_triangular A) → (compatible_tau_lie 𝔩 T ↔ minimal_sub_object T ≤ 𝔩.normalizer)) ∧
    (∀ 𝔥, T ∈ lie_algebra_compatible_domain 𝔥 → ∃ witness_lie, good_sequence_properties witness_lie T ∧ lie_algebra_compatible_domain witness_lie = lie_algebra_compatible_domain 𝔥) ∧
    ∀ 𝔲 : Sub r, (∀ S ∈ 𝔲, S.IsSymm) → good_sequence_properties (combined_lie_algebra 𝔲 T) T ∧ compatible_tau_lie (pair_well_formed g 𝔲) T ∧ product_height (pair_well_formed g 𝔲) T = Module.finrank ℚ 𝔲 ∧
      shifted_set (pair_well_formed g 𝔲) T = {T' | ∃ S ∈ extend_scalars_submodule_theta_series_lie_algebra ℂ 𝔲, T' = T + corner_pair g S}
def symplectic_action_axioms_theta_series_lie_algebra : Prop := ∀ g r (α : matrix_over (g + r) ℚ), stabilizes_low_vectors α → stabilizes_low_vectors α⁻¹ ∧ (∀ 𝔲 : Sub r, compatible_data α (pair_well_formed g 𝔲) (pair_well_formed g 𝔲)) ∧
  (∀ 𝔲, ∀ T ∈ extended_siegel_domain g r, compatible_data α (combined_lie_algebra 𝔲 T) (combined_lie_algebra 𝔲 (mobius_transform_matrix_quadratic_form_bounds α T))) ∧ ∀ 𝔩 coset_elem, compatible_data α 𝔩 coset_elem →
    (∀ γ : multiplicative_submultiplicative (g + r), α = omega_is_good γ.1 → ∀ N, spectral_gap_data 𝔩 N → spectral_gap_data coset_elem N) ∧ (∀ A, A ∈ index_type_constructor 𝔩 → (∀ B ∈ 𝔩, is_block_upper_triangular B) → α * A * α⁻¹ ∈ index_type_constructor coset_elem) ∧
    ∀ T ∈ extended_siegel_domain g r, (compatible_tau_lie 𝔩 T → compatible_tau_lie coset_elem (mobius_transform_matrix_quadratic_form_bounds α T)) ∧ (good_sequence_properties 𝔩 T → good_sequence_properties coset_elem (mobius_transform_matrix_quadratic_form_bounds α T)) ∧
      mobius_transform_matrix_quadratic_form_bounds α '' shifted_set 𝔩 T = shifted_set coset_elem (mobius_transform_matrix_quadratic_form_bounds α T) ∧ product_height coset_elem (mobius_transform_matrix_quadratic_form_bounds α T) = product_height 𝔩 T
def stabilizer_classification_axioms : Prop := ∀ g r, ∀ T ∈ extended_siegel_domain g r, (∃ v₀ s₀, s₀.IsSymm ∧ central_element g r ∈ minimal_sub_object (mobius_transform_matrix_quadratic_form_bounds (six_zero_instance 1 v₀ s₀) T)) ∧
  (∀ 𝔥 B L, principal_element_conditions 𝔥 B L → (good_sequence_properties (mk true 𝔥 B L) T ↔ matrix_quadratic_form_bounds.good_sequence_properties 𝔥 (delta_i T) ∧ abs_ev T ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ B ∧ at_5 T ∈ extend_scalars_submodule_theta_series_lie_algebra ℂ L) ∧
    (compatible_tau_lie (mk false 𝔥 B L) T ↔ matrix_quadratic_form_bounds.compatible_tau_lie 𝔥 (delta_i T) ∧ (∀ b ∈ B, cast_to_complex (delta_i T) * map_to_real_x b ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ B ∧ make_tuple (abs_ev T) (map_to_real_x b) ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ L) ∧
      ∀ a ∈ 𝔥, toR a * abs_ev T ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ B)) ∧
  (∀ 𝔩 : Lie (g + r), (∀ A ∈ 𝔩, is_block_upper_triangular A) → central_element g r ∈ 𝔩.normalizer → principal_element_conditions (zeta_eval_pair 𝔩) (poly_q_is 𝔩) (p_ne_two_jet_integral_uniqueness 𝔩) ∧
    mk false (zeta_eval_pair 𝔩) (poly_q_is 𝔩) (p_ne_two_jet_integral_uniqueness 𝔩) ≤ 𝔩 ∧ (central_element g r ∈ 𝔩 → 𝔩 = mk true (zeta_eval_pair 𝔩) (poly_q_is 𝔩) (p_ne_two_jet_integral_uniqueness 𝔩)) ∧
    (compatible_tau_lie 𝔩 T → compatible_tau_lie (mk false (zeta_eval_pair 𝔩) (poly_q_is 𝔩) (p_ne_two_jet_integral_uniqueness 𝔩)) T ∧
      shifted_set 𝔩 T = {T' ∈ extended_siegel_domain g r | delta_i T' ∈ matrix_quadratic_form_bounds.shifted_set (zeta_eval_pair 𝔩) (delta_i T) ∧ abs_ev T' - abs_ev T ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ (poly_q_is 𝔩) ∧
        at_5 T' - at_5 T ∈ extend_scalars_submodule_theta_series_lie_algebra ℂ (p_ne_two_jet_integral_uniqueness 𝔩)} ∧
      2 * product_height 𝔩 T = 2 * matrix_quadratic_form_bounds.product_height (zeta_eval_pair 𝔩) (delta_i T) + Module.finrank ℚ (poly_q_is 𝔩) + 2 * Module.finrank ℚ (p_ne_two_jet_integral_uniqueness 𝔩))) ∧
  (central_element g r ∈ minimal_sub_object T → zeta_eval_pair (minimal_sub_object T) = matrix_quadratic_form_bounds.minimal_sub_object (delta_i T))
def chart_existence_theta_series_lie_algebra : Prop := ∀ g r (𝔩 : Lie (g + r)) T, compatible_tau_lie 𝔩 T → ∃ D Φ Ξ, analytic_chart_structure 𝔩 T D Φ Ξ
def orbit_topology_axioms : Prop := ∀ g r (𝔩 : Lie (g + r)) T, compatible_tau_lie 𝔩 T → T ∈ shifted_set 𝔩 T ∧
  (∀ T' ∈ shifted_set 𝔩 T, compatible_tau_lie 𝔩 T' ∧ shifted_set 𝔩 T' = shifted_set 𝔩 T ∧ product_height 𝔩 T' = product_height 𝔩 T) ∧
  (∀ T' ∈ extended_siegel_domain g r, T' ∈ closure (shifted_set 𝔩 T) → T' ∈ shifted_set 𝔩 T) ∧
  (∀ 𝔨, compatible_tau_lie 𝔨 T → compatible_tau_lie (𝔩 ⊓ 𝔨) T ∧ shifted_set (𝔩 ⊓ 𝔨) T = shifted_set 𝔩 T ∩ shifted_set 𝔨 T ∧ idempotent_trace_decomposition (𝔩 ⊓ 𝔨) T = idempotent_trace_decomposition 𝔩 T ⊓ idempotent_trace_decomposition 𝔨 T ∧
    (shifted_set 𝔩 T ⊆ shifted_set 𝔨 T ↔ product_height 𝔩 T ≤ product_height (𝔩 ⊓ 𝔨) T) ∧ (𝔨 ≤ 𝔩.normalizer → compatible_tau_lie (𝔩 ⊔ 𝔨) T ∧
      product_height (𝔩 ⊔ 𝔨) T + product_height (𝔩 ⊓ 𝔨) T = product_height 𝔩 T + product_height 𝔨 T)) ∧
  (∀ S : neighborhood_structure r ℚ, corner_pair g (real_cast_bound_at_level (map_to_real_x S)) ∈ idempotent_trace_decomposition 𝔩 T → submodule_of_sub 0 0 0 S ∈ 𝔩)
def analytic_range_containment : Prop := ∀ g r (κ : Type) [Fintype κ] (D : Set (κ → ℂ)) (β : (κ → ℂ) → triplet_structure (g + r))
  (𝒳 : Set (Set (triplet_structure (g + r)))), IsOpen D → IsConnected D → (∀ i j, AnalyticOnNhd ℂ (fun w => β w i j) D) →
    𝒳.Countable → (∀ X ∈ 𝒳, ∃ 𝔩 T, compatible_tau_lie 𝔩 T ∧ X = shifted_set 𝔩 T) → β '' D ⊆ extended_siegel_domain g r →
    (∃ w ∈ D, ∀ᶠ w' in 𝓝 w, β w' ∈ ⋃₀ 𝒳) → ∃ X ∈ 𝒳, β '' D ⊆ X
def pair_product_compatibility_axioms : Prop := ∀ g₁ r₁ g r, (∀ (s : triplet_structure (g₁ + r₁)) (T : triplet_structure (g + r)),
    (combine_integrals s T ∈ extended_siegel_domain _ _ ↔ s ∈ extended_siegel_domain g₁ r₁ ∧ T ∈ extended_siegel_domain g r) ∧ (∀ c, bounded_element_condition c s → bounded_element_condition c T → bounded_element_condition c (combine_integrals s T)) ∧
    (combine_integrals s T ∈ extended_siegel_domain _ _ → to_onnf_abbrev (combine_integrals s T) = map_finset_sum_matrix (to_onnf_abbrev s) (to_onnf_abbrev T))) ∧
  (∀ (γ₁ : multiplicative_submultiplicative (g₁ + r₁)) (γ : multiplicative_submultiplicative (g + r)), fixes_low_vectors γ₁ → fixes_low_vectors γ → ∃ δ, fixes_low_vectors δ ∧ δ.1 = map_finset_sum_matrix γ₁.1 γ.1 ∧
    ∀ s ∈ extended_siegel_domain g₁ r₁, ∀ T ∈ extended_siegel_domain g r, multiplicative_action_instance δ.1 (combine_integrals s T) = combine_integrals (multiplicative_action_instance γ₁.1 s) (multiplicative_action_instance γ.1 T)) ∧
  (∀ 𝔥 (s : triplet_structure (g₁ + r₁)) (T : triplet_structure (g + r)), good_sequence_properties 𝔥 (combine_integrals s T) → ∃ 𝔨, compatible_tau_lie 𝔨 T ∧
    shifted_set 𝔨 T = {T' | good_sequence_properties 𝔥 (combine_integrals s T')} ∧ ∀ Δ, Δ ∈ idempotent_trace_decomposition 𝔨 T ↔ combine_integrals 0 Δ ∈ idempotent_trace_decomposition 𝔥 (combine_integrals s T)) ∧
  ∀ 𝔮 𝔟 h_lie_subalgebra : Lie (g + r), (∀ A ∈ 𝔮, is_block_upper_triangular A) → 𝔟 ≤ 𝔮 → 𝔮 ≤ 𝔟.normalizer → h_lie_subalgebra ≤ 𝔮 → ∃ 𝔥 : Lie ((g + g) + (r + r)),
    ∀ X, good_sequence_properties 𝔥 X ↔ ∃ T T', X = combine_integrals T T' ∧ good_sequence_properties 𝔮 T ∧ good_sequence_properties h_lie_subalgebra T' ∧ T' ∈ shifted_set 𝔟 T
def rational_pullback_bounds_axioms : Prop := ∀ g r r' (D : Matrix (Fin r) (Fin r') ℚ), (∀ T ∈ extended_siegel_domain g r, pull D T ∈ extended_siegel_domain g r' ∧
    minimal_sub_object (pull D T) = filter_add_step D (minimal_sub_object T) ∧ twist_unit (pull D T) = twist_unit T * real_cast_bound_at_level (map_to_real_x D) ∧
    (pull D T).submatrix (Fin.natAdd g) (Fin.natAdd g) =
      (real_cast_bound_at_level (map_to_real_x D))ᵀ * T.submatrix (Fin.natAdd g) (Fin.natAdd g) * real_cast_bound_at_level (map_to_real_x D) ∧
    ∀ 𝔩, compatible_tau_lie 𝔩 T → compatible_tau_lie (filter_add_step D 𝔩) (pull D T) ∧ pull D '' shifted_set 𝔩 T = shifted_set (filter_add_step D 𝔩) (pull D T) ∧
      ∀ 𝔢 : Sub r, pair_well_formed g 𝔢 ≤ 𝔩 → (∀ S ∈ 𝔢, Dᵀ * S * D = 0) →
        product_height (filter_add_step D 𝔩) (pull D T) + Module.finrank ℚ 𝔢 ≤ product_height 𝔩 T) ∧
  ∀ 𝔩 : Lie (g + r), (∀ A ∈ 𝔩, is_block_upper_triangular A) → ∀ A, A ∈ filter_add_step D 𝔩 ↔ ∃ c a v S, submodule_of_sub c a v S ∈ 𝔩 ∧ A = submodule_of_sub c a (v * D) (Dᵀ * S * D)

def bounded_integer_linear_systems : Prop := ∀ (κ : Type) [Fintype κ], ∃ e : ℕ, ∀ (ι : Type) (N : ℕ) (A : ι → κ → ℤ) (b : ι → ℤ),
  (∀ i, |b i| ≤ N ∧ ∀ k, |A i k| ≤ N) →
  (∀ x : κ → ℚ, (∀ i, ∑ k, (A i k : ℚ) * x k = 0) → x ∈ Submodule.span ℚ
    {y | ∃ z : κ → ℤ, (∀ k, |z k| ≤ (N + 2) ^ e) ∧ (∀ i, ∑ k, A i k * z k = 0) ∧ y = fun k => (z k : ℚ)}) ∧
  ((∃ x : κ → ℝ, ∀ i, ∑ k, (A i k : ℝ) * x k = b i) → ∃ (q : ℕ) (z : κ → ℤ), 0 < q ∧ q ≤ (N + 2) ^ e ∧
    (∀ k, |z k| ≤ (N + 2) ^ e) ∧ ∀ i, ∑ k, A i k * z k = q * b i)
def special_set_def : Prop := ∀ g r (c : ℝ), 0 < c → ∃ e : ℕ, ∀ (𝔩 : Lie (g + r)) T N, bounded_element_condition c T → compatible_tau_lie 𝔩 T → spectral_gap_data 𝔩 N →
  ∃ (q : ℕ) (v₀ : is_product_function g r ℤ) (s₀ : neighborhood_structure r ℤ) (coset_elem : Lie (g + r)), 0 < q ∧ q ≤ (N + 2) ^ e ∧ s₀.IsSymm ∧
    (∀ i j, |v₀ i j| ≤ (N + 2) ^ e) ∧ (∀ i j, |s₀ i j| ≤ (N + 2) ^ e) ∧
    compatible_data (six_zero_instance 1 ((q : ℚ)⁻¹ • v₀.map Int.cast) ((q : ℚ)⁻¹ • s₀.map Int.cast)) coset_elem 𝔩 ∧ central_element g r ∈ coset_elem.normalizer ∧
    (good_sequence_properties 𝔩 T → central_element g r ∈ coset_elem) ∧ bounded_rational_submodule (zeta_eval_pair coset_elem).toSubmodule ((N + 2) ^ e) ∧ bounded_rational_submodule (poly_q_is coset_elem) ((N + 2) ^ e) ∧
    bounded_rational_submodule (p_ne_two_jet_integral_uniqueness coset_elem) ((N + 2) ^ e)
def complex_matrix_G : Prop := ∀ g r, (∀ 𝔩 : Lie (g + r), ∃ N, spectral_gap_data 𝔩 N) ∧
  (∀ (c : ℝ) N, 0 < c → ∃ 𝒩 : Set (Lie (g + r)), 𝒩.Finite ∧ ∀ 𝔩 T, bounded_element_condition c T → spectral_gap_data 𝔩 N →
    (good_sequence_properties 𝔩 T → 𝔩 ∈ 𝒩) ∧ (compatible_tau_lie 𝔩 T → ∃ coset_elem ∈ 𝒩, coset_elem ≤ 𝔩 ∧ compatible_tau_lie coset_elem T ∧ shifted_set coset_elem T = shifted_set 𝔩 T ∧ ∀ 𝔲, pair_well_formed g 𝔲 ≤ 𝔩 → pair_well_formed g 𝔲 ≤ coset_elem)) ∧
  ∀ (Γ : Subgroup (multiplicative_submultiplicative (g + r))) 𝔥 T, (∀ γ ∈ Γ, fixes_low_vectors γ) → good_sequence_properties 𝔥 T →
    ∀ T' ∈ extended_siegel_domain g r, T' ∈ closure (jet_universe_contains_special_set Γ (shifted_set 𝔥 T)) → T' ∈ jet_universe_contains_special_set Γ (shifted_set 𝔥 T)
def spec_condition_a : Prop := ∀ g (𝔫 : Lie g), ∃ t ∈ 𝔫, ∀ τ, matrix_quadratic_form_bounds.compatible_tau_lie 𝔫 τ → ∃ τ' ∈ matrix_quadratic_form_bounds.shifted_set 𝔫 τ, cast_to_complex τ' * toR t = toR t * cast_to_complex τ' ∧
  ∀ A ∈ 𝔫, A * t = t * A → cast_to_complex τ' * toR A = toR A * cast_to_complex τ'
def rank_exchange_identity : Prop := ∀ g r (𝔮 𝔟 h_lie_subalgebra : Lie (g + r)) (𝔲 theta_series_sub : Sub r) a a', lie_algebra_extension_property 𝔮 𝔟 h_lie_subalgebra theta_series_sub → pair_well_formed g 𝔲 ≤ 𝔟 → good_sequence_properties 𝔮 a →
  a' ∈ shifted_set 𝔟 a → good_sequence_properties h_lie_subalgebra a' →
    product_height (combined_lie_algebra theta_series_sub a') a' + product_height (𝔟 ⊓ combined_lie_algebra 𝔲 a) a = product_height (combined_lie_algebra 𝔲 a) a + Module.finrank ℚ theta_series_sub ∧
    product_height h_lie_subalgebra a' + product_height 𝔟 a = product_height 𝔮 a + Module.finrank ℚ theta_series_sub ∧ shifted_set 𝔟 a ∩ shifted_set h_lie_subalgebra a' = shifted_set (pair_well_formed g theta_series_sub) a'
end theta_series_lie_algebra
