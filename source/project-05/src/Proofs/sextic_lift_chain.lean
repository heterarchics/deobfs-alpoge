module
public import Proofs.rational_distance_crossing
public import Proofs.algebraic_height_bounds_4
public import Proofs.quadratic_height_bound

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4.algebraic_height_bounds

open NumberField IsDedekindDomain Module Polynomial diophantine_approximation_height_bounds bounded_height_framework.V.algebraic_independence_bounding valuation_log_height_conjectures

def is_circle_or_sphere (Γ : Set ℂ) : Prop :=
  (∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ Γ = real_line_in_complex a b c) ∨
    ∃ (c : ℂ) (r : ℝ), 0 < r ∧ Γ = Metric.sphere c r

def obscure_partition_property (b : ℕ) (S : Set ℂ) (p : Fin 20 → ℂ) : Prop :=
  all_points_satisfy_pairwise_property b S p ∨ ∃ Γ, is_circle_or_sphere Γ ∧ (∃ e : Fin 3 ↪ Fin 20, ∀ k, p (e k) ∈ Γ) ∧
    all_points_satisfy_pairwise_property b (S \ Γ) p

def bilinear_form_algebraic_height_bounds_2 {K : Type} [Field K] (α β γ δ z w : K) : K := α * (z * w) + β * z + γ * w + δ

def sextic_square_eval_lift (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (f : ℚ[X]), f.Separable → f.natDegree = 6 → (∀ k, prop_rational_bounded_by_g g (f.coeff k)) →
    ∀ x y : ℚ, f.eval x = y ^ 2 → prop_rational_bounded_by_g (G g) x

def sextic_lift_chain : Prop :=
  ∀ G G', Lift G G' → height_bound_from_minimal_polynomial → height_rational_characterization_algebraic_height_bounds_2_2 → height_bound_property_algebraic_height_bounds_2 G → sextic_square_eval_lift G'

def complex_set_nonreal_lift (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (S : Set ℂ), pairwise_rational_distance S → 0 ∈ S → 1 ∈ S → ∀ w : Fin 5 → ℂ,
    Function.Injective w → (∀ j, w j ∈ S ∧ (w j).im ≠ 0 ∧ dist_is_bounded_rational g (w j) 0 ∧
      dist_is_bounded_rational g (w j) 1) → ∀ z ∈ S, z.im = 0 → dist_is_bounded_rational (G g) z 0 ∧ dist_is_bounded_rational (G g) z 1

def nonreal_to_real_lift_chain : Prop := ∀ G G', Lift G G' → sextic_square_eval_lift G → complex_set_nonreal_lift G'

def distance_rational_lift (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (u₀ u₁ z o : ℂ), u₀ ≠ u₁ → dist_is_bounded_rational g u₀ u₁ → dist_is_bounded_rational g z u₀ →
    dist_is_bounded_rational g z u₁ → dist_is_bounded_rational g o u₀ → dist_is_bounded_rational g o u₁ → (∃ t : ℚ, dist z o = t) →
      dist_is_bounded_rational (G g) z o

def distance_lift_prop : Prop := ∀ G G', Lift G G' → distance_rational_lift G'

def plane_curve_lift (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (S : Set ℂ), pairwise_rational_distance S → ∀ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) →
    crossing_property_algebraic_height_bounds_2 2 g (G g) S (real_line_in_complex a b c)

def nonreal_to_curve_lift_chain : Prop := ∀ G G', Lift G G' → complex_set_nonreal_lift G → plane_curve_lift G'

def sphere_lift (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (S : Set ℂ), pairwise_rational_distance S → ∀ (c : ℂ) (r : ℝ), 0 < r →
    crossing_property_algebraic_height_bounds_2 3 g (G g) S (Metric.sphere c r)

def sphere_lift_chain : Prop :=
  ∀ G G', Lift G G' → distance_rational_lift G → plane_curve_lift G → sphere_lift G'

def log_height_sum_bound_algebraic_height_bounds_2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (ι : Type) [Fintype ι] (x : ι → F),
    Height.logHeight x ≤ ∑ i, Height.logHeight₁ (x i)

open scoped Classical in
def galois_height_bound_algebraic_height_bounds_2 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (τ : F ≃ₐ[ℚ] F) (M : ℕ) (p : Fin M → F)
    (A B : F[X]), M ≤ g → (∀ i, ht (p i) ≤ g) → poly_height_bounded_by g A → poly_height_bounded_by g B →
      (∀ i, bilinear_eval_form A B (p i) (τ (p i)) = 0) → ∀ z : F,
        (∀ i, ∃ q : ℚ, (z - p i) * τ (z - p i) = (q : F) ^ 2) → z ∉ orbit_union_finset τ p →
          bilinear_eval_form A B z (τ z) ≠ 0 →
          normalized_log_height_avoiding (orbit_union_finset τ p) z ≤ ht z + ht (τ z) +
            ((∑ i, ht (z - p i)) + ht (bilinear_eval_form A B z (τ z))) / 2 +
              ∑ ρ ∈ orbit_union_finset τ p \ Finset.univ.image p, ht (z - ρ) + G g

def galois_height_lift_chain : Prop := ∀ G G', Lift G G' → finite_exceptional_set_for_heights_algebraic_height_bounds_2_3 → galois_height_bound_algebraic_height_bounds_2 G'

def resultant_height_bound_algebraic_height_bounds_2 (G : ℕ → ℕ) : Prop :=
  ∀ (g n : ℕ) (F : Type) [Field F] [NumberField F] (A B : F[X]), n ≤ g → A.natDegree ≤ n →
    B.natDegree ≤ n → poly_height_bounded_by g A → poly_height_bounded_by g B → ∀ z w : F,
      ht (bilinear_eval_form A B z w) ≤ ht z + n * ht w + G g

def resultant_height_lift_chain : Prop :=
  ∀ G G', Lift G G' → log_height_sum_bound_algebraic_height_bounds_2 → mul_height_bound_log_inequality → resultant_height_bound_algebraic_height_bounds_2 G'

def bounded_height_interpolation (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F], number_field_bounded_by g F → set_bogomolny_bound F G g

def log_det_and_density_bounds (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (τ : F ≃ₐ[ℚ] F) (T : Set F) (p : Fin 20 → F)
    (A B : F[X]), number_field_bounded_by g F → square_norm_difference_property τ T → Function.Injective p → (∀ i, p i ∈ T) →
      (∀ i, ht (p i) ≤ g) → A.natDegree ≤ 10 → B.natDegree ≤ 10 → poly_height_bounded_by g A →
      poly_height_bounded_by g B → (∀ i, bilinear_eval_form A B (p i) (τ (p i)) = 0) →
        ∀ z ∈ T, bilinear_eval_form A B z (τ z) ≠ 0 → ht z ≤ G g

def lift_implies_interpolation_bound_algebraic_height_bounds_2_3 : Prop :=
  ∀ G G', Lift G G' → bounded_height_interpolation G → galois_height_bound_algebraic_height_bounds_2 G → resultant_height_bound_algebraic_height_bounds_2 G →
    log_det_and_density_bounds G'

def existence_of_vanishing_polynomials (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (x y : Fin 20 → F), (∀ i, ht (x i) ≤ g) →
    (∀ i, ht (y i) ≤ g) → ∃ A B : F[X], (A ≠ 0 ∨ B ≠ 0) ∧ A.natDegree ≤ 10 ∧ B.natDegree ≤ 10 ∧
      poly_height_bounded_by (G g) A ∧ poly_height_bounded_by (G g) B ∧ ∀ i, bilinear_eval_form A B (x i) (y i) = 0

def lift_implies_vanishing_polynomials : Prop := ∀ G G', Lift G G' → height_bound_linear_system_solution → existence_of_vanishing_polynomials G'

def coprime_evaluation_height_bound (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (A B : F[X]), poly_height_bounded_by g A →
    poly_height_bounded_by g B → IsCoprime A B → ∀ w : F, A.eval w ≠ 0 →
      (max A.natDegree B.natDegree : ℕ) * ht w ≤ ht (B.eval w / A.eval w) + G g

def lift_implies_coprime_evaluation_bound_algebraic_height_bounds_2_2 : Prop :=
  ∀ G G', Lift G G' → mul_height_bound_log_inequality → height_bounded_bezout_coefficients G → coprime_evaluation_height_bound G'

def bilinear_form_height_bound_algebraic_height_bounds_2 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (τ : F ≃ₐ[ℚ] F) (T : Set F) (p : Fin 20 → F),
    number_field_bounded_by g F → square_norm_difference_property τ T → Function.Injective p → (∀ i, p i ∈ T) →
      (∀ i, ht (p i) ≤ g) → (∀ z ∈ T, ht z ≤ G g) ∨ ∃ α β γ δ : F,
        (α ≠ 0 ∨ β ≠ 0 ∨ γ ≠ 0 ∨ δ ≠ 0) ∧
        (∃ e : Fin 3 ↪ Fin 20, ∀ k, bilinear_form_algebraic_height_bounds_2 α β γ δ (p (e k)) (τ (p (e k))) = 0) ∧
          ∀ z ∈ T, bilinear_form_algebraic_height_bounds_2 α β γ δ z (τ z) ≠ 0 → ht z ≤ G g

def lift_implies_bilinear_height_bound_algebraic_height_bounds_2_2 : Prop :=
  ∀ G G', Lift G G' → height_bound_from_minimal_polynomial → existence_of_vanishing_polynomials G → log_det_and_density_bounds G →
    coprime_evaluation_height_bound G → height_bounded_factor G → height_bounded_quotient G → bilinear_form_height_bound_algebraic_height_bounds_2 G'

def complex_to_number_field_transfer_algebraic_height_bounds_2 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (S : Set ℂ) (w : ℂ), pairwise_rational_distance S → 0 ∈ S → 1 ∈ S → w ∈ S →
    w.im ≠ 0 → dist_is_bounded_rational g w 0 → dist_is_bounded_rational g w 1 →
      ∃ (F : Type) (_ : Field F) (_ : NumberField F) (τ : F ≃ₐ[ℚ] F) (φ : F →+* ℂ),
        number_field_bounded_by (G g) F ∧ (∀ x, φ (τ x) = starRingEnd ℂ (φ x)) ∧ S ⊆ Set.range φ ∧
          ∀ x, dist_is_bounded_rational g (φ x) 0 → dist_is_bounded_rational g (φ x) 1 → ht x ≤ G g

def lift_implies_complex_transfer : Prop := ∀ G G', Lift G G' → height_rational_characterization_algebraic_height_bounds_2_2 → complex_to_number_field_transfer_algebraic_height_bounds_2 G'

def rational_distance_implies_algebraic_relation : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (τ : F ≃ₐ[ℚ] F) (φ : F →+* ℂ),
    (∀ x, φ (τ x) = starRingEnd ℂ (φ x)) → ∀ (b : ℕ) (x y : F), ht x ≤ b → ht y ≤ b →
      (∃ t : ℚ, dist (φ x) (φ y) = t) → dist_is_bounded_rational (3 ^ (2 * b + 1)) (φ x) (φ y)

def hypothesis_implies_rational_distance : Prop := height_rational_characterization_algebraic_height_bounds_2_2 → rational_distance_implies_algebraic_relation

def bilinear_form_zero_set_is_finite_algebraic_height_bounds_2_3 : Prop :=
  ∀ α β γ δ u₀ u₁ : ℂ, (α ≠ 0 ∨ β ≠ 0 ∨ γ ≠ 0 ∨ δ ≠ 0) → u₀ ≠ u₁ →
    bilinear_form_algebraic_height_bounds_2 α β γ δ u₀ (starRingEnd ℂ u₀) = 0 → bilinear_form_algebraic_height_bounds_2 α β γ δ u₁ (starRingEnd ℂ u₁) = 0 →
      ∃ Γ, is_circle_or_sphere Γ ∧ ∀ u, bilinear_form_algebraic_height_bounds_2 α β γ δ u (starRingEnd ℂ u) = 0 → u ∈ Γ

def complex_interpolation_height_bound (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (S : Set ℂ) (p : Fin 20 → ℂ), pairwise_rational_distance S → injective_points_in_set_with_pairwise_property g S p →
    p 0 = 0 → p 1 = 1 → (p 2).im ≠ 0 → obscure_partition_property (G g) S p

def lift_implies_complex_interpolation_bound : Prop :=
  ∀ G G', Lift G G' → rational_distance_implies_algebraic_relation → bilinear_form_zero_set_is_finite_algebraic_height_bounds_2_3 → complex_to_number_field_transfer_algebraic_height_bounds_2 G →
    bilinear_form_height_bound_algebraic_height_bounds_2 G → complex_interpolation_height_bound G'

def growth_function_implies_partition_property (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (S : Set ℂ) (p : Fin 20 → ℂ), pairwise_rational_distance S → injective_points_in_set_with_pairwise_property g S p →
    ¬ Collinear ℝ {p 0, p 1, p 2} → obscure_partition_property (G g) S p

def lift_preserves_growth_property_algebraic_height_bounds_2 : Prop := ∀ G G', Lift G G' → complex_interpolation_height_bound G → growth_function_implies_partition_property G'

def growth_implies_property_b (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (S : Set ℂ) (p : Fin 20 → ℂ), pairwise_rational_distance S → injective_points_in_set_with_pairwise_property g S p →
    ¬ Collinear ℝ {p 0, p 1, p 2} →
      (∃ Γ, is_circle_or_sphere Γ ∧ (S \ Γ).encard ≤ 4) ∨ all_points_satisfy_pairwise_property (G g) S p

def lift_preserves_property_b_algebraic_height_bounds_2_2 : Prop :=
  ∀ G G', Lift G G' → distance_rational_lift G → plane_curve_lift G → sphere_lift G →
    growth_function_implies_partition_property G → growth_implies_property_b G'

def growth_implies_property_c (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (S : Set ℂ) (p : Fin 20 → ℂ), pairwise_rational_distance S → injective_points_in_set_with_pairwise_property g S p →
    ¬ Collinear ℝ {p 0, p 1, p 2} →
      (∃ Γ, is_circle_or_sphere Γ ∧ (S \ Γ).encard ≤ 4 ∧ all_points_satisfy_pairwise_property (G g) (S \ Γ) p) ∨
        all_points_satisfy_pairwise_property (G g) S p

def lift_preserves_property_c_algebraic_height_bounds_2_2 : Prop :=
  ∀ G G', Lift G G' → distance_rational_lift G → plane_curve_lift G → sphere_lift G →
    growth_function_implies_partition_property G → growth_implies_property_c G'

def property_c_implies_property_d : Prop := ∀ G, growth_implies_property_c G → grid_covering_with_restricted_property G

def conditions_imply_pair_2 : Prop :=
  ∀ G, (plane_curve_lift G → bounded_function_crossing_bound G) ∧ (sphere_lift G → sphere_covering_property G)

def growth_conditions_imply_pair_2 : Prop :=
  ∀ G, (growth_function_implies_partition_property G → grid_line_covering_with_exception G) ∧
    (growth_implies_property_b G → grid_covering_finite_exception G)

def lift_preserves_algebraic_height_bounds_2 : Prop := ∀ G G', Lift G G' → grid_covering_finite_exception G → grid_covering_or_cardinality_bound G'

def lift_preserves_to_algebraic_height_bounds_2_2 : Prop :=
  ∀ G G', Lift G G' → grid_covering_or_cardinality_bound G → vanishing_polynomial_degree_bound G'

def lift_preserves_to_algebraic_height_bounds_2_3 : Prop :=
  ∀ G G', Lift G G' → grid_covering_or_cardinality_bound G → dense_complement_property G'

end valuation_height_bounds_4.algebraic_height_bounds
