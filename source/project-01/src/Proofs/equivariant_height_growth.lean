import Proofs.quadratic_form_annihilator
import Proofs.langlands_t_sequence_bounds
import Proofs.matrix_quadratic_forms_height

namespace matrix_quadratic_forms_2

open ring_automorphism_lifting.K vanishing_ideal_cone_geometry Matrix galois_stabilizer_spec NumberField Height Module CategoryTheory

def log_height_growth_bound {g : ℕ} {ι : Type} (F : ι → V (Fin g) → ℂ) (a : V (Fin g)) (η : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ j : ℕ in Filter.atTop, ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : ι → L),
    residue_pair_def i y (F · (j • a)) → logHeight y ≤ finrank ℚ L * ((η + ε) * j ^ 2)

noncomputable def cone_eval_at_scaled_point {g : ℕ} (N : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N) (a : V (Fin g)) : ℂ :=
  evaluation_2 N Ω ((N : ℝ) • a) b

namespace shimura_data_matrix_quadratic_forms

variable {g k g' k' : ℕ} {Γ : Subgroup (RingAut ℂ)} (X : shimura_data_matrix_quadratic_forms g k Γ)

noncomputable def lattice_from_period_matrix_abelian_variety_classification : AddSubgroup (V (Fin g)) := X.lattice.map rational_to_vector_embedding_matrix_quadratic_forms.toAddMonoidHom

def equivariant_ratio_condition (σ : Γ) (a a' : V (Fin g)) : Prop := ∀ r ≠ 0, Even r → ∃ κ : ℂ, κ ≠ 0 ∧ ∀ F F',
  is_periodic_function_matrix_quadratic_forms X.Ω X.lattice (r ^ 2) F → is_periodic_function_matrix_quadratic_forms X.Ω X.lattice (r ^ 2) F' →
    conjugation_compatibility_matrix_quadratic_forms σ.1 (X.action σ) F F' → σ.1 (F a) = κ * F' a'

def is_g_invariant_measurable (a : V (Fin g)) : Prop := ∀ σ, X.equivariant_ratio_condition σ a a

def good_matrix_predicate (σ : Γ) {ι : Type} (F : ι → V (Fin g) → ℂ) : Prop :=
  ∃ d : ℂ, d ≠ 0 ∧ ∀ l, conjugation_compatibility_matrix_quadratic_forms σ.1 (X.action σ) (F l) (d • F l)

structure form_even_nonvanishing_structure (r : ℕ) {ι : Type} (F : ι → V (Fin g) → ℂ) : Prop where
  ne_zero : r ≠ 0
  even : Even r
  form : ∀ l, is_periodic_function_matrix_quadratic_forms X.Ω X.lattice (r ^ 2) (F l)
  lift_preserves : ∃ H : Subgroup Γ, H.index ≠ 0 ∧ ∀ σ ∈ H, X.good_matrix_predicate σ F

def subquadratic_height_growth (a : V (Fin g)) (η : ℝ) : Prop := 0 ≤ η ∧ ∀ (r : ℕ) (ι : Type) [Fintype ι] (F : ι → V (Fin g) → ℂ),
  X.form_even_nonvanishing_structure r F → log_height_growth_bound F a (r ^ 2 * η)

structure Hom (Y : shimura_data_matrix_quadratic_forms g' k' Γ) (X : shimura_data_matrix_quadratic_forms g k Γ) where
  bounded_degree_polynomial_representation_height_integrality_etal : pair_of_rational_vectors (Fin g') →ₗ[ℚ] pair_of_rational_vectors (Fin g)
  real : V (Fin g') →ₗ[ℝ] V (Fin g)
  real_replace_form_eq : ∀ a, real (replace_form a) = replace_form (bounded_degree_polynomial_representation_height_integrality_etal a)
  linear : ∃ N : Matrix (Fin g) (Fin g') ℂ, ∀ a, affine_transform X.Ω (real a) = N *ᵥ affine_transform Y.Ω a
  lattice : ∀ a ∈ Y.lattice, bounded_degree_polynomial_representation_height_integrality_etal a ∈ X.lattice
  action : ∀ σ (a a' : pair_of_rational_vectors (Fin g')), Y.action σ a = a' → X.action σ (bounded_degree_polynomial_representation_height_integrality_etal a) = bounded_degree_polynomial_representation_height_integrality_etal a'

variable {X} in
structure Hom.isometry_reflects_lattice {Y : shimura_data_matrix_quadratic_forms g' k' Γ} (φ : Hom Y X) : Prop where
  isometry : ∀ a b, sym (φ.real a) (φ.real b) = sym a b
  reflects : ∀ a, φ.bounded_degree_polynomial_representation_height_integrality_etal a ∈ X.lattice → a ∈ Y.lattice

def vanishing_on_multiples_implies_zero (r : ℕ) (a : V (Fin g)) : Prop :=
  ∀ F, is_periodic_function_matrix_quadratic_forms X.Ω X.lattice (r ^ 2) F → (∀ j : ℕ, F (j • a) = 0) → F = 0

def action_trivial_mod_p (σ : Γ) (p : ℕ) : Prop := ∀ (n : ℕ) y, ¬ p ∣ n → n • y = 0 → X.action σ y = y

def action_condition_for_primes_outside_S (S : Finset ℕ) : Prop := ∀ (e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ) (p : ℕ) [Fact p.Prime] (ι : algebraic_closure_Q_galois_stabilizer_arithmetic →+* PadicAlgCl p) (σ : Γ)
  (γ : RingAut algebraic_closure_Q_galois_stabilizer_arithmetic), p ∉ S → (∀ z, σ.1 (e z) = e (γ z)) → p_adic_power_condition ι 1 γ → X.action_trivial_mod_p σ p

structure bounded_height_and_action_data (D : ℕ) (H : ℝ) : Prop where
  evaluate_quadratic_form : ∃ (L : Type) (_ : Field L) (_ : NumberField L) (i : L →+* ℂ) (y : _ → L),
    residue_pair_def i y (evaluate_quadratic_form 8 X.Ω) ∧ finrank ℚ L ≤ D ∧ logHeight y ≤ H
  dirichlet_theorem : ∃ S, X.action_condition_for_primes_outside_S S ∧ 1 + ∑ p ∈ S, Real.log p ≤ H

def punctured_disk_root_topology (a : V (Fin g)) (B : ℕ) (η : ℝ) : Prop := ∃ ν, 0 < ν ∧ ν ≤ B ∧ (ν • a ∈ X.lattice_from_period_matrix_abelian_variety_classification ∨ ∃ g' ≤ g, ∃ k' ≤ B,
  ∃ (Y : shimura_data_matrix_quadratic_forms g' k' Γ) (φ : Hom Y X) (b : _), φ.isometry_reflects_lattice ∧ ν • a - φ.real b ∈ X.lattice_from_period_matrix_abelian_variety_classification ∧ Y.bounded_height_and_action_data B (B * η))

end shimura_data_matrix_quadratic_forms

structure abelian_cover_data {K : field_structure_def} {A : proper_integral_group_object_galois_stabilizer_arithmetic K} {σ : K →+* ℂ} {m g : ℕ} (c : affine_cover_data_matrix_quadratic_forms A.X (Fin m))
    (u : (Fin g → ℂ) →+ valuation_ring_structure A σ) (k : ℕ) where
  Ω : Matrix (Fin g) (Fin g) ℂ
  linear : Matrix (Fin g) (Fin g) ℂ
  cover : V (Fin g) →+ valuation_ring_structure A σ
  form : Fin m → V (Fin g) → ℂ
  symm_implies : symmetric_positive_definite_imaginary Ω
  det_ne_zero : linear.det ≠ 0
  ne_zero : k ≠ 0
  opens_range_cover : ∀ a, cover a = u (linear *ᵥ affine_transform Ω a)
  kernel : ∀ a, cover a = 0 → ∃ l, a = lattice_span l
  exponent : ∀ l, cover (k • lattice_span l) = 0
  variable_inclusion_map_substitution_polynomial_construction : ∀ a, c.lifts_to (cover a).additive_spec_hom_left_component (form · a)
  complex_analytic_subalgebra_discriminant_fiber_algebra : ∀ i, structure_differentiable_at_zero Ω 1 (form i)
  periodic : ∀ l, cover l = 0 → ∃ χ : ℂ, ∀ i, sqrt_eight_lambda_eta 1 l (form i) = χ • form i

namespace abelian_cover_data

variable {K : field_structure_def} {A : proper_integral_group_object_galois_stabilizer_arithmetic K} {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} {m g k : ℕ} {c : affine_cover_data_matrix_quadratic_forms A.X (Fin m)}
  {u : (Fin g → ℂ) →+ valuation_ring_structure A (e.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic))} (Z : abelian_cover_data c u k)

def quartic_form_product (i : Fin 4 → Fin m) (a : V (Fin g)) : ℂ :=
  Z.form (i 0) a * Z.form (i 1) (-a) * (Z.form (i 2) a * Z.form (i 3) (-a))

def row_op_closed_property (σ : RingAut ℂ) (a a' : V (Fin g)) : Prop := (Z.cover a').additive_spec_hom_left_component = spec_map_of_ring_hom_abelian_variety_classification (σ : ℂ →+* ℂ) ≫ (Z.cover a).additive_spec_hom_left_component

structure quotient_structure_theta_galois_modular_2 (X : shimura_data_matrix_quadratic_forms g k (stabilizer_of_fixed_point (e '' K))) : Prop where
  period : X.Ω = Z.Ω
  periods : ∀ a, a ∈ X.lattice_from_period_matrix_abelian_variety_classification ↔ Z.cover a = 0
  action : ∀ σ (a a' : pair_of_rational_vectors (Fin g)), X.action σ a = a' ↔ Z.row_op_closed_property σ.1 (replace_form a) (replace_form a')

def cover_factors_through_P (P : valuation_ring_structure A (RingHom.id K)) (a : V (Fin g)) : Prop :=
  (Z.cover a).additive_spec_hom_left_component = spec_map_of_ring_hom_abelian_variety_classification (e.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic)) ≫ P.additive_spec_hom_left_component

end abelian_cover_data

section Bounds

open Finset

def factorial_bound_gkd (g k d : ℕ) : ℕ := (d * factorial_bound_gkn g k (2 * def_factorial_power_bound g)).factorial

variable (e C : ℕ → ℕ → ℕ)

def sum_bound_gNd (g N d : ℕ) : ℕ := ((List.range (d + 1)).map fun t => extended_bound_e_g_n_r (e t) g N (threshold_g_N_d g N d)).sum +
  (1 + bound_sum_length (3 ^ (1 + main_expression_g_N_d e C g N d * 2 + 4 ^ g * d + d)))

def double_sum_factorial_bound (d t : ℕ) : ℕ := 2 * (∑ g ∈ range (t + 1), ∑ k ∈ range (t + 1),
  (sum_bound_gNd e C g (2 * def_factorial_power_bound g) (factorial_bound_gkd g k d) + 2) * (2 * def_factorial_power_bound g) ^ 2).factorial

def auxiliary_double_sum_bound (d t : ℕ) : ℕ := ∑ g ∈ range (t + 1), ∑ k ∈ range (t + 1),
  let N := 2 * def_factorial_power_bound g
  let D := factorial_bound_gkd g k d
  (poly_d_explicit D + 2 * 64 ^ g + 2) * (((16 * (N * k) ^ 2) ^ g) ^ 2 + (4 ^ g * D + 2) * final_bound_matrix_quadratic_forms e C g N D) *
    (D * N ^ 2) + D

def triple_step_function (d G : ℕ) (x : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  let δ := (auxiliary_nat_function_t_def (G + x.1 + double_sum_factorial_bound e C d (G + x.1))).factorial
  (x.1 * x.1 * δ, x.2.1 * δ, x.2.2 + x.1 + x.2.1 + x.2.1 ^ 2 * auxiliary_double_sum_bound e C d (G + x.1))

def iterate_triple_third_component (G d : ℕ) : ℕ := ((triple_step_function e C d G)^[G + 1] (1, 1, 1)).2.2

def scaled_iterated_value (g d : ℕ) : ℕ := 128 * (d + 1) * iterate_triple_third_component e C (8 * g) d

end Bounds

end matrix_quadratic_forms_2
