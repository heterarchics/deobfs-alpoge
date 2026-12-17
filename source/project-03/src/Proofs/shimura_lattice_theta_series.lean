import Proofs.effective_torsion_bound
import Proofs.theta_matrix_quadratic_forms
import Proofs.theta_function_lattice_3

namespace matrix_quadratic_forms

open ring_automorphism_lifting.K vanishing_ideal_cone_geometry Matrix galois_stabilizer_spec NumberField

section
variable {g : ℕ} (Ω : Matrix (Fin g) (Fin g) ℂ) (L : AddSubgroup (pair_of_rational_vectors (Fin g)))

def is_periodic_function_matrix_quadratic_forms (q : ℕ) (F : V (Fin g) → ℂ) : Prop := structure_differentiable_at_zero Ω q F ∧ ∀ l ∈ L, alg_ev_map q (replace_form l) F = F

noncomputable def embed_option_sigma (r : ℕ) (t : pair_of_rational_vectors (Fin g)) (a : V (Fin g)) : ℂ := alg_ev_map 1 (replace_form t) (gaussian_lattice_product Ω) ((r : ℝ) • a)

variable {L}

def row_op_closed_property (u : AddMonoid.End (pair_of_rational_vectors (Fin g) ⧸ L)) (n : ℕ) (a a' : pair_of_rational_vectors (Fin g)) : Prop :=
  u ((n : ℚ)⁻¹ • a : pair_of_rational_vectors (Fin g)) = ((n : ℚ)⁻¹ • a' : pair_of_rational_vectors (Fin g))

def conjugation_compatibility_matrix_quadratic_forms (σ : RingAut ℂ) (u : AddMonoid.End (pair_of_rational_vectors (Fin g) ⧸ L)) (F F' : V (Fin g) → ℂ) : Prop :=
  ∀ a, ∃ n ≠ 0, ∀ a', row_op_closed_property u n a a' → σ (F (replace_form a)) = F' (replace_form a')

end

structure shimura_data_matrix_quadratic_forms (g k : ℕ) (Γ : Subgroup (RingAut ℂ)) where
  Ω : Matrix (Fin g) (Fin g) ℂ
  lattice : AddSubgroup (pair_of_rational_vectors (Fin g))
  action : Γ →* AddMonoid.End (pair_of_rational_vectors (Fin g) ⧸ lattice)
  symm_implies : symmetric_positive_definite_imaginary Ω
  ne_zero : k ≠ 0
  le : lattice ≤ integer_lattice_vanishing_ideal_cone_geometry _
  exponent : ∀ l ∈ integer_lattice_vanishing_ideal_cone_geometry _, k • l ∈ lattice
  pairing : ∀ (σ : Γ) a b, ∃ n ≠ 0, ∀ a' b', row_op_closed_property (action σ) n a a' → row_op_closed_property (action σ) n b b' →
    σ.1 (ex (alternating_dot_product a b : ℚ)) = ex (alternating_dot_product a' b' : ℚ)
  conjugate : ∀ σ : Γ, ∃ r ≠ 0, ∃ F ≠ 0, ∃ F', is_periodic_function_matrix_quadratic_forms Ω lattice (r ^ 2) F ∧ is_periodic_function_matrix_quadratic_forms Ω lattice (r ^ 2) F' ∧
    conjugation_compatibility_matrix_quadratic_forms σ.1 (action σ) F F'

namespace shimura_data_matrix_quadratic_forms
variable {g k : ℕ} {Γ : Subgroup (RingAut ℂ)} (X : shimura_data_matrix_quadratic_forms g k Γ)

def greedy_fix : Set (pair_of_rational_vectors (Fin g) ⧸ X.lattice) := {y | ∀ σ, X.action σ y = y}

def vanishing_on_fixed_points (r : ℕ) : Prop := ∀ F, is_periodic_function_matrix_quadratic_forms X.Ω X.lattice (r ^ 2) F →
  (∀ a : pair_of_rational_vectors (Fin g), (a : pair_of_rational_vectors (Fin g) ⧸ X.lattice) ∈ X.greedy_fix → F (replace_form a) = 0) → F = 0

structure proper_idempotent_structure (p : pair_of_rational_vectors (Fin g) →ₗ[ℚ] pair_of_rational_vectors (Fin g)) (c : ℕ) : Prop where
  linear : ∃ N : Matrix (Fin g) (Fin g) ℂ, ∀ a, affine_transform X.Ω (replace_form (p a)) = N *ᵥ affine_transform X.Ω (replace_form a)
  adjoint : ∀ a b, alternating_dot_product (p a) b = alternating_dot_product a (p b)
  idempotent : ∀ a, p (p a) = p a
  proper : p ≠ LinearMap.id
  denominator : ∀ l ∈ X.lattice, c • p l ∈ X.lattice
  upper_range_set_is_closed : ∀ σ a, ∃ a', X.action σ (p a) = p a'

end shimura_data_matrix_quadratic_forms

def bounded_fixed_points_existence_matrix_quadratic_forms_3 : Prop := ∃ D : ℕ → ℕ, Computable D ∧ ∀ (t : ℕ) (K : intermediate_field_Q_galois_stabilizer_arithmetic) [NumberField K] (A : proper_integral_group_object_galois_stabilizer_arithmetic K),
  dim A + Module.finrank ℚ K ≤ t → ∃ (Γ : _) (X : shimura_data_matrix_quadratic_forms (8 * dim A) 1 Γ), Γ.index ≠ 0 ∧ Γ.index ≤ D t ∧
    {P : main_structure_unitary_approximation_setup A | IsOfFinAddOrder P ∧ ∀ s : stabilizer_of_intermediate_field K, s • P = P}.encard ≤ X.greedy_fix.encard

def fixed_points_monotone_in_index_matrix_quadratic_forms_3 : Prop := ∀ g Γ (X : shimura_data_matrix_quadratic_forms g 1 Γ), Γ.index ≠ 0 →
  ∃ Y : shimura_data_matrix_quadratic_forms (g * Γ.index) 1 ⊤, X.greedy_fix.encard ≤ Y.greedy_fix.encard

def factorial_projection_bound : Prop := ∃ H : ℕ → ℕ, Computable H ∧ ∀ g k r t Γ (X : shimura_data_matrix_quadratic_forms g k Γ), g + k + r ≤ t → r ≠ 0 →
  Even r → ¬ X.vanishing_on_fixed_points r → ∃ p, X.proper_idempotent_structure p (H t).factorial ∧
    ∀ y ∈ X.greedy_fix, ∃ a, (H t).factorial • y = (p a : pair_of_rational_vectors (Fin g))

def dimension_reduction_via_projection : Prop := ∀ g k c Γ (X : shimura_data_matrix_quadratic_forms g k Γ) p, c ≠ 0 → X.proper_idempotent_structure p c →
  ∃ g' < g, ∃ Y : shimura_data_matrix_quadratic_forms g' (k * k * c) Γ,
    {y ∈ X.greedy_fix | ∃ a, y = (p a : pair_of_rational_vectors (Fin g))}.encard ≤ Y.greedy_fix.encard

def computable_fixed_point_bound : Prop := ∀ e C, elimination_height_bounds.growth_valuation_discriminant_bounds e C → ∃ r B : ℕ → ℕ,
  (Computable e → Computable₂ C → Computable r ∧ Computable B) ∧ ∀ t, r t ≠ 0 ∧ Even (r t) ∧
    ∀ g k (X : shimura_data_matrix_quadratic_forms g k ⊤), g + k ≤ t → X.vanishing_on_fixed_points (r t) → X.greedy_fix.encard ≤ B t

end matrix_quadratic_forms
