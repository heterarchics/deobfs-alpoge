import Proofs.padic_norm_cover_existence
import Proofs.computable_integral_elements
import Proofs.theta_function_lattice_3

namespace matrix_quadratic_forms_2

open ring_automorphism_lifting.K Matrix galois_stabilizer_spec NumberField IntermediateField

def padic_norm_dominance_condition {p g : ℕ} [Fact p.Prime] (ι : algebraic_closure_Q_galois_stabilizer_arithmetic →+* PadicAlgCl p) (y : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) 9 → algebraic_closure_Q_galois_stabilizer_arithmetic) : Prop :=
  ∀ a b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) 9, ∃ b' t, approximation_hypotheses_valuation_definitions.up b' = approximation_hypotheses_valuation_definitions.up b + 3 • t ∧ y b' ≠ 0 ∧ ‖ι (y a)‖ ≤ ‖ι (y b')‖

def padic_max_norm_attainment {p g : ℕ} [Fact p.Prime] (ι : algebraic_closure_Q_galois_stabilizer_arithmetic →+* PadicAlgCl p) (θ : vanishing_ideal_cone_geometry.pair_of_rational_vectors (Fin g) → algebraic_closure_Q_galois_stabilizer_arithmetic) (a₀ : vanishing_ideal_cone_geometry.pair_of_rational_vectors (Fin g)) : Prop :=
  θ a₀ ≠ 0 ∧ ∀ a, ‖ι (θ a)‖ ≤ ‖ι (θ a₀)‖ ∧ ∃ b, 3 • b ∈ vanishing_ideal_cone_geometry.growth_condition_transcendence_degree_bounds_6 (Fin g) ∧ ‖ι (θ (a + b))‖ = ‖ι (θ a₀)‖

def has_splitting_condition {K : field_structure_def} (A : proper_integral_group_object_galois_stabilizer_arithmetic K) : Prop := ∀ e g (F : abelian_variety_multiplicative_structure A e g), ∃ k, ∃ X : abelian_variety_data g k _ _, F.covering_structure X

structure auxiliary_data_structure_matrix_quadratic_forms.good_table_structure {g k m : ℕ} (c : auxiliary_data_structure_matrix_quadratic_forms g k m) (K : field_structure_def) (δ : algebraic_closure_Q_galois_stabilizer_arithmetic) : Prop where
  distance_is_little_o : ∀ l, approximation_hypotheses_valuation_definitions.up l = 0 → ∀ a b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) (16 * k), (∃ t, approximation_hypotheses_valuation_definitions.up a = (16 * k / 9) • t) →
    (∃ t, approximation_hypotheses_valuation_definitions.up b = (16 * k / 9) • t) →
      padic_norm_dominance_matrix_quadratic_forms_2 δ (c.table l a) (c.table l '' {b' | ∃ t, approximation_hypotheses_valuation_definitions.up b' = approximation_hypotheses_valuation_definitions.up b + (16 * k / 3) • t})
  fixed : ∀ l, ∀ a ∈ c.classes, ∀ t, approximation_hypotheses_valuation_definitions.up l = (16 * scaled_tower_exponent_bound g k / 3) • (approximation_hypotheses_valuation_definitions.up a + k • t) →
    ∀ i j, fixed_element_under_stabilizer K δ (c.value i l / c.value j l)

def computable_bound_exists_matrix_quadratic_forms_3 (β : ℕ → ℕ) : Prop := ∃ H : ℕ → ℕ, Computable H ∧ ∀ (K : field_structure_def) [NumberField K] n (A : proper_integral_group_object_galois_stabilizer_arithmetic K),
  2 ≤ n → Module.finrank ℚ K ≤ min (β n) n → (discr K).natAbs ≤ n → bounded_rank_property (β n) n A →
    ∃ k m, ∃ c : auxiliary_data_structure_matrix_quadratic_forms (dim A) k m, 9 ∣ k ∧ c.good_hypotheses K n ∧ c.choice_admissibility (H n) ∧ c.chamber_condition A

def computable_reduction_exists : Prop := ∀ [Primcodable algebraic_closure_Q_galois_stabilizer_arithmetic], computable_add_mul_on_algebraic_closure →
  ∃ R : ((algebraic_closure_Q_galois_stabilizer_arithmetic × algebraic_closure_Q_galois_stabilizer_arithmetic) × ℕ) × ℕ × ℕ → List constraint_data_type, Computable R ∧ ∀ α δ n g H,
    (∀ x ∈ R (((α, δ), n), g, H), ∃ k m, ∃ c : auxiliary_data_structure_matrix_quadratic_forms g k m, 9 ∣ k ∧ c.good_hypotheses ℚ⟮α⟯ n ∧ c.cover_structure ℚ⟮α⟯ (2 * δ) ∧
      c.good_table_structure ℚ⟮α⟯ (3 * δ) ∧ ∀ A : proper_integral_group_object_galois_stabilizer_arithmetic ℚ⟮α⟯, c.chamber_condition A → cone_lift_structure x A) ∧
    ∀ k m (c : auxiliary_data_structure_matrix_quadratic_forms g k m), 9 ∣ k → c.good_hypotheses ℚ⟮α⟯ n → c.cover_structure ℚ⟮α⟯ (2 * δ) → c.good_table_structure ℚ⟮α⟯ (3 * δ) →
      c.choice_admissibility H → ∃ x ∈ R (((α, δ), n), g, H), ∀ A : proper_integral_group_object_galois_stabilizer_arithmetic ℚ⟮α⟯, c.chamber_condition A → cone_lift_structure x A

end matrix_quadratic_forms_2
