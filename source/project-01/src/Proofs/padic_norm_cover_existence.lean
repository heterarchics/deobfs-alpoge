import Proofs.computable_enumeration
import Proofs.quadratic_form_auxiliary_data

namespace matrix_quadratic_forms_2

open ring_automorphism_lifting.K Matrix galois_stabilizer_spec NumberField IntermediateField

def padic_norm_dominance_matrix_quadratic_forms_2 (δ u : algebraic_closure_Q_galois_stabilizer_arithmetic) (v : Set algebraic_closure_Q_galois_stabilizer_arithmetic) : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : algebraic_closure_Q_galois_stabilizer_arithmetic →+* PadicAlgCl p),
  ‖ι δ‖ = 1 → ∃ z ∈ v, z ≠ 0 ∧ ‖ι u‖ ≤ ‖ι z‖

def fixed_element_under_stabilizer (K : field_structure_def) (δ z : algebraic_closure_Q_galois_stabilizer_arithmetic) : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : algebraic_closure_Q_galois_stabilizer_arithmetic →+* PadicAlgCl p) (γ : stabilizer_of_intermediate_field K),
  ‖ι δ‖ = 1 → p_adic_power_condition ι 1 γ.1 → γ.1 z = z

structure auxiliary_data_structure_matrix_quadratic_forms.cover_structure {g k m : ℕ} (c : auxiliary_data_structure_matrix_quadratic_forms g k m) (K : field_structure_def) (δ : algebraic_closure_Q_galois_stabilizer_arithmetic) : Prop where
  distance_is_little_o : ∀ a b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) 8, padic_norm_dominance_matrix_quadratic_forms_2 δ (c.evaluate_quadratic_form a) (c.evaluate_quadratic_form '' {b' | ∃ t, approximation_hypotheses_valuation_definitions.up b' = approximation_hypotheses_valuation_definitions.up b + 2 • t})
  fixed : ∀ l, ∀ a ∈ c.classes, ∀ t, approximation_hypotheses_valuation_definitions.up l = (4 * scaled_tower_exponent_bound g k) • (approximation_hypotheses_valuation_definitions.up a + k • t) →
    ∀ i j, fixed_element_under_stabilizer K δ (c.value i l / c.value j l)

def computable_cover_existence : Prop := ∀ [Primcodable algebraic_closure_Q_galois_stabilizer_arithmetic], computable_add_mul_on_algebraic_closure →
  ∃ R : ((algebraic_closure_Q_galois_stabilizer_arithmetic × algebraic_closure_Q_galois_stabilizer_arithmetic) × ℕ) × ℕ × ℕ → List constraint_data_type, Computable R ∧ ∀ α δ n g H,
    (∀ x ∈ R (((α, δ), n), g, H), ∃ k m, ∃ c : auxiliary_data_structure_matrix_quadratic_forms g k m, c.good_hypotheses ℚ⟮α⟯ n ∧ c.cover_structure ℚ⟮α⟯ δ ∧
      ∀ A : proper_integral_group_object_galois_stabilizer_arithmetic ℚ⟮α⟯, c.chamber_condition A → cone_lift_structure x A) ∧
    ∀ k m (c : auxiliary_data_structure_matrix_quadratic_forms g k m), c.good_hypotheses ℚ⟮α⟯ n → c.cover_structure ℚ⟮α⟯ δ → c.choice_admissibility H →
      ∃ x ∈ R (((α, δ), n), g, H), ∀ A : proper_integral_group_object_galois_stabilizer_arithmetic ℚ⟮α⟯, c.chamber_condition A → cone_lift_structure x A

end matrix_quadratic_forms_2
