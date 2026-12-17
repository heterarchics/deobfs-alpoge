import Proofs.computable_integral_elements
import Proofs.computable_lattice_bounds

namespace matrix_quadratic_forms_2

open Matrix galois_stabilizer_spec NumberField IntermediateField

def good_ring_def (R : (algebraic_closure_Q_galois_stabilizer_arithmetic × algebraic_closure_Q_galois_stabilizer_arithmetic) × ℕ → List constraint_data_type) (b : ℕ) : Prop := computable_integral_element_list R b ∧
  ∀ (α δ : algebraic_closure_Q_galois_stabilizer_arithmetic) [NumberField ℚ⟮α⟯], Module.finrank ℚ ℚ⟮α⟯ ≤ b → δ ∈ ℚ⟮α⟯ → δ ≠ 0 → IsIntegral ℤ δ →
    (R ((α, δ), b)).Pairwise fun x y => ∀ A B : proper_integral_group_object_galois_stabilizer_arithmetic ℚ⟮α⟯, cone_lift_structure x A → cone_lift_structure y B → ¬ isomorphic_divisor_classes A B

def computable_enumeration_existence : Prop := ∀ [Primcodable algebraic_closure_Q_galois_stabilizer_arithmetic], computable_add_mul_on_algebraic_closure →
  (elimination_height_bounds.height_bound_system → ∀ b, ∃ R, Computable R ∧ good_ring_def R b) ∧
    (elimination_height_bounds.exists_computable_pair_relation_with_computability → ∃ R, Computable R ∧ ∀ b, good_ring_def R b)

variable (β : ℕ → ℕ)

def computable_isomorphism_witness : Prop := ∃ H : ℕ → ℕ → ℕ, Computable₂ H ∧ ∀ n k, bounded_finrank_property_transfer (β n) n fun {K A e g} F =>
  ∀ (B : proper_integral_group_object_galois_stabilizer_arithmetic K) (F' : abelian_variety_multiplicative_structure B e g) χ E E', cyclotomic_character_action χ → polarization_condition_matrix_quadratic_forms_2 F.complex E k.factorial →
    polarization_condition_matrix_quadratic_forms_2 F'.complex E' k.factorial → (∀ s, modular_polarization_relation (F.law s) (χ s) E E) →
    (∀ s, modular_polarization_relation (F'.law s) (χ s) E' E') → isomorphic_divisor_classes A B → ∃ a : Matrix (frobenius_energy_measure g) (frobenius_energy_measure g) ℤ, IsUnit a ∧
      intertwining_matrix F.complex F'.complex a ∧ (∀ s, galois_theta_compatibility (F.law s) (F'.law s) a a) ∧
        (F.complexᵀ * (H n k • E - aᵀ * E' * a).map ((↑) : ℤ → ℝ)).PosSemidef

def computable_isomorphism_decider [Primcodable algebraic_closure_Q_galois_stabilizer_arithmetic] : Prop := ∃ T : (algebraic_closure_Q_galois_stabilizer_arithmetic × ℕ) × constraint_data_type × constraint_data_type → Bool, Computable T ∧
  ∀ (α : algebraic_closure_Q_galois_stabilizer_arithmetic) (n : ℕ) [NumberField ℚ⟮α⟯] x y (A B : proper_integral_group_object_galois_stabilizer_arithmetic ℚ⟮α⟯), 2 ≤ n → Module.finrank ℚ ℚ⟮α⟯ ≤ min (β n) n →
    (discr ℚ⟮α⟯).natAbs ≤ n → bounded_rank_property (β n) n A → bounded_rank_property (β n) n B → cone_lift_structure x A → cone_lift_structure y B →
      (T ((α, n), x, y) = true ↔ isomorphic_divisor_classes A B)

end matrix_quadratic_forms_2
