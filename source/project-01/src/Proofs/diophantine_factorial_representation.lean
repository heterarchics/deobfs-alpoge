import Proofs.lattice_height_factorial_bound
import Proofs.isogeny_correspondence_curves
import Proofs.quadratic_form_congruence

namespace matrix_quadratic_forms_2

variable {β D S : ℕ → ℕ}

theorem diophantine_representation_from_factorial_bound (h : ∀ n, bounded_finrank_property_transfer (β n) n fun F => trace_pairing_representative F.complex (D n).factorial) :
    period_matrix_condition β fun n k => bounding_function_t_matrix_quadratic_forms_3 (D n + k + 2 * β n) := by
  intro n k K _ A e g F hb hg hK good B F' χ E E' _ hE h_k_exists_2 inv inv' iso
  have d : k.factorial ∣ (D n + k + 2 * β n).factorial := Nat.factorial_dvd_factorial (le_add_right le_add_self)
  exact iso.isomorphic_forms_with_pos_semidef_bound F F' (le_add_left (Nat.mul_le_mul_left 2 hg)) ((h n K A e g F hb hg hK good).val_aeval_dvd
    (Nat.factorial_dvd_factorial (le_add_right le_self_add))) (hE.val_aeval_dvd d) (h_k_exists_2.val_aeval_dvd d) inv inv'

theorem computable_diophantine_representation_exists (hβ : Computable β) (b : computable_complex_factorial_bound β) : ∃ H, Computable₂ H ∧ period_matrix_condition β H := by
  obtain ⟨D, hD, b⟩ := b
  exact ⟨fun n k => bounding_function_t_matrix_quadratic_forms_3 (D n + k + 2 * β n), bounding_function_computable_matrix_quadratic_forms_3.comp (by fun_prop),
    diophantine_representation_from_factorial_bound fun n K _ A e g F hb hg hK good => (b n K A e g F hb hg hK good).1⟩

namespace factorial_growth_bounds_and_computability

def diophantine_formula_with_offset (b S k : ℕ) : ℕ := bounding_function_t_matrix_quadratic_forms_3 (composite_factorial_power_auxiliary (S + 16 * b) + k + 2 * b)

theorem diophantine_representation_via_shifted_formula (s : ∀ n, existence_property_with_lattice_matrix (β n) n (S n)) : period_matrix_condition β fun n k => diophantine_formula_with_offset (β n) (S n) k :=
  diophantine_representation_from_factorial_bound (D := fun n => composite_factorial_power_auxiliary (S n + 16 * β n)) fun n K _ A e g F hb hg hK good =>
    ((s n).complex_factorial_existence le_rfl K A e g F hb hg hK good).1

end factorial_growth_bounds_and_computability

end matrix_quadratic_forms_2
