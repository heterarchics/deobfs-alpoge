import Proofs.growth_bound_functions
import Proofs.bounded_computable_fn

namespace matrix_quadratic_forms_2

private theorem identity_bound : bounded_computable_fn id 4 g_function_bound :=
  have h : bounded_computable_fn id 0 fun g : ℕ => g := .lift_to_extended_index .id fun _ => le_rfl
  have h₁ := h.add (.const (c := 1) (by decide))
  .mul (h₁.mono (by decide)) (.pow (h₁.mul (.const (by decide))) (h.mono (by decide)))

private theorem sum_bound_matrix_quadratic_forms :
    bounded_computable_fn (fun x : ℕ × ℕ × ℕ => x.1 + x.2.1 + x.2.2) 1 fun x => product_nk x.1 x.2.1 x.2.2 :=
  .mul (.lift_to_extended_index (number_field_discriminant_height_bounds.prime_ideal_containment_set.computable_fst_computable_function_closure_5 .snd) fun _ => by omega) (.lift_to_extended_index (number_field_discriminant_height_bounds.prime_ideal_containment_set.snd .snd) fun _ => by omega)

theorem computability_bundle : Computable g_function_bound ∧ (Computable fun x : ℕ × ℕ × ℕ => product_nk x.1 x.2.1 x.2.2) ∧
    Computable four_times_factorial_power_bound ∧ Computable₂ factorial_of_bound :=
  ⟨identity_bound.1, sum_bound_matrix_quadratic_forms.1, identity_satisfies_at_4.1, addition_satisfies_at_42.1⟩

theorem ackermann_upper_bounds {r : ℕ} (hr : 5 ≤ r) : (∀ g, g_function_bound g ≤ ack r (g + 5)) ∧
    (∀ g N k, product_nk g N k ≤ ack r (g + N + k + 5)) ∧ (∀ g, four_times_factorial_power_bound g ≤ ack r (g + 5)) ∧
    ∀ g M, factorial_of_bound g M ≤ ack r (g + M + 5) :=
  ⟨fun g => (identity_bound.ack5_bound_at_level_250 (by decide) g).trans (ack_mono_left _ hr),
    fun g N k => (sum_bound_matrix_quadratic_forms.ack5_bound_at_level_250 (by decide) (g, N, k)).trans (ack_mono_left _ hr),
    fun g => (identity_satisfies_at_4.ack5_bound_at_level_250 (by decide) g).trans (ack_mono_left _ hr),
    fun g M => (addition_satisfies_at_42.ack5_bound_at_level_250 (by decide) (g, M)).trans (ack_mono_left _ hr)⟩

end matrix_quadratic_forms_2
