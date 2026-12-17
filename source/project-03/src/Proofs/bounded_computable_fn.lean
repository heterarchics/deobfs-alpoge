import Proofs.factorial_product_bounds
import Proofs.bounded_computability_hierarchy

namespace matrix_quadratic_forms

open multivariable_power_series_bounds

variable {α : Type} [Primcodable α] {s x y : α → ℕ} {i : ℕ}

private theorem bounded_computable_fn.sequence_selector_def (hx : bounded_computable_fn s i x) : (bounded_computable_fn s (i + 4) fun a => four_times_factorial_power_bound (x a)) ∧
    (bounded_computable_fn s (i + 8) fun a => complexity_bound_B (x a)) ∧ bounded_computable_fn s (i + 14) fun a => auxiliary_degree_bound_multivariable_power_series_bounds (x a) := by
  unfold four_times_factorial_power_bound def_factorial_power_bound auxiliary_degree_bound_multivariable_power_series_bounds iterated_complexity_bound complexity_bound_B
  refine ⟨?_, ?_, ?_⟩ <;>
  repeat' first
    | exact .const (by decide)
    | exact hx.mono (by omega)
    | with_reducible first | apply bounded_computable_fn.add | apply bounded_computable_fn.mul | apply bounded_computable_fn.pow | apply bounded_computable_fn.computable_factorial_computable_function_closure_5

private theorem bounded_computable_fn.complexity_bound_gN (hx : bounded_computable_fn s i x) (hy : bounded_computable_fn s i y) :
    bounded_computable_fn s (i + 20) fun a => complexity_bound_gN (x a) (y a) := by
  unfold matrix_quadratic_forms.complexity_bound_gN explicit_nonzero_constant
  repeat' first
    | exact .const (by decide)
    | exact hx.mono (by omega)
    | exact hy.mono (by omega)
    | with_reducible first | apply bounded_computable_fn.add | apply bounded_computable_fn.mul | apply bounded_computable_fn.pow | apply bounded_computable_fn.computable_factorial_computable_function_closure_5

private theorem bounded_computable_fn.composite_bound_g_M (hx : bounded_computable_fn s i x) (hy : bounded_computable_fn s i y) :
    bounded_computable_fn s (i + 25) fun a => composite_bound_g_M (x a) (y a) := by
  unfold matrix_quadratic_forms.composite_bound_g_M exponential_bound_multivariable_power_series_bounds
  repeat' first
    | exact .const (by decide)
    | exact hx.mono (by omega)
    | exact (hx.complexity_bound_gN hy).mono (by omega)
    | with_reducible first | apply bounded_computable_fn.add | apply bounded_computable_fn.mul | apply bounded_computable_fn.pow

theorem identity_satisfies_at_4 : bounded_computable_fn id 4 four_times_factorial_power_bound := (bounded_computable_fn.pair_def .id fun _ => le_rfl).sequence_selector_def.1

theorem addition_satisfies_at_42 : bounded_computable_fn (fun p : ℕ × ℕ => p.1 + p.2) 42 fun p => factorial_of_bound p.1 p.2 := by
  have hx : bounded_computable_fn (fun p : ℕ × ℕ => p.1 + p.2) 0 fun p => p.1 := .pair_def .fst fun _ => le_self_add
  have hy : bounded_computable_fn (fun p : ℕ × ℕ => p.1 + p.2) 0 fun p => p.2 := .pair_def .snd fun _ => le_add_self
  obtain ⟨-, degree, size⟩ := (hx.composite_bound_g_M hy).sequence_selector_def
  unfold factorial_of_bound exponential_product_bound_matrix_quadratic_forms
  generalize composite_bound_g_M = B, complexity_bound_B = u, auxiliary_degree_bound_multivariable_power_series_bounds = v at degree size ⊢
  repeat' first
    | exact .const (by decide)
    | exact hx.mono (by omega)
    | exact hy.mono (by omega)
    | exact degree.mono (by omega)
    | exact size.mono (by omega)
    | with_reducible first | apply bounded_computable_fn.add | apply bounded_computable_fn.mul | apply bounded_computable_fn.pow | apply bounded_computable_fn.computable_factorial_computable_function_closure_5

end matrix_quadratic_forms
