module
public import Proofs.operator_submodule_decomposition

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_framework.witt_approximation_core
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

namespace real_quadratic_bound

theorem real_linear_quadratic_bound {m : ℕ} {x : ℝ} (hx : x ≤ 2 * (2 * (m : ℝ)) + 1 + 2) :
    2 * ((m : ℝ) + 1) * x ≤ 8 * ((m : ℝ) + 1) ^ 2 := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have := mul_le_mul_of_nonneg_left hx (by positivity : (0 : ℝ) ≤ 2 * ((m : ℝ) + 1))
  nlinarith

end real_quadratic_bound

theorem opaque_composition_statement : ∀ (_ : differential_shift_bound) (_ : ghost_component_weight), real_quadratic_bound := by
  intro hD hI q s m l κ hm hκ p _ K _ _ _ θ r _ hr hp
  obtain ⟨P, hP0, hP⟩ := hm p K θ r (8 * (m + 1) ^ 2) hr (by nlinarith)
  obtain ⟨P₁, γ, h0, h1, hγ⟩ := hI p K m q θ r _ _ _ P hP hP0
  have h_log_deriv_mem : γ ≤ (2 * (8 * (m + 1) ^ 2 * (l + s)) : ℕ) := by
    obtain ⟨a, ha⟩ := support_nonempty.2 h0
    have := mem_closed_sublevel_iff.1 (Submodule.mem_inf.1 h1).1 a ha
    rw [mem_valuation_set_iff_val_eq.1 hγ a ha] at this
    push_cast at this ⊢
    exact this
  obtain ⟨h, δ, height_bound_with_discriminant_height_and_lattice_definitions, hh, hδ, h_remaining⟩ := hκ p hp K P₁ γ h0 hγ h_log_deriv_mem
  refine ⟨h, δ, height_bound_with_discriminant_height_and_lattice_definitions, hh, hδ, ?_⟩
  refine Submodule.span_mono ?_ (filtration_membership_span_decomposition hγ (algebra_map_homogeneous_degree_bound (fun _ => Nat.succ_pos m) hh) h_remaining)
  rintro _ ⟨I, hIc, A, hA, rfl⟩
  refine ⟨_, ?_, A, hA, rfl⟩
  have h_mem_ideal_3 := hD p K m q θ r _ _ _ P₁ I h1 (by
    push_cast at hIc ⊢
    exact real_quadratic_bound.real_linear_quadratic_bound hIc)
  simpa using h_mem_ideal_3

end bounded_height_framework.height_bound_framework.witt_approximation_core
