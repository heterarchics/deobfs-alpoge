import Proofs.discriminant_exp_bounds
import Proofs.division_approximation_transfer

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open NumberField Module
open scoped nonZeroDivisors

variable {F : Type} [Field F] [NumberField F]

theorem ideal_generator_bound (x z : 𝓞 F) (hx : x ≠ 0)
    (hI : (Ideal.absNorm (Ideal.span {z, x}) : ℝ) ≤ (3 * approximation_constant F) ^ finrank ℚ F) :
    ∃ m₀ u₁ sum_problem_instance_parameters : 𝓞 F, m₀ ≠ 0 ∧ m₀ = u₁ * x + sum_problem_instance_parameters * z ∧
      ∀ w : InfinitePlace F, w (m₀ : F) ≤ 9 * approximation_constant F ^ 2 ∧ w (sum_problem_instance_parameters : F) ≤ approximation_constant F * w (x : F) := by
  classical
  have hμ : 0 < approximation_constant F := lt_of_lt_of_le two_pos house_degree_at_least_two
  have hI0 : Ideal.span {z, x} ≠ ⊥ := by
    intro h0; rw [Ideal.span_eq_bot] at h0; exact hx (h0 x (by simp))
  have h_finite_int_field : (Ideal.span {z, x} : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 := by
    rw [Ne, FractionalIdeal.coeIdeal_eq_zero]; exact hI0
  obtain ⟨u, hu, hb⟩ := bounded_approximation_secondary_result F (Ideal.span {z, x} : FractionalIdeal (𝓞 F)⁰ F) (fun _ => 3 * approximation_constant F)
    h_finite_int_field (fun _ => by positivity) (by
      rw [FractionalIdeal.coeIdeal_absNorm, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
      push_cast; exact hI)
  obtain ⟨m₀, hm, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 hu
  have hm0 : m₀ ≠ 0 := by
    intro h0
    obtain ⟨h1, -⟩ := hb (Classical.arbitrary _)
    rw [h0] at h1
    simp at h1
    nlinarith
  obtain ⟨c₁, c₂, hc⟩ := Ideal.mem_span_pair.1 hm
  obtain ⟨c, h_aeval_eq_submodule⟩ := division_approximation_from_opaque F c₁ x hx
  refine ⟨m₀, c₂ + c * z, c₁ - c * x, hm0, by rw [← hc]; ring, fun w => ⟨?_, h_aeval_eq_submodule w⟩⟩
  have := (hb w).2
  have e : (3 * approximation_constant F * (3 * approximation_constant F)) = 9 * approximation_constant F ^ 2 := by ring
  rw [e] at this
  exact this

end bounded_height_framework.algebraic_number_theory_minkowski
