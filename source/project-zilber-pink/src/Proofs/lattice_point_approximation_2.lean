import Proofs.orthogonal_projection_complement
import Proofs.gram_schmidt_rho_bound
import Proofs.gram_schmidt_approximation

namespace bounded_height_framework.algebraic_number_theory_minkowski
open scoped InnerProductSpace
open InnerProductSpace Submodule

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]


theorem approximation_by_lattice_point {d : ℕ} (b : Fin d → E) (hb : LinearIndependent ℝ b) (ρ : ℝ)
    (hρ : ∀ y ∈ span ℝ (Set.range b), y ≠ 0 → integer_inner_product (span ℤ (Set.range b)) y → 1 ≤ ρ * ‖y‖) :
    ∀ x ∈ span ℝ (Set.range b), ∃ u ∈ span ℤ (Set.range b), ‖x - u‖ ≤ d * √d * ρ / 2 := by
  intro x hx
  obtain ⟨b', hb', span_eq_ker_map, main_result_component⟩ := main_instance_or_result E d b hb
  have h_span_eq_3 : span ℝ (Set.range b') = span ℝ (Set.range b) := by
    rw [← Submodule.span_span_of_tower ℤ ℝ (Set.range b'), span_eq_ker_map, Submodule.span_span_of_tower]
  have h_one_le_rho_2 : ∀ y ∈ span ℝ (Set.range b'), y ≠ 0 → integer_inner_product (span ℤ (Set.range b')) y → 1 ≤ ρ * ‖y‖ := by
    rw [h_span_eq_3, span_eq_ker_map]
    exact hρ
  have hgs := gram_schmidt_bound_via_rho_unconditional E d b' ρ hb' main_result_component h_one_le_rho_2
  obtain ⟨u, hu, hxu⟩ := lattice_approximation_bound_holds E d b' hb' x (by rw [h_span_eq_3]; exact hx)
  refine ⟨u, by rw [← span_eq_ker_map]; exact hu, ?_⟩
  have hc : 0 ≤ (d : ℝ) * ρ := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    · exact (norm_nonneg _).trans (hgs ⟨0, hd⟩)
  have hsum : ∑ i, ‖gramSchmidt ℝ b' i‖ ^ 2 ≤ d * ((d : ℝ) * ρ) ^ 2 := by
    calc ∑ i, ‖gramSchmidt ℝ b' i‖ ^ 2 ≤ ∑ _i : Fin d, ((d : ℝ) * ρ) ^ 2 :=
          Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hgs i) 2
      _ = d * ((d : ℝ) * ρ) ^ 2 := by simp
  have hR : 0 ≤ (d : ℝ) * √d * ρ / 2 := by
    nlinarith [mul_nonneg (Real.sqrt_nonneg (d : ℝ)) hc]
  rw [← pow_le_pow_iff_left₀ (norm_nonneg _) hR two_ne_zero]
  have hsq : (√(d : ℝ)) ^ 2 = d := Real.sq_sqrt (Nat.cast_nonneg d)
  calc ‖x - u‖ ^ 2 ≤ (∑ i, ‖gramSchmidt ℝ b' i‖ ^ 2) / 4 := hxu
    _ ≤ d * ((d : ℝ) * ρ) ^ 2 / 4 := by gcongr
    _ = ((d : ℝ) * √d * ρ / 2) ^ 2 := by rw [div_pow, mul_pow, mul_pow, mul_pow, hsq]; ring

end bounded_height_framework.algebraic_number_theory_minkowski
