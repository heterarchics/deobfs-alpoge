import Proofs.transcendence_error_bounds_2
import Proofs.main_existence
import Proofs.degree_bound_growth_iterate
import Proofs.polynomial_degree_bounds_3

namespace bounded_height_framework.transcendence_degree_height_bounds
open diophantine_approximation_height_bounds NumberField Module bounded_height_framework.V bounded_height_framework.height_bound_valuation_framework bounded_height_framework.height_bound_counting_lift.error_bound_with_log_factor

theorem element_from_collection_is_good {P : Pair} {m k t N : ℕ} {u : Fin t → P.K} {f : Fin N → P.K}
    (h : height_bound_counting_lift.valuation_subring_divisibility_condition P m k u f) (i : Fin N) : valuation_ring_condition_height_bound_valuation_framework P m k (f i) := fun O b hO hx =>
  have ⟨I, h₁, h₂, h₃⟩ := h O b (fun q => hO.1 q) hx
  ⟨u ∘ I, h₁, h₂ i, h₃⟩

theorem pair_property_implies_good {P : Pair} {m k : ℕ} {f : P.K} (h : P.decomposition_property m k f) :
    valuation_ring_condition_height_bound_valuation_framework P m k f :=
  have ⟨_, _, _, _, _, _, _, hu⟩ := height_bound_counting_lift.main_theorem_3 P m k 1 (fun _ => f) fun _ => h
  element_from_collection_is_good hu 0

theorem main_result_transcendence_degree_height_bounds_3 {B : ℕ → ℕ}
    (h : main_error_bound_statement_transcendence_degree_height_bounds (fun g _ => B g) fun g d L => error_bound_formula (B g) d L) : extended_scheme_height_properties.property_v_valuation_ring_extension := by
  refine extended_scheme_height_properties.height_bound_implies_conclusion_main (fun b => ∑ g ∈ Finset.range (b + 1), B g * (b + 1) ^ B g) ?_
  have le : ∀ g b, g ≤ b → B g * (b + 1) ^ B g ≤ ∑ g ∈ Finset.range (b + 1), B g * (b + 1) ^ B g := fun g b hg =>
    Finset.single_le_sum (f := fun g => B g * (b + 1) ^ B g) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hg))
  intro g k _ _ θ V b hb n m T f w t hθ hg ht hw hf h_det_norm_lower_bound F _ _ _ x hx hxb
  refine (h g k θ V b hb n m T f hθ hg ht hw hf h_det_norm_lower_bound F x hx hxb).imp
    (eval_vanishes_monotone ((Nat.le_mul_of_pos_right _ (by positivity)).trans (le g g le_rfl))) fun h => h.trans ?_
  have hL := log_discriminant_nonneg_height_bound_growth_estimates F
  have hd : (1 : ℝ) ≤ finrank ℚ F := Nat.one_le_cast.2 finrank_pos
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (le g _ (Nat.le_add_right g _))) (by positivity))
  generalize finrank ℚ F = d at hd ⊢
  generalize Real.log |(discr F : ℝ)| = L at hL ⊢
  have hg₀ : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have h₁ : (1 + Real.log d) ^ B g ≤ (g + d + 1 : ℝ) ^ B g :=
    pow_le_pow_left₀ (add_nonneg zero_le_one (Real.log_nonneg hd))
      (by have := Real.log_le_self (zero_le_one.trans hd); linarith) _
  have h₂ : L / d ≤ (g + d + 1 : ℝ) ^ B g * L :=
    (div_le_self hL hd).trans (le_mul_of_one_le_left hL (one_le_pow₀ (by linarith)))
  simp only [error_bound_formula]
  push_cast
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)

end bounded_height_framework.transcendence_degree_height_bounds
