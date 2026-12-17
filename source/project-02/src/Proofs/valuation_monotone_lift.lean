import Proofs.base_change_admissible
import Proofs.fast_growing_iterate_bounds

open NumberField Module bounded_height_framework.V.algebraic_independence_bounding

namespace bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.divisor_data

variable {g n r r' : ℕ} {ε ε' B B' : ℝ}

private theorem bound_monotone_in_Lambda (tensor_add_subgroup_closure : adelic_structure.conductor_properties_conjecture) (F : Type) [Field F] [NumberField F] (S : Set (FinitePlace F))
    (d : ℕ) (hε : ε ≤ ε') (hB : B ≤ B') : d * ((1 + ε) * (sum_log_abs_norm_places S + Real.log |(discr F : ℝ)|) + B) ≤
      d * ((1 + ε') * (sum_log_abs_norm_places S + Real.log |(discr F : ℝ)|) + B') := by
  have p := (tensor_add_subgroup_closure.1 F S S).1
  have q : 0 ≤ Real.log |(discr F : ℝ)| := by
    rw [Real.log_abs]
    exact Real.log_intCast_nonneg _
  gcongr

theorem condition_monotone_valuation_base_change_2 (tensor_add_subgroup_closure : adelic_structure.conductor_properties_conjecture) (h : uniform_height_bound_statement_height_bound_conjectures_3_3 g n r ε B) (hr : r' ≤ r) (hε : ε ≤ ε')
    (hB : B ≤ B') : uniform_height_bound_statement_height_bound_conjectures_3_3 g n r' ε' B' := fun F _ _ hF A χ S hA hχ hS => by
  obtain ⟨E, _, _, _, μ, ν, h₁, h₂, h₃, h₄⟩ := h F (hF.trans hr) A χ S hA hχ hS
  exact ⟨E, inferInstance, inferInstance, inferInstance, μ, ν, h₁, h₂, h₃, h₄.trans (bound_monotone_in_Lambda tensor_add_subgroup_closure F S _ hε hB)⟩

theorem condition_monotone_valuation_base_change_3 (tensor_add_subgroup_closure : adelic_structure.conductor_properties_conjecture) (h : height_bound_for_radical_ideals g n r ε B) (hr : r' ≤ r) (hε : ε ≤ ε')
    (hB : B ≤ B') : height_bound_for_radical_ideals g n r' ε' B' := fun F _ _ hF A I S hA h₀ hI hn hS => by
  obtain ⟨E, _, _, _, χ, μ, ν, a, b, h₁, h₂, h₃, h₄⟩ := h F (hF.trans hr) A I S hA h₀ hI hn hS
  exact ⟨E, inferInstance, inferInstance, inferInstance, χ, μ, ν, a, b, h₁, h₂, h₃,
    h₄.trans (bound_monotone_in_Lambda tensor_add_subgroup_closure F S _ hε hB)⟩

theorem lift_preserves_valuation_base_change (tensor_add_subgroup_closure : adelic_structure.conductor_properties_conjecture) (bounded_coefficient_condition : galois_correspondence_structure) {G G' : ℕ → ℕ} (hL : Lift G G')
    (h : ∀ s g n : ℕ, 0 < g → g + n ≤ s → uniform_height_bound_statement_height_bound_conjectures_3_3 g n s (1 / (s + 1)) (G s)) : bounded_growth_bound G' := by
  intro s g n pos le
  have hG := hL.1
  refine ⟨condition_monotone_valuation_base_change_2 tensor_add_subgroup_closure (h s g n pos le) le_rfl le_rfl (Nat.cast_le.2 (hL.le (i := 1) le_rfl (by norm_num))), ?_⟩
  have a : s ≤ s * n.factorial := Nat.le_mul_of_pos_right s n.factorial_pos
  have b : s * n.factorial ≤ G^[2] s :=
    hG.entropy_subadditive (hG.le_iterate_self 1 s) (hG.factorial_leq_growth (i := 0) (le_trans (Nat.le_add_left n g) le))
  have c : G (s * n.factorial) + (s * n.factorial + s * n.factorial) ≤ G' s :=
    hL.le (hG.c_plus_8_le_C (hG.iterate_bound_apply_g b) (hG.c_plus_8_le_C b b)) (by norm_num)
  refine condition_monotone_valuation_base_change_3 tensor_add_subgroup_closure (bounded_coefficient_condition g n s _ _ pos (by positivity) (div_le_one_of_le₀ (by simp) (by positivity))
    (Nat.cast_nonneg _) (condition_monotone_valuation_base_change_2 tensor_add_subgroup_closure (h _ g n pos (le.trans a)) le_rfl (ε' := 1 / (s + 1)) (by gcongr) le_rfl))
    le_rfl le_rfl ?_
  rw [mul_assoc, two_mul]
  exact_mod_cast c

theorem implies_main_conclusions (tensor_add_subgroup_closure : adelic_structure.conductor_properties_conjecture) {G : ℕ → ℕ} (h : bounded_growth_bound G) : uniform_height_bound_exists_height_bound_conjectures_3_2 ∧ height_bound_exists_height_bound_conjectures_3 := by
  constructor <;> intro g n r pos ε hε <;> obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε <;>
    have e : (1 / ((g + n + r + k : ℕ) + 1) : ℝ) ≤ ε := le_trans (by gcongr; omega) hk.le
  exacts [⟨_, condition_monotone_valuation_base_change_2 tensor_add_subgroup_closure (h _ g n pos (by omega)).1 (by omega) e le_rfl⟩,
    ⟨_, condition_monotone_valuation_base_change_3 tensor_add_subgroup_closure (h _ g n pos (by omega)).2 (by omega) e le_rfl⟩]

end bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.divisor_data
