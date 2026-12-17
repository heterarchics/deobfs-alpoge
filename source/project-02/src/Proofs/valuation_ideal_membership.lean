import Proofs.main_approximation_frame

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.main_approximation_theorem

open Module reduced_basis_valuation NumberField special_subvariety_dynamical_conjectures Polynomial Val
open scoped NNReal Classical

private theorem valuation_ideal_membership_bound_main_approximation_theorem {K : Type} [Field K] [Algebra dual_algebraic_closure_Q K] {β : Valuation dual_algebraic_closure_Q ℝ≥0} {μ : Valuation K ℝ≥0}
    (h : ∀ a, μ (algebraMap dual_algebraic_closure_Q K a) = β a) {A : Set K} {y : ℝ≥0} (hy : y ≠ 0) (z : K) (hA : ∀ a ∈ A, μ (z * a) < y)
    {φ : K} (hφ : φ ∈ bounded_hull (weight_function_sieve_bilinear_intersection_axioms β) A) : μ (z * φ) < y := by
  obtain ⟨n, c, q, h1, rfl⟩ := hφ
  rw [Finset.mul_sum]
  refine μ.map_sum_lt hy fun i _ => ?_
  rw [mul_smul_comm, Algebra.smul_def, map_mul, h]
  exact (mul_le_of_le_one_left' (mod_cast (h1 i).2)).trans_lt (hA _ (h1 i).1)

theorem finiteness_conditional_main_approximation_theorem_3 : finiteness_conditional_main_approximation_theorem_2 := by
  rintro T hF K _ _ _ X s b hb β g ν n₀ _ G q hn ⟨m, rfl⟩ hq hG η ⟨h1, h2⟩
  have cs : ∀ {c ρ μ}, 0 < ρ → local_data_structure_discriminant_height_main β X.x c ρ μ → ∀ a, μ (algebraMap dual_algebraic_closure_Q K a) = β a := fun {c ρ μ} hρ hμ a => by
    have := hμ (C a)
    rw [aeval_C, (T.poly dual_algebraic_closure_Q β c ρ hρ).const] at this
    exact_mod_cast this
  have period_matrix_col0 : 2 * n₀ + (2 * m + 1) - 1 = 2 * (n₀ + m) := by omega
  have between_points_inequality : 2 * n₀ + (2 * m + 1) - 1 ∈ weight_set n₀ (2 * m + 1) := by
    simp only [weight_set, Finset.mem_insert, true_or, or_true]
  have r2 : η ∈ X.R 2 0 := by
    obtain ⟨n, c, e, h, rfl⟩ := h1
    exact (hG.of_target 2 (by simp [weight_set])).1.le (sum_mem fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span (h i).1))
  have lo : ∀ c, ∀ ρ > 0, ∀ μ, local_data_structure_discriminant_height_main β X.x c ρ μ → μ η * ρ ^ 2 ≤ 1 := fun c ρ hρ μ hμ => by
    lift ρ to ℝ≥0 using hρ.le
    have p : 0 < ρ ^ 2 := pow_pos hρ 2
    have : μ η ≤ 1 / ρ ^ 2 := le_of_forall_gt fun y hy => one_mul η ▸ valuation_ideal_membership_bound_main_approximation_theorem (cs hρ hμ) (zero_le.trans_lt hy).ne' 1 (by
      rintro _ ⟨j, rfl⟩
      rw [one_mul]
      exact lt_of_le_of_lt ((le_div_iff₀ p).mpr (mod_cast hG.low 2 (by simp [weight_set]) j c ρ hρ μ hμ)) hy) h1
    exact_mod_cast (le_div_iff₀ p).mp this
  have real_inequality_convexity : η ^ (n₀ + m) ∈ X.R (2 * n₀ + (2 * m + 1) - 1 : ℕ) 0 := period_matrix_col0 ▸ (hF K X).2.1 2 _ η r2
  obtain ⟨n1, shift_two_2⟩ := hG.of_target _ between_points_inequality
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun dual_algebraic_closure_Q).mp (n1.ge real_inequality_convexity)
  have t1 : pairwise_sup_bound (weight_function_sieve_bilinear_intersection_axioms β) X b (2 * n₀ + (2 * m + 1) - 1) (η ^ (n₀ + m)) ≤ 1 := Real.iSup_le (fun π => by
    rcases (β (b π.1 - b π.2)).coe_nonneg.eq_or_lt with h | h
    · rw [g_image_finset, show weight_function_sieve_bilinear_intersection_axioms β (b π.1 - b π.2) = 0 from h.symm, zero_div, zero_pow (by omega), mul_zero]
      exact zero_le_one
    · obtain ⟨μ, m1, double_poly_map⟩ := T.valuation_upper_bound dual_algebraic_closure_Q K X s b hb β _ _ real_inequality_convexity (b π.1) _ h
      refine double_poly_map.trans ?_
      rw [period_matrix_col0, map_pow, NNReal.coe_pow, pow_mul, ← mul_pow]
      exact pow_le_one₀ (by positivity) (lo _ _ h μ m1)) zero_le_one
  have c1 : η ^ (n₀ + m) ∈ bounded_hull (weight_function_sieve_bilinear_intersection_axioms β) (.range (G (2 * n₀ + (2 * m + 1) - 1))) := ⟨_, a, _, fun i => ⟨⟨i, rfl⟩, by
    have := (le_ciSup (Finite.bddAbove_range fun i => weight_function_sieve_bilinear_intersection_axioms β (a i)) i).trans (shift_two_2 a).1
    rw [ha, Real.exp_zero, one_mul] at this
    exact this.trans t1⟩, ha.symm⟩
  refine ⟨r2, fun i => ?_⟩
  obtain ⟨Z, morphism_evaluation_at_points⟩ := hG.thin i
  refine Z.finite_toSet.subset fun ρ ⟨hρ, h⟩ => by_contra fun hz => h.not_gt ?_
  obtain ⟨μ, m1, double_poly_map⟩ := T.valuation_upper_bound dual_algebraic_closure_Q K X s b hb β 2 η r2 (b i) ρ hρ
  obtain ⟨derivation_pair_in_closure, total_scale⟩ := morphism_evaluation_at_points ρ hρ hz μ m1
  have l1 := fun w hw j => hG.low w hw j _ ρ hρ μ m1
  lift ρ to ℝ≥0 using hρ.le
  have p : 0 < ρ ^ (2 * (n₀ + m + 1)) := pow_pos hρ _
  have residual_vector := (one_div_pos.mpr p).ne'
  have k := valuation_ideal_membership_bound_main_approximation_theorem (cs hρ m1) residual_vector η (by
    rintro _ ⟨j, rfl⟩
    refine one_mul (η * _) ▸ valuation_ideal_membership_bound_main_approximation_theorem (cs hρ m1) residual_vector 1 ?_ (h2 j)
    rintro _ ((⟨i, i', l, rfl⟩ | ⟨i, l, hi, rfl⟩) | ⟨i, rfl⟩) <;>
      simp only [one_mul, lt_div_iff₀ p, Algebra.smul_def, map_mul, cs hρ m1, ← NNReal.coe_lt_coe] <;> push_cast
    · exact lt_of_eq_of_lt (by ring) (mul_lt_one_of_nonneg_of_lt_one_left (by positivity)
        (derivation_pair_in_closure n₀ (by simp [weight_set]) i i') (l1 (2 * m + 1) (by simp [weight_set]) l))
    · refine lt_of_eq_of_lt ?_ (mul_lt_one_of_nonneg_of_lt_one_left (by positivity) (total_scale i hi)
        (l1 _ between_points_inequality l))
      rw [show (ρ : ℝ) ^ (2 * n₀ + (2 * m + 1) - 1) = ρ ^ (2 * (n₀ + m)) by rw [period_matrix_col0]]
      ring
    · exact lt_of_eq_of_lt (by ring) (mul_lt_one_of_nonneg_of_lt_one_left (β q).coe_nonneg hq
        (l1 (2 * n₀ + (2 * m + 1) + 1) (by simp [weight_set]) i))) c1
  rw [lt_div_iff₀ p, ← pow_succ', map_pow, pow_mul, ← mul_pow, pow_lt_one_iff (by omega)] at k
  exact double_poly_map.trans_lt (mod_cast k)

end bounded_height_framework.scheme_height_bounds.main_approximation_theorem
