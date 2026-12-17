module
public import Proofs.algebraic_height_bounds_4
public import Proofs.bezout_degree_bound

@[expose] public section

namespace valuation_height_bounds_4.algebraic_height_bounds

open NumberField Polynomial diophantine_approximation_height_bounds bounded_height_framework.V.algebraic_independence_bounding

variable {F : Type} [Field F] [NumberField F]

private theorem coprime_degree_bound_zero (g : ℕ) : poly_height_bounded_by g (0 : F[X]) :=
  ⟨by simp, fun _ => by simp⟩

private theorem coprime_degree_bound_one (g : ℕ) : poly_height_bounded_by g (1 : F[X]) :=
  ⟨by simp, fun k => by rw [coeff_one]; split_ifs <;> simp⟩

private theorem bezout_bounded_degree {K : Type} [Field K] {A B : K[X]} {g : ℕ}
    (hA : A.natDegree ≤ g) (hB : B.natDegree ≤ g) (h : IsCoprime A B) :
    ∃ u v : K[X], u.natDegree ≤ g ∧ v.natDegree ≤ g ∧ u * A + v * B = 1 := by
  have hmax := max_le hA hB
  rcases Nat.eq_zero_or_pos (max A.natDegree B.natDegree) with h0 | hn
  · have h_poly_coeff_nonneg : A.natDegree = 0 := Nat.eq_zero_of_le_zero (h0 ▸ le_max_left _ _)
    have hB0 : B.natDegree = 0 := Nat.eq_zero_of_le_zero (h0 ▸ le_max_right _ _)
    obtain ⟨u₀, v₀, huv⟩ := h
    rw [eq_C_of_natDegree_eq_zero h_poly_coeff_nonneg, eq_C_of_natDegree_eq_zero hB0] at huv ⊢
    refine ⟨C (u₀.coeff 0), C (v₀.coeff 0), by simp, by simp, ?_⟩
    have h₀ := congr_arg (coeff · 0) huv
    simp only [coeff_add, coeff_mul_C, coeff_one_zero] at h₀
    rw [← C_mul, ← C_mul, ← C_add, h₀, C_1]
  · obtain ⟨u, v, huv, hu, boolean_component_weight⟩ := valuation_height_bounds_4.valuation_log_height_conjectures.bezout_degree_bound_main K A B _ h hn rfl
    exact ⟨u, v, hu.trans (by omega), boolean_component_weight.trans (by omega), huv⟩

theorem main_result_71 : lift_implies_coprime_and_quotient_height := by
  intro G G' hL hC
  have hG (g : ℕ) : G g ≤ G' g := hL.le (i := 1) le_rfl (by norm_num)
  refine ⟨fun g F _ _ A B hA hB hAB => ?_, fun g F _ _ A q h_poly_coeff_nonneg hA h_a_le_bound => ?_⟩
  · obtain ⟨u₀, v₀, h_u0_le_u, hv₀, h₀⟩ := bezout_bounded_degree hA.1 hB.1 hAB
    obtain ⟨u, v, -, -, hu, boolean_component_weight, h⟩ :=
      hC g g F A B 1 le_rfl hA hB (coprime_degree_bound_one g) ⟨u₀, v₀, h_u0_le_u, hv₀, h₀⟩
    exact ⟨u, v, hu.mono (hG g), boolean_component_weight.mono (hG g), h⟩
  · have hq : q.natDegree ≤ g := by
      rcases eq_or_ne q 0 with rfl | zero_character_bounded_denominator
      · simp
      · have := h_a_le_bound.1
        rw [natDegree_mul h_poly_coeff_nonneg zero_character_bounded_denominator] at this
        omega
    obtain ⟨u, v, -, -, hu, -, h⟩ := hC g q.natDegree F A 0 (A * q) hq hA (coprime_degree_bound_zero g) h_a_le_bound
      ⟨q, 0, le_rfl, by simp, by ring⟩
    rw [mul_zero, add_zero, mul_comm] at h
    obtain rfl := mul_left_cancel₀ h_poly_coeff_nonneg h
    exact hu.mono (hG g)

end valuation_height_bounds_4.algebraic_height_bounds
