import Proofs.braid_monodromy_axioms
import Proofs.automorphism_root_ordering
import Proofs.monotone_column_partition
import Proofs.iterated_divided_difference

noncomputable section

open Set Filter Topology Metric Polynomial Equiv

namespace bounded_height_framework.height_bound_conjectures_2.root_continuation_monodromy
open Order group_cocycle_and_valuation_axioms Complex

private theorem periodic_function_factorization (hH : braid_group_monodromy_axiom) {d : ℕ} (R : braid_monodromy_data d) (x : ℝ × ℝ → finite_dg_structure d) (hx : Continuous x)
    (h₁ : Function.Periodic x (2 * Real.pi, 0)) (h₂ : Function.Periodic x (0, 2 * Real.pi))
    (g : MulAut (Order.involution_group d)) (hg : monodromy_around_circle R.K (fun θ => x (θ, θ)) g) :
    ∃ g₁ g₂, monodromy_around_circle R.K (fun θ => x (θ, 0)) g₁ ∧ monodromy_around_circle R.K (fun θ => x (0, θ)) g₂ ∧ g = g₂ * g₁ := by
  have H := hH (finite_dg_structure d) (MulAut (Order.involution_group d)) R.K R.cocycle
  obtain ⟨g₁, hg₁⟩ := (H.1 (fun θ => x (θ, 0)) (hx.comp (by fun_prop))).1.exists
  obtain ⟨g₂, hg₂⟩ := (H.1 (fun θ => x (0, θ)) (hx.comp (by fun_prop))).1.exists
  refine ⟨g₁, g₂, hg₁, hg₂, ?_⟩
  have hd := (H.2 x g₁ g₂ hx h₁ h₂ hg₁ hg₂).2
  exact (H.1 (fun θ => x (θ, θ)) (hx.comp (by fun_prop))).1.unique hg hd

private theorem continuous_injective_polynomial_factorization (hN : root_continuity_axiom) {E : Type} [TopologicalSpace E] {d : ℕ}
    (Z : E → Fin d → ℂ) (morphism_evaluation_at_points : Continuous Z) (hinj : ∀ t, Function.Injective (Z t)) :
    ∃ x : E → finite_dg_structure d, Continuous x ∧ ∀ t, pad_with_N (x t).1 = ∏ i, (X - C (Z t i)) := by
  obtain ⟨-, -, ⟨v, frame_derivative_formula, h_nat_degree_bound_3⟩, -, -⟩ := hN d 0
  refine ⟨fun t => ⟨v (Z t), ?_⟩, ?_, fun t => h_nat_degree_bound_3 (Z t)⟩
  · show (pad_with_N (v (Z t))).Separable
    rw [h_nat_degree_bound_3]
    exact separable_prod_X_sub_C_iff.mpr (hinj t)
  · exact ((continuousOn_univ.mp frame_derivative_formula.continuousOn).comp morphism_evaluation_at_points).subtype_mk _

private theorem exp_mul_add_two_pi_I (m : ℕ) (a : ℝ) :
    exp (m * ((a + 2 * Real.pi : ℝ) : ℂ) * I) = exp (m * (a : ℂ) * I) := by
  have : (m : ℂ) * ((a + 2 * Real.pi : ℝ) : ℂ) * I = m * (a : ℂ) * I + (m : ℂ) * (2 * Real.pi * I) := by
    push_cast; ring
  rw [this, exp_add, exp_nat_mul_two_pi_mul_I, mul_one]

theorem implication_prop_5_holds : monodromy_axioms_to_circular_decomposition_implication := by
  intro hH hN hC hB d R y hy hinj hasFDeriv_re_of_hasDerivAt
  obtain ⟨ω, hω⟩ := analytic_injective_approximation.sorted_enumeration_exists y hy hinj hasFDeriv_re_of_hasDerivAt
  refine ⟨ω, hω.mono fun r hr => ?_⟩
  obtain ⟨L, H, ρ, hL, one_le_h, hHL, hY⟩ := hr
  intro m x g h_nat_degree_bound_3 non_splitting_chain
  obtain ⟨Y, log_height_nonneg_4, h_im_symm, h_continuous_ext, y_le_p, mem_inf_left⟩ := hY m
  have hmi : ∀ a b : finite_dg_structure d, pad_with_N a.1 = pad_with_N b.1 → a = b :=
    fun a b h => Subtype.ext ((hN d b.1).2.2.2.1 a.1 h)
  have h_finite_dg_bound : ∀ l < L, ∀ x' : ℝ → finite_dg_structure d, (∀ θ, pad_with_N (x' θ).1 = ∏ i, (X - C (Y l θ i))) →
      ∀ g', monodromy_around_circle R.K x' g' → ∃ (g₁ g₂ : MulAut (Order.involution_group d)) (x₂ : ℝ → finite_dg_structure d), Continuous x₂ ∧
        (∀ θ, pad_with_N (x₂ θ).1 = ∏ i, (X - C (Y (l + 1) θ i))) ∧ monodromy_around_circle R.K x₂ g₂ ∧ g' = g₂ * g₁ ∧
        ∃ col : Fin d → ℕ, Monotone col ∧ smooth_bump_function col m g₁ ∧ ∀ p q i j, R.y (x' 0) p = Y l 0 i →
          R.y (x' 0) q = Y l 0 j → (col p = col q ↔ H (l + 1) i = H (l + 1) j) := by
    intro l hl x' hr' g' hg'
    have h_lift_mem_span : l ≤ L := hl.le
    set T : ℝ × ℝ → Fin d → ℂ := fun θ =>
      H (l + 1) + exp (m * ((θ.1 - θ.2 : ℝ) : ℂ) * I) • (Y l θ.2 - H (l + 1)) with hT
    have h_continuous_4 : Continuous T := by
      have := h_continuous_ext l
      fun_prop
    have nilpotent_approx_bound : ∀ θ i, ‖T θ i - H (l + 1) i‖ ≤ ρ l i := by
      intro θ i
      have h1 := ((mem_inf_left l h_lift_mem_span θ.2).2 i).1
      simp only [hT, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, add_sub_cancel_left, norm_mul]
      rw [show (m : ℂ) * ((θ.1 - θ.2 : ℝ) : ℂ) * I = ((m * (θ.1 - θ.2) : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul]
      exact h1
    have hTi : ∀ θ, Function.Injective (T θ) := by
      intro θ i j hij
      by_contra kernel_nonzero
      by_cases hh : H (l + 1) i = H (l + 1) j
      · apply kernel_nonzero
        apply (mem_inf_left l h_lift_mem_span θ.2).1
        have := hij
        simp only [hT, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hh, add_right_inj] at this
        have he := Complex.exp_ne_zero (m * ((θ.1 - θ.2 : ℝ) : ℂ) * I)
        have := mul_left_cancel₀ he this
        linear_combination this
      · have hs := ((mem_inf_left l h_lift_mem_span θ.2).2 i).2 j hh
        have hi := nilpotent_approx_bound θ i
        have hj := nilpotent_approx_bound θ j
        have reflection_fixes_v := (Complex.abs_re_le_norm (T θ i - H (l + 1) i))
        have rj := (Complex.abs_re_le_norm (T θ j - H (l + 1) j))
        rw [Complex.sub_re] at reflection_fixes_v rj
        rw [hij] at reflection_fixes_v hi
        rcases hs with hs | hs <;> · rw [abs_le] at reflection_fixes_v rj; linarith
    obtain ⟨real_part, h_prod_ne_zero, two_r_t_eq_rho⟩ := continuous_injective_polynomial_factorization hN T h_continuous_4 hTi
    have hdiag : x' = fun θ => real_part (θ, θ) := by
      funext θ
      apply hmi
      rw [hr', two_r_t_eq_rho]
      simp [hT]
    have hper : ∀ a b : ℝ, real_part (a + 2 * Real.pi, b) = real_part (a, b) ∧ real_part (a, b + 2 * Real.pi) = real_part (a, b) := by
      intro a b
      constructor <;> apply hmi <;> rw [two_r_t_eq_rho, two_r_t_eq_rho]
      · have : T (a + 2 * Real.pi, b) = T (a, b) := by
          simp only [hT]
          rw [show a + 2 * Real.pi - b = (a - b) + 2 * Real.pi by ring, exp_mul_add_two_pi_I]
        rw [this]
      · have : T (a, b + 2 * Real.pi) = T (a, b) := by
          simp only [hT]
          rw [y_le_p l b, ← exp_mul_add_two_pi_I m (a - (b + 2 * Real.pi)),
            show a - (b + 2 * Real.pi) + 2 * Real.pi = a - b by ring]
        rw [this]
    obtain ⟨g₁, g₂, hg₁, hg₂, rfl⟩ := periodic_function_factorization hH R real_part h_prod_ne_zero
      (fun ⟨a, b⟩ => by simpa [Prod.mk_add_mk] using (hper a b).1)
      (fun ⟨a, b⟩ => by simpa [Prod.mk_add_mk] using (hper a b).2) g' (hdiag ▸ hg')
    refine ⟨g₁, g₂, fun θ => real_part (0, θ), h_prod_ne_zero.comp (by fun_prop), fun θ => ?_, hg₂, rfl, ?_⟩
    · rw [two_r_t_eq_rho, h_im_symm]
      congr 1; funext i; congr 2
      simp only [hT]
      congr 3
      push_cast; ring
    · have hsep : ∀ i j, H (l + 1) i ≠ H (l + 1) j →
          (H (l + 1) i).re + ‖Y l 0 i - H (l + 1) i‖ < (H (l + 1) j).re - ‖Y l 0 j - H (l + 1) j‖ ∨
          (H (l + 1) j).re + ‖Y l 0 j - H (l + 1) j‖ < (H (l + 1) i).re - ‖Y l 0 i - H (l + 1) i‖ := by
        intro i j hij
        have hs := ((mem_inf_left l h_lift_mem_span 0).2 i).2 j hij
        have hi := ((mem_inf_left l h_lift_mem_span 0).2 i).1
        have hj := ((mem_inf_left l h_lift_mem_span 0).2 j).1
        rcases hs with hs | hs
        · left; linarith
        · right; linarith
      have h_rotation_invariant : ∀ θ : ℝ, pad_with_N (real_part (θ, 0)).1 =
          ∏ i, (X - C (H (l + 1) i + exp (m * θ * I) * (Y l 0 i - H (l + 1) i))) := by
        intro θ
        rw [two_r_t_eq_rho]
        congr 1; funext i; congr 2
        simp [hT]
      obtain ⟨col, hcol, h_const_apply, hrel⟩ := monotone_column_partition.existence_of_monotone_column_partition hB R (fun θ => real_part (θ, 0)) (Y l 0) (H (l + 1)) m g₁
        (h_prod_ne_zero.comp (by fun_prop)) (mem_inf_left l h_lift_mem_span 0).1 hsep h_rotation_invariant hg₁
      refine ⟨col, hcol, h_const_apply, fun p q i j hp hq => ?_⟩
      have h_val_bound_17 : x' 0 = real_part (0, 0) := by rw [hdiag]
      rw [h_val_bound_17] at hp hq
      exact hrel p q i j hp hq
  have continuous_bound : ∀ k, k ≤ L → ∀ x' : ℝ → finite_dg_structure d, Continuous x' →
      (∀ θ, pad_with_N (x' θ).1 = ∏ i, (X - C (Y (L - k) θ i))) → ∀ g', monodromy_around_circle R.K x' g' →
      ∃ scalar_multiple_constant_coefficient_adjustment : List (MulAut (Order.involution_group d)), (∀ ψ ∈ scalar_multiple_constant_coefficient_adjustment, ∃ col', Monotone col' ∧ smooth_bump_function col' m ψ) ∧
        g' = scalar_multiple_constant_coefficient_adjustment.prod := by
    intro k
    induction k with
    | zero =>
      intro _ x' hx' hr' g' hg'
      refine ⟨[], by simp, ?_⟩
      simp only [List.prod_nil]
      exact root_factor_ordering.automorphism_triviality_root_factor_ordering hC R x' (Y L) (H (L + 1)) (ρ L) g' hx' (by simpa using hr')
        (fun θ i => ((mem_inf_left L le_rfl θ).2 i).1)
        (fun i j hij => ((mem_inf_left L le_rfl 0).2 i).2 j (hHL.ne hij)) hg'
    | succ k ih =>
      intro hk x' _ hr' g' hg'
      obtain ⟨g₁, g₂, x₂, hx₂, hr₂, hg₂, rfl, col, hcol, h_const_apply, -⟩ := h_finite_dg_bound (L - (k + 1)) (by omega) x' hr' g' hg'
      obtain ⟨scalar_multiple_constant_coefficient_adjustment, h_coefficient_adjust, rfl⟩ := ih (by omega) x₂ hx₂
        (by rw [show L - k = L - (k + 1) + 1 by omega]; exact hr₂) g₂ hg₂
      refine ⟨scalar_multiple_constant_coefficient_adjustment ++ [g₁], fun ψ hψ => ?_, by simp [List.prod_append]⟩
      rcases List.mem_append.1 hψ with h | h
      · exact h_coefficient_adjust ψ h
      · rw [List.mem_singleton.1 h]; exact ⟨col, hcol, h_const_apply⟩
  have hr0 : ∀ θ, pad_with_N (x θ).1 = ∏ i, (X - C (Y 0 θ i)) := fun θ => by rw [log_height_nonneg_4]; exact h_nat_degree_bound_3 θ
  obtain ⟨g₁, g₂, x₂, hx₂, hr₂, hg₂, rfl, col, hcol, h_const_apply, hrel⟩ := h_finite_dg_bound 0 hL x hr0 g non_splitting_chain
  obtain ⟨scalar_multiple_constant_coefficient_adjustment, h_coefficient_adjust, rfl⟩ := continuous_bound (L - 1) (by omega) x₂ hx₂
    (by rw [show L - (L - 1) = 0 + 1 by omega]; exact hr₂) g₂ hg₂
  refine ⟨col, g₁, scalar_multiple_constant_coefficient_adjustment, rfl, hcol, h_const_apply, h_coefficient_adjust, fun p q i j hp hq => ?_⟩
  have hz : Y 0 0 = y (circleMap 0 r ω) := by rw [log_height_nonneg_4]; simp
  rw [← hz] at hp hq
  rw [hrel p q i j hp hq, one_le_h]

end bounded_height_framework.height_bound_conjectures_2.root_continuation_monodromy
