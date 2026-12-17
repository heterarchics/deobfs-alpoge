module
public import Proofs.norm_height_bound_steps
public import Proofs.effective_bounding_property

@[expose] public section

noncomputable section
namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds.algebraic_independence_bounding
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField Module diophantine_approximation_height_bounds bounded_height_framework.V.algebraic_independence_bounding
open bounded_height_framework.height_bound_monomial_system (discr_log_bound_height_bound_monomial_system)

def growth_function_property_ball_containment_transcendence (G : ℕ → ℕ) : Prop :=
  good_function_structure_probabilistic_independence_bounds G ∧ ∀ (ι ζ φ : Type) [Fintype ι] [Fintype ζ] [Fintype φ] (S : Set (MvPolynomial ι ℤ)) (z : φ → ζ → ι)
    (β : φ → ι) (s : ℕ), 0 < s → Fintype.card ι ≤ s → Fintype.card ζ ≤ s → Fintype.card φ ≤ s →
    (∀ q ∈ S, main_estimates_and_descent s q) → p_adic_independence_condition_linear_recurrence_and_polynomial_bounds (Ideal.span S) z β s →
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ s →
      ∀ (J : ℝ) (t : ι → F) (a : InfinitePlace F → φ) (b : FinitePlace F → φ), discr_log_bound_height_bound_monomial_system F ≤ J / G s →
        ideal_vanishes_at_linear_recurrence_and_polynomial_bounds (Ideal.span S) t → (∀ f i, ht (t (z f i)) ≤ s * J) → (∀ f, ht (t (β f)) ≤ s * J) →
        (∀ f, t (β f) ≠ 0) → (∀ (w : FinitePlace F) i, w (t (z (b w) i)) ≤ 1) →
        (∀ (v : InfinitePlace F) i, v (t (z (a v) i)) ≤ Real.exp (J / G s)) →
        logarithmic_height_sum_diophantine_approximation_framework_2 (fun f => t (β f)) a b < J / s

theorem monotone_ball_containment_transcendence_2 {ι ζ φ : Type} {I : Ideal (MvPolynomial ι ℤ)} {z : φ → ζ → ι} {β : φ → ι} {k k' : ℕ}
    (hk : k ≤ k') (h : p_adic_independence_condition_linear_recurrence_and_polynomial_bounds I z β k) : p_adic_independence_condition_linear_recurrence_and_polynomial_bounds I z β k' := by
  intro p _ hp x₀ h₀ h₁
  obtain ⟨R, hR, h₂⟩ := h p (hk.trans_lt hp) x₀ h₀ h₁
  exact ⟨R, fun f => mem_closed_sublevel_iff.2 fun a ha => (mem_closed_sublevel_iff.1 (hR f) a ha).trans (Nat.cast_le.2 hk), h₂⟩

theorem lift_preserves_growth_property_ball_containment_transcendence (f_is_additive : growth_hierarchy_axioms_algebraic_independence_bounding) {G G' : ℕ → ℕ} (hG : Lift G G') (hG' : good_function_structure_probabilistic_independence_bounds G')
    (h : height_bound_auxiliary G) : growth_function_property_ball_containment_transcendence G' := by
  refine ⟨hG', ?_⟩
  intro ι ζ φ _ _ _ S z β s hs h1 h2 h3 hS hf F _ _ hd J t a b hD height_of_finite_family_nonneg hz hβ beta_ne_zero hfin hinf
  have house_pow_le_pow_house : 3 * s ≤ G s := by
    have h4 : (s + 2) ^ 2 ≤ (s + 2) ^ (s + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have := hG.1.2 s
    nlinarith
  have hle : G (3 * s) ≤ G' s :=
    (hG.1.1 house_pow_le_pow_house).trans (((f_is_additive G hG.1).2.2.2.1 2 99 s s (by norm_num) le_rfl).trans (hG.2 s))
  have h_cast_le : (G (3 * s) : ℝ) ≤ G' s := Nat.cast_le.2 hle
  have hpos : (0 : ℝ) < G' s := Nat.cast_pos.2 ((Nat.zero_le s).trans_lt ((f_is_additive G' hG').1 s))
  have h_log_d_le_e : 1 ≤ discr_log_bound_height_bound_monomial_system F := by
    have h5 : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
    have := Real.log_nonneg h5
    unfold discr_log_bound_height_bound_monomial_system
    linarith
  have hq : 0 < J / G' s := by linarith
  have left_kernel_of_one_minus_eps : 0 < J := (div_pos_iff_of_pos_right hpos).1 hq
  have h_rs_bound : (0 : ℝ) < s := Nat.cast_pos.2 hs
  have scale : ∀ x : ℝ, x ≤ J / G' s → (G (3 * s) : ℝ) * x ≤ J := fun x hx =>
    calc (G (3 * s) : ℝ) * x ≤ G (3 * s) * (J / G' s) := mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _)
      _ ≤ G' s * (J / G' s) := mul_le_mul_of_nonneg_right h_cast_le hq.le
      _ = J := mul_div_cancel₀ J hpos.ne'
  have up : ∀ x : ℝ, x ≤ s * J → x ≤ ((3 * s : ℕ) : ℝ) * J := fun x hx => by
    push_cast
    nlinarith [mul_pos h_rs_bound left_kernel_of_one_minus_eps]
  have key := h ι ζ φ S z β (3 * s) (by omega)
    (fun q hq => ⟨(hS q hq).1.trans (by omega), (hS q hq).2.trans (Nat.pow_le_pow_right two_pos (by omega))⟩)
    (monotone_ball_containment_transcendence_2 (by omega) hf) F (by omega) J t a b (scale _ hD) (fun q hq => height_of_finite_family_nonneg q (Ideal.subset_span hq))
    (fun f i => up _ (hz f i)) (fun f => ⟨beta_ne_zero f, up _ (hβ f)⟩) hfin fun v i => scale _ (by
      rcases (apply_nonneg v (t (z (a v) i))).eq_or_lt with h0 | h0
      · rw [← h0, Real.log_zero]
        exact hq.le
      · exact (Real.log_le_iff_le_exp h0).2 (hinf v i))
  rw [lt_div_iff₀ h_rs_bound]
  push_cast at key
  nlinarith

theorem growth_function_property_ball_containment_transcendence.growth_property_implies {G : ℕ → ℕ} (h : growth_function_property_ball_containment_transcendence G) : bounded_height_framework.linear_recurrence_and_polynomial_bounds.height_bound_auxiliary G := h

theorem iterated_composition_property_ball_containment_transcendence (s : main_theorem_structure_entropy_axioms_and_sumset_bounds) {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (bound_with_fin_indices : uniform_bound_existence_height_and_lattice_definitions G) :
    growth_function_property_ball_containment_transcendence (iterated_99_composition^[8] G) :=
  lift_preserves_growth_property_ball_containment_transcendence s.f_is_additive (iterate_lift_composition s.f_is_additive hG 7 0).2 (iterate_lift_composition s.f_is_additive hG 8 0).2.1
    (height_bound_at_seven_iterations s hG bound_with_fin_indices)

end bounded_height_framework.linear_recurrence_and_polynomial_bounds.algebraic_independence_bounding
