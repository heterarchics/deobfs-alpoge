module
public import Proofs.witt_vector_teichmuller_transfer
public import Proofs.witt_vector_filtration_properties

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding.matrix_word_data
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_implications.shift_invariance_bounds bounded_height_framework.V.number_field_p_adic_transfer

namespace lift_growth_nonvanishing
open bounded_height_framework.V.number_field_p_adic_transfer.witt_vector_filtration_frobenius

theorem grow_function_dominates_power {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (x : ℕ) : x ≤ G x := by
  have h1 : x + 2 ≤ (x + 2) ^ (x + 2) := Nat.le_self_pow (by omega) _
  have := hG.2 x
  omega

theorem iterate_growth_lower_bound_field_lifting_and_implicit_function {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (j x : ℕ) : x ≤ G^[j] x := by
  induction j generalizing x with
  | zero => exact le_rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply]
    exact (grow_function_dominates_power hG x).trans (ih _)

theorem lift_growth_bounds_lift_growth_nonvanishing {G G' : ℕ → ℕ} (hL : Lift G G') (x : ℕ) : x ≤ G x ∧ (G x + 2) ^ 6 ≤ G' x := by
  refine ⟨grow_function_dominates_power hL.1 x, ?_⟩
  set y := G x with hy
  have h4 : 4 ≤ y := by
    have h1 : 2 ^ 2 ≤ (x + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h2 : (x + 2) ^ 2 ≤ (x + 2) ^ (x + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have := hL.1.2 x
    omega
  have reduction_coordinate_height_dichotomy : (y + 2) ^ 6 ≤ (y + 2) ^ (y + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h_iterate_bound_15 : G^[99] x = G^[97] (G^[2] x) := by rw [← Function.iterate_add_apply]
  have h2 : G^[2] x = G y := rfl
  calc (y + 2) ^ 6 ≤ G y := reduction_coordinate_height_dichotomy.trans (hL.1.2 y)
    _ ≤ G^[99] x := by rw [h_iterate_bound_15, h2]; exact iterate_growth_lower_bound_field_lifting_and_implicit_function hL.1 _ _
    _ ≤ G' x := hL.2 x

theorem main_nonvanishing_estimate (iterated_exp_properties_hold : combined_conclusion_height_bound_roth_theorem) {n : ℕ} (N : ℕ) (hn : 0 < n) (k κ a b : ℕ) (hb : b = a * (N + κ + 2 * k + 1) + 1) :
    ∀ (p : ℕ) [Fact p.Prime] (K α β σ : Type) [Field K] [CharP K p] [Fintype α] [Fintype β]
    (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : α)
    (τ : α ⊕ β → ℝ) (γ t₀ : ℝ), den.totalDegree ≤ N → (∀ l, (num l).totalDegree ≤ N) →
    witt_denominator_power p K n (β := β) den ≠ 0 → (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) → decomposition_data_divisor_weight_renamings p K n den num e u τ γ κ k →
    submodule_approximation_condition_number_field_p_adic_transfer_2 p K n den num e u τ (a * γ + t₀ * ((n * N + N + 1) * 1 : ℕ)) a a κ (n * (b - 1) + n + a)
      (b + n * N * b + (a + n) * N + a * k + (n * N + N + 1) * 1) := by
  have hb1 : 1 ≤ b := by omega
  have hab : ∀ x : ℕ, x ≤ N + κ + 2 * k + 1 → a * x ≤ b := fun x hx =>
    hb ▸ (Nat.mul_le_mul_left a hx).trans (Nat.le_succ _)
  intro p _ K α β σ _ _ _ _ den num e u τ γ t₀ hden hnum scaled_eval_bound_2 hτ weighted_monomial_function
  classical
  obtain ⟨m, P, R, A, h, hPR, height_bound_with_discriminant_height_and_lattice_definitions, hhom, hY⟩ := weighted_monomial_function
  obtain ⟨iterated_exp_base, -, -, h_iterated_exp_prop, -⟩ := iterated_exp_properties_hold p K n
  obtain ⟨T, h_t_exists, analytic_approx, height_bound_result, h_remainder_3⟩ := iterated_exp_base α β den num N 1 hn one_pos hden hnum scaled_eval_bound_2
  set k' : ℕ := b + n * N * b + (a + n) * N + a * k + (n * N + N + 1) * 1 with hk'
  set D := witt_denominator_power p K n (β := β) den with hd_def
  set H : witt_mv_polynomial K n (α ⊕ β) := map_stab p _ K (rename (fun s => Sum.inl (e s)) h) with h_height_def
  set weighted_assignment_eval : witt_mv_polynomial K n (α ⊕ β) := localized_power p K n (β := β) u with hxb
  have ht₀ : 0 ≤ t₀ := (hτ (.inl u)).1.trans (hτ (.inl u)).2
  have house_one_le_one_house_function_and_theta_polynomials : ∀ l : α ⊕ β, 0 ≤ (1 : α ⊕ β → ℝ) l ∧ (1 : α ⊕ β → ℝ) l ≤ 1 := fun _ => ⟨zero_le_one, le_rfl⟩
  have hD : D ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : α ⊕ β => n) K 1 N := norm_bounded_degree_in_ideal hn hden
  have hH : H ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : α ⊕ β => n) K 1 κ := by
    have h1 := algebra_map_homogeneous_degree_bound (p := p) (K := K) (dep := fun _ : α ⊕ β => n) (fun _ => hn) (hhom.rename_isHomogeneous
      (f := fun s => (Sum.inl (e s) : α ⊕ β)))
    exact mem_closed_sublevel_iff.2 fun c hc => le_of_eq (mem_valuation_set_iff_val_eq.1 h1 c hc)
  have h_in_ideal : weighted_assignment_eval ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : α ⊕ β => n) K 1 1 := witt_vector_coeff_in_ideal hn (Sum.inl u : α ⊕ β)
  have h_weight_graded_ideal : ∀ x : witt_mv_polynomial K n α, x ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (a * k) →
      pull p K n Sum.inl x ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : α ⊕ β => n) K 1 (a * k) :=
    fun x hx => (h_iterated_exp_prop Sum.inl Sum.inl_injective).1 1 _ x hx
  have factorial_degree_bound : ∀ x : witt_mv_polynomial K n (α ⊕ β), x ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (a * k) → T x ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k' := fun x hx =>
    ball_radius_monotone (height_bound_result 1 1 _ x zero_le_one house_one_le_one_house_function_and_theta_polynomials hx) (by
      have h1 : a * k + (n * N + N + 1) * 1 ≤ k' := by rw [hk']; omega
      have h2 := (Nat.cast_le (α := ℝ)).2 h1
      push_cast at h2 ⊢
      linarith)
  let 𝒳 : Submodule K (witt_mv_polynomial K n (α ⊕ β)) := Submodule.span K (Set.range fun f : Fin a → Fin m => T (∏ j, P (f j)))
  have hgen : ∀ f : Fin a → Fin m, T (∏ j, P (f j)) ∈ 𝒳 := fun f => Submodule.subset_span ⟨f, rfl⟩
  have h_eval_le_perturbed : ∀ c : ℕ, perturbed_point p K n ((1 : ℕ) : ℝ) c (rel p K n den num) = evaluation_submodule_bounded_height_framework p K n c (rel p K n den num) :=
    fun c => by simp only [perturbed_point, evaluation_submodule_bounded_height_framework, Nat.cast_one]
  refine ⟨𝒳, ?_, ?_, ?_, h, height_bound_with_discriminant_height_and_lattice_definitions, hhom, ?_⟩
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨f, rfl⟩
    exact factorial_degree_bound _ (power_in_filtration_scaled _ fun j => (hPR (f j)).2.1)
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨f, rfl⟩
    exact height_bound_result τ t₀ _ _ ht₀ hτ (power_in_filtration_scaled _ fun j => (hPR (f j)).1)
  · have gen : ∀ f : Fin a → Fin m, ∃ B ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : α ⊕ β => n) K 1 k',
        D ^ (n * (b - 1) + n + a) * (T (∏ j, P (f j)) - weighted_assignment_eval ^ a * B) ∈
          evaluation_submodule_bounded_height_framework p K n k' (rel p K n den num) * weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k' := by
      intro f
      refine ⟨T (∏ j, R (f j)), factorial_degree_bound _ (power_in_filtration_scaled _ fun j => (hPR (f j)).2.2.1), ?_⟩
      have h_homogeneous_in_set := product_difference_divisibility (den := den) (num := num) (fun j => P (f j)) (fun j => R (f j)) weighted_assignment_eval
        fun j => (hPR (f j)).2.2.2.2
      have total_coeff_degree : ∏ j, P (f j) - weighted_assignment_eval ^ a * ∏ j, R (f j) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : α ⊕ β => n) K 1 b := by
        refine sub_mem (ball_radius_monotone (power_in_filtration_scaled _ fun j => (hPR (f j)).2.1) ?_)
          (ball_radius_monotone (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (pow_mem_valuation_set_graded_ideal_witt_constructions_2 h_in_ideal a) (power_in_filtration_scaled _ fun j => (hPR (f j)).2.2.1)) ?_)
        · exact_mod_cast hab k (by omega)
        · have := hab (1 + k) (by omega)
          have h' : ((a * (1 + k) : ℕ) : ℝ) ≤ (b : ℝ) := by exact_mod_cast this
          push_cast at h' ⊢
          linarith [h']
      have hT := h_remainder_3 b _ hb1 total_coeff_degree h_homogeneous_in_set
      rw [h_eval_le_perturbed] at hT
      have h_mem_4 : T (∏ j, P (f j) - weighted_assignment_eval ^ a * ∏ j, R (f j)) = T (∏ j, P (f j)) - weighted_assignment_eval ^ a * T (∏ j, R (f j)) := by
        rw [map_sub, hxb, witt_map_eq_pull_inl, ← map_pow, h_t_exists]
      rw [h_mem_4] at hT
      have hmul := submodule_valuation_mul hT (pow_mem_valuation_set_graded_ideal_witt_constructions_2 hD (n + a))
      have heq : D ^ (n * (b - 1)) * (T (∏ j, P (f j)) - weighted_assignment_eval ^ a * T (∏ j, R (f j))) * D ^ (n + a) =
          D ^ (n * (b - 1) + n + a) * (T (∏ j, P (f j)) - weighted_assignment_eval ^ a * T (∏ j, R (f j))) := by ring
      rw [heq] at hmul
      refine witt_polynomial_filtration_monotone _ (by rw [hk']; omega) ?_ hmul
      have h1 : b + n * N * b + (a + n) * N ≤ k' := by rw [hk']; omega
      have h2 := (Nat.cast_le (α := ℝ)).2 h1
      push_cast at h2 ⊢
      linarith
    intro Q hQ
    induction hQ using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨f, rfl⟩ := hx
      exact gen f
    | zero => exact ⟨0, zero_mem _, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨B₁, hB₁, h₁⟩ := hx
      obtain ⟨B₂, hB₂, h₂⟩ := hy
      refine ⟨B₁ + B₂, add_mem hB₁ hB₂, ?_⟩
      have e : D ^ (n * (b - 1) + n + a) * (x + y - weighted_assignment_eval ^ a * (B₁ + B₂)) =
          D ^ (n * (b - 1) + n + a) * (x - weighted_assignment_eval ^ a * B₁) + D ^ (n * (b - 1) + n + a) * (y - weighted_assignment_eval ^ a * B₂) := by ring
      rw [e]
      exact add_mem h₁ h₂
    | smul c x _ hx =>
      obtain ⟨B, hB, h₁⟩ := hx
      refine ⟨c • B, Submodule.smul_mem _ c hB, ?_⟩
      have e : D ^ (n * (b - 1) + n + a) * (c • x - weighted_assignment_eval ^ a * (c • B)) =
          c • (D ^ (n * (b - 1) + n + a) * (x - weighted_assignment_eval ^ a * B)) := by
        simp only [Algebra.smul_def]
        ring
      rw [e]
      exact Submodule.smul_mem _ c h₁
  · set Y : witt_mv_polynomial K n (α ⊕ β) := ∑ i, pull p K n Sum.inl (A i) * P i with h_y_def_4
    have h_decomp_8 : Y ^ a = ∑ f : Fin a → Fin m, pull p K n Sum.inl (∏ j, A (f j)) * ∏ j, P (f j) := by
      rw [h_y_def_4, ← Fin.prod_const, Finset.prod_univ_sum (fun _ => Finset.univ)
        (fun _ i => pull p K n Sum.inl (A i) * P i), Fintype.piFinset_univ]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [Finset.prod_mul_distrib, map_prod]
    have h_homogeneous_in_set : witt_vanishing_criterion p K n den num ((D * H) ^ a - Y ^ a) := power_difference_divisibility_witt_vector_filtration_frobenius a hY
    have eval_option_bound : Y ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : α ⊕ β => n) K 1 (k + k) :=
      Submodule.sum_mem _ fun i _ => mul_mem_valuation_set_graded_ideal_witt_constructions_2 ((h_iterated_exp_prop Sum.inl Sum.inl_injective).1 1 _ _ (hPR i).2.2.2.1) (hPR i).2.1
    have total_coeff_degree : (D * H) ^ a - Y ^ a ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : α ⊕ β => n) K 1 b := by
      refine sub_mem (ball_radius_monotone (pow_mem_valuation_set_graded_ideal_witt_constructions_2 (mul_mem_valuation_set_graded_ideal_witt_constructions_2 hD hH) a) ?_) (ball_radius_monotone (pow_mem_valuation_set_graded_ideal_witt_constructions_2 eval_option_bound a) ?_)
      · exact_mod_cast hab (N + κ) (by omega)
      · exact_mod_cast hab (k + k) (by omega)
    have hT := h_remainder_3 b _ hb1 total_coeff_degree h_homogeneous_in_set
    rw [h_eval_le_perturbed] at hT
    have h_divisor_exists : (D * H) ^ a = pull p K n Sum.inl
        (((witt_eval_hom_witt_vector_polynomial_idioms p K (teichm_ller_lift p (fun _ : α => n) K) den).coeff 0 ^ p ^ (n - 1) * map_stab p _ K (rename e h)) ^ a) := by
      rw [map_pow, map_mul, (h_iterated_exp_prop Sum.inl Sum.inl_injective).2.2.2.1, rename_rename, ← norm_eq_coeff_zero_pow]
      rfl
    have t_pow_eq_mul_pow : T ((D * H) ^ a) = (D * H) ^ a * D ^ (n * 1) := by
      conv_lhs => rw [← mul_one ((D * H) ^ a), h_divisor_exists, h_t_exists, analytic_approx, ← h_divisor_exists]
    have hTY : T (Y ^ a) = ∑ f : Fin a → Fin m, pull p K n Sum.inl (∏ j, A (f j)) * T (∏ j, P (f j)) := by
      rw [h_decomp_8, map_sum]
      exact Finset.sum_congr rfl fun f _ => h_t_exists _ _
    have heq : D ^ (n * (b - 1) + n + a) * H ^ a =
        D ^ (n * (b - 1)) * T ((D * H) ^ a - Y ^ a) +
          ∑ f : Fin a → Fin m, T (∏ j, P (f j)) * (D ^ (n * (b - 1)) * pull p K n Sum.inl (∏ j, A (f j))) := by
      rw [map_sub, t_pow_eq_mul_pow, hTY, mul_sub, Finset.mul_sum]
      have : ∑ f : Fin a → Fin m, D ^ (n * (b - 1)) * (pull p K n Sum.inl (∏ j, A (f j)) * T (∏ j, P (f j))) =
          ∑ f : Fin a → Fin m, T (∏ j, P (f j)) * (D ^ (n * (b - 1)) * pull p K n Sum.inl (∏ j, A (f j))) :=
        Finset.sum_congr rfl fun f _ => by ring
      rw [this]
      ring
    rw [heq]
    refine add_mem ?_ (Submodule.sum_mem _ fun f _ => ?_)
    · refine (mul_le_mul' le_sup_right le_rfl :
        evaluation_submodule_bounded_height_framework p K n k' (rel p K n den num) * weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k' ≤ (𝒳 ⊔ evaluation_submodule_bounded_height_framework p K n k' (rel p K n den num)) * _) ?_
      refine witt_polynomial_filtration_monotone _ (by rw [hk']; omega) ?_ hT
      have h1 : b + n * N * b ≤ k' := by rw [hk']; omega
      exact_mod_cast h1
    · refine Submodule.mul_mem_mul (le_sup_left (a := 𝒳) (hgen f)) ?_
      refine ball_radius_monotone (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (pow_mem_valuation_set_graded_ideal_witt_constructions_2 hD _) (h_weight_graded_ideal _ (power_in_filtration_scaled _ fun j => (hPR (f j)).2.2.2.1))) ?_
      have h1 : n * (b - 1) * N ≤ n * N * b := by
        rw [show n * (b - 1) * N = n * N * (b - 1) by ring]
        exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      have h3 : n * (b - 1) * N + a * k ≤ k' := by rw [hk']; omega
      have h2 := (Nat.cast_le (α := ℝ)).2 h3
      push_cast at h2 ⊢
      linarith


theorem lift_linear_bound {G G' : ℕ → ℕ} (hL : Lift G G') (n N : ℕ) : (n * N + N + 1) * 1 ≤ G' (n + N) := by
  obtain ⟨hx, reduction_coordinate_height_dichotomy⟩ := lift_growth_bounds_lift_growth_nonvanishing hL (n + N)
  set y := G (n + N)
  calc (n * N + N + 1) * 1 ≤ (y * y + y + 1) * 1 := by gcongr <;> omega
    _ ≤ (y + 2) ^ 6 := by
      have e : (y + 2) ^ 6 = (y * y + y + 1) * 1 + (y ^ 6 + 12 * y ^ 5 + 60 * y ^ 4 + 160 * y ^ 3 + 239 * y ^ 2 + 191 * y + 63) := by ring
      omega
    _ ≤ _ := reduction_coordinate_height_dichotomy

theorem lift_bound_inequality_lift_growth_nonvanishing {G G' : ℕ → ℕ} (hL : Lift G G') (n N k κ a : ℕ) :
    let b := a * (N + κ + 2 * k + 1) + 1
    n * (b - 1) + n + a + (b + n * N * b + (a + n) * N + a * k + (n * N + N + 1) * 1) ≤ G' (n + N + k + κ + a) := by
  intro b
  obtain ⟨hx, reduction_coordinate_height_dichotomy⟩ := lift_growth_bounds_lift_growth_nonvanishing hL (n + N + k + κ + a)
  set y := G (n + N + k + κ + a)
  have hb : b - 1 = a * (N + κ + 2 * k + 1) := rfl
  rw [hb]
  calc n * (a * (N + κ + 2 * k + 1)) + n + a + (a * (N + κ + 2 * k + 1) + 1 + n * N * (a * (N + κ + 2 * k + 1) + 1) +
        (a + n) * N + a * k + (n * N + N + 1) * 1)
      ≤ y * (y * (y + y + 2 * y + 1)) + y + y + (y * (y + y + 2 * y + 1) + 1 + y * y * (y * (y + y + 2 * y + 1) + 1) +
        (y + y) * y + y * y + (y * y + y + 1) * 1) := by gcongr <;> omega
    _ ≤ (y + 2) ^ 6 := by
      have e : (y + 2) ^ 6 = y * (y * (y + y + 2 * y + 1)) + y + y + (y * (y + y + 2 * y + 1) + 1 +
          y * y * (y * (y + y + 2 * y + 1) + 1) + (y + y) * y + y * y + (y * y + y + 1) * 1) +
          (y ^ 6 + 12 * y ^ 5 + 56 * y ^ 4 + 155 * y ^ 3 + 230 * y ^ 2 + 188 * y + 62) := by ring
      omega
    _ ≤ _ := reduction_coordinate_height_dichotomy

end lift_growth_nonvanishing

open lift_growth_nonvanishing in
theorem lift_bound_consequence : lift_growth_nonvanishing := by
  intro iterated_exp_properties_hold G G' hL n N hn
  refine ⟨(n * N + N + 1) * 1, lift_linear_bound hL n N, fun k κ a => ?_⟩
  exact ⟨_, _, lift_bound_inequality_lift_growth_nonvanishing hL n N k κ a, main_nonvanishing_estimate iterated_exp_properties_hold N hn k κ a _ rfl⟩

end bounded_height_framework.V.algebraic_independence_bounding.matrix_word_data
