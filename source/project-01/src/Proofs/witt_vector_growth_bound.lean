module
public import Proofs.rational_function_persistence
import Proofs.witt_vector_filtration_properties
import Proofs.rational_point_cover
import Proofs.teichmuller_power_vanishing
import Proofs.witt_vector_truncation_bound
import Proofs.witt_vector_filter_bounds_2
import Proofs.valuation_filtered_ring
import Proofs.witt_vector_filtration_bounds
import Proofs.witt_vector_norm_coeff
import Proofs.witt_vector_weight_filtration
import Proofs.valuation_filtration_graded
import Proofs.ghost_component_witt_bound
import Proofs.witt_reindex_weight
import Proofs.witt_frobenius_truncation

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.V.four_distinct_indices
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework_2.height_bound_implications.ratio_in_submodule bounded_height_framework_2.V.number_field_p_adic_transfer bounded_height_framework_2.V.primcodable_structure.matrix_word_data
open bounded_height_framework_2.V.number_field_p_adic_transfer.witt_vector_filtration_frobenius

open bounded_height_framework_2.height_bound_implications.derivation_on_polynomial_ring in
private theorem witt_vector_aux_base_property : combined_conclusion_height_bound_roth_theorem :=
  hypotheses_imply_conclusion (rational_point_counting_hypotheses witt_vector_teichmuller_alias frobenius_coefficient_bound_witt_vector_filtration_and_weighted_graded_3 complexity_bound_B scalar_mult_coefficient_bound_main
    combined_witt_filtration_bounds main_result_79 main_theorem_43 corollary_pull_power_identity witt_vector_ring_homomorphism witt_vector_property)
    main_result_witt_approximation witt_vector_differential_divisibility_instance main_existence_result clear

private theorem witt_vector_schmidt_step (iterated_exp_properties_hold : combined_conclusion_height_bound_roth_theorem) {n : ℕ} (N : ℕ) (hn : 0 < n) (k κ a b : ℕ)
    (hb : b = a * (N + κ + 2 * k + 1) + 1) (p : ℕ) [Fact p.Prime] (K α β σ : Type) [Field K]
    [CharP K p] [Finite α] [Finite β] (den : MvPolynomial α (WittVector p K))
    (num : β → MvPolynomial α (WittVector p K))
    (e : σ → α) (u : α) (τ : α ⊕ β → ℝ) (γ t₀ : ℝ) (hden : den.totalDegree ≤ N)
    (hnum : ∀ l, (num l).totalDegree ≤ N) (scaled_eval_bound_2 : witt_denominator_power p K n (β := β) den ≠ 0)
    (hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) (weighted_monomial_function : decomposition_data_divisor_weight_renamings p K n den num e u τ γ κ k) :
    submodule_approximation_condition_number_field_p_adic_transfer_2 p K n den num e u τ (a * γ + t₀ * (((n * N + N + 1) * 1 : ℕ) : ℝ)) a a κ
      (n * (b - 1) + n + a) (b + n * N * b + (a + n) * N + a * k + (n * N + N + 1) * 1) := by
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  have hb1 : 1 ≤ b := by omega
  have hab : ∀ x : ℕ, x ≤ N + κ + 2 * k + 1 → a * x ≤ b := fun x hx =>
    hb ▸ (Nat.mul_le_mul_left a hx).trans (Nat.le_succ _)
  classical
  obtain ⟨m, P, R, A, h, hPR, height_bound_with_discriminant_height_and_lattice_definitions, hhom, hY⟩ := weighted_monomial_function
  obtain ⟨iterated_exp_base, -, -, h_iterated_exp_prop, -⟩ := iterated_exp_properties_hold p K n
  obtain ⟨T, h_t_exists, analytic_approx_2, height_bound_result_2, h_remainder_6⟩ := iterated_exp_base α β den num N 1 hn one_pos hden hnum scaled_eval_bound_2
  set k' : ℕ := b + n * N * b + (a + n) * N + a * k + (n * N + N + 1) * 1 with hk'
  set D := witt_denominator_power p K n (β := β) den with hd_def
  set H : local_chart_data_theta_series_lie_algebra K n (α ⊕ β) := d_minus p _ K (rename (fun s => Sum.inl (e s)) h) with h_height_def
  set weighted_assignment_eval : local_chart_data_theta_series_lie_algebra K n (α ⊕ β) := localized_power p K n (β := β) u with hxb
  have ht₀ : 0 ≤ t₀ := (hτ (.inl u)).1.trans (hτ (.inl u)).2
  have house_one_le_one_house_function_and_theta_polynomials : ∀ l : α ⊕ β, 0 ≤ (1 : α ⊕ β → ℝ) l ∧ (1 : α ⊕ β → ℝ) l ≤ 1 := fun _ => ⟨zero_le_one, le_rfl⟩
  have hD : D ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : α ⊕ β => n) K 1 N := norm_bounded_degree_in_ideal hn hden
  have hH : H ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : α ⊕ β => n) K 1 κ := by
    have h1 := algebra_map_homogeneous_degree_bound (p := p) (K := K) (dep := fun _ : α ⊕ β => n) (fun _ => hn) (hhom.rename_isHomogeneous
      (f := fun s => (Sum.inl (e s) : α ⊕ β)))
    exact mem_closed_sublevel_iff.2 fun c hc => le_of_eq (mem_valuation_set_iff_val_eq.1 h1 c hc)
  have h_in_ideal : weighted_assignment_eval ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : α ⊕ β => n) K 1 1 := witt_vector_coeff_in_ideal hn (Sum.inl u : α ⊕ β)
  have h_weight_graded_ideal : ∀ x : local_chart_data_theta_series_lie_algebra K n α, x ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (a * k) →
      pull p K n Sum.inl x ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : α ⊕ β => n) K 1 (a * k) :=
    fun x hx => (h_iterated_exp_prop Sum.inl Sum.inl_injective).1 1 _ x hx
  have factorial_degree_bound : ∀ x : local_chart_data_theta_series_lie_algebra K n (α ⊕ β), x ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (a * k) → T x ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k' := fun x hx =>
    filtered_module_monotone_in_threshold (height_bound_result_2 1 1 _ x zero_le_one house_one_le_one_house_function_and_theta_polynomials hx) (by
      have h1 : a * k + (n * N + N + 1) * 1 ≤ k' := by rw [hk']; omega
      have h2 := (Nat.cast_le (α := ℝ)).2 h1
      push_cast at h2 ⊢
      linarith)
  let 𝒳 : Submodule K (local_chart_data_theta_series_lie_algebra K n (α ⊕ β)) := Submodule.span K (Set.range fun f : Fin a → Fin m => T (∏ j, P (f j)))
  have hgen : ∀ f : Fin a → Fin m, T (∏ j, P (f j)) ∈ 𝒳 := fun f => Submodule.subset_span ⟨f, rfl⟩
  have h_eval_le_perturbed : ∀ c : ℕ, perturbed_point p K n ((1 : ℕ) : ℝ) c (rel p K n den num) = evaluation_submodule_bounded_height_framework p K n c (rel p K n den num) :=
    fun c => by simp only [perturbed_point, evaluation_submodule_bounded_height_framework, Nat.cast_one]
  refine ⟨𝒳, ?_, ?_, ?_, h, height_bound_with_discriminant_height_and_lattice_definitions, hhom, ?_⟩
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨f, rfl⟩
    exact factorial_degree_bound _ (power_in_filtration_scaled _ fun j => (hPR (f j)).2.1)
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨f, rfl⟩
    exact height_bound_result_2 τ t₀ _ _ ht₀ hτ (power_in_filtration_scaled _ fun j => (hPR (f j)).1)
  · have gen : ∀ f : Fin a → Fin m, ∃ B ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : α ⊕ β => n) K 1 k',
        D ^ (n * (b - 1) + n + a) * (T (∏ j, P (f j)) - weighted_assignment_eval ^ a * B) ∈
          evaluation_submodule_bounded_height_framework p K n k' (rel p K n den num) * weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k' := by
      intro f
      refine ⟨T (∏ j, R (f j)), factorial_degree_bound _ (power_in_filtration_scaled _ fun j => (hPR (f j)).2.2.1), ?_⟩
      have h_homogeneous_in_set := product_difference_divisibility (den := den) (num := num) (fun j => P (f j)) (fun j => R (f j)) weighted_assignment_eval
        fun j => (hPR (f j)).2.2.2.2
      have total_coeff_degree : ∏ j, P (f j) - weighted_assignment_eval ^ a * ∏ j, R (f j) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : α ⊕ β => n) K 1 b := by
        refine sub_mem (filtered_module_monotone_in_threshold (power_in_filtration_scaled _ fun j => (hPR (f j)).2.1) ?_)
          (filtered_module_monotone_in_threshold (norm_set_mul (pow_mem_valuation_set_graded_ideal_witt_constructions_2 h_in_ideal a) (power_in_filtration_scaled _ fun j => (hPR (f j)).2.2.1)) ?_)
        · exact_mod_cast hab k (by omega)
        · have := hab (1 + k) (by omega)
          have h' : ((a * (1 + k) : ℕ) : ℝ) ≤ (b : ℝ) := by exact_mod_cast this
          push_cast at h' ⊢
          linarith [h']
      have hT := h_remainder_6 b _ hb1 total_coeff_degree h_homogeneous_in_set
      rw [h_eval_le_perturbed] at hT
      have h_mem_5 : T (∏ j, P (f j) - weighted_assignment_eval ^ a * ∏ j, R (f j)) = T (∏ j, P (f j)) - weighted_assignment_eval ^ a * T (∏ j, R (f j)) := by
        rw [map_sub, hxb, witt_map_eq_pull_inl, ← map_pow, h_t_exists]
      rw [h_mem_5] at hT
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
  · set Y : local_chart_data_theta_series_lie_algebra K n (α ⊕ β) := ∑ i, pull p K n Sum.inl (A i) * P i with h_y_def_4
    have h_decomp_14 : Y ^ a = ∑ f : Fin a → Fin m, pull p K n Sum.inl (∏ j, A (f j)) * ∏ j, P (f j) := by
      rw [h_y_def_4, ← Fin.prod_const, Finset.prod_univ_sum (fun _ => Finset.univ)
        (fun _ i => pull p K n Sum.inl (A i) * P i), Fintype.piFinset_univ]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [Finset.prod_mul_distrib, map_prod]
    have h_homogeneous_in_set : witt_vanishing_criterion p K n den num ((D * H) ^ a - Y ^ a) := power_difference_divisibility_witt_vector_filtration_frobenius a hY
    have eval_option_bound : Y ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : α ⊕ β => n) K 1 (k + k) :=
      Submodule.sum_mem _ fun i _ => norm_set_mul ((h_iterated_exp_prop Sum.inl Sum.inl_injective).1 1 _ _ (hPR i).2.2.2.1) (hPR i).2.1
    have total_coeff_degree : (D * H) ^ a - Y ^ a ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : α ⊕ β => n) K 1 b := by
      refine sub_mem (filtered_module_monotone_in_threshold (pow_mem_valuation_set_graded_ideal_witt_constructions_2 (norm_set_mul hD hH) a) ?_) (filtered_module_monotone_in_threshold (pow_mem_valuation_set_graded_ideal_witt_constructions_2 eval_option_bound a) ?_)
      · exact_mod_cast hab (N + κ) (by omega)
      · exact_mod_cast hab (k + k) (by omega)
    have hT := h_remainder_6 b _ hb1 total_coeff_degree h_homogeneous_in_set
    rw [h_eval_le_perturbed] at hT
    have h_divisor_exists_2 : (D * H) ^ a = pull p K n Sum.inl
        (((witt_eval_hom_witt_vector_polynomial_idioms p K (teichm_ller_lift p (fun _ : α => n) K) den).coeff 0 ^ p ^ (n - 1) * d_minus p _ K (rename e h)) ^ a) := by
      rw [map_pow, map_mul, (h_iterated_exp_prop Sum.inl Sum.inl_injective).2.2.2.1, rename_rename, ← norm_eq_coeff_zero_pow]
      rfl
    have t_pow_eq_mul_pow : T ((D * H) ^ a) = (D * H) ^ a * D ^ (n * 1) := by
      conv_lhs => rw [← mul_one ((D * H) ^ a), h_divisor_exists_2, h_t_exists, analytic_approx_2, ← h_divisor_exists_2]
    have hTY : T (Y ^ a) = ∑ f : Fin a → Fin m, pull p K n Sum.inl (∏ j, A (f j)) * T (∏ j, P (f j)) := by
      rw [h_decomp_14, map_sum]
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
      refine filtered_module_monotone_in_threshold (norm_set_mul (pow_mem_valuation_set_graded_ideal_witt_constructions_2 hD _) (h_weight_graded_ideal _ (power_in_filtration_scaled _ fun j => (hPR (f j)).2.2.2.1))) ?_
      have h1 : n * (b - 1) * N ≤ n * N * b := by
        rw [show n * (b - 1) * N = n * N * (b - 1) by ring]
        exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      have h3 : n * (b - 1) * N + a * k ≤ k' := by rw [hk']; omega
      have h2 := (Nat.cast_le (α := ℝ)).2 h3
      push_cast at h2 ⊢
      linarith

private theorem growth_bound_nine_power {A : ℕ} {G G' : ℕ → ℕ} (hG : matrix_reduction_relation A G G') (x : ℕ) :
    (A + x + 2) ^ 9 ≤ G' x := by
  have h_growth_axioms : ∀ y, (A + y + 2) ^ (A + 10) ^ 2 ≤ G y := hG.1.2
  have hpos : (A + 10) ^ 2 ≠ 0 := by positivity
  have fiber_product_construction : id ≤ G := fun y =>
    (Nat.le_add_left y A).trans ((Nat.le_succ _).trans ((Nat.le_succ _).trans
      ((Nat.le_self_pow hpos _).trans (h_growth_axioms y))))
  have z_sub_x_ne_zero : x ≤ G^[8] x := Function.id_le_iterate_of_id_le fiber_product_construction 8 x
  have h_sub_ne_zero : G x ≤ G^[9] x := by
    rw [Function.iterate_succ_apply']
    exact hG.1.1 z_sub_x_ne_zero
  have exp_nilpotent_intertiner : 9 ≤ (A + 10) ^ 2 :=
    (by norm_num : 9 ≤ 10 ^ 2).trans (Nat.pow_le_pow_left (Nat.le_add_left 10 A) 2)
  calc (A + x + 2) ^ 9 ≤ (A + x + 2) ^ (A + 10) ^ 2 := Nat.pow_le_pow_right (by omega) exp_nilpotent_intertiner
    _ ≤ G x := h_growth_axioms x
    _ ≤ G^[9] x := h_sub_ne_zero
    _ ≤ G' x := hG.2 x

private theorem quartic_le_ninth_power {S : ℕ} (hS : 2 ≤ S) :
    4 * S ^ 4 + 5 * S ^ 3 + 10 * S ^ 2 + 4 * S + 2 ≤ S ^ 9 := by
  have h1 : 1 ≤ S := by omega
  have h2 : S ≤ S ^ 2 := by nlinarith
  have h3 : S ^ 2 ≤ S ^ 3 := by nlinarith
  have h4 : S ^ 3 ≤ S ^ 4 := by nlinarith
  have h5 : 32 ≤ S ^ 5 := by
    calc 32 = 2 ^ 5 := by norm_num
      _ ≤ S ^ 5 := Nat.pow_le_pow_left hS 5
  have h_sub_ne_zero : S ^ 9 = S ^ 4 * S ^ 5 := by ring
  have h_a4_ne_zero : 1 ≤ S ^ 4 := by nlinarith
  rw [h_sub_ne_zero]
  nlinarith

theorem hypothesis_bundle_number_field_approximation_and_witt_vectors.witt_vector_transfer_auxiliary_polynomial_vanishing : skew_product_data witt_vector_transfer_teichmuller_lift_construction := by
  intro A G G' hG n N hn
  refine ⟨(n * N + N + 1) * 1, ?_, fun k κ a => ?_⟩
  · refine le_trans ?_ (growth_bound_nine_power hG (n + N))
    have hS : 2 ≤ A + (n + N) + 2 := by omega
    have hq := quartic_le_ninth_power hS
    have hn' : n ≤ A + (n + N) + 2 := by omega
    have hN' : N ≤ A + (n + N) + 2 := by omega
    have hm : n * N ≤ (A + (n + N) + 2) ^ 2 := by
      rw [sq]
      exact Nat.mul_le_mul hn' hN'
    nlinarith
  refine ⟨n * (a * (N + κ + 2 * k + 1) + 1 - 1) + n + a,
    (a * (N + κ + 2 * k + 1) + 1) + n * N * (a * (N + κ + 2 * k + 1) + 1) + (a + n) * N + a * k +
      (n * N + N + 1) * 1, ?_, fun p _ K α β σ _ _ _ _ den num e u τ γ t₀ hden hnum scaled_eval_bound_2 hτ weighted_monomial_function =>
      witt_vector_schmidt_step witt_vector_aux_base_property N hn k κ a _ rfl p K α β σ den num e u τ γ t₀ hden hnum
        scaled_eval_bound_2 hτ weighted_monomial_function⟩
  refine le_trans ?_ (growth_bound_nine_power hG (n + N + k + κ + a))
  set S := A + (n + N + k + κ + a) + 2 with h_s_def_3
  have hS : 2 ≤ S := by omega
  have hnS : n ≤ S := by omega
  have h_contradiction_2 : N ≤ S := by omega
  have h_local_property : k ≤ S := by omega
  have h_kappa_le_s : κ ≤ S := by omega
  have haS : a ≤ S := by omega
  rw [Nat.add_sub_cancel]
  calc n * (a * (N + κ + 2 * k + 1)) + n + a +
        ((a * (N + κ + 2 * k + 1) + 1) + n * N * (a * (N + κ + 2 * k + 1) + 1) + (a + n) * N +
          a * k + (n * N + N + 1) * 1)
      ≤ S * (S * (S + S + 2 * S + 1)) + S + S +
        ((S * (S + S + 2 * S + 1) + 1) + S * S * (S * (S + S + 2 * S + 1) + 1) + (S + S) * S +
          S * S + (S * S + S + 1) * 1) := by gcongr
    _ = 4 * S ^ 4 + 5 * S ^ 3 + 10 * S ^ 2 + 4 * S + 2 := by ring
    _ ≤ S ^ 9 := quartic_le_ninth_power hS

end bounded_height_framework_2.V.four_distinct_indices
