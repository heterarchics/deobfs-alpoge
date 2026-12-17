import Proofs.analytic_deformation_zeros
import Proofs.polynomial_interpolation_bound
import Proofs.derivation_determinant_bounds
set_option autoImplicit false
noncomputable section
namespace good_triples_height.matrix_entry_bound_diophantine_approximation_bounds_7
open Matrix Complex matrix_quadratic_form_bounds theta_series_lie_algebra
open MvPolynomial (aeval)
open approximation_growth_bounds (growth_param_conditions iterated_power_tower_bounded_height_finiteness Le)
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation (vector_field_and_frame_conditions ht poly_size_bound coercion_difference two_pow_d_le_D)
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation.ultrametric_germ_davenport
open good_triples_height.H (sqrt_trace_subharmonic)
variable {g r M N : ℕ} {k : vector_field_and_frame_conditions} {X α : Type} [Fintype X] [Fintype α] {D : bound_predicate g r M k X α}

theorem aeval_coe_commute_height_bounds_and_homogenization {C : Type} (ζ : k) (u p q : C → k) (P : MvPolynomial (Option (Fin 4 × C)) ℚ) :
    ((aeval (option_eval_selector ζ u p q) P : k) : ℂ) = aeval (option_eval_selector (ζ : ℂ) (fun c => u c) (fun c => p c) fun c => q c) P :=
  (ring_hom_commutes_with_aeval_witt_vector_pair_constructions (algebraMap k ℂ) _ P).trans (congrArg (aeval · P) (option_eval_selector_naturality (algebraMap k ℂ) (map_inv₀ _) ζ u p q))
theorem inverse_two_recursive_bound [NumberField k] : recursive_sequence_def (2⁻¹ : k) ≤ 1 := by
  have := Height.logHeight₁_add_le (1 : k) 1
  rw [one_add_one_eq_two, Height.logHeight₁_one, NumberField.totalWeight_eq_finrank] at this
  rw [recursive_sequence_def, Height.logHeight₁_inv]
  refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
  nlinarith [Real.log_le_sub_one_of_pos two_pos, Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ k)]
namespace bound_predicate.base_change_data
variable (h : D.base_change_data N)
include h
theorem denominator_nonzero_interpolant_existence_and_cardinality_3 (c : congruent_mod_n M D.T) (o : optional_ordered_pair r) : poly_size_bound M (delta_i D.T) (c.1 o) (cross_block_apply D.T o) ≠ 0 :=
  left_ne_zero_of_mul (co_gaussian_formula h.mem.1 o (c.1 o) ▸ c.2 o)
theorem x_inl_ratio_formula (c : congruent_mod_n M D.T) (o : optional_ordered_pair r) (b : separating_model_data g M) :
    (D.x (c, .inl (o, b)) : ℂ) = poly_size_bound M (delta_i D.T) b (cross_block_apply D.T o) / poly_size_bound M (delta_i D.T) (c.1 o) (cross_block_apply D.T o) :=
  (h.x c _).trans (by rw [combined_gauge_map, Sum.elim_inl, co_gaussian_formula h.mem.1, co_gaussian_formula h.mem.1, mul_div_mul_right _ _ (torus_fourier_theta_series.complex_exp_ne_zero_torus_fourier_theta_series _)])
theorem l_ne_zero_one (c : congruent_mod_n M D.T) (χ : X) : D.x (c, .inr χ) ≠ 0 := fun e =>
  Finset.prod_ne_zero_iff.2 (fun o _ => zpow_ne_zero _ (c.2 o)) ((h.x c (.inr χ)).symm.trans (congrArg Subtype.val e))
theorem evaluation_formula_interpolant_existence_and_cardinality_3 {v : D.combined_index_type_admissible_pair_data_bundle → k} {Δ} (t : D.topologically_nilpotent_approx v Δ) (o : optional_ordered_pair r) (b : separating_model_data g M) :
    (D.saturation_set v (o, b) : ℂ) = coercion_difference M (delta_i D.T) (D.c₀.1 none) 0 (cross_block_apply Δ o) b := by
  rw [h.A o]
  exact (map_sum (algebraMap k ℂ) _ _).trans (Finset.sum_congr rfl fun c _ =>
    (map_mul _ _ _).trans (congrArg (_ * ·) ((t.2.2 D.c₀).1 (o, c))))
theorem linear_combination_of_evaluations {c : congruent_mod_n M D.T} {o : optional_ordered_pair r} {A : separating_model_data g M → k} {b : separating_model_data g M} (e : ∀ w, coercion_difference M (delta_i D.T) (D.c₀.1 none) 0 w b =
    ∑ a, A a * coercion_difference M (delta_i D.T) (c.1 o) (cross_block_apply D.T o) w a) {v : D.combined_index_type_admissible_pair_data_bundle → k} (t : ∃ Δ, D.topologically_nilpotent_approx v Δ) :
    D.saturation_set v (o, b) = ∑ a, A a * v (c, .inl (o, a)) := t.elim fun _ t => Subtype.ext ((h.evaluation_formula_interpolant_existence_and_cardinality_3 t o b).trans ((e _).trans
  ((map_sum (algebraMap k ℂ) _ _).trans (Finset.sum_congr rfl fun a _ =>
    (map_mul _ _ _).trans (congrArg (_ * ·) ((t.2.2 c).1 (o, a))))).symm))
theorem delta_x_expansion_sum (c : congruent_mod_n M D.T) (o : optional_ordered_pair r) (a : separating_model_data g M) : ∃ J : separating_model_data g M → k, ∀ v : D.combined_index_type_admissible_pair_data_bundle → k, (∃ Δ, D.topologically_nilpotent_approx v Δ) →
    v (c, .inl (o, a)) = ∑ b, J b * D.saturation_set v (o, b) :=
  ⟨fun b => aeval (option_eval_selector D.ζ D.u 0 fun e => D.x (c, .inl (o, e))) (D.𝒟 (c.1 o) a b), fun v ⟨Δ, t⟩ => Subtype.ext
    (((t.2.2 c).1 (o, a)).trans (((h.cons_vector_def _ _ (cross_block_apply Δ o) (h.denominator_nonzero_interpolant_existence_and_cardinality_3 c o)).1 a).trans ((map_sum (algebraMap k ℂ) _ _).trans
      (Finset.sum_congr rfl fun b _ => (map_mul _ _ _).trans (congrArg₂ (· * ·) ((aeval_coe_commute_height_bounds_and_homogenization ..).trans (by
        simp only [h.ζ, h.u, h.x_inl_ratio_formula]; rfl)) (h.evaluation_formula_interpolant_existence_and_cardinality_3 t o b)))).symm))⟩
theorem inr_point_difference_expansion (c : congruent_mod_n M D.T) (χ : X) : ∃ J : coefficient_sum_type g r M → k, ∀ v : D.combined_index_type_admissible_pair_data_bundle → k, (∃ Δ, D.topologically_nilpotent_approx v Δ) →
    D.d_dx2 v (c, χ) - D.d_dx2 v (D.c₀, χ) = ∑ p, J p * D.saturation_set v p := by
  choose J left_kernel_of_one_minus_eps using fun o => h.delta_x_expansion_sum D.c₀ o (c.1 o)
  refine ⟨fun p => D.e χ p.1 * ((D.x (D.c₀, .inl (p.1, c.1 p.1)))⁻¹ * J p.1 p.2), fun v t => ?_⟩
  simp only [Fintype.sum_prod_type, mul_assoc, ← Finset.mul_sum, ← left_kernel_of_one_minus_eps _ v t]
  obtain ⟨Δ, t⟩ := t
  refine Subtype.ext ?_
  push_cast
  rw [(t.2.2 c).2, (t.2.2 D.c₀).2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun o _ => ?_
  have := difference_of_log_derivatives h.mem.2 (cross_block_apply D.T o) (cross_block_apply Δ o) (s := 0) (by rw [zero_smul, add_zero]; exact h.denominator_nonzero_interpolant_existence_and_cardinality_3 D.c₀ o)
    (by rw [zero_smul, add_zero]; exact h.denominator_nonzero_interpolant_existence_and_cardinality_3 c o)
  rw [zero_smul, add_zero] at this
  rw [← mul_sub, bracket_scaled, bracket_scaled, add_sub_add_right_eq_sub, h.x_inl_ratio_formula, (t.2.2 D.c₀).1]
  exact congrArg _ this.symm
theorem vanishing_implies_zero_at_c0 {δ : D.combined_index_type_admissible_pair_data_bundle → k} (z : D.saturation_set δ = 0) : D.commutation_with δ 0 D.c₀ = 0 := funext fun χ => by
  refine sub_eq_zero.2 (Finset.sum_eq_zero fun o _ => mul_eq_zero_of_right _ (Subtype.ext ((aeval_coe_commute_height_bounds_and_homogenization ..).trans ?_))).symm
  have := (h.cons_vector_def _ _ 0 (h.denominator_nonzero_interpolant_existence_and_cardinality_3 D.c₀ o)).2
  rw [show coercion_difference M (delta_i D.T) (D.c₀.1 none) 0 0 = 0 from funext fun c => by simp [coercion_difference]] at this
  simp only [h.ζ, h.u, h.x_inl_ratio_formula, z]
  exact this.symm.trans (by simp [two_pow_d_le_D])
theorem exists_integral_point_in_submodule (v : AbsoluteValue k ℝ) : ∃ c, D.co_valuation_minimality v c := by
  have : Nonempty (separating_model_data g M) := ⟨D.c₀.1 none⟩
  choose c hc using fun o => Finite.exists_max fun b => v (D.x (D.c₀, .inl (o, b)))
  have ne : ∀ o, theta_series_lie_algebra.co M D.T (o, c o) ≠ 0 := fun o e => by
    have a : D.x (D.c₀, .inl (o, c o)) = 0 := Subtype.ext ((h.x _ _).trans (div_eq_zero_iff.2 (.inl e)))
    have b : D.x (D.c₀, .inl (o, D.c₀.1 o)) = 1 := Subtype.ext ((h.x _ _).trans (div_self (D.c₀.2 o)))
    have := hc o (D.c₀.1 o)
    rw [a, b, map_one, map_zero] at this
    exact not_lt.2 this one_pos
  refine ⟨⟨c, ne⟩, fun p => ?_⟩
  have : D.x (⟨c, ne⟩, .inl p) = D.x (D.c₀, .inl p) / D.x (D.c₀, .inl (p.1, c p.1)) := Subtype.ext ((h.x _ _).trans
    ((map_div₀ (algebraMap k ℂ) _ _).trans ((congrArg₂ (· / ·) (h.x _ _) (h.x _ _)).trans
      (div_div_div_cancel_right₀ (D.c₀.2 p.1) _ _))).symm)
  rw [this, map_div₀]
  exact div_le_one_of_le₀ (hc p.1 p.2) (v.nonneg _)
theorem cardinality_bounds_by_N : Fintype.card (D.combined_index_type_admissible_pair_data_bundle ⊕ D.Φ) ≤ N ∧ Fintype.card (coefficient_sum_type g r M) ≤ N ∧ Fintype.card X ≤ N ∧
    Fintype.card (optional_ordered_pair r × Option (Fin 4 × separating_model_data g M)) ≤ N ∧ Fintype.card (optional_ordered_pair r) ≤ N ∧ Fintype.card (separating_model_data g M) ≤ N := by
  have a := h.card
  have b : Fintype.card D.Φ ≤ Fintype.card D.combined_index_type_admissible_pair_data_bundle := Fintype.card_le_of_injective (Prod.map id Sum.inr : D.Φ → D.combined_index_type_admissible_pair_data_bundle)
    (Function.injective_id.prodMap Sum.inr_injective)
  have c : _ ≤ Fintype.card D.combined_index_type_admissible_pair_data_bundle := Fintype.card_le_of_injective (Prod.mk D.c₀ : _ → D.combined_index_type_admissible_pair_data_bundle) (Prod.mk_right_injective _)
  have d := Fintype.card_le_of_injective (fun p : optional_ordered_pair r × Option (Fin 4 × separating_model_data g M) =>
    (.inr (.inl (p.1, false, p.2)) : α ⊕ has_base_supp g r M X)) fun p q e => by simpa [Prod.ext_iff] using e
  have e : _ ≤ Fintype.card (coefficient_sum_type g r M) := Fintype.card_le_of_injective (fun o : optional_ordered_pair r => (o, D.c₀.1 none))
    (Prod.mk_left_injective _)
  have f : _ ≤ Fintype.card (coefficient_sum_type g r M) := Fintype.card_le_of_injective (Prod.mk none) (Prod.mk_right_injective _)
  rw [Fintype.card_sum] at c ⊢
  omega
end bound_predicate.base_change_data

def local_data_structure_p_adic_valuation_galois_2 {ν : Type} {ρ : ℕ} (v : AbsoluteValue k ℝ) (ι : D.combined_index_type_admissible_pair_data_bundle → ν) (x : ν → k) (theta_log_map : ν → Bool) (d : Fin ρ → ν → k)
    (c : congruent_mod_n M D.T) (w : Fin ρ → k) (b : ℝ) : Prop := 1 ≤ b ∧ ((∃ p, w = fun i => D.saturation_set (d i ∘ ι) p) ∨
  (∃ χ, w = fun i => D.d_dx2 (d i ∘ ι) (c, χ)) ∨ ∃ j, theta_log_map j = false ∧ (w = fun i => d i j) ∧ max 1 (v (x j)) ^ 2 ≤ b)
theorem use [NumberField k] (h : D.base_change_data N) {γ ν : Type} [Fintype γ] [Fintype ν] {κ : γ → k}
    (hκ : Set.range D.int_matrix_to_ring_hom ⊆ Set.range κ) {W : Submodule k (ν → k)} {x : ν → k} {Y : ℝ} (fr : valuation_bound_condition_height_growth_bounds_2 W x D.option_condition Y)
    (hY : ht κ + 1 ≤ Y) (hν : Fintype.card ν ≤ N) (ι : D.combined_index_type_admissible_pair_data_bundle → ν) (hx : ∀ j, x (ι j) = D.x j) (theta_log_map : ν → Bool)
    (l1 : ∀ j, theta_log_map (ι j) = j.2.isRight) {ρ a n : ℕ} (a0 : 0 < a) (a3 : a ≤ 3) (hn : n ≤ iterated_power_tower_bounded_height_finiteness 5 N) {d : Fin ρ → ν → k}
    (hρ : ρ = Module.finrank k W) (hd : ∀ i, d i ∈ W ∧ ∃ Δ, D.topologically_nilpotent_approx (d i ∘ ι) Δ) {y y' : k} (y0_in_domain_X : y' ≠ 0)
    (H : ∀ (v : AbsoluteValue k ℝ) c (E P : ℝ), D.co_valuation_minimality v c → ultrametric_bounded_ultrametric_germ_davenport v E → v 2⁻¹ ≤ E → (∀ z ∈ Set.range κ, v z ≤ E) →
      (∀ (w : Fin ρ → Fin ρ → k) (b : Fin ρ → ℝ), (∀ j, local_data_structure_p_adic_valuation_galois_2 v ι x theta_log_map d c (w j) (b j)) → v (of w).det ≤ P * ∏ j, b j) →
        v y ≤ E ^ n * P ^ a ∧ v y' ≤ E ^ n * P ^ a) : recursive_sequence_def (y / y') ≤ iterated_power_tower_bounded_height_finiteness 8 N * Y := by
  classical
  have : Nonempty (separating_model_data g M) := ⟨D.c₀.1 none⟩
  have h_rho_le_n : ρ ≤ N := hρ.trans_le (W.finrank_le.trans ((Module.finrank_fintype_fun_eq_card k).trans_le hν))
  refine (fr (Option γ) ρ a (n + (Fintype.card (Fin ρ → separating_model_data g M) + N * ρ) * a) d theta_log_map (fun o => o.elim 2⁻¹ κ) y y' a0 hρ
    (fun i => (hd i).1) y0_in_domain_X fun v => ?_).trans ?_
  · obtain ⟨c, hb⟩ := h.exists_integral_point_in_submodule v
    refine ⟨{j | theta_log_map j = true → ∃ χ, j = ι (c, .inr χ)}, fun j hj e => ?_, fun E R hE ht hR hM => ?_⟩
    · obtain ⟨χ, rfl⟩ := hj e
      rw [hx]
      exact ⟨h.l_ne_zero_one c χ, fun O => h.tor v c χ O hb⟩
    have t2 : ∀ z ∈ Set.range κ, v z ≤ E := by rintro _ ⟨z, rfl⟩; exact ht (some z)
    have mu_prime_at_base : 1 ≤ E ^ N := one_le_pow₀ hE.1
    have coordinate_cell : ∀ j, theta_log_map j = false → (theta_log_map j = true → ∃ χ, j = ι (c, .inr χ)) ∧ (scaled_matrix_entry theta_log_map x d j = fun i => d i j) ∧
        conditional_weight_sq v theta_log_map x j = max 1 (v (x j)) ^ 2 := fun j e =>
      ⟨fun z => absurd (e.symm.trans z) Bool.false_ne_true, funext fun i => by simp [scaled_matrix_entry, e], by simp [conditional_weight_sq, e]⟩
    have := H v c E (E ^ (Fintype.card (Fin ρ → separating_model_data g M) + N * ρ) * R) hb hE (ht none) t2 fun w b hr => by
      have bound_iterated : ∀ j, b j ≤ E ^ N * b j := fun j => le_mul_of_one_le_left (zero_le_one.trans (hr j).1) mu_prime_at_base
      have index_three : ∀ j, 0 ≤ E ^ N * b j := fun j => (zero_le_one.trans (hr j).1).trans (bound_iterated j)
      refine (det_valuation_product_bound (C := separating_model_data g M) hE hR (fun j => (conditional_weight_pos _ _ _ _).le) hM index_three fun j => ?_).trans (le_of_eq ?_)
      · obtain ⟨a1, ⟨⟨o, e⟩, a2⟩ | ⟨χ, a2⟩ | ⟨f, a0, a2, a3⟩⟩ := hr j
        · obtain ⟨A, a3, a_le_t_minus_invR_times_J_with_Q⟩ := h.om v E c o hE (ht none)
            (fun e => ⟨t2 _ (hκ ⟨.inr (some (0, e)), rfl⟩), t2 _ (hκ ⟨.inr (some (1, e)), rfl⟩)⟩) hb
          refine ⟨A e, fun c' => ι (c, .inl (o, c')), a2.trans (funext fun i => (h.linear_combination_of_evaluations (a_le_t_minus_invR_times_J_with_Q · e) (hd i).2).trans ?_),
            fun c' => ⟨(coordinate_cell _ (l1 _)).1, mul_le_mul (a3 e c') (le_trans ?_ a1) (conditional_weight_pos _ _ _ _).le (zero_le_one.trans mu_prime_at_base)⟩⟩
          · rw [Finset.sum_apply]
            exact Finset.sum_congr rfl fun c' _ => congrArg (A e c' * ·) (congrFun (coordinate_cell _ (l1 _)).2.1 i).symm
          · exact ((coordinate_cell _ (l1 (c, .inl (o, c')))).2.2.trans (by rw [hx, max_eq_left (hb _), one_pow])).le
        · exact multiplicative_submultiplicative.one' (index_three j) ⟨ι (c, .inr χ), fun _ => ⟨χ, rfl⟩, a2.trans (funext fun i => by simp [scaled_matrix_entry, l1, hx, bound_predicate.d_dx2]),
            le_trans (by simp [conditional_weight_sq, l1]) (a1.trans (bound_iterated j))⟩
        · exact multiplicative_submultiplicative.one' (index_three j) ⟨f, (coordinate_cell f a0).1, a2.trans (coordinate_cell f a0).2.1.symm, (coordinate_cell f a0).2.2.trans_le (a3.trans (bound_iterated j))⟩
      · rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
        ring
    rwa [mul_pow, ← mul_assoc, ← pow_mul, ← pow_add] at this
  have kappa_injective : 0 ≤ ht κ := (height_bounds_and_theta_series_approximation.ultrametric_germ_davenport.ht_eq_sum κ).symm ▸ Finset.sum_nonneg fun _ _ => normalized_log_height_nonneg_ultrametric_germ_davenport _
  have b : a + 2 * (n + (Fintype.card (Fin ρ → separating_model_data g M) + N * ρ) * a) ≤ iterated_power_tower_bounded_height_finiteness 8 N :=
    ((Le.self_2 (by omega)).add (Le.mul Le.rational_num_bound (Le.add (fun _ => hn) ((((Le.le_of_le_R h_rho_le_n).le_fin_card.le_fun_card (Le.le_of_le_R h.cardinality_bounds_by_N.2.2.2.2.2)).add
      ((Le.le_of_le_R le_rfl).mul (Le.le_of_le_R h_rho_le_n))).mul (Le.self_2 (by omega))))) : Le 8 N _) h.tower_one_lower_bound
  generalize n + (Fintype.card (Fin ρ → separating_model_data g M) + N * ρ) * a = m at b
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.2 b) (by linarith))
  rw [height_bounds_and_theta_series_approximation.ultrametric_germ_davenport.ht_eq_sum, Fintype.sum_option, Nat.cast_add, add_mul, Nat.cast_mul, mul_comm _ (m : ℝ), mul_assoc]
  refine add_le_add_right (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg m)) _
  have := inverse_two_recursive_bound (k := k)
  change recursive_sequence_def (2⁻¹ : k) + ∑ i, recursive_sequence_def (κ i) + 1 ≤ _
  rw [← height_bounds_and_theta_series_approximation.ultrametric_germ_davenport.ht_eq_sum, Nat.cast_ofNat]
  linarith
theorem weight_entry_bound [NumberField k] (hN : growth_param_conditions N) {β : Type} [Fintype β] (c : Fintype.card β ≤ N) {Y : ℝ} (covering_property_fast_growing_bounds_algebraic : 0 ≤ Y) {y : β → k}
    (h : ∀ i, recursive_sequence_def (y i) ≤ iterated_power_tower_bounded_height_finiteness 8 N * Y) : ht y ≤ iterated_power_tower_bounded_height_finiteness 9 N * Y := by
  rw [height_bounds_and_theta_series_approximation.ultrametric_germ_davenport.ht_eq_sum]
  refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => h i).trans ?_
  rw [nsmul_eq_mul, ← mul_assoc, ← Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (((Le.le_of_le_R c).mul (fun _ => le_rfl) : Le 9 N _) hN)) covering_property_fast_growing_bounds_algebraic

theorem star_preserves_lie_bracket : galois_orbit_coverage := by
  classical
  intro g r M k _ X α γ _ _ _ D N κ h hκ W Y ρ d φ hρ hd ⟨J, left_kernel_of_one_minus_eps⟩ sym_implies hc fr hY
  obtain ⟨c1, -, abs_le_one_cases, main_result_step_three, linear_bound_coefficient, -⟩ := h.cardinality_bounds_by_N
  have kappa_injective : 0 ≤ ht κ := (height_bounds_and_theta_series_approximation.ultrametric_germ_davenport.ht_eq_sum κ).symm ▸ Finset.sum_nonneg fun _ _ => normalized_log_height_nonneg_ultrametric_germ_davenport _
  refine weight_entry_bound h.tower_one_lower_bound abs_le_one_cases (by linarith) fun χ => ?_
  rw [← div_one (D.commutation_with _ _ _ χ)]
  refine use h hκ fr hY c1 .inl (fun _ => rfl) (Sum.elim (fun j => j.2.isRight) fun _ => false) (fun _ => rfl)
    (a := 3) (n := iterated_power_tower_bounded_height_finiteness 4 N + 1) (by norm_num) le_rfl ((Le.add (fun _ => le_rfl) Le.rational_num_bound : Le 5 N _) h.tower_one_lower_bound)
    (d := fun i => Sum.elim (d i) (φ i)) hρ hd one_ne_zero fun v c E R hb hE h2 ht H => ?_
  have h1 : ∀ j, local_data_structure_p_adic_valuation_galois_2 v .inl (Sum.elim D.x (D.d_dx2 (d 0))) (Sum.elim (fun j => j.2.isRight) fun _ => false)
      (fun i => Sum.elim (d i) (φ i)) c (fun i => if j = i then 1 else 0) 1 := fun j =>
    ⟨le_rfl, .inl ⟨J j, funext fun i => (congrFun (congrFun left_kernel_of_one_minus_eps j) i).symm⟩⟩
  have a1 := absolute_value_entry_bound v H h1 0 (h1 0)
  have a2 := absolute_value_entry_bound v H h1 0 ⟨le_rfl, .inr (.inl ⟨χ, rfl⟩)⟩
  have a3 := absolute_value_entry_bound v H h1 0 ⟨one_le_pow₀ (le_max_left _ _), .inr (.inr ⟨.inr (c, χ), rfl, rfl, le_rfl⟩)⟩
  have s : sqrt_trace_subharmonic (iterated_power_tower_bounded_height_finiteness 1 N) (-∑ o, D.e χ o * MvPolynomial.rename (Prod.mk o) (D.W (c.1 o))) :=
    (good_triples_height.H.sqrt_trace_subharmonic.height_sum_le_bounded_arithmetic_instances_3 fun o _ => (good_triples_height.H.sqrt_trace_subharmonic.int ((h.e χ).2 o)).mul ((h.sq _).1.project_all _)).neg_2.mono (le_trans (by
      rw [Finset.card_univ]; omega) ((Le.mul (a := 3) Le.rational_num_bound (Le.le_of_le_R le_rfl) : Le 1 N _) h.tower_one_lower_bound))
  have a_le_t_minus_invR_times_J_with_Q := good_triples_height.H.mv_polynomial_bounded_by_power _ k v E _ (fun p : optional_ordered_pair r × _ => option_eval_selector D.ζ D.u (fun b => D.saturation_set (d 0) (p.1, b))
    (fun b => D.x (c, .inl (p.1, b))) p.2) _ (h.tower_one_lower_bound.iterated_power_tower_bounded_height_finiteness 1) (main_result_step_three.trans (approximation_growth_bounds.iterate_extensive 1 N)) s hE h2 fun p =>
      option_eval_selector_preserves_property (fun z => v z ≤ E) (ht _ (hκ ⟨.inr none, rfl⟩))
        (fun e => ⟨ht _ (hκ ⟨.inr (some (0, e)), rfl⟩), ht _ (hκ ⟨.inr (some (1, e)), rfl⟩)⟩)
        (fun e => ht _ (sym_implies ⟨_, rfl⟩)) (fun e => (hb _).trans hE.1) p.2
  obtain ⟨bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ := real_exponent_bound_triple hE.1 ((map_one v).ge.trans ((congrArg v (if_pos rfl)).ge.trans a1)) a2 a3 a_le_t_minus_invR_times_J_with_Q
    (approximation_growth_bounds.polynomial_ring_hom_composition 3 1 N).le
  refine ⟨?_, (map_one v).le.trans card_le_two_pow_T⟩
  rw [← hc c, pow_succ', mul_assoc, bound_predicate.commutation_with, sub_eq_add_neg]
  refine hE.add bound_iterated (le_trans (le_of_eq (congrArg v ?_)) k_leq_R_bound)
  simp only [map_neg, map_sum, map_mul, map_intCast, MvPolynomial.aeval_rename]
  rfl

theorem diophantine_property_transfer : spectral_character_approximation := by
  classical
  intro g r M k _ X α γ _ _ _ D N κ h hκ W Y vanishing_propagation mk_indexed_function fr hY
  obtain ⟨c1, c2, -⟩ := h.cardinality_bounds_by_N
  rw [Fintype.card_sum] at c1
  have kappa_injective : 0 ≤ ht κ := (height_bounds_and_theta_series_approximation.ultrametric_germ_davenport.ht_eq_sum κ).symm ▸ Finset.sum_nonneg fun _ _ => normalized_log_height_nonneg_ultrametric_germ_davenport _
  have covering_property_fast_growing_bounds_algebraic : 0 ≤ Y := by linarith
  obtain ⟨ρ, hρ⟩ := Nat.exists_eq_succ_of_ne_zero (_root_.mt Submodule.finrank_eq_zero.1 vanishing_propagation)
  let B := Module.finBasisOfFinrankEq k W hρ
  obtain ⟨Ω, sym_implies⟩ : ∃ Ω : coefficient_sum_type g r M → Fin (ρ + 1) → k, ∀ p, Ω p = fun i => D.saturation_set (B i) p := ⟨_, fun _ => rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : congruent_mod_n M D.T → X → Fin (ρ + 1) → k, ∀ c χ, L c χ = fun i => D.d_dx2 (B i) (c, χ) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨tuple_x, m, inj, hcb⟩ : ∃ tuple_x : (Fin (ρ + 1) → k) → D.combined_index_type_admissible_pair_data_bundle → k, (∀ x, tuple_x x ∈ W) ∧ (∀ x, tuple_x x = 0 → x = 0) ∧
      ∀ x j, tuple_x x j = ∑ i, (B i).1 j * x i := ⟨fun x => (∑ i, x i • B i).1, fun x => Subtype.property _, fun x e =>
    funext (Fintype.linearIndependent_iff.1 B.linearIndependent x (Subtype.ext e)), fun x j => by simp [mul_comm]⟩
  have one_le_I_one : ∀ x p, D.saturation_set (tuple_x x) p = Ω p ⬝ᵥ x := fun x p => by
    simp only [bound_predicate.saturation_set, hcb, dotProduct, sym_implies, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  have one_le_two_pow_nat : ∀ x c χ, D.d_dx2 (tuple_x x) (c, χ) = L c χ ⬝ᵥ x := fun x c χ => by
    simp only [bound_predicate.d_dx2, hcb, dotProduct, hL, Finset.mul_sum, mul_assoc]
  have positive_definite_preserved_by : ∀ δ ∈ W, D.saturation_set δ = 0 → ∀ c χ, D.d_dx2 δ (c, χ) = D.d_dx2 δ (D.c₀, χ) := fun δ a z c χ =>
    (h.inr_point_difference_expansion c χ).elim fun J e => sub_eq_zero.1 ((e δ (mk_indexed_function δ a)).trans (by simp [z]))
  have rk : (of (Sum.elim Ω (L D.c₀))).rank = ρ + 1 := by
    rw [Matrix.rank, LinearMap.finrank_range_of_inj ((injective_iff_map_eq_zero _).2 fun x hx => inj x (funext ?_)),
      Module.finrank_fin_fun]
    have z : D.saturation_set (tuple_x x) = 0 := funext fun p => (one_le_I_one x p).trans (congrFun hx (.inl p))
    rintro ⟨c, ⟨o, a⟩ | χ⟩
    · exact (h.delta_x_expansion_sum c o a).elim fun J e => (e _ (mk_indexed_function _ (m x))).trans (by simp [z])
    · exact (mul_eq_zero.1 ((positive_definite_preserved_by _ (m x) z c χ).trans ((one_le_two_pow_nat x _ χ).trans (congrFun hx (.inr χ))))).resolve_left
        (inv_ne_zero (h.l_ne_zero_one c χ))
  have key : ∀ I : Fin (ρ + 1) → coefficient_sum_type g r M ⊕ X, (∀ j : Fin (ρ + 1), (j : ℕ) < (of Ω).rank → (I j).isLeft = true) →
      (of fun j => Sum.elim Ω (L D.c₀) (I j)).det ≠ 0 → ∀ c,
      (of fun j => Sum.elim Ω (L c) (I j)).det = (of fun j => Sum.elim Ω (L D.c₀) (I j)).det := fun I hI kernel_nonzero c => by
    refine det_invariant_mod_submodule ((rank_le_card_width (of Ω)).trans (Fintype.card_fin _).le) (Submodule.span _ (Set.range Ω))
      (rank_eq_finrank_span_row (of Ω)).symm _ _ (fun j hj => ?_) (fun j => ?_) kernel_nonzero
    · obtain ⟨p, e⟩ := Sum.isLeft_iff.1 (hI j hj)
      rw [e]
      exact ⟨Submodule.subset_span ⟨p, rfl⟩, rfl⟩
    · rcases I j with p | χ
      · exact (sub_self (Ω p)).symm ▸ zero_mem _
      · obtain ⟨J, e⟩ := h.inr_point_difference_expansion c χ
        have : L c χ - L D.c₀ χ = ∑ p, J p • Ω p := funext fun i => by
          simp only [hL, sym_implies, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, e _ (mk_indexed_function _ (B i).2)]
        exact this.symm ▸ sum_mem fun p _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  have z0 : recursive_sequence_def (0 : k) ≤ iterated_power_tower_bounded_height_finiteness 8 N * Y := le_trans (by simp [recursive_sequence_def]) (mul_nonneg (Nat.cast_nonneg _) covering_property_fast_growing_bounds_algebraic)
  obtain ⟨x, x0, x1, c0_prime_bound⟩ | ⟨Z, J, one_le_y_x, y2⟩ := matrix_rank_factorization.main_theorem_direct k {z | recursive_sequence_def z ≤ iterated_power_tower_bounded_height_finiteness 8 N * Y} (ρ + 1) _ _ _ Ω (L D.c₀) rfl rk ρ.succ_pos
    fun I I' hI => by
      by_cases n1 : (of fun j => Sum.elim Ω (L D.c₀) (I j)).det = 0
      · rw [n1, zero_div]; exact z0
      by_cases shift_two : (of fun j => Sum.elim Ω (L D.c₀) (I' j)).det = 0
      · rw [shift_two, div_zero]; exact z0
      refine use h hκ fr hY ((Nat.le_add_right _ _).trans c1) id (fun _ => rfl) (fun j => j.2.isRight) (fun _ => rfl)
        (a := 1) (n := 0) one_pos (by norm_num) (Nat.zero_le _) (d := fun i => B i) hρ.symm
        (fun i => ⟨(B i).2, mk_indexed_function _ (B i).2⟩) shift_two fun v c E P _ _ _ _ H => ?_
      have fin : ∀ I : Fin (ρ + 1) → coefficient_sum_type g r M ⊕ X, v (of fun j => Sum.elim Ω (L c) (I j)).det ≤ E ^ 0 * P ^ 1 := fun I => by
        refine (H _ (fun _ => 1) fun j => ⟨le_rfl, ?_⟩).trans (by simp)
        rcases I j with p | χ
        · exact .inl ⟨p, sym_implies p⟩
        · exact .inr (.inl ⟨χ, hL c χ⟩)
      rw [← key I (fun j => (hI j).1.2) n1 c, ← key I' (fun j => (hI j).2.2) shift_two c]
      exact ⟨fin I, fin I'⟩
  · have z : D.saturation_set (tuple_x x) = 0 := funext fun p => (one_le_I_one x p).trans (x1 p)
    exact .inl ⟨tuple_x x, m x, fun e => x0 (inj x e), z, h.vanishing_implies_zero_at_c0 z, weight_entry_bound h.tower_one_lower_bound ((Nat.le_add_left _ _).trans c1) covering_property_fast_growing_bounds_algebraic
      fun ⟨c, χ⟩ => by rw [positive_definite_preserved_by _ (m x) z, one_le_two_pow_nat]; exact c0_prime_bound χ⟩
  · exact .inr ⟨ρ, fun i => tuple_x fun j => Z j i, hρ.symm, fun i => m _, ⟨J, Matrix.ext fun j i =>
      (one_le_I_one _ _).trans (congrFun (congrFun one_le_y_x j) i)⟩, weight_entry_bound h.tower_one_lower_bound c2 covering_property_fast_growing_bounds_algebraic fun p => by rw [one_le_I_one]; exact y2 p 0⟩
end good_triples_height.matrix_entry_bound_diophantine_approximation_bounds_7
