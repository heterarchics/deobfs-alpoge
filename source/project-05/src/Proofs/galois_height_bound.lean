module
public import Proofs.compatible_valuations

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_implications.algebraic_height_bounds_4.product_absolute_values_2
open bounded_height_framework.height_bound_implications.Core NumberField IsDedekindDomain

variable {L F : Type} [Field L] [NumberField L] [Field F] [NumberField F] {d s : ℕ}

def pos_def_separated_adjoint_bounded (ζ : L) (x : Fin d → L) (g : Fin d → Fin s → L) (w : well_typed_assignment L) (q : ℕ) (H : Fin s → branch_data d) : Prop :=
  Over w q ∧ matrix_determinant_algebraic_height_bounds_5 ζ x g H ≠ 0 ∧ (∀ a, (H a).branch_shift_constraint) ∧ (q ≤ Nat.card (L ≃ₐ[ℚ] L) → ∀ a, (H a).perm = 1) ∧
    (Nat.card (L ≃ₐ[ℚ] L) < q → ∃ γ π, maximal_galois_element w γ ∧ galois_action_condition_algebraic_height_bounds_5 ζ x γ π ∧ ∀ a, (H a).perm = π)

def galois_perm_on_indices (σ : Fin d ≃ (F →ₐ[ℚ] L)) (γ : L ≃ₐ[ℚ] L) : Equiv.Perm (Fin d) :=
  σ.trans ((AlgEquiv.arrowCongr AlgEquiv.refl γ).trans σ.symm)

theorem galois_perm_action_eq (σ : Fin d ≃ (F →ₐ[ℚ] L)) (γ : L ≃ₐ[ℚ] L) (i : Fin d) (y : F) :
    σ (galois_perm_on_indices σ γ i) y = γ (σ i y) := by
  simp [galois_perm_on_indices]

theorem height_count_bound_compatible_valuations_and_height_bounds (ζ : L) (x : Fin d → L) (w : well_typed_assignment L) (H : Fin s → branch_data d) : valuation_indicator_algebraic_height_bounds_5 ζ x w H ≤ 1 := by
  unfold valuation_indicator_algebraic_height_bounds_5
  split_ifs <;> norm_num

theorem nonvanishing_component_compatible_valuations_and_height_bounds {ζ : L} {x : Fin d → L} {g : Fin d → Fin s → L} {H : Fin s → branch_data d}
    (h : matrix_determinant_algebraic_height_bounds_5 ζ x g H ≠ 0) (a : Fin s) : (H a).pair_def ζ x ≠ 0 := fun h0 =>
  h (Matrix.det_eq_zero_of_row_eq_zero a fun j => by simp [h0])

theorem padic_val_factorial_bound {q : ℕ} (hq : q.Prime) (d : ℕ) :
    (padicValNat q d.factorial : ℝ) * Real.log q ≤ d := by
  haveI := Fact.mk hq
  have h1 : (q - 1) * padicValNat q d.factorial ≤ d := by
    rw [sub_one_mul_padicValNat_factorial]
    exact Nat.sub_le _ _
  have h2 : ((q : ℝ) - 1) * padicValNat q d.factorial ≤ d := by
    have := (Nat.cast_le (α := ℝ)).2 h1
    rwa [Nat.cast_mul, Nat.cast_sub hq.one_le, Nat.cast_one] at this
  have h3 : Real.log q ≤ q - 1 := Real.log_le_sub_one_of_pos (by exact_mod_cast hq.pos)
  nlinarith [Nat.cast_nonneg (α := ℝ) (padicValNat q d.factorial)]

theorem main_inequality_2 [IsGalois ℚ L] (hT : galois_automorphism_fixed_point_existence) (hF : subalgebra_extension_existence.galois_invariant_element_is_integer) (hI : automorphism_power_fixes_valuation_elements_algebraic_height_bounds_5_2) (hL : height_bound_with_permutation)
    (hC : absolute_value_height_bound_algebraic_height_bounds_5_2) (σ : Fin d ≃ (F →ₐ[ℚ] L)) (x₀ : F) (ζ : L) (g : Fin d → Fin s → L) (A : Fin s → Fin d)
    (hd : d ≤ Nat.card (L ≃ₐ[ℚ] L)) (hG : good_hypothesis ζ (fun i => σ i x₀) g) (hΔ : (Matrix.of fun a => g (A a)).det ≠ 0)
    {w : well_typed_assignment L} {q : ℕ} (hw : Over w q) {P : Fin d → well_typed_assignment F} (hP : ∀ i, is_upper_bound_valuation (σ i) w (P i)) :
    ∃ H, pos_def_separated_adjoint_bounded ζ (fun i => σ i x₀) g w q H ∧
      (∑ a, (truncated_valuation_sum (normalized_valuation_ratio_core_diophantine_approximation w q) (σ (A a) x₀) - total_cost_group_permutation_cost_bounds (P (A a)) q x₀) - normalized_valuation_ratio_core_diophantine_approximation w q (Matrix.of fun a => g (A a)).det) *
          Real.log q - (if q ≤ Nat.card (L ≃ₐ[ℚ] L) then 2 * (s + 1) * (Nat.card (L ≃ₐ[ℚ] L) : ℝ) else 0) ≤
        (-normalized_valuation_ratio_core_diophantine_approximation w q (matrix_determinant_algebraic_height_bounds_5 ζ (fun i => σ i x₀) g H) - valuation_indicator_algebraic_height_bounds_5 ζ (fun i => σ i x₀) w H) * Real.log q := by
  have nonvanishing_log_representation : 0 ≤ Real.log q := Real.log_natCast_nonneg q
  split_ifs with hq
  · obtain ⟨index_map_fin2_to_fin7, c, hc, hab⟩ := exists_absolute_value_proportional_to_order hw
    obtain ⟨H, hH, left_kernel_of_one_minus_eps, hle⟩ := hC L ζ (fun i => σ i x₀) g A index_map_fin2_to_fin7 hG.ne hΔ
    refine ⟨H, ⟨hw, left_kernel_of_one_minus_eps, fun a => (hH a).2, fun _ a => (hH a).1, fun h => absurd hq h.not_ge⟩, ?_⟩
    have hc0 : 0 < c := (Real.log_pos one_lt_two).trans_le hc
    have h_aeval_eq_submodule : ∀ y, truncated_valuation_sum (fun y => -Real.log (index_map_fin2_to_fin7 y)) y = c * truncated_valuation_sum (normalized_valuation_ratio_core_diophantine_approximation w q) y := fun y => by
      rw [val_expression_formula, val_expression_formula, hab, hab, mul_add, mul_max_of_nonneg _ _ hc0.le, mul_zero]
    have hN := hab (d.factorial : ℕ)
    rw [over_nat_val_eq_padic hw d.factorial_ne_zero] at hN
    have hJ' := hab (matrix_determinant_algebraic_height_bounds_5 ζ (fun i => σ i x₀) g H)
    simp only [h_aeval_eq_submodule, ← Finset.mul_sum] at hle
    rw [hab] at hle
    have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg s
    have key : ∑ a, truncated_valuation_sum (normalized_valuation_ratio_core_diophantine_approximation w q) (σ (A a) x₀) - s * (1 + padicValNat q d.factorial) ≤
        normalized_valuation_ratio_core_diophantine_approximation w q (Matrix.of fun a => g (A a)).det - normalized_valuation_ratio_core_diophantine_approximation w q (matrix_determinant_algebraic_height_bounds_5 ζ (fun i => σ i x₀) g H) := by
      refine le_of_mul_le_mul_left ?_ hc0
      have e1 : Real.log (index_map_fin2_to_fin7 (d.factorial : ℕ)) = -(c * padicValNat q d.factorial) := by linarith
      rw [e1] at hle
      nlinarith [mul_le_mul_of_nonneg_left hc hs]
    have height_bound_3 : 0 ≤ ∑ a, total_cost_group_permutation_cost_bounds (P (A a)) q x₀ := Finset.sum_nonneg fun a _ => valuation_correction_factor_nonneg_compatible_valuations_and_height_bounds ((hP _).over hw) x₀
    have h1 := padic_val_factorial_bound hw.1 d
    have h2 : Real.log q ≤ Nat.card (L ≃ₐ[ℚ] L) :=
      (Real.log_le_self (Nat.cast_nonneg q)).trans (by exact_mod_cast hq)
    have h3 : (d : ℝ) ≤ Nat.card (L ≃ₐ[ℚ] L) := by exact_mod_cast hd
    rw [Finset.sum_sub_distrib]
    nlinarith [mul_le_mul_of_nonneg_right key nonvanishing_log_representation, mul_nonneg height_bound_3 nonvanishing_log_representation,
      mul_le_mul_of_nonneg_right (height_count_bound_compatible_valuations_and_height_bounds ζ (fun i => σ i x₀) w H) nonvanishing_log_representation,
      mul_le_mul_of_nonneg_left (h1.trans h3) hs, mul_le_mul_of_nonneg_left h2 hs]
  · have hq' := not_le.1 hq
    obtain ⟨γ, hγ⟩ := hT L w q hw hq'
    have h_q_in_omega_set : d < q := hd.trans_lt hq'
    have hcop : Nat.Coprime q d.factorial :=
      (Nat.Prime.coprime_iff_not_dvd hw.1).2 fun h => h_q_in_omega_set.not_ge ((Nat.Prime.dvd_factorial hw.1).1 h)
    have hA : galois_action_condition_algebraic_height_bounds_5 ζ (fun i => σ i x₀) γ (galois_perm_on_indices σ γ) :=
      ⟨root_of_unity_fixed_by_automorphism hw hcop d.factorial_ne_zero hG.prim.pow_eq_one hγ.1, fun i => (galois_perm_action_eq σ γ i x₀).symm⟩
    have hpos : ∀ i, 0 < to_fin_conversion (P i) (q : F) := fun i => over_prime_positive_valuation ((hP i).over hw)
    obtain ⟨H, hH, left_kernel_of_one_minus_eps, hle⟩ := hL hF L ζ (fun i => σ i x₀) g A w q γ (galois_perm_on_indices σ γ)
      (fun i => (to_fin_conversion (P i) (q : F)).toNat) hG hw h_q_in_omega_set hγ hA
      (fun i => ⟨by have := hpos i; omega, hI L F (σ i) w (P i) q γ hw hγ (hP i).compatible_val_lt_one_iff x₀⟩) hΔ
    refine ⟨H, ⟨hw, left_kernel_of_one_minus_eps, fun a => (hH a).2, fun h => absurd h hq, fun _ => ⟨γ, _, hγ, hA, fun a => (hH a).1⟩⟩, ?_⟩
    rw [sub_zero]
    refine mul_le_mul_of_nonneg_right ?_ nonvanishing_log_representation
    have height_bound_3 : ∀ i, total_cost_group_permutation_cost_bounds (P i) q x₀ =
        if w.valuation L (σ i x₀) = 1 ∧ w.valuation L (1 - σ i x₀) = 1 then
          1 - 1 / (((to_fin_conversion (P i) (q : F)).toNat : ℕ) : ℝ) else 1 := fun i => by
      have e1 : (((to_fin_conversion (P i) (q : F)).toNat : ℕ) : ℝ) = to_fin_conversion (P i) (q : F) := by
        exact_mod_cast Int.toNat_of_nonneg (hpos i).le
      rw [total_cost_group_permutation_cost_bounds, e1]
      refine if_congr ?_ rfl rfl
      rw [(hP i).compatible_val_eq_one_iff, (hP i).compatible_val_eq_one_iff, map_sub, map_one, Valuation.map_sub_swap]
    simp only [height_bound_3]
    linarith

theorem sum_le_card_times_max {G : Type} [Fintype G] [Nonempty G] (f : G → ℝ) :
    ∃ a, ∑ b, f b ≤ Nat.card G * f a := by
  obtain ⟨a, ha⟩ := Finite.exists_max f
  refine ⟨a, (Finset.sum_le_card_nsmul _ _ _ fun b _ => ha b).trans_eq ?_⟩
  simp

theorem height_decomposition_formula_compatible_valuations_and_height_bounds (w : Nat.Primes → well_typed_assignment L) (τ : L →+* ℂ) {φ : ℝ → ℝ} (hφ : φ 0 = 0) {y : L}
    {S : Finset Nat.Primes} (hS : ∀ q ∉ S, ∀ γ : L ≃ₐ[ℚ] L, (w q).valuation L (γ y) = 1) :
    Nat.card (L ≃ₐ[ℚ] L) * averaged_log_height_function w τ φ y =
      ∑ q ∈ S, ∑ γ : L ≃ₐ[ℚ] L, φ (normalized_valuation_ratio_core_diophantine_approximation (w q) q (γ y)) * Real.log q + ∑ γ : L ≃ₐ[ℚ] L, φ (-Real.log ‖τ (γ y)‖) := by
  have hn : (Nat.card (L ≃ₐ[ℚ] L) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  rw [averaged_log_height_function, mul_div_cancel₀ _ hn]
  simp only [finsum_eq_sum_of_fintype]
  rw [finsum_eq_sum_of_support_subset (s := S)]
  intro q hq
  by_contra h
  exact hq (Finset.sum_eq_zero fun γ _ => by rw [val_eq_one_implies_order_zero (hS q h γ), hφ, zero_mul])

theorem height_one_minus_x_bound (x : F) : diophantine_approximation_height_bounds.ht x ≤ diophantine_approximation_height_bounds.ht (1 - x) + Real.log 2 := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h := Height.logHeight₁_add_le (-(1 - x)) (1 : F)
  rw [Height.logHeight₁_one, Height.logHeight₁_neg, totalWeight_eq_finrank, neg_sub, sub_add_cancel] at h
  rw [diophantine_approximation_height_bounds.ht, diophantine_approximation_height_bounds.ht, div_le_iff₀ hd, add_mul, div_mul_cancel₀ _ hd.ne']
  linarith

theorem sum_primes_le_n_plus_one_times_c (S : Finset Nat.Primes) (n : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    ∑ q ∈ S, (if (q : ℕ) ≤ n then c else 0) ≤ (n + 1) * c := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ hc
  have := Finset.card_le_card_of_injOn (s := S.filter fun q : Nat.Primes => (q : ℕ) ≤ n) (t := Finset.range (n + 1))
    (fun q : Nat.Primes => (q : ℕ)) (fun q hq => by simpa [Nat.lt_succ_iff] using (Finset.mem_filter.1 hq).2)
    (fun a _ b _ h => Subtype.ext h)
  rw [Finset.card_range] at this
  exact_mod_cast this

theorem exists_finite_set_unit_valuation_outside {ι : Type} [Finite ι] (y : ι → L) :
    ∃ S : Finset Nat.Primes, ∀ q ∉ S, ∀ w : well_typed_assignment L, Over w q → ∀ i, y i ≠ 0 → w.valuation L (y i) = 1 := by
  have h := Set.finite_iUnion fun i : {i // y i ≠ 0} => primes_with_nonunit_val_finite i.2
  refine ⟨h.toFinset, fun q hq w hw i hi => ?_⟩
  by_contra h1
  exact hq (h.mem_toFinset.2 (Set.mem_iUnion.2 ⟨⟨i, hi⟩, w, hw, h1⟩))

end bounded_height_framework.height_bound_implications.algebraic_height_bounds_4.product_absolute_values_2

open bounded_height_framework.height_bound_implications.Core bounded_height_framework.height_bound_implications.algebraic_height_bounds_4.product_absolute_values_2 NumberField in
theorem bounded_height_framework.height_bound_implications.algebraic_height_bounds_4.opaque_main_theorem_hypotheses : bounded_height_framework.height_bound_implications.algebraic_height_bounds_4.galois_automorphism_fixed_point_main_implication := by
  intro hT hF hI hL hC h_param_9 h_param_8 h_def_eq h_extra_42 L F _ _ _ _ _ d s σ x₀ ζ g A hd hG hΔ
  classical
  have finrank_pos_3 : 0 < d := hd ▸ Module.finrank_pos
  have hdn : d ≤ Nat.card (L ≃ₐ[ℚ] L) := hd ▸ galois_finrank_le_galois_group_card (σ ⟨0, finrank_pos_3⟩)
  have hx0 : x₀ ≠ 0 := fun h => (hG.ne ⟨0, finrank_pos_3⟩).1 (by simp [h])
  have hx1 : x₀ ≠ 1 := fun h => (hG.ne ⟨0, finrank_pos_3⟩).2 (by simp [h])
  have j_inv_variant_div : 1 - x₀ ≠ 0 := sub_ne_zero.2 hx1.symm
  set Δ := (Matrix.of fun a => g (A a)).det with delta_def
  choose w₀ hw₀ using fun q : Nat.Primes => exists_over_prime (L := L) q.2
  obtain ⟨τ₀⟩ : Nonempty (L →+* ℂ) := inferInstance
  choose w hw using fun (q : Nat.Primes) (γ : L ≃ₐ[ℚ] L) => exists_valuation_compatible (γ : L →ₐ[ℚ] L) (w₀ q)
  choose P hP using fun (q : Nat.Primes) (γ : L ≃ₐ[ℚ] L) (i : Fin d) => exists_valuation_compatible (σ i) (w q γ)
  choose H hH hfin using fun (q : Nat.Primes) (γ : L ≃ₐ[ℚ] L) =>
    main_inequality_2 hT hF hI hL hC σ x₀ ζ g A hdn hG hΔ ((hw q γ).over (hw₀ q)) (hP q γ)
  choose existence_bounded_near_invariant_shifted h_inv_hermitian hJi hinf using fun γ : L ≃ₐ[ℚ] L =>
    hC L ζ (fun i => σ i x₀) g A (place (τ₀.comp (γ : L →+* L))) hG.ne hΔ
  choose γ hγ using fun q : Nat.Primes => sum_le_card_times_max fun γ : L ≃ₐ[ℚ] L =>
    (-normalized_valuation_ratio_core_diophantine_approximation (w q γ) q (matrix_determinant_algebraic_height_bounds_5 ζ (fun i => σ i x₀) g (H q γ)) - valuation_indicator_algebraic_height_bounds_5 ζ (fun i => σ i x₀) (w q γ) (H q γ)) *
      Real.log (q : ℕ)
  obtain ⟨γi, h_lt_self⟩ := sum_le_card_times_max fun γ : L ≃ₐ[ℚ] L =>
    Real.log ‖τ₀ (γ (matrix_determinant_algebraic_height_bounds_5 ζ (fun i => σ i x₀) g (existence_bounded_near_invariant_shifted γ)))‖
  refine ⟨fun q => w q (γ q), fun q => H q (γ q), τ₀.comp (γi : L →+* L), existence_bounded_near_invariant_shifted γi, fun q => hH q (γ q), hJi γi,
    h_inv_hermitian γi, ?_⟩
  obtain ⟨S, hS⟩ := exists_finite_set_unit_valuation_outside (ι := (Unit ⊕ Fin d ⊕ Fin d) ⊕ (Fin s → branch_data d) ⊕ branch_data d)
    (Sum.elim (Sum.elim (fun _ => Δ) (Sum.elim (fun i => σ i x₀) fun i => σ i (1 - x₀)))
      (Sum.elim (matrix_determinant_algebraic_height_bounds_5 ζ (fun i => σ i x₀) g) fun b => b.pair_def ζ fun i => σ i x₀))
  have hS' := fun q hq γ i hi => ((hw q γ).compatible_val_eq_one_iff _).1 (hS q hq _ ((hw q γ).over (hw₀ q)) i hi)
  set n : ℝ := (Nat.card (L ≃ₐ[ℚ] L) : ℝ) with hn
  have quadratic_form_real_part_nonnegativity : 0 < n := Nat.cast_pos.2 Nat.card_pos
  have hcard : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) = n := by rw [hn, Nat.card_eq_fintype_card]
  have h_deficiency_eq := height_decomposition_formula_compatible_valuations_and_height_bounds w₀ τ₀ (φ := id) rfl fun q hq γ => hS' q hq γ (.inl (.inl ())) hΔ
  have ex := fun i => height_decomposition_formula_compatible_valuations_and_height_bounds w₀ τ₀ (φ := id) rfl fun q hq γ =>
    hS' q hq γ (.inl (.inr (.inl i))) (hG.ne i).1
  have algebra_extension_property_valuation_approximation_main := fun i => height_decomposition_formula_compatible_valuations_and_height_bounds w₀ τ₀ (φ := fun v => max v 0) (max_self 0) fun q hq γ =>
    hS' q hq γ (.inl (.inr (.inr i))) ((map_ne_zero (σ i)).2 j_inv_variant_div)
  simp only [Sum.elim_inl, Sum.elim_inr, id, ← hn] at h_deficiency_eq ex algebra_extension_property_valuation_approximation_main
  rw [h_param_9 L w₀ τ₀ _ hw₀ hΔ] at h_deficiency_eq
  have coord : ∀ i, n * (diophantine_approximation_height_bounds.ht x₀ - Real.log 2 - diophantine_approximation_height_bounds.normalized_varying_places_height x₀ - Real.log |(discr F : ℝ)| / d) ≤
      ∑ q ∈ S, ∑ γ : L ≃ₐ[ℚ] L, (truncated_valuation_sum (normalized_valuation_ratio_core_diophantine_approximation (w q γ) q) (σ i x₀) - total_cost_group_permutation_cost_bounds (P q γ i) q x₀) * Real.log (q : ℕ) +
        ∑ γ : L ≃ₐ[ℚ] L, truncated_valuation_sum (fun y => -Real.log ‖τ₀ (γ y)‖) (σ i x₀) := fun i => by
    have h1 := ex i
    rw [h_param_9 L w₀ τ₀ _ hw₀ (hG.ne i).1] at h1
    have h2 := mul_le_mul_of_nonneg_left (h_def_eq h_param_8 L F (σ i) w₀ τ₀ _ hw₀ j_inv_variant_div) quadratic_form_real_part_nonnegativity.le
    rw [algebra_extension_property_valuation_approximation_main i] at h2
    have h3 := h_extra_42 h_param_8 L F (σ i) w₀ x₀ (fun q γ => P q γ i) S hw₀ hx0 hx1 fun q γ y =>
      ((hP q γ i).compatible_val_lt_one_iff y).trans ((hw q γ).compatible_val_lt_one_iff _)
    rw [div_le_iff₀ quadratic_form_real_part_nonnegativity, hd] at h3
    have h4 : ∑ q ∈ S, ∑ γ : L ≃ₐ[ℚ] L, total_cost_group_permutation_cost_bounds (P q γ i) q x₀ * Real.log (q : ℕ) ≤
        (diophantine_approximation_height_bounds.normalized_varying_places_height x₀ + Real.log |(discr F : ℝ)| / d) * n := by
      simp only [finsum_eq_sum_of_fintype] at h3
      convert h3 using 4
      rw [total_cost_group_permutation_cost_bounds]
    have h5 := mul_le_mul_of_nonneg_left (height_one_minus_x_bound x₀) quadratic_form_real_part_nonnegativity.le
    have e1 : 1 - σ i x₀ = σ i (1 - x₀) := by rw [map_sub, map_one]
    simp only [val_expression_formula, e1, (hw _ _).compatible_valuation_order_eq, AlgEquiv.coe_algHom, sub_mul, add_mul, Finset.sum_sub_distrib,
      Finset.sum_add_distrib]
    linarith
  have hsupp : ∑ᶠ q : Nat.Primes, (-normalized_valuation_ratio_core_diophantine_approximation (w q (γ q)) q (matrix_determinant_algebraic_height_bounds_5 ζ (fun i => σ i x₀) g (H q (γ q))) -
      valuation_indicator_algebraic_height_bounds_5 ζ (fun i => σ i x₀) (w q (γ q)) (H q (γ q))) * Real.log (q : ℕ) = ∑ q ∈ S, _ :=
    finsum_eq_sum_of_support_subset _ fun q hq => by
      by_contra h
      have hu := hS q h _ (hH q (γ q)).1
      refine hq ?_
      have e1 := val_eq_one_implies_order_zero (q := q) (hu (.inr (.inl (H q (γ q)))) (hH q (γ q)).2.1)
      have e2 : valuation_indicator_algebraic_height_bounds_5 ζ (fun i => σ i x₀) (w q (γ q)) (H q (γ q)) = 0 :=
        if_pos fun a => hu (.inr (.inr (H q (γ q) a))) (nonvanishing_component_compatible_valuations_and_height_bounds (hH q (γ q)).2.1 a)
      simp only [Sum.elim_inl, Sum.elim_inr] at e1
      simp only [e1, e2, neg_zero, sub_zero, zero_mul]
  rw [hsupp]
  refine le_of_mul_le_mul_left ?_ quadratic_form_real_part_nonnegativity
  have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have h_log_two_nonneg : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos two_pos]
  have a1 := Finset.sum_le_sum fun q (_ : q ∈ S) => (Finset.sum_le_sum fun γ (_ : γ ∈ Finset.univ) => hfin q γ).trans (hγ q)
  have a2 : ∑ γ : L ≃ₐ[ℚ] L, (∑ a, truncated_valuation_sum (fun y => -Real.log ‖τ₀ (γ y)‖) (σ (A a) x₀) - s -
      -Real.log ‖τ₀ (γ Δ)‖) ≤ n * Real.log ‖τ₀ (γi (matrix_determinant_algebraic_height_bounds_5 ζ (fun i => σ i x₀) g (existence_bounded_near_invariant_shifted γi)))‖ := by
    refine (Finset.sum_le_sum fun γ _ => ?_).trans h_lt_self
    have h := hinf γ
    simp only [place_apply, RingHom.comp_apply, RingHom.coe_coe, map_natCast, Complex.norm_natCast] at h
    nlinarith [mul_nonneg hs (Real.log_natCast_nonneg d.factorial), mul_le_mul_of_nonneg_left h_log_two_nonneg hs]
  have a3 := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => coord (A a)
  have a_le_t_minus_invR_times_J_with_Q := sum_primes_le_n_plus_one_times_c S (Nat.card (L ≃ₐ[ℚ] L)) (c := 2 * (s + 1) * n) (by positivity)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.sum_add_distrib, Finset.sum_comm,
    Finset.sum_comm (s := Finset.univ) (t := Finset.univ)] at a3
  have e1 : ∀ q : Nat.Primes, ∑ γ : L ≃ₐ[ℚ] L,
      ((∑ a, (truncated_valuation_sum (normalized_valuation_ratio_core_diophantine_approximation (w q γ) q) (σ (A a) x₀) - total_cost_group_permutation_cost_bounds (P q γ (A a)) q x₀) - normalized_valuation_ratio_core_diophantine_approximation (w q γ) q Δ) * Real.log (q : ℕ) -
        if (q : ℕ) ≤ Nat.card (L ≃ₐ[ℚ] L) then 2 * (s + 1) * n else 0) =
      ∑ a, ∑ γ : L ≃ₐ[ℚ] L, (truncated_valuation_sum (normalized_valuation_ratio_core_diophantine_approximation (w q γ) q) (σ (A a) x₀) - total_cost_group_permutation_cost_bounds (P q γ (A a)) q x₀) * Real.log (q : ℕ) -
        ∑ γ : L ≃ₐ[ℚ] L, normalized_valuation_ratio_core_diophantine_approximation (w₀ q) q (γ Δ) * Real.log (q : ℕ) -
        n * if (q : ℕ) ≤ Nat.card (L ≃ₐ[ℚ] L) then 2 * (s + 1) * n else 0 := fun q => by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard, Finset.sum_comm,
      ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [sub_mul, Finset.sum_mul, (hw q γ).compatible_valuation_order_eq q Δ]
    rfl
  rw [Finset.sum_congr rfl fun q _ => e1 q, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum] at a1
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard] at a2
  have ackermann_bound_by_A := mul_le_mul_of_nonneg_left a_le_t_minus_invR_times_J_with_Q quadratic_form_real_part_nonnegativity.le
  have iterate_ack_four_le_ack_six : n * (s * Real.log 2) ≤ n * s := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hs h_log_two_nonneg) quadratic_form_real_part_nonnegativity.le
  have a7 : n * (2 * s + (n + 1) * (2 * (s + 1) * n)) ≤ n * (4 * (s + 1) * (n + 1) ^ 2) :=
    mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hs quadratic_form_real_part_nonnegativity.le, mul_nonneg hs (sq_nonneg n), sq_nonneg n]) quadratic_form_real_part_nonnegativity.le
  change _ ≤ n * (_ + Real.log ‖τ₀ (γi (matrix_determinant_algebraic_height_bounds_5 ζ (fun i => σ i x₀) g (existence_bounded_near_invariant_shifted γi)))‖)
  rw [← hn] at ackermann_bound_by_A
  linarith
