import Proofs.sup_valuation_bounds

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.lie_algebra_height_and_submodule.I
open Matrix Complex theta_series_lie_algebra.height_bounds_and_theta_series_approximation
open bilinear_form_shift_operator (alternating_bilinear_form_siegel_parabolic_covering evaluate_over_D apply_group_element_at_index structure_morphism_data section_retraction_structure four_theta_identity_degree_g unit_factor_two)
variable {ι κ κ' : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype κ'] {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ}
  {θ : (ι → ℝ) → ℂ}

def wt {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (ν : ℂ →*₀ Γ) (E : Matrix ι ι ℤ) (θ : (ι → ℝ) → ℂ) (a : ℂ)
    (N : ℕ) (P : ι → ℝ) : Γ := trace_JAJA ν (a⁻¹ • definable_x E θ N P)

theorem unit_avoidance_subset (tr : lie_algebra_padic_definitions) (witt_trunc_lift : reduced_theta_data) : ∃ e : ℕ, ∀ {E : Matrix ι ι ℤ} {J θ g H c₀}, section_retraction_structure E J θ → four_theta_identity_degree_g g E θ → nonvanishing_on_set_homogeneous_polynomial_nonvanishing θ → 0 < H →
    definable_x E θ (4 * H) 0 c₀ ≠ 0 → ∀ (P Q : ι → ℝ) (n : ℕ), 0 < n → ∀ (Γ : Type) [LinearOrderedCommGroupWithZero Γ]
      (ν : ℂ →*₀ Γ) t, rule_entry ν t → ∀ C w, C = t ^ 2 ^ Fintype.card ι * trace_JAJA ν ![1, 1 / 2] ^ g * trace_JAJA ν (scaling_factor_existence (definable_x E θ (4 * H) 0)) →
      w = wt ν E θ (definable_x E θ (4 * H) 0 c₀) →
      (w (4 * H) (P + Q) * w (4 * H) (P - Q) ≤ C ^ e * (w (4 * H) P * w (4 * H) Q) ^ 2 ∧
        (w (4 * H) P * w (4 * H) Q) ^ 2 ≤ C ^ e * (w (4 * H) (P + Q) * w (4 * H) (P - Q))) ∧
      w (4 * H) P ^ n ^ 2 ≤ C ^ (e * (n ^ 2 + 1)) * w (4 * H) (n • P) ∧ w (4 * H * n) P ≤ C ^ e * w (4 * H) P := by
  obtain ⟨e, h⟩ := tr
  refine ⟨e, fun {E J θ g H c₀} T q nz H0 h0 P Q n n0 Γ _ ν t p C w hC hw => ?_⟩
  have v : ∀ m : Fin 2 → ℤ, (of fun i => ![P i, Q i]) *ᵥ evaluate_over_D m = (m 0 : ℝ) • P + (m 1 : ℝ) • Q := fun m =>
    funext fun i => by simp [mulVec, dotProduct, evaluate_over_D, mul_comm]
  have s := witt_trunc_lift ι E J θ g H n 2 (of fun i => ![P i, Q i]) 0 c₀ T q nz H0 n0 h0 Γ ν t p
  obtain ⟨φ, ψ, s1, s2, cancellation_mod_three, existence_bound_nat_param⟩ : ∃ φ ψ, bounded_by_s_class (n • AddMonoidHom.inl (ι → ℤ) (Fin 2 → ℤ)) (2 * H)
      (t ^ 2 ^ Fintype.card ι * trace_JAJA ν ![1, 1 / 2] ^ g) (trace_JAJA ν (scaling_factor_existence (definable_x E θ (4 * H) 0))) φ ψ ∧ (∀ a, ψ a ≠ 0) ∧
      (∀ m, ψ (0, m) = w (4 * H) ((m 0 : ℝ) • P + (m 1 : ℝ) • Q)) ∧
      ∀ a, ν ((definable_x E θ (4 * H) 0 c₀)⁻¹ * structure_morphism_data E (apply_group_element_at_index (4 * H * n) a) θ P) = φ (a, ![1, 0]) :=
    ⟨_, _, s.1, s.2, fun m => hw ▸ congrArg (trace_JAJA ν) (funext fun c => by
      rw [Prod.mk_add_mk, zero_add, add_zero, U_linearity, v, zero_mulVec, dotProduct_zero, exp_zero, mul_one,
        div_eq_inv_mul, show apply_group_element_at_index (4 * H * n) (fun i => ((n * c i : ℕ) : ℤ)) = apply_group_element_at_index (4 * H) fun i => ((c i : ℕ) : ℤ) from
          funext fun i => by
            have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 n0.ne'
            simp only [apply_group_element_at_index]
            push_cast
            rw [mul_comm (n : ℝ), mul_div_mul_right _ _ this]]
      rfl), fun a => by simp only [U_linearity, v]; simp [div_eq_inv_mul]⟩
  obtain ⟨t1, t2, sum_bounded_by_next_growth, -⟩ := h _ _ _ _ _ _ _ _ _ s1 s2
  rw [← hC] at t1 t2 sum_bounded_by_next_growth
  refine ⟨by simpa [cancellation_mod_three, sub_eq_add_neg] using t1 (0, ![1, 0]) (0, ![0, 1]),
    by simpa [cancellation_mod_three, Nat.cast_smul_eq_nsmul] using (sum_bounded_by_next_growth (0, ![1, 0]) n).1, (congrFun₂ hw _ _).trans_le
      (bounded_by_G_intro fun c => (existence_bound_nat_param _).trans_le ?_)⟩
  have a := s1.le (fun i => ((c i : ℕ) : ℤ), ![1, 0]) 0
  have b := t2 (0, ![1, 0]) (fun i => ((c i : ℕ) : ℤ), 0) n n0 ⟨_, rfl⟩
  rw [map_zero, add_zero] at a
  rw [Prod.mk_add_mk, zero_add, add_zero, cancellation_mod_three] at b
  simpa using a.trans b

theorem nonvanishing_even_exponential (T : section_retraction_structure E J θ) (nz : nonvanishing_on_set_homogeneous_polynomial_nonvanishing θ) {N : ℕ} (h : 0 < N) (h2 : 2 ∣ N) (P) : definable_x E θ N P ≠ 0 := fun e => by
  obtain ⟨K, rfl⟩ := dvd_iff_exists_eq_mul_left.1 h2
  obtain ⟨c, hc⟩ := nz P
  obtain ⟨z, d, -, k⟩ := gaussian_decomposition_root_of_unity T h (K • fun i => ((c i : ℕ) : ℤ))
  have := k P
  rw [composition_action_on_element (pos_of_mul_pos_left h zero_le_two), e, Pi.zero_apply, mul_zero, show apply_group_element_at_index 2 _ = unit_factor_two c from
    funext fun i => by simp [apply_group_element_at_index, unit_factor_two]] at this
  exact mul_ne_zero (ne_zero_graded_complex_eigenspace _) hc this

theorem transform_preserves_nonvanishing_and_bounds_height (h1 : main_conjugation_result) {x : κ → ℂ} (h : polynomial_data_structure x) (h0 : 0 ≤ minimal_height_height_bounds_and_theta_series_approximation x) :
    polynomial_data_structure (scaling_factor_existence x) ∧ minimal_height_height_bounds_and_theta_series_approximation (scaling_factor_existence x) ≤ Fintype.card κ * minimal_height_height_bounds_and_theta_series_approximation x := by
  classical
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (nondegenerate_implies_nonzero_and_normalized h).1
  have : Nonempty κ := ⟨i⟩
  have s0 : ∏ l with x l ≠ 0, x l ≠ 0 := Finset.prod_ne_zero_iff.2 fun l hl => (Finset.mem_filter.1 hl).2
  obtain ⟨a, b⟩ := (h1.2.1 _ x h).2 (Finset.univ.filter (x · ≠ 0)).card
  obtain ⟨c, d⟩ := (h1.1 _ _ ((∏ l with x l ≠ 0, x l) • scaling_factor_existence x) _ 0 fun Γ _ ν t _ => by
    rw [pow_zero, one_mul, norm_pow_bound]
    refine bounded_by_G_intro fun p => ?_
    by_cases z : x p.2 = 0
    · simp [scaling_factor_existence, z]
    have m : p.2 ∈ Finset.univ.filter (x · ≠ 0) := Finset.mem_filter.2 ⟨Finset.mem_univ _, z⟩
    rw [Pi.smul_apply, smul_eq_mul, scaling_factor_existence, ← Finset.prod_erase_mul _ _ m, mul_assoc, mul_div_cancel₀ _ z, map_mul,
      map_prod, ← Finset.card_erase_add_one m, pow_succ]
    exact mul_le_mul' (Finset.prod_le_pow_card _ _ _ fun l _ => valuation_le_sup_weighted_valuation_and_theta_function ν x l) (valuation_le_sup_weighted_valuation_and_theta_function ν x _)).2 a
    (smul_ne_zero s0 (Function.ne_iff.2 ⟨(i, i), div_ne_zero hi hi⟩))
  have := (h1.2.1 _ _ c).1 _ (inv_ne_zero s0)
  rw [inv_smul_smul₀ s0] at this
  rw [b, Nat.cast_zero, add_zero] at d
  exact ⟨this.1, (this.2.trans_le d).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Finset.card_le_univ _)) h0)⟩

theorem specific_sequence_norm_bound (h1 : main_conjugation_result) {x : κ → ℂ} (h : polynomial_data_structure x) : polynomial_data_structure ![(1 : ℂ), 1 / 2] ∧ minimal_height_height_bounds_and_theta_series_approximation ![(1 : ℂ), 1 / 2] ≤ 1 := by
  have : Nonempty κ := (Function.ne_iff.1 (nondegenerate_implies_nonzero_and_normalized h).1).nonempty
  obtain ⟨a, b⟩ := (h1.2.1 _ x h).2 0
  obtain ⟨c, d⟩ := (h1.1 _ _ ((2 : ℂ) • ![(1 : ℂ), 1 / 2]) _ 1 fun Γ _ ν t p => by
    rw [norm_pow_bound, pow_zero, pow_one, mul_one]
    exact bounded_by_G_intro (Fin.forall_fin_two.2 ⟨by simpa [one_add_one_eq_two] using p.2 1 1, by simpa using p.1⟩)).2 a
    (smul_ne_zero two_ne_zero (Function.ne_iff.2 ⟨0, one_ne_zero⟩))
  have := (h1.2.1 _ _ c).1 _ (inv_ne_zero two_ne_zero)
  rw [inv_smul_smul₀ two_ne_zero] at this
  exact ⟨this.1, this.2.trans_le (by rwa [b, Nat.cast_zero, zero_mul, zero_add, Nat.cast_one] at d)⟩

theorem tensor_product_norm_decomposition (h0 : quotient_ker_one_minus_sigma_mod_range) {x : κ → ℂ} {y : κ' → ℂ} (x0 : x ≠ 0) (y0_in_domain_X : y ≠ 0)
    (h : polynomial_data_structure fun p : κ × κ' => x p.1 * y p.2) : polynomial_data_structure x ∧ polynomial_data_structure y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 x0
  obtain ⟨j, hj⟩ := Function.ne_iff.1 y0_in_domain_X
  have := ((h0.1 _ _).2.1.1 h).2
  exact ⟨(h0.1 _ _).2.1.2 ⟨x0, fun a b => mul_div_mul_right (x a) (x b) hj ▸ this (a, j) (b, j)⟩,
    (h0.1 _ _).2.1.2 ⟨y0_in_domain_X, fun a b => mul_div_mul_left (y a) (y b) hi ▸ this (i, a) (i, b)⟩⟩

theorem trivial_property_holds_unconditionally : final_implication_lie_algebra_height_and_submodule := by
  rintro h0 h1 tr witt_trunc_lift nz ι _ _ _ ⟨H, rfl⟩ M0
  obtain ⟨e, lc⟩ := unit_avoidance_subset (ι := ι) tr witt_trunc_lift
  refine ⟨e * (Fintype.card ι + Fintype.card (ι → Fin (4 * H)) + (2 ^ Fintype.card ι : ℕ)),
    fun E J θ g T q hg a0 => ?_⟩
  replace nz := nz ι E J θ g T q
  obtain ⟨c₀, s0⟩ := Function.ne_iff.1 (nondegenerate_implies_nonzero_and_normalized a0).1
  replace lc := fun P Q n n0 Γ (_ : LinearOrderedCommGroupWithZero Γ) ν t p =>
    lc T q nz (by omega) s0 P Q n n0 Γ ν t p _ _ rfl rfl
  have : Nonempty (ι → Fin (4 * H)) := ⟨c₀⟩
  have p0 : 0 ≤ minimal_height_height_bounds_and_theta_series_approximation (definable_x E θ (4 * H) 0) := a0.elim fun t h => ((h0.1 _ _).1 t h).2.trans_eq ((h0.1 _ _).1 t h).1.symm
  obtain ⟨r1, r2⟩ := transform_preserves_nonvanishing_and_bounds_height h1 a0 p0
  obtain ⟨minimum_exponential_sum_implies_zero_derivative, fin24_to_fin4_integer_table⟩ := specific_sequence_norm_bound h1 a0
  obtain ⟨etale_lifting_2, invariant_poly_extension⟩ := (h1.2.1 _ _ minimum_exponential_sum_implies_zero_derivative).2 g
  obtain ⟨valuation_growth_bound, jacobian_wronskian_descent⟩ := h1.2.2 _ _ _ _ etale_lifting_2 r1
  have key : ∀ {α β : Type} [Fintype α] [Fintype β] [Nonempty β] {x : α → ℂ} {y : β → ℂ} {k : ℕ},
      (∀ (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (ν : ℂ →*₀ Γ) t, rule_entry ν t → trace_JAJA ν x ≤ (t ^ 2 ^ Fintype.card ι *
        trace_JAJA ν ![1, 1 / 2] ^ g * trace_JAJA ν (scaling_factor_existence (definable_x E θ (4 * H) 0))) ^ k * trace_JAJA ν y) → polynomial_data_structure y → x ≠ 0 → polynomial_data_structure x ∧ minimal_height_height_bounds_and_theta_series_approximation x ≤ minimal_height_height_bounds_and_theta_series_approximation y + k *
          (Fintype.card ι + Fintype.card (ι → Fin (4 * H)) + (2 ^ Fintype.card ι : ℕ)) * (minimal_height_height_bounds_and_theta_series_approximation (definable_x E θ (4 * H) 0) + 1) :=
    fun {α β} _ _ _ x y k h hy x0 => by
      obtain ⟨bound_iterated, k_leq_R_bound⟩ := (h1.2.1 _ _ valuation_growth_bound).2 k
      obtain ⟨card_le_two_pow_T, block_matrix_assembly⟩ := h1.2.2 _ _ _ _ bound_iterated hy
      refine ((h1.1 _ _ x _ (2 ^ Fintype.card ι * k) fun Γ _ ν t p => ?_).2 card_le_two_pow_T x0).imp_right fun b => b.trans ?_
      · rw [sup_valuation_product, norm_pow_bound, sup_valuation_product, norm_pow_bound, pow_mul, ← mul_assoc, ← mul_pow, ← mul_assoc]
        exact h Γ ν t p
      · rw [block_matrix_assembly, k_leq_R_bound, jacobian_wronskian_descent, invariant_poly_extension, Nat.cast_mul, add_comm _ (minimal_height_height_bounds_and_theta_series_approximation y), add_assoc, mul_comm _ (k : ℝ), ← mul_add, mul_assoc]
        refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ k.cast_nonneg)
        have := (mul_le_of_le_one_right g.cast_nonneg fin24_to_fin4_integer_table).trans (Nat.cast_le.2 hg)
        have := mul_nonneg (add_nonneg (Fintype.card ι).cast_nonneg (2 ^ Fintype.card ι : ℕ).cast_nonneg) p0
        have := (Fintype.card (ι → Fin (4 * H))).cast_nonneg (α := ℝ)
        linarith
  have sc : ∀ {N P}, polynomial_data_structure ((definable_x E θ (4 * H) 0 c₀)⁻¹ • definable_x E θ N P) → polynomial_data_structure (definable_x E θ N P) := fun h =>
    smul_inv_smul₀ s0 (definable_x E θ _ _) ▸ ((h1.2.1 _ _ h).1 _ s0).1
  have sc' := fun {N P} (h : polynomial_data_structure (definable_x E θ N P)) => (h1.2.1 _ _ h).1 _ (inv_ne_zero s0)
  have ne := fun {N} h h2 P => smul_ne_zero (inv_ne_zero s0) (nonvanishing_even_exponential T nz (N := N) h h2 P)
  have square_cubic_bound := ne M0 (Dvd.dvd.mul_right (by norm_num) H)
  have twisted_coeval_term : ∀ P Q, (fun p : _ × _ => ((definable_x E θ (4 * H) 0 c₀)⁻¹ • definable_x E θ (4 * H) P) p.1 *
      ((definable_x E θ (4 * H) 0 c₀)⁻¹ • definable_x E θ (4 * H) Q) p.2) ≠ 0 := fun P Q => (Function.ne_iff.1 (square_cubic_bound P)).elim fun i hi =>
    (Function.ne_iff.1 (square_cubic_bound Q)).elim fun j hj => Function.ne_iff.2 ⟨(i, j), mul_ne_zero hi hj⟩
  have p_is_nonunit : ∀ {α : Type} {x : α → ℂ} (k : ℕ), x ≠ 0 → x ^ k ≠ 0 := fun k h =>
    Function.ne_iff.2 ((Function.ne_iff.1 h).imp fun i => pow_ne_zero k)
  have pr := fun P Q (a : polynomial_data_structure (definable_x E θ (4 * H) P)) (b : polynomial_data_structure (definable_x E θ (4 * H) Q)) => key (fun Γ _ ν t p => by
    rw [sup_valuation_product, norm_pow_bound, sup_valuation_product]
    exact (lc P Q 1 one_pos Γ _ ν t p).1.1) ((h1.2.1 _ _ (h1.2.2 _ _ _ _ (sc' a).1 (sc' b).1).1).2 2).1
      (twisted_coeval_term (P + Q) (P - Q))
  have pm := fun P Q a b => (tensor_product_norm_decomposition h0 (square_cubic_bound _) (square_cubic_bound _) (pr P Q a b).1).imp sc sc
  let G : AddSubgroup (ι → ℝ) :=
    { carrier := {P | polynomial_data_structure (definable_x E θ (4 * H) P)}
      zero_mem' := a0
      add_mem' := fun a b => (pm _ _ a b).1
      neg_mem' := fun {P} a => zero_sub P ▸ (pm _ _ a0 a).2 }
  refine ⟨{ G with smul_mem' := fun x P a => sc ((h0.1 _ _).2.1.2 ⟨square_cubic_bound _, fun i j => ?_⟩) }, fun _ => Iff.rfl,
    fun a => ((h1.1 _ _ _ _ 0 (le_of_factored_as_root_of_unity_times fun c => ?_)).2 a0 (nonvanishing_even_exponential T nz M0 (by omega) _)).1, fun P a => ⟨?_, fun Q b => ?_⟩⟩
  · have := G.zsmul_mem a x.num
    rw [← Int.cast_smul_eq_zsmul ℚ, ← Rat.den_mul_eq_num, mul_smul, Nat.cast_smul_eq_nsmul] at this
    refine .of_pow (pow_pos x.den_pos 2) ?_
    rw [div_pow]
    exact ((h0.1 _ _).2.1.1 (key (fun Γ _ ν t p => by
      rw [norm_pow_bound]
      exact (lc (x • P) 0 x.den x.den_pos Γ _ ν t p).2.1) (sc' this).1 (p_is_nonunit _ (square_cubic_bound _))).1).2 i j
  · obtain ⟨z, d, integer_matrix_one, k⟩ := gaussian_decomposition_root_of_unity T M0 ((fun i => ((c i : ℕ) : ℤ)) + (4 * H) • a)
    have r := bilinear_form_shift_operator.D.unit_circle_char_power_rule E M0 one_pos (fun i => ((c i : ℕ) : ℤ)) a
    rw [mul_one, identity_coeff_at_index] at r
    refine ⟨_ * z, 2 * (4 * H), d, by omega, (mul_pow _ _ _).trans (by rw [r, integer_matrix_one, mul_one]), ?_⟩
    rw [mul_assoc, ← k, scaling_additive_bilinear_form_shift_operator, scaling_N_times_N_is_identity M0, definable_x, structure_morphism_data, structure_morphism_data, add_comm (evaluate_over_D a)]
    simp [alternating_bilinear_form_siegel_parabolic_covering, theta_zero_x]
  · rintro _ triangular_action_conditions ⟨n, rfl⟩
    have := key (fun Γ _ ν t p => (lc P 0 n (pos_of_mul_pos_right triangular_action_conditions M0.le) Γ _ ν t p).2.2) (sc' a).1
      (ne triangular_action_conditions (Dvd.dvd.mul_right (by omega) n) P)
    exact ⟨sc this.1, (sc' (sc this.1)).2 ▸ (sc' a).2 ▸ this.2⟩
  · obtain ⟨c1, c2⟩ := pm P Q a b
    obtain ⟨d1, d2⟩ := h1.2.2 _ _ _ _ (sc' a).1 (sc' b).1
    obtain ⟨d3, D4_vec_mul_injective⟩ := h1.2.2 _ _ _ _ (sc' c1).1 (sc' c2).1
    have complex_sum_bounded_by := ((h1.2.1 _ _ d1).2 2).2
    have derivation_six_is_zero := (pr P Q a b).2
    have h_derivation_bound_2 := (key (fun Γ _ ν t p => by
      rw [sup_valuation_product, norm_pow_bound, sup_valuation_product]
      exact (lc P Q 1 one_pos Γ _ ν t p).1.2) d3 (p_is_nonunit 2 (twisted_coeval_term P Q))).2
    rw [complex_sum_bounded_by, d2, D4_vec_mul_injective, (sc' a).2, (sc' b).2, (sc' c1).2, (sc' c2).2, Nat.cast_ofNat] at derivation_six_is_zero h_derivation_bound_2
    exact abs_le.2 ⟨by linarith, by linarith⟩

end theta_series_lie_algebra.lie_algebra_height_and_submodule.I
