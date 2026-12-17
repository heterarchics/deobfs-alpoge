import Proofs.derivation_valuation_bound_3
set_option autoImplicit false
set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace transcendence_main_conjectures.product_span_main_results.P
open derivation_approximation_framework reduction_valuation_roth transcendence_bounded_freeness.dual_pair_separation.J Set MvPolynomial transcendence_main_conjectures.derivation_valuation_weierstrass.W
variable {k K σ : Type} [Field k] [CharZero k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] {O : ValuationSubring K}

theorem derivation_valuation_bound_or_special_form (lifted_char_poly_eval : implies_full_data) (valuation_extension_property_instance : valuation_extension_property_derivation_approximation_framework) (shift_deriv : derivation_vanishing_on_adjoin_derivation_approximation_framework) {z : σ → K} {D : σ → Derivation k K K} (f : tangent_space_structure z D) {v h : σ → K} {i : σ} {a : σ → ℕ}
    (d : transcendence_basis_special_element k O v i) (u : uniform_random_variable O (v i)) (hh : ∀ j, h j ∈ O) (eval_two_hom_construction : ∀ j, O.valuation (h j) = O.valuation (v i) ^ a j) :
    O.valuation (wronskian_det_derivation_valuation_bounds_6 D h) ≤ O.valuation (wronskian_det_derivation_valuation_bounds_6 D v * ∏ j, h j) ∨
      ∃ (i₀ : σ) (y : σ → K), transcendence_basis_special_element k O y i₀ ∧ y i₀ = h i₀ ∧ ∀ j ≠ i₀, y j = h j ^ a i₀ / h i₀ ^ a j := by
  obtain ⟨-, E, lift_to_zmod_p_pow, e, derivation_value_valuation_bound⟩ := delta_integrality_discriminant.full_closure_structure_instance lifted_char_poly_eval shift_deriv f d u
  obtain ⟨⟨-, o⟩, -, -, -, log_cubed_bound, -⟩ := valuation_extension_property_instance k K f.fg σ O v i d
  have p0 : 0 < O.valuation (v i) := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 u.1)
  have h0 : ∀ j, h j ≠ 0 := fun j => (Valuation.ne_zero_iff O.valuation).1 ((eval_two_hom_construction j).trans_ne (pow_pos p0 _).ne')
  rw [e h, map_mul, map_mul]
  refine or_iff_not_imp_left.2 fun n => ?_
  replace n : ¬ O.valuation (wronskian_det_derivation_valuation_bounds_6 E h) ≤ O.valuation (∏ j, h j) := fun q => n (mul_le_mul_right q _)
  obtain ⟨i₀, a0⟩ : ∃ j, a j ≠ 0 := by_contra fun q => n (by
    have := (O.valuation_le_one_iff _).2 (delta_integrality_discriminant.mod_index (D := E) h 1 fun b c => by simpa using derivation_value_valuation_bound b _ (hh c))
    rw [map_prod, Finset.prod_eq_one fun j _ => by rw [eval_two_hom_construction, not_not.1 fun t => q ⟨j, t⟩, pow_zero]]
    simpa using this)
  obtain ⟨y, y_is_nonzero, parameter_y_at_least_one⟩ : ∃ y : σ → K, y i₀ = h i₀ ∧ ∀ j ≠ i₀, y j = h j ^ a i₀ / h i₀ ^ a j :=
    ⟨Function.update (fun j => h j ^ a i₀ / h i₀ ^ a j) i₀ (h i₀), by simp, fun j q => by simp [q]⟩
  have valuation_span_power_height_bound : ∀ j ≠ i₀, O.valuation (y j) = 1 := fun j q => by
    rw [parameter_y_at_least_one j q, map_div₀, map_pow, map_pow, eval_two_hom_construction, eval_two_hom_construction, ← pow_mul, ← pow_mul, mul_comm, div_self (pow_pos p0 _).ne']
  have measurable_option_wrap : ∀ j, y j ∈ O := fun j => by
    by_cases q : j = i₀
    · rw [q, y_is_nonzero]
      exact hh _
    · exact (O.valuation_le_one_iff _).1 (valuation_span_power_height_bound j q).le
  have sigma_tendsto_at_top : ¬ O.valuation (wronskian_det_derivation_valuation_bounds_6 E y) ≤ O.valuation (h i₀) := fun q => n (by
    obtain ⟨s, s0, s1⟩ : ∃ s : σ → K, s i₀ = 1 ∧ ∀ j ≠ i₀, s j = y j * a i₀ / h j :=
      ⟨Function.update (fun j => y j * a i₀ / h j) i₀ 1, by simp, fun j q => by simp [q]⟩
    have t : wronskian_det_derivation_valuation_bounds_6 E y = (∏ j, s j) * wronskian_det_derivation_valuation_bounds_6 E h := by
      rw [wronskian_det_derivation_valuation_bounds_6, wronskian_det_derivation_valuation_bounds_6, ← Matrix.det_transpose, ← Matrix.det_transpose (Matrix.of fun a b => E a (h b)), ← Matrix.det_mul_column]
      refine Matrix.det_eq_of_forall_row_eq_smul_add_const (fun j => if j = i₀ then 0 else -(y j * a j / h i₀)) i₀ (ite_eq_left rfl) fun j b => ?_
      by_cases q : j = i₀
      · simp [q, y_is_nonzero, s0]
      · have l : ∀ (c : K) (m : ℕ), c ≠ 0 → E b (c ^ m) = c ^ m * (m * E b c / c) := fun c m c0 => by
          rcases m with _ | m
          · simp
          · rw [Derivation.leibniz_pow]
            simp only [Nat.add_sub_cancel, smul_eq_mul, nsmul_eq_mul, pow_succ]
            field_simp
        have := h0 j
        have := h0 i₀
        simp only [Matrix.transpose_apply, Matrix.of_apply, ite_eq_right q, s0, s1 j q, parameter_y_at_least_one j q, Derivation.leibniz_div, l _ _ (h0 _), smul_eq_mul]
        field_simp
        ring
    have t' : O.valuation (∏ j, s j) * O.valuation (∏ j, h j) = O.valuation (h i₀) := by
      rw [← map_mul, ← Finset.prod_mul_distrib, map_prod, Finset.prod_eq_single i₀ (fun j _ q => by
        rw [s1 j q, div_mul_cancel₀ _ (h0 j), map_mul, valuation_span_power_height_bound j q, valuation_of_nonzero_nat_derivation_valuation_weierstrass o a0, one_mul]) (by simp), s0, one_mul]
    rw [t, map_mul, ← t'] at q
    exact le_of_mul_le_mul_left q (zero_lt_iff.2 (left_ne_zero_of_mul (t'.trans_ne ((Valuation.ne_zero_iff _).2 (h0 i₀))))))
  refine ⟨i₀, y, ⟨AlgebraicIndependent.isTranscendenceBasis_of_trdeg_le_of_finite (algebraicIndependent_iff.2 fun P q => by_contra fun t => ?_)
    d.1.cardinalMk_eq_trdeg.ge, ?_, fun P t q => ?_⟩, y_is_nonzero, parameter_y_at_least_one⟩
  · refine prop_holds_by_partial_derivatives (p := fun P => aeval y P ≠ 0) univ (fun c n => by simpa using n) (fun P j _ r t => sigma_tendsto_at_top ?_) P t (fun _ _ => trivial) q
    have := derivation_eval_update E y j P
    rw [t, wronskian_det_derivation_valuation_bounds_6, Matrix.det_eq_zero_of_column_eq_zero j (by simp)] at this
    rw [(mul_eq_zero.1 this.symm).resolve_left r, map_zero]
    exact zero_le
  · rw [y_is_nonzero, eval_two_hom_construction]
    exact pow_lt_one₀ p0.le u.2.1 a0
  · refine prop_holds_by_partial_derivatives (p := fun P => O.valuation (aeval y P) = 1) {j | j ≠ i₀} (fun c n => by simpa using card_le_pow_self o n)
      (fun P j m r => by_contra fun t => sigma_tendsto_at_top ?_) P t fun j m e => q (e ▸ m)
    have l : O.valuation (aeval y P) ≤ O.valuation (v i) := u.2.2 _ (lt_of_le_of_ne ((O.valuation_le_one_iff _).2
      (eval₂_mem (fun _ _ => o _) measurable_option_wrap)) t)
    have := (log_cubed_bound E lift_to_zmod_p_pow (Function.update y j (aeval y P))).1
    rw [derivation_eval_update, map_mul, map_mul, r, one_mul, Finset.prod_eq_mul i₀ j (Ne.symm m) (fun c _ q => by
      rw [Function.update_of_ne q.2, valuation_span_power_height_bound c q.1]) (by simp) (by simp), Function.update_of_ne (Ne.symm m), Function.update_self, y_is_nonzero] at this
    exact le_of_mul_le_mul_right (this.trans (mul_le_mul_right l _)) p0

theorem valuation_discrete_sup_equals_exponent {π a : K} (u : uniform_random_variable O π) {n : ℕ} (h : O.valuation a = O.valuation π ^ n) : sSup {e | ∀ π, uniform_random_variable O π → O.valuation a ≤ O.valuation π ^ e} = n :=
  IsGreatest.csSup_eq ⟨fun _ u' => h.trans_le (pow_le_pow_left' (u'.2.2 _ u.2.1) n),
    fun _ m => (pow_le_pow_iff_right_of_lt_one₀ (O.valuation.pos_iff.2 u.1) u.2.1).1 (h.ge.trans (m π u))⟩

theorem derivation_of_quotient_power (δ : Derivation k K K) {a b : K} (a0 : a ≠ 0) (index_three : b ≠ 0) (p q : ℕ) : δ (a ^ p / b ^ q) = a ^ p / b ^ q * (p * (δ a / a) - q * (δ b / b)) := by
  have l : ∀ (c : K) (m : ℕ), c ≠ 0 → δ (c ^ m) = c ^ m * (m * δ c / c) := fun c m c0 => by
    rcases m with _ | m
    · simp
    · rw [Derivation.leibniz_pow]
      simp only [Nat.add_sub_cancel, smul_eq_mul, nsmul_eq_mul, pow_succ]
      field_simp
  simp only [Derivation.leibniz_div, l _ _ a0, l _ _ index_three, smul_eq_mul]
  field_simp

theorem exponential_inequality_equivalence {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {g p e u H J : Γ} (p0 : 0 < p) (e0 : 0 < e) (H0 : 0 < H) (eisenstein_lambert_series : 0 < J) (h : u * H = J * p) (r t : ℕ) :
    g * p ^ t ≤ e * u ^ (r + t) ↔ g * (H / J) ^ (r + t) / e ≤ p ^ r := by
  have : u * (H / J) = p := by rw [← mul_div_assoc, h, mul_div_cancel_left₀ _ eisenstein_lambert_series.ne']
  rw [div_le_iff₀ e0, ← mul_le_mul_iff_left₀ (pow_pos (div_pos H0 eisenstein_lambert_series) (r + t)), ← mul_le_mul_iff_left₀ (b := g * _) (c := p ^ r * e) (pow_pos p0 t), mul_assoc e, ← mul_pow, this,
    mul_right_comm g, mul_right_comm (p ^ r), ← pow_add, mul_comm e]

theorem valuation_divisibility_dichotomy (lifted_char_poly_eval : implies_full_data) (derivation_valuation_dichotomy : derivation_valuation_dichotomy_derivation_approximation_framework) (valuation_extension_property_instance : valuation_extension_property_derivation_approximation_framework) (shift_deriv : derivation_vanishing_on_adjoin_derivation_approximation_framework) (height_function_diameter_properties_from_analyticity : height_function_diameter_properties_derivation_approximation_framework) {z h : σ → K} {D D' : σ → Derivation k K K} (f : tangent_space_structure z D) (valuation_int_part : K → ℕ)
    (specialized_chart_implication : ∀ π a n, uniform_random_variable O π → O.valuation a = O.valuation π ^ n → valuation_int_part a = n) {m r : ℕ} (l : r ≤ m) (g : K) {e : K} (o : derivation_on_ideal_derivation_extension_algebraic k O) (f' : tangent_space_structure h D') (hh : ∀ i, h i ∈ O) (e0 : e ≠ 0) :
    ((¬ ∃ (i : σ) (y : σ → K), transcendence_basis_special_element k O y i ∧ y i = h i ∧ ∀ j ≠ i, y j = h j ^ valuation_int_part (h i) / h i ^ valuation_int_part (h j)) → g * ((∏ i, h i) / wronskian_det_derivation_valuation_bounds_6 D h) ^ m / e ∈ O →
      ∀ π, uniform_random_variable O π → cone_small_valuation D O m (g * π ^ (m - r)) (O.valuation e)) ∧
    ((∃ (i : σ) (y : σ → K), transcendence_basis_special_element k O y i ∧ y i = h i ∧ ∀ j ≠ i, y j = h j ^ valuation_int_part (h i) / h i ^ valuation_int_part (h j)) → (∀ i c, O.valuation (h i * D' i c) ≤ O.valuation c) ∧
      ((∀ π, uniform_random_variable O π → cone_small_valuation D O m (g * π ^ (m - r)) (O.valuation e)) ↔ g * ((∏ i, h i) / wronskian_det_derivation_valuation_bounds_6 D h) ^ m / e ∈ O ∧
        (g * ((∏ i, h i) / wronskian_det_derivation_valuation_bounds_6 D h) ^ m / e ≠ 0 → r ≤ valuation_int_part (g * ((∏ i, h i) / wronskian_det_derivation_valuation_bounds_6 D h) ^ m / e)))) := by
  have := o.1
  obtain ⟨ϖ, un, fac⟩ := dvr_derivation_integrality.teichm_ller_lift O
  have algebraic_dependence_scaling_algebraic_dependence_bounds : ∀ π, uniform_random_variable O π → ∀ a ∈ O, a ≠ 0 → O.valuation a = O.valuation π ^ valuation_int_part a := fun π u a m n => by
    obtain ⟨c, w, period_matrix_col0, e⟩ := fac a m n
    have : O.valuation a = O.valuation π ^ c := by rw [e, map_mul, period_matrix_col0, one_mul, map_pow, le_antisymm (u.2.2 _ un.2.1) (un.2.2 _ u.2.1)]
    rwa [specialized_chart_implication π a c u this]
  have h0 : ∀ i, h i ≠ 0 := f'.tb.1.ne_zero
  have H0 : ∏ i, h i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => h0 i
  obtain ⟨eisenstein_lambert_series, ch⟩ := (lifted_char_poly_eval k K f.fg σ h f'.tb).2 z D f
  refine ⟨fun n q π u => ?_, fun ⟨i₀, y, d, y_is_nonzero, parameter_y_at_least_one⟩ => ?_⟩
  · have a : cone_small_valuation D O 1 (wronskian_det_derivation_valuation_bounds_6 D h / ∏ i, h i) 1 := by
      obtain a | ⟨v, i, d, p⟩ := derivation_valuation_dichotomy k K f.fg σ z D f O o
      · exact a _
      refine ⟨v, (valuation_extension_property_instance k K f.fg σ O v i d).2.1, ?_⟩
      rw [one_mul, pow_one, map_div₀, div_le_iff₀ (O.valuation.pos_iff.2 H0), ← map_mul]
      exact (derivation_valuation_bound_or_special_form lifted_char_poly_eval valuation_extension_property_instance shift_deriv f d p hh fun j => algebraic_dependence_scaling_algebraic_dependence_bounds _ p _ (hh j) (h0 j)).resolve_right n
    have b := (a.pow m).smul (g' := g * ((∏ i, h i) / wronskian_det_derivation_valuation_bounds_6 D h) ^ m / e * π ^ (m - r) * e) (γ' := O.valuation e) (by
      rw [one_pow, mul_one, map_mul, map_mul, map_pow]
      exact mul_le_of_le_one_left' (mul_le_one' ((O.valuation_le_one_iff _).2 q) (pow_le_one' u.2.1.le _)))
    rwa [mul_one, mul_right_comm _ _ e, div_mul_cancel₀ _ e0, mul_right_comm, mul_assoc g, ← mul_pow, div_mul_div_cancel₀ eisenstein_lambert_series, div_self H0, one_pow, mul_one] at b
  obtain ⟨-, measurable_option_wrap, -, injective_update, -⟩ := valuation_extension_property_instance k K f.fg σ O y i₀ d
  have c1 : ∀ i c, O.valuation (h i * D' i c) ≤ O.valuation c := fun i => by
    have t : ∀ j, (h i • D' i) (h j) / h j ∈ O := fun j => by
      rw [Derivation.smul_apply, f'.dual]
      split_ifs with q
      · rw [q, smul_eq_mul, mul_one, div_self (h0 j)]
        exact one_mem O
      · rw [smul_zero, zero_div]
        exact zero_mem O
    exact (derivation_preserves_valuation_ring_derivation_valuation_weierstrass lifted_char_poly_eval valuation_extension_property_instance shift_deriv f.fg d (h i • D' i) fun j n => by
      have := measurable_option_wrap j
      rw [parameter_y_at_least_one j n] at this ⊢
      rw [derivation_of_quotient_power _ (h0 _) (h0 _)]
      exact mul_mem this (sub_mem (mul_mem (natCast_mem O _) (t _)) (mul_mem (natCast_mem O _) (t _)))).2 _ (h0 i₀) (y_is_nonzero ▸ d.2.1) (t i₀)
  have key : ∀ π, uniform_random_variable O π → (cone_small_valuation D O m (g * π ^ (m - r)) (O.valuation e) ↔ O.valuation (g * ((∏ i, h i) / wronskian_det_derivation_valuation_bounds_6 D h) ^ m / e) ≤ O.valuation π ^ r) := fun π u => by
    obtain ⟨v, d', rfl⟩ : ∃ v : σ → K, transcendence_basis_special_element k O v i₀ ∧ v i₀ = π := ⟨_, injective_update π u, Function.update_self ..⟩
    obtain ⟨-, E, lift_to_zmod_p_pow, e', -⟩ := delta_integrality_discriminant.full_closure_structure_instance lifted_char_poly_eval shift_deriv f d' u
    obtain ⟨-, subtype_base_element, -, -, log_cubed_bound, -⟩ := valuation_extension_property_instance k K f.fg σ O v i₀ d'
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le l
    rw [(height_function_diameter_properties_from_analyticity k K f.fg σ z D f O o).2.1 v i₀ _ _ _ d' u, Nat.add_sub_cancel_left]
    simp only [map_mul, map_pow, map_div₀]
    refine exponential_inequality_equivalence (O.valuation.pos_iff.2 u.1) (O.valuation.pos_iff.2 e0) (O.valuation.pos_iff.2 H0) (O.valuation.pos_iff.2 eisenstein_lambert_series) (le_antisymm ?_ ?_) r t
    · have v0 : ∀ j, 0 < O.valuation (v j) := fun j => O.valuation.pos_iff.2 (d'.1.1.ne_zero j)
      have a := (O.valuation_le_one_iff _).2 (delta_integrality_discriminant.mod_index (D := fun a => h a • D' a) v (fun b => (v b)⁻¹) fun a b => (O.valuation_le_one_iff _).1 (by
        rw [map_mul, map_inv₀, inv_mul_le_iff₀ (v0 b), mul_one]
        exact c1 a _))
      rw [show wronskian_det_derivation_valuation_bounds_6 (fun a => h a • D' a) v = (∏ i, h i) * wronskian_det_derivation_valuation_bounds_6 D' v from Matrix.det_mul_column h (Matrix.of fun a b => D' a (v b)), Finset.prod_inv_distrib, map_mul, map_inv₀,
        map_prod _ v, inv_mul_le_iff₀ (Finset.prod_pos fun j _ => v0 j), mul_one, map_mul, ← Finset.mul_prod_erase _ (fun j => O.valuation (v j)) (Finset.mem_univ i₀)] at a
      rw [ch D' f' v, map_mul, mul_assoc, mul_comm (O.valuation (wronskian_det_derivation_valuation_bounds_6 D' v))]
      exact mul_le_mul' le_rfl (a.trans (mul_le_of_le_one_right' (Finset.prod_le_one' fun j _ => (O.valuation_le_one_iff _).2 (subtype_base_element j))))
    · rw [e' h, map_mul, mul_assoc, ← map_mul _ (wronskian_det_derivation_valuation_bounds_6 E h), map_prod]
      exact mul_le_mul' le_rfl (log_cubed_bound E lift_to_zmod_p_pow h).1
  generalize g * ((∏ i, h i) / wronskian_det_derivation_valuation_bounds_6 D h) ^ m / e = G at key ⊢
  refine ⟨c1, fun a => ?_, fun ⟨a, b⟩ π u => (key π u).2 ?_⟩
  · have b := (key ϖ un).1 (a ϖ un)
    have c := (O.valuation_le_one_iff _).1 (b.trans (pow_le_one' un.2.1.le _))
    exact ⟨c, fun n => (pow_le_pow_iff_right_of_lt_one₀ (O.valuation.pos_iff.2 un.1) un.2.1).1 ((algebraic_dependence_scaling_algebraic_dependence_bounds ϖ un G c n).ge.trans b)⟩
  · by_cases n : G = 0
    · rw [n, map_zero]
      exact zero_le
    · exact (algebraic_dependence_scaling_algebraic_dependence_bounds π u G a n).trans_le (pow_le_pow_right_of_le_one' u.2.1.le (b n))

theorem ceiling_division_le_self (m μ : ℕ) : m ⌈/⌉ μ ≤ m := by
  rcases μ.eq_zero_or_pos with rfl | h
  · simp
  · exact (ceilDiv_le_iff_le_smul h).2 (Nat.le_mul_of_pos_left m h)
end transcendence_main_conjectures.product_span_main_results.P
