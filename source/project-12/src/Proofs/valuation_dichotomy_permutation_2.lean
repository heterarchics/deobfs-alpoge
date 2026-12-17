import Proofs.valuation_dichotomy_order
import Proofs.valuation_dichotomy_properties

namespace bounded_height_framework.valuation_dichotomy_main
open bounded_height_framework.derivation_valuation_complex Classical

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem valuation_derivative_gap_bound {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) {v : Valuation F Γ} {i j n} (hn : valuation_int_part (v (u n)) = valuation_int_part (norm_sup v u))
    (h1 : ∀ g, D g ≠ 0 → (0 ≤ valuation_int_part (v g) → 0 ≤ valuation_int_part (v (D g))) ∧ -1 ≤ valuation_int_part (v (D g)) - valuation_int_part (v g))
    (f : ∀ i, to_fin_conversion v u i = 0 ∨ 7 ≤ to_fin_conversion v u i) (n0 : pp_element D u i j n ≠ 0) :
    to_fin_conversion v u i + to_fin_conversion v u j - 7 ≤ valuation_int_part (v (pp_element D u i j n)) := by
  have approx_zero_diophantine_approximation_main_3 : derivative_ratio_valuation_dichotomy_main D (u i / u j) ≠ 0 := fun z => n0 (by simp [pp_element, z])
  have d0 : D (u i / u j) ≠ 0 := fun z => approx_zero_diophantine_approximation_main_3 (by simp [derivative_ratio_valuation_dichotomy_main, z])
  have sum_three_permuted_u_equals_one := div_ne_zero (hu i) (hu j)
  have M : ∀ a b : F, a ≠ 0 → b ≠ 0 → valuation_int_part (v (a * b)) = valuation_int_part (v a) + valuation_int_part (v b) := fun a b ha hb => by
    rw [map_mul, second_component_multiplicative (by simpa) (by simpa)]
  have P : ∀ (a : F) (k : ℕ), a ≠ 0 → valuation_int_part (v (a ^ k)) = k * valuation_int_part (v a) := fun a k ha => by
    rw [map_pow, residue_pow (by simpa)]
  have a1 := M _ _ sum_three_permuted_u_equals_one (hu j)
  have a2 := M _ _ approx_zero_diophantine_approximation_main_3 sum_three_permuted_u_equals_one
  have a3 := M _ _ (inv_ne_zero (hu n)) (hu n)
  rw [div_mul_cancel₀ _ (hu j)] at a1
  rw [show derivative_ratio_valuation_dichotomy_main D (u i / u j) * (u i / u j) = D (u i / u j) from div_mul_cancel₀ _ sum_three_permuted_u_equals_one] at a2
  rw [inv_mul_cancel₀ (hu n), map_one, one_valuation_int_part_algebraic_laws] at a3
  have := h1 _ d0; have proper_subgroup_existence := f i; have fj := f j
  unfold to_fin_conversion at proper_subgroup_existence fj ⊢
  rw [pp_element, M _ _ (by simp [hu]) (by simp [hu, approx_zero_diophantine_approximation_main_3]), M _ _ (hu i) (by simp [hu, approx_zero_diophantine_approximation_main_3]), M _ _ (hu j) (by simp [approx_zero_diophantine_approximation_main_3]),
    P _ _ (inv_ne_zero (hu n)), P _ _ approx_zero_diophantine_approximation_main_3]
  push_cast; omega

theorem edge_or_valuation_bound_valuation_dichotomy_main {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) (f : valuation_divisibility_property_valuation_dichotomy_main K u fun _ e => e = 0 ∨ 7 ≤ e) {B : Set F}
    (hB : le_base u ⊆ B) (C : search_tree_structure D B fun δ q => permuted_extended_span_set D δ q u) (sub : ∀ δ q, closure_set D δ u ⊆ permuted_extended_span_set D δ q u)
    (e : Σ x, (C.S x).Dir) : (∃ e', C.Edge e e') ∨ ((∀ i, to_fin_conversion ((C.S e.1).w e.2) u i = 0 ∨ 7 ≤ to_fin_conversion ((C.S e.1).w e.2) u i) ∧
      ∀ i j n, (C.S e.1).w e.2 (u n) = norm_sup ((C.S e.1).w e.2) u → pp_element D u i j n ≠ 0 →
        0 ≤ valuation_int_part ((C.S e.1).w e.2 (pp_element D u i j n)) ∧
        to_fin_conversion ((C.S e.1).w e.2) u i + to_fin_conversion ((C.S e.1).w e.2) u j - 7 ≤ valuation_int_part ((C.S e.1).w e.2 (pp_element D u i j n))) := by
  refine (C.kinds e.1 e.2).imp_right ?_
  rintro (h | ⟨v, triple_from_xy, normed_field_to_absolute_value_eq_norm, h1, -, h3⟩)
  · have o : ∀ i, to_fin_conversion ((C.S e.1).w e.2) u i = 0 := fun i => by
      obtain ⟨n, hn⟩ := valuation_min_exists_fin4 ((C.S e.1).w e.2) u
      rw [to_fin_conversion, ← hn, S_w_direction_vanishing h (hB (.inl ⟨i, rfl⟩)), S_w_direction_vanishing h (hB (.inl ⟨n, rfl⟩))]; rfl
    obtain ⟨R, h1, h2⟩ := h
    refine ⟨fun i => .inl (o i), fun i j n _ _ => ?_⟩
    have r := fun i => h1 _ (hB (.inl ⟨i, rfl⟩))
    have q : ∀ i j, u i / u j ∈ R := fun i j => div_eq_mul_inv (u i) (u j) ▸ R.mul_mem (r i).1 (r j).2
    have : derivative_ratio_valuation_dichotomy_main D (u i / u j) ∈ R := by
      rw [derivative_ratio_valuation_dichotomy_main, div_eq_mul_inv (D _), inv_div]; exact R.mul_mem (h2 _ (q i j)).1 (q j i)
    have : 0 ≤ valuation_int_part ((C.S e.1).w e.2 (pp_element D u i j n)) :=
      (h2 _ (R.mul_mem (R.pow_mem (r n).2 2) (R.mul_mem (r i).1 (R.mul_mem (r j).1 (R.pow_mem this 7))))).2.2.2
    rw [o, o]; omega
  · have o := valuation_agrees_on_derivation_set hu fun g hg => h3 g (sub _ _ hg)
    refine ⟨fun i => o i ▸ f v triple_from_xy normed_field_to_absolute_value_eq_norm i, fun i j n hn n0 => ?_⟩
    have := o n
    rw [to_fin_conversion, to_fin_conversion, hn] at this
    rw [o, o, (h3 _ (sub _ _ (sublist_monotone (by norm_num) (pp_element_in_level_set _ hu i j n)))).1]
    exact ⟨pp_element_valuation_nonneg hu (by omega) h1 (f v triple_from_xy normed_field_to_absolute_value_eq_norm) n0, valuation_derivative_gap_bound hu (by omega) h1 (f v triple_from_xy normed_field_to_absolute_value_eq_norm) n0⟩

theorem not_special_when_uniform {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) (S : complex_structure_derivation_valuation_complex 2 K F D) {i : Fin 4}
    (h : ∀ d, S.w d (u i) = norm_sup (S.w d) u) : ¬ row_op_closed_property u S := by
  rintro ⟨n, j, hn, mv⟩
  have le : ∀ d, log_cubed_bound (S.w d (u n)) = log_cubed_bound (S.w d (u i)) ∧ valuation_int_part (S.w d (u i)) ≤ valuation_int_part (S.w d (u n)) := fun d => by
    have := (lex_order_le_iff_lex_order_valuation_injectivity (by simp [hu]) (by simp [hu])).1 (valuation_min_char_fin4.1 (h d) n)
    have e : S.base_valuation (u n) = S.base_valuation (u i) := le_antisymm (complex_structure_derivation_valuation_complex.valuation_min_monotone S d (valuation_min_char_fin4.1 (h d) n)) (valuation_min_char_fin4.1 hn i)
    rw [S.size, S.size, e] at this ⊢
    exact this.resolve_left (lt_irrefl _)
  have z := nonneg_finsupp_sum_zero_implies_zero (S.fin (u n / u i)) (fun d => by rw [valuation_div_ordered_group_valuation (hu n) (hu i)]; have := (le d).2; omega)
    (S.sum _).le
  obtain ⟨c, hc⟩ := S.regular (u j / u n) fun d => by
    have := z d
    rw [valuation_div_ordered_group_valuation (hu n) (hu i)] at this
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 (by simp [hu])), valuation_injective_on_positive (by simp [hu]) (by simp [hu]) (le d).1 (by omega)]
    exact valuation_min_char_fin4.1 (h d) j
  exact mv c hc

theorem type_index_characterization [IsAlgClosed K] [CharZero K] (hL : Loc) (hE : valuation_comparison_property) {u : Fin 4 → F} (s : sub_equiv_inductive D u)
    (S : complex_structure_derivation_valuation_complex 2 K F D) {q0 q I} (b : ∃ t, alg_indep_data_algebraic_independence_bounding S t) (h0 : q_add_mul_structure S.base_valuation S.δ0 q0) (h : ∀ d, q_add_mul_structure (S.w d) (S.δ d) (q d))
    (ty : indexed_flatness_condition u S q I) (d : S.Dir) (k : Fin 4) :
    (perm_invariant_valuation_property D S.base_valuation S.δ0 q0 u k ↔ k ∈ I) ∧ (perm_invariant_valuation_property D (S.w d) (S.δ d) (q d) u k ↔ k ∈ I) := by
  obtain ⟨-, hS, hC, hN, hA, -⟩ := hL
  obtain ⟨s0, s2⟩ := S_valuations_of_two_are_unit S
  have cross_term_matrix := hS K F D u s _ _ _ s0 S.alpha_idempotent_on_projection h0
  have sd := hS K F D u s _ _ _ (s2 d) (S.ap d) (h d)
  have char_coeff_map_range : ∀ {a X : Γ}, a < 1 → X ≠ 0 → a ^ 49 * X < X := fun ha hX =>
    mul_lt_of_lt_one_left (zero_lt_iff.2 hX) (pow_lt_one₀ zero_le' ha (by norm_num))
  have set_def : valuation_int_part (total_rank_sum D S.base_valuation S.δ0 u) = 0 := by
    obtain ⟨g, -, g1, -⟩ := (hE K F D u s S.base_valuation _ S.δ0 q0).1 fun _ _ => Iff.rfl
    rw [g1, S.valuation_int_zero]
  have teichmuller_lift_zero_teichmuller_lift_aggregation := valuation_injective_on_positive sd.1 cross_term_matrix.1 (hC K F D u s S _ _ b h0 h d) ((ty.1 d).trans set_def.symm)
  obtain ⟨τ, E, e⟩ := (hN K F D u s _ _ _ (s2 d) (S.ap d) (h d)).1 k
  have h' : ∃ c : Equiv.Perm (Fin 4) × F, c.1 0 = k ∧ solution_form D (S.w d) (S.δ d) (q d) (u ∘ c.1) c.2 := ⟨(τ, E), e⟩
  have t := ty.2 k d
  rw [normed_field_to_absolute_value_eq_norm, dif_pos h'] at t
  obtain ⟨product_le_c_m_sq_both_le_m, choice_I2_lower_bound⟩ := h'.choose_spec
  generalize h'.choose.1 = ρ at t product_le_c_m_sq_both_le_m choice_I2_lower_bound
  generalize h'.choose.2 = G at t choice_I2_lower_bound
  have mv : ∀ σ : Equiv.Perm (Fin 4), σ 0 = k → (σ⁻¹ * ρ) 0 = 0 ∧ solution_form D (S.w d) (S.δ d) (q d) ((u ∘ σ) ∘ ⇑(σ⁻¹ * ρ)) G ∧
      ∀ w, valuation_lt_r w (u ∘ σ) G = valuation_lt_r w (u ∘ ρ) G := fun σ c =>
    ⟨by simp [product_le_c_m_sq_both_le_m, ← c], by convert choice_I2_lower_bound using 1; ext; simp, fun w => by rw [perm_valuation_formula, perm_valuation_formula, c, product_le_c_m_sq_both_le_m]⟩
  have T_r_determine_point : ∀ (w : Valuation F Γ) (σ : Equiv.Perm (Fin 4)) E X, valuation_lt_r w (u ∘ σ) (E - G) < X →
      (valuation_lt_r w (u ∘ σ) E = X ↔ valuation_lt_r w (u ∘ σ) G = X) := fun w σ E X lt => by
    simp only [perm_valuation_formula] at lt ⊢
    constructor <;> intro c
    · rw [← c] at lt ⊢; rw [w.map_eq_of_sub_lt (x := E) (y := G) (by rw [Valuation.map_sub_swap]; exact pow_seven_order lt)]
    · rw [← c] at lt ⊢; rw [w.map_eq_of_sub_lt (pow_seven_order lt)]
  have id : valuation_lt_r (S.w d) (u ∘ ρ) G = total_rank_sum D S.base_valuation S.δ0 u ↔ k ∈ I :=
    ⟨fun c => by by_contra n; obtain ⟨Y, -, parameter_y_at_least_one, y2⟩ := t.2 n; exact (parameter_y_at_least_one.trans_lt y2).ne c, t.1⟩
  have i0 : valuation_lt_r S.base_valuation (u ∘ ρ) G = total_rank_sum D S.base_valuation S.δ0 u ↔ k ∈ I := by
    unfold valuation_lt_r at t ⊢
    rw [← map_pow] at t ⊢
    generalize (_ : F) ^ 7 = G at t ⊢
    refine ⟨fun c => ?_, fun c => ?_⟩
    · by_contra n
      obtain ⟨Y, h_deficiency, parameter_y_at_least_one, y2⟩ := t.2 n
      have permuted_u_nonzero : G ≠ 0 := fun z => cross_term_matrix.1 (by simp [← c, z])
      have covering_property_fast_growing_bounds_algebraic : Y ≠ 0 := fun z => permuted_u_nonzero (by simpa [z] using parameter_y_at_least_one)
      rw [lex_order_le_iff_lex_order_valuation_injectivity (by simpa) covering_property_fast_growing_bounds_algebraic, S.size, c] at parameter_y_at_least_one
      rw [lex_order_lt_iff_lex_order_valuation_injectivity covering_property_fast_growing_bounds_algebraic cross_term_matrix.1, set_def, h_deficiency] at y2
      rcases parameter_y_at_least_one with parameter_y_at_least_one | parameter_y_at_least_one <;> rcases y2 with y2 | y2 <;> first | linarith [parameter_y_at_least_one.1] | linarith | exact y2.2.false
    · have permuted_u_nonzero : G ≠ 0 := fun z => cross_term_matrix.1 (by simp [← t.1 c, z])
      exact valuation_injective_on_positive (by simpa) cross_term_matrix.1 (by rw [← t.1 c, S.size]) (by rw [set_def, S.valuation_int_zero])
  have a0 := fun σ c E residue_field_alg_instance => T_r_determine_point S.base_valuation σ E _ ((hA K F D _ (s.bounded_equiv σ) S _ _ b h0 h d _ E G (mv σ c).1 residue_field_alg_instance
    (mv σ c).2.1).trans_lt (by rw [cross_term_matrix.2.1]; exact char_coeff_map_range s0 cross_term_matrix.1))
  refine ⟨⟨fun ⟨σ, E, c, residue_field_alg_instance, r⟩ => i0.1 ((mv σ c).2.2 _ ▸ (a0 σ c E residue_field_alg_instance).1 r), fun c => ?_⟩,
    ⟨fun ⟨σ, E, c, residue_field_alg_instance, r⟩ => id.1 ?_, fun c => ⟨ρ, G, product_le_c_m_sq_both_le_m, choice_I2_lower_bound, teichmuller_lift_zero_teichmuller_lift_aggregation ▸ id.2 c⟩⟩⟩
  · obtain ⟨σ, E, c0, residue_field_alg_instance⟩ := (hN K F D u s _ _ _ s0 S.alpha_idempotent_on_projection h0).1 k
    exact ⟨σ, E, c0, residue_field_alg_instance, (a0 σ c0 E residue_field_alg_instance).2 (((mv σ c0).2.2 _).trans (i0.2 c))⟩
  · rw [← teichmuller_lift_zero_teichmuller_lift_aggregation, ← (mv σ c).2.2]
    exact (T_r_determine_point _ σ E _ ((((hN K F D _ (s.bounded_equiv σ) _ _ _ (s2 d) (S.ap d) (h d)).2 E residue_field_alg_instance).2 _ G (mv σ c).1
      (mv σ c).2.1).trans_lt (by rw [sd.2.1]; exact char_coeff_map_range (s2 d) sd.1))).1 r

theorem perm_invariance_of_valuation_dichotomy_main {w : Valuation F Γ} {δ q : F → F} {u : Fin 4 → F} (τ : Equiv.Perm (Fin 4))
    (h : total_rank_sum D w δ (u ∘ τ) = total_rank_sum D w δ u) (k : Fin 4) : perm_invariant_valuation_property D w δ q (u ∘ τ) k ↔ perm_invariant_valuation_property D w δ q u (τ k) := by
  refine ⟨fun ⟨σ, E, c, i, r⟩ => ⟨τ * σ, E, by simp [c], i, h ▸ r⟩, fun ⟨σ, E, c, i, r⟩ => ?_⟩
  have e : (u ∘ τ) ∘ ⇑(τ⁻¹ * σ) = u ∘ σ := by ext; simp
  exact ⟨τ⁻¹ * σ, E, by simp [c], e ▸ i, by rw [e, h]; exact r⟩

theorem pp_permutation_equivariance_valuation_dichotomy_main (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) (i j : Fin 4) :
    pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := by unfold pp; rw [perm_invariance_of]; rfl
theorem derivation_symmetric_fn_perm_invariant (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) : pair_sup D w (u ∘ σ) = pair_sup D w u :=
  le_antisymm (Finset.sup_le fun c _ => (pp_permutation_equivariance_valuation_dichotomy_main w u σ _ _).trans_le (pp_bounded_by_f w u _ _)) <| Finset.sup_le fun c _ => by
    simpa [pp_permutation_equivariance_valuation_dichotomy_main] using pp_bounded_by_f (D := D) w (u ∘ σ) (σ.symm c.1) (σ.symm c.2)
theorem valuation_quotient_rule_pairing_valuation_bounds {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : derivative_ratio_valuation_dichotomy_main D (a / b) = D a / a - D b / b := by
  rw [derivative_ratio_valuation_dichotomy_main, D.leibniz_div]; simp only [smul_eq_mul]; field_simp
theorem pp_symmetric_valuation_dichotomy_main (w : Valuation F Γ) {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) (i j : Fin 4) : pp D w u i j = pp D w u j i := by
  unfold pp
  rw [valuation_quotient_rule_pairing_valuation_bounds (hu i) (hu j), valuation_quotient_rule_pairing_valuation_bounds (hu j) (hu i), map_mul, map_mul w (u j * u i), mul_comm (u j), map_pow, map_pow,
    Valuation.map_sub_swap]

end bounded_height_framework.valuation_dichotomy_main
