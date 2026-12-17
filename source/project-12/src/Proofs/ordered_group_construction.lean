import Proofs.polynomial_valuation_dichotomy

noncomputable section

namespace bounded_height_framework.valuation_dichotomy_main

open bounded_height_framework.derivation_valuation_complex bounded_height_framework.valuation_derivation_framework Polynomial Equiv
open Classical

namespace loc_implies_nondegenerate_sub

def mk (x : ℝ) (k : ℤ) : Γ :=
  ((Multiplicative.ofAdd (toLex (x, k)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem gamma_mk_mul_gamma_ordered_group_construction (x y : ℝ) (k j : ℤ) : mk x k * mk y j = mk (x + y) (k + j) := by
  unfold mk; rw [← WithZero.coe_mul, ← ofAdd_add]; rfl

theorem real_part_mk (x : ℝ) (k : ℤ) : log_cubed_bound (mk x k) = x := by
  simp [log_cubed_bound, mk]

theorem int_part_mk (x : ℝ) (k : ℤ) : valuation_int_part (mk x k) = -k := by
  simp [valuation_int_part, mk]

theorem gamma_surj_mk (γ : Γ) (h : γ ≠ 0) : ∃ x k, γ = mk x k := by
  obtain ⟨m, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  exact ⟨(ofLex (Multiplicative.toAdd m)).1, (ofLex (Multiplicative.toAdd m)).2, by simp [mk]⟩

theorem gamma_mk_le_iff_gamma_ordered_group_construction (x y : ℝ) (k j : ℤ) :
    mk x k ≤ mk y j ↔ x < y ∨ x = y ∧ k ≤ j := by
  unfold mk; rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le]; exact Prod.Lex.toLex_le_toLex

theorem one_eq_mk_zero_zero_gamma_ordered_group_construction : (1 : Γ) = mk 0 0 := rfl

theorem valuation_one_eq_zero_gamma_ordered_group_construction : log_cubed_bound (1 : Γ) = 0 := by rw [one_eq_mk_zero_zero_gamma_ordered_group_construction, real_part_mk]

theorem first_component_multiplicative {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : log_cubed_bound (a * b) = log_cubed_bound a + log_cubed_bound b := by
  obtain ⟨x, k, rfl⟩ := gamma_surj_mk a ha
  obtain ⟨y, j, rfl⟩ := gamma_surj_mk b hb
  rw [gamma_mk_mul_gamma_ordered_group_construction]; simp only [real_part_mk]

theorem valuation_pow_gamma_ordered_group_construction {a : Γ} (ha : a ≠ 0) (n : ℕ) : log_cubed_bound (a ^ n) = n * log_cubed_bound a := by
  induction n with
  | zero => simp [valuation_one_eq_zero_gamma_ordered_group_construction]
  | succ n ih => rw [pow_succ, first_component_multiplicative (pow_ne_zero _ ha) ha, ih]; push_cast; ring

theorem valuation_monotone_gamma_ordered_group_construction {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h : a ≤ b) : log_cubed_bound a ≤ log_cubed_bound b := by
  obtain ⟨x, k, rfl⟩ := gamma_surj_mk a ha
  obtain ⟨y, j, rfl⟩ := gamma_surj_mk b hb
  rw [gamma_mk_le_iff_gamma_ordered_group_construction] at h; simp only [real_part_mk]
  rcases h with h | ⟨h, -⟩
  · exact h.le
  · exact h.le

theorem companion_anti_monotone {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h : a ≤ b) (hl : log_cubed_bound a = log_cubed_bound b) :
    valuation_int_part b ≤ valuation_int_part a := by
  obtain ⟨x, k, rfl⟩ := gamma_surj_mk a ha
  obtain ⟨y, j, rfl⟩ := gamma_surj_mk b hb
  rw [gamma_mk_le_iff_gamma_ordered_group_construction] at h; simp only [real_part_mk, int_part_mk] at hl ⊢
  rcases h with h | ⟨-, h⟩
  · exact absurd hl h.ne
  · omega

theorem gamma_lt_via_norm {a b : Γ} (hb : b ≠ 0) (h : log_cubed_bound a < log_cubed_bound b) : a < b := by
  rcases eq_or_ne a 0 with rfl | ha
  · exact zero_lt_iff.mpr hb
  obtain ⟨x, k, rfl⟩ := gamma_surj_mk a ha
  obtain ⟨y, j, rfl⟩ := gamma_surj_mk b hb
  simp only [real_part_mk] at h
  refine not_le.mp fun h' => ?_
  rw [gamma_mk_le_iff_gamma_ordered_group_construction] at h'
  rcases h' with h' | ⟨h', -⟩ <;> linarith

theorem neg_valuation_below_one {a : Γ} (ha : a ≠ 0) (h : a < 1) (specialized_chart_implication : valuation_int_part a = 0) : log_cubed_bound a < 0 := by
  obtain ⟨x, k, rfl⟩ := gamma_surj_mk a ha
  simp only [real_part_mk]; simp only [int_part_mk] at specialized_chart_implication
  have hk : k = 0 := by omega
  subst hk
  rw [one_eq_mk_zero_zero_gamma_ordered_group_construction] at h
  have h2 : ¬ mk 0 0 ≤ mk x 0 := not_le.mpr h
  rw [gamma_mk_le_iff_gamma_ordered_group_construction] at h2
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · exact hx
  · exact absurd (Or.inr ⟨rfl, le_refl _⟩) h2
  · exact absurd (Or.inl hx) h2

theorem perm_preserves_eighth_power_condition {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : sub_equiv_inductive D u) (σ : Perm (Fin 4)) : sub_equiv_inductive D (u ∘ σ) where
  eq := by rw [← hu.eq]; exact Equiv.sum_comp σ u
  ne i := hu.ne (σ i)
  off i j hij := hu.off (σ i) (σ j) (σ.injective.ne hij)
  coprime_quadruple_derivative_nonzero := by
    obtain ⟨i, j, h⟩ := hu.coprime_quadruple_derivative_nonzero
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem second_derivative_bound {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) : S.base_valuation 2 < 1 ∧ log_cubed_bound (S.base_valuation 2) < 0 := by
  have h2 : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
  have kernel_nonzero_3 : (2 : F) ≠ 0 := by
    rw [h2]; exact (map_ne_zero (algebraMap K F)).mpr two_ne_zero
  have h0 : S.base_valuation 2 < 1 := by exact_mod_cast S.small
  exact ⟨h0, neg_valuation_below_one ((Valuation.ne_zero_iff _).mpr kernel_nonzero_3) h0 (S.valuation_int_zero 2)⟩

theorem derivative_component_bound {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) : S.w d 2 < 1 := by
  apply gamma_lt_via_norm one_ne_zero
  rw [S.size, valuation_one_eq_zero_gamma_ordered_group_construction]; exact (second_derivative_bound S).2

end loc_implies_nondegenerate_sub

theorem loc_implies_nondegenerate_sub : loc_implies_nondeg_fails_gives_sub := by
  intro hL K F _ _ _ _ _ D u hu S q0 q hB hF0 h_exists_f h_last_component_3
  obtain ⟨_, h_axioms_conj, h_intro_26, h_alg_bound, term_zbjrtu, _⟩ := hL
  simp only [main_arithmetic_geometry_results, not_forall, not_lt, exists_prop] at h_last_component_3
  obtain ⟨h_prime_order, E, hE, hRE⟩ := h_last_component_3
  have boolean_component_weight : sub_equiv_inductive D (u ∘ h_prime_order) := loc_implies_nondegenerate_sub.perm_preserves_eighth_power_condition hu h_prime_order
  obtain ⟨h0, linear_le_tower⟩ := loc_implies_nondegenerate_sub.second_derivative_bound S
  have cover_by_balls := h_axioms_conj K F D u hu S.base_valuation S.δ0 q0 h0 S.alpha_idempotent_on_projection hF0
  have norm_times_unit := ((h_alg_bound K F D (u ∘ h_prime_order) boolean_component_weight S.base_valuation S.δ0 q0 h0 S.alpha_idempotent_on_projection hF0).2 E hE).1
  have mul_inv_cancel_3 : total_rank_sum D S.base_valuation S.δ0 (u ∘ h_prime_order) = total_rank_sum D S.base_valuation S.δ0 u := cover_by_balls.2.1 h_prime_order
  have q_exists : valuation_lt_r S.base_valuation (u ∘ h_prime_order) E = total_rank_sum D S.base_valuation S.δ0 u := le_antisymm (mul_inv_cancel_3 ▸ norm_times_unit) hRE
  have r_nonneg : total_rank_sum D S.base_valuation S.δ0 u ≠ 0 := cover_by_balls.1
  have hy0 : S.base_valuation ((∏ i, (u ∘ h_prime_order) i) ^ 2 * E ^ 7 / (u ∘ h_prime_order) 0) ^ 7 = total_rank_sum D S.base_valuation S.δ0 u := q_exists
  have hy : (∏ i, (u ∘ h_prime_order) i) ^ 2 * E ^ 7 / (u ∘ h_prime_order) 0 ≠ 0 := by
    intro h; rw [h, map_zero, zero_pow (by norm_num)] at hy0; exact r_nonneg hy0.symm
  have h_e_eq_zero : E ≠ 0 := by rintro rfl; simp at hy
  unfold Sub
  refine ⟨fun d => valuation_int_part (S.w d (((∏ i, (u ∘ h_prime_order) i) ^ 2 * E ^ 7 / (u ∘ h_prime_order) 0) ^ 7)),
    S.fin _, fun d => ?_, (S.sum _).le⟩
  unfold ratio_mod_p
  have hd := loc_implies_nondegenerate_sub.derivative_component_bound S d
  have hSd := h_axioms_conj K F D u hu (S.w d) (S.δ d) (q d) hd (S.ap d) (h_exists_f d)
  obtain ⟨σ', E', hσ', h_k_exists⟩ :=
    (h_alg_bound K F D (u ∘ h_prime_order) boolean_component_weight (S.w d) (S.δ d) (q d) hd (S.ap d) (h_exists_f d)).1 0
  have hN' := ((h_alg_bound K F D ((u ∘ h_prime_order) ∘ σ') (loc_implies_nondegenerate_sub.perm_preserves_eighth_power_condition boolean_component_weight σ') (S.w d) (S.δ d)
    (q d) hd (S.ap d) (h_exists_f d)).2 E' h_k_exists).1
  have h_has_fderiv_2 : total_rank_sum D (S.w d) (S.δ d) ((u ∘ h_prime_order) ∘ σ') = total_rank_sum D (S.w d) (S.δ d) u := by
    have := hSd.2.1 (h_prime_order * σ')
    rwa [Equiv.Perm.coe_mul, ← Function.comp_assoc] at this
  have g_analytic_at := term_zbjrtu K F D (u ∘ h_prime_order) boolean_component_weight S q0 q hB hF0 h_exists_f d σ' E E' hσ' hE h_k_exists
  rw [mul_inv_cancel_3, ← q_exists] at g_analytic_at
  simp only [valuation_lt_r, mul_div_right_comm _ (_ ^ 7), map_mul, map_pow] at g_analytic_at
  have pow_in_set : S.w d E' = S.w d E := by
    rcases eq_or_ne (E - E') 0 with h | h
    · rw [sub_eq_zero.mp h]
    have hc : S.base_valuation ((∏ i, (u ∘ h_prime_order) i) ^ 2 / (u ∘ h_prime_order) 0) ≠ 0 := by
      rw [Valuation.ne_zero_iff]
      exact div_ne_zero (pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun i _ => boolean_component_weight.ne i))
        (boolean_component_weight.ne 0)
    set c := S.base_valuation ((∏ i, (u ∘ h_prime_order) i) ^ 2 / (u ∘ h_prime_order) 0) with h_c_def
    have ha : S.base_valuation E ≠ 0 := (Valuation.ne_zero_iff _).mpr h_e_eq_zero
    have hb : S.base_valuation (E - E') ≠ 0 := (Valuation.ne_zero_iff _).mpr h
    have ht : S.base_valuation 2 ≠ 0 := fun h2 => by rw [h2] at linear_le_tower; simp [log_cubed_bound] at linear_le_tower
    have key := loc_implies_nondegenerate_sub.valuation_monotone_gamma_ordered_group_construction (pow_ne_zero _ (mul_ne_zero hc (pow_ne_zero _ hb)))
      (mul_ne_zero (pow_ne_zero _ ht) (pow_ne_zero _ (mul_ne_zero hc (pow_ne_zero _ ha)))) g_analytic_at
    rw [loc_implies_nondegenerate_sub.valuation_pow_gamma_ordered_group_construction (mul_ne_zero hc (pow_ne_zero _ hb)),
      loc_implies_nondegenerate_sub.first_component_multiplicative hc (pow_ne_zero _ hb), loc_implies_nondegenerate_sub.valuation_pow_gamma_ordered_group_construction hb,
      loc_implies_nondegenerate_sub.first_component_multiplicative (pow_ne_zero _ ht) (pow_ne_zero _ (mul_ne_zero hc (pow_ne_zero _ ha))),
      loc_implies_nondegenerate_sub.valuation_pow_gamma_ordered_group_construction ht, loc_implies_nondegenerate_sub.valuation_pow_gamma_ordered_group_construction (mul_ne_zero hc (pow_ne_zero _ ha)),
      loc_implies_nondegenerate_sub.first_component_multiplicative hc (pow_ne_zero _ ha), loc_implies_nondegenerate_sub.valuation_pow_gamma_ordered_group_construction ha] at key
    push_cast at key
    have hlt : S.w d (E' - E) < S.w d E := by
      apply loc_implies_nondegenerate_sub.gamma_lt_via_norm ((Valuation.ne_zero_iff _).mpr h_e_eq_zero)
      rw [S.size, S.size, Valuation.map_sub_swap]; linarith
    have bound_add_diophantine_approximation_bounds_7 := Valuation.map_add_eq_of_lt_left (S.w d) hlt
    have he : E + (E' - E) = E' := by ring
    rwa [he] at bound_add_diophantine_approximation_bounds_7
  have hp : ∏ i, ((u ∘ h_prime_order) ∘ σ') i = ∏ i, (u ∘ h_prime_order) i := Equiv.prod_comp σ' (u ∘ h_prime_order)
  have k_nonneg : ((u ∘ h_prime_order) ∘ σ') 0 = (u ∘ h_prime_order) 0 := by simp [hσ']
  have h_directed : S.w d ((∏ i, (u ∘ h_prime_order) i) ^ 2 * E ^ 7 / (u ∘ h_prime_order) 0) =
      S.w d ((∏ i, ((u ∘ h_prime_order) ∘ σ') i) ^ 2 * E' ^ 7 / ((u ∘ h_prime_order) ∘ σ') 0) := by
    rw [hp, k_nonneg]; simp only [map_mul, map_div₀, map_pow, pow_in_set]
  have hle : S.w d (((∏ i, (u ∘ h_prime_order) i) ^ 2 * E ^ 7 / (u ∘ h_prime_order) 0) ^ 7) ≤
      total_rank_sum D (S.w d) (S.δ d) u := by
    rw [map_pow, h_directed, ← h_has_fderiv_2]; exact hN'
  have hlg : log_cubed_bound (S.w d (((∏ i, (u ∘ h_prime_order) i) ^ 2 * E ^ 7 / (u ∘ h_prime_order) 0) ^ 7)) =
      log_cubed_bound (total_rank_sum D (S.w d) (S.δ d) u) := by
    rw [S.size, map_pow, hy0]; exact (h_intro_26 K F D u hu S q0 q hB hF0 h_exists_f d).symm
  exact loc_implies_nondegenerate_sub.companion_anti_monotone ((Valuation.ne_zero_iff _).mpr (pow_ne_zero _ hy)) hSd.1 hle hlg

end bounded_height_framework.valuation_dichotomy_main
