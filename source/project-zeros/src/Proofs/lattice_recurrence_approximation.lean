module
public import Proofs.modular_data_recursive_lift
public import Proofs.crt_zmod_equivalence
public import Proofs.digit_expansion_recursive

@[expose] public section

open scoped BigOperators
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds

namespace modular_data_structure
variable (L : modular_data_structure)

theorem small_next_bound {c : ℤ} (hc : c = 0 ∨ c = 1) {k : ℕ} (hk : k < L.n) (ω : product_finite_type) :
    |(((L.q₀ : ℤ) * L.small (L.scaled_R_element c) (k + 1) ω : ℤ) : ℝ)| ≤ (L.modulus_exponent_shifted k : ℝ) / L.u := by
  have hu : (0 : ℝ) < L.u := by simp only [u]; exact_mod_cast pow_pos L.q₀.2.pos _
  obtain ⟨B, hB, h_choose_4⟩ : ∃ B : ℕ, (L.q₀ : ℕ) * B * L.u ≤ L.modulus_exponent_shifted k ∧
      0 ≤ L.small (L.scaled_R_element c) (k + 1) ω ∧ L.small (L.scaled_R_element c) (k + 1) ω < B := by
    rcases Nat.lt_or_ge (k + 1) L.n with h | h
    · refine ⟨L.modulus_exponent_shifted (k + 1), ?_, L.small_range_bound _ h ω⟩
      simp only [modulus_exponent_shifted, u]
      obtain ⟨t, height_eq_one_when_in_ring, height_of_pair_u_one⟩ : ∃ t, L.n - (k + 1) - 1 = t ∧ L.n - k - 1 = t + 1 := ⟨_, rfl, by omega⟩
      rw [height_eq_one_when_in_ring, height_of_pair_u_one]
      calc (L.q₀ : ℕ) * (L.q₀ : ℕ) ^ (L.b + 2 * L.b * t + L.b₀) * (L.q₀ : ℕ) ^ L.b =
            (L.q₀ : ℕ) ^ (1 + (L.b + 2 * L.b * t + L.b₀) + L.b) := by ring
        _ ≤ (L.q₀ : ℕ) ^ (L.b + 2 * L.b * (t + 1) + L.b₀) :=
          Nat.pow_le_pow_right L.q₀.2.pos (by have := L.b_at_least_one; nlinarith)
    · have main_result_q_submodule_and_formal_series : k + 1 = L.n := by omega
      refine ⟨(L.q₀ : ℕ) ^ L.b₁, ?_,    ?_⟩
      · simp only [modulus_exponent_shifted, u]
        have h0 : L.n - k - 1 = 0 :=    by omega
        rw [h0]
        calc (L.q₀ : ℕ) * (L.q₀ : ℕ)    ^ L.b₁ * (L.q₀ : ℕ) ^ L.b = (L.q₀ : ℕ) ^ (1 + L.b₁ + L.b) := by ring
          _ ≤ (L.q₀ : ℕ) ^ (L.b + 2     * L.b * 0 + L.b₀) :=
            Nat.pow_le_pow_right L.q₀.2.pos (by have := L.sieve_width_bound; have := L.b_at_least_one; nlinarith)
      · rw [main_result_q_submodule_and_formal_series, L.small_at_n_equals_top]
        exact_mod_cast L.carry_digit_range_bound hc     ω
  obtain ⟨hy0, h_y_in_b⟩ := h_choose_4
  have hB' : ((L.q₀ : ℕ) : ℝ) * B ≤ (L.modulus_exponent_shifted k : ℝ) / L.u := by
    rw [le_div_iff₀ hu]; exact_mod_cast hB
  have hnn : (0 : ℝ) ≤ (((L.q₀ : ℤ) * L.small (L.scaled_R_element c) (k + 1) ω : ℤ) : ℝ) := by
    exact_mod_cast mul_nonneg (by positivity) hy0
  rw [abs_of_nonneg hnn]
  calc (((L.q₀ : ℤ) * L.small (L.scaled_R_element c) (k + 1) ω : ℤ) : ℝ) =
        ((L.q₀ : ℕ) : ℝ) * (L.small (L.scaled_R_element c) (k + 1) ω : ℝ) := by push_cast; ring
    _ ≤ ((L.q₀ : ℕ) : ℝ) * B := by gcongr; exact_mod_cast h_y_in_b.le
    _ ≤ _ := hB'

theorem m_k_is_valid_approx : ∀ d k, L.n - k = d → k ≤ L.n → uniform_random_variable (slice_by_fixed_q (L.M k) (L.lambda_at_least_100 k)) := by
  intro d
  induction d with
  | zero =>
    intro k hd hk
    have hk' : k = L.n := by omega
    subst hk'
    have hM : (L.q₀ : ℕ) ^ L.b₀ = L.M L.n := by simp [M]
    have h := independent_family_measure.indep_equiv_map L.z_is_measurable (ZMod.ringEquivCongr hM).toEquiv
    convert h using 1
    funext ω
    rw [L.digit_at_top_equals_last]
    apply ZMod.val_injective
    simp only [slice_by_fixed_q, lift_vec_to_O, Int.cast_natCast, RingEquiv.coe_toEquiv, ZMod.ringEquivCongr_val]
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt]
    · exact (ZMod.ringEquivCongr_val hM (L.Z ω)).symm
    · rw [← hM]; exact ZMod.val_lt _
  | succ d ih =>
    intro k hd hk
    have main_result_q_submodule_and_formal_series : k < L.n := by omega
    have hY := ih (k + 1) (by omega) (by omega)
    have hMk := L.M_recursive_step main_result_q_submodule_and_formal_series
    have h_approx_cond_14 := Indep.rel_update hY (L.X_k_indep_of_M_trunc main_result_q_submodule_and_formal_series).symm
      (fun x => Equiv.addRight (((x.val / L.s : ℕ) : ZMod (L.M (k + 1)))))
    have hA : uniform_random_variable (fun ω => (((L.X k ω).val : ℕ) : ZMod L.s)) := by
      have h := uniform_random_variable.comp (L.X_k_measurable main_result_q_submodule_and_formal_series) (f := ⇑(ZMod.castHom (L.s_divides_digit_representation k) (ZMod L.s)).toAddMonoidHom)
        (surjective_add_hom_is_measurable _ (ZMod.ringHom_surjective (ZMod.castHom (L.s_divides_digit_representation k) (ZMod L.s))))
      convert h using 1
      funext ω
      exact (ZMod.cast_eq_val (L.X k ω)).symm
    have h_at_a_eq_y := h_approx_cond_14.2.symm.mono
      (independent_family_measure.loc_composed_measurable (L.X k) fun x => ((x.val : ℕ) : ZMod L.s)) (independent_family_measure.indep_self _)
    have hP := indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨hA, h_approx_cond_14.1, h_at_a_eq_y⟩
    have hR := independent_family_measure.indep_equiv_map (independent_family_measure.indep_equiv_map hP (crt_equiv_crt_zmod_equivalence L.s (L.M (k + 1))))
      (ZMod.ringEquivCongr hMk).symm.toEquiv
    convert hR using 1
    funext ω
    apply (ZMod.ringEquivCongr hMk).injective
    simp only [RingEquiv.coe_toEquiv, RingEquiv.apply_symm_apply, crt_equiv_apply]
    obtain ⟨B, hB⟩ : ∃ B : ℕ, L.lambda_at_least_100 (k + 1) ω = B :=
      ⟨_, (Int.toNat_of_nonneg (L.digit_bounds (by omega) ω).1).symm⟩
    have e1 : ((L.lambda_at_least_100 k ω : ℤ) : ZMod (L.M k)) =
        ((((L.X k ω).val + L.s * B : ℕ) : ℤ) : ZMod (L.M k)) := by
      rw [L.digit_recursive_formula_digit_representation main_result_q_submodule_and_formal_series ω, hB]
      simp [lift_vec_to_O, ZMod.natCast_zmod_val]
    have hAv : ((((L.X k ω).val : ℕ) : ZMod L.s)).val = (L.X k ω).val % L.s := ZMod.val_natCast L.s _
    have h_aeval_eq_y : (Equiv.addRight (((L.X k ω).val / L.s : ℕ) : ZMod (L.M (k + 1)))
        (slice_by_fixed_q (L.M (k + 1)) (L.lambda_at_least_100 (k + 1)) ω)).val = (B + (L.X k ω).val / L.s) % L.M (k + 1) := by
      simp only [Equiv.coe_addRight, slice_by_fixed_q, hB, Int.cast_natCast, ← Nat.cast_add, ZMod.val_natCast]
    rw [hAv, h_aeval_eq_y]
    erw [RingEquiv.apply_symm_apply]
    simp only [slice_by_fixed_q]
    rw [e1, map_intCast, Int.cast_natCast, zmod_crt_reduction]

theorem m_k_valid_for_k_le_n {k : ℕ} (hk : k ≤ L.n) : uniform_random_variable (slice_by_fixed_q (L.M k) (L.lambda_at_least_100 k)) := by
  exact L.m_k_is_valid_approx _ k rfl hk

theorem proj_k {k : ℕ} (hk : k ≤ L.n) : lift_vec_to_O (slice_by_fixed_q (L.M k) (L.lambda_at_least_100 k)) = L.lambda_at_least_100 k := by
  funext ω
  obtain ⟨h0, h1⟩ := L.digit_bounds hk ω
  simp only [lift_vec_to_O, slice_by_fixed_q]
  rw [ZMod.val_intCast, Int.emod_eq_of_lt h0 (by exact_mod_cast h1)]

theorem k_is_admissible {k : ℕ} (hk : k ≤ L.n) :
    measurable_wrt (L.lambda_at_least_100 k) (fun ω => ((fun j : {j : Fin L.n // k ≤ (j : ℕ)} => L.X j ω), L.Z ω)) := by
  exact L.measurable_truncated_sigma_algebra hk

theorem recurrence_measure_small {k : ℕ} (hk : k < L.n) :
    probability_x (fun ω => L.lambda_at_least_100 k ω ≠ lift_vec_to_O (L.X k) ω + (L.s : ℤ) * L.lambda_at_least_100 (k + 1) ω) ≤ 1 / (L.u : ℝ) := by
  obtain hY := L.m_k_valid_for_k_le_n (k := k + 1) (by omega)
  have hV : Indep (slice_by_fixed_q (L.M (k + 1)) (L.lambda_at_least_100 (k + 1))) (fun ω => (((L.X k ω).val / L.s : ℕ) : ℤ)) :=
    (L.X_k_indep_of_M_trunc hk).symm.mono (independent_family_measure.indep_self _)
      (independent_family_measure.loc_composed_measurable (L.X k) fun x => ((x.val / L.s : ℕ) : ℤ))
  have hu : (0 : ℝ) < L.u := by simp only [u]; exact_mod_cast pow_pos L.q₀.2.pos _
  have omega1_relation : (0 : ℝ) < (L.M (k + 1) : ℕ) := by simp only [M]; exact_mod_cast pow_pos L.q₀.2.pos _
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : ∀ ω, |((((L.X k ω).val / L.s : ℕ) : ℤ) : ℝ)| ≤ (L.M (k + 1) : ℝ) / L.u := by
    intro ω
    rw [Int.cast_natCast, abs_of_nonneg (by positivity), le_div_iff₀ hu]
    have hx : (L.X k ω).val < L.u * L.M (k + 1) := by rw [← L.equals_u_times_M_digit_representation k]; exact ZMod.val_lt (L.X k ω)
    have hs : L.s = L.u * L.u := by simp only [s, u]; ring
    have hu' : 0 < L.u := by simp only [u]; exact pow_pos L.q₀.2.pos _
    have : (L.X k ω).val / L.s * L.u ≤ L.M (k + 1) := by
      have h1 : (L.X k ω).val / L.s < L.M (k + 1) / L.u + 1 := by
        rw [Nat.div_lt_iff_lt_mul (by rw [hs]; positivity)]
        calc (L.X k ω).val < L.u * L.M (k + 1) := hx
          _ ≤ (L.M (k + 1) / L.u + 1) * L.s := by
            rw [hs]
            have := Nat.lt_div_mul_add (a := L.M (k + 1)) hu'
            nlinarith
      have hdvd : L.u ∣ L.M (k + 1) := by
        simp only [u, M]
        exact Nat.pow_dvd_pow _ (le_trans (le_trans (Nat.le_add_left _ _) L.sieve_width_bound) (Nat.le_add_left _ _))
      have h2 : (L.X k ω).val / L.s ≤ L.M (k + 1) / L.u := by omega
      calc (L.X k ω).val / L.s * L.u ≤ L.M (k + 1) / L.u * L.u := Nat.mul_le_mul_right _ h2
        _ = L.M (k + 1) := Nat.div_mul_cancel hdvd
    exact_mod_cast this
  have h := exceptional_set_degree_bound hY hV homogeneous_poly_eval_bound_galois_valuation_analytic_structure
  rw [show ((L.M (k + 1) : ℝ) / L.u) / ((L.M (k + 1) : ℕ) : ℝ) = 1 / L.u by rw [div_right_comm, div_self omega1_relation.ne']] at h
  refine (independent_family_measure.probability_congr fun ω => ?_).trans_le h
  obtain ⟨B, hB⟩ : ∃ B : ℕ, L.lambda_at_least_100 (k + 1) ω = B :=
    ⟨_, (Int.toNat_of_nonneg (L.digit_bounds (by omega) ω).1).symm⟩
  have h_lt_two_pow : B < L.M (k + 1) := by have := (L.digit_bounds (k := k + 1) (by omega) ω).2; omega
  have hs0 : 0 < L.s := by simp only [s]; exact pow_pos L.q₀.2.pos _
  have hM1 : 0 < L.M (k + 1) := by simp only [M]; exact pow_pos L.q₀.2.pos _
  have e1 : L.lambda_at_least_100 k ω = ((((L.X k ω).val + L.s * B) % L.M k : ℕ) : ℤ) := by
    rw [L.digit_recursive_formula_digit_representation hk ω, hB]
    have : lift_vec_to_O (L.X k) ω + (L.s : ℤ) * (B : ℤ) = (((L.X k ω).val + L.s * B : ℕ) : ℤ) := by
      simp only [lift_vec_to_O]; push_cast; ring
    rw [this, Int.cast_natCast, ZMod.val_natCast]
  have e2 : lift_vec_to_O (shift_label (slice_by_fixed_q (L.M (k + 1)) (L.lambda_at_least_100 (k + 1))) fun ω => (((L.X k ω).val / L.s : ℕ) : ℤ)) ω =
      (((B + (L.X k ω).val / L.s) % L.M (k + 1) : ℕ) : ℤ) := by
    simp only [lift_vec_to_O, shift_label, slice_by_fixed_q, hB, Int.cast_natCast]
    rw [← Nat.cast_add, ZMod.val_natCast]
  have eval_rename_sum_inr_eq_aeval_map : lift_vec_to_O (slice_by_fixed_q (L.M (k + 1)) (L.lambda_at_least_100 (k + 1))) ω = B := by
    rw [L.proj_k (by omega)]; exact hB
  have hl : L.lambda_at_least_100 k ω ≠ lift_vec_to_O (L.X k) ω + (L.s : ℤ) * L.lambda_at_least_100 (k + 1) ω ↔
      L.M k ≤ (L.X k ω).val + L.s * B := by
    rw [e1, hB]
    have h' : lift_vec_to_O (L.X k) ω + (L.s : ℤ) * (B : ℤ) = (((L.X k ω).val + L.s * B : ℕ) : ℤ) := by
      simp only [lift_vec_to_O]; push_cast; ring
    rw [h', ne_eq, Nat.cast_inj, ← ne_eq]
    exact mod_neq_iff_ge _ _ (by rw [L.M_recursive_step hk]; exact Nat.mul_pos hs0 hM1)
  have hr : lift_vec_to_O (shift_label (slice_by_fixed_q (L.M (k + 1)) (L.lambda_at_least_100 (k + 1))) fun ω => (((L.X k ω).val / L.s : ℕ) : ℤ)) ω ≠
      lift_vec_to_O (slice_by_fixed_q (L.M (k + 1)) (L.lambda_at_least_100 (k + 1))) ω + (((L.X k ω).val / L.s : ℕ) : ℤ) ↔
      L.M (k + 1) ≤ B + (L.X k ω).val / L.s := by
    rw [e2, eval_rename_sum_inr_eq_aeval_map]
    have h' : (B : ℤ) + (((L.X k ω).val / L.s : ℕ) : ℤ) = ((B + (L.X k ω).val / L.s : ℕ) : ℤ) := by
      push_cast; ring
    rw [h', ne_eq, Nat.cast_inj, ← ne_eq]
    exact mod_neq_iff_ge _ _ hM1
  refine hl.trans (Iff.trans ?_ hr.symm)
  rw [L.M_recursive_step hk]
  exact mul_le_add_iff_div_le _ _ _ _ hs0

theorem small_term_valid_approx {c : ℤ} (hc : c = 0 ∨ c = 1) {k : ℕ} (hk : k < L.n) :
    uniform_random_variable (slice_by_fixed_q (L.modulus_exponent_shifted k) (L.small (L.scaled_R_element c) k)) := by
  have h := (Indep.rel_update (L.X_k_measurable hk) (L.X_k_indep_of_small_k_plus_1 c hk)
    fun y : ℤ => Equiv.addRight ((((L.q₀ : ℤ) * y : ℤ)) : ZMod (L.modulus_exponent_shifted k))).1
  convert h using 1
  funext ω
  simp only [slice_by_fixed_q, Equiv.coe_addRight]
  rw [L.small_recursive_formula_digit_representation _ hk ω]
  simp [lift_vec_to_O, ZMod.natCast_zmod_val]

theorem proj_small_term {c : ℤ} (hc : c = 0 ∨ c = 1) {k : ℕ} (hk : k < L.n) :
    lift_vec_to_O (slice_by_fixed_q (L.modulus_exponent_shifted k) (L.small (L.scaled_R_element c) k)) = L.small (L.scaled_R_element c) k := by
  funext ω
  obtain ⟨h0, h1⟩ := L.small_range_bound (L.scaled_R_element c) hk ω
  simp only [lift_vec_to_O, slice_by_fixed_q]
  rw [ZMod.val_intCast, Int.emod_eq_of_lt h0 (by exact_mod_cast h1)]

theorem small_is_measurable (c : ℤ) {k : ℕ} (hk : k ≤ L.n) :
    measurable_wrt (L.small (L.scaled_R_element c) k) (fun ω => ((fun j : {j : Fin L.n // k ≤ (j : ℕ)} => L.X j ω), L.R ω)) := by
  exact L.measurable_small_shifted_sigma_algebra c hk

theorem small_element_error_bound {c : ℤ} (hc : c = 0 ∨ c = 1) {k : ℕ} (hk : k < L.n) :
    probability_x (fun ω => L.small (L.scaled_R_element c) k ω ≠ lift_vec_to_O (L.X k) ω + (L.q₀ : ℤ) * L.small (L.scaled_R_element c) (k + 1) ω) ≤
      1 / (L.u : ℝ) := by
  have hind := (L.X_k_indep_of_small_k_plus_1 c hk).mono (independent_family_measure.indep_self _)
    (independent_family_measure.loc_composed_measurable (L.small (L.scaled_R_element c) (k + 1)) fun y : ℤ => (L.q₀ : ℤ) * y)
  have h := exceptional_set_degree_bound (L.X_k_measurable hk) hind (L.small_next_bound hc hk)
  have hN : ((L.modulus_exponent_shifted k : ℝ) / L.u) / (L.modulus_exponent_shifted k : ℕ) = 1 / L.u := by
    have : (0 : ℝ) < (L.modulus_exponent_shifted k : ℕ) := by simp only [modulus_exponent_shifted]; exact_mod_cast pow_pos L.q₀.2.pos _
    field_simp
  rw [hN] at h
  have e : ∀ ω, L.small (L.scaled_R_element c) k ω =
      lift_vec_to_O (shift_label (L.X k) fun ω => (L.q₀ : ℤ) * L.small (L.scaled_R_element c) (k + 1) ω) ω := by
    intro ω
    rw [L.small_recursive_formula_digit_representation _ hk ω]
    simp [lift_vec_to_O, shift_label, ZMod.natCast_zmod_val]
  simp only [e]
  exact h

end modular_data_structure
end additive_combinatorics_sieve
