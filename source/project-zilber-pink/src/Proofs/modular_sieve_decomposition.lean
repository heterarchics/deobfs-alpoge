module
public import Proofs.sieve_truncated_sequence
public import Proofs.conditional_replacement

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure additive_combinatorics_sieve.uniform_zmod_outer_measure

theorem modular_decomposition_existence_additive_combinatorics_sieve_2 {q b k q₀ q' : ℕ} [NeZero q] [NeZero q₀] [NeZero q'] (hb : 2 ≤ b) (hbq : b ^ 4 ≤ q)
    (hq₀ : q₀ = Nat.sqrt q * b) (hq' : q' = q / Nat.sqrt q) {L : saturation_set → ZMod q} (hL : proper_analytic_action_data L) :
    ∃ (X : saturation_set → ZMod q₀) (Y : saturation_set → ZMod q'), proper_analytic_action_data (pair_height_add X Y) ∧
      ∀ (m : ℕ) [NeZero m], m ≤ b → ∃ E E₀ : saturation_set → ZMod m,
        proper_analytic_action_data (pair_height_add E E₀) ∧ Indep E₀ (pair_height_add (inv_apply_2 L) E) ∧
        probability_x (fun ω => E ω ≠ real_span_lie m (inv_apply_2 L) ω) ≤ (m : ℝ) / q ∧
        probability_x (fun ω => E₀ ω ≠ real_span_lie m (inv_apply_2 Y) ω) ≤ 3 * (m : ℝ) / b ∧
        ∀ v : ℕ, v ≤ k → probability_x (fun ω => E ω - ((Nat.sqrt q + v : ℕ) : ZMod m) * E₀ ω ≠
          real_span_lie m (inv_apply_2 (coprimality_of_Z_up X fun ω' => -(v : ℤ) * inv_apply_2 Y ω')) ω) ≤ (6 * (m : ℝ) + 2 * k) / b := by
  classical
  set Q := Nat.sqrt q with q_zero_eq
  have h_vanishing_lift : b ^ 2 * b ^ 2 ≤ q := by
    calc b ^ 2 * b ^ 2 = b ^ 4 := by ring
      _ ≤ q := hbq
  have h_b_sq_le_q : b ^ 2 ≤ Q := Nat.le_sqrt.2 h_vanishing_lift
  have h_place_height : b ≤ b ^ 2 := by nlinarith
  have h_b_ne_zero_2 : b ≤ Q := le_trans h_place_height h_b_sq_le_q
  have h_transpose_mul_inv : Q * Q ≤ q := Nat.sqrt_le q
  have q_ge_four : 4 ≤ Q := by nlinarith
  have h_cov_2 : Q ≤ q' := by rw [hq']; exact (Nat.le_div_iff_mul_le (by omega)).2 h_transpose_mul_inv
  have pi_eq_q : Q * q' ≤ q := by rw [hq']; exact Nat.mul_div_le q Q
  have h_q_bound_2 : q' ≤ 2 * Q := by
    rw [hq']
    apply Nat.div_le_of_le_mul
    have := Nat.lt_succ_sqrt q
    rw [← q_zero_eq, Nat.succ_eq_add_one] at this
    nlinarith
  haveI : NeZero b := ⟨by omega⟩
  haveI : NeZero Q := ⟨by omega⟩
  obtain ⟨I, hI⟩ := hL.1
  obtain ⟨C, galois_invariance_of_dense_set, h_bound_53, h_unit_cofactor, h_disjoint_surj_4⟩ := setup_instance_with_nezero_nat (ZMod b) I
  have h_finrank_bound_5 := is_implies_depends_on_independent_family_measure_3 h_disjoint_surj_4
  obtain ⟨solve_linear_system, galois_sum_bound, moller_column_decomposition, h_surj_4, h_disjoint_surjective⟩ := setup_instance_with_nezero_nat (ZMod Q × ZMod q') (I ∪ galois_invariance_of_dense_set)
  have implies_depends := is_implies_depends_on_independent_family_measure_3 h_disjoint_surjective
  have h_mul_le_mul_18 := Finset.disjoint_union_left.1 moller_column_decomposition
  let zmod_pair_map : ℕ → ZMod Q × ZMod q' := fun v => (((v % Q : ℕ) : ZMod Q), ((v / Q : ℕ) : ZMod q'))
  have h_unique_rep : ∀ c, ∃ v, v < Q * q' ∧ zmod_pair_map v = c ∧ ∀ v', v' < Q * q' → zmod_pair_map v' = c → v' = v := by
    rintro ⟨a, sign_form⟩
    have ha := ZMod.val_lt a
    have hbb' := ZMod.val_lt sign_form
    refine ⟨a.val + Q * sign_form.val, by nlinarith [Nat.mul_le_mul_left Q hbb'], ?_, ?_⟩
    · simp only [zmod_pair_map, Prod.mk.injEq]
      constructor
      · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha, ZMod.natCast_zmod_val]
      · rw [Nat.add_mul_div_left _ _ (by omega : 0 < Q), Nat.div_eq_of_lt ha, zero_add, ZMod.natCast_zmod_val]
    · intro v' hv' e
      simp only [zmod_pair_map, Prod.mk.injEq] at e
      have e1 : v' % Q = a.val := by rw [← e.1, ZMod.val_cast_of_lt (Nat.mod_lt _ (by omega))]
      have e2 : v' / Q = sign_form.val := by rw [← e.2, ZMod.val_cast_of_lt (Nat.div_lt_of_lt_mul hv')]
      rw [← e1, ← e2, Nat.mod_add_div]
  let AB := conditional_replacement (Q * q') 1 zmod_pair_map L solve_linear_system
  have h_proper_analytic_24 : proper_analytic_action_data AB := conditional_replacement_independent (u := 1) (by simp [ZMod.card]) (by simpa using pi_eq_q) h_unique_rep hL h_surj_4
    (indep_of_disjoint_index_sets hI implies_depends h_mul_le_mul_18.1)
  have h_entropy_subadditive : DependsOn AB ((I ∪ galois_sum_bound : Finset pair_index_type_entropy_decomposition_determinant) : Set pair_index_type_entropy_decomposition_determinant) := conditional_replacement_depends_on _ _ _ hI implies_depends
  let A : saturation_set → ZMod Q := fun ω => (AB ω).1
  let B : saturation_set → ZMod q' := fun ω => (AB ω).2
  have h_val_decomposition : ∀ ω, (L ω).val < Q * q' → (L ω).val = (A ω).val + Q * (B ω).val := by
    intro ω h
    have h' : (L ω).val < Q * q' * 1 := by simpa using h
    simp only [A, B, AB, conditional_replacement_small_case h', Nat.mod_eq_of_lt h, zmod_pair_map]
    rw [ZMod.val_cast_of_lt (Nat.mod_lt _ (by omega)), ZMod.val_cast_of_lt (Nat.div_lt_of_lt_mul h)]
    exact (Nat.mod_add_div _ _).symm
  let X : saturation_set → ZMod q₀ := fun ω => (((A ω).val + Q * (C ω).val : ℕ) : ZMod q₀)
  let Y : saturation_set → ZMod q' := fun ω => B ω - (((C ω).val : ℕ) : ZMod q')
  have h_support_finite_5 : proper_analytic_action_data (pair_height_add AB C) := indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨h_proper_analytic_24, h_unit_cofactor, indep_of_disjoint_index_sets h_entropy_subadditive h_finrank_bound_5 (by
    rw [Finset.disjoint_union_left]; exact ⟨h_bound_53, h_mul_le_mul_18.2.symm⟩)⟩
  have hlt : ∀ (a : ZMod Q) (c : ZMod b), a.val + Q * c.val < q₀ := by
    intro a c
    rw [hq₀]
    have h1 := ZMod.val_lt a
    have h2 := ZMod.val_lt c
    nlinarith [Nat.mul_le_mul_left Q h2]
  let G : (ZMod Q × ZMod q') × ZMod b → ZMod q₀ × ZMod q' := fun x =>
    (((x.1.1.val + Q * x.2.val : ℕ) : ZMod q₀), x.1.2 - ((x.2.val : ℕ) : ZMod q'))
  have hG : Function.Injective G := by
    rintro ⟨⟨a, sign_form⟩, c⟩ ⟨⟨a', anticommutator_eq_scalar⟩, c'⟩ h
    simp only [G, Prod.mk.injEq] at h
    have e := congrArg ZMod.val h.1
    rw [ZMod.val_cast_of_lt (hlt a c), ZMod.val_cast_of_lt (hlt a' c')] at e
    have h_log_height_nonneg_2 : 0 < Q := by omega
    have idempotent_commutes_with_a : a.val = a'.val := by
      have := congrArg (· % Q) e
      simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt a),
        Nat.mod_eq_of_lt (ZMod.val_lt a')] using this
    have e_map_i_idempotent : c.val = c'.val := by
      have := congrArg (· / Q) e
      simpa [Nat.add_mul_div_left _ _ h_log_height_nonneg_2, Nat.div_eq_of_lt (ZMod.val_lt a),
        Nat.div_eq_of_lt (ZMod.val_lt a')] using this
    have ha : a = a' := ZMod.val_injective _ idempotent_commutes_with_a
    have hc : c = c' := ZMod.val_injective _ e_map_i_idempotent
    subst ha hc
    have hb' : sign_form = anticommutator_eq_scalar := by simpa using h.2
    rw [hb']
  have hcard : Fintype.card ((ZMod Q × ZMod q') × ZMod b) = Fintype.card (ZMod q₀ × ZMod q') := by
    simp only [Fintype.card_prod, ZMod.card, hq₀]
    ring
  let gb_result := Equiv.ofBijective G ((Fintype.bijective_iff_injective_and_card G).2 ⟨hG, hcard⟩)
  refine ⟨X, Y, equiv_preserves_valid_config h_support_finite_5 gb_result, ?_⟩
  intro m _ hmb
  have hm0 : 0 < m := NeZero.pos m
  obtain ⟨FullRankSubmoduleExpression, kernel_component, d_le_e, disjoint_surjective_component, h_disjoint_surj⟩ := setup_instance_with_nezero_nat (ZMod m) (I ∪ galois_invariance_of_dense_set ∪ galois_sum_bound)
  have h_depends_on_independent := is_implies_depends_on_independent_family_measure_3 h_disjoint_surj
  obtain ⟨FC, JD, h_finrank_pos, h_disjoint_surj_2, disjoint_surjective⟩ := setup_instance_with_nezero_nat (ZMod m) (I ∪ galois_invariance_of_dense_set ∪ galois_sum_bound ∪ kernel_component)
  have h_indep_family := is_implies_depends_on_independent_family_measure_3 disjoint_surjective
  let zmod_cast : ℕ → ZMod m := fun v => (v : ZMod m)
  have h_property_7 : ∀ c : ZMod m, ∃ v, v < m ∧ zmod_cast v = c ∧ ∀ v', v' < m → zmod_cast v' = c → v' = v := by
    intro c
    refine ⟨c.val, ZMod.val_lt c, ZMod.natCast_zmod_val c, fun v' hv' e => ?_⟩
    have h := ZMod.val_cast_of_lt hv'
    rw [← e]
    exact h.symm
  let E := conditional_replacement m (q / m) zmod_cast L FullRankSubmoduleExpression
  let matrix_inverse_data := conditional_replacement m (b / m) zmod_cast C FC
  let E₀ : saturation_set → ZMod m := fun ω => (((B ω).val : ℕ) : ZMod m) - matrix_inverse_data ω
  have hIE : Disjoint I kernel_component := Finset.disjoint_of_subset_left (by intro x hx; simp [hx]) d_le_e
  have hCD : Disjoint galois_invariance_of_dense_set JD := Finset.disjoint_of_subset_left (by intro x hx; simp [hx]) h_finrank_pos
  have trunc_error_bound_2 : proper_analytic_action_data E := conditional_replacement_independent (ZMod.card m) (Nat.mul_div_le q m) h_property_7 hL disjoint_surjective_component
    (indep_of_disjoint_index_sets hI h_depends_on_independent hIE)
  have h_analytic_action_3 : proper_analytic_action_data matrix_inverse_data := conditional_replacement_independent (ZMod.card m) (Nat.mul_div_le b m) h_property_7 h_unit_cofactor h_disjoint_surj_2
    (indep_of_disjoint_index_sets h_finrank_bound_5 h_indep_family hCD)
  have disc_formula : DependsOn E ((I ∪ kernel_component : Finset pair_index_type_entropy_decomposition_determinant) : Set pair_index_type_entropy_decomposition_determinant) := conditional_replacement_depends_on _ _ _ hI h_depends_on_independent
  have h_depends_on_2 : DependsOn matrix_inverse_data ((galois_invariance_of_dense_set ∪ JD : Finset pair_index_type_entropy_decomposition_determinant) : Set pair_index_type_entropy_decomposition_determinant) := conditional_replacement_depends_on _ _ _ h_finrank_bound_5 h_indep_family
  let Z : saturation_set → (ℤ × ZMod m) × ZMod q' := fun ω => ((inv_apply_2 L ω, E ω), B ω)
  have h_diff_on_ball_3 : DependsOn Z ((I ∪ kernel_component ∪ galois_sum_bound : Finset pair_index_type_entropy_decomposition_determinant) : Set pair_index_type_entropy_decomposition_determinant) := by
    intro x y h
    have h1 : L x = L y := hI fun i hi => h i (by
      simp only [Finset.coe_union, Set.mem_union] at hi ⊢; tauto)
    have h2 : E x = E y := disc_formula fun i hi => h i (by
      simp only [Finset.coe_union, Set.mem_union] at hi ⊢; tauto)
    have h3 : AB x = AB y := h_entropy_subadditive fun i hi => h i (by
      simp only [Finset.coe_union, Set.mem_union] at hi ⊢; tauto)
    simp only [Z, inv_apply_2, B, h1, h2, h3]
  have h_d_exists : Disjoint (I ∪ kernel_component ∪ galois_sum_bound) (galois_invariance_of_dense_set ∪ JD) := by
    rw [Finset.disjoint_left]
    intro n h1 h2
    simp only [Finset.mem_union] at h1 h2
    rcases h1 with (h1 | h1) | h1 <;> rcases h2 with h2 | h2
    · exact Finset.disjoint_left.1 h_bound_53 h1 h2
    · exact Finset.disjoint_left.1 h_finrank_pos (by simp [h1]) h2
    · exact Finset.disjoint_left.1 d_le_e (by simp [h2]) h1
    · exact Finset.disjoint_left.1 h_finrank_pos (by simp [h1]) h2
    · exact Finset.disjoint_left.1 moller_column_decomposition (by simp [h2]) h1
    · exact Finset.disjoint_left.1 h_finrank_pos (by simp [h1]) h2
  have h_independence_2 : Indep matrix_inverse_data Z := indep_of_disjoint_index_sets h_depends_on_2 h_diff_on_ball_3 h_d_exists.symm
  have h_approx_cond_3 := Indep.apply_equiv_x h_analytic_action_3 h_independence_2 fun z => Equiv.subLeft ((((z.2).val : ℕ) : ZMod m))
  have h_proper_action_3 : proper_analytic_action_data E₀ := h_approx_cond_3.1
  have h_e_exists_2 : Indep E₀ Z := h_approx_cond_3.2
  have indep_shifted_pair_14 : Indep E₀ (pair_height_add (inv_apply_2 L) E) :=
    Indep.mono h_e_exists_2 (Z_independent_of_itself E₀) fun ω ω' h => congrArg Prod.fst h
  have indep_instance : Indep E E₀ :=
    (Indep.mono h_e_exists_2 (Z_independent_of_itself E₀) fun ω ω' h => congrArg (fun z => z.1.2) h).symm
  refine ⟨E, E₀, indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨trunc_error_bound_2, h_proper_action_3, indep_instance⟩, indep_shifted_pair_14, ?_⟩
  have hLE : ∀ ω, (L ω).val < m * (q / m) → E ω = ((L ω).val : ZMod m) := by
    intro ω h
    simp only [E, conditional_replacement_small_case h, zmod_cast, ZMod.natCast_mod]
  have cover_data_lift_eq_mod : ∀ ω, (C ω).val < m * (b / m) → matrix_inverse_data ω = ((C ω).val : ZMod m) := by
    intro ω h
    simp only [matrix_inverse_data, conditional_replacement_small_case h, zmod_cast, ZMod.natCast_mod]
  have hY : ∀ ω, (C ω).val ≤ (B ω).val → inv_apply_2 Y ω = (((B ω).val - (C ω).val : ℕ) : ℤ) := by
    intro ω h
    have e : Y ω = (((B ω).val - (C ω).val : ℕ) : ZMod q') := by
      simp only [Y]
      rw [Nat.cast_sub h, ZMod.natCast_zmod_val]
    simp only [inv_apply_2]
    rw [e, ZMod.val_cast_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) (ZMod.val_lt _))]
  have h_bounded_2 : proper_analytic_action_data B := pairwise_indep_proj_right (E := A) (E' := B) h_proper_analytic_24
  have pos_power_term : 0 < q := NeZero.pos q
  have h_exponent_pos : 0 < b := by omega
  have h_q_prime_pos : 0 < q' := by omega
  have h_prob_le_m_over_b : probability_x (fun ω => Q * q' ≤ (L ω).val) ≤ (m : ℝ) / b := by
    rw [uniform_zmod_above_threshold hL pi_eq_q]
    apply ratio_inequality_from_cross pos_power_term h_exponent_pos
    have h1 : q - Q * q' < Q := by
      rw [hq', ← Nat.mod_eq_sub_mul_div]
      exact Nat.mod_lt _ (by omega)
    calc (q - Q * q') * b ≤ Q * b := Nat.mul_le_mul_right _ h1.le
      _ ≤ Q * Q := Nat.mul_le_mul_left _ h_b_ne_zero_2
      _ ≤ q := h_transpose_mul_inv
      _ ≤ m * q := Nat.le_mul_of_pos_left q hm0
  have infimum_related_value : ∀ n, n - m * (n / m) ≤ m := fun n => by
    rw [← Nat.mod_eq_sub_mul_div]
    exact (Nat.mod_lt _ hm0).le
  have h_prob_bound_9 : probability_x (fun ω => m * (q / m) ≤ (L ω).val) ≤ (m : ℝ) / q := by
    rw [uniform_zmod_above_threshold hL (Nat.mul_div_le q m)]
    exact ratio_inequality_from_cross pos_power_term pos_power_term (Nat.mul_le_mul_right _ (infimum_related_value q))
  have term_vgwseg : b ≤ q := by nlinarith
  have m_div_q_le_m_div_b : (m : ℝ) / q ≤ (m : ℝ) / b :=
    ratio_inequality_from_cross pos_power_term h_exponent_pos (Nat.mul_le_mul_left _ term_vgwseg)
  have h_prob_bound_5 : probability_x (fun ω => m * (b / m) ≤ (C ω).val) ≤ (m : ℝ) / b := by
    rw [uniform_zmod_above_threshold h_unit_cofactor (Nat.mul_div_le b m)]
    exact ratio_inequality_from_cross h_exponent_pos h_exponent_pos (Nat.mul_le_mul_right _ (infimum_related_value b))
  have prob_lt_bound : probability_x (fun ω => (B ω).val < (C ω).val) ≤ (m : ℝ) / b := by
    refine (outer_measure_monotone_uniform_zmod_outer_measure fun ω h => lt_trans h (ZMod.val_lt (C ω))).trans ?_
    rw [uniform_zmod_below_threshold h_bounded_2 (le_trans h_b_ne_zero_2 h_cov_2)]
    apply ratio_inequality_from_cross h_q_prime_pos h_exponent_pos
    calc b * b = b ^ 2 := by ring
      _ ≤ q' := le_trans h_b_sq_le_q h_cov_2
      _ ≤ m * q' := Nat.le_mul_of_pos_left q' hm0
  have h_prob_bound_10 : probability_x (fun ω => (C ω).val < 2 * k) ≤ 2 * (k : ℝ) / b := by
    by_cases h : 2 * k ≤ b
    · rw [uniform_zmod_below_threshold h_unit_cofactor h]
      push_cast
      rfl
    · refine (probability_at_most_one _).trans ?_
      rw [le_div_iff₀ (by exact_mod_cast h_exponent_pos)]
      have : (b : ℝ) ≤ 2 * k := by exact_mod_cast (by omega : b ≤ 2 * k)
      linarith
  have h_reduction_eq_b : 0 ≤ (m : ℝ) / b := by positivity
  refine ⟨?_, ?_, ?_⟩
  · refine (outer_measure_monotone_uniform_zmod_outer_measure fun ω h => ?_).trans h_prob_bound_9
    by_contra hc
    push_neg at hc
    exact h (by rw [hLE ω hc]; simp [real_span_lie, inv_apply_2])
  · have zmod_eq_lift : ∀ ω, (C ω).val ≤ (B ω).val → (C ω).val < m * (b / m) → E₀ ω = real_span_lie m (inv_apply_2 Y) ω := by
      intro ω h1 h2
      show (((B ω).val : ℕ) : ZMod m) - matrix_inverse_data ω = ((inv_apply_2 Y ω : ℤ) : ZMod m)
      rw [cover_data_lift_eq_mod ω h2, hY ω h1, Int.cast_natCast, Nat.cast_sub h1]
    refine (outer_measure_monotone_uniform_zmod_outer_measure (B := fun ω => (B ω).val < (C ω).val ∨ m * (b / m) ≤ (C ω).val)
      fun ω h => ?_).trans ?_
    · by_contra hc
      push_neg at hc
      exact h (zmod_eq_lift ω hc.1 hc.2)
    · have h := measure_union_subadditivity (fun ω => (B ω).val < (C ω).val) (fun ω => m * (b / m) ≤ (C ω).val)
      have e : 3 * (m : ℝ) / b = 3 * ((m : ℝ) / b) := by ring
      rw [e]
      linarith
  · intro v boolean_component_weight
    have val_lt_imp : ∀ ω, (L ω).val < Q * q' → (L ω).val < m * (q / m) → (C ω).val < m * (b / m) →
        (C ω).val ≤ (B ω).val → 2 * k ≤ (C ω).val →
        E ω - ((Q + v : ℕ) : ZMod m) * E₀ ω = real_span_lie m (inv_apply_2 (coprimality_of_Z_up X fun ω' => -(v : ℤ) * inv_apply_2 Y ω')) ω := by
      intro ω h1 h2 h3 h4 h5
      have hl := h_val_decomposition ω h1
      have val_lt_q_prime : (B ω).val < q' := ZMod.val_lt _
      have h_discrepancy_bound : v * ((B ω).val - (C ω).val) ≤ (A ω).val + Q * (C ω).val := by
        have hs : (B ω).val - (C ω).val ≤ q' := by omega
        have i_two_ge_one : v * ((B ω).val - (C ω).val) ≤ k * q' := Nat.mul_le_mul boolean_component_weight hs
        have inv_gamma_mul_eq_one : k * q' ≤ k * (2 * Q) := Nat.mul_le_mul_left k h_q_bound_2
        have iterate_three_eq_compose : k * (2 * Q) ≤ Q * (C ω).val := by nlinarith
        omega
      have hN : (A ω).val + Q * (C ω).val - v * ((B ω).val - (C ω).val) < q₀ :=
        lt_of_le_of_lt (Nat.sub_le _ _) (hlt (A ω) (C ω))
      have h_approx_cond_3 : coprimality_of_Z_up X (fun ω' => -(v : ℤ) * inv_apply_2 Y ω') ω =
          (((A ω).val + Q * (C ω).val - v * ((B ω).val - (C ω).val) : ℕ) : ZMod q₀) := by
        show X ω + ((-(v : ℤ) * inv_apply_2 Y ω : ℤ) : ZMod q₀) = _
        rw [hY ω h4, Nat.cast_sub h_discrepancy_bound]
        simp only [X]
        push_cast
        ring
      have hR : real_span_lie m (inv_apply_2 (coprimality_of_Z_up X fun ω' => -(v : ℤ) * inv_apply_2 Y ω')) ω =
          (((A ω).val + Q * (C ω).val - v * ((B ω).val - (C ω).val) : ℕ) : ZMod m) := by
        show ((((coprimality_of_Z_up X (fun ω' => -(v : ℤ) * inv_apply_2 Y ω') ω).val : ℕ) : ℤ) : ZMod m) = _
        rw [h_approx_cond_3, ZMod.val_cast_of_lt hN, Int.cast_natCast]
      rw [hR, hLE ω h2]
      show ((L ω).val : ZMod m) - ((Q + v : ℕ) : ZMod m) * ((((B ω).val : ℕ) : ZMod m) - matrix_inverse_data ω) = _
      rw [cover_data_lift_eq_mod ω h3, hl, Nat.cast_sub h_discrepancy_bound, Nat.cast_mul, Nat.cast_sub h4]
      push_cast
      ring
    refine (outer_measure_monotone_uniform_zmod_outer_measure (B := fun ω => (((Q * q' ≤ (L ω).val ∨ m * (q / m) ≤ (L ω).val) ∨
        m * (b / m) ≤ (C ω).val) ∨ (B ω).val < (C ω).val) ∨ (C ω).val < 2 * k) fun ω h => ?_).trans ?_
    · by_contra hc
      push_neg at hc
      exact h (val_lt_imp ω hc.1.1.1.1 hc.1.1.1.2 hc.1.1.2 hc.1.2 hc.2)
    · have h1 := measure_union_subadditivity (fun ω => ((Q * q' ≤ (L ω).val ∨ m * (q / m) ≤ (L ω).val) ∨
        m * (b / m) ≤ (C ω).val) ∨ (B ω).val < (C ω).val) (fun ω => (C ω).val < 2 * k)
      have h2 := measure_union_subadditivity (fun ω => (Q * q' ≤ (L ω).val ∨ m * (q / m) ≤ (L ω).val) ∨
        m * (b / m) ≤ (C ω).val) (fun ω => (B ω).val < (C ω).val)
      have h3 := measure_union_subadditivity (fun ω => Q * q' ≤ (L ω).val ∨ m * (q / m) ≤ (L ω).val)
        (fun ω => m * (b / m) ≤ (C ω).val)
      have h4 := measure_union_subadditivity (fun ω => Q * q' ≤ (L ω).val) (fun ω => m * (q / m) ≤ (L ω).val)
      beta_reduce at h1 h2 h3 h4
      have e : (6 * (m : ℝ) + 2 * k) / b = 6 * ((m : ℝ) / b) + 2 * (k : ℝ) / b := by ring
      rw [e]
      linarith


end additive_combinatorics_sieve
