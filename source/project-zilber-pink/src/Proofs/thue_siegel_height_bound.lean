import Proofs.thue_siegel_bad_reduction
set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds.number_theoretic_transfer.height_bound_thue_siegel
open Matrix Complex NumberField
open matrix_quadratic_form_bounds.gaussian_sum_period_domain (vector_field_and_frame_conditions monotone_predicate_le bounded_growth_embeddings)
variable {g M : ℕ}

def valuation_bounded_by_prime_power (k : vector_field_and_frame_conditions) (x : k) (A p : ℕ) : Prop := x ≠ 0 ∧ p.Prime ∧ ∃ (w : ValuationSubring k) (π : k),
  w.valuation (p : k) < 1 ∧ w.valuation π < 1 ∧ w.valuation x ≤ w.valuation π ^ A

theorem main_dichotomy_height_bound_thue_siegel (M0 : 0 < M) (k : vector_field_and_frame_conditions) [NumberField k] (c₀ : separating_model_data g M) (y : separating_model_data g M → k) (one_le_y_x : y c₀ = 1)
    (T₀ : Finset (separating_model_data g M)) (hT₀ : covering_set_property T₀) (spec_condition_a : ∀ c ∈ T₀, y c ≠ 0) (A p : ℕ) (mem_A_zero_iff : 0 < A) (pp : p.Prime)
    (pM : ¬ p ∣ M) (O : ValuationSubring ℂ) (σ : ℂ ≃+* ℂ) (vp : O.valuation (p : ℂ) < 1) (iterated_f_final_property : valuation_ring_contraction O σ)
    (c₂ : separating_model_data g M) (mv : σ (y c₂) ≠ y c₂) : ∃ c', y c' ≠ 0 ∧ ((∃ T φ c₁, bad_reduction_condition k (fun c => y c / y c') T φ c₁ p) ∨
      (∃ (a : separating_model_data g M → Fin A) (c₁ : separating_model_data g M), galois_root_adjoin k (fun c => y c / y c') (fun c => a c) c₁ p) ∨
      ∃ c, valuation_bounded_by_prime_power k (y c / y c') A p) := by
  classical
  have : Nonempty (separating_model_data g M) := ⟨c₀⟩
  obtain ⟨c', hc'⟩ := Finite.exists_max fun c => O.valuation (y c : ℂ)
  have y0_in_domain_X : y c' ≠ 0 := fun e => by simpa [e, one_le_y_x] using hc' c₀
  refine ⟨c', y0_in_domain_X, ?_⟩
  have h_eventual_log_bound : y c₂ = (y c₂ / y c') / (y c₀ / y c') := by rw [one_le_y_x]; field_simp
  have mem : ∀ c, ((y c / y c' : k) : ℂ) ∈ O := fun c => by
    rw [← O.valuation_le_one_iff]
    simpa using div_le_one_of_le₀ (hc' c) zero_le
  have u0 : ∀ c ∈ T₀, y c / y c' ≠ 0 := fun c hc => div_ne_zero (spec_condition_a c hc) y0_in_domain_X
  obtain ⟨u, hu⟩ : ∃ u : separating_model_data g M → k, ∀ c, y c / y c' = u c := ⟨_, fun _ => rfl⟩
  simp only [hu] at h_eventual_log_bound mem u0 ⊢
  by_cases good : ∀ b : lie_algebra_basis_structure g, ∃ c, local_data_structure_local_embedding_approximation_2 b c ∧ O.valuation (u c : ℂ) = 1
  · left
    obtain ⟨T, hT, un⟩ := tree_covering_property M0 _ good
    obtain ⟨c₁, max_bound_bounded_arithmetic_instances_3_2⟩ := Finite.exists_max fun c => O.valuation ((u c : ℂ) - σ (u c))
    refine ⟨T, (σ : ℂ →+* ℂ).comp (algebraMap k ℂ), c₁, hT, fun e => mv ?_, pp, pM, O, σ, vp, iterated_f_final_property, fun _ => rfl, un,
      mem, max_bound_bounded_arithmetic_instances_3_2⟩
    have e' : (u c₁ : ℂ) - σ (u c₁) = 0 := sub_eq_zero.2 e
    have fx : ∀ c, σ (u c) = u c := fun c => by
      have := max_bound_bounded_arithmetic_instances_3_2 c
      rw [e', map_zero, le_zero_iff, map_eq_zero, sub_eq_zero] at this
      exact this.symm
    rw [h_eventual_log_bound]
    simp [fx]
  right
  push Not at good
  obtain ⟨b, hb⟩ := good
  have wp := (valuation_lt_one_comap_iff (algebraMap k ℂ) O (p : k)).2 (by simpa using vp)
  obtain ⟨π, pi_ne_zero_3, h_valuation_lt_one, max_bound_bounded_arithmetic_instances_3_2, ord⟩ := equiv_extension_preserves_injectivity _ (Nat.cast_ne_zero.2 pp.ne_zero) wp
  choose! a ha using fun c => ord (u c) (mem c)
  by_cases tower_one_lower_bound : ∃ c, u c ≠ 0 ∧ A ≤ a c
  · obtain ⟨c, c0, hc⟩ := tower_one_lower_bound
    exact .inr ⟨c, c0, pp, _, π, wp, h_valuation_lt_one, (ha c c0).le.trans (pow_le_pow_right_of_le_one' h_valuation_lt_one.le hc)⟩
  left
  push Not at tower_one_lower_bound
  have pos : ∀ c, local_data_structure_local_embedding_approximation_2 b c → u c ≠ 0 → 0 < a c := fun c hc c0 => Nat.pos_of_ne_zero fun e => by
    have h := (valuation_lt_one_comap_iff (algebraMap k ℂ) O (u c)).2
      (lt_of_le_of_ne ((O.valuation_le_one_iff _).2 (mem c)) (hb c hc))
    rw [ha c c0, e, pow_zero] at h
    exact lt_irrefl _ h
  obtain ⟨c₁, h1, h2⟩ := hT₀.2 b
  have idempotent_commutes_with_a : ∀ c, u c ≠ 0 → ((if h : u c = 0 then ⟨0, mem_A_zero_iff⟩ else ⟨a c, tower_one_lower_bound c h⟩ : Fin A) : ℕ) = a c := fun c h => by
    rw [dif_neg h]
  refine ⟨fun c => if h : u c = 0 then ⟨0, mem_A_zero_iff⟩ else ⟨a c, tower_one_lower_bound c h⟩, c₁, u0 c₁ h1, ?_, ⟨b, fun c hc => ?_⟩, pp, pM, _, π,
    wp, pi_ne_zero_3, h_valuation_lt_one, max_bound_bounded_arithmetic_instances_3_2, fun c c0 => ?_⟩
  · exact (pos c₁ h2 (u0 c₁ h1)).trans_eq (idempotent_commutes_with_a c₁ (u0 c₁ h1)).symm
  · exact or_iff_not_imp_left.2 fun c0 => (pos c hc c0).trans_eq (idempotent_commutes_with_a c c0).symm
  · exact (ha c c0).trans (congrArg _ (idempotent_commutes_with_a c c0).symm)

def bound_q_P (q P : ℕ) : ℕ := 3 * P * (q * q) + 1
def exponent_q_P (q P : ℕ) : ℕ := q * (2 ^ q * (P * q)) + q * (bound_q_P q P ^ q * q)
def seq_E2_toM (q P : ℕ) : ℕ := 3 * P * exponent_q_P q P + bound_q_P q P + P

theorem inequality_n_times_h_over_Q {n P Q h : ℝ} (h0 : 0 ≤ h) (P0 : 0 < P) (Q_nonneg_diagonal : 0 < Q) (e : 3 * P * n ≤ Q) : n * (h / Q) ≤ h / P / 3 := by
  rw [← mul_div_assoc, div_div, div_le_div_iff₀ Q_nonneg_diagonal (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left e h0]

theorem from_bounded_family : main_conjecture_chain_3 := by
  intro hC h1 h2 left_kernel_of_one_minus_eps hB hH hT h5 _ g M lv
  classical
  obtain ⟨c1, main_bad_prime_application⟩ := main_bad_prime_application hC hH h1 left_kernel_of_one_minus_eps hT lv
  obtain ⟨c2, pushforward_witness_existence⟩ := pushforward_witness_existence hC hH h2 lv
  obtain ⟨q, hq⟩ : ∃ q, Fintype.card (separating_model_data g M) = q := ⟨_, rfl⟩
  have iterate_bound_by_next_a : rho_structure (bound_q_P q) := (((rho_structure.const 3).mul rho_structure.identity_is_polynomial_growth).mul (rho_structure.const _)).add (rho_structure.const 1)
  have transform_neg_I_smul_composition : rho_structure (exponent_q_P q) := ((rho_structure.const q).mul ((rho_structure.const _).mul (rho_structure.identity_is_polynomial_growth.mul (rho_structure.const q)))).add
    ((rho_structure.const q).mul ((iterate_bound_by_next_a.pow q).mul (rho_structure.const q)))
  have restrict_first_coords : rho_structure (seq_E2_toM q) := ((((rho_structure.const 3).mul rho_structure.identity_is_polynomial_growth).mul transform_neg_I_smul_composition).add iterate_bound_by_next_a).add rho_structure.identity_is_polynomial_growth
  obtain ⟨c, hc⟩ := (transform_neg_I_smul_composition.add (rho_structure.const 1)).mul (restrict_first_coords.pow (c1 + c2))
  refine ⟨c, fun τ k _ c₀ y 𝔥 N A P 𝒬 opaque_X_property_from_group_data n0 hy block_sign_matrix hden lie_adjoint_and_bilinear_forms mem_A_zero_iff AP hk hN hQ => or_iff_not_imp_left.2 fun subgroup_finiteness_property_base => ?_⟩
  obtain ⟨v, hpr⟩ := ((h5 g 𝔥 τ (strong_implies_weak_condition block_sign_matrix.1)).2.2.2.1 N).1 hden
  have hc' : ((exponent_q_P q P : ℝ) + 1) * (seq_E2_toM q P : ℝ) ^ (c1 + c2) ≤ P ^ c := by exact_mod_cast hc P lie_adjoint_and_bilinear_forms
  have PQ : P ≤ seq_E2_toM q P := Nat.le_add_left _ _
  have integral_closure_with_rationals : bound_q_P q P ≤ seq_E2_toM q P := (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  have bad_prime_condition : (1 : ℝ) ≤ seq_E2_toM q P := Nat.one_le_cast.2 (by omega)
  have A1 : 0 < bound_q_P q P := Nat.succ_pos _
  have h0 := Height.logHeight_nonneg y
  have vanishing_propagation : (0 : ℝ) ≤ (seq_E2_toM q P : ℝ) ^ (c1 + c2) := by positivity
  have top : (seq_E2_toM q P : ℝ) ^ (c1 + c2) ≤ P ^ c := by
    have : (0 : ℝ) ≤ exponent_q_P q P * (seq_E2_toM q P : ℝ) ^ (c1 + c2) := by positivity
    linarith
  have t1 : (seq_E2_toM q P : ℝ) ^ c1 ≤ (seq_E2_toM q P : ℝ) ^ (c1 + c2) := pow_le_pow_right₀ bad_prime_condition (Nat.le_add_right _ _)
  have t2 : (seq_E2_toM q P : ℝ) ^ c2 ≤ (seq_E2_toM q P : ℝ) ^ (c1 + c2) := pow_le_pow_right₀ bad_prime_condition (Nat.le_add_left _ _)
  have implies_real_condition : ∀ c, y c ≠ 0 ↔ rational_theta_series M τ c ≠ 0 := fun c => by
    rw [← (map_ne_zero (algebraMap k ℂ))]
    change (y c : ℂ) ≠ 0 ↔ _
    rw [hy, growth_factor_growth_sequence_moments, div_ne_zero_iff]
    exact and_iff_left n0
  have yr : ∀ c' c, ((y c / y c' : k) : ℂ) = growth_factor_growth_sequence_moments M c' τ c := fun c' c => by
    change (y c : ℂ) / (y c' : ℂ) = _
    rw [hy, hy, growth_factor_growth_sequence_moments, growth_factor_growth_sequence_moments, growth_factor_growth_sequence_moments, div_div_div_cancel_right₀ n0]
  obtain ⟨T₀, hT₀, spec_condition_a⟩ : ∃ T₀, covering_set_property T₀ ∧ ∀ c ∈ T₀, y c ≠ 0 := by
    obtain ⟨-, ⟨𝒯, ⟨-, -, _, _, _, -, -, -, -, -, hb⟩, h_tower_exists⟩, -⟩ := lv
    obtain ⟨T, hT, hχ⟩ := hb.Z_F_family τ opaque_X_property_from_group_data.1
    exact ⟨T, (h_tower_exists T).1 hT, fun c hc => (implies_real_condition c).2 (Finset.prod_ne_zero_iff.1 hχ c hc)⟩
  have hh := (hH k k _ y).2.1
  have key := diophantine_union (ι := (separating_model_data g M × Finset (separating_model_data g M) × (k →+* ℂ) × separating_model_data g M) ⊕
      (separating_model_data g M × (separating_model_data g M → Fin (bound_q_P q P)) × separating_model_data g M) ⊕ separating_model_data g M × separating_model_data g M)
    (Sum.elim (fun i p => y i.1 ≠ 0 ∧ bad_reduction_condition k (fun c => y c / y i.1) i.2.1 i.2.2.1 i.2.2.2 p)
      (Sum.elim (fun i p => y i.1 ≠ 0 ∧ galois_root_adjoin k (fun c => y c / y i.1) (fun c => i.2.1 c) i.2.2 p)
        fun i p => valuation_bounded_by_prime_power k (y i.2 / y i.1) (bound_q_P q P) p))
    (Sum.elim (fun _ => Height.logHeight y / seq_E2_toM q P + (seq_E2_toM q P : ℝ) ^ (c1 + c2))
      (Sum.elim (fun _ => Height.logHeight y / seq_E2_toM q P + (seq_E2_toM q P : ℝ) ^ (c1 + c2))
        fun _ => Height.logHeight y / bound_q_P q P)) 𝒬 (fun p hp => by
      obtain ⟨pp, pM, O, σ, vp, iterated_f_final_property, c₂, mv⟩ := hQ p hp
      obtain ⟨c', y0_in_domain_X, ⟨T, φ, c₁, h⟩ | ⟨a, c₁, h⟩ | ⟨c, h⟩⟩ := main_dichotomy_height_bound_thue_siegel (good_parameters_imply_positive_M lv) k c₀ y
        (Subtype.ext ((hy c₀).trans (div_self n0))) T₀ hT₀ spec_condition_a _ p A1 pp pM O σ vp iterated_f_final_property c₂ mv
      exacts [⟨.inl (c', T, φ, c₁), y0_in_domain_X, h⟩, ⟨.inr (.inl (c', a, c₁)), y0_in_domain_X, h⟩, ⟨.inr (.inr (c', c)), h⟩]) (by
      intro i s hs
      rcases s.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
      · rcases i with i | i | i <;> simp only [Finset.sum_empty, Sum.elim_inl, Sum.elim_inr] <;> positivity
      rcases i with ⟨c', T, φ, c₁⟩ | ⟨c', a, c₁⟩ | ⟨c', c₁⟩
      · exact ((main_bad_prime_application τ k c' _ 𝔥 N (seq_E2_toM q P) v T φ c₁ s _ opaque_X_property_from_group_data ((implies_real_condition c').1 (hs p hp).1) (yr c') block_sign_matrix hpr (lie_adjoint_and_bilinear_forms.trans PQ)
          (hk.trans PQ) (hN.trans (Nat.pow_le_pow_right two_pos PQ)) h0 (fun c => hh c c') ⟨p, hp⟩
          fun p hp => (hs p hp).2).resolve_left fun h => subgroup_finiteness_property_base (monotone_in_Y_bound h (t1.trans top))).trans (add_le_add_right t1 _)
      · exact ((pushforward_witness_existence τ k c' _ 𝔥 N (seq_E2_toM q P) v (fun c => a c) c₁ s _ opaque_X_property_from_group_data ((implies_real_condition c').1 (hs p hp).1) (yr c') block_sign_matrix hpr
          (lie_adjoint_and_bilinear_forms.trans PQ) (hk.trans PQ) (hN.trans (Nat.pow_le_pow_right two_pos PQ)) h0 (fun c => hh c c')
          ⟨T₀, hT₀, fun c hc => div_ne_zero (spec_condition_a c hc) (hs p hp).1⟩ (fun c => (a c).2.le.trans integral_closure_with_rationals) ⟨p, hp⟩
          fun p hp => (hs p hp).2).resolve_left fun h => subgroup_finiteness_property_base (monotone_in_Y_bound h (t2.trans top))).trans (add_le_add_right t2 _)
      · have := (hB k _ (bound_q_P q P) s (hs p hp).1 fun p hp => (hs p hp).2).trans (hh c₁ c')
        exact (le_div_iff₀' (Nat.cast_pos.2 A1)).2 this)
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_finset, NumberField.Embeddings.card, hq, nsmul_eq_mul] at key
  rw [Fintype.card_fun, Fintype.card_fin, hq, ← add_assoc, ← add_mul, ← Nat.cast_add] at key
  have P0 : (0 : ℝ) < P := Nat.cast_pos.2 (by omega)
  have bound_iterated : ((q * (2 ^ q * (Module.finrank ℚ k * q)) + q * (bound_q_P q P ^ q * q) : ℕ) : ℝ) ≤ exponent_q_P q P :=
    Nat.cast_le.2 (by unfold exponent_q_P; gcongr)
  have k_leq_R_bound := mul_le_mul_of_nonneg_right bound_iterated (add_nonneg (div_nonneg h0 (zero_le_one.trans bad_prime_condition)) vanishing_propagation)
  have card_le_two_pow_T := inequality_n_times_h_over_Q (n := exponent_q_P q P) h0 P0 (zero_lt_one.trans_le bad_prime_condition)
    (by exact_mod_cast (Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  have block_matrix_assembly := inequality_n_times_h_over_Q (n := (q * q : ℕ)) h0 P0 (Nat.cast_pos.2 A1) (by exact_mod_cast Nat.le_succ _)
  have le_two_pow_T : Height.logHeight y / P ≤ Height.logHeight y / A :=
    div_le_div_of_nonneg_left h0 (Nat.cast_pos.2 mem_A_zero_iff) (Nat.cast_le.2 AP)
  have poly_struct_invariance := div_nonneg h0 P0.le
  linarith
end matrix_quadratic_form_bounds.number_theoretic_transfer.height_bound_thue_siegel
