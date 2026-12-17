import Proofs.thue_siegel_bad_reduction
set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds.number_theoretic_transfer.height_bound_thue_siegel
open Matrix Complex NumberField
open matrix_quadratic_form_bounds.matrix_bound_from_data (field_structure_def closure_under_ops_analytic_closure_operations bounded_growth_embeddings)
variable {g M : ℕ}

def hilbert_irreducibility_degree3 (k : field_structure_def) (x : k) (A p : ℕ) : Prop := x ≠ 0 ∧ p.Prime ∧ ∃ (w : ValuationSubring k) (π : k),
  w.valuation (p : k) < 1 ∧ w.valuation π < 1 ∧ w.valuation x ≤ w.valuation π ^ A

theorem main_dichotomy_height_bound_thue_siegel (M0 : 0 < M) (k : field_structure_def) [NumberField k] (c₀ : extended_index_type_sieve_bilinear_intersection_axioms g M) (y : extended_index_type_sieve_bilinear_intersection_axioms g M → k) (parameter_y_at_least_one : y c₀ = 1)
    (T₀ : Finset (extended_index_type_sieve_bilinear_intersection_axioms g M)) (hT₀ : covering_set_property T₀) (spec_condition_a : ∀ c ∈ T₀, y c ≠ 0) (A p : ℕ) (e_two_arg_function : 0 < A) (pp : p.Prime)
    (pM : ¬ p ∣ M) (O : ValuationSubring ℂ) (σ : ℂ ≃+* ℂ) (vp : O.valuation (p : ℂ) < 1) (main_result_assembly_transcendence_basis_assembly : valuation_ring_contraction O σ)
    (c₂ : extended_index_type_sieve_bilinear_intersection_axioms g M) (mv : σ (y c₂) ≠ y c₂) : ∃ c', y c' ≠ 0 ∧ ((∃ T φ c₁, good_pair_condition_algebraic_independence_heights_3 k (fun c => y c / y c') T φ c₁ p) ∨
      (∃ (a : extended_index_type_sieve_bilinear_intersection_axioms g M → Fin A) (c₁ : extended_index_type_sieve_bilinear_intersection_axioms g M), galois_root_adjoin k (fun c => y c / y c') (fun c => a c) c₁ p) ∨
      ∃ c, hilbert_irreducibility_degree3 k (y c / y c') A p) := by
  classical
  have : Nonempty (extended_index_type_sieve_bilinear_intersection_axioms g M) := ⟨c₀⟩
  obtain ⟨c', hc'⟩ := Finite.exists_max fun c => O.valuation (y c : ℂ)
  have residual_vector : y c' ≠ 0 := fun e => by simpa [e, parameter_y_at_least_one] using hc' c₀
  refine ⟨c', residual_vector, ?_⟩
  have h_eventual_log_bound : y c₂ = (y c₂ / y c') / (y c₀ / y c') := by rw [parameter_y_at_least_one]; field_simp
  have mem : ∀ c, ((y c / y c' : k) : ℂ) ∈ O := fun c => by
    rw [← O.valuation_le_one_iff]
    simpa using div_le_one_of_le₀ (hc' c) zero_le
  have u0 : ∀ c ∈ T₀, y c / y c' ≠ 0 := fun c hc => div_ne_zero (spec_condition_a c hc) residual_vector
  obtain ⟨u, hu⟩ : ∃ u : extended_index_type_sieve_bilinear_intersection_axioms g M → k, ∀ c, y c / y c' = u c := ⟨_, fun _ => rfl⟩
  simp only [hu] at h_eventual_log_bound mem u0 ⊢
  by_cases good : ∀ b : finite_index_full_lattice g, ∃ c, local_data_structure_local_embedding_approximation_2 b c ∧ O.valuation (u c : ℂ) = 1
  · left
    obtain ⟨T, hT, un⟩ := tree_covering_property M0 _ good
    obtain ⟨c₁, max_valuation⟩ := Finite.exists_max fun c => O.valuation ((u c : ℂ) - σ (u c))
    refine ⟨T, (σ : ℂ →+* ℂ).comp (algebraMap k ℂ), c₁, hT, fun e => mv ?_, pp, pM, O, σ, vp, main_result_assembly_transcendence_basis_assembly, fun _ => rfl, un,
      mem, max_valuation⟩
    have e' : (u c₁ : ℂ) - σ (u c₁) = 0 := sub_eq_zero.2 e
    have fx : ∀ c, σ (u c) = u c := fun c => by
      have := max_valuation c
      rw [e', map_zero, le_zero_iff, map_eq_zero, sub_eq_zero] at this
      exact this.symm
    rw [h_eventual_log_bound]
    simp [fx]
  right
  push Not at good
  obtain ⟨b, hb⟩ := good
  have wp := (valuation_lt_one_comap_iff (algebraMap k ℂ) O (p : k)).2 (by simpa using vp)
  obtain ⟨π, pi_ne_zero_3, h_valuation_lt_one, max_valuation, ord⟩ := bool_generator _ (Nat.cast_ne_zero.2 pp.ne_zero) wp
  choose! a ha using fun c => ord (u c) (mem c)
  by_cases sigma_tendsto_at_top : ∃ c, u c ≠ 0 ∧ A ≤ a c
  · obtain ⟨c, c0, hc⟩ := sigma_tendsto_at_top
    exact .inr ⟨c, c0, pp, _, π, wp, h_valuation_lt_one, (ha c c0).le.trans (pow_le_pow_right_of_le_one' h_valuation_lt_one.le hc)⟩
  left
  push Not at sigma_tendsto_at_top
  have pos : ∀ c, local_data_structure_local_embedding_approximation_2 b c → u c ≠ 0 → 0 < a c := fun c hc c0 => Nat.pos_of_ne_zero fun e => by
    have h := (valuation_lt_one_comap_iff (algebraMap k ℂ) O (u c)).2
      (lt_of_le_of_ne ((O.valuation_le_one_iff _).2 (mem c)) (hb c hc))
    rw [ha c c0, e, pow_zero] at h
    exact lt_irrefl _ h
  obtain ⟨c₁, h1, h2⟩ := hT₀.2 b
  have a_prime_decomposition : ∀ c, u c ≠ 0 → ((if h : u c = 0 then ⟨0, e_two_arg_function⟩ else ⟨a c, sigma_tendsto_at_top c h⟩ : Fin A) : ℕ) = a c := fun c h => by
    rw [dif_neg h]
  refine ⟨fun c => if h : u c = 0 then ⟨0, e_two_arg_function⟩ else ⟨a c, sigma_tendsto_at_top c h⟩, c₁, u0 c₁ h1, ?_, ⟨b, fun c hc => ?_⟩, pp, pM, _, π,
    wp, pi_ne_zero_3, h_valuation_lt_one, max_valuation, fun c c0 => ?_⟩
  · exact (pos c₁ h2 (u0 c₁ h1)).trans_eq (a_prime_decomposition c₁ (u0 c₁ h1)).symm
  · exact or_iff_not_imp_left.2 fun c0 => (pos c hc c0).trans_eq (a_prime_decomposition c c0).symm
  · exact (ha c c0).trans (congrArg _ (a_prime_decomposition c c0).symm)

def bound_q_P (q P : ℕ) : ℕ := 3 * P * (q * q) + 1
def exponent_q_P (q P : ℕ) : ℕ := q * (2 ^ q * (P * q)) + q * (bound_q_P q P ^ q * q)
def seq_E2_toM (q P : ℕ) : ℕ := 3 * P * exponent_q_P q P + bound_q_P q P + P

theorem inequality_n_times_h_over_Q {n P Q h : ℝ} (h0 : 0 ≤ h) (P0 : 0 < P) (elliptic_curve_axioms : 0 < Q) (e : 3 * P * n ≤ Q) : n * (h / Q) ≤ h / P / 3 := by
  rw [← mul_div_assoc, div_div, div_le_div_iff₀ elliptic_curve_axioms (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left e h0]

theorem opaque_theorem_height_bound_thue_siegel : main_conjecture_chain_3 := by
  intro hC h1 h2 left_kernel_of_one_minus_eps hB hH hT h5 _ g M lv
  classical
  obtain ⟨c1, thue_siegel_alternative_with_bad_reduction⟩ := thue_siegel_alternative_with_bad_reduction hC hH h1 left_kernel_of_one_minus_eps hT lv
  obtain ⟨c2, thue_siegel_alternative_with_valuation_exponents⟩ := thue_siegel_alternative_with_valuation_exponents hC hH h2 lv
  obtain ⟨q, hq⟩ : ∃ q, Fintype.card (extended_index_type_sieve_bilinear_intersection_axioms g M) = q := ⟨_, rfl⟩
  have analytic_apply_shift : polynomially_bounded_transcendence_valuation_bounds (bound_q_P q) := (((polynomially_bounded_transcendence_valuation_bounds.const 3).mul polynomially_bounded_transcendence_valuation_bounds.identity_is_polynomial_growth).mul (polynomially_bounded_transcendence_valuation_bounds.const _)).add (polynomially_bounded_transcendence_valuation_bounds.const 1)
  have transform_neg_I_smul_composition : polynomially_bounded_transcendence_valuation_bounds (exponent_q_P q) := ((polynomially_bounded_transcendence_valuation_bounds.const q).mul ((polynomially_bounded_transcendence_valuation_bounds.const _).mul (polynomially_bounded_transcendence_valuation_bounds.identity_is_polynomial_growth.mul (polynomially_bounded_transcendence_valuation_bounds.const q)))).add
    ((polynomially_bounded_transcendence_valuation_bounds.const q).mul ((analytic_apply_shift.pow q).mul (polynomially_bounded_transcendence_valuation_bounds.const q)))
  have analytic_shift : polynomially_bounded_transcendence_valuation_bounds (seq_E2_toM q) := ((((polynomially_bounded_transcendence_valuation_bounds.const 3).mul polynomially_bounded_transcendence_valuation_bounds.identity_is_polynomial_growth).mul transform_neg_I_smul_composition).add analytic_apply_shift).add polynomially_bounded_transcendence_valuation_bounds.identity_is_polynomial_growth
  obtain ⟨c, hc⟩ := (transform_neg_I_smul_composition.add (polynomially_bounded_transcendence_valuation_bounds.const 1)).mul (analytic_shift.pow (c1 + c2))
  refine ⟨c, fun τ k _ c₀ y 𝔥 N A P 𝒬 opaque_X_property_from_group_data n0 hy matrix_det_norm_lower_bound hden lie_adjoint_and_bilinear_forms e_two_arg_function AP hk hN hQ => or_iff_not_imp_left.2 fun compact_support_fderiv_norm => ?_⟩
  obtain ⟨v, hpr⟩ := ((h5 g 𝔥 τ (strong_implies_weak_condition matrix_det_norm_lower_bound.1)).2.2.2.1 N).1 hden
  have hc' : ((exponent_q_P q P : ℝ) + 1) * (seq_E2_toM q P : ℝ) ^ (c1 + c2) ≤ P ^ c := by exact_mod_cast hc P lie_adjoint_and_bilinear_forms
  have PQ : P ≤ seq_E2_toM q P := Nat.le_add_left _ _
  have integral_closure_with_rationals : bound_q_P q P ≤ seq_E2_toM q P := (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  have product_manifold_block_decomposition : (1 : ℝ) ≤ seq_E2_toM q P := Nat.one_le_cast.2 (by omega)
  have A1 : 0 < bound_q_P q P := Nat.succ_pos _
  have h0 := Height.logHeight_nonneg y
  have trivial_type_class : (0 : ℝ) ≤ (seq_E2_toM q P : ℝ) ^ (c1 + c2) := by positivity
  have top : (seq_E2_toM q P : ℝ) ^ (c1 + c2) ≤ P ^ c := by
    have : (0 : ℝ) ≤ exponent_q_P q P * (seq_E2_toM q P : ℝ) ^ (c1 + c2) := by positivity
    linarith
  have t1 : (seq_E2_toM q P : ℝ) ^ c1 ≤ (seq_E2_toM q P : ℝ) ^ (c1 + c2) := pow_le_pow_right₀ product_manifold_block_decomposition (Nat.le_add_right _ _)
  have t2 : (seq_E2_toM q P : ℝ) ^ c2 ≤ (seq_E2_toM q P : ℝ) ^ (c1 + c2) := pow_le_pow_right₀ product_manifold_block_decomposition (Nat.le_add_left _ _)
  have implies_real_condition : ∀ c, y c ≠ 0 ↔ rational_theta_series M τ c ≠ 0 := fun c => by
    rw [← (map_ne_zero (algebraMap k ℂ))]
    change (y c : ℂ) ≠ 0 ↔ _
    rw [hy, boltzmann_factor, div_ne_zero_iff]
    exact and_iff_left n0
  have yr : ∀ c' c, ((y c / y c' : k) : ℂ) = boltzmann_factor M c' τ c := fun c' c => by
    change (y c : ℂ) / (y c' : ℂ) = _
    rw [hy, hy, boltzmann_factor, boltzmann_factor, boltzmann_factor, div_div_div_cancel_right₀ n0]
  obtain ⟨T₀, hT₀, spec_condition_a⟩ : ∃ T₀, covering_set_property T₀ ∧ ∀ c ∈ T₀, y c ≠ 0 := by
    obtain ⟨-, ⟨𝒯, ⟨-, -, _, _, _, -, -, -, -, -, hb⟩, h_tower_exists⟩, -⟩ := lv
    obtain ⟨T, hT, hχ⟩ := hb.chi_extended τ opaque_X_property_from_group_data.1
    exact ⟨T, (h_tower_exists T).1 hT, fun c hc => (implies_real_condition c).2 (Finset.prod_ne_zero_iff.1 hχ c hc)⟩
  have hh := (hH k k _ y).2.1
  have key := exp_linear_map (ι := (extended_index_type_sieve_bilinear_intersection_axioms g M × Finset (extended_index_type_sieve_bilinear_intersection_axioms g M) × (k →+* ℂ) × extended_index_type_sieve_bilinear_intersection_axioms g M) ⊕
      (extended_index_type_sieve_bilinear_intersection_axioms g M × (extended_index_type_sieve_bilinear_intersection_axioms g M → Fin (bound_q_P q P)) × extended_index_type_sieve_bilinear_intersection_axioms g M) ⊕ extended_index_type_sieve_bilinear_intersection_axioms g M × extended_index_type_sieve_bilinear_intersection_axioms g M)
    (Sum.elim (fun i p => y i.1 ≠ 0 ∧ good_pair_condition_algebraic_independence_heights_3 k (fun c => y c / y i.1) i.2.1 i.2.2.1 i.2.2.2 p)
      (Sum.elim (fun i p => y i.1 ≠ 0 ∧ galois_root_adjoin k (fun c => y c / y i.1) (fun c => i.2.1 c) i.2.2 p)
        fun i p => hilbert_irreducibility_degree3 k (y i.2 / y i.1) (bound_q_P q P) p))
    (Sum.elim (fun _ => Height.logHeight y / seq_E2_toM q P + (seq_E2_toM q P : ℝ) ^ (c1 + c2))
      (Sum.elim (fun _ => Height.logHeight y / seq_E2_toM q P + (seq_E2_toM q P : ℝ) ^ (c1 + c2))
        fun _ => Height.logHeight y / bound_q_P q P)) 𝒬 (fun p hp => by
      obtain ⟨pp, pM, O, σ, vp, main_result_assembly_transcendence_basis_assembly, c₂, mv⟩ := hQ p hp
      obtain ⟨c', residual_vector, ⟨T, φ, c₁, h⟩ | ⟨a, c₁, h⟩ | ⟨c, h⟩⟩ := main_dichotomy_height_bound_thue_siegel (good_parameters_imply_positive_M lv) k c₀ y
        (Subtype.ext ((hy c₀).trans (div_self n0))) T₀ hT₀ spec_condition_a _ p A1 pp pM O σ vp main_result_assembly_transcendence_basis_assembly c₂ mv
      exacts [⟨.inl (c', T, φ, c₁), residual_vector, h⟩, ⟨.inr (.inl (c', a, c₁)), residual_vector, h⟩, ⟨.inr (.inr (c', c)), h⟩]) (by
      intro i s hs
      rcases s.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
      · rcases i with i | i | i <;> simp only [Finset.sum_empty, Sum.elim_inl, Sum.elim_inr] <;> positivity
      rcases i with ⟨c', T, φ, c₁⟩ | ⟨c', a, c₁⟩ | ⟨c', c₁⟩
      · exact ((thue_siegel_alternative_with_bad_reduction τ k c' _ 𝔥 N (seq_E2_toM q P) v T φ c₁ s _ opaque_X_property_from_group_data ((implies_real_condition c').1 (hs p hp).1) (yr c') matrix_det_norm_lower_bound hpr (lie_adjoint_and_bilinear_forms.trans PQ)
          (hk.trans PQ) (hN.trans (Nat.pow_le_pow_right two_pos PQ)) h0 (fun c => hh c c') ⟨p, hp⟩
          fun p hp => (hs p hp).2).resolve_left fun h => compact_support_fderiv_norm (monotone_in_Y_bound h (t1.trans top))).trans (add_le_add_right t1 _)
      · exact ((thue_siegel_alternative_with_valuation_exponents τ k c' _ 𝔥 N (seq_E2_toM q P) v (fun c => a c) c₁ s _ opaque_X_property_from_group_data ((implies_real_condition c').1 (hs p hp).1) (yr c') matrix_det_norm_lower_bound hpr
          (lie_adjoint_and_bilinear_forms.trans PQ) (hk.trans PQ) (hN.trans (Nat.pow_le_pow_right two_pos PQ)) h0 (fun c => hh c c')
          ⟨T₀, hT₀, fun c hc => div_ne_zero (spec_condition_a c hc) (hs p hp).1⟩ (fun c => (a c).2.le.trans integral_closure_with_rationals) ⟨p, hp⟩
          fun p hp => (hs p hp).2).resolve_left fun h => compact_support_fderiv_norm (monotone_in_Y_bound h (t2.trans top))).trans (add_le_add_right t2 _)
      · have := (hB k _ (bound_q_P q P) s (hs p hp).1 fun p hp => (hs p hp).2).trans (hh c₁ c')
        exact (le_div_iff₀' (Nat.cast_pos.2 A1)).2 this)
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_finset, NumberField.Embeddings.card, hq, nsmul_eq_mul] at key
  rw [Fintype.card_fun, Fintype.card_fin, hq, ← add_assoc, ← add_mul, ← Nat.cast_add] at key
  have P0 : (0 : ℝ) < P := Nat.cast_pos.2 (by omega)
  have box_power : ((q * (2 ^ q * (Module.finrank ℚ k * q)) + q * (bound_q_P q P ^ q * q) : ℕ) : ℝ) ≤ exponent_q_P q P :=
    Nat.cast_le.2 (by unfold exponent_q_P; gcongr)
  have box_scalar_multiple := mul_le_mul_of_nonneg_right box_power (add_nonneg (div_nonneg h0 (zero_le_one.trans product_manifold_block_decomposition)) trivial_type_class)
  have card_le_two_pow_threshold := inequality_n_times_h_over_Q (n := exponent_q_P q P) h0 P0 (zero_lt_one.trans_le product_manifold_block_decomposition)
    (by exact_mod_cast (Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  have complex_expression_le_bound := inequality_n_times_h_over_Q (n := (q * q : ℕ)) h0 P0 (Nat.cast_pos.2 A1) (by exact_mod_cast Nat.le_succ _)
  have bound_le_two_pow_threshold : Height.logHeight y / P ≤ Height.logHeight y / A :=
    div_le_div_of_nonneg_left h0 (Nat.cast_pos.2 e_two_arg_function) (Nat.cast_le.2 AP)
  have poly_struct_invariance := div_nonneg h0 P0.le
  linarith
end matrix_quadratic_form_bounds.number_theoretic_transfer.height_bound_thue_siegel
