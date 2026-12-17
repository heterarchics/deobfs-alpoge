module

public import Proofs.truncated_product_moment
public import Proofs.local_approximation_property
public import Proofs.product_log_bounds
public import Proofs.equivariant_map_bounds
public import Proofs.recursive_field_approximation

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace spectral_character_approximation.lattice_approximation_and_height_bounds.recursive_approximation_distance
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation spectral_character_approximation.lattice_approximation_and_height_bounds additive_combinatorics_sieve.Field.field_data_structure_field_valuation_galois

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def modify_relation_at_index {w : main_construction_data_additive_combinatorics_sieve L} (G : field_data_structure_field_valuation_galois (w.basis_poly_term 1) w.supported_by_K_only) (j : ℕ) (hj : j < G.N) : field_data_structure_field_valuation_galois (w.basis_poly_term 1) w.supported_by_K_only :=
  { G with
    R := G.sign_order_encard_bounds j
    sign_order_encard_bounds := fun i => if i = j then G.R else G.sign_order_encard_bounds i
    unit_interval_measure := by
      let J : Fin G.N := ⟨j, hj⟩
      have h := independent_family_measure.indep_equiv_map G.unit_interval_measure
        { toFun := fun t => (t.1, t.2.1, (t.2.2.2 J).1,
            fun i => (if i = J then t.2.2.1 else (t.2.2.2 i).1, (t.2.2.2 i).2))
          invFun := fun t => (t.1, t.2.1, (t.2.2.2 J).1,
            fun i => (if i = J then t.2.2.1 else (t.2.2.2 i).1, (t.2.2.2 i).2))
          left_inv := fun t => by
            rcases t with ⟨x, z, r, cubic_polynomial_log_height_main_inequality⟩
            refine Prod.ext rfl (Prod.ext rfl (Prod.ext (by simp) (funext fun i => ?_)))
            by_cases hi : i = J
            · subst hi; simp
            · simp [hi]
          right_inv := fun t => by
            rcases t with ⟨x, z, r, cubic_polynomial_log_height_main_inequality⟩
            refine Prod.ext rfl (Prod.ext rfl (Prod.ext (by simp) (funext fun i => ?_)))
            by_cases hi : i = J
            · subst hi; simp
            · simp [hi] }
      convert h using 1
      funext ω
      refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (funext fun i => ?_)))
      by_cases hi : (i : ℕ) = j
      · have h_not_mem : i = J := Fin.ext hi
        simp [hi, h_not_mem]
        rw [if_pos (show (J : ℕ) = j from rfl)]
      · have h_not_mem : i ≠ J := fun h => hi (congrArg Fin.val h)
        simp [hi, h_not_mem] }

theorem modify_preserves_property {w : main_construction_data_additive_combinatorics_sieve L} {G : field_data_structure_field_valuation_galois (w.basis_poly_term 1) w.supported_by_K_only} {c : ℕ} {sc : sieve_parameter_context} {g : Parameters} {p₀ : place_type_measure_minkowski_constructions L}
    {approximation_step_frobenius_approximation_convergence : ℕ → (L ≃ₐ[ℚ] L)} (hF : auxiliary_hypotheses_structure w G c sc g p₀ approximation_step_frobenius_approximation_convergence) (j : ℕ) (hj : j < G.N) :
    auxiliary_hypotheses_structure w (modify_relation_at_index G j hj) c sc g p₀ approximation_step_frobenius_approximation_convergence :=
  ⟨hF.beta_T_bounds, hF.p_eq_q, hF.h_vanish_2, hF.q_le_two_x, hF.card_le, hF.tendsto_bound, hF.cubic_bound_inequality_2, hF.exists_good_approximation, hF.cubic_bound_inequality_3, hF.size_le⟩

theorem distance_bound_for_modified_elements {c₀ : ℕ} {w : main_construction_data_additive_combinatorics_sieve L} {cp : ext_group_action_structure w.toExt} {p₀ : place_type_measure_minkowski_constructions L} {S : dense_embedding_data w.tomasking_structure cp p₀}
    (hR : local_approximation_property_with_shift c₀ w S) {sc : sieve_parameter_context} {g : Parameters} {approximation_step_frobenius_approximation_convergence : ℕ → (L ≃ₐ[ℚ] L)} {G : field_data_structure_field_valuation_galois (w.basis_poly_term 1) w.supported_by_K_only} {m : ℕ}
    {C : sieve_data_structure_lattice_approximation_and_height_bounds g m G.n approximation_step_frobenius_approximation_convergence (((G.q₀ : ℕ) : ℝ) * (1 - 1 / sc.T))} (hF : auxiliary_hypotheses_structure w G c₀ sc g p₀ approximation_step_frobenius_approximation_convergence) (hm : m ≤ sc.n)
    {k : ℕ} (hk : k < G.n) :
    (∀ x x' : w.W.M.F, w.good_reduction_element sc (coefficient_extraction_recursive_approximation_distance G C k) (G.optional_shift G.lambda_at_least_100 k (w.twisted_module_map 1 (G.X k))) x →
        w.good_reduction_element sc (coefficient_extraction_recursive_approximation_distance G C k) (G.optional_shift G.lambda_at_least_100 k (G.lambda_at_least_100 k)) x' →
        dist (S.base_point (g.β.toNNReal • x')) (S.base_point (g.β.toNNReal • x)) ≤ g.β / sc.T) ∧
      ∀ c' : ℤ, (c' = 0 ∨ c' = 1) → ∀ x x' : w.W.M.F,
        w.good_reduction_element sc (coefficient_extraction_recursive_approximation_distance G C k) (G.optional_shift (sequence_def w G c' G.R) k (w.twisted_module_map 1 (G.X k))) x →
        w.good_reduction_element sc (coefficient_extraction_recursive_approximation_distance G C k) (G.optional_shift (sequence_def w G c' G.R) k ((sequence_def w G c' G.R) k)) x' →
        dist (S.base_point (g.β.toNNReal • x')) (S.base_point (g.β.toNNReal • x)) ≤ g.β / sc.T := by
  classical
  obtain ⟨ring_int_embedding, hj0⟩ : ∃ j : Fin (G.n - k), (j : ℕ) = 0 := ⟨⟨0, by omega⟩, rfl⟩
  have hr : G.n - 1 - k < G.n := by omega
  have denominator_bound_bound_expression_positivity : G.n - G.option_sum_elim_to_nat k none = G.n - 1 - k + 1 := by simp only [field_data_structure_field_valuation_galois.option_sum_elim_to_nat]; omega
  have h_wronskian_commute : G.n - G.option_sum_elim_to_nat k (some (.inr ring_int_embedding)) = G.n - 1 - k := by simp only [field_data_structure_field_valuation_galois.option_sum_elim_to_nat, hj0]; omega
  have hP : ((p₀.1.P : ℕ) : ℝ) = ((G.q₀ : ℕ) : ℝ) := by rw [hF.p_eq_q]
  have wronskian_vanishing_membership : ((p₀.1.P : ℕ) : ℝ) ≤ sc.T := by rw [hP]; exact hF.q_le_two_x
  have hcard : (Fintype.card w.D : ℝ) * Fintype.card (Option (Fin k ⊕ Fin (G.n - k))) ≤ sc.T := by
    rw [Fintype.card_option, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
      show k + (G.n - k) + 1 = G.n + 1 by omega]
    have h := hF.card_le
    have hd : (0 : ℝ) ≤ Fintype.card w.D := by positivity
    push_cast
    nlinarith
  have hw1 : ∀ i, C.l (G.n - 1 - k) ≤ i → i < C.l (G.n - 1 - k) + C.Lw (G.n - 1 - k) →
      (C.S (G.n - G.option_sum_elim_to_nat k none) (approximation_step_frobenius_approximation_convergence (G.n - 1 - k))).f i =
        (C.S (G.n - G.option_sum_elim_to_nat k (some (.inr ring_int_embedding))) (approximation_step_frobenius_approximation_convergence (G.n - 1 - k))).f i + 1 := by
    intro i h1 h2
    rw [denominator_bound_bound_expression_positivity, h_wronskian_commute, C.pow_is_valid_configuration _ hr i, if_pos ⟨h1, h2⟩]
  have exists_lift_with_decomposition : ∀ i, (i < C.l (G.n - 1 - k) ∨ C.l (G.n - 1 - k) + C.Lw (G.n - 1 - k) ≤ i) →
      (C.S (G.n - G.option_sum_elim_to_nat k none) (approximation_step_frobenius_approximation_convergence (G.n - 1 - k))).f i =
        (C.S (G.n - G.option_sum_elim_to_nat k (some (.inr ring_int_embedding))) (approximation_step_frobenius_approximation_convergence (G.n - 1 - k))).f i := by
    intro i h
    rw [denominator_bound_bound_expression_positivity, h_wronskian_commute, C.pow_is_valid_configuration _ hr i, if_neg (by omega), add_zero]
  have h_ball_bound_2 : Real.exp ((C.Lw (G.n - 1 - k) : ℝ) * g.η) ≤ ((p₀.1.P : ℕ) : ℝ) * (1 - 1 / sc.T) := by
    rw [hP]; exact C.weight_formula_mid_range _ hr
  have h_remainder_5 : ∀ τ', τ' ≠ approximation_step_frobenius_approximation_convergence (G.n - 1 - k) → ∀ i,
      (C.S (G.n - G.option_sum_elim_to_nat k none) τ').f i = (C.S (G.n - G.option_sum_elim_to_nat k (some (.inr ring_int_embedding))) τ').f i := by
    intro τ' hτ' i
    rw [denominator_bound_bound_expression_positivity, h_wronskian_commute, C.frobenius_stability _ hr τ' hτ']
  have hf : ∀ (α : Option (Fin k ⊕ Fin (G.n - k)) × (L ≃ₐ[ℚ] L)) i,
      (C.S (G.n - G.option_sum_elim_to_nat k α.1) α.2).f i ≤ sc.n := fun _ _ => (C.f_eval_valuation_le_one _ _ _).trans hm
  have dual_alg_hom : p₀.1.ι (approximation_step_frobenius_approximation_convergence (G.n - 1 - k) • (0 : 𝓞 L)) = 0 := by rw [_root_.smul_zero, map_zero]
  have h_log_height_nonneg_4 : ∀ Y : product_finite_type → 𝓞 L, probability_x (fun o => w.twisted_module_map 1 (G.X k) o ≠ w.twisted_module_map 1 (G.X k) o + (0 : 𝓞 L) * Y o) ≤
      sc.τ / 4 := by
    intro Y
    rw [independent_family_measure.probability_of_false_event fun o h => h (by simp)]
    linarith [sc.tau_positive_2]
  have h_loc_x : Loc (w.twisted_module_map 1 (G.X k)) :=
    (approximation_embedding_construction.triple_decomposition G hk).1.comp (fun t => lift_vec_to_O (w.basis_poly_term 1) t.1)
  have hs_component := approximation_embedding_construction.triple_decomposition G hk
  have iota_sum_eq_j_pow : p₀.1.ι (approximation_step_frobenius_approximation_convergence (G.n - 1 - k) • ((G.s : ℕ) : 𝓞 L)) = 0 := by
    have h1 : approximation_step_frobenius_approximation_convergence (G.n - 1 - k) • ((G.s : ℕ) : 𝓞 L) = ((G.s : ℕ) : 𝓞 L) :=
      map_natCast (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) (approximation_step_frobenius_approximation_convergence (G.n - 1 - k))) G.s
    rw [h1, map_natCast, CharP.cast_eq_zero_iff (algebraic_closure_zmod p₀.1.P) (p₀.1.P : ℕ), hF.p_eq_q]
    exact dvd_pow_self _ (by have := G.e_at_least_one; omega)
  refine ⟨fun x x' hx hx' => ?_, fun c' hc' x x' hx hx' => ?_⟩
  · have field_v_shift_eq : ∀ v : product_finite_type → 𝓞 L,
        G.optional_shift G.lambda_at_least_100 k v = fun α => α.elim v fun γ => w.twisted_module_map 1 (approximation_embedding_construction.low_poly G k γ) := by
      intro v
      funext α
      rcases α with _ | a | j
      · rfl
      · exact (approximation_embedding_construction.poly_inl_inr_degree_eq G hk (.inl a)).symm
      · exact (approximation_embedding_construction.poly_inl_inr_degree_eq G hk (.inr j)).symm
    have loc_sigma_tendsto : Loc (G.lambda_at_least_100 k) := by
      rw [← G.proj_k hk.le]
      exact (G.m_k_valid_for_k_le_n hk.le).1.comp (lift_vec_to_O (w.basis_poly_term 1))
    have h_sigma_tendsto : probability_x (fun o => G.lambda_at_least_100 k o ≠ w.twisted_module_map 1 (G.X k) o +
        ((G.s : ℕ) : 𝓞 L) * w.twisted_module_map 1 (approximation_embedding_construction.low_poly G k (.inr ring_int_embedding)) o) ≤ sc.τ / 4 := by
      have e : w.twisted_module_map 1 (approximation_embedding_construction.low_poly G k (.inr ring_int_embedding)) = G.lambda_at_least_100 (k + 1) := by
        show (fun ω => lift_vec_to_O (w.basis_poly_term 1) (approximation_embedding_construction.low_poly G k (.inr ring_int_embedding) ω)) = _
        rw [approximation_embedding_construction.poly_inl_inr_degree_eq G hk]
        simp only [approximation_embedding_construction.top_index, Sum.elim_inr, hj0, add_zero, field_data_structure_field_valuation_galois.conditional_generator]
        rw [if_neg (by omega)]
      rw [e]
      exact (G.recurrence_measure_small hk).trans (degree_cardinality_bounds.card_div_u_le_tau_div_four hF)
    rw [field_v_shift_eq] at hx hx'
    rw [dist_comm]
    exact hR sc g hF.beta_T_bounds wronskian_vanishing_membership (Fin k) (Fin (G.n - k)) ring_int_embedding hcard (approximation_step_frobenius_approximation_convergence (G.n - 1 - k))
      (fun i => C.S (G.n - G.option_sum_elim_to_nat k i.1) i.2) (fun _ _ => C.phi_factorization _ _ _) hf
      (C.l (G.n - 1 - k)) (C.Lw (G.n - 1 - k)) hw1 exists_lift_with_decomposition h_ball_bound_2 h_remainder_5
      (G.modulus_exponent_shifted k) (approximation_embedding_construction.low_part_type G k) (approximation_embedding_construction.high_part_type G k) (G.X k) (approximation_embedding_construction.low G k) (approximation_embedding_construction.high G k)
      (degree_cardinality_bounds.card_le_exp_T_degree_cardinality_bounds_2 hF k) (degree_cardinality_bounds.card_le_exp_T_degree_cardinality_bounds_3 hF k) hs_component
      (approximation_embedding_construction.index_to_degree G k) (approximation_embedding_construction.low_poly G k) (approximation_embedding_construction.satisfies_approximation_embedding_construction_2 G hk) (approximation_embedding_construction.low_inl_bound G hk)
      (approximation_embedding_construction.high_inr_bound G hk) (fun γ => ⟨degree_cardinality_bounds.bound_by_T_pow_degree_cardinality_bounds_2 hF hk γ, degree_cardinality_bounds.card_D_log_le_T_degree_cardinality_bounds_2 hF hk γ⟩)
      (fun P hP => degree_cardinality_bounds.equivariant_map_mod_p_existence hF hk hP) (degree_cardinality_bounds.inr_times_T_pow_le_degree_cardinality_bounds_2 hF hk ring_int_embedding hj0) (degree_cardinality_bounds.card_D_log_G_le_T hF k)
      0 ((G.s : ℕ) : 𝓞 L) dual_alg_hom iota_sum_eq_j_pow (degree_cardinality_bounds.house_bound_by_log hF) (degree_cardinality_bounds.log_house_le_T hF hk)
      (w.twisted_module_map 1 (G.X k)) (G.lambda_at_least_100 k) h_loc_x loc_sigma_tendsto (h_log_height_nonneg_4 _) h_sigma_tendsto x x' hx hx'
  · have vS : ∀ v : product_finite_type → 𝓞 L, G.optional_shift (sequence_def w G c' G.R) k v =
        fun α => α.elim v fun γ => w.twisted_module_map 1 (approximation_embedding_construction.high_poly G c' k γ) := by
      intro v
      funext α
      rcases α with _ | a | j
      · rfl
      · exact (approximation_embedding_construction.sum_elim_eq G hc' hk (.inl a)).symm
      · exact (approximation_embedding_construction.sum_elim_eq G hc' hk (.inr j)).symm
    have C_times_plus_T_pow : sequence_def w G c' G.R k = G.small (G.scaled_R_element c') k := by
      simp only [sequence_def, if_neg (show k ≠ G.n by omega)]
      rfl
    have h_loc_condition_2 : Loc (G.small (G.scaled_R_element c') k) := by
      rw [← G.proj_small_term hc' hk]
      exact (G.small_term_valid_approx hc' hk).1.comp (lift_vec_to_O (w.basis_poly_term 1))
    have sigma_pi_zero : p₀.1.ι (approximation_step_frobenius_approximation_convergence (G.n - 1 - k) •
        (if k + 1 < G.n then G.π k else G.π k * (c' : 𝓞 L))) = 0 := by
      split_ifs
      · exact hF.h_vanish_2 k hk
      · rw [smul_mul', map_mul, hF.h_vanish_2 k hk, zero_mul]
    have h_probability_bound_2 : probability_x (fun o => G.small (G.scaled_R_element c') k o ≠ w.twisted_module_map 1 (G.X k) o +
        (if k + 1 < G.n then G.π k else G.π k * (c' : 𝓞 L)) * w.twisted_module_map 1 (approximation_embedding_construction.high_poly G c' k (.inr ring_int_embedding)) o) ≤
        sc.τ / 4 := by
      have e : w.twisted_module_map 1 (approximation_embedding_construction.high_poly G c' k (.inr ring_int_embedding)) = G.piecewise_lift_or_scaled c' k (k + 1) := by
        show (fun ω => lift_vec_to_O (w.basis_poly_term 1) (approximation_embedding_construction.high_poly G c' k (.inr ring_int_embedding) ω)) = _
        rw [approximation_embedding_construction.sum_elim_eq G hc' hk]
        simp only [approximation_embedding_construction.top_index, Sum.elim_inr, hj0, add_zero]
      rw [e]
      refine le_trans (modular_update_probability.entropy_monotone_in_event fun o h => ?_) ((G.small_element_error_bound hc' hk).trans (degree_cardinality_bounds.inv_u_le_tau_div_four hF))
      by_cases h1 : k + 1 < G.n
      · simp only [field_data_structure_field_valuation_galois.piecewise_lift_or_scaled, if_neg (show ¬ k + 1 < k by omega), if_neg (show k + 1 ≠ G.n by omega),
          if_pos h1] at h
        exact h
      · have h2 : k + 1 = G.n := by omega
        simp only [field_data_structure_field_valuation_galois.piecewise_lift_or_scaled,  if_neg (show ¬ k + 1 < k by omega), if_pos h2, if_neg h1] at h
        have e2 : G.small (G.scaled_R_element c') (k + 1) o = (c' : 𝓞 L) * lift_vec_to_O (w.basis_poly_term 1) (G.R o) := by
          simp only [field_data_structure_field_valuation_galois.small, show G.n - (k + 1) = 0 by omega, field_data_structure_field_valuation_galois.generic_lift_sequence, field_data_structure_field_valuation_galois.scaled_R_element]
        rw [e2]
        intro h'
        apply h
        rw [h']
        ring
    rw [C_times_plus_T_pow] at hx'
    rw [vS] at hx hx'
    rw [dist_comm]
    exact hR sc g hF.beta_T_bounds wronskian_vanishing_membership (Fin k) (Fin (G.n - k)) ring_int_embedding hcard (approximation_step_frobenius_approximation_convergence (G.n - 1 - k))
      (fun i => C.S (G.n - G.option_sum_elim_to_nat k i.1) i.2) (fun _ _ => C.phi_factorization _ _ _) hf
      (C.l (G.n - 1 - k)) (C.Lw (G.n - 1 - k)) hw1 exists_lift_with_decomposition h_ball_bound_2 h_remainder_5
      (G.modulus_exponent_shifted k) (approximation_embedding_construction.low_part_type G k) (approximation_embedding_construction.high_part_type G k) (G.X k) (approximation_embedding_construction.low G k) (approximation_embedding_construction.high G k)
      (degree_cardinality_bounds.card_le_exp_T_degree_cardinality_bounds_2 hF k) (degree_cardinality_bounds.card_le_exp_T_degree_cardinality_bounds_3 hF k) hs_component
      (approximation_embedding_construction.index_to_degree_ext G k) (approximation_embedding_construction.high_poly G c' k) (approximation_embedding_construction.satisfies_approximation_embedding_construction_3 G hc' hk)
      (approximation_embedding_construction.low_inl_shifted_bound G c' hk) (approximation_embedding_construction.high_inr_shifted_bound G c' hk)
      (fun γ => ⟨degree_cardinality_bounds.bound_by_T_pow_degree_cardinality_bounds_3 hF hk γ, degree_cardinality_bounds.card_D_log_le_T_degree_cardinality_bounds_3 hF hk γ⟩)
      (fun P hP => degree_cardinality_bounds.equivariant_map_mod_p_with_constant hF hc' hk hP) (degree_cardinality_bounds.inr_times_T_pow_le_degree_cardinality_bounds_3 hF hk ring_int_embedding hj0) (degree_cardinality_bounds.card_D_log_G_le_T hF k)
      0 (if k + 1 < G.n then G.π k else G.π k * (c' : 𝓞 L)) dual_alg_hom sigma_pi_zero (degree_cardinality_bounds.house_bound_by_log hF)
      (degree_cardinality_bounds.log_one_plus_house_pi_le_T hF hk hc')
      (w.twisted_module_map 1 (G.X k)) (G.small (G.scaled_R_element c') k) h_loc_x h_loc_condition_2 (h_log_height_nonneg_4 _) h_probability_bound_2 x x' hx hx'

theorem main_distance_bound_existence (c₀ : ℕ) : ∃ c : ℕ, ∀ (w : main_construction_data_additive_combinatorics_sieve L) (cp : ext_group_action_structure w.toExt) (p₀ : place_type_measure_minkowski_constructions L)
    (S : dense_embedding_data w.tomasking_structure cp p₀) (sc : sieve_parameter_context) (g : Parameters) (approximation_step_frobenius_approximation_convergence : ℕ → (L ≃ₐ[ℚ] L)) (G : field_data_structure_field_valuation_galois (w.basis_poly_term 1) w.supported_by_K_only) (m : ℕ)
    (C : sieve_data_structure_lattice_approximation_and_height_bounds g m G.n approximation_step_frobenius_approximation_convergence (((G.q₀ : ℕ) : ℝ) * (1 - 1 / sc.T))) (nat_matrix_to_real : ℕ) (B : ℝ) (ℛ : sieve_data_structure_spectral_character_approximation w sc nat_matrix_to_real B),
    1 ≤ m → m ≤ sc.n → local_approximation_property_with_shift c₀ w S → auxiliary_hypotheses_structure w G c (sieve_parameter_context.depth sc m) g p₀ approximation_step_frobenius_approximation_convergence →
    (∀ r ≤ G.n, chain_and_tails_property w sc nat_matrix_to_real B m (C.weighted_step_function r)) →
    (∀ k < G.n, is_admissible_packing w sc m (G.modulus_exponent_shifted k) ∧ is_admissible_packing w sc m (G.M k)) → ∀ k < G.n,
      (∀ x x' : w.W.M.F, w.good_reduction_element (sieve_parameter_context.depth sc m) (coefficient_extraction_recursive_approximation_distance G C k) (G.optional_shift G.lambda_at_least_100 k (w.twisted_module_map 1 (G.X k))) x →
        w.good_reduction_element (sieve_parameter_context.depth sc m) (coefficient_extraction_recursive_approximation_distance G C k) (G.optional_shift G.lambda_at_least_100 k (G.lambda_at_least_100 k)) x' →
        dist (S.base_point (g.β.toNNReal • x')) (S.base_point (g.β.toNNReal • x)) ≤ g.β / sc.T) ∧
      ∀ weakly_in_subalgebra : product_finite_type → vec_mod_q w.D (((G.q₀ : ℕ) ^ (2 * G.e * G.n) * G.R' : ℕ)), (weakly_in_subalgebra = G.R ∨ ∃ j < G.N, weakly_in_subalgebra = G.sign_order_encard_bounds j) →
      ∀ c' : ℤ, (c' = 0 ∨ c' = 1) →
        ∀ x x' : w.W.M.F, w.good_reduction_element (sieve_parameter_context.depth sc m) (coefficient_extraction_recursive_approximation_distance G C k) (G.optional_shift (sequence_def w G c' weakly_in_subalgebra) k (w.twisted_module_map 1 (G.X k))) x →
        w.good_reduction_element (sieve_parameter_context.depth sc m) (coefficient_extraction_recursive_approximation_distance G C k) (G.optional_shift (sequence_def w G c' weakly_in_subalgebra) k ((sequence_def w G c' weakly_in_subalgebra) k)) x' →
        dist (S.base_point (g.β.toNNReal • x')) (S.base_point (g.β.toNNReal • x)) ≤ g.β / sc.T := by
  refine ⟨c₀, fun w cp p₀ S sc g approximation_step_frobenius_approximation_convergence G m C nat_matrix_to_real B ℛ hm1 hmn hR hF _ _ k hk => ?_⟩
  have hdn : m ≤ (sieve_parameter_context.depth sc m).n := by
    show m ≤ max 1 (min m sc.n)
    omega
  refine ⟨(distance_bound_for_modified_elements hR (sc := sieve_parameter_context.depth sc m) (C := C) hF hdn hk).1, fun weakly_in_subalgebra mul_inv_cancel_2 c' hc' x x' hx hx' => ?_⟩
  rcases mul_inv_cancel_2 with rfl | ⟨j, hj, rfl⟩
  · exact (distance_bound_for_modified_elements hR (sc := sieve_parameter_context.depth sc m) (C := C) hF hdn hk).2 c' hc' x x' hx hx'
  · have equiv_prod_congr_e6 : ∀ α, (modify_relation_at_index G j hj).option_sum_elim_to_nat k α = G.option_sum_elim_to_nat k α := by
      intro α; rcases α with _ | a | b <;> rfl
    have e1 : coefficient_extraction_recursive_approximation_distance (modify_relation_at_index G j hj) C k = coefficient_extraction_recursive_approximation_distance G C k := by
      funext i
      obtain ⟨α, τ⟩ := i
      first
        | (rcases α with _ | a | b <;> rfl)
        | (show C.weighted_step_function ((modify_relation_at_index G j hj).n - (modify_relation_at_index G j hj).option_sum_elim_to_nat k α) τ = C.weighted_step_function (G.n - G.option_sum_elim_to_nat k α) τ
           rw [equiv_prod_congr_e6]; rfl)
    have C_times_plus_T_pow : ∀ t i, (modify_relation_at_index G j hj).generic_lift_sequence t i = G.generic_lift_sequence t i := by
      intro t i
      induction i with
      | zero => rfl
      | succ i ih =>
        rw [field_data_structure_field_valuation_galois.generic_lift_sequence, field_data_structure_field_valuation_galois.generic_lift_sequence, ih]; rfl
    have e2 : sequence_def w (modify_relation_at_index G j hj) c' (modify_relation_at_index G j hj).R = sequence_def w G c' (G.sign_order_encard_bounds j) := by
      funext i
      show (if i = G.n then w.twisted_module_map 1 (G.sign_order_encard_bounds j) else (modify_relation_at_index G j hj).generic_lift_sequence (quotient_mod_v w c' (G.sign_order_encard_bounds j)) (G.n - i)) =
        (if i = G.n then w.twisted_module_map 1 (G.sign_order_encard_bounds j) else G.generic_lift_sequence (quotient_mod_v w c' (G.sign_order_encard_bounds j)) (G.n - i))
      rw [C_times_plus_T_pow]
    have eval_rename_sum_inr_eq_aeval_map : (modify_relation_at_index G j hj).X k = G.X k := rfl
    have bounded_rational_projection_from_linear_map : ∀ v x, (modify_relation_at_index G j hj).optional_shift v k x = G.optional_shift v k x := by
      intro v x; funext α; rcases α with _ | a | b <;> rfl
    have h := (distance_bound_for_modified_elements hR (sc := sieve_parameter_context.depth sc m) (G := modify_relation_at_index G j hj) (C := C) (modify_preserves_property hF j hj) hdn hk).2 c' hc'
    rw [← e2, ← eval_rename_sum_inr_eq_aeval_map, ← bounded_rational_projection_from_linear_map, ← e1] at hx
    rw [← e2, ← bounded_rational_projection_from_linear_map, ← e1] at hx'
    exact h x x' hx hx'

end spectral_character_approximation.lattice_approximation_and_height_bounds.recursive_approximation_distance
