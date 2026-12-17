module
public import Proofs.field_element_construction
public import Proofs.galois_approximation_props
public import Proofs.field_data_coefficient_formula
public import Proofs.parameter_log_power_bounds
public import Proofs.field_sieve_embedding

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_data_structure_field_valuation_galois
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field.field_galois_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : field_data_structure_field_valuation_galois b c)

def option_sum_elim_to_nat (k : ℕ) : Option (Fin k ⊕ Fin (G.n - k)) → ℕ
  | none => k
  | some (.inl a) => a
  | some (.inr b) => k + 1 + b

def truncation_index_map {g : Parameters} {n : ℕ} {τ₀ τ₁ : L ≃ₐ[ℚ] L} {ϑ : ℝ} (C : chain_of_boxes g n G.n τ₀ τ₁ ϑ) (k : ℕ) :
    Option (Fin k ⊕ Fin (G.n - k)) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0 :=
  fun i => (C.S (G.n - G.option_sum_elim_to_nat k i.1) i.2).iterative_join

def field_v_shift (k : ℕ) (v : saturation_set → 𝓞 L) : Option (Fin k ⊕ Fin (G.n - k)) → saturation_set → 𝓞 L :=
  fun α => α.elim v fun β => G.conditional_generator k (G.option_sum_elim_to_nat k (some β))

def field_v_shift_with_c (c₀ : ℤ) (k : ℕ) (v : saturation_set → 𝓞 L) : Option (Fin k ⊕ Fin (G.n - k)) → saturation_set → 𝓞 L :=
  fun α => α.elim v fun β => G.piecewise_lift_or_scaled c₀ k (G.option_sum_elim_to_nat k (some β))

theorem field_main_existence_recursive_approximation (hR : additive_combinatorics_sieve.Field.field_galois_approximation.local_uniqueness_property L) : ∃ c : ℕ, ∀ (w : additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve L) (sc : sieve_parameter_context) (g : Parameters) (p₀ : transcendental_witness L)
    (τ₀ τ₁ : L ≃ₐ[ℚ] L) (G : field_data_structure_field_valuation_galois (w.ext_galois_basis 1) w.supported_by_K_only)
    (C : chain_of_boxes g sc.n G.n τ₀ τ₁ (((G.q₀ : ℕ) : ℝ) * (1 - 1 / sc.T))) (G₀ e₀ ε₀ : ℝ),
    G.parameter_constraints_modular_lift_approximations w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀ → ∀ k < G.n,
    (∀ x x' : w.W.M.F, w.good_reduction_element sc (G.truncation_index_map C k) (G.field_v_shift k (w.twisted_module_map 1 (G.X k))) x →
      w.good_reduction_element sc (G.truncation_index_map C k) (G.field_v_shift k (G.tower_one_lower_bound k)) x' →
      dist ((w.valuation_subring_from_prime_ideal_valuation_galois_descent p₀).nonunit_iff_valuation_lt_one (g.β.toNNReal • x')) ((w.valuation_subring_from_prime_ideal_valuation_galois_descent p₀).nonunit_iff_valuation_lt_one (g.β.toNNReal • x)) ≤ g.β / sc.T) ∧
    ∀ c' : ℤ, (c' = 0 ∨ c' = 1) →
    ∀ x x' : w.W.M.F, w.good_reduction_element sc (G.truncation_index_map C k) (G.field_v_shift_with_c c' k (w.twisted_module_map 1 (G.X k))) x →
      w.good_reduction_element sc (G.truncation_index_map C k) (G.field_v_shift_with_c c' k (G.small (G.scaled_R_element c') k)) x' →
      dist ((w.valuation_subring_from_prime_ideal_valuation_galois_descent p₀).nonunit_iff_valuation_lt_one (g.β.toNNReal • x')) ((w.valuation_subring_from_prime_ideal_valuation_galois_descent p₀).nonunit_iff_valuation_lt_one (g.β.toNNReal • x)) ≤ g.β / sc.T := by
  classical
  obtain ⟨c₀, H⟩ := hR
  refine ⟨c₀, fun w sc g p₀ τ₀ τ₁ G C G₀ e₀ ε₀ hF k hk => ?_⟩
  obtain ⟨ring_int_embedding, hj0⟩ : ∃ j : Fin (G.n - k), (j : ℕ) = 0 := ⟨⟨0, by omega⟩, rfl⟩
  have hr : G.n - 1 - k < G.n := by omega
  have denominator_bound_bound_expression_positivity : G.n - G.option_sum_elim_to_nat k none = G.n - 1 - k + 1 := by simp only [option_sum_elim_to_nat]; omega
  have h_wronskian_commute : G.n - G.option_sum_elim_to_nat k (some (.inr ring_int_embedding)) = G.n - 1 - k := by simp only [option_sum_elim_to_nat, hj0]; omega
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
      (C.S (G.n - G.option_sum_elim_to_nat k none) (field_aut_switch G.n τ₀ τ₁ (G.n - 1 - k))).f i =
        (C.S (G.n - G.option_sum_elim_to_nat k (some (.inr ring_int_embedding))) (field_aut_switch G.n τ₀ τ₁ (G.n - 1 - k))).f i + 1 := by
    intro i h1 h2
    rw [denominator_bound_bound_expression_positivity, h_wronskian_commute, C.pow_is_valid_configuration _ hr i, if_pos ⟨h1, h2⟩]
  have exists_lift_with_decomposition : ∀ i, (i < C.l (G.n - 1 - k) ∨ C.l (G.n - 1 - k) + C.Lw (G.n - 1 - k) ≤ i) →
      (C.S (G.n - G.option_sum_elim_to_nat k none) (field_aut_switch G.n τ₀ τ₁ (G.n - 1 - k))).f i =
        (C.S (G.n - G.option_sum_elim_to_nat k (some (.inr ring_int_embedding))) (field_aut_switch G.n τ₀ τ₁ (G.n - 1 - k))).f i := by
    intro i h
    rw [denominator_bound_bound_expression_positivity, h_wronskian_commute, C.pow_is_valid_configuration _ hr i, if_neg (by omega), add_zero]
  have h_ball_bound_2 : Real.exp ((C.Lw (G.n - 1 - k) : ℝ) * g.η) ≤ ((p₀.1.P : ℕ) : ℝ) * (1 - 1 / sc.T) := by
    rw [hP]; exact C.weight_formula_mid_range _ hr
  have h_remainder_8 : ∀ τ', τ' ≠ field_aut_switch G.n τ₀ τ₁ (G.n - 1 - k) → ∀ i,
      (C.S (G.n - G.option_sum_elim_to_nat k none) τ').f i = (C.S (G.n - G.option_sum_elim_to_nat k (some (.inr ring_int_embedding))) τ').f i := by
    intro τ' hτ' i
    rw [denominator_bound_bound_expression_positivity, h_wronskian_commute, C.frobenius_stability _ hr τ' hτ']
  have dual_alg_hom : p₀.1.ι (field_aut_switch G.n τ₀ τ₁ (G.n - 1 - k) • (0 : 𝓞 L)) = 0 := by rw [_root_.smul_zero, map_zero]
  have h_log_height_nonneg_3 : ∀ Y : saturation_set → 𝓞 L, probability_x (fun o => w.twisted_module_map 1 (G.X k) o ≠ w.twisted_module_map 1 (G.X k) o + (0 : 𝓞 L) * Y o) ≤
      sc.τ / 4 := by
    intro Y
    rw [independent_family_measure.probability_of_false_event fun o h => h (by simp)]
    linarith [sc.tau_positive]
  have h_loc_x : Loc (w.twisted_module_map 1 (G.X k)) :=
    (approximation_embedding_construction.triple_decomposition G hk).1.comp (fun t => inv_apply_2 (w.ext_galois_basis 1) t.1)
  have hs_component := approximation_embedding_construction.triple_decomposition G hk
  have iota_sum_eq_j_pow : p₀.1.ι (field_aut_switch G.n τ₀ τ₁ (G.n - 1 - k) • ((G.s : ℕ) : 𝓞 L)) = 0 := by
    have h1 : field_aut_switch G.n τ₀ τ₁ (G.n - 1 - k) • ((G.s : ℕ) : 𝓞 L) = ((G.s : ℕ) : 𝓞 L) :=
      map_natCast (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) (field_aut_switch G.n τ₀ τ₁ (G.n - 1 - k))) G.s
    rw [h1, map_natCast, CharP.cast_eq_zero_iff (algebraic_closure_zmod p₀.1.P) (p₀.1.P : ℕ), hF.p_eq_q]
    exact dvd_pow_self _ (by have := G.e_at_least_one; omega)
  refine ⟨fun x x' hx hx' => ?_, fun c' hc' x x' hx hx' => ?_⟩
  · have field_v_shift_eq : ∀ v : saturation_set → 𝓞 L, G.field_v_shift k v = fun α => α.elim v fun γ => w.twisted_module_map 1 (approximation_embedding_construction.low_poly G k γ) := by
      intro v
      funext α
      rcases α with _ | a | j
      · rfl
      · exact (approximation_embedding_construction.poly_inl_inr_degree_eq G hk (.inl a)).symm
      · exact (approximation_embedding_construction.poly_inl_inr_degree_eq G hk (.inr j)).symm
    have loc_sigma_tendsto : Loc (G.tower_one_lower_bound k) := by
      rw [← G.proj_k hk.le]
      exact (G.m_k_valid_for_k_le_n hk.le).1.comp (inv_apply_2 (w.ext_galois_basis 1))
    have h_sigma_tendsto : probability_x (fun o => G.tower_one_lower_bound k o ≠ w.twisted_module_map 1 (G.X k) o +
        ((G.s : ℕ) : 𝓞 L) * w.twisted_module_map 1 (approximation_embedding_construction.low_poly G k (.inr ring_int_embedding)) o) ≤ sc.τ / 4 := by
      have e : w.twisted_module_map 1 (approximation_embedding_construction.low_poly G k (.inr ring_int_embedding)) = G.tower_one_lower_bound (k + 1) := by
        show (fun ω => inv_apply_2 (w.ext_galois_basis 1) (approximation_embedding_construction.low_poly G k (.inr ring_int_embedding) ω)) = _
        rw [approximation_embedding_construction.poly_inl_inr_degree_eq G hk]
        simp only [approximation_embedding_construction.property_R_monotone_with_params, Sum.elim_inr, hj0, add_zero, field_data_structure_field_valuation_galois.conditional_generator]
        rw [if_neg (by omega)]
      rw [e]
      exact (G.recurrence_measure_small hk).trans (approximation_embedding_construction.card_D_div_u_le_tau_over_4 hF)
    rw [field_v_shift_eq] at hx hx'
    rw [dist_comm]
    exact H w sc g hF.jacobian_u_bound_exp p₀ wronskian_vanishing_membership (Fin k) (Fin (G.n - k)) ring_int_embedding hcard (field_aut_switch G.n τ₀ τ₁ (G.n - 1 - k))
      (fun i => C.S (G.n - G.option_sum_elim_to_nat k i.1) i.2) (fun _ _ => C.germ_limit_hom_eq_iff_eventually _ _ _) (fun _ _ => C.f_eval_valuation_le_one _ _ _)
      (C.l (G.n - 1 - k)) (C.Lw (G.n - 1 - k)) hw1 exists_lift_with_decomposition h_ball_bound_2 h_remainder_8
      (G.modulus_exponent_shifted k) (approximation_embedding_construction.low_part_type G k) (approximation_embedding_construction.high_part_type G k) (G.X k) (approximation_embedding_construction.low G k) (approximation_embedding_construction.high G k)
      (approximation_embedding_construction.card_le_exp_T_approximation_embedding_construction_2 hF k) (approximation_embedding_construction.card_le_exp_T_approximation_embedding_construction_3 hF k) hs_component
      (approximation_embedding_construction.index_to_degree G k) (approximation_embedding_construction.low_poly G k) (approximation_embedding_construction.satisfies_approximation_embedding_construction_2 G hk) (approximation_embedding_construction.low_inl_bound G hk)
      (approximation_embedding_construction.high_inr_bound G hk) (fun γ => ⟨approximation_embedding_construction.Y_pow_n_times_T_pow_c_le_approximation_embedding_construction_2 hF hk γ, approximation_embedding_construction.card_D_log_le_T_approximation_embedding_construction_2 hF hk γ⟩)
      (fun P hP => approximation_embedding_construction.exists_approximation_via_embedding hF hk hP) (approximation_embedding_construction.inr_zero_times_T_pow_c_le_G_approximation_embedding_construction_2 hF hk ring_int_embedding hj0) (approximation_embedding_construction.card_D_log_G_le_T hF k)
      0 ((G.s : ℕ) : 𝓞 L) dual_alg_hom iota_sum_eq_j_pow (approximation_embedding_construction.house_bound_by_log hF) (approximation_embedding_construction.log_one_plus_house_le_T hF hk)
      (w.twisted_module_map 1 (G.X k)) (G.tower_one_lower_bound k) h_loc_x loc_sigma_tendsto (h_log_height_nonneg_3 _) h_sigma_tendsto x x' hx hx'
  · have vS : ∀ v : saturation_set → 𝓞 L, G.field_v_shift_with_c c' k v =
        fun α => α.elim v fun γ => w.twisted_module_map 1 (approximation_embedding_construction.high_poly G c' k γ) := by
      intro v
      funext α
      rcases α with _ | a | j
      · rfl
      · exact (approximation_embedding_construction.sum_elim_eq G hc' hk (.inl a)).symm
      · exact (approximation_embedding_construction.sum_elim_eq G hc' hk (.inr j)).symm
    have h_loc_condition : Loc (G.small (G.scaled_R_element c') k) := by
      rw [← G.proj_small_term hc' hk]
      exact (G.small_term_valid_approx hc' hk).1.comp (inv_apply_2 (w.ext_galois_basis 1))
    have sigma_pi_zero : p₀.1.ι (field_aut_switch G.n τ₀ τ₁ (G.n - 1 - k) •
        (if k + 1 < G.n then G.π k else G.π k * (c' : 𝓞 L))) = 0 := by
      split_ifs
      · exact hF.h_vanish_2 k hk
      · rw [smul_mul', map_mul, hF.h_vanish_2 k hk, zero_mul]
    have h_probability_bound : probability_x (fun o => G.small (G.scaled_R_element c') k o ≠ w.twisted_module_map 1 (G.X k) o +
        (if k + 1 < G.n then G.π k else G.π k * (c' : 𝓞 L)) * w.twisted_module_map 1 (approximation_embedding_construction.high_poly G c' k (.inr ring_int_embedding)) o) ≤
        sc.τ / 4 := by
      have e : w.twisted_module_map 1 (approximation_embedding_construction.high_poly G c' k (.inr ring_int_embedding)) = G.piecewise_lift_or_scaled c' k (k + 1) := by
        show (fun ω => inv_apply_2 (w.ext_galois_basis 1) (approximation_embedding_construction.high_poly G c' k (.inr ring_int_embedding) ω)) = _
        rw [approximation_embedding_construction.sum_elim_eq G hc' hk]
        simp only [approximation_embedding_construction.property_R_monotone_with_params, Sum.elim_inr, hj0, add_zero]
      rw [e]
      refine le_trans (modular_update_probability.density_monotone_equidistribution_zeta_properties_3 fun o h => ?_) ((G.small_element_error_bound hc' hk).trans (approximation_embedding_construction.one_div_u_le_tau_over_4 hF))
      by_cases h1 : k + 1 < G.n
      · simp only [field_data_structure_field_valuation_galois.piecewise_lift_or_scaled, if_neg (show ¬ k + 1 < k by omega), if_neg (show k + 1 ≠ G.n by omega),
          if_pos h1] at h
        exact h
      · have h2 : k + 1 = G.n := by omega
        simp only [field_data_structure_field_valuation_galois.piecewise_lift_or_scaled,  if_neg (show ¬ k + 1 < k by omega), if_pos h2, if_neg h1] at h
        have e2 : G.small (G.scaled_R_element c') (k + 1) o = (c' : 𝓞 L) * inv_apply_2 (w.ext_galois_basis 1) (G.R o) := by
          simp only [field_data_structure_field_valuation_galois.small, show G.n - (k + 1) = 0 by omega, field_data_structure_field_valuation_galois.generic_lift_sequence, field_data_structure_field_valuation_galois.scaled_R_element]
        rw [e2]
        intro h'
        apply h
        rw [h']
        ring
    rw [vS] at hx hx'
    rw [dist_comm]
    exact H w sc g hF.jacobian_u_bound_exp p₀ wronskian_vanishing_membership (Fin k) (Fin (G.n - k)) ring_int_embedding hcard (field_aut_switch G.n τ₀ τ₁ (G.n - 1 - k))
      (fun i => C.S (G.n - G.option_sum_elim_to_nat k i.1) i.2) (fun _ _ => C.germ_limit_hom_eq_iff_eventually _ _ _) (fun _ _ => C.f_eval_valuation_le_one _ _ _)
      (C.l (G.n - 1 - k)) (C.Lw (G.n - 1 - k)) hw1 exists_lift_with_decomposition h_ball_bound_2 h_remainder_8
      (G.modulus_exponent_shifted k) (approximation_embedding_construction.low_part_type G k) (approximation_embedding_construction.high_part_type G k) (G.X k) (approximation_embedding_construction.low G k) (approximation_embedding_construction.high G k)
      (approximation_embedding_construction.card_le_exp_T_approximation_embedding_construction_2 hF k) (approximation_embedding_construction.card_le_exp_T_approximation_embedding_construction_3 hF k) hs_component
      (approximation_embedding_construction.index_to_degree_ext G k) (approximation_embedding_construction.high_poly G c' k) (approximation_embedding_construction.satisfies_approximation_embedding_construction_3 G hc' hk) (approximation_embedding_construction.low_inl_shifted_bound G c' hk)
      (approximation_embedding_construction.high_inr_shifted_bound G c' hk)
      (fun γ => ⟨approximation_embedding_construction.Y_pow_n_times_T_pow_c_le_approximation_embedding_construction_3 hF hk γ, approximation_embedding_construction.card_D_log_le_T_approximation_embedding_construction_3 hF hk γ⟩)
      (fun P hP => approximation_embedding_construction.exists_approximation_via_embedding_with_c0 hF hc' hk hP) (approximation_embedding_construction.inr_zero_times_T_pow_c_le_G_approximation_embedding_construction_3 hF hk ring_int_embedding hj0) (approximation_embedding_construction.card_D_log_G_le_T hF k)
      0 (if k + 1 < G.n then G.π k else G.π k * (c' : 𝓞 L)) dual_alg_hom sigma_pi_zero (approximation_embedding_construction.house_bound_by_log hF)
      (approximation_embedding_construction.log_one_plus_house_pi_le_T hF hk hc')
      (w.twisted_module_map 1 (G.X k)) (G.small (G.scaled_R_element c') k) h_loc_x h_loc_condition (h_log_height_nonneg_3 _) h_probability_bound x x' hx hx'

end additive_combinatorics_sieve.Field.field_data_structure_field_valuation_galois
