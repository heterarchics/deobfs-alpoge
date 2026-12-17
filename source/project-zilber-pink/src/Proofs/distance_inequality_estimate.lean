module
public import Proofs.galois_twist_approximation
public import Proofs.zmod_valuation_decomposition
public import Proofs.finset_update_patching
public import Proofs.evaluation_extension_indep
public import Proofs.swap_invariance_inner_product
public import Proofs.norm_coverage_condition
public import Proofs.galois_approximation_props

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem main_inequality_estimate_main_existence_theorem (hH : uniform_nonempty_property L) :
    ∃ c₀ : ℕ, 1000 ≤ c₀ ∧ ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : main_construction_data_additive_combinatorics_sieve L) (sc : sieve_parameter_context) (g : Parameters) (r_val : ℝ) (σ : L ≃ₐ[ℚ] L) (p : transcendental_witness L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : field_data_structure_main_existence_theorem w c cF sc g r_val σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (algebraic_closure_Q_in_C : ν → ℕ) [∀ γ, NeZero (algebraic_closure_Q_in_C γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (delta_mul_preserves_relation : ℝ) (Λ : w.compatible_family_truncated_gauge_approximation sc ν algebraic_closure_Q_in_C a delta_mul_preserves_relation), delta_mul_preserves_relation ≤ (sc.T ^ 5)⁻¹ →
      K.bounded_family_condition algebraic_closure_Q_in_C a → (Fintype.card ν : ℝ) ≤ r_val ^ 4 →
    ∀ X : ∀ γ, saturation_set → uniform_ball w.D (algebraic_closure_Q_in_C γ), proper_analytic_action_data (fun o γ => X γ o) → p_adic_norm_formula (Λ.scaled_y0 X) ^ 2 ≤ r_val ^ 6 →
    ∀ (pos amf_construction : κ → ν), Function.Injective pos → Function.Injective amf_construction → (∀ α β, pos α ≠ amf_construction β) →
      (∀ α, Λ.part (amf_construction α) = 0) →
    ∀ s : ℕ, prime_ideal_degree p ∣ s → (∀ α, s ∣ algebraic_closure_Q_in_C (pos α) ∧ s ∣ algebraic_closure_Q_in_C (amf_construction α)) →
    ∀ (hpos : ∀ α, K.weak_norm_condition (algebraic_closure_Q_in_C (pos α))) (hft : ∀ α, K.weak_norm_condition (algebraic_closure_Q_in_C (amf_construction α))),
      (∀ α, K.weak_norm_condition (algebraic_closure_Q_in_C (pos α) / s)) → (∀ α, ((algebraic_closure_Q_in_C (pos α) / s : ℕ) : ℝ) * K.Γ ≤ 2 * algebraic_closure_Q_in_C (amf_construction α)) →
      (∀ α, (algebraic_closure_Q_in_C (amf_construction α) : ℝ) * K.Γ ≤ algebraic_closure_Q_in_C (pos α)) →
    ∀ (ω : ℕ) [NeZero ω] (W : κ → saturation_set → uniform_ball w.D ω),
      proper_analytic_action_data (fun o => ((fun γ => X γ o), (fun α => W α o))) → s ∣ ω →
      (∀ α, (Fintype.card w.D : ℝ) * ω ≤ sc.τ * algebraic_closure_Q_in_C (pos α) / 4) →
      fin_sum_inclusion (w.field_map p (Λ.scaled_y0 X)) (w.field_map p (K.U.combine_2 (fun α => algebraic_closure_Q_in_C (amf_construction α)) (K.weak_norm_gives_coverage hft) fun α => X (amf_construction α))) ≤
        fin_sum_inclusion (w.field_map p (K.U.combine_2 (fun α => algebraic_closure_Q_in_C (pos α)) (K.weak_norm_gives_coverage hpos) fun α => X (pos α)))
                           (w.field_map p (Λ.scaled_y0 (extend_family_by_positions w X pos W))) +
          2 * Fintype.card κ * (4 * sc.T ^ (-9 : ℤ)) * p_adic_norm_formula (w.field_map p (Λ.scaled_y0 X)) := by
  obtain ⟨c₂, hc₂⟩ := finset_update_and_approximation.main_approximation_bound_finset_update_and_approximation hH
  refine ⟨max c₂ 1000, le_max_right _ _, ?_⟩
  intro c hc cF hcF w sc g r_val σ p κ _ _ K ν _ _ algebraic_closure_Q_in_C _ a delta_mul_preserves_relation Λ _ _ _ X hX _ pos amf_construction h_norm_positive locally_finite_type hdisj house_zero_eq_zero_house_function_and_theta_polynomials s hPs
    hs hpos hft theta_nonvanishing h_galois_stabilizer_bound h_applied_11 ω _ W h_ratio_le h_minor_smul _
  haveI : ∀ α, NeZero (algebraic_closure_Q_in_C (pos α) / s) := fun α => ⟨(theta_nonvanishing α).1⟩
  obtain ⟨X₀, Z, h_x_nonneg, h_decomp_bound, bilinear_sum_eq, hpr⟩ := finset_update_and_approximation.decomposition_with_valuation_bound w algebraic_closure_Q_in_C X pos amf_construction h_norm_positive locally_finite_type hdisj s hs ω W h_ratio_le h_minor_smul
  have hconj := finset_update_and_approximation.evaluation_independence_of_extension K Λ X hX amf_construction locally_finite_type house_zero_eq_zero_house_function_and_theta_polynomials hft X₀ h_x_nonneg
  have hshift := finset_update_and_approximation.swap_invariance_finset_update_and_approximation K Λ X pos h_norm_positive hpos ω W h_ratio_le
  have hc' : c₂ ≤ c := le_trans (le_max_left _ _) hc
  have galois_stabilizer_ratio : ∀ α, algebraic_closure_Q_in_C (pos α) / s * K.Γ ≤ 2 * algebraic_closure_Q_in_C (amf_construction α) := fun α => by exact_mod_cast h_galois_stabilizer_bound α
  have hT : sc.T = r_val ^ 30 := K.T_eq
  have h_hundred_le : (100 : ℝ) ≤ r_val := K.h_lower_bound_17
  have term_kzinvj : g.β⁻¹ ≤ sc.τ := K.jacobian_u_bound_exp.1.1.2
  have h_bound_114 : sc.T ^ c ≤ g.β := K.jacobian_u_bound_exp.1.2.2.2.1
  have analytic_approx_3 : (1 : ℝ) ≤ sc.T := by rw [hT]; exact one_le_pow₀ (by linarith)
  have one_le_exp_beta : (1 : ℝ) ≤ g.β := (one_le_pow₀ analytic_approx_3).trans h_bound_114
  have hP2 : 2 ≤ prime_ideal_degree p := p.1.P.2.two_le
  have hd : (Fintype.card w.D : ℝ) ≤ r_val := by
    have h2 : (Fintype.card w.D : ℝ) < 2 ^ Fintype.card w.D := by exact_mod_cast Nat.lt_two_pow_self
    have h3 : (2 : ℝ) ^ Fintype.card w.D ≤ (prime_ideal_degree p : ℝ) ^ Fintype.card w.D :=
      pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hP2) _
    linarith [K.valuation_nonneg_pow_valuation_int_part_algebraic_laws]
  have hΓ : (g.β * r_val) ^ 3 ≤ (K.Γ : ℝ) := K.cubic_bound_8
  have hτ : ∀ α, Fintype.card w.D * (algebraic_closure_Q_in_C (amf_construction α) : ℝ) / algebraic_closure_Q_in_C (pos α) ≤ sc.τ / 4 := by
    intro α
    have hq : (0 : ℝ) < algebraic_closure_Q_in_C (pos α) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have h_f_ne_zero_2 : (0 : ℝ) ≤ algebraic_closure_Q_in_C (amf_construction α) := by positivity
    rw [div_le_iff₀ hq]
    have beta_in_t : g.β * r_val ≥ 100 := by nlinarith
    have h_poly_ineq_2 : (g.β * r_val) ^ 3 ≥ 4 * g.β * r_val := by
      have : (g.β * r_val) ^ 3 = (g.β * r_val) * (g.β * r_val) ^ 2 := by ring
      nlinarith [mul_pos (by linarith : (0:ℝ) < g.β) (by linarith : (0:ℝ) < r_val)]
    have hτ' : 4 * r_val ≤ sc.τ * K.Γ := by
      have h1 : (g.β : ℝ)⁻¹ * (4 * g.β * r_val) = 4 * r_val := by field_simp
      have h2 : (g.β : ℝ)⁻¹ * (4 * g.β * r_val) ≤ sc.τ * K.Γ :=
        mul_le_mul term_kzinvj (h_poly_ineq_2.le.trans hΓ) (by positivity) (by linarith [inv_pos.mpr (by linarith : (0:ℝ) < g.β)])
      linarith
    have v_le_bound_expr := h_applied_11 α
    have g_nonzero_tau : 0 ≤ sc.τ := le_trans (by positivity) term_kzinvj
    nlinarith [mul_le_mul_of_nonneg_left v_le_bound_expr g_nonzero_tau, mul_le_mul_of_nonneg_right hd h_f_ne_zero_2]
  have h_destructured_4 : ∀ α, probability_x (fun o => w.twisted_module_map 1 (finset_update_and_approximation.compose_shifted_family w X pos W α) o ≠
      w.twisted_module_map 1 (X₀ α) o + (s : 𝓞 L) * w.twisted_module_map 1 (Z α) o) ≤ sc.τ / 4 := fun α => (hpr α).trans (hτ α)
  have hchain : dist (w.field_map p (K.U.combine_2 (fun α => algebraic_closure_Q_in_C (pos α)) (K.weak_norm_gives_coverage hpos) (finset_update_and_approximation.compose_shifted_family w X pos W)))
      (w.field_map p (K.U.combine_2 (fun α => algebraic_closure_Q_in_C (amf_construction α)) (K.weak_norm_gives_coverage hft) X₀)) ≤
      Fintype.card κ * (2 * (4 * sc.T ^ (-9 : ℤ))) := by
    rcases isEmpty_or_nonempty κ with hκ | ⟨⟨α₁⟩⟩
    · refine hc₂ c hc' cF w sc g r_val σ p κ K (fun α => algebraic_closure_Q_in_C (amf_construction α)) (fun α => algebraic_closure_Q_in_C (pos α)) hft hpos X₀
        (finset_update_and_approximation.compose_shifted_family w X pos W) (fun α => algebraic_closure_Q_in_C (pos α) / s) Z theta_nonvanishing galois_stabilizer_ratio h_decomp_bound bilinear_sum_eq 0 ?_ ?_ ?_
      · rw [K.frob, map_zero, zero_pow (NeZero.ne _)]
      · have : NumberField.house ((0 : 𝓞 L) : L) = 0 := by simp [NumberField.house]
        rw [this]; simp; positivity
      · intro α; exact (hκ.false α).elim
    · refine hc₂ c hc' cF w sc g r_val σ p κ K (fun α => algebraic_closure_Q_in_C (amf_construction α)) (fun α => algebraic_closure_Q_in_C (pos α)) hft hpos X₀
        (finset_update_and_approximation.compose_shifted_family w X pos W) (fun α => algebraic_closure_Q_in_C (pos α) / s) Z theta_nonvanishing galois_stabilizer_ratio h_decomp_bound bilinear_sum_eq (s : 𝓞 L) ?_ ?_ h_destructured_4
      · rw [K.frob, map_natCast, (CharP.cast_eq_zero_iff (algebraic_closure_zmod p.1.P) (p.1.P : ℕ) s).mpr hPs]
        exact zero_pow (by omega)
      · have h1 : NumberField.house (((s : 𝓞 L) : L)) ≤ s := by
          have e1 : ((s : 𝓞 L) : L) = (s : L) * 1 := by simp
          have e2 : NumberField.house (1 : L) = 1 := by simpa using NumberField.house_pow (1 : L) 0
          rw [e1, NumberField.house_nat_mul, e2, mul_one]
        have hsq : s ≤ algebraic_closure_Q_in_C (pos α₁) := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne _)) (hs α₁).1
        have integral_valued_implies_bounded_denominator : (1 : ℝ) ≤ algebraic_closure_Q_in_C (pos α₁) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
        have moller_column_decomposition : (1 : ℝ) ≤ Fintype.card w.D := by
          have : Nonempty w.D := (w.ext_galois_basis 1).index_nonempty
          exact_mod_cast Fintype.card_pos
        have h_log_inverse_eq : Real.log (algebraic_closure_Q_in_C (pos α₁)) ≤ r_val := by
          have h0 : 0 ≤ Real.log (algebraic_closure_Q_in_C (pos α₁)) := Real.log_nonneg integral_valued_implies_bounded_denominator
          nlinarith [(hpos α₁).2.2]
        have hle : 1 + NumberField.house (((s : 𝓞 L) : L)) ≤ 2 * algebraic_closure_Q_in_C (pos α₁) := by
          have : (s : ℝ) ≤ algebraic_closure_Q_in_C (pos α₁) := by exact_mod_cast hsq
          linarith
        have pow_pow_pos : 0 < 1 + NumberField.house (((s : 𝓞 L) : L)) := by
          linarith [NumberField.house_nonneg (((s : 𝓞 L) : L))]
        calc Real.log (1 + NumberField.house (((s : 𝓞 L) : L))) ≤ Real.log (2 * algebraic_closure_Q_in_C (pos α₁)) :=
              Real.log_le_log pow_pow_pos hle
          _ = Real.log 2 + Real.log (algebraic_closure_Q_in_C (pos α₁)) := Real.log_mul (by norm_num) (by linarith)
          _ ≤ 1 + r_val := by linarith [Real.log_two_lt_d9]
          _ ≤ sc.T ^ 2 := by
              have antitone_bound : (r_val ^ 30) ^ 2 = r_val ^ 60 := by ring
              rw [hT, antitone_bound]
              have : r_val ≤ r_val ^ 60 := le_self_pow₀ (by linarith) (by norm_num)
              have : 1 + r_val ≤ r_val ^ 2 := by nlinarith
              have : r_val ^ 2 ≤ r_val ^ 60 := pow_le_pow_right₀ (by linarith) (by norm_num)
              linarith
  rw [hconj, hshift, hermitian_trace_form_symmetric _ (w.field_map p (Λ.scaled_y0 X))]
  have hab := cross_inner_product_approx (w.field_map p (Λ.scaled_y0 X)) (w.field_map p (K.U.combine_2 (fun α => algebraic_closure_Q_in_C (amf_construction α)) (K.weak_norm_gives_coverage hft) X₀))
    (w.field_map p (K.U.combine_2 (fun α => algebraic_closure_Q_in_C (pos α)) (K.weak_norm_gives_coverage hpos) (finset_update_and_approximation.compose_shifted_family w X pos W)))
  rw [dist_comm] at hab
  have hn : 0 ≤ p_adic_norm_formula (w.field_map p (Λ.scaled_y0 X)) := dist_nonneg
  have h3 := mul_le_mul_of_nonneg_left hchain hn
  have h4 := (abs_le.mp hab).2
  nlinarith

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem
