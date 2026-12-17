module
public import Proofs.field_structure_predicates

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_structure_main_convergence.galois_orthogonality_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_structure_main_convergence

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem lift_ambient_reindex : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : main_construction_data_additive_combinatorics_sieve L) (sc : sieve_parameter_context) (g : Parameters) (r_val : ℝ) (σ : L ≃ₐ[ℚ] L) (p : transcendental_witness L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : field_data_structure_main_existence_theorem w c cF sc g r_val σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (algebraic_closure_Q_in_C : ν → ℕ) [∀ γ, NeZero (algebraic_closure_Q_in_C γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (delta_mul_preserves_relation : ℝ) (Λ : w.compatible_family_truncated_gauge_approximation sc ν algebraic_closure_Q_in_C a delta_mul_preserves_relation)
      (X : ∀ γ, saturation_set → uniform_ball w.D (algebraic_closure_Q_in_C γ)) (pos : κ → ν) (ω : ℕ) [NeZero ω] (W : κ → saturation_set → uniform_ball w.D ω),
      field_structure_predicates K algebraic_closure_Q_in_C a Λ X pos ω W →
    w.monotone_predicate_le sc.ω ∧ w.supported_by_K_only ≤ sc.T ∧ (1 : ℝ) < sc.lo ∧ Loc (fun o α => W α o) ∧ proper_analytic_action_data (fun o α => W α o) ∧
      Real.log (Fintype.card (κ → uniform_ball w.D ω)) ≤ sc.G := by
  refine ⟨1, fun c hc cF _ w sc g r_val σ p κ _ _ K ν _ _ algebraic_closure_Q_in_C _ a delta_mul_preserves_relation Λ X pos ω _ W hG => ?_⟩
  obtain ⟨⟨_, h_extra_34⟩, det_bound⟩ := K.jacobian_u_bound_exp
  obtain ⟨_, h_height_bound_lin, h_support_bound_6⟩ := det_bound
  obtain ⟨_, _, h_bound_114, term_sytkvn, -⟩ := h_extra_34
  have hT : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have h_hundred_le : (100 : ℝ) ≤ r_val := K.h_lower_bound_17
  refine ⟨h_height_bound_lin.omega_is_valid, ?_, ?_, ?_, ?_, ?_⟩
  · rcases le_total w.supported_by_K_only 1 with h1 | h1
    · linarith
    · exact (le_self_pow₀ h1 (by norm_num)).trans h_support_bound_6
  · have hβ : (100 : ℝ) ≤ g.β :=
      hT.trans ((le_self_pow₀ (by linarith : (1 : ℝ) ≤ sc.T) (by omega)).trans h_bound_114)
    have h1 : (1 : ℝ) < g.β * sc.T := by nlinarith
    exact h1.trans_le ((le_self_pow₀ h1.le (by omega)).trans term_sytkvn)
  · exact Loc.comp hG.proper_analytic_action_13.1 Prod.snd
  · exact proper_analytic_action_data.snd (E := fun o γ => X γ o) (E' := fun o α => W α o) hG.proper_analytic_action_13
  · have h_ideal_gen_prop : r_val ^ 2 ≤ sc.G := by
      have h2 : r_val ^ 2 ≤ r_val ^ 30 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have h3 := sc.t_upper_bound
      rw [K.T_eq] at h3
      linarith
    have h_min_spec : (0 : ℝ) ≤ sc.G := (sq_nonneg r_val).trans h_ideal_gen_prop
    have hcard : (Fintype.card (κ → uniform_ball w.D ω) : ℝ) =
        ((ω : ℝ) ^ Fintype.card w.D) ^ Fintype.card κ := by
      simp only [Fintype.card_fun, ZMod.card, Nat.cast_pow]
    rw [hcard, Real.log_pow, Real.log_pow]
    rcases isEmpty_or_nonempty κ with hκ | ⟨⟨α⟩⟩
    · rw [Fintype.card_eq_zero, Nat.cast_zero, zero_mul]
      exact h_min_spec
    · have omega_bound_4 : (1 : ℝ) ≤ ω := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne ω)
      have h_log_nonneg : 0 ≤ Real.log ω :=  Real.log_nonneg omega_bound_4
      obtain ⟨h_log_height_nonneg_2, -, log_p_le_bound⟩ := hG.bounded_family_cond.2 (pos α)
      have depth_bound_hypothesis := hG.side α
      have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
      have hτ1 : sc.τ ≤ 1 := by
        have he1 : sc.e / sc.T ≤ 1 :=   by
          have h4 : 1 / sc.T ≤ 1 :=     by rw [div_le_one valuation_subring_integral]; linarith
          rw [div_le_one valuation_subring_integral]
          have := sc.degree_bound_under_map_over_morphism
          have h5 : 1 / sc.T ≤ sc.T     := h4.trans (by linarith)
          linarith
        calc sc.τ ≤ (sc.e / sc.T) ^     4 := sc.tau_le_bound_2
          _ ≤ 1 := pow_le_one₀ (div_nonneg sc.chain_edge_lengths_positive.le valuation_subring_integral.le) he1
      have q_pos_2 : (0 : ℝ) < algebraic_closure_Q_in_C (pos α) := by exact_mod_cast Nat.pos_of_ne_zero h_log_height_nonneg_2
      have moller_character_formula : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
      have hdl : (Fintype.card w.D :    ℝ) * Real.log ω ≤ r_val := by
        rcases Nat.eq_zero_or_pos (Fintype.card w.D) with hd | hd
        · rw [hd, Nat.cast_zero, zero_mul]
          linarith
        · have moller_column_decomposition : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast hd
          have h_omega_le_stabilizer : (ω : ℝ) ≤ algebraic_closure_Q_in_C (pos α) := by
            nlinarith [mul_nonneg (sub_nonneg.2 hτ1) q_pos_2.le,
              mul_nonneg (sub_nonneg.2  moller_column_decomposition) (by linarith : (0 : ℝ) ≤ ω)]
          calc (Fintype.card w.D : ℝ)   * Real.log ω
              ≤ Fintype.card w.D * Real.log (algebraic_closure_Q_in_C (pos α)) :=
                mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) h_omega_le_stabilizer) moller_character_formula
            _ ≤ r_val := log_p_le_bound
      calc (Fintype.card κ : ℝ) * ((Fintype.card w.D : ℝ) * Real.log ω) ≤ r_val * r_val :=
            mul_le_mul K.card hdl (mul_nonneg moller_character_formula h_log_nonneg) (by linarith)
        _ = r_val ^ 2 := by ring
        _ ≤ sc.G := h_ideal_gen_prop

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_structure_main_convergence.galois_orthogonality_approximation
