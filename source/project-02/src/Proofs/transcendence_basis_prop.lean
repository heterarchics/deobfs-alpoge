import Proofs.multiplicity_chart_invariance

namespace bounded_height_framework.height_bound_conjectures_2.valuation_dimension_and_covering_bounds

theorem dual_derivations_existence_2 : pair_prop_dual := by
  intro f_is_additive valuation_dim_implication _ chord_slope_val_bound volume_monotonicity_lipschitz_2 n X _ U β hU hβ h ε hε
  have hα : U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation U.α :=
    Submodule.subset_span (f_is_additive.weakly_differentiable_of_norm_bounded (n + 1) X U hU.1).2.2.2.2.2.2.1
  have half_r_s_eq : (0 : ℝ) < ε / 2 := by positivity
  have hsum : U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation ((ε / 2) • U.α + β) :=
    Submodule.add_mem _ (Submodule.smul_mem _ _ hα) hβ
  have key : 0 < U.atom_2 ((ε / 2) • U.α + β) := by
    rcases h with h | h
    · have ht := h (2 / ε) (by positivity)
      have h_cong_lift : U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation (U.α + (2 / ε) • β) :=
        Submodule.add_mem _ hα (Submodule.smul_mem _ _ hβ)
      have homogeneous_scaling_identity := (valuation_dim_implication n X U _ hU h_cong_lift).2.1 (ε / 2) half_r_s_eq
      have heq : (ε / 2) • (U.α + (2 / ε) • β) = (ε / 2) • U.α + β := by
        ext x
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        field_simp
      rw [← heq, homogeneous_scaling_identity]
      exact mul_pos (pow_pos half_r_s_eq _) ht
    · have cone_witt_cond := chord_slope_val_bound n X U hU
      have hle := (volume_monotonicity_lipschitz_2 n X Empty U (fun i => i.elim) hU (fun i => i.elim)).2 ((ε / 2) • U.α) β
        (Submodule.smul_mem _ _ hα) hβ h
      rw [(valuation_dim_implication n X U U.α hU hα).2.1 (ε / 2) half_r_s_eq, cone_witt_cond.2.1] at hle
      exact lt_of_lt_of_le (mul_pos (pow_pos half_r_s_eq _) (Nat.cast_pos.mpr cone_witt_cond.1)) hle
  have h_witness_54 := (valuation_dim_implication n X U _ hU hsum).2.2.2.2.2.2.1 key (ε / 2) half_r_s_eq
  convert h_witness_54 using 1
  ext x
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

end bounded_height_framework.height_bound_conjectures_2.valuation_dimension_and_covering_bounds
