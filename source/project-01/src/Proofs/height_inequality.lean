module
public import Proofs.weighted_homogeneous_substitution
public import Proofs.height_bound_homogeneous_systems

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.single_map_equivalence_data
open NumberField Height Module Fintype

public theorem height_inequality_statement_holds : height_inequality_statement_admissible_structure_main_existence := by
  intro F _ _ ι α β γ _ _ _ r ρ s₀ m x θ u v t ℓ D ε C hD hθ hu ratio_le_sum_cross hm hε h_eps_rho_pos hC hℓ ht H
  obtain ⟨a, ha⟩ := hθ
  obtain ⟨i, hi⟩ : ∃ i, x (u i) ≠ 0 := Function.ne_iff.mp hu
  have h_siegel_exists : x ∘ θ ≠ 0 := fun h => ha (congrFun h a)
  haveI : Nonempty (β × α × α) := ⟨(i, a, a)⟩
  set σ : β × α × α → F := fun q => x (u q.1) * x (θ q.2.1) ^ ρ * x (θ q.2.2) with sigma_def
  have h_sigma_exists_2 : σ ≠ 0 := fun h => by
    have := congrFun h (i, a, a)
    simp [σ, hi, ha] at this
  have hσ : logHeight σ = logHeight (x ∘ u) + (ρ + 1) * logHeight (x ∘ θ) := by
    have h_nonneg_pow_2 : (x ∘ θ) ^ ρ ≠ 0 := fun h => by
      have := congrFun h a
      simp [ha] at this
    have e : σ = fun q : β × (α × α) => (x ∘ u) q.1 * (fun p : α × α => ((x ∘ θ) ^ ρ) p.1 * (x ∘ θ) p.2) q.2 := by
      funext q; simp [σ, mul_assoc]
    have g_nonzero_tau : (fun p : α × α => ((x ∘ θ) ^ ρ) p.1 * (x ∘ θ) p.2) ≠ 0 := fun h => by
      have := congrFun h (a, a)
      simp [ha] at this
    rw [e, logHeight_fun_mul_eq hu g_nonzero_tau, logHeight_fun_mul_eq h_nonneg_pow_2 h_siegel_exists, logHeight_pow]
    ring
  have hcard : 1 ≤ card (β × α × α) := Fintype.card_pos_iff.2 ⟨(i, a, a)⟩
  have discriminant_pos : (1 : ℝ) ≤ card (β × α × α) * (s₀ + 1) := by
    have : (1 : ℝ) ≤ card (β × α × α) := by exact_mod_cast hcard
    nlinarith [(Nat.cast_nonneg s₀ : (0 : ℝ) ≤ s₀)]
  set A : Fin r × (β × α × α) → F := fun eval_nonvanishing => (ℓ eval_nonvanishing.1 eval_nonvanishing.2 : F) with ha_def_2
  have htA : t = fun j => ∑ q, A (j, q) * σ q := by
    funext j; rw [ht j]
  have hA : ∀ (w : AbsoluteValue F ℝ) (eval_nonvanishing : Fin r × (β × α × α)), w (ℓ eval_nonvanishing.1 eval_nonvanishing.2 : F) ≤ s₀ + 1 := by
    intro w eval_nonvanishing
    refine (base_hypotheses_spectral_sl2_analytic_3.absolute_value_integer_bound_number_field_approximation_and_witt_vectors w _).trans ?_
    have h1 : |ℓ eval_nonvanishing.1 eval_nonvanishing.2| ≤ (s₀ : ℤ) + 1 := by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast (hℓ eval_nonvanishing.1 eval_nonvanishing.2).trans (Nat.le_add_right _ 1)
    rw [← Int.cast_abs]
    exact_mod_cast h1
  have hmul : mulHeight t ≤ ((card (β × α × α) : ℝ) * (s₀ + 1)) ^ totalWeight F * mulHeight σ ^ 1 := by
    refine base_hypotheses_spectral_sl2_analytic_3.mulHeight_bound_by_weighted_sup h_sigma_exists_2 discriminant_pos (fun w j => ?_) (fun w hw j => ?_)
    · haveI : Nonempty (Fin r) := ⟨j⟩
      rw [htA, pow_one]
      show w (∑ q, A (j, q) * σ q) ≤ _
      refine (Finite.le_ciSup (fun j => w (∑ q, A (j, q) * σ q)) j).trans
        ((AbsoluteValue.iSup_abv_linearMap_apply_le w A σ).trans ?_)
      rw [Nat.card_eq_fintype_card, mul_assoc, mul_assoc]
      gcongr
      all_goals first | exact Real.iSup_nonneg_of_nonnegHomClass w _ | exact ciSup_le fun eval_nonvanishing => hA w eval_nonvanishing | positivity
    · haveI : Nonempty (Fin r) := ⟨j⟩
      rw [htA, pow_one]
      show w (∑ q, A (j, q) * σ q) ≤ _
      refine (Finite.le_ciSup (fun j => w (∑ q, A (j, q) * σ q)) j).trans
        ((hw.iSup_abv_linearMap_apply_le A σ).trans ?_)
      exact mul_le_of_le_one_left (Real.iSup_nonneg_of_nonnegHomClass w _)
        (ciSup_le fun eval_nonvanishing : Fin r × (β × α × α) =>
          hw.apply_intCast_le_one (n := ℓ eval_nonvanishing.1 eval_nonvanishing.2) (by simp) w.map_one (fun a => w.map_neg a))
  have h_approx_bound_13 : logHeight t ≤ finrank ℚ F * (Real.log (card (β × α × α)) + Real.log (s₀ + 1)) + logHeight σ := by
    have h := Real.log_le_log (mulHeight_pos _) hmul
    rw [pow_one, Real.log_mul (by positivity) (mulHeight_ne_zero _), Real.log_pow, totalWeight_eq_finrank,
      Real.log_mul (by positivity) (by positivity)] at h
    exact h
  have hL : (fun f : γ × α => (D * x (v f.1) * (D * x (θ f.2))) ^ m) =
      ((D ^ 2) • fun f : γ × α => (x ∘ v) f.1 * (x ∘ θ) f.2) ^ m := by
    funext f; simp only [Pi.pow_apply, Pi.smul_apply, smul_eq_mul, Function.comp]; ring
  rw [hL, logHeight_pow, logHeight_smul_eq_logHeight _ (pow_ne_zero _ hD), logHeight_fun_mul_eq ratio_le_sum_cross h_siegel_exists] at H
  have h_exists_f_2 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hM : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have v_le_bound_expr : (m : ℝ) * (logHeight (x ∘ v) + logHeight (x ∘ θ)) ≤
      (m + ε) * logHeight t + Real.log |(discr F : ℝ)| + finrank ℚ F * C := by
    have e : (m + ε) * logHeight t / finrank ℚ F + (Real.log |(discr F : ℝ)| / finrank ℚ F + C) =
        ((m + ε) * logHeight t + Real.log |(discr F : ℝ)| + finrank ℚ F * C) / finrank ℚ F := by
      field_simp <;> ring
    rw [e] at H
    exact (div_le_div_iff_of_pos_right h_exists_f_2).1 H
  have hB := mul_le_mul_of_nonneg_left (h_approx_bound_13.trans_eq (by rw [hσ])) (by positivity : (0 : ℝ) ≤ m + ε)
  have lc : 0 ≤ Real.log (card (β × α × α)) := Real.log_natCast_nonneg _
  have val_le_sup : 0 ≤ Real.log ((s₀ : ℝ) + 1) := Real.log_nonneg (by linarith [(Nat.cast_nonneg s₀ : (0 : ℝ) ≤ s₀)])
  have hu0 := logHeight_nonneg (x ∘ u)
  have h_theta_le_bound := logHeight_nonneg (x ∘ θ)
  have epsilon_minus_one_mem : ε ≤ 1 := by nlinarith [(Nat.cast_nonneg ρ : (0 : ℝ) ≤ ρ)]
  have P0 : 0 ≤ (finrank ℚ F : ℝ) * (Real.log (card (β × α × α)) + Real.log (s₀ + 1)) := by positivity
  have h1 : ε * ((finrank ℚ F : ℝ) * (Real.log (card (β × α × α)) + Real.log (s₀ + 1))) ≤
      m * ((finrank ℚ F : ℝ) * (Real.log (card (β × α × α)) + Real.log (s₀ + 1))) :=
    mul_le_mul_of_nonneg_right (by linarith) P0
  have h2 : (finrank ℚ F : ℝ) * C ≤ m * ((finrank ℚ F : ℝ) * C) := le_mul_of_one_le_left (by positivity) hM
  have h3 : ε * logHeight (x ∘ u) ≤ logHeight (x ∘ u) := mul_le_of_le_one_left hu0 epsilon_minus_one_mem
  have h4 : ε * (ρ + 1) * logHeight (x ∘ θ) ≤ logHeight (x ∘ θ) := mul_le_of_le_one_left h_theta_le_bound h_eps_rho_pos
  have goal : (logHeight (x ∘ v) - (logHeight (x ∘ u) + ρ * logHeight (x ∘ θ) +
      finrank ℚ F * (C + 2 * Real.log (card (β × α × α)) + 2 * Real.log (s₀ + 1)))) * m ≤
      logHeight (x ∘ u) + logHeight (x ∘ θ) + Real.log |(discr F : ℝ)| := by
    nlinarith [v_le_bound_expr, hB, h1, h2, h3, h4]
  have := (le_div_iff₀ (by linarith : (0 : ℝ) < m)).2 goal
  linarith

end bounded_height_framework_2.gaussian_theta_transformations.single_map_equivalence_data
