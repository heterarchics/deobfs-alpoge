module

public import Proofs.entropy_determinant_bounds

@[expose] public section

open Finset MeasureTheory
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.entropy_determinant_bounds
variable {ρ κ : Type} [Fintype ρ] [Fintype κ] {I : Finset Nat_index_type} {E : Finset ℝ} {j n : ℕ}
  {s : zeta_measure_structure Nat_index_type ρ κ} {τ : bool_or_finset_sum E → κ ⊕ ρ → ℕ}

theorem integral_antitone_in_upper_bound {Y Y' : tree_node_tree_pullback_submodule Nat_index_type} (h : Y ≤ Y') : entropy_of_partition Y' I j ≤ entropy_of_partition Y I j := by
  cases isEmpty_or_nonempty (evaluation_continuity_factorization I j)
  · simp [entropy_of_partition]
  unfold entropy_of_partition
  have hf : (evaluation_continuity_factorization.approximation_step_frobenius_approximation_convergence Y' : evaluation_continuity_factorization I j → vanishing_on_fh I j).FactorsThrough (evaluation_continuity_factorization.approximation_step_frobenius_approximation_convergence Y) :=
    fun _ _ => evaluation_continuity_factorization.map_eq_preserved_under_le h
  refine Real.log_le_log (Nat.cast_pos.2 (card_pos.2 (univ_nonempty.image _))) (Nat.cast_le.2 ?_)
  refine card_le_card_of_surjOn (Function.extend (evaluation_continuity_factorization.approximation_step_frobenius_approximation_convergence Y) (evaluation_continuity_factorization.approximation_step_frobenius_approximation_convergence Y') id) fun _ hb => ?_
  obtain ⟨ω, -, rfl⟩ := mem_image.1 hb
  exact ⟨_, mem_image_of_mem _ (mem_univ ω), hf.extend_apply id ω⟩

theorem integral_integrable_on_positive_reals {x : path_x Nat_index_type} (hx : x.is_valid_path I) (j : ℕ) :
    IntegrableOn (fun t => entropy_of_partition (x t) I j) (Set.Ioi 0) := by
  obtain ⟨t₀, ht₀⟩ := hx.high
  have hanti : Antitone fun t => entropy_of_partition (x t) I j := fun _ _ h => integral_antitone_in_upper_bound (hx.mono h)
  refine ((hanti.antitoneOn _).integrableOn_isCompact (isCompact_Icc (a := 0) (b := t₀)))
    |>.of_forall_sdiff_eq_zero measurableSet_Ioi fun t ht => ?_
  rw [top_unique (ht₀.symm.le.trans (hx.mono (not_le.1 fun h => ht.2 ⟨le_of_lt ht.1, h⟩).le)),
    top_element_measure_zero]

theorem as_weighted_log_sum (x : path_x Nat_index_type) (I : Finset Nat_index_type) (j : ℕ) :
    weighted_integral x I j = (∫ t in Set.Ioi (0 : ℝ), entropy_of_partition (x (t * (log_ratio_expr j)⁻¹)) I j) / 2 := by
  have h := integral_comp_mul_right_Ioi (fun t => entropy_of_partition (x t) I j) 0 (inv_pos.2 (positivity_entropy_determinant_bounds j))
  simp only [zero_mul, inv_inv, smul_eq_mul] at h
  rw [h, weighted_integral]
  ring

theorem weighted_sum_upper_bound_entropy_determinant_bounds (hx : ∀ c, (s.x c).is_valid_path I) {M : ℝ} (omega1_relation : 0 ≤ M) (hM : ∀ e ∈ E, e ≤ M)
    (hn : 0 < n) (h : coeff_sum_abbreviation s I E j n τ ≠ 0) :
    integrated_entropy_bound (coeff_sum_abbreviation s I E j n τ) (fun e : E => e * log_ratio_expr j) ≤
      ∑ c, tau_at_kappa τ c * weighted_integral (s.x c) I j + M * Real.log (Fintype.card κ) * n := by
  have hw := positivity_entropy_determinant_bounds j
  have hL : 0 ≤ (n : ℝ) * Real.log (Fintype.card κ) :=
    mul_nonneg n.cast_nonneg (Real.log_natCast_nonneg _)
  obtain ⟨A, hA⟩ : ∃ A : ℝ → ℝ,
      A = (Set.Ioc 0 (M * log_ratio_expr j)).indicator fun _ => n * Real.log (Fintype.card κ) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : κ → ℝ → ℝ,
      B = fun c t => tau_at_kappa τ c * entropy_of_partition (s.x c (t * (log_ratio_expr j)⁻¹)) I j := ⟨_, rfl⟩
  have hBi (c : κ) : IntegrableOn (B c) (Set.Ioi 0) := by
    subst hB
    exact ((integrableOn_Ioi_comp_mul_right_iff (fun t => entropy_of_partition (s.x c t) I j) 0
      (inv_pos.2 hw)).2 (by simpa using integral_integrable_on_positive_reals (hx c) j)).const_mul _
  have coeff_is_algebraic : IntegrableOn A (Set.Ioi 0) := by
    subst hA
    exact ((integrableOn_const (μ := volume) (s := Set.Ioc 0 (M * log_ratio_expr j))
      measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc).integrableOn
  have hR (t : ℝ) : 0 ≤ A t + ∑ c, B c t := by
    subst hA hB
    exact add_nonneg (Set.indicator_nonneg (fun _ _ => hL) _)
      (sum_nonneg fun c _ => mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _))
  have hS := integrable_finsetSum univ fun c _ => hBi c
  have key : integrated_entropy_bound (coeff_sum_abbreviation s I E j n τ) (fun e : E => e * log_ratio_expr j) * 2 ≤
      ∫ t in Set.Ioi 0, (A t + ∑ c, B c t) := by
    rw [integrated_entropy_bound, div_mul_cancel₀ _ two_ne_zero]
    refine integral_mono_of_nonneg (ae_of_all _ fun t => Real.iSup_nonneg fun e => ?_) (coeff_is_algebraic.add hS)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => Real.iSup_le (fun e => ?_) (hR t))
    · split_ifs
      exacts [weight_nonneg_entropy_determinant_bounds _ _, le_rfl]
    · split_ifs with hte
      · have h_eval_bound : t * (log_ratio_expr j)⁻¹ ≤ e := by
          simpa [hw.ne'] using mul_le_mul_of_nonneg_right hte (inv_nonneg.2 hw.le)
        subst hA hB
        dsimp only
        rw [Set.indicator_of_mem (show t ∈ Set.Ioc 0 (M * log_ratio_expr j) from
          ⟨ht, hte.trans (mul_le_mul_of_nonneg_right (hM e e.2) hw.le)⟩)]
        exact (conditional_entropy_bound_entropy_determinant_bounds hn h e).trans (add_le_add le_rfl (sum_le_sum fun c _ =>
          mul_le_mul_of_nonneg_left (integral_antitone_in_upper_bound ((hx c).mono h_eval_bound)) (Nat.cast_nonneg _)))
      · exact hR t
  have hAint : ∫ t in Set.Ioi 0, A t = M * log_ratio_expr j * (n * Real.log (Fintype.card κ)) := by
    rw [hA, setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.2 Set.Ioc_subset_Ioi_self,
      setIntegral_const, Real.volume_real_Ioc_of_le (mul_nonneg omega1_relation hw.le), smul_eq_mul, sub_zero]
  have hBint (c : κ) : ∫ t in Set.Ioi 0, B c t = 2 * (tau_at_kappa τ c * weighted_integral (s.x c) I j) := by
    subst hB
    rw [integral_const_mul, as_weighted_log_sum]
    ring
  rw [integral_add coeff_is_algebraic hS, integral_finsetSum univ fun c _ => hBi c] at key
  simp only [hAint, hBint, ← mul_sum] at key
  nlinarith [le_good_regime_parameter_bounds j, mul_nonneg omega1_relation hL]

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.entropy_determinant_bounds
