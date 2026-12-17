module

public import Proofs.entropy_fiber_bounds

@[expose] public section

open Finset MeasureTheory
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.entropy_determinant_bounds
variable {ρ κ : Type} [Fintype ρ] [Fintype κ] {I : Finset Nat_index_type} {E : Finset ℝ} {j n : ℕ}
  {s : zeta_function_structure Nat_index_type ρ κ} {τ : bool_or_finset_sum E → κ ⊕ ρ → ℕ}

theorem weight_nonneg_delta_kernel_encoding (Y : tree_node_tree_pullback_submodule Nat_index_type) (I : Finset Nat_index_type) (j : ℕ) : 0 ≤ entropy_of_partition Y I j := Real.log_natCast_nonneg _

theorem kernel_antitone_in_Y {Y Y' : tree_node_tree_pullback_submodule Nat_index_type} (h : Y ≤ Y') : entropy_of_partition Y' I j ≤ entropy_of_partition Y I j := by
  classical
  have hf : Function.FactorsThrough (hypothesis_bundle_cocycle_weight_difference.approximation_step_frobenius_approximation_convergence Y' : hypothesis_bundle_cocycle_weight_difference I j → _) (hypothesis_bundle_cocycle_weight_difference.approximation_step_frobenius_approximation_convergence Y) := fun _ _ => hypothesis_bundle_cocycle_weight_difference.eval_monotone_preserves_eq h
  refine log_monotone_nat_entropy_determinant_bounds (card_le_card_of_surjOn (Function.extend (hypothesis_bundle_cocycle_weight_difference.approximation_step_frobenius_approximation_convergence Y) (hypothesis_bundle_cocycle_weight_difference.approximation_step_frobenius_approximation_convergence Y') id) fun l hl => ?_)
  obtain ⟨ω, -, rfl⟩ := mem_image.1 hl
  exact ⟨_, mem_image_of_mem _ (mem_univ ω), hf.extend_apply id ω⟩

theorem kernel_integrable_on_positive_reals {x : path_2 Nat_index_type} (hx : x.is_valid_path I) (j : ℕ) :
    IntegrableOn (fun t => entropy_of_partition (x t) I j) (Set.Ioi 0) := by
  obtain ⟨t₀, ht₀⟩ := hx.high
  have hanti : Antitone fun t => entropy_of_partition (x t) I j := fun _ _ h => kernel_antitone_in_Y (hx.mono h)
  have h1 : IntegrableOn (fun t => entropy_of_partition (x t) I j) (Set.Icc 0 t₀) :=
    (hanti.antitoneOn _).integrableOn_isCompact isCompact_Icc
  refine h1.of_forall_sdiff_eq_zero measurableSet_Ioi fun t ht => ?_
  have : t₀ ≤ t := le_of_not_ge fun h => ht.2 ⟨le_of_lt ht.1, h⟩
  rw [top_le_iff.1 (ht₀.ge.trans (hx.mono this)), top_is_zero_indexed_norm_entropy_fiber]

theorem transform_kernel_integral_formula (x : path_2 Nat_index_type) (I : Finset Nat_index_type) (j : ℕ) :
    scaled_entropy_integral x I j = (∫ t in Set.Ioi (0 : ℝ), entropy_of_partition (x (t * (kernel_weight j)⁻¹)) I j) / 2 := by
  rw [integral_comp_mul_right_Ioi (fun t => entropy_of_partition (x t) I j) 0 (inv_pos.2 (positivity_entropy_determinant_bounds j)), scaled_entropy_integral, zero_mul, inv_inv,
    smul_eq_mul]
  ring

theorem transform_bound_with_log_card (hx : ∀ c, (s.x c).is_valid_path I) {M : ℝ} (omega1_relation : 0 ≤ M) (hM : ∀ e ∈ E, e ≤ M) (hn : 0 < n)
    (h : coeff_sum_abbreviation s I E j n τ ≠ 0) : integrated_entropy_bound (coeff_sum_abbreviation s I E j n τ) (fun e : E => e * kernel_weight j) ≤
      ∑ c, tau_at_kappa τ c * scaled_entropy_integral (s.x c) I j + M * Real.log (Fintype.card κ) * n := by
  have hw := positivity_entropy_determinant_bounds j
  have hκ : 0 ≤ n * Real.log (Fintype.card κ) := mul_nonneg n.cast_nonneg (Real.log_natCast_nonneg _)
  set a : ℝ → ℝ := (Set.Ioc 0 (M * kernel_weight j)).indicator fun _ => n * Real.log (Fintype.card κ) with ha
  set b : κ → ℝ → ℝ := fun c t => tau_at_kappa τ c * entropy_of_partition (s.x c (t * (kernel_weight j)⁻¹)) I j with hb
  have hai : IntegrableOn a (Set.Ioi 0) :=
    ((integrableOn_const (by simp)).integrable_indicator measurableSet_Ioc).integrableOn
  have main_hypothesis_chain_two_unconditional (c : κ) : IntegrableOn (b c) (Set.Ioi 0) := by
    have := (integrableOn_Ioi_comp_mul_right_iff (fun t => entropy_of_partition (s.x c t) I j) 0 (inv_pos.2 hw)).2
      (by simpa using kernel_integrable_on_positive_reals (hx c) j)
    exact this.const_mul _
  have corollary_Q (t : ℝ) : 0 ≤ ∑ c, b c t := sum_nonneg fun c _ => mul_nonneg (Nat.cast_nonneg _) (weight_nonneg_delta_kernel_encoding ..)
  have ha0 (t : ℝ) : 0 ≤ a t := Set.indicator_nonneg (fun _ _ => hκ) t
  have hle : (∫ t in Set.Ioi (0 : ℝ), ⨆ e : E, if t ≤ e * kernel_weight j then log_fiber_cardinality (coeff_sum_abbreviation s I E j n τ) (.inr e) else 0) ≤
      ∫ t in Set.Ioi (0 : ℝ), (a t + ∑ c, b c t) := by
    refine integral_mono_of_nonneg (ae_of_all _ fun t => Real.iSup_nonneg fun e => ?_)
      (hai.add (integrable_finsetSum _ fun c _ => main_hypothesis_chain_two_unconditional c)) ?_
    · split_ifs
      exacts [entropy_nonneg_entropy_determinant_bounds .., le_rfl]
    refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht => ?_)
    refine Real.iSup_le (fun e => ?_) (add_nonneg (ha0 t) (corollary_Q t))
    split_ifs with hte
    · have hmem : t ∈ Set.Ioc 0 (M * kernel_weight j) := ⟨ht, hte.trans (mul_le_mul_of_nonneg_right (hM e e.2) hw.le)⟩
      refine (entropy_inr_case_upper_bound hn h e).trans (add_le_add (by rw [ha, Set.indicator_of_mem hmem]) ?_)
      refine sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (kernel_antitone_in_Y ((hx c).mono ?_)) (Nat.cast_nonneg _)
      exact (mul_inv_le_iff₀ hw).2 hte
    · exact add_nonneg (ha0 t) (corollary_Q t)
  have hA : ∫ t in Set.Ioi (0 : ℝ), a t = M * kernel_weight j * (n * Real.log (Fintype.card κ)) := by
    rw [ha, setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.2 Set.Ioc_subset_Ioi_self, setIntegral_const,
      Real.volume_real_Ioc_of_le (mul_nonneg omega1_relation hw.le), sub_zero, smul_eq_mul]
  have hB : ∑ c, ∫ t in Set.Ioi (0 : ℝ), b c t = 2 * ∑ c, tau_at_kappa τ c * scaled_entropy_integral (s.x c) I j := by
    rw [mul_sum]
    refine sum_congr rfl fun c _ => ?_
    rw [hb, integral_const_mul, transform_kernel_integral_formula]
    ring
  rw [integral_add hai (integrable_finsetSum _ fun c _ => main_hypothesis_chain_two_unconditional c), integral_finsetSum _ fun c _ => main_hypothesis_chain_two_unconditional c,
    hA, hB] at hle
  rw [integrated_entropy_bound]
  nlinarith [mul_le_mul_of_nonneg_left (le_eta j) (mul_nonneg omega1_relation hκ)]

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.entropy_determinant_bounds
