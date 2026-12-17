module
public import Proofs.bounded_step_function_props
public import Proofs.cubic_bounded_sequences
import Proofs.submodule_reindex_membership

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
namespace lattice_data
open matroid_structure_entropy_decomposition_determinant_3
variable {A : matroid_structure_entropy_decomposition_determinant_3} {σ : divergence_data}

theorem abs_rational_power_formula {x : ℚ} (hx : x ≠ 0) (i : ℤ) :
    |((x ^ i : ℚ) : ℝ)| = Real.exp (i * Real.log |(x : ℝ)|) := by
  have hx' : 0 < |(x : ℝ)| := abs_pos.2 (Rat.cast_ne_zero.2 hx)
  rw [Rat.cast_zpow, abs_zpow, ← Real.log_zpow, Real.exp_log (zpow_pos hx' i)]

def single_entry_matrix_lattice_data_construction (x : ℚ) (r : ℕ) (a : ℝ) (N : ℚ) : Matrix (Fin (2 * r + 1)) Unit ℚ :=
  .of fun i _ => if ((i : ℕ) : ℤ) - r = max ⌈a⌉ (-r) then N * x ^ (-(((i : ℕ) : ℤ) - r)) else 0

theorem diophantine_approximation_bound_lattice_data_construction {x : ℚ} (hx : 1 ≤ |x|) (r : ℕ) (a : ℝ) {N : ℚ} (hN : 0 < N) :
    matrix_bounded_by_entropy_decomposition_determinant (single_entry_matrix_lattice_data_construction x r a N) (Real.exp (Real.log N - a * Real.log |(x : ℝ)|)) := fun k _ => by
  have hx₀ : x ≠ 0 := abs_pos.1 (one_pos.trans_le hx)
  have hL : 0 ≤ Real.log |(x : ℝ)| := Real.log_nonneg (by exact_mod_cast hx)
  simp only [single_entry_matrix_lattice_data_construction, Matrix.of_apply]
  split_ifs with h
  · have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    rw [Rat.cast_mul, abs_mul, abs_rational_power_formula hx₀, abs_of_pos hN',
      show Real.log N - a * Real.log |(x : ℝ)| = Real.log N + -a * Real.log |(x : ℝ)| by ring,
      Real.exp_add, Real.exp_log hN']
    gcongr
    have ha : a ≤ ((((k : ℕ) : ℤ) - r : ℤ) : ℝ) := by
      rw [h]
      exact (Int.le_ceil a).trans (by exact_mod_cast le_max_left _ _)
    have := mul_le_mul_of_nonneg_right ha hL
    push_cast at this ha ⊢
    linarith
  · rw [Rat.cast_zero, abs_zero]
    positivity

theorem step_function_submodule_inequality {z : A.M.F} {r : ℕ} (hz : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations z r) {x : ℚ} (hx : x ≠ 0) (a : ℝ) (N : ℚ)
    {S : A.M.Sub Unit} (hS : S ≤ z.step a) :
    perm_preserves_agreement_sets (single_entry_matrix_lattice_data_construction x r a N) S (N • 1) (step_submodule_from_function z r) (power_matrix_unit_fin x r) := by
  rcases le_or_gt ⌈a⌉ (r : ℤ) with ha | ha
  swap
  ·
    have hbot : S ≤ ⊥ := by
      refine hS.trans (le_of_eq ?_)
      rw [hz.1 a]
      refine le_bot_iff.1 ((z.anti ?_).trans hz.2.2.le)
      exact_mod_cast Int.add_one_le_iff.2 ha
    exact approx_condition_iff.2 ⟨matroid_structure_entropy_decomposition_determinant_4.Sub.map_le_iff_le_comap_2.2 (hbot.trans bot_le), hbot.trans bot_le⟩
  refine approx_condition_iff.2 ⟨?_, ?_⟩
  · rw [step_submodule_from_function, matrix_step_filtration_foundations.singletons_iInf]
    refine le_iInf fun j => ?_
    rw [matroid_structure_entropy_decomposition_determinant_4.Sub.map_le_iff_le_comap_2]
    erw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_compose]
    have e : @HMul.hMul (Matrix Unit (Fin (2 * r + 1)) ℚ) (Matrix (Fin (2 * r + 1)) Unit ℚ) (Matrix Unit Unit ℚ) _
        (fun _ i => @ite ℚ (i = j) (Classical.propDecidable _) 1 0) (single_entry_matrix_lattice_data_construction x r a N) =
        (if ((j : ℕ) : ℤ) - r = max ⌈a⌉ (-(r : ℤ)) then N * x ^ (-(((j : ℕ) : ℤ) - r)) else 0) • 1 := by
      ext u v
      erw [Matrix.mul_apply, Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (by simp)]
      simp [single_entry_matrix_lattice_data_construction]
    rw [e]
    split_ifs with hj
    ·
      have hle : z.step a ≤ z.step (((j : ℕ) : ℝ) - r) := by
        have key : ((j : ℕ) : ℝ) - r = ((max ⌈a⌉ (-(r : ℤ)) : ℤ) : ℝ) := by exact_mod_cast hj
        rcases le_total (-(r : ℤ)) ⌈a⌉ with h1 | h1
        · rw [key, max_eq_left h1, ← hz.1 a]
        · rw [key, max_eq_right h1, Int.cast_neg, Int.cast_natCast, hz.2.1]
          exact le_top
      refine matroid_structure_entropy_decomposition_determinant_4.Sub.sub_le_iff_mem.2 fun y hy => ?_
      rw [matroid_structure_entropy_decomposition_determinant_4.Sub.mem_preimage_iff_x, matrix_vec_mul_smul, matrix_vec_mul_one]
      exact (z.step _).1.smul_mem _ (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_le_iff_mem.1 (hS.trans hle) y hy)
    · rw [zero_smul, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_zero_eq_top]
      exact le_top
  · have e : power_matrix_unit_fin x r * single_entry_matrix_lattice_data_construction x r a N = N • 1 := by
      ext u v
      have hi : (((max ⌈a⌉ (-(r : ℤ)) + r).toNat : ℕ) : ℤ) - r = max ⌈a⌉ (-(r : ℤ)) := by omega
      rw [Matrix.mul_apply, Finset.sum_eq_single ⟨(max ⌈a⌉ (-(r : ℤ)) + r).toNat, by omega⟩]
      · simp only [power_matrix_unit_fin, single_entry_matrix_lattice_data_construction, Matrix.of_apply, hi, ite_true, Matrix.smul_apply, Matrix.one_apply_eq,
          smul_eq_mul, mul_one]
        rw [zpow_neg, mul_left_comm, mul_inv_cancel₀ (zpow_ne_zero _ hx), mul_one]
      · intro i _ kernel_nonzero_2
        simp only [single_entry_matrix_lattice_data_construction, Matrix.of_apply]
        rw [ite_eq_right fun h => kernel_nonzero_2 (Fin.ext (by simp only; omega)), mul_zero]
      · simp
    rw [e, sub_self, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_zero_eq_top]
    exact le_top

variable {lam r : ℕ → ℕ} {c : ℕ} {z : ℕ → A.M.F} {x : ℕ → ℚ} {ξ : ℝ}

theorem lam_dominates_odd_multiples (hl : σ.cubic_bounded_by_u lam) (hr : ∀ J, r J ≤ c * lam J) : σ.cubic_bounded_by_u fun J => 2 * r J + 1 :=
  (((hl.small_scalar_mul c).small_scalar_mul 2).add (divergence_data.constant_one_cubic_bounded σ)).mono fun J => by
    have := hr J
    omega

theorem log_growth_bound_lattice_data_construction (hr : ∀ J, r J ≤ c * lam J) (h₁ : ∀ J, 1 ≤ |x J|)
    (hx : Tendsto (fun J => lam J * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰 (𝓝 ξ)) :
    ∃ C : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), matrix_bounded_by_entropy_decomposition_determinant (power_matrix_unit_fin (x J) (r J)) (Real.exp (C * σ.u J)) := by
  refine ⟨c * (|ξ| + 1), ?_⟩
  filter_upwards [hx.eventually (gt_mem_nhds (lt_add_one ξ)), σ.n_eventually_positive] with J left_kernel_of_one_minus_eps hu _ i
  have hL : 0 ≤ Real.log |(x J : ℝ)| := Real.log_nonneg (by exact_mod_cast h₁ J)
  rw [div_lt_iff₀ hu] at left_kernel_of_one_minus_eps
  show |((x J ^ (((i : ℕ) : ℤ) - r J) : ℚ) : ℝ)| ≤ _
  rw [abs_rational_power_formula (abs_pos.1 (one_pos.trans_le (h₁ J)))]
  refine Real.exp_le_exp.2 ?_
  have hi : (((i : ℕ) : ℤ) - r J : ℝ) ≤ r J := by
    have : ((i : ℕ) : ℝ) ≤ 2 * r J := by exact_mod_cast Nat.lt_succ_iff.1 i.2
    push_cast
    linarith
  have hrc : (r J : ℝ) ≤ c * lam J := by exact_mod_cast hr J
  have hξ : ξ + 1 ≤ |ξ| + 1 := by linarith [le_abs_self ξ]
  push_cast
  calc (((i : ℕ) : ℝ) - r J) * Real.log |(x J : ℝ)| ≤ r J * Real.log |(x J : ℝ)| :=
        mul_le_mul_of_nonneg_right hi hL
    _ ≤ c * (lam J * Real.log |(x J : ℝ)|) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hrc hL
    _ ≤ c * ((|ξ| + 1) * σ.u J) :=
        mul_le_mul_of_nonneg_left (left_kernel_of_one_minus_eps.le.trans (mul_le_mul_of_nonneg_right hξ hu.le)) c.cast_nonneg
    _ = c * (|ξ| + 1) * σ.u J := by ring

structure construction_data_lattice_data_construction (σ : divergence_data) (lam : ℕ → ℕ) (c : ℕ) (z : ℕ → A.M.F) (r : ℕ → ℕ) (x : ℕ → ℚ) (ξ : ℝ) : Prop where
  elliptic_curve_set : σ.cubic_bounded_by_u lam
  fin : ∀ J, A.finite_step_range_condition (z J)
  int : ∀ J, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (z J) (r J)
  range : ∀ J, r J ≤ c * lam J
  one_le : ∀ J, 1 ≤ |x J|
  lim : Tendsto (fun J => lam J * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰 (𝓝 ξ)

namespace construction_data_lattice_data_construction
variable (h : construction_data_lattice_data_construction σ lam c z r x ξ)
def singleton_submodule : lattice_data A σ :=
  ⟨fun J => 2 * r J + 1, fun J => step_submodule_from_function (z J) (r J), fun J => power_matrix_unit_fin (x J) (r J),
    fun J => lattice_construction_is_lattice (h.fin J) _, lam_dominates_odd_multiples h.elliptic_curve_set h.range, log_growth_bound_lattice_data_construction h.range h.one_le h.lim⟩

theorem sub_limit_upper_bound (b : ℝ) {S : ℕ → A.M.Sub Unit} (hS : ∀ J, A.sub_module_closure_inductive (S J))
    (le : ∀ J, S J ≤ (z J).step (b * lam J)) : shift_label (ξ * b) (comp_2 S hS) ≤ h.singleton_submodule := by
  rw [scaling_ineq_equiv]
  refine ⟨fun J => single_entry_matrix_lattice_data_construction (x J) (r J) (b * lam J) (exp_approx_rational (σ.u J) (ξ * b)), fun ε hε => ?_,
    .of_forall fun J => step_function_submodule_inequality (h.int J) (abs_pos.1 (one_pos.trans_le (h.one_le J))) _ _ (le J)⟩
  have lim : Tendsto (fun J => Real.log 2 / σ.u J + b * (ξ - lam J * Real.log |(x J : ℝ)| / σ.u J))
      σ.𝒰 (𝓝 0) := by
    have := ((tendsto_const_nhds (x := Real.log 2)).div_atTop σ.analytic_vanishing_tendsto).add
      (((tendsto_const_nhds (x := ξ)).sub h.lim).const_mul b)
    rwa [sub_self, mul_zero, add_zero] at this
  filter_upwards [lim.eventually (gt_mem_nhds hε), σ.n_eventually_positive] with J left_kernel_of_one_minus_eps hu k i
  refine (diophantine_approximation_bound_lattice_data_construction (h.one_le J) _ _ (positivity_entropy_decomposition_determinant _ _) k i).trans (Real.exp_le_exp.2 ?_)
  have hN := (abs_le.1 (log_approximation hu.le (ξ * b))).2
  have e : (Real.log 2 / σ.u J + b * (ξ - lam J * Real.log |(x J : ℝ)| / σ.u J)) * σ.u J =
      Real.log 2 + b * (ξ * σ.u J - lam J * Real.log |(x J : ℝ)|) := by
    field_simp
  have key := mul_lt_mul_of_pos_right left_kernel_of_one_minus_eps hu
  rw [e] at key
  linarith

theorem neg_c_limit_bound : shift_label (ξ * -c) o ≤ h.singleton_submodule :=
  h.sub_limit_upper_bound (-c) (fun _ => top_submodule_is_good) fun J => by
    rw [← (h.int J).2.1]
    refine (z J).anti ?_
    have : (r J : ℝ) ≤ c * lam J := by exact_mod_cast h.range J
    linarith

theorem h_invariant_property_holds : h.singleton_submodule.is_below_scaled_zero := ⟨ξ * c, by rw [← mul_neg]; exact h.neg_c_limit_bound⟩

theorem log_tendsto_lower_bound {d : entropy_structure A} (R : (filtration_matroid d σ).Real) {μ : ℝ}
    (hμ : Tendsto (fun J => (z J).step_mean * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰 (𝓝 μ)) :
    R.C.toadmissible_lattice_structure_entropy_decomposition_determinant_3.lub_value (R.U h.singleton_submodule) ≤ μ := by
  obtain ⟨C, C0, hC⟩ := d.distance_log_bound
  have bound : ∀ J, |C * (r J : ℝ) ^ 2 * Real.log (2 * r J)| ≤
      C * (((2 * r J + 1 : ℕ) : ℝ) * entropy_bound_m (2 * r J + 1)) := fun J => by
    have l₀ : 0 ≤ Real.log (2 * (r J : ℝ)) := by exact_mod_cast Real.log_natCast_nonneg (2 * r J)
    have hm : (r J : ℝ) ≤ ((2 * r J + 1 : ℕ) : ℝ) := by
      push_cast
      linarith [(r J).cast_nonneg (α := ℝ)]
    have l₁ : Real.log (2 * (r J : ℝ)) ≤ Real.log (2 * ((2 * r J + 1 : ℕ) : ℝ)) := by
      rcases Nat.eq_zero_or_pos (r J) with e | e
      · rw [e, Nat.cast_zero, mul_zero, Real.log_zero]
        exact Real.log_nonneg (by push_cast; linarith)
      · exact Real.log_le_log (by positivity) (by linarith)
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg C0 (sq_nonneg _)) l₀), mul_assoc, entropy_bound_m]
    refine mul_le_mul_of_nonneg_left ?_ C0
    calc (r J : ℝ) ^ 2 * Real.log (2 * r J)
        ≤ ((2 * r J + 1 : ℕ) : ℝ) ^ 2 * Real.log (2 * ((2 * r J + 1 : ℕ) : ℝ)) := by gcongr
      _ = _ := by ring
  have lim := hμ.add ((lam_dominates_odd_multiples h.elliptic_curve_set h.range).cubic_bounded_ratio_tendsto_zero (.of_forall bound))
  rw [add_zero] at lim
  refine le_of_tendsto_of_tendsto ((h.h_invariant_property_holds.U R).2.2) lim ?_
  filter_upwards [σ.n_eventually_positive] with J hu
  rw [← add_div]
  exact div_le_div_of_nonneg_right (hC _ _ _ (h.fin J) (h.int J) (h.one_le J)) hu.le
end construction_data_lattice_data_construction

end lattice_data
end entropy_decomposition_determinant
