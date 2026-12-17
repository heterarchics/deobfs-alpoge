module

public import Proofs.step_function_boundedness
public import Proofs.cubic_dominated_bounds
import Proofs.submodule_reindex_membership

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
namespace lattice_data
open adelic_structure
variable {A : adelic_structure} {σ : divergence_data}

theorem abs_rpow_eq_exp_log {x : ℚ} (hx : x ≠ 0) (i : ℤ) :
    |((x ^ i : ℚ) : ℝ)| = Real.exp (i * Real.log |(x : ℝ)|) := by
  rw [← Real.log_zpow, Real.exp_log (zpow_pos (by positivity) i), Rat.cast_zpow, abs_zpow]

def single_entry_matrix_lattice_data_construction (x : ℚ) (r : ℕ) (a : ℝ) (N : ℚ) : Matrix (Fin (2 * r + 1)) Unit ℚ :=
  .of fun i _ => if ((i : ℕ) : ℤ) - r = max ⌈a⌉ (-r) then N * x ^ (-(((i : ℕ) : ℤ) - r)) else 0

theorem single_entry_matrix_norm_bound {x : ℚ} (hx : 1 ≤ |x|) (r : ℕ) (a : ℝ) {N : ℚ} (hN : 0 < N) :
    matrix_bounded_by_entropy_decomposition_determinant (single_entry_matrix_lattice_data_construction x r a N) (Real.exp (Real.log N - a * Real.log |(x : ℝ)|)) := fun i _ => by
  have hx' : (1 : ℝ) ≤ |(x : ℝ)| := by exact_mod_cast hx
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [single_entry_matrix_lattice_data_construction, Matrix.of_apply]
  split_ifs with h
  · rw [Rat.cast_mul, abs_mul, abs_rpow_eq_exp_log (abs_pos.1 (one_pos.trans_le hx)), abs_of_pos hN',
      sub_eq_add_neg (Real.log N), Real.exp_add, Real.exp_log hN', ← neg_mul]
    gcongr
    · exact Real.log_nonneg hx'
    · rw [h, Int.cast_neg, neg_le_neg_iff]
      exact (Int.le_ceil a).trans (Int.cast_le.2 (le_max_left _ _))
  · simpa using (Real.exp_pos _).le

theorem step_bound_single_entry {z : A.M.F} {r : ℕ} (hz : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations z r) {x : ℚ} (hx : x ≠ 0) (a : ℝ) (N : ℚ)
    {S : A.M.Sub Unit} (hS : S ≤ z.step a) :
    perm_preserves_agreement_sets (single_entry_matrix_lattice_data_construction x r a N) S (N • 1) (step_submodule_from_function z r) (power_matrix_unit_fin x r) := fun w hw => by
  have col : ∀ i, base_tag_true A.M.W (single_entry_matrix_lattice_data_construction x r a N) w i = single_entry_matrix_lattice_data_construction x r a N i () • w () := fun i => by simp [mulVec_apply_x]
  constructor
  · refine submodule_reindex_membership.pi_sub_mem_iff.2 fun i => ?_
    rw [col, single_entry_matrix_lattice_data_construction, Matrix.of_apply]
    split_ifs with h
    · have le : z.step a ≤ z.step (((i : ℕ) : ℝ) - r) := by
        have e : ((i : ℕ) : ℝ) - r = (max ⌈a⌉ (-r) : ℤ) := by exact_mod_cast h
        rcases max_choice ⌈a⌉ (-r) with h' | h' <;> rw [e, h']
        · exact (hz.1 a).le
        · exact_mod_cast hz.2.1.ge.trans' le_top
      exact Submodule.smul_mem _ _ (le (hS hw))
    · rw [zero_smul]
      exact Submodule.zero_mem _
  · rcases le_or_gt a r with h | h
    · have h' : ⌈a⌉ ≤ r := Int.ceil_le.2 (by exact_mod_cast h)
      let j : Fin (2 * r + 1) := ⟨(max ⌈a⌉ (-r) + r).toNat, by omega⟩
      have hj : ((j : ℕ) : ℤ) - r = max ⌈a⌉ (-r) := by simp only [j]; omega
      funext u
      rw [matrix_toLin_smul_apply, mulVec_one_x, mulVec_apply_x, Finset.sum_eq_single j (fun i _ hi => ?_) (by simp), col, smul_smul, single_entry_matrix_lattice_data_construction,
        Matrix.of_apply, ite_eq_left hj, power_matrix_unit_fin, mul_left_comm, ← zpow_add₀ hx, add_neg_cancel, zpow_zero, mul_one]
      · rfl
      · rw [col, single_entry_matrix_lattice_data_construction, Matrix.of_apply, ite_eq_right fun e => hi (Fin.ext (by omega)), zero_smul, _root_.smul_zero]
    · rw [submodule_reindex_membership.mem_submodule_bot_iff.1 ((hz.exists_bounded.high a h).le (hS hw)), map_zero, map_zero, map_zero]

variable {lam r : ℕ → ℕ} {c : ℕ} {z : ℕ → A.M.F} {x : ℕ → ℚ} {ξ : ℝ}

theorem doubled_rank_is_admissible (hl : σ.cubic_dominated_by_u_cubic_dominated_bounds lam) (hr : ∀ J, r J ≤ c * lam J) : σ.cubic_dominated_by_u_cubic_dominated_bounds fun J => 2 * r J + 1 :=
  (((hl.has_integral_value_smul c).mono hr).has_integral_value_smul 2).add σ.constant_one_satisfies

theorem uniform_norm_bound_exists (hr : ∀ J, r J ≤ c * lam J) (h₁ : ∀ J, 1 ≤ |x J|)
    (hx : Tendsto (fun J => lam J * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰 (𝓝 ξ)) :
    ∃ C : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), matrix_bounded_by_entropy_decomposition_determinant (power_matrix_unit_fin (x J) (r J)) (Real.exp (C * σ.u J)) := by
  refine ⟨c * (ξ + 1), ?_⟩
  filter_upwards [hx.eventually_le_const (lt_add_one ξ), σ.n_eventually_positive] with J left_kernel_of_one_minus_eps hu k i
  have log : 0 ≤ Real.log |(x J : ℝ)| := Real.log_nonneg (by exact_mod_cast h₁ J)
  have le : ((((i : ℕ) : ℤ) - r J : ℤ) : ℝ) ≤ c * lam J := by
    have := i.2
    have := hr J
    exact_mod_cast (by omega : ((i : ℕ) : ℤ) - r J ≤ (c * lam J : ℕ))
  rw [power_matrix_unit_fin, abs_rpow_eq_exp_log (abs_pos.1 (one_pos.trans_le (h₁ J))), Real.exp_le_exp]
  rw [div_le_iff₀ hu] at left_kernel_of_one_minus_eps
  refine (mul_le_mul_of_nonneg_right le log).trans ?_
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left left_kernel_of_one_minus_eps c.cast_nonneg

structure construction_data_lattice_data_construction (σ : divergence_data) (lam : ℕ → ℕ) (c : ℕ) (z : ℕ → A.M.F) (r : ℕ → ℕ) (x : ℕ → ℚ) (ξ : ℝ) : Prop where
  cubic_nonneg_leading_coeff_nonneg : σ.cubic_dominated_by_u_cubic_dominated_bounds lam
  fin : ∀ J, A.finite_step_range_condition (z J)
  int : ∀ J, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (z J) (r J)
  range : ∀ J, r J ≤ c * lam J
  one_le : ∀ J, 1 ≤ |x J|
  lim : Tendsto (fun J => lam J * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰 (𝓝 ξ)

namespace construction_data_lattice_data_construction
variable (h : construction_data_lattice_data_construction σ lam c z r x ξ)
def singleton_submodule : lattice_data A σ :=
  ⟨fun J => 2 * r J + 1, fun J => step_submodule_from_function (z J) (r J), fun J => power_matrix_unit_fin (x J) (r J),
    fun J => truncation_is_valid (h.fin J) _, doubled_rank_is_admissible h.cubic_nonneg_leading_coeff_nonneg h.range, uniform_norm_bound_exists h.range h.one_le h.lim⟩

theorem step_bound_linear (b : ℝ) {S : ℕ → A.M.Sub Unit} (hS : ∀ J, A.sub_module_closure_inductive (S J))
    (le : ∀ J, S J ≤ (z J).step (b * lam J)) : shift_label (ξ * b) (sub_2 S hS) ≤ h.singleton_submodule := by
  refine l_invariant_characterization.2 ⟨fun J => single_entry_matrix_lattice_data_construction (x J) (r J) (b * lam J) (exp_approx_rational (σ.u J) (ξ * b)), fun ε hε => ?_,
    .of_forall fun J => step_bound_single_entry (h.int J) (abs_pos.1 (one_pos.trans_le (h.one_le J))) _ _ (le J)⟩
  have lim := (σ.log_ratio_tends_to_exponent (ξ * b)).sub (h.lim.const_mul b)
  rw [mul_comm b ξ, sub_self] at lim
  filter_upwards [lim.eventually_le_const hε, σ.n_eventually_positive] with J left_kernel_of_one_minus_eps hu k i
  refine (single_entry_matrix_norm_bound (h.one_le J) _ _ (exp_approx_rational_is_positive _ _) k i).trans (Real.exp_le_exp.2 ?_)
  rwa [← mul_div_assoc, ← sub_div, div_le_iff₀ hu, ← mul_assoc] at left_kernel_of_one_minus_eps

theorem step_bound_negative_c : shift_label (ξ * -c) o ≤ h.singleton_submodule :=
  h.step_bound_linear (-c) _ fun J => ((h.int J).exists_bounded.low _ (by
    rw [neg_mul, neg_le_neg_iff]
    exact_mod_cast h.range J)).ge

theorem main_construction_nontrivial : h.singleton_submodule.is_below_scaled_zero := ⟨ξ * c, by simpa only [mul_neg] using h.step_bound_negative_c⟩

theorem lower_bound_on_limit {d : entropy_structure A} (R : (filtration_matroid d σ).Real) {μ : ℝ}
    (hμ : Tendsto (fun J => (z J).step_mean * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰 (𝓝 μ)) :
    R.C.tonorm_structure_entropy_decomposition_determinant.atom_2 (R.U h.singleton_submodule) ≤ μ := by
  obtain ⟨C, hC, h_entropy_bound_4⟩ := d.determinant_main_bound
  have err : Tendsto (fun J => C * (r J : ℝ) ^ 2 * Real.log (2 * r J) / σ.u J) σ.𝒰 (𝓝 0) := by
    refine ((h.cubic_nonneg_leading_coeff_nonneg.has_integral_value_smul c).mono h.range).bounded_ratio_tends_to_zero (C := C) (.of_forall fun J => le_of_eq ?_)
    rw [show C * (r J : ℝ) ^ 2 * Real.log (2 * r J) = C * (r J * entropy_bound_m (r J)) by rw [entropy_bound_m]; ring]
    exact abs_of_nonneg (mul_nonneg hC (mul_nonneg (r J).cast_nonneg (nonneg_something _)))
  refine le_of_tendsto_of_tendsto (h.main_construction_nontrivial.U R).2.2 (add_zero μ ▸ hμ.add err) ?_
  filter_upwards [σ.n_eventually_positive] with J hu
  rw [← add_div]
  gcongr
  exact h_entropy_bound_4 _ _ _ (h.fin J) (h.int J) (h.one_le J)
end construction_data_lattice_data_construction

end lattice_data
end entropy_decomposition_determinant
