module

public import Proofs.ultrafilter_density_labels
public import Proofs.continuous_lub_embedding
public import Proofs.measure_limit_convergence
public import Proofs.ladder_lattice_join

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space

namespace divergence_data
variable {σ : divergence_data} {m m' : ℕ → ℕ}
def cubic_bounded_by_u (σ : divergence_data) (m : ℕ → ℕ) : Prop :=
  ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), (m J : ℝ) ^ 3 ≤ c * σ.u J

theorem u_eventually_at_least_one (σ : divergence_data) : ∀ᶠ J in (σ.𝒰 : Filter ℕ), 1 ≤ σ.u J := by
  exact σ.analytic_vanishing_tendsto.eventually_ge_atTop 1
theorem cubic_bounded_by_u.mono (h : σ.cubic_bounded_by_u m) (le : ∀ J, m' J ≤ m J) : σ.cubic_bounded_by_u m' := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, hc.mono fun J left_kernel_of_one_minus_eps => le_trans (by gcongr; exact le J) left_kernel_of_one_minus_eps⟩
theorem cubic_bounded_by_u.add (h : σ.cubic_bounded_by_u m) (h' : σ.cubic_bounded_by_u m') : σ.cubic_bounded_by_u fun J => m J + m' J := by
  exact approximate_embedding_pairing.cubic_dominated_by_u_approximate_embedding_pairing.add h h'
theorem cubic_bounded_by_u.small_scalar_mul (h : σ.cubic_bounded_by_u m) (k : ℕ) : σ.cubic_bounded_by_u fun J => k * m J := by
  obtain ⟨c, hc⟩ := h
  refine ⟨k ^ 3 * c, hc.mono fun J left_kernel_of_one_minus_eps => ?_⟩
  push_cast
  rw [mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left left_kernel_of_one_minus_eps (by positivity)
theorem constant_one_cubic_bounded (σ : divergence_data) : σ.cubic_bounded_by_u fun _ => 1 := by
  exact approximate_embedding_pairing.const_cubic_dominated_approximate_embedding_pairing_3 σ 1
theorem cubic_bounded_by_u.cubic_bounded_ratio_tendsto_zero (h : σ.cubic_bounded_by_u m) {f : ℕ → ℝ} {C : ℝ}
    (hf : ∀ᶠ J in (σ.𝒰 : Filter ℕ), |f J| ≤ C * (m J * entropy_bound_m (m J))) :
    Tendsto (fun J => f J / σ.u J) σ.𝒰 (𝓝 0) := by
  have hC := (lattice_data.m_times_w_over_u_tends_to_zero h).const_mul |C|
  rw [mul_zero] at hC
  refine squeeze_zero_norm' ?_ hC
  filter_upwards [hf, approximate_embedding_pairing.u_eventually_positive_approximate_embedding_pairing σ] with J left_kernel_of_one_minus_eps pos
  rw [Real.norm_eq_abs, abs_div, abs_of_pos pos, mul_div_assoc']
  gcongr
  exact left_kernel_of_one_minus_eps.trans (mul_le_mul_of_nonneg_right (le_abs_self C)
    (mul_nonneg (Nat.cast_nonneg _) (nonneg_entropy_decomposition_determinant_5 _)))
theorem cubic_bounded_by_u.m_times_w_over_u_tends_to_zero (h : σ.cubic_bounded_by_u m) : Tendsto (fun J => entropy_bound_m (m J) / σ.u J) σ.𝒰 (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [approximate_embedding_pairing.cubic_dominated_by_u_approximate_embedding_pairing.entropy_bound_log_upper h (half_pos hε), approximate_embedding_pairing.u_eventually_positive_approximate_embedding_pairing σ] with J left_kernel_of_one_minus_eps pos
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (nonneg_entropy_decomposition_determinant_5 _) pos.le), div_lt_iff₀ pos]
  linarith [mul_pos hε pos]
end divergence_data

namespace lattice_data
open matroid_structure_entropy_decomposition_determinant_3
variable {A : matroid_structure_entropy_decomposition_determinant_3} {σ : divergence_data} {l : lattice_data A σ} {S : ℕ → A.M.Sub Unit}

theorem scaling_ineq_equiv {hS : ∀ J, A.sub_module_closure_inductive (S J)} {ϑ : ℝ} :
    shift_label ϑ (comp_2 S hS) ≤ l ↔ morphism_structure σ S (fun J => exp_approx_rational (σ.u J) ϑ • 1) l.S l.t := by
  exact le_iff_approx.trans (approx_le_reindex (S' := S) (t' := fun J => exp_approx_rational (σ.u J) ϑ • 1)
    fun _ => Fintype.equivFin Unit)
variable {d : entropy_structure A} (R : (filtration_matroid d σ).Real)
theorem matrix_ratio_tendsto_limit (h : l.is_below_scaled_zero) (hS : ∀ J, A.sub_module_closure_inductive (S J)) (φ : ℝ) :
    Tendsto (fun J => d.entropy_adjusted_by_matrix (add_bounded_sub_properties (l.S J) (S J))
      (Matrix.fromCols (l.t J) (exp_approx_rational (σ.u J) φ • 1)) / σ.u J) σ.𝒰
      (𝓝 (R.C.toadmissible_lattice_structure_entropy_decomposition_determinant_3.lub_value (R.U l ⊔ R.C.power_2 (-φ) (R.U (comp_2 S hS))))) := by
  have lim := ((h.mono (left_le_meet l (shift_label φ (comp_2 S hS)))).U R).2.2
  have e : R.U (shift_label φ (comp_2 S hS)) = R.C.power_2 (-φ) (R.U (comp_2 S hS)) := R.shift_power_identity φ _
  rw [join_preserves_upper_bound R, e] at lim
  refine lim.congr fun J => congrArg (· / σ.u J) ((derivative_invariant_under_canonical d J).trans ?_)
  refine dominant_weight_invariance_under_equiv d ((Equiv.refl _).sumCongr (Fintype.equivFin Unit))
    (good_closed_under_sum_type (l.word J) (hS J)) (fun x => ?_) ?_
  · change _ ∧ _ ↔ _ ∧ _
    exact and_congr Iff.rfl mem_reindex_iff_comp
  · rintro k (a | u) <;> rfl
end lattice_data
end entropy_decomposition_determinant
