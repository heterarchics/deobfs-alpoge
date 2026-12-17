module

public import Proofs.limit_upper_convergence
public import Proofs.unit_lattice_approximation
public import Proofs.ultrafilter_limit_weights
public import Proofs.lattice_join_bounds

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space

namespace divergence_data
variable {σ : divergence_data} {m m' : ℕ → ℕ}
def cubic_dominated_by_u_cubic_dominated_bounds (σ : divergence_data) (m : ℕ → ℕ) : Prop := ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), (m J : ℝ) ^ 3 ≤ c * σ.u J

theorem u_eventually_ge_one (σ : divergence_data) : ∀ᶠ J in (σ.𝒰 : Filter ℕ), 1 ≤ σ.u J := σ.analytic_vanishing_tendsto.eventually_ge_atTop 1

theorem cubic_dominated_by_u_cubic_dominated_bounds.mono (h : σ.cubic_dominated_by_u_cubic_dominated_bounds m) (le : ∀ J, m' J ≤ m J) : σ.cubic_dominated_by_u_cubic_dominated_bounds m' :=
  h.imp fun _ hc => hc.mono fun J left_kernel_of_one_minus_eps => (pow_le_pow_left₀ (by positivity) (Nat.cast_le.2 (le J)) 3).trans left_kernel_of_one_minus_eps

theorem cubic_dominated_by_u_cubic_dominated_bounds.add (h : σ.cubic_dominated_by_u_cubic_dominated_bounds m) (h' : σ.cubic_dominated_by_u_cubic_dominated_bounds m') : σ.cubic_dominated_by_u_cubic_dominated_bounds fun J => m J + m' J := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  refine ⟨4 * (c + c'), ?_⟩
  filter_upwards [hc, hc'] with J h h'
  have := add_pow_le (Nat.cast_nonneg (α := ℝ) (m J)) (Nat.cast_nonneg (m' J)) 3
  push_cast
  norm_num at this
  linarith

theorem cubic_dominated_by_u_cubic_dominated_bounds.decay_condition_scalar_mul (h : σ.cubic_dominated_by_u_cubic_dominated_bounds m) (k : ℕ) : σ.cubic_dominated_by_u_cubic_dominated_bounds fun J => k * m J := by
  obtain ⟨c, hc⟩ := h
  refine ⟨k ^ 3 * c, hc.mono fun J left_kernel_of_one_minus_eps => ?_⟩
  push_cast
  rw [mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left left_kernel_of_one_minus_eps (by positivity)

theorem constant_one_satisfies (σ : divergence_data) : σ.cubic_dominated_by_u_cubic_dominated_bounds fun _ => 1 := ⟨1, σ.u_eventually_ge_one.mono fun J left_kernel_of_one_minus_eps => by simpa using left_kernel_of_one_minus_eps⟩

theorem cubic_dominated_by_u_cubic_dominated_bounds.bounded_ratio_tends_to_zero (h : σ.cubic_dominated_by_u_cubic_dominated_bounds m) {f : ℕ → ℝ} {C : ℝ}
    (hf : ∀ᶠ J in (σ.𝒰 : Filter ℕ), |f J| ≤ C * (m J * entropy_bound_m (m J))) :
    Tendsto (fun J => f J / σ.u J) σ.𝒰 (𝓝 0) := by
  have lim := (lattice_data.over_u_tends_to_zero h).const_mul C
  rw [mul_zero] at lim
  refine squeeze_zero_norm' ?_ lim
  filter_upwards [hf, σ.u_eventually_ge_one] with J left_kernel_of_one_minus_eps hu
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (a := σ.u J) (by linarith), ← mul_div_assoc]
  gcongr

theorem cubic_dominated_by_u_cubic_dominated_bounds.over_u_tends_to_zero (h : σ.cubic_dominated_by_u_cubic_dominated_bounds m) : Tendsto (fun J => entropy_bound_m (m J) / σ.u J) σ.𝒰 (𝓝 0) := by
  refine h.bounded_ratio_tends_to_zero (C := 1) (.of_forall fun J => ?_)
  rw [abs_of_nonneg (nonneg_entropy_decomposition_determinant_3 _), one_mul]
  rcases Nat.eq_zero_or_pos (m J) with e | e
  · simp [e, entropy_bound_m]
  · exact le_mul_of_one_le_left (nonneg_entropy_decomposition_determinant_3 _) (Nat.one_le_cast.2 e)

end divergence_data

namespace lattice_data
open adelic_structure
variable {A : adelic_structure} {σ : divergence_data} {l : lattice_data A σ} {S : ℕ → A.M.Sub Unit}

theorem l_invariant_characterization {hS : ∀ J, A.sub_module_closure_inductive (S J)} {ϑ : ℝ} :
    shift_label ϑ (sub_2 S hS) ≤ l ↔ equiv_structure σ S (fun J => exp_approx_rational (σ.u J) ϑ • 1) l.S l.t :=
  le_iff_le_limsup.trans (le_column_reindex_right (S' := S) (t' := fun J => exp_approx_rational (σ.u J) ϑ • 1) fun _ => Fintype.equivFin Unit)

variable {d : entropy_structure A} (R : (filtration_matroid d σ).Real)
theorem tendsto_normalized_matrix_expression (h : l.is_below_scaled_zero) (hS : ∀ J, A.sub_module_closure_inductive (S J)) (φ : ℝ) :
    Tendsto (fun J => d.entropy_adjusted_by_matrix (sub_equiv_congr (l.S J) (S J)) (Matrix.fromCols (l.t J) (exp_approx_rational (σ.u J) φ • 1)) / σ.u J) σ.𝒰
      (𝓝 (R.C.tonorm_structure_entropy_decomposition_determinant.atom_2 (R.U l ⊔ R.C.power_2 (-φ) (R.U (sub_2 S hS))))) := by
  have lim := ((h.mono (l_le_join_left l (shift_label φ (sub_2 S hS)))).U R).2.2
  rw [upper_closure_of_join_eq_sup, show R.U (shift_label φ (sub_2 S hS)) = _ from R.shift_power_identity φ _] at lim
  refine lim.congr fun J => ?_
  rw [binary_sum, evaluation_preserved_under_construction]
  congr 1
  refine distance_equivariant d ((Equiv.refl _).sumCongr (Fintype.equivFin Unit)) (vanishing_product (l.word J) (hS J))
    (fun x => and_congr Iff.rfl mem_equiv_iff) ?_
  rintro k (i | i) <;> rfl

end lattice_data
end entropy_decomposition_determinant
