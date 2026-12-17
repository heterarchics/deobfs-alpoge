module

public import Proofs.matrix_reindex_compat
public import Proofs.valuation_lattice_convexity

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space

theorem exp_approx_rational_neg_exponent_bound (u : ℝ) {φ : ℝ} (hφ : 0 ≤ φ) : exp_approx_rational u (-φ) ≤ 1 := by
  unfold exp_approx_rational
  split_ifs with h
  · simp [le_antisymm (neg_nonneg.1 h) hφ]
  · exact inv_le_one_of_one_le₀ (by exact_mod_cast Int.one_le_ceil_iff.2 (Real.exp_pos _))

theorem divergence_data.bounded_ratio_tends_to_zero (σ : divergence_data) (c : ℝ) : Tendsto (fun J => c / σ.u J) σ.𝒰 (𝓝 0) :=
  σ.analytic_vanishing_tendsto.const_div_atTop c

theorem divergence_data.perturbed_ratio_preserves_limit (σ : divergence_data) {f g : ℕ → ℝ} {a c : ℝ}
    (hg : Tendsto (fun J => g J / σ.u J) σ.𝒰 (𝓝 a)) (h : ∀ᶠ J in (σ.𝒰 : Filter ℕ), |f J - g J| ≤ c) :
    Tendsto (fun J => f J / σ.u J) σ.𝒰 (𝓝 a) := by
  refine hg.congr_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ (σ.bounded_ratio_tends_to_zero c))
  filter_upwards [h, σ.n_eventually_positive] with J left_kernel_of_one_minus_eps pos
  rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos pos, abs_sub_comm]
  gcongr

theorem divergence_data.log_ratio_tends_to_exponent (σ : divergence_data) (ϑ : ℝ) :
    Tendsto (fun J => Real.log (exp_approx_rational (σ.u J) ϑ) / σ.u J) σ.𝒰 (𝓝 ϑ) := by
  refine σ.perturbed_ratio_preserves_limit (g := fun J => ϑ * σ.u J) (tendsto_const_nhds.congr' ?_)
    (σ.n_eventually_positive.mono fun J left_kernel_of_one_minus_eps => log_approximation_bound left_kernel_of_one_minus_eps.le ϑ)
  filter_upwards [σ.n_eventually_positive] with J left_kernel_of_one_minus_eps using (mul_div_cancel_right₀ _ left_kernel_of_one_minus_eps.ne').symm

namespace lattice_data
open adelic_structure
variable {A : adelic_structure} {σ : divergence_data}

theorem dilogarithm_approximation_bound (d : entropy_structure A) {S : A.M.Sub Unit} (hS : A.sub_module_closure_inductive S) {n : ℚ} (h₀ : 0 < n) (h₁ : n ≤ 1) :
    |d.entropy_adjusted_by_matrix (sub_equiv_congr S (⊤ : A.M.Sub Unit)) (Matrix.fromCols 1 (n • (1 : Matrix Unit Unit ℚ))) -
      (1 - finite_strict_complete_distance.log_cubed_bound S) * Real.log n| ≤ 3 * entropy_bound_m 3 := by
  have unit : IsUnit n := h₀.ne'.isUnit
  have atom_2 : ∀ {U : A.M.Sub Unit}, A.sub_module_closure_inductive U → d.entropy_adjusted_by_matrix U (n • (1 : Matrix Unit Unit ℚ)) = finite_strict_complete_distance.log_cubed_bound U * Real.log n :=
    fun hU => by rw [d.degree_rational_scaling hU _ h₀.ne', d.d_of_identity_eq_zero hU, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_one, zero_add, ← Rat.cast_abs, abs_of_pos h₀]
  have swap : d.entropy_adjusted_by_matrix (sub_equiv_congr S (⊤ : A.M.Sub Unit)) (Matrix.fromCols 1 (n • (1 : Matrix Unit Unit ℚ))) =
      d.entropy_adjusted_by_matrix (sub_equiv_congr (⊤ : A.M.Sub Unit) S) (Matrix.fromCols (n • (1 : Matrix Unit Unit ℚ)) ((1 : ℚ) • 1)) :=
    distance_equivariant d (Equiv.sumComm _ _) (vanishing_product top_vanishing hS) (fun _ => and_comm) (by rintro _ (_ | _) <;> simp)
  have key := d.distance_bound_with_log_correction (t := n • (1 : Matrix Unit Unit ℚ)) top_vanishing
    (by rw [matroid_structure_entropy_decomposition_determinant_2.Sub.submodule_map_smul_matrix_eq unit, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_one]) hS one_pos
    (fun _ _ => by
      simpa [abs_of_pos (show (0 : ℝ) < n by exact_mod_cast h₀)] using (show (n : ℝ) ≤ 1 by exact_mod_cast h₁))
  rw [entropy_structure.entropy_with_trivial_index, top_inf_eq, matroid_structure_entropy_decomposition_determinant_2.Sub.submodule_comap_smul_matrix_eq unit, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_comap_one, atom_2 hS, atom_2 top_vanishing,
    ← swap] at key
  have mass : finite_strict_complete_distance.log_cubed_bound (⊤ : A.M.Sub Unit) = 1 := A.mass
  refine (congrArg abs ?_).trans_le key
  simp only [mass, Rat.cast_one, Real.log_one]
  ring

theorem ultrafilter_limit_monotone_in_subsets {S S' : ℕ → A.M.Sub Unit} (h : ∀ J, A.sub_module_closure_inductive (S J)) (h' : ∀ J, A.sub_module_closure_inductive (S' J))
    (le : ∀ J, S J ≤ S' J) : (sub_2 S h : lattice_data A σ) ≤ sub_2 S' h' :=
  canonical_le_canonical.2 ⟨fun _ => if_then_pick ℚ id, permutation_matrix_exponentially_small _, .of_forall fun J x hx => by
    rw [reindex_map_apply_eq_comp]
    exact ⟨le J hx, rfl⟩⟩

theorem ultrafilter_limit_bounded_by_upper_bound {S : ℕ → A.M.Sub Unit} (h : ∀ J, A.sub_module_closure_inductive (S J)) : (sub_2 S h : lattice_data A σ) ≤ o :=
  ultrafilter_limit_monotone_in_subsets h _ fun _ => le_top

theorem weight_eval_tendsto (S : ℕ → A.M.Sub Unit) :
    Tendsto (fun J => finite_strict_complete_distance.log_cubed_bound (S J)) σ.𝒰 (𝓝 (ultrafilter_limit_ennreal σ.𝒰 fun J => finite_strict_complete_distance.log_cubed_bound (S J))) :=
  ultrafilter_limit_tendsto_ultrafilter_limit_completeness σ.𝒰 (C := 1) (.of_forall fun J => by
    rw [abs_of_nonneg (finite_strict_complete_distance.rank_nonneg_matrix_rank_submodule _), ← A.mass]
    exact finite_strict_complete_distance.rank_mono_x le_top)

variable {d : entropy_structure A} (R : (filtration_matroid d σ).Real)

theorem upper_bound_power_le_opaque {S : ℕ → A.M.Sub Unit} (h : ∀ J, A.sub_module_closure_inductive (S J)) : R.U (sub_2 S h) ≤ R.C.o.pow Unit := by
  rw [ring_like_structure_on_relation.sub_pow_unit_eq_id, ← R.h_shift_eq]
  exact R.mono (ultrafilter_limit_bounded_by_upper_bound h)

theorem scaled_upper_bound_equals_limit {S : ℕ → A.M.Sub Unit} (h : ∀ J, A.sub_module_closure_inductive (S J)) {φ : ℝ} (hφ : 0 ≤ φ) :
    R.C.cross_rel (R.U (sub_2 S h)) φ = φ * ultrafilter_limit_ennreal σ.𝒰 fun J => finite_strict_complete_distance.log_cubed_bound (S J) := by
  have lim := σ.perturbed_ratio_preserves_limit (a := (1 - ultrafilter_limit_ennreal σ.𝒰 fun J => finite_strict_complete_distance.log_cubed_bound (S J)) * -φ) ?_
    (.of_forall fun J => dilogarithm_approximation_bound d (h J) (exp_approx_rational_is_positive (σ.u J) (-φ)) (exp_approx_rational_neg_exponent_bound _ hφ))
  · have atom_2 := tendsto_nhds_unique (tendsto_of_constructed_object R φ (w := h) (r := unit_rank_bound σ) (n := unit_matrix_norm_bound σ)) lim
    have h_one_mem_l := R.C.T_o_in_C_unit Unit
    rw [ring_like_structure_on_relation.cross_rel, ← distance_structure_entropy_decomposition_determinant.rel_sup_right, ring_like_structure_on_relation.rel_toReal_difference (R.C.sup_power_mem φ _ (R.mem _))
      (ring_like_structure_on_relation.eval_of_le_member_in_le φ h_one_mem_l) le_sup_right, ring_like_structure_on_relation.eval_shifts_degree_by_card φ h_one_mem_l, norm_structure_entropy_decomposition_determinant.rank_of_zero_is_zero]
    refine (congrArg (· - _) atom_2).trans ?_
    simp only [Fintype.card_unit, Nat.cast_one]
    ring
  · simpa only [mul_div_assoc] using (tendsto_const_nhds.sub (weight_eval_tendsto S)).mul (σ.log_ratio_tends_to_exponent (-φ))

theorem upper_bound_equals_limsup {S : ℕ → A.M.Sub Unit} (h : ∀ J, A.sub_module_closure_inductive (S J)) :
    R.C.rank_in_subset (R.U (sub_2 S h)) = ultrafilter_limit_ennreal σ.𝒰 fun J => finite_strict_complete_distance.log_cubed_bound (S J) :=
  (scaled_upper_bound_equals_limit R h zero_le_one).trans (one_mul _)

theorem admissible_sub_limit_is_c_admissible {S : ℕ → A.M.Sub Unit} (h : ∀ J, A.sub_module_closure_inductive (S J)) : R.C.is_admissible_sub (R.U (sub_2 S h)) :=
  (ring_like_structure_on_relation.linear_iff_weight_is_linear (R.mem _) (upper_bound_power_le_opaque R h)).2 fun φ hφ => by rw [scaled_upper_bound_equals_limit R h hφ, upper_bound_equals_limsup]

theorem meet_preserves_upper_bound {S S' : ℕ → A.M.Sub Unit} (h : ∀ J, A.sub_module_closure_inductive (S J)) (h' : ∀ J, A.sub_module_closure_inductive (S' J))
    (e : Tendsto (fun J => valued_lattice.rel (S J) (S' J)) σ.𝒰 (𝓝 0)) :
    R.U (sub_2 (fun J => S J ⊓ S' J) fun J => vanishing_inter (h J) (h' J)) = R.U (sub_2 S h) := by
  refine (admissible_sub_limit_is_c_admissible R _).eq_of_le_and_rev_le (admissible_sub_limit_is_c_admissible R h) (R.mono (ultrafilter_limit_monotone_in_subsets _ _ fun _ => inf_le_left)) ?_
  rw [upper_bound_equals_limsup, upper_bound_equals_limsup]
  exact (sub_eq_zero.1 (tendsto_nhds_unique ((weight_eval_tendsto S).sub (weight_eval_tendsto fun J => S J ⊓ S' J)) e)).le

end lattice_data
end entropy_decomposition_determinant
