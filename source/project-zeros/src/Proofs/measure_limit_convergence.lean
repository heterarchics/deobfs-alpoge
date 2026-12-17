module

public import Proofs.matrix_approx_reindex
public import Proofs.filter_shift_convexity

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space

theorem negative_bound (u : ℝ) {φ : ℝ} (hφ : 0 ≤ φ) : exp_approx_rational u (-φ) ≤ 1 := by
  unfold exp_approx_rational
  split_ifs with h
  · simp [le_antisymm (neg_nonneg.1 h) hφ]
  · exact inv_le_one_of_one_le₀ (by exact_mod_cast Int.one_le_ceil_iff.2 (Real.exp_pos _))
theorem divergence_data.cubic_bounded_ratio_tendsto_zero (σ : divergence_data) (c : ℝ) : Tendsto (fun J => c / σ.u J) σ.𝒰 (𝓝 0) :=
  tendsto_const_nhds.div_atTop σ.analytic_vanishing_tendsto
theorem divergence_data.perturbation_preserves_limit_entropy_decomposition_determinant (σ : divergence_data) {f g : ℕ → ℝ} {a c : ℝ}
    (hg : Tendsto (fun J => g J / σ.u J) σ.𝒰 (𝓝 a))
    (h : ∀ᶠ J in (σ.𝒰 : Filter ℕ), |f J - g J| ≤ c) :
    Tendsto (fun J => f J / σ.u J) σ.𝒰 (𝓝 a) := by
  refine approximate_embedding_pairing.squeeze_equiv (fun ε hε => ?_) (fun ε hε => ?_) hg <;>
  filter_upwards [h, approximate_embedding_pairing.u_dominates_constant σ c hε] with J h h' <;> linarith [abs_le.1 h]
theorem divergence_data.log_over_u_tends_to_theta (σ : divergence_data) (ϑ : ℝ) :
    Tendsto (fun J => Real.log (exp_approx_rational (σ.u J) ϑ) / σ.u J) σ.𝒰 (𝓝 ϑ) :=
  approximate_embedding_pairing.log_approx_over_u_tends σ ϑ
namespace lattice_data
open matroid_structure_entropy_decomposition_determinant_3
variable {A : matroid_structure_entropy_decomposition_determinant_3} {σ : divergence_data}

theorem integral_approx_bound_lattice_data_construction (d : entropy_structure A) {S : A.M.Sub Unit} (hS : A.sub_module_closure_inductive S)
    {n : ℚ} (h₀ : 0 < n) (h₁ : n ≤ 1) :
    |d.entropy_adjusted_by_matrix (add_bounded_sub_properties S (⊤ : A.M.Sub Unit)) (Matrix.fromCols 1 (n • (1 : Matrix Unit Unit ℚ))) -
      (1 - finite_strict_complete_distance.is_pow_of_succ S) * Real.log n| ≤ 3 * entropy_bound_m 3 := by
  have hn := h₀.ne'
  have hnR : (0 : ℝ) < n := by exact_mod_cast h₀
  have key := d.height_approximation_error (S₀ := (⊤ : A.M.Sub Unit)) (t := 1) top_submodule_is_good (matroid_structure_entropy_decomposition_determinant_4.Sub.map_one_eq_self _) hS
    (inv_pos.2 h₀) fun _ _ => by simpa using (one_le_inv₀ hnR).2 (by exact_mod_cast h₁)
  rw [entropy_structure.entropy_with_trivial_index, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_one_eq_self_matrix_split_and_selection, top_inf_eq, d.height_identity_matrix_zero hS, d.height_identity_matrix_zero top_submodule_is_good] at key
  have swap_flag : d.entropy_adjusted_by_matrix (add_bounded_sub_properties S ⊤) (Matrix.fromCols 1 (n • (1 : Matrix Unit Unit ℚ))) =
      d.entropy_adjusted_by_matrix (add_bounded_sub_properties ⊤ S) (n • Matrix.fromCols (1 : Matrix Unit Unit ℚ) (n⁻¹ • 1)) :=
    dominant_weight_invariance_under_equiv d (Equiv.sumComm Unit Unit) (good_closed_under_sum_type top_submodule_is_good hS) (fun _ => and_comm)
      (by rintro _ (_ | _) <;> simp [hn])
  have g_S_bound :
      (add_bounded_sub_properties (⊤ : A.M.Sub Unit) S).map (Matrix.fromCols (1 : Matrix Unit Unit ℚ) (n⁻¹ • 1)) = ⊤ :=
    top_le_iff.1 fun y _ => ⟨Sum.elim y 0, matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_sup.2 ⟨trivial, S.1.zero_mem⟩, by
      funext k; cases k; simp [mulVec_apply_x, Fintype.sum_sum_type]⟩
  rw [swap_flag, d.height_scalar_mult_height_and_prime_bounds (good_closed_under_sum_type top_submodule_is_good hS) _ hn, g_S_bound, finite_strict_complete_distance.rank_top_formula, A.mass, abs_of_pos hnR]
  simp only [Fintype.card_unit, Nat.cast_one, mul_one, Nat.reduceAdd, Real.log_inv,
    Rat.cast_inv] at key ⊢
  convert key using 2
  ring
theorem limit_monotone_in_subsets {S S' : ℕ → A.M.Sub Unit} (h : ∀ J, A.sub_module_closure_inductive (S J)) (h' : ∀ J, A.sub_module_closure_inductive (S' J))
    (le : ∀ J, S J ≤ S' J) : (comp_2 S h : lattice_data A σ) ≤ comp_2 S' h' :=
  canonical_le_iff_relation.2 ⟨fun _ => 1, bounded_of_entrywise_bound fun J k i => by cases k; cases i; simp,
    .of_forall fun J x hx => ⟨by rw [matrix_vec_mul_one]; exact matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le.1 (le J) hx, by simp [matrix_vec_mul_one]⟩⟩
theorem limit_bounded_by_o {S : ℕ → A.M.Sub Unit} (h : ∀ J, A.sub_module_closure_inductive (S J)) : (comp_2 S h : lattice_data A σ) ≤ o :=
  limit_monotone_in_subsets h (fun _ => top_submodule_is_good) fun _ => le_top
theorem weak_word_continuity (S : ℕ → A.M.Sub Unit) :
    Tendsto (fun J => finite_strict_complete_distance.is_pow_of_succ (S J)) σ.𝒰 (𝓝 (ultrafilter_limit_ennreal σ.𝒰 fun J => finite_strict_complete_distance.is_pow_of_succ (S J))) := by
  refine tendsto_to_supremum σ.𝒰 (C := 1) (.of_forall fun J => abs_le.2 ⟨?_, ?_⟩)
  · exact neg_one_lt_zero.le.trans ENNReal.toReal_nonneg
  · exact (finite_strict_complete_distance.val_strictMono_x.monotone le_top).trans (by rw [finite_strict_complete_distance.rank_top_formula, A.mass, mul_one]; simp)
variable {d : entropy_structure A} (R : (filtration_matroid d σ).Real)

theorem upper_integral_bound_lattice_data_construction {S : ℕ → A.M.Sub Unit} (h : ∀ J, A.sub_module_closure_inductive (S J)) :
    R.U (comp_2 S h) ≤ R.C.o.pow Unit := by
  rw [ring_like_structure_on_relation.sub_pow_unit_eq_id]
  exact (R.mono (limit_bounded_by_o h)).trans R.h_shift_eq.le
theorem upper_integral_scaling {S : ℕ → A.M.Sub Unit} (h : ∀ J, A.sub_module_closure_inductive (S J)) {φ : ℝ} (hφ : 0 ≤ φ) :
    R.C.cross_rel (R.U (comp_2 S h)) φ = φ * ultrafilter_limit_ennreal σ.𝒰 fun J => finite_strict_complete_distance.is_pow_of_succ (S J) := by
  have v := tendsto_nhds_unique (tendsto_of_canonical_element R φ (S := S) (t := fun _ => 1) (w := h)
    (r := unit_card_cubed_bounded σ) (n := identity_matrix_norm_bound σ)) (σ.perturbation_preserves_limit_entropy_decomposition_determinant
      (((tendsto_const_nhds.sub (weak_word_continuity S)).mul (σ.log_over_u_tends_to_theta (-φ))).congr fun J =>
        (mul_div_assoc _ _ _).symm)
      (.of_forall fun J => integral_approx_bound_lattice_data_construction d (h J) (positivity_entropy_decomposition_determinant _ _) (negative_bound _ hφ)))
  rw [ring_like_structure_on_relation.cross_rel, ← R.C.rel_sup_right_eq_submodule_relation_properties, ring_like_structure_on_relation.rel_toReal_eq_diff (R.C.sup_power_mem φ _ (R.mem _))
    (ring_like_structure_on_relation.eval_of_le_member_in_le φ (R.C.o_in_C_unit Unit)) le_sup_right, ring_like_structure_on_relation.translate_degree_shift φ (R.C.o_in_C_unit Unit),
    R.C.toadmissible_lattice_structure_entropy_decomposition_determinant_3.rank_zero_eq_zero Unit]
  erw [v]
  simp only [Fintype.card_unit, Nat.cast_one]
  ring
theorem upper_integral_equals_limsup {S : ℕ → A.M.Sub Unit} (h : ∀ J, A.sub_module_closure_inductive (S J)) :
    R.C.rank_in_subset (R.U (comp_2 S h)) = ultrafilter_limit_ennreal σ.𝒰 fun J => finite_strict_complete_distance.is_pow_of_succ (S J) :=
  (upper_integral_scaling R h zero_le_one).trans (one_mul _)
theorem upper_integral_property {S : ℕ → A.M.Sub Unit} (h : ∀ J, A.sub_module_closure_inductive (S J)) : R.C.is_admissible_sub (R.U (comp_2 S h)) :=
  (ring_like_structure_on_relation.linear_iff_weight_is_linear (R.mem _) (upper_integral_bound_lattice_data_construction R h)).2 fun φ hφ => by rw [upper_integral_scaling R h hφ, upper_integral_equals_limsup R h]
theorem upper_integral_meet_invariance {S S' : ℕ → A.M.Sub Unit} (h : ∀ J, A.sub_module_closure_inductive (S J)) (h' : ∀ J, A.sub_module_closure_inductive (S' J))
    (e : Tendsto (fun J => valued_lattice.rel (S J) (S' J)) σ.𝒰 (𝓝 0)) :
    R.U (comp_2 (fun J => S J ⊓ S' J) fun J => good_closed_under_meet (h J) (h' J)) = R.U (comp_2 S h) := by
  refine (upper_integral_property R _).antitone_eq_of_le (upper_integral_property R h) (R.mono (limit_monotone_in_subsets _ h fun J => inf_le_left))
    (le_of_eq ?_)
  rw [upper_integral_equals_limsup R h, upper_integral_equals_limsup R]
  exact sub_eq_zero.1 (tendsto_nhds_unique ((weak_word_continuity S).sub (weak_word_continuity fun J => S J ⊓ S' J)) e)
end lattice_data
end entropy_decomposition_determinant
