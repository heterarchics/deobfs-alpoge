module
public import Proofs.davenport_sieve_reduction
public import Proofs.binomial_triangular_matrix
public import Proofs.independence_factorization

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.cone_evaluation_bounds.security_energy_estimates
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} {r n : ℕ}

omit [W.IsDense] in
private theorem preservation_of_p_condition_under_transform {γ : ℝ → ℝ≥0} (hγ : measurable_bdd_above_on_Ico p γ) : measurable_bdd_above_on_Ico p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p γ) := by
  have complex_structure_sq : MeasurableSet (open_interval_one_to_p p) :=
    (measurable_indicator_const_iff (1 : ℝ≥0)).1 (property_of_base_function (p := p)).1.1
  obtain ⟨B, hB⟩ := hγ.2
  refine ⟨hγ.1.indicator complex_structure_sq, ⟨B, ?_⟩⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact (Set.indicator_le_self _ _ μ).trans (hB ⟨μ, hμ, rfl⟩)

omit [W.IsDense] in
private theorem finsum_mem_cone {𝒦 : Set W.M.F} (h : convex_hull_like_set 𝒦) {σ : Type} (s : Finset σ) (u : σ → W.M.F)
    (hu : ∀ i ∈ s, u i ∈ 𝒦) : span_of_finset_pairwise s u ∈ 𝒦 := by
  unfold span_of_finset_pairwise
  have hl : ∀ i ∈ s.toList, u i ∈ 𝒦 := fun i hi => hu i (Finset.mem_toList.mp hi)
  generalize s.toList = l at hl ⊢
  induction l with
  | nil => exact h.zero
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact h.box _ (hl a (by simp)) _ (ih fun i hi => hl i (by simp [hi]))

private theorem existence_of_good_set_for_finite_map {Γ σ : Type} [Fintype Γ] [Fintype σ] [DecidableEq σ] {X : product_finite_type → Γ}
    (hX : uniform_random_variable X) (T : Γ ≃ (σ → ZMod p)) :
    ∃ 𝒦 : Set W.M.F, convex_hull_like_set 𝒦 ∧ (∀ γ α, measurable_bdd_above_on_Ico p γ → D.filter_set_def γ (fun ω => T (X ω) α) ∈ 𝒦) ∧
      ∀ x ∈ 𝒦, is_nonpositive_on_special_set x ∧ stabilizer_of_coloring X x := by
  have hU : uniform_random_variable fun ω => T (X ω) := independent_family_measure.indep_equiv_map hX T
  obtain ⟨𝒦, homogeneous_lift_valuation_coefficient_matrix_encoding, h_bdd_support, hfix, -⟩ := D.flat (E := fun α ω => T (X ω) α) hU
  refine ⟨𝒦, homogeneous_lift_valuation_coefficient_matrix_encoding, fun γ α hγ => h_bdd_support γ α hγ, fun x hx => ⟨(hfix x hx).1, (hfix x hx).2.mono ?_⟩⟩
  intro ω ω' h
  funext α
  show T (X ω) α = T (X ω') α
  rw [h]

private theorem inverse_pair_left {R : Type*} [CommRing R] (s : R) (y : Fin (r + 1) → R) : binomial_power_matrix (-s) (binomial_power_matrix s y) = y := by
  unfold binomial_power_matrix
  rw [Matrix.mulVec_mulVec, multiplicative_cone_evaluation_bounds_3, neg_add_cancel, at_zero_is_one, Matrix.one_mulVec]

private theorem inverse_pair_right {R : Type*} [CommRing R] (s : R) (y : Fin (r + 1) → R) : binomial_power_matrix s (binomial_power_matrix (-s) y) = y := by
  simpa using inverse_pair_left (-s) y

private def mulVec_equiv {R : Type*} [CommRing R] (r : ℕ) (s : R) : (Fin (r + 1) → R) ≃ (Fin (r + 1) → R) where
  toFun y := binomial_power_matrix s y
  invFun y := binomial_power_matrix (-s) y
  left_inv y := inverse_pair_left s y
  right_inv y := inverse_pair_right s y

private def multivariate_davenport_transform_equiv (r n : ℕ) (s : ZMod p) :
    (Fin (r + 1) × Fin n → ZMod p) ≃ (Fin (r + 1) × Fin n → ZMod p) where
  toFun x a := binomial_power_matrix s (fun α => x (α, a.2)) a.1
  invFun x a := binomial_power_matrix (-s) (fun α => x (α, a.2)) a.1
  left_inv x := by
    funext a
    exact congrFun (inverse_pair_left s fun α => x (α, a.2)) a.1
  right_inv x := by
    funext a
    exact congrFun (inverse_pair_right s fun α => x (α, a.2)) a.1

theorem davenport_existence_of_good_set {Z : product_finite_type → Fin (r + 1) → ZMod (p ^ n)} (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) (w : option_int_type) :
    ∃ 𝒦 : Set W.M.F, convex_hull_like_set 𝒦 ∧
      (∀ γ : Fin (r + 1) → ℝ → ℝ≥0, (∀ i, measurable_bdd_above_on_Ico p (γ i)) → ∀ j < n, construct_mf_from_data D γ (reduce_mod_p_davenport_sieve_inequalities Z j) w ∈ 𝒦) ∧
      ∀ x ∈ 𝒦, is_nonpositive_on_special_set x ∧ stabilizer_of_coloring Z x := by
  have hG : uniform_random_variable fun ω (a : Fin (r + 1) × Fin n) => tensor_decomposition_constrained p a.2 (Z ω a.1) :=
    entropy_decomposition_determinant.probabilistic_independence_bounds.multivariate_to_univariate (E := fun α ω => Z ω α) one_point_weighted_sum_probabilistic_independence_bounds
  have h_sum_elim_eq : measurable_wrt (fun ω (a : Fin (r + 1) × Fin n) => tensor_decomposition_constrained p a.2 (Z ω a.1)) Z := by
    intro ω ω' h
    funext a
    show tensor_decomposition_constrained p a.2 (Z ω a.1) = tensor_decomposition_constrained p a.2 (Z ω' a.1)
    rw [h]
  cases w with
  | none =>
    obtain ⟨𝒦, homogeneous_lift_valuation_coefficient_matrix_encoding, h_bdd_support, hfix⟩ := existence_of_good_set_for_finite_map (D := D) hG (Equiv.refl _)
    refine ⟨𝒦, homogeneous_lift_valuation_coefficient_matrix_encoding, fun γ hγ j hj => ?_, fun x hx => ⟨(hfix x hx).1, (hfix x hx).2.mono h_sum_elim_eq⟩⟩
    exact finsum_mem_cone homogeneous_lift_valuation_coefficient_matrix_encoding _ _ fun i _ => h_bdd_support _ (i, ⟨j, hj⟩) (preservation_of_p_condition_under_transform (hγ _))
  | some u =>
    obtain ⟨𝒦, homogeneous_lift_valuation_coefficient_matrix_encoding, h_bdd_support, hfix⟩ := existence_of_good_set_for_finite_map (D := D) hG (multivariate_davenport_transform_equiv r n (u : ZMod p))
    refine ⟨𝒦, homogeneous_lift_valuation_coefficient_matrix_encoding, fun γ hγ j hj => ?_, fun x hx => ⟨(hfix x hx).1, (hfix x hx).2.mono h_sum_elim_eq⟩⟩
    exact finsum_mem_cone homogeneous_lift_valuation_coefficient_matrix_encoding _ _ fun i _ => h_bdd_support _ (i, ⟨j, hj⟩) (preservation_of_p_condition_under_transform (hγ _))

theorem davenport_point_satisfies_conditions {e : product_finite_type → Fin (r + 1) → ZMod p} (he : uniform_random_variable e) {γ : Fin (r + 1) → ℝ → ℝ≥0}
    (hγ : ∀ i, measurable_bdd_above_on_Ico p (γ i)) (w : option_int_type) : is_nonpositive_on_special_set (construct_mf_from_data D γ e w) ∧ stabilizer_of_coloring e (construct_mf_from_data D γ e w) := by
  cases w with
  | none =>
    obtain ⟨𝒦, homogeneous_lift_valuation_coefficient_matrix_encoding, h_bdd_support, hfix⟩ := existence_of_good_set_for_finite_map (D := D) he (Equiv.refl _)
    exact hfix _ (finsum_mem_cone homogeneous_lift_valuation_coefficient_matrix_encoding _ _ fun i _ => h_bdd_support _ i (preservation_of_p_condition_under_transform (hγ _)))
  | some u =>
    obtain ⟨𝒦, homogeneous_lift_valuation_coefficient_matrix_encoding, h_bdd_support, hfix⟩ := existence_of_good_set_for_finite_map (D := D) he (mulVec_equiv r (u : ZMod p))
    exact hfix _ (finsum_mem_cone homogeneous_lift_valuation_coefficient_matrix_encoding _ _ fun i _ => h_bdd_support _ i (preservation_of_p_condition_under_transform (hγ _)))

end spectral_character_approximation.cone_evaluation_bounds.security_energy_estimates
