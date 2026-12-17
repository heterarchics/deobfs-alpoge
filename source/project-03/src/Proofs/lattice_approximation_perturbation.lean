import Proofs.lattice_approximation_construction_2

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.lattice_approximation_construction
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.weighted_triple_approximation entropy_decomposition_determinant.probabilistic_independence_bounds.renaming_stabilizer_and_projections normed_smul_metric_space

private theorem convolution_rearrangement {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {Γ Δ : Type} [Fintype Γ]
    {x y : (product_finite_type → Γ) → W.M.F} (hx : Eqv x) (hy : eqv_and_measurable_structure y) {A D : product_finite_type → Γ} {Z : product_finite_type → Δ}
    {z : W.M.F} (hz : stabilizer_of_fixed_point Z z) (t : independent_pair_structure A D Z) :
    y D ⊞₂ (x A ⊞₂ z) = (x A ⊞₂ y D) ⊞₂ z ∧ y D ⊞₂ (x A ⊞₂ z) = (y D ⊞₂ z) ⊞₂ x A := by
  have fx := (hx.holds_operator_norm_indicator_properties t.proper_action_data).mono (relation_left_projection A Z)
  have cubic_polynomial_log_height_main_inequality := hz.mono (relation_right_projection A Z)
  have n := hy.phi_satisfies_property D t.proper_action_data_2
  have successor_x := hy.eqv.holds_operator_norm_indicator_properties t.proper_action_data_2
  exact ⟨by rw [(isometry_and_assoc_independent t.indep_pair_D_vs_AD_Z n successor_x fx cubic_polynomial_log_height_main_inequality).2, add2_comm (y D)],
    by rw [add2_comm (x A), (isometry_and_assoc_independent t.indep_pair_D_vs_AD_Z n successor_x cubic_polynomial_log_height_main_inequality fx).2]⟩

private theorem perturbation_bound_shifted {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {Γ Δ : Type} [Fintype Γ]
    [AddCommGroup Γ] {x y : (product_finite_type → Γ) → W.M.F} (hx : Eqv x) (hy : eqv_and_measurable_structure y) {A D : product_finite_type → Γ} {Z : product_finite_type → Δ}
    {z : W.M.F} {a : ℝ} (hz : stabilizer_of_fixed_point Z z) (h : pairwise_approximate_independence a x y) (t : independent_pair_structure A D Z) :
    dist (y D ⊞₂ (x (fun ω => A ω + D ω) ⊞₂ z)) (y D ⊞₂ (x A ⊞₂ z)) ≤ a := by
  rw [(convolution_rearrangement hx hy hz (t.left Prod.fst)).1, (convolution_rearrangement hx hy hz t).1]
  exact (boxop_contractive_left _ _ _).trans (h _ _ t.pair_AD_satisfies)

private theorem perturbation_bound_offset {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {Γ Δ : Type} [Fintype Γ]
    [AddCommGroup Γ] {x y : (product_finite_type → Γ) → W.M.F} (hx : Eqv x) (hy : eqv_and_measurable_structure y) {A D : product_finite_type → Γ} {Z : product_finite_type → Δ}
    {f : Δ → Γ} {z : W.M.F} {b : ℝ} (hz : stabilizer_of_fixed_point Z z) (h : approximate_independence_bound b y Z f z) (t : independent_pair_structure A D Z) :
    dist (y (fun ω => D ω + f (Z ω)) ⊞₂ (x A ⊞₂ z)) (y D ⊞₂ (x A ⊞₂ z)) ≤ b := by
  rw [(convolution_rearrangement hx hy hz (t.right f)).2, (convolution_rearrangement hx hy hz t).2]
  exact (boxop_contractive_left _ _ _).trans (h _ t.proper_action_data_2 t.derivation_poly_independence_multi)

theorem main_result_lattice_approximation_construction_4 : equivalence_locality_composition := by
  intro p _ _ W _ Γ Δ _ _ x y Z f z a b hx hy hz h h' E hE hi
  obtain ⟨D, t⟩ := existence_polynomial_nonvanishing hE hi
  have sum_type_reassoc : (fun ω => E ω + f (Z ω) + D ω) = fun ω => E ω + (D ω + f (Z ω)) := funext fun _ => by abel
  have f₁ : stabilizer_of_fixed_point (computable_pair_computable_function_closure_5_2 E Z) (x fun ω => E ω + f (Z ω)) :=
    (hx.holds_operator_norm_indicator_properties (shift hE hi f).1).mono (relation_composition_right (fun q : Γ × Δ => q.1 + f q.2) (computable_pair_computable_function_closure_5_2 E Z))
  have cubic_polynomial_log_height_main_inequality := hz.mono (relation_right_projection E Z)
  rw [← (isometry_and_assoc_independent t.indep_pair_D_vs_AD_Z (hy.phi_satisfies_property D t.proper_action_data_2) (hy.eqv.holds_operator_norm_indicator_properties t.proper_action_data_2) ((config_range_nonempty_closed _).1.box _ f₁ _ cubic_polynomial_log_height_main_inequality)
    ((config_range_nonempty_closed _).1.box _ ((hx.holds_operator_norm_indicator_properties hE).mono (relation_left_projection E Z)) _ cubic_polynomial_log_height_main_inequality)).1]
  have s₁ : dist (y D ⊞₂ (x (fun ω => E ω + f (Z ω) + D ω) ⊞₂ z)) (y D ⊞₂ (x (fun ω => E ω + f (Z ω)) ⊞₂ z)) ≤ a :=
    perturbation_bound_shifted hx hy hz h (t.left fun q => f q.2)
  have s₂ : dist (y (fun ω => D ω + f (Z ω)) ⊞₂ (x (fun ω => E ω + f (Z ω) + D ω) ⊞₂ z))
      (y D ⊞₂ (x (fun ω => E ω + f (Z ω) + D ω) ⊞₂ z)) ≤ b :=
    perturbation_bound_offset hx hy hz h' ((t.left fun q => f q.2).left Prod.fst)
  have s₃ : dist (y (fun ω => D ω + f (Z ω)) ⊞₂ (x (fun ω => E ω + (D ω + f (Z ω))) ⊞₂ z))
      (y (fun ω => D ω + f (Z ω)) ⊞₂ (x E ⊞₂ z)) ≤ a :=
    perturbation_bound_shifted hx hy hz h (t.right f)
  have s₄ := perturbation_bound_offset hx hy hz h' t (x := x) (A := E)
  rw [sum_type_reassoc] at s₁ s₂
  rw [dist_comm] at s₁ s₂
  linarith [dist_triangle4 (y D ⊞₂ (x (fun ω => E ω + f (Z ω)) ⊞₂ z))
    (y D ⊞₂ (x (fun ω => E ω + (D ω + f (Z ω))) ⊞₂ z))
    (y (fun ω => D ω + f (Z ω)) ⊞₂ (x (fun ω => E ω + (D ω + f (Z ω))) ⊞₂ z))
    (y (fun ω => D ω + f (Z ω)) ⊞₂ (x E ⊞₂ z)),
    dist_triangle (y D ⊞₂ (x (fun ω => E ω + f (Z ω)) ⊞₂ z)) (y (fun ω => D ω + f (Z ω)) ⊞₂ (x E ⊞₂ z))
      (y D ⊞₂ (x E ⊞₂ z))]

end bounded_height_framework.E.lattice_approximation_construction
