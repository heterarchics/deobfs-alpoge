import Proofs.lattice_approximation_construction_2

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.lattice_approximation_construction
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.weighted_triple_approximation entropy_decomposition_determinant.probabilistic_independence_bounds.renaming_stabilizer_and_projections normed_smul_metric_space

private theorem commutativity_reassociation {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {Γ Δ : Type} [Fintype Γ]
    {x y : (saturation_set → Γ) → W.M.F} (hx : Eqv x) (hy : eqv_and_measurable_structure y) {A D : saturation_set → Γ} {Z : saturation_set → Δ}
    {z : W.M.F} (hz : stabilizer_of_coloring Z z) (t : independent_pair_structure A D Z) :
    y D ⊞₂ (x A ⊞₂ z) = (x A ⊞₂ y D) ⊞₂ z ∧ y D ⊞₂ (x A ⊞₂ z) = (y D ⊞₂ z) ⊞₂ x A := by
  have fx := (hx.span_implies t.proper_action_data).mono (array_satisfies_property_with_shift A Z)
  have frobenius_lift_degree_bound_result := hz.mono (Z_satisfies_property_with_shift A Z)
  have n := hy.valid_implies_well_formed D t.proper_action_data_3
  have successor_x := hy.eqv.span_implies t.proper_action_data_3
  exact ⟨by rw [(dist_add_indep_eq t.indep_pair_D_vs_AD_Z n successor_x fx frobenius_lift_degree_bound_result).2, op_commutativity (y D)],
    by rw [op_commutativity (x A), (dist_add_indep_eq t.indep_pair_D_vs_AD_Z n successor_x frobenius_lift_degree_bound_result fx).2]⟩

private theorem perturbation_bound_shifted {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {Γ Δ : Type} [Fintype Γ]
    [AddCommGroup Γ] {x y : (saturation_set → Γ) → W.M.F} (hx : Eqv x) (hy : eqv_and_measurable_structure y) {A D : saturation_set → Γ} {Z : saturation_set → Δ}
    {z : W.M.F} {a : ℝ} (hz : stabilizer_of_coloring Z z) (h : approx_pair_shift_probabilistic_independence_bounds_2 a x y) (t : independent_pair_structure A D Z) :
    dist (y D ⊞₂ (x (fun ω => A ω + D ω) ⊞₂ z)) (y D ⊞₂ (x A ⊞₂ z)) ≤ a := by
  rw [(commutativity_reassociation hx hy hz (t.left Prod.fst)).1, (commutativity_reassociation hx hy hz t).1]
  exact (add_right_lipschitz_sieve_projection_bounds _ _ _).trans (h _ _ t.equiv_extension_preserves_injectivity)

private theorem perturbation_bound_offset {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {Γ Δ : Type} [Fintype Γ]
    [AddCommGroup Γ] {x y : (saturation_set → Γ) → W.M.F} (hx : Eqv x) (hy : eqv_and_measurable_structure y) {A D : saturation_set → Γ} {Z : saturation_set → Δ}
    {f : Δ → Γ} {z : W.M.F} {b : ℝ} (hz : stabilizer_of_coloring Z z) (h : approx_shift_invariance b y Z f z) (t : independent_pair_structure A D Z) :
    dist (y (fun ω => D ω + f (Z ω)) ⊞₂ (x A ⊞₂ z)) (y D ⊞₂ (x A ⊞₂ z)) ≤ b := by
  rw [(commutativity_reassociation hx hy hz (t.right f)).2, (commutativity_reassociation hx hy hz t).2]
  exact (add_right_lipschitz_sieve_projection_bounds _ _ _).trans (h _ t.proper_action_data_3 t.derivation_poly_independence_multi)

theorem main_result_lattice_approximation_construction_4 : equivalence_locality_composition := by
  intro p _ _ W _ Γ Δ _ _ x y Z f z a b hx hy hz h h' E hE hi
  obtain ⟨D, t⟩ := noetherian_nullstellensatz_transfer hE hi
  have butterfly_exchange_law : (fun ω => E ω + f (Z ω) + D ω) = fun ω => E ω + (D ω + f (Z ω)) := funext fun _ => by abel
  have f₁ : stabilizer_of_coloring (pair_height_add E Z) (x fun ω => E ω + f (Z ω)) :=
    (hx.span_implies (shift hE hi f).1).mono (measurable_function_is_renaming (fun q : Γ × Δ => q.1 + f q.2) (pair_height_add E Z))
  have frobenius_lift_degree_bound_result := hz.mono (Z_satisfies_property_with_shift E Z)
  rw [← (dist_add_indep_eq t.indep_pair_D_vs_AD_Z (hy.valid_implies_well_formed D t.proper_action_data_3) (hy.eqv.span_implies t.proper_action_data_3) ((fixed_set_of_cocycle_nonempty_closed _).1.box _ f₁ _ frobenius_lift_degree_bound_result)
    ((fixed_set_of_cocycle_nonempty_closed _).1.box _ ((hx.span_implies hE).mono (array_satisfies_property_with_shift E Z)) _ frobenius_lift_degree_bound_result)).1]
  have s₁ : dist (y D ⊞₂ (x (fun ω => E ω + f (Z ω) + D ω) ⊞₂ z)) (y D ⊞₂ (x (fun ω => E ω + f (Z ω)) ⊞₂ z)) ≤ a :=
    perturbation_bound_shifted hx hy hz h (t.left fun q => f q.2)
  have s₂ : dist (y (fun ω => D ω + f (Z ω)) ⊞₂ (x (fun ω => E ω + f (Z ω) + D ω) ⊞₂ z))
      (y D ⊞₂ (x (fun ω => E ω + f (Z ω) + D ω) ⊞₂ z)) ≤ b :=
    perturbation_bound_offset hx hy hz h' ((t.left fun q => f q.2).left Prod.fst)
  have s₃ : dist (y (fun ω => D ω + f (Z ω)) ⊞₂ (x (fun ω => E ω + (D ω + f (Z ω))) ⊞₂ z))
      (y (fun ω => D ω + f (Z ω)) ⊞₂ (x E ⊞₂ z)) ≤ a :=
    perturbation_bound_shifted hx hy hz h (t.right f)
  have s₄ := perturbation_bound_offset hx hy hz h' t (x := x) (A := E)
  rw [butterfly_exchange_law] at s₁ s₂
  rw [dist_comm] at s₁ s₂
  linarith [dist_triangle4 (y D ⊞₂ (x (fun ω => E ω + f (Z ω)) ⊞₂ z))
    (y D ⊞₂ (x (fun ω => E ω + (D ω + f (Z ω))) ⊞₂ z))
    (y (fun ω => D ω + f (Z ω)) ⊞₂ (x (fun ω => E ω + (D ω + f (Z ω))) ⊞₂ z))
    (y (fun ω => D ω + f (Z ω)) ⊞₂ (x E ⊞₂ z)),
    dist_triangle (y D ⊞₂ (x (fun ω => E ω + f (Z ω)) ⊞₂ z)) (y (fun ω => D ω + f (Z ω)) ⊞₂ (x E ⊞₂ z))
      (y D ⊞₂ (x E ⊞₂ z))]

end bounded_height_framework.E.lattice_approximation_construction
