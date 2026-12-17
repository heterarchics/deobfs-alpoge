module
public import Proofs.cone_max_gaussian_bounds
public import Proofs.cone_relation_decomposition
public import Proofs.moment_double_factorial
public import Proofs.second_moment_decomp
public import Proofs.sieve_construction_bounds
public import Proofs.quadratic_form_evaluation
public import Proofs.swap_comparison_bound
public import Proofs.truncation_kernel_membership
public import Proofs.convex_finsum_properties
public import Proofs.group_action_independence
public import Proofs.vojta_zmod_two_decomposition
public import Proofs.probabilistic_independence_bounds_5
public import Proofs.spectral_lift_constructions_2
public import Proofs.equidistribution_convolution
public import Proofs.weighted_sum_relations

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.Cone
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations cone_matrix_frobenius_sieve

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : saturation_set → ZMod (p ^ n)}

omit [W.IsDense] in
private theorem dependent_sum_preserves_relation {Ξ h_dense_subspace : W.M.F} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair Ξ h_dense_subspace) {σ : Type} (s : Finset σ) (u : σ → W.M.F)
    (hu : ∀ i ∈ s, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate Ξ h_dense_subspace (u i)) : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate Ξ h_dense_subspace (span_of_finset_pairwise s u) := by
  unfold span_of_finset_pairwise
  have hl : ∀ i ∈ s.toList, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate Ξ h_dense_subspace (u i) := fun i hi => hu i (Finset.mem_toList.mp hi)
  generalize s.toList = l at hl ⊢
  induction l with
  | nil => exact h.between_const 0
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact h.between_add_closed (hl a (by simp)) (ih fun i hi => hl i (by simp [hi]))

omit [W.IsDense] in
private theorem zero_in_cone_image {Γ : Type} (Z : saturation_set → Γ) : probabilistic_independence_bounds.stabilizer_of_coloring Z (0 : W.M.F) := by
  intro g _
  calc g • (0 : W.M.F) = g • ((0 : ℝ≥0) • (0 : W.M.F)) := by rw [normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3]
    _ = (0 : ℝ≥0) • (g • (0 : W.M.F)) := smul_comm _ _ _
    _ = 0 := by rw [normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3]

omit [W.IsDense] in
private theorem measurable_product_map {Γ : Type} {Z : saturation_set → Γ} {σ : Type} (s : Finset σ) (u : σ → W.M.F)
    (hu : ∀ i ∈ s, probabilistic_independence_bounds.stabilizer_of_coloring Z (u i)) : probabilistic_independence_bounds.stabilizer_of_coloring Z (span_of_finset_pairwise s u) := by
  unfold span_of_finset_pairwise
  have hl : ∀ i ∈ s.toList, probabilistic_independence_bounds.stabilizer_of_coloring Z (u i) := fun i hi => hu i (Finset.mem_toList.mp hi)
  generalize s.toList = l at hl ⊢
  induction l with
  | nil => exact zero_in_cone_image Z
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact weighted_triple_approximation.predicate_closed_under_addition_sieve_projection_bounds (hl a (by simp)) (ih fun i hi => hl i (by simp [hi]))

private theorem cone_op_addition_associativity {Γ Δ : Type} {Z₁ : saturation_set → Γ} {Z₂ : saturation_set → Δ} (hi : probabilistic_independence_bounds.Indep Z₁ Z₂)
    {x x' y : W.M.F} (hx : is_nonpositive_on_special_set x) (hx' : is_nonpositive_on_special_set x') (hxx : is_nonpositive_on_special_set (x ⊞₂ x')) (fx : probabilistic_independence_bounds.stabilizer_of_coloring Z₁ x)
    (fx' : probabilistic_independence_bounds.stabilizer_of_coloring Z₁ x') (hy : probabilistic_independence_bounds.stabilizer_of_coloring Z₂ y) : (x ⊞₂ x') ⊞₂ y = x ⊞₂ (x' ⊞₂ y) := by
  have h := (pythagorean_indep_families hi hx hx' hxx fx fx' (zero_in_cone_image Z₂) hy).2.2
  rw [op_zero_right, midpoint_zero_left] at h
  exact h.symm

omit [W.IsDense] in
private theorem cone_op_self_relation (Ξ x : W.M.F) : probabilistic_independence_bounds.witt_congruence_pair Ξ x x :=
  le_antisymm ((busemann_le_dist Ξ x x).trans (by simp)) (busemann_nonneg Ξ x x)

omit [Fact p.Prime] [W.IsDense] in
private theorem weight_sub_preserved {α β : ℝ → ℝ≥0} (hα : measurable_bdd_above_on_Ico p α) (hβ : measurable_bdd_above_on_Ico p β) : measurable_bdd_above_on_Ico p (α - β) := by
  refine ⟨hα.1.sub hβ.1, ?_⟩
  obtain ⟨B, hB⟩ := hα.2
  refine ⟨B, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact tsub_le_self.trans (hB ⟨μ, hμ, rfl⟩)

private theorem exists_large_admissible_set (hE : proper_analytic_action_data (pair_height_add E₁ E₂)) (v : OnePoint (ZMod p)) :
    ∃ 𝒦 : Set W.M.F, convex_hull_like_set 𝒦 ∧
      (∀ γ i, measurable_bdd_above_on_Ico p γ → i < n → D.convolution_decomposition_under_partition γ (one_point_linear_combo (distribution_concentration_property p i ∘ E₁) (distribution_concentration_property p i ∘ E₂) v) ∈ 𝒦 ∧
        D.convolution_decomposition_under_partition γ (one_point_swap_combo (distribution_concentration_property p i ∘ E₁) (distribution_concentration_property p i ∘ E₂) v) ∈ 𝒦) ∧
      ∀ x ∈ 𝒦, is_nonpositive_on_special_set x ∧ probabilistic_independence_bounds.stabilizer_of_coloring (pair_height_add E₁ E₂) x := by
  have hd := proper_analytic_action_data.pairwise_independent_mod_pow hE
  set G : saturation_set → Fin 2 × Fin n → ZMod p := fun ω a => (distribution_concentration_property p ↑a.2 ∘ ![E₁, E₂] a.1) ω with hG
  obtain ⟨T, valuation_subring_integral, analytic_approx_3⟩ : ∃ T : (Fin 2 × Fin n → ZMod p) ≃ (Fin 2 × Fin n → ZMod p),
      (∀ x (i : Fin n), T x (0, i) = one_point_linear_combo (fun _ : Unit => x (0, i)) (fun _ => x (1, i)) v ()) ∧
      (∀ x (i : Fin n), T x (1, i) = one_point_swap_combo (fun _ : Unit => x (0, i)) (fun _ => x (1, i)) v ()) := by
    cases v with
    | infty =>
      refine ⟨⟨fun x a => x (Fin.rev a.1, a.2), fun x a => x (Fin.rev a.1, a.2), ?_, ?_⟩, ?_, ?_⟩
      · intro x; funext a; simp
      · intro x; funext a; simp
      · intro x i; rfl
      · intro x i; rfl
    | coe s =>
      refine ⟨⟨fun x a => if a.1 = 0 then x (0, a.2) + (s.val : ZMod p) * x (1, a.2) else x a,
        fun x a => if a.1 = 0 then x (0, a.2) - (s.val : ZMod p) * x (1, a.2) else x a, fun x => ?_, fun x => ?_⟩,
        ?_, ?_⟩
      · funext ⟨α, i⟩; fin_cases α <;> simp
      · funext ⟨α, i⟩; fin_cases α <;> simp
      · intro x i; simp [one_point_linear_combo]
      · intro x i; simp [one_point_swap_combo]
  have hU : proper_analytic_action_data fun ω => T (G ω) := independent_family_measure.equiv_preserves_valid_config hd T
  obtain ⟨𝒦, homogeneous_lift_valuation_coefficient_matrix_encoding, h_bdd_support, hfix, -⟩ := D.flat (E := fun a ω => T (G ω) a) hU
  refine ⟨𝒦, homogeneous_lift_valuation_coefficient_matrix_encoding, fun γ i hγ hi => ⟨?_, ?_⟩, fun x hx => ⟨(hfix x hx).1, (hfix x hx).2.mono ?_⟩⟩
  · have h : one_point_linear_combo (distribution_concentration_property p i ∘ E₁) (distribution_concentration_property p i ∘ E₂) v = fun ω => T (G ω) (0, ⟨i, hi⟩) := by
      funext ω; rw [valuation_subring_integral]; cases v <;> simp [one_point_linear_combo, hG]
    rw [h]; exact h_bdd_support γ _ hγ
  · have h : one_point_swap_combo (distribution_concentration_property p i ∘ E₁) (distribution_concentration_property p i ∘ E₂) v = fun ω => T (G ω) (1, ⟨i, hi⟩) := by
      funext ω; rw [analytic_approx_3]; cases v <;> simp [one_point_swap_combo, hG]
    rw [h]; exact h_bdd_support γ _ hγ
  · intro ω ω' h
    simp only [Prod.mk.injEq] at h
    have omega_instance : G ω = G ω' := by
      funext ⟨α, i⟩; fin_cases α <;> simp [hG, h.1, h.2]
    funext a; simp only [omega_instance]

private theorem cone_op_distance_decomposition {e e' : saturation_set → ZMod p} (he : proper_analytic_action_data (pair_height_add e e')) {α β : ℝ → ℝ≥0} (hα : measurable_bdd_above_on_Ico p α)
    (hβ : measurable_bdd_above_on_Ico p β) (hle : β ≤ α) (v : OnePoint (ZMod p)) :
    D.convolution_decomposition_under_partition α (one_point_linear_combo e e' v) ⊞₂ D.convolution_decomposition_under_partition β (one_point_swap_combo e e' v) =
      D.convolution_decomposition_under_partition (α - β) (one_point_linear_combo e e' v) ⊞₂ (D.convolution_decomposition_under_partition β e ⊞₂ D.convolution_decomposition_under_partition β e') := by
  have hd : measurable_bdd_above_on_Ico p (α - β) := by
    refine ⟨hα.1.sub hβ.1, ?_⟩
    obtain ⟨B, hB⟩ := hα.2
    refine ⟨B, ?_⟩
    rintro _ ⟨μ, hμ, rfl⟩
    exact tsub_le_self.trans (hB ⟨μ, hμ, rfl⟩)
  have hl := single_update_comb_eq (p := p) he v
  have has_deriv_at_smul_single : proper_analytic_action_data (one_point_linear_combo e e' v) := (indep_pair_iff_probabilistic_independence_bounds_3.mp hl.1).1
  obtain ⟨𝒦, hK, hmem, -⟩ := D.flat (E := ![one_point_linear_combo e e' v, one_point_swap_combo e e' v]) (proper_analytic_action_data.vec_pair hl.1)
  have h1 : D.convolution_decomposition_under_partition (α - β) (one_point_linear_combo e e' v) ∈ 𝒦 := by simpa using hmem _ 0 hd
  have h2 : D.convolution_decomposition_under_partition β (one_point_linear_combo e e' v) ∈ 𝒦 := by simpa using hmem _ 0 hβ
  have h3 : D.convolution_decomposition_under_partition β (one_point_swap_combo e e' v) ∈ 𝒦 := by simpa using hmem _ 1 hβ
  have hsplit : D.convolution_decomposition_under_partition α (one_point_linear_combo e e' v) = D.convolution_decomposition_under_partition (α - β) (one_point_linear_combo e e' v) ⊞₂ D.convolution_decomposition_under_partition β (one_point_linear_combo e e' v) := by
    rw [← D.add hd hβ has_deriv_at_smul_single, tsub_add_cancel_of_le hle]
  rw [hsplit, hK.shift_associativity h1 h2 h3, box_sum_splitting_identity D he hβ v]

private theorem integral_identity_quadratic_sum (hp : 3 ≤ p) {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0}
    (hca : ∀ v i, ∀ μ ∈ support_interval p, c v i μ ≤ a v i μ) (i : ℕ) :
    ∫ μ, (2 * (∑ v ∈ N, (((additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (a v i) - additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (c v i)) μ : ℝ) / 2 + additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (c v i) μ)) ^ 2 +
        ((μ.toNNReal * limiting_density N (fun v => (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (a v i) - additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (c v i)) μ / μ.toNNReal) : ℝ≥0) : ℝ) ^ 2 /
          2) ∂D.m =
      ∫ μ in support_interval p, ((1 / 2) * (∑ v ∈ N, ((a v i μ : ℝ) + c v i μ)) ^ 2 +
        (1 / 2) * (cone_scaled_sum N (a - c) i μ : ℝ) ^ 2) ∂inverse_measure_on_Ico p := by
  have complex_structure_sq : MeasurableSet (support_interval p) := measurableSet_Ioo
  rw [D.dense_system_measure_is_canonical hp, ← integral_indicator complex_structure_sq]
  congr 1
  funext μ
  by_cases hμ : μ ∈ support_interval p
  · rw [Set.indicator_of_mem hμ]
    simp only [additive_combinatorics_sieve.predicate_monotone_in_radius_v2, Pi.sub_apply, Set.indicator_of_mem hμ, cone_scaled_sum]
    have hs : ∑ v ∈ N, (((a v i μ - c v i μ : ℝ≥0) : ℝ) / 2 + (c v i μ : ℝ)) =
        (∑ v ∈ N, ((a v i μ : ℝ) + c v i μ)) / 2 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [NNReal.coe_sub (hca v i μ hμ)]
      ring
    rw [hs]
    ring
  · rw [Set.indicator_of_notMem hμ]
    have h0 : limiting_density N (fun _ => (0 : ℝ≥0)) = 0 := le_antisymm ((density_upper_bound_probabilistic_independence_bounds N _).trans (by simp)) bot_le
    simp [additive_combinatorics_sieve.predicate_monotone_in_radius_v2, Set.indicator_of_notMem hμ, h0]

omit [W.IsDense] in
private theorem cone_membership_distance_term {e e' : saturation_set → ZMod p} (he : proper_analytic_action_data (pair_height_add e e')) {γ : ℝ → ℝ≥0} (hγ : measurable_bdd_above_on_Ico p γ)
    (v : OnePoint (ZMod p)) : probabilistic_independence_bounds.stabilizer_of_coloring (pair_height_add e e') (D.convolution_decomposition_under_partition γ (one_point_swap_combo e e' v)) := by
  cases v with
  | infty =>
    have h := evaluation_satisfies_probabilistic_independence_bounds_3 D he hγ ((0 : ZMod p) : OnePoint (ZMod p))
    have hl : one_point_linear_combo e e' ((0 : ZMod p) : OnePoint (ZMod p)) = e := by funext ω; simp [one_point_linear_combo]
    rw [hl] at h
    simpa [one_point_swap_combo] using h
  | coe s => simpa [one_point_swap_combo, one_point_linear_combo] using evaluation_satisfies_probabilistic_independence_bounds_3 D he hγ OnePoint.infty

omit [W.IsDense] in
private theorem independence_composition {Δ : Type} (Z : saturation_set → Δ) {i k : ℕ} (hik : i < k) (main_result_q_submodule_and_formal_series : k ≤ n) :
    measurable_wrt (pair_height_add (distribution_concentration_property p i ∘ E₁) (distribution_concentration_property p i ∘ E₂)) (pair_height_add Z (truncation_to_zmod k ![E₁, E₂])) := by
  intro ω ω' h
  have hL := congrArg Prod.snd h
  have h0 := congrFun hL 0
  have h1 := congrFun hL 1
  simp only [truncation_to_zmod, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  simp only [pair_height_add, Function.comp]
  rw [← digit_of_reduction hik main_result_q_submodule_and_formal_series (E₁ ω), ← digit_of_reduction hik main_result_q_submodule_and_formal_series (E₂ ω), h0, h1, digit_of_reduction hik main_result_q_submodule_and_formal_series, digit_of_reduction hik main_result_q_submodule_and_formal_series]

private theorem cone_squared_norm_expansion_cone_evaluation_decomposition_2 (hE : proper_analytic_action_data (pair_height_add E₁ E₂)) {Δ : Type} {Z : saturation_set → Δ}
    (one_point_weighted_sum_probabilistic_independence_bounds : probabilistic_independence_bounds.Indep (pair_height_add E₁ E₂) Z) {α β : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} (hα : ∀ v i, measurable_bdd_above_on_Ico p (α v i))
    (hβ : ∀ v i, measurable_bdd_above_on_Ico p (β v i)) (hle : ∀ v i, β v i ≤ α v i) (s : OnePoint (ZMod p)) (k : ℕ) (hk : k ≤ n) :
    ∀ {y : OnePoint (ZMod p) → W.M.F}, (∀ v ∈ N, probabilistic_independence_bounds.stabilizer_of_coloring Z (y v)) →
      p_adic_norm_formula (fibonacci_map_zmod_p p N (fun v => span_of_finset_pairwise (Finset.range k) (fun i => D.convolution_decomposition_under_partition (α v i) (one_point_linear_combo (distribution_concentration_property p i ∘ E₁) (distribution_concentration_property p i ∘ E₂) v) ⊞₂
                          D.convolution_decomposition_under_partition (β v i) (one_point_swap_combo (distribution_concentration_property p i ∘ E₁) (distribution_concentration_property p i ∘ E₂) v)) ⊞₂ y v) s) ^ 2 =
        ∑ i ∈ Finset.range k, ∫ μ, (2 * (∑ v ∈ N, (((α v i - β v i) μ : ℝ) / 2 + β v i μ)) ^ 2 +
          ((μ.toNNReal * limiting_density N (fun v => (α v i - β v i) μ / μ.toNNReal) : ℝ≥0) : ℝ) ^ 2 / 2) ∂D.m +
        p_adic_norm_formula (fibonacci_map_zmod_p p N y s) ^ 2 := by
  induction k with
  | zero =>
    intro y hy
    simp [span_of_finset_pairwise, midpoint_zero_left]
  | succ k ih =>
    intro y hy
    have main_result_q_submodule_and_formal_series : k < n := hk
    have he : proper_analytic_action_data (pair_height_add (distribution_concentration_property p k ∘ E₁) (distribution_concentration_property p k ∘ E₂)) := modular_pair_constructions.digit_preserves_equidistribution hE main_result_q_submodule_and_formal_series
    have h_eval_eq_17 : proper_analytic_action_data fun ω α => ![E₁, E₂] α ω := proper_analytic_action_data.vec_pair hE
    have l_le_l_plus_kq := truncation_independent_of_high h_eval_eq_17 (i := k) main_result_q_submodule_and_formal_series.le
    have hf1 : measurable_wrt (pair_height_add (distribution_concentration_property p k ∘ E₁) (distribution_concentration_property p k ∘ E₂)) (truncation_mod_p_restricted k ![E₁, E₂]) := by
      intro ω ω' h
      have h0 := congrFun h ⟨((0 : Fin 2), ⟨k, main_result_q_submodule_and_formal_series⟩), le_rfl⟩
      have h1 := congrFun h ⟨((1 : Fin 2), ⟨k, main_result_q_submodule_and_formal_series⟩), le_rfl⟩
      simp only [truncation_mod_p_restricted, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
      simp only [pair_height_add, Function.comp, h0, h1]
    have hi1 : probabilistic_independence_bounds.Indep (pair_height_add (distribution_concentration_property p k ∘ E₁) (distribution_concentration_property p k ∘ E₂)) (truncation_to_zmod k ![E₁, E₂]) :=
      l_le_l_plus_kq.symm.mono hf1 (fun _ _ h => h)
    have h_one_le_prod : measurable_wrt (pair_height_add (pair_height_add (distribution_concentration_property p k ∘ E₁) (distribution_concentration_property p k ∘ E₂)) (truncation_to_zmod k ![E₁, E₂])) (pair_height_add E₁ E₂) := by
      intro ω ω' h
      have h1 : E₁ ω = E₁ ω' := congrArg Prod.fst h
      have h2 : E₂ ω = E₂ ω' := congrArg Prod.snd h
      refine Prod.ext (Prod.ext (by simp [h1]) (by simp [h2])) (funext fun α => ?_)
      fin_cases α <;> simp [truncation_to_zmod, h1, h2]
    have norm_inv_two_i_complex_le_one := one_point_weighted_sum_probabilistic_independence_bounds.mono h_one_le_prod (fun _ _ h => h)
    have hind := (Indep.shift_associativity norm_inv_two_i_complex_le_one.symm hi1).2
    have h_map_p_eq_p : ∀ v, ∀ i < k, probabilistic_independence_bounds.stabilizer_of_coloring (pair_height_add Z (truncation_to_zmod k ![E₁, E₂]))
        (D.convolution_decomposition_under_partition (α v i) (one_point_linear_combo (distribution_concentration_property p i ∘ E₁) (distribution_concentration_property p i ∘ E₂) v) ⊞₂
          D.convolution_decomposition_under_partition (β v i) (one_point_swap_combo (distribution_concentration_property p i ∘ E₁) (distribution_concentration_property p i ∘ E₂) v)) := by
      intro v i hi
      have explicit_5x5_matrix : proper_analytic_action_data (pair_height_add (distribution_concentration_property p i ∘ E₁) (distribution_concentration_property p i ∘ E₂)) := modular_pair_constructions.digit_preserves_equidistribution hE (by omega)
      exact (weighted_triple_approximation.predicate_closed_under_addition_sieve_projection_bounds (evaluation_satisfies_probabilistic_independence_bounds_3 D explicit_5x5_matrix (hα v i) v) (cone_membership_distance_term explicit_5x5_matrix (hβ v i) v)).mono
        (independence_composition Z hi main_result_q_submodule_and_formal_series.le)
    have h_stabilizer_fixed_pt_3 : ∀ v ∈ N, probabilistic_independence_bounds.stabilizer_of_coloring (pair_height_add Z (truncation_to_zmod k ![E₁, E₂]))
        (span_of_finset_pairwise (Finset.range k) (fun i => D.convolution_decomposition_under_partition (α v i) (one_point_linear_combo (distribution_concentration_property p i ∘ E₁) (distribution_concentration_property p i ∘ E₂) v) ⊞₂
          D.convolution_decomposition_under_partition (β v i) (one_point_swap_combo (distribution_concentration_property p i ∘ E₁) (distribution_concentration_property p i ∘ E₂) v)) ⊞₂ y v) := by
      intro v boolean_component_weight
      exact weighted_triple_approximation.predicate_closed_under_addition_sieve_projection_bounds (measurable_product_map _ _ fun i hi => h_map_p_eq_p v i (Finset.mem_range.mp hi))
        ((hy v boolean_component_weight).mono (fun _ _ h => congrArg Prod.fst h))
    have hsplit : ∀ v ∈ N,
        span_of_finset_pairwise (Finset.range (k + 1)) (fun i => D.convolution_decomposition_under_partition (α v i) (one_point_linear_combo (distribution_concentration_property p i ∘ E₁) (distribution_concentration_property p i ∘ E₂) v) ⊞₂
          D.convolution_decomposition_under_partition (β v i) (one_point_swap_combo (distribution_concentration_property p i ∘ E₁) (distribution_concentration_property p i ∘ E₂) v)) ⊞₂ y v =
        (D.convolution_decomposition_under_partition (α v k - β v k) (one_point_linear_combo (distribution_concentration_property p k ∘ E₁) (distribution_concentration_property p k ∘ E₂) v) ⊞₂
          (D.convolution_decomposition_under_partition (β v k) (distribution_concentration_property p k ∘ E₁) ⊞₂ D.convolution_decomposition_under_partition (β v k) (distribution_concentration_property p k ∘ E₂))) ⊞₂
          (span_of_finset_pairwise (Finset.range k) (fun i => D.convolution_decomposition_under_partition (α v i) (one_point_linear_combo (distribution_concentration_property p i ∘ E₁) (distribution_concentration_property p i ∘ E₂) v) ⊞₂
            D.convolution_decomposition_under_partition (β v i) (one_point_swap_combo (distribution_concentration_property p i ∘ E₁) (distribution_concentration_property p i ∘ E₂) v)) ⊞₂ y v) := by
      intro v boolean_component_weight
      obtain ⟨𝒦, cone_indep_bounds, hmem, log_height_div⟩ := exists_large_admissible_set (D := D) hE v
      have hP : ∀ i < n, (D.convolution_decomposition_under_partition (α v i) (one_point_linear_combo (distribution_concentration_property p i ∘ E₁) (distribution_concentration_property p i ∘ E₂) v) ⊞₂
          D.convolution_decomposition_under_partition (β v i) (one_point_swap_combo (distribution_concentration_property p i ∘ E₁) (distribution_concentration_property p i ∘ E₂) v)) ∈ 𝒦 := fun i hi =>
        cone_indep_bounds.box _ (hmem _ i (hα v i) hi).1 _ (hmem _ i (hβ v i) hi).2
      have hR : span_of_finset_pairwise (Finset.range k) (fun i => D.convolution_decomposition_under_partition (α v i) (one_point_linear_combo (distribution_concentration_property p i ∘ E₁) (distribution_concentration_property p i ∘ E₂) v) ⊞₂
          D.convolution_decomposition_under_partition (β v i) (one_point_swap_combo (distribution_concentration_property p i ∘ E₁) (distribution_concentration_property p i ∘ E₂) v)) ∈ 𝒦 :=
        cone_indep_bounds.finsum_mem_cone fun i hi => hP i (by simp at hi; omega)
      rw [convex_finset_sum_and_digit_independence.finsum_range_succ cone_indep_bounds (fun i hi => hP i (by omega)), op_commutativity (span_of_finset_pairwise _ _)]
      rw [cone_op_addition_associativity one_point_weighted_sum_probabilistic_independence_bounds (log_height_div _ (hP k main_result_q_submodule_and_formal_series)).1 (log_height_div _ hR).1 (log_height_div _ (cone_indep_bounds.box _ (hP k main_result_q_submodule_and_formal_series) _ hR)).1
        (log_height_div _ (hP k main_result_q_submodule_and_formal_series)).2 (log_height_div _ hR).2 (hy v boolean_component_weight)]
      rw [cone_op_distance_decomposition he (hα v k) (hβ v k) (hle v k) v]
    have h_irred_poly := second_moment_decomposition D he hind N (fun v => α v k - β v k) (fun v => β v k)
      (fun v => weight_sub_preserved (hα v k) (hβ v k)) (fun v => hβ v k) h_stabilizer_fixed_pt_3 s
    rw [sum_map_congruence hsplit s, h_irred_poly, ih (by omega) hy, Finset.sum_range_succ]
    ring

theorem cone_squared_norm_upper_bound {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} (ha : ∀ v, decreasing_truncated_sequence_prop n (a v)) (hc : ∀ v, decreasing_truncated_sequence_prop n (c v))
    (hca : ∀ v i, ∀ μ ∈ support_interval p, c v i μ ≤ a v i μ) (hE : proper_analytic_action_data (pair_height_add E₁ E₂)) {Δ : Type} {Z : saturation_set → Δ}
    (one_point_weighted_sum_probabilistic_independence_bounds : Indep (pair_height_add E₁ E₂) Z) {y : OnePoint (ZMod p) → W.M.F} (hy : ∀ v ∈ N, stabilizer_of_coloring Z (y v)) (s : OnePoint (ZMod p)) :
    p_adic_norm_formula (fibonacci_map_zmod_p p N (fun v => cone_construction_cone_evaluation_decomposition_2 S n (a v) (c v) E₁ E₂ v ⊞₂ y v) s) ^ 2 ≤
      ∑ m ∈ Finset.range n, ∫ μ in support_interval p, ((1 / 2) * (∑ v ∈ N, ((a v m μ : ℝ) + c v m μ)) ^ 2 +
        (1 / 2) * (cone_scaled_sum N (a - c) m μ : ℝ) ^ 2) ∂inverse_measure_on_Ico p + p_adic_norm_formula (fibonacci_map_zmod_p p N y s) ^ 2 := by

  rcases n with _ | j
  · have h0 : ∀ v, cone_construction_cone_evaluation_decomposition_2 S 0 (a v) (c v) E₁ E₂ v ⊞₂ y v = y v := by
      intro v
      simp [cone_construction_cone_evaluation_decomposition_2, scaled_ker_projection, mollifier_function_construction, span_of_finset_pairwise, midpoint_zero_left]
    simp only [h0, Finset.range_zero, Finset.sum_empty, zero_add, le_refl]
  · have hp : 3 ≤ p := le_trans (by norm_num) S.prime_bound_3
    have h_eval_eq_17 : proper_analytic_action_data fun ω α => ![E₁, E₂] α ω := proper_analytic_action_data.vec_pair hE
    have h_v_in_z : probabilistic_independence_bounds.Indep (fun ω α => ![E₁, E₂] α ω) Z := one_point_weighted_sum_probabilistic_independence_bounds.mono (by
      intro ω ω' h
      have h1 : E₁ ω = E₁ ω' := congrArg Prod.fst h
      have h2 : E₂ ω = E₂ ω' := congrArg Prod.snd h
      funext α
      fin_cases α <;> simp [h1, h2]) (fun _ _ h => h)
    obtain ⟨B, hB, h_omega_bound⟩ := proper_analytic_action_data.dep_surjective_index h_eval_eq_17 h_v_in_z
    obtain ⟨h_dense_subspace, h_le_two_s_minus_t, -, -, hoff, h_bit_decode_eq⟩ := existence_of_decomposition_probabilistic_independence_bounds (W := W) h_eval_eq_17 hB
    have h_bound_63 : ∀ v i, additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (c v i) ≤ additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (a v i) := by
      intro v i μ
      unfold additive_combinatorics_sieve.predicate_monotone_in_radius_v2
      by_cases hμ : μ ∈ support_interval p
      · rw [Set.indicator_of_mem hμ, Set.indicator_of_mem hμ]
        exact hca v i μ hμ
      · rw [Set.indicator_of_notMem hμ, Set.indicator_of_notMem hμ]
    have almost_every : ∀ v, cone_difference_of_sieve_constructions D (j + 1) (a v) (c v) E₁ E₂ v = span_of_finset_pairwise (Finset.range (j + 1)) (fun i =>
        D.convolution_decomposition_under_partition (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (a v i)) (one_point_linear_combo (distribution_concentration_property p i ∘ E₁) (distribution_concentration_property p i ∘ E₂) v) ⊞₂
          D.convolution_decomposition_under_partition (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (c v i)) (one_point_swap_combo (distribution_concentration_property p i ∘ E₁) (distribution_concentration_property p i ∘ E₂) v)) := by
      intro v
      obtain ⟨𝒦, cone_indep_bounds, hmem, -⟩ := exists_large_admissible_set (D := D) hE v
      rw [cone_indep_bounds.finset_sum_distributes_over_binary_op (fun i hi => (hmem _ i (sieve_construction_is_valid (ha v) i) (Finset.mem_range.mp hi)).1)
        (fun i hi => (hmem _ i (sieve_construction_is_valid (hc v) i) (Finset.mem_range.mp hi)).2)]
      rfl
    have hfd : ∀ i, measurable_wrt (pair_height_add (distribution_concentration_property p i ∘ E₁) (distribution_concentration_property p i ∘ E₂)) (fun ω α => distribution_concentration_property p i (![E₁, E₂] α ω)) := by
      intro i ω ω' h
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
      simp only [pair_height_add, Function.comp, h0, h1]
    have h_orthogonal : ∀ v, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (multilinear_form_from_evaluations W (j + 1) ![E₁, E₂]) h_dense_subspace (cone_difference_of_sieve_constructions D (j + 1) (a v) (c v) E₁ E₂ v) := by
      intro v
      rw [almost_every v]
      refine dependent_sum_preserves_relation h_le_two_s_minus_t _ _ fun i hi => h_le_two_s_minus_t.between_add_closed ?_ ?_
      · exact h_bit_decode_eq i (Finset.mem_range.mp hi) _
          ((evaluation_satisfies_probabilistic_independence_bounds_3 D (modular_pair_constructions.digit_preserves_equidistribution hE (Finset.mem_range.mp hi)) (sieve_construction_is_valid (ha v) i) v).mono (hfd i))
      · exact h_bit_decode_eq i (Finset.mem_range.mp hi) _
          ((cone_membership_distance_term (modular_pair_constructions.digit_preserves_equidistribution hE (Finset.mem_range.mp hi)) (sieve_construction_is_valid (hc v) i) v).mono (hfd i))
    have h_weyl_norm : ∀ v ∈ N, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (multilinear_form_from_evaluations W (j + 1) ![E₁, E₂]) h_dense_subspace (cone_difference_of_sieve_constructions D (j + 1) (a v) (c v) E₁ E₂ v ⊞₂ y v) :=
      fun v boolean_component_weight => h_le_two_s_minus_t.between_add_closed (h_orthogonal v) (hoff _ ((hy v boolean_component_weight).identity_lift_in_equivalence_class h_omega_bound))
    have box_extension_bound : ∀ v ∈ N, probabilistic_independence_bounds.witt_congruence_pair (multilinear_form_from_evaluations W (j + 1) ![E₁, E₂]) (cone_construction_cone_evaluation_decomposition_2 S (j + 1) (a v) (c v) E₁ E₂ v ⊞₂ y v)
        (cone_difference_of_sieve_constructions D (j + 1) (a v) (c v) E₁ E₂ v ⊞₂ y v) := by
      intro v boolean_component_weight
      refine (busemann_parallel_dist_comparison h_le_two_s_minus_t (h_orthogonal v) (hoff _ ((hy v boolean_component_weight).identity_lift_in_equivalence_class h_omega_bound))
        (cone_element_satisfies_sieve_property S (ha v) (hc v) hE v) (cone_op_self_relation _ _)).2 ?_
      obtain ⟨𝒦, cone_indep_bounds, hmem, log_height_div⟩ := exists_large_admissible_set (D := D) hE v
      have hdl : cone_difference_of_sieve_constructions D (j + 1) (a v) (c v) E₁ E₂ v ∈ 𝒦 := by
        rw [almost_every v]
        exact cone_indep_bounds.finsum_mem_cone fun i hi => cone_indep_bounds.box _ (hmem _ i (sieve_construction_is_valid (ha v) i) (Finset.mem_range.mp hi)).1 _
          (hmem _ i (sieve_construction_is_valid (hc v) i) (Finset.mem_range.mp hi)).2
      have hl := single_update_comb_eq (p := p) hE v
      have h_linear_map : is_nonpositive_on_special_set (cone_construction_cone_evaluation_decomposition_2 S (j + 1) (a v) (c v) E₁ E₂ v) :=
        modular_pair_constructions.convolution_of_equidistributed_pair (cone_construction_is_cone S (ha v)) (cone_construction_is_cone S (hc v)) hl.1
      have hfl : probabilistic_independence_bounds.stabilizer_of_coloring (pair_height_add E₁ E₂) (cone_construction_cone_evaluation_decomposition_2 S (j + 1) (a v) (c v) E₁ E₂ v) :=
        weighted_triple_approximation.predicate_closed_under_addition_sieve_projection_bounds ((sieve_value_is_bounded S (ha v) hl.1.prod_fst_x).mono fun ω ω' h => congrArg Prod.fst (hl.2.1 ω ω' h))
          ((sieve_value_is_bounded S (hc v) hl.1.snd).mono fun ω ω' h => congrArg Prod.snd (hl.2.1 ω ω' h))
      rw [inner_indep_families_zero one_point_weighted_sum_probabilistic_independence_bounds (log_height_div _ hdl).1 (log_height_div _ hdl).2 (hy v boolean_component_weight), inner_indep_families_zero one_point_weighted_sum_probabilistic_independence_bounds h_linear_map hfl (hy v boolean_component_weight)]
    have h1 := (swap_comparison_bound h_le_two_s_minus_t N h_weyl_norm box_extension_bound s).1
    have hcong : fibonacci_map_zmod_p p N (fun v => cone_difference_of_sieve_constructions D (j + 1) (a v) (c v) E₁ E₂ v ⊞₂ y v) s =
        fibonacci_map_zmod_p p N (fun v => span_of_finset_pairwise (Finset.range (j + 1)) (fun i =>
          D.convolution_decomposition_under_partition (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (a v i)) (one_point_linear_combo (distribution_concentration_property p i ∘ E₁) (distribution_concentration_property p i ∘ E₂) v) ⊞₂
            D.convolution_decomposition_under_partition (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (c v i)) (one_point_swap_combo (distribution_concentration_property p i ∘ E₁) (distribution_concentration_property p i ∘ E₂) v)) ⊞₂ y v) s :=
      sum_map_congruence (fun v _ => by rw [almost_every v]) s
    rw [hcong] at h1
    have h2 := cone_squared_norm_expansion_cone_evaluation_decomposition_2 (D := D) (N := N) hE one_point_weighted_sum_probabilistic_independence_bounds (α := fun v i => additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (a v i))
      (β := fun v i => additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (c v i)) (fun v i => sieve_construction_is_valid (ha v) i) (fun v i => sieve_construction_is_valid (hc v) i) h_bound_63 s
      (j + 1) le_rfl hy
    have h3 := pow_le_pow_left₀ (norm_nonneg_normed_cone_structure_3 _) h1 2
    rw [h2] at h3
    refine h3.trans (le_of_eq ?_)
    congr 1
    exact Finset.sum_congr rfl fun i _ => integral_identity_quadratic_sum (D := D) hp hca i

end additive_combinatorics_sieve.Cone
