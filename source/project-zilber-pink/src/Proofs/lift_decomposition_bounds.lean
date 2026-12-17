module

public import Proofs.empty_module_11

import Proofs.convex_combination_truncation

namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.stabilizer_of_coloring
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.stabilizer_of_coloring (smul)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.stabilizer_of_coloring
namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
open _root_.entropy_decomposition_determinant _root_.entropy_decomposition_determinant.probabilistic_independence_bounds

open normed_smul_metric_space katet_metric_space

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {j : ℕ} {D : dense_data_structure W} {η l : ℝ} {G : divisibility_structure W j}

namespace valuation_lift_structure

variable [W.IsDense] {O : valuation_lift_structure D η l G} (h : valid_params_probabilistic_independence_bounds p η l) (hG : good_function_structure_probabilistic_independence_bounds D η l j G)

variable {ϱ bound_3 : ℝ≥0} {γ γ' : ℝ → ℝ≥0} {q q' : divisibility_structure W (j + 1)}

include h hG

theorem Lift.lift_pair_decomposition (hq : O.Lift ϱ γ q) (g : transfer_structure_congruence p j) (s) :
    eventually_approximation_probabilistic_independence_bounds G g (Finsupp.single 0 (ϱ : ℝ) + Finsupp.single 1 (ϱ : ℝ))
      (scaled_ker_projection q (fun E => ϱ • G.up (j + 1) E) (lift_to_zmod_p_pow (apply_group_element_at_index g 0)) (lift_to_zmod_p_pow (apply_group_element_at_index g 1)) s) ∧
    O.to_onnf_abbrev (scaled_ker_projection q (fun E => ϱ • G.up (j + 1) E) (lift_to_zmod_p_pow (apply_group_element_at_index g 0)) (lift_to_zmod_p_pow (apply_group_element_at_index g 1)) s) =
      O.Z.F γ (one_point_linear_evaluation p (reduce_mod_p_probabilistic_independence_bounds_3 (apply_group_element_at_index g 0)) (reduce_mod_p_probabilistic_independence_bounds_3 (apply_group_element_at_index g 1)) s) ⊞₂
        ϱ • (O.G' (apply_group_element_at_index g 0) ⊞₂ O.G' (apply_group_element_at_index g 1)) :=
  sc_teichmuller_lift.lift_decomposition_zero_param h hG hq g s

theorem Lift.lift_finset_sum_decomposition (hq : O.Lift ϱ γ q) (g : transfer_structure_congruence p j) (C : Finset (OnePoint (ZMod p))) (s) :
    O.to_onnf_abbrev (fibonacci_map_zmod_p p C (scaled_ker_projection q (fun E => ϱ • G.up (j + 1) E) (lift_to_zmod_p_pow (apply_group_element_at_index g 0)) (lift_to_zmod_p_pow (apply_group_element_at_index g 1))) s) =
      ((C.card : ℝ≥0) * ϱ) • (O.G' (apply_group_element_at_index g 0) ⊞₂ O.G' (apply_group_element_at_index g 1)) ⊞₂
        fibonacci_map_zmod_p p C (fun v => O.Z.F γ (one_point_linear_evaluation p (reduce_mod_p_probabilistic_independence_bounds_3 (apply_group_element_at_index g 0)) (reduce_mod_p_probabilistic_independence_bounds_3 (apply_group_element_at_index g 1)) v)) s := by
  rw [op_commutativity]
  exact (sc_teichmuller_lift.lifted_sum_decomposition h hG hq g C s).2

variable {E₁ E₂ : saturation_set → ZMod (p ^ (j + 1))} (hE : proper_analytic_action_data (pair_height_add E₁ E₂))
  (C : Finset (OnePoint (ZMod p)))

include hE

private theorem lift_scalar_action_identity (hq : O.Lift ϱ γ q) {σ : equiv_relabeling_as_monodromy_matrix} (h1 : loc_action σ E₁ = lift_to_zmod_p_pow (apply_group_element_at_index (1 : transfer_structure_congruence p j) 0))
    (h2 : loc_action σ E₂ = lift_to_zmod_p_pow (apply_group_element_at_index (1 : transfer_structure_congruence p j) 1)) (v) :
    σ • scaled_ker_projection q (fun E => ϱ • G.up (j + 1) E) E₁ E₂ v =
      sc_teichmuller_lift.scaled_grid_construction q (fun E => ϱ • G.up (j + 1) E) 1 v := by
  rw [sc_teichmuller_lift.equivariant_construction_commutes_with_sigma hq.Z_is_equivalence.eqv (lift_zero_scalar h hG O ϱ).Z_is_equivalence.eqv hE σ v, h1, h2]

theorem Lift.lift_independent_sum_split (hq : O.Lift ϱ γ q) {Δ : Type} {Z : saturation_set → Δ}
    (one_point_weighted_sum_probabilistic_independence_bounds : Indep (pair_height_add E₁ E₂) Z)
    (y : OnePoint (ZMod p) → W.M.F) (hy : ∀ v ∈ C, stabilizer_of_coloring Z (y v)) (s) :
    fibonacci_map_zmod_p p C (fun v => scaled_ker_projection q (fun E => ϱ • G.up (j + 1) E) E₁ E₂ v ⊞₂ y v) s =
      fibonacci_map_zmod_p p C (scaled_ker_projection q (fun E => ϱ • G.up (j + 1) E) E₁ E₂) s ⊞₂ fibonacci_map_zmod_p p C y s := by
  obtain ⟨σ, h1, h2, I, hI, i_eq_map⟩ := sc_teichmuller_lift.good_pair_with_indep_extension hE one_point_weighted_sum_probabilistic_independence_bounds
  have hoff : ∀ v ∈ C, independent_of_all p j (σ • y v) := fun v boolean_component_weight =>
    ⟨I, stabilizer_of_coloring.indep_implies_determined (stabilizer_of_coloring.smul (hy v boolean_component_weight) σ) hI, i_eq_map⟩
  apply MulAction.injective σ
  dsimp only
  rw [sum_map_equivariance, smul_add_distributive, sum_map_equivariance, sum_map_equivariance]
  simp only [smul_add_distributive, lift_scalar_action_identity h hG hE hq h1 h2]
  exact sc_teichmuller_lift.split h hG hq C hoff s

theorem Lift.lift_cardinality_bound (hq : O.Lift ϱ γ q) (h3 : 3 ≤ C.card) {s} (hs : s ∉ C) :
    witt_congruence_pair (multilinear_form_from_evaluations W (j + 1) ![E₁, E₂]) (fibonacci_map_zmod_p p C (scaled_ker_projection q (fun E => ϱ • G.up (j + 1) E) E₁ E₂) s)
      (((C.card : ℝ≥0) * ϱ) • lifted_quadratic_form_pairing D η l j E₁ E₂ ⊞₂
        weighted_convolution_mf D η l j γ C E₁ E₂ s) ∧
    ∀ t : ℝ≥0, is_nonpositive_on_special_set (fibonacci_map_zmod_p p C (scaled_ker_projection q (fun E => ϱ • G.up (j + 1) E) E₁ E₂) s ⊞₂
      t • multilinear_form_from_evaluations W (j + 1) ![E₁, E₂]) := by
  have hy := lift_zero_scalar h hG O ϱ
  refine (main_variance_bound_probabilistic_independence_bounds_3 h hq.is_orthogonal_to_span_generalized hq.Z_is_equivalence.eqv hy.Z_is_equivalence.eqv hq.Z_satisfies_relation hy.Z_satisfies_relation hE C s).2 (le_of_eq ?_) h3 hs
  obtain ⟨σ, h1, h2⟩ := sc_teichmuller_lift.equiv_basis_exists hE
  have hc := (existence_of_quadratic_form_Q C).choose_spec.2.2 _ O.Z _ _
    (sc_teichmuller_lift.independence_of_family_from_finset (1 : transfer_structure_congruence p j)) γ hq.is_orthogonal_to_span_generalized s
  rw [measure_m_equals_opaque_constant O h hG] at hc
  rw [← sc_teichmuller_lift.sigma_preserves_measure σ, sum_map_equivariance, funext (lift_scalar_action_identity h hG hE hq h1 h2),
    sc_teichmuller_lift.lifted_sum_norm_squared h hG hq 1 C s]
  congr 1
  exact hc.symm

theorem Lift.lift_exponential_bound_spectral_lift_constructions {G' : divisibility_structure W (j + 1)} (hG' : O.Lift 1 (interval_indicator_probabilistic_independence_bounds_3 η l) G') {α : ℝ≥0}
    (hα : α ≤ 1)
    (hk : 2 * Real.exp (log_ratio_expr η) ≤ C.card * α) (s) :
    let apply_martingale_transform : ℝ≥0 → divisibility_structure W (j + 1) := fun α E => (1 - α) • G.up (j + 1) E ⊞₂ α • G' E
    let c : ℝ≥0 := (lo η l).toNNReal
    let x := fun v => c • scaled_ker_projection (apply_martingale_transform α) (G.up (j + 1)) E₁ E₂ v
    p_adic_norm_formula (fibonacci_map_zmod_p p C x s) ^ 2 =
      C.card ^ 2 * p_adic_norm_formula (x s) ^ 2 - 2 * C.card * α * lo η l * (hi_expand η l - lo η l) +
      (hi_expand η l ^ 2 - lo η l ^ 2) ∧
    dist (fibonacci_map_zmod_p p C x s) ((C.card : ℝ≥0) • x s) ^ 2 = hi_expand η l ^ 2 - lo η l ^ 2 ∧
    dist (((C.card : ℝ≥0) * c)⁻¹ • fibonacci_map_zmod_p p C x s)
      (scaled_ker_projection (apply_martingale_transform (α - (C.card : ℝ≥0)⁻¹)) (apply_martingale_transform (C.card : ℝ≥0)⁻¹) E₁ E₂ s) ≤
      η * √(2 * log_ratio_expr η) / C.card := by
  intro apply_martingale_transform c x
  obtain ⟨σ, h1, h2⟩ := sc_teichmuller_lift.equiv_basis_exists (j := j) hE
  have spectrum_map_comp_3 : (C.card : ℝ≥0)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ <| by
    contrapose! hk
    simp [Nat.lt_one_iff.1 (by exact_mod_cast hk), Real.exp_pos]
  have gb_result := (lift_zero_scalar h hG O c).Z_is_equivalence.eqv
  have eA := ((sc_teichmuller_lift.lift_preserved_under_convex_combination h hG hG' hα).smul h hG c).Z_is_equivalence.eqv
  have hx : ∀ v, σ • x v = sc_teichmuller_lift.scaled_grid_construction (fun E => c • sc_teichmuller_lift.apply_martingale_transform G G' α E)
      (fun E => c • G.up (j + 1) E) 1 v := fun v => by
    change σ • x v = scaled_ker_projection _ _ (lift_to_zmod_p_pow (apply_group_element_at_index (1 : transfer_structure_congruence p j) 0)) (lift_to_zmod_p_pow (apply_group_element_at_index (1 : transfer_structure_congruence p j) 1)) v
    rw [← h1, ← h2, ← sc_teichmuller_lift.equivariant_construction_commutes_with_sigma eA gb_result hE σ v]
    congr 1
    induction v using OnePoint.rec <;> simp [x, scaled_ker_projection, box_equivariant, apply_martingale_transform]
  have hH : σ • fibonacci_map_zmod_p p C x s = fibonacci_map_zmod_p p C (sc_teichmuller_lift.scaled_grid_construction (fun E => c • sc_teichmuller_lift.apply_martingale_transform G G' α E)
      (fun E => c • G.up (j + 1) E) 1) s := by rw [sum_map_equivariance, funext hx]
  obtain ⟨idempotent_commutes_with_a, prime_bound, e_map_i_idempotent⟩ := sc_teichmuller_lift.lift_one_exp_bound h hG hG' hα 1 C hk s
  refine ⟨?_, ?_, ?_⟩
  · rw [← sc_teichmuller_lift.sigma_preserves_measure σ (fibonacci_map_zmod_p p C x s), hH, ← sc_teichmuller_lift.sigma_preserves_measure σ (x s), hx]; exact idempotent_commutes_with_a
  · rw [← dist_smul σ, smul_comm σ, hH, hx]; exact prime_bound
  · rw [← dist_smul σ, smul_comm σ _ (fibonacci_map_zmod_p p C x s), hH,
      sc_teichmuller_lift.equivariant_construction_commutes_with_sigma (sc_teichmuller_lift.lift_preserved_under_convex_combination h hG hG' (tsub_le_self.trans hα)).Z_is_equivalence.eqv
        (sc_teichmuller_lift.lift_preserved_under_convex_combination h hG hG' spectrum_map_comp_3).Z_is_equivalence.eqv hE σ s, h1, h2]
    exact e_map_i_idempotent

set_option linter.unusedVariables false in
theorem Lift.lift_construction_with_cardinality (hq : O.Lift (eigendecomposition_data η l) (min_gap_nnreal η l) q) (h3 : 3 ≤ C.card) (s) :
    let Φ := scaled_ker_projection q (fun E => eigendecomposition_data η l • G.up (j + 1) E) E₁ E₂
    dist (fibonacci_map_zmod_p p C Φ s) ((C.card : ℝ≥0) • Φ s) ≤ 7 * l * √(log_ratio_expr η) := by
  intro Φ
  obtain ⟨σ, h1, h2⟩ := sc_teichmuller_lift.equiv_basis_exists (j := j) hE
  have hΦ := lift_scalar_action_identity h hG hE hq h1 h2
  rw [← dist_smul σ, smul_comm σ, sum_map_equivariance, funext hΦ, hΦ]
  exact sc_teichmuller_lift.lift_phi_definition h hG hq 1 C s

end valuation_lift_structure

end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
