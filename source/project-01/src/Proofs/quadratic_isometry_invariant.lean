import Proofs.manifold_chart_structure
noncomputable section
open MeasureTheory Complex
open scoped InnerProductSpace ComplexOrder
open derivation_frame_existence derivation_frame_existence.spectral_sl2_analytic
namespace ideal_saturation_main_theorems.spectral_sl2_analytic.gram_matrix_determinant
theorem q_invariant_under_isometry {S S₀ : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S] [NormedAddCommGroup S₀] [InnerProductSpace ℂ S₀] {P : operator_data_spectral_sl2_analytic S} {P₀ : operator_data_spectral_sl2_analytic S₀}
    (a : P.hodge_structure_props) (a₀ : P₀.hodge_structure_props) {e : S →L[ℂ] S₀} {e' : S₀ →L[ℂ] S} (i : P.isomorphism_props P₀ e e') (coordinate_cell : operator_data_spectral_sl2_analytic.multivariate_ideal_membership P₀.d (conjugate_operator e e' P.L - P₀.L))
    {v : S} (ratio_le_sum_cross : P.d v = 0) (k : ℕ) : P.Q v ((P.L ^ k) v) = P₀.Q (e v) ((P₀.L ^ k) (e v)) := by
  obtain ⟨w, hw⟩ := coordinate_cell
  have h : P.d ((P.L ^ k) v) = 0 ∧ ∃ u, e ((P.L ^ k) v) = (P₀.L ^ k) (e v) + P₀.d u := by
    induction k with
    | zero => exact ⟨ratio_le_sum_cross, 0, by simp⟩
    | succ k ih =>
      obtain ⟨c, u, hu⟩ := ih
      have h1 : P.L (P.d ((P.L ^ k) v)) = P.d (P.L ((P.L ^ k) v)) := LinearMap.congr_fun a.unique_min_weight_coeff.eq _
      have h2 : P₀.L (P₀.d u) = P₀.d (P₀.L u) := LinearMap.congr_fun a₀.unique_min_weight_coeff.eq _
      have h3 : e (P.L (e' (e ((P.L ^ k) v)))) - P₀.L (e ((P.L ^ k) v)) = P₀.d (w (e ((P.L ^ k) v))) + w (P₀.d (e ((P.L ^ k) v))) :=
        LinearMap.congr_fun hw _
      rw [i.left, ← i.d, c, map_zero, map_zero, add_zero, sub_eq_iff_eq_add'] at h3
      rw [pow_succ', pow_succ', ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply]
      refine ⟨by rw [← h1, c, map_zero], P₀.L u + w (e ((P.L ^ k) v)), ?_⟩
      rw [h3, map_add P₀.d, ← h2, ← add_assoc, ← map_add, ← hu]
  obtain ⟨-, u, hu⟩ := h
  have s := a₀.h_antisymmetry (e v) u
  rw [← i.d, ratio_le_sum_cross, map_zero, operator_data_spectral_sl2_analytic.Q, inner_zero_left, zero_eq_neg, operator_data_spectral_sl2_analytic.Q] at s
  rw [← i.Q, hu, operator_data_spectral_sl2_analytic.Q, operator_data_spectral_sl2_analytic.Q, map_add, inner_add_right, s, add_zero]

variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] {G : clifford_module_structure n V}
theorem nz (H : base_hypotheses_spectral_sl2_analytic_3) (G : clifford_module_structure n V) : ∃ k, G.q G.quadratic_form_gamma_determinant ((G.L 1 ^ k) G.quadratic_form_gamma_determinant) ≠ 0 := by
  by_contra! z
  obtain ⟨-, -, d0, -, hN, hh, -⟩ := H.field_torsion_bound n V G
  obtain ⟨sl, coordinate_cell, -⟩ := H.form_preservation_diophantine n V G 1 Matrix.PosDef.one
  have v0 : G.quadratic_form_gamma_determinant ≠ 0 := fun e => by simpa [e] using G.q_top_top_eq_one
  let W := Submodule.span ℂ (Set.range fun k => (G.L 1 ^ k) G.quadratic_form_gamma_determinant)
  have st : ∀ X : V →L[ℂ] V, (∀ k, X ((G.L 1 ^ k) G.quadratic_form_gamma_determinant) ∈ W) → ∀ u ∈ W, X u ∈ W := fun X h =>
    (Submodule.span_le (p := W.comap X.toLinearMap)).2 (Set.range_subset_iff.2 h)
  have m : ∀ k, (G.L 1 ^ k) G.quadratic_form_gamma_determinant ∈ W := fun k => Submodule.subset_span ⟨k, rfl⟩
  have substitution_hom : ∀ k, (G.L 1 ^ (k + 1)) G.quadratic_form_gamma_determinant = G.L 1 ((G.L 1 ^ k) G.quadratic_form_gamma_determinant) := fun k => by rw [pow_succ']; rfl
  have antisymmetric_bilinear_form := st (G.L 1) fun k => substitution_hom k ▸ m (k + 1)
  have scaled_partial_sum_probabilistic_independence_bounds_2 := st G.N fun k => by
    have : G.N ((G.L 1 ^ k) G.quadratic_form_gamma_determinant) = (G.L 1 ^ k) (G.N G.quadratic_form_gamma_determinant) := ContinuousLinearMap.ext_iff.1 (coordinate_cell.pow_right k).eq _
    rw [this, hN, ContinuousLinearMap.smul_apply, d0, smul_zero, map_zero]
    exact zero_mem _
  have sh := st G.h fun k => by
    induction k with
    | zero =>
      rw [hh, ContinuousLinearMap.sub_apply]
      exact sub_mem ((d0 _).symm ▸ zero_mem _ : G.shift_deriv _ G.quadratic_form_gamma_determinant ∈ W) (W.smul_mem _ (m 0))
    | succ k ih =>
      have : G.h (G.L 1 ((G.L 1 ^ k) G.quadratic_form_gamma_determinant)) - G.L 1 (G.h ((G.L 1 ^ k) G.quadratic_form_gamma_determinant)) = (2 : ℂ) • G.L 1 ((G.L 1 ^ k) G.quadratic_form_gamma_determinant) :=
        ContinuousLinearMap.ext_iff.1 sl.hL _
      rw [substitution_hom, sub_eq_iff_eq_add.1 this]
      exact add_mem (W.smul_mem _ (antisymmetric_bilinear_form _ (m k))) (antisymmetric_bilinear_form _ ih)
  have h_symplectic_matrix := st (G.Λ 1) fun k => by
    induction k with
    | zero => simp [clifford_module_structure.Λ, clifford_module_structure.a', clifford_module_structure.term_inv, G.gamma_det_vanishes]
    | succ k ih =>
      have : G.L 1 (G.Λ 1 ((G.L 1 ^ k) G.quadratic_form_gamma_determinant)) - G.Λ 1 (G.L 1 ((G.L 1 ^ k) G.quadratic_form_gamma_determinant)) = G.h ((G.L 1 ^ k) G.quadratic_form_gamma_determinant) :=
        ContinuousLinearMap.ext_iff.1 sl.commutator_eq_h _
      rw [substitution_hom, ← sub_eq_iff_comm.1 this]
      exact sub_mem (antisymmetric_bilinear_form _ ih) (sh _ (m k))
  have subspace_family_trivial : ∀ j, (G.T 1 ^ j) G.quadratic_form_gamma_determinant ∈ W := fun j => by
    induction j with
    | zero => exact m 0
    | succ j ih =>
      rw [pow_succ']
      exact add_mem (scaled_partial_sum_probabilistic_independence_bounds_2 _ ih) (W.smul_mem _ (sub_mem (antisymmetric_bilinear_form _ ih) (h_symplectic_matrix _ ih)))
  have sp : ∀ p : Polynomial ℂ, Polynomial.aeval (G.T 1) p G.quadratic_form_gamma_determinant ∈ W := fun p => by
    rw [Polynomial.aeval_eq_sum_range, ContinuousLinearMap.sum_apply]
    exact sum_mem fun j _ => W.smul_mem _ (subspace_family_trivial j)
  have sσ : G.σ 1 G.quadratic_form_gamma_determinant ∈ W := by
    rw [clifford_module_structure.σ, sign_of_bool, ContinuousLinearMap.sum_apply]
    exact sum_mem fun j _ => W.smul_mem _ (sp _)
  have : G.q G.quadratic_form_gamma_determinant (G.σ 1 G.quadratic_form_gamma_determinant) = 0 := (Submodule.span_le (p := LinearMap.ker (G.q G.quadratic_form_gamma_determinant).toLinearMap)).2 (Set.range_subset_iff.2 z) sσ
  simpa [this] using (H.dvr_uniformizer_order n V G 1 Matrix.PosDef.one).2.2.1 _ v0
theorem scaled_y0 (H : base_hypotheses_spectral_sl2_analytic_3) {g : sq_matrix n} (hg : g.PosDef) (k : ℕ) : G.q G.quadratic_form_gamma_determinant ((G.L g ^ k) G.quadratic_form_gamma_determinant) / g.det = G.q G.quadratic_form_gamma_determinant ((G.L 1 ^ k) G.quadratic_form_gamma_determinant) := by
  obtain ⟨-, -, A, -, lambda_slope, -, -, -, dA, rfl⟩ := (H.germ_at_zero n).2.1 g hg
  obtain ⟨-, d, l, -⟩ := (H.form_preservation_diophantine n V G 1 Matrix.PosDef.one).2.2.2.2.2.2.2 A lambda_slope dA.ne'
  have e : G.Γ A ((G.L 1 ^ k) G.quadratic_form_gamma_determinant) = (G.L (pull A 1) ^ k) (G.Γ A G.quadratic_form_gamma_determinant) := ContinuousLinearMap.ext_iff.1 (SemiconjBy.pow_right l k) _
  have q := (H.G2 n V G).2.2.2.2.1 A G.quadratic_form_gamma_determinant ((G.L 1 ^ k) G.quadratic_form_gamma_determinant)
  rw [e, G.gamma_det_eq] at q
  rw [q, d, Matrix.det_one, mul_one, mul_div_cancel_left₀ _ (ofReal_ne_zero.2 dA.ne')]
theorem mem_and_inv_mem_implies_reduction_nonzero (H : extended_hypotheses_spectral_sl2_analytic_3) {Z : compact_riemannian_manifold_data n} (K : cone_data_transcendence_cone_existence G Z) : ∃ v : K.S, (K.ι v = fun _ => G.quadratic_form_gamma_determinant) ∧ K.P.d v = 0 ∧
    ∀ k, K.P.Q v ((K.P.L ^ k) v) = K.μ.real Set.univ • G.q G.quadratic_form_gamma_determinant ((G.L 1 ^ k) G.quadratic_form_gamma_determinant) := by
  have r : ∀ c : refined_local_solution_data n Z.M, G.rep (fun _ => G.quadratic_form_gamma_determinant) c = fun _ => G.quadratic_form_gamma_determinant := fun c => funext fun y => G.gamma_det_eq _
  obtain ⟨v, ratio_le_sum_cross⟩ := (K.range fun _ => G.quadratic_form_gamma_determinant).2 fun x => ⟨_, Z.c_prime_is_valid x, mem_chart_source _ x, .of_forall fun y => r _ ▸ contDiffAt_const⟩
  obtain ⟨one_le_I1, -, -, -, -, -, -, one_le_two_pow_nat, -⟩ := H.operator_lift_algebra n V G Z K
  have false_paired_element_from_galois : K.commutes_with_family K.P.L fun x => G.L (Z.g x) := one_le_I1 _ ((H.ring_hom_valuation_descend n V G Z).2.2.2.1 _ (.tail _ (.tail _ (.head _))))
  refine ⟨v, ratio_le_sum_cross, K.inj ((K.d_eq v).trans (funext fun x => ?_)), fun k => ?_⟩
  · simp [ratio_le_sum_cross, clifford_module_structure.matrix_fderiv, r, clifford_module_structure.vec_val_eq_is_prop, clifford_module_structure.a_evaluation, clifford_module_structure.b_evaluation, primrec_list_int_get, power_basis_from_adjoin]
  · have a : ∀ x, K.ι ((K.P.L ^ k) v) x = (G.L (Z.g x) ^ k) G.quadratic_form_gamma_determinant := fun x => by
      induction k with
      | zero => exact congrFun ratio_le_sum_cross x
      | succ k ih => rw [pow_succ', pow_succ', ContinuousLinearMap.mul_apply, false_paired_element_from_galois, ih, ContinuousLinearMap.mul_apply]
    simp only [one_le_two_pow_nat, a, ratio_le_sum_cross, scaled_y0 H.tobase_hypotheses_spectral_sl2_analytic_3 (Z.pos _), integral_const]
theorem from_avg (H : full_hypotheses) {Z₀ Z : compact_riemannian_manifold_data n} (K₀ : cone_data_transcendence_cone_existence G Z₀) (K : cone_data_transcendence_cone_existence G Z) (Φ : Z₀.M ≃ₜ Z.M) (d : all_charts_admissible Φ) (c : congruent_mod_M_over_N Φ) :
    K₀.μ.real Set.univ = K.μ.real Set.univ := by
  obtain ⟨e, he, -⟩ := H.lie_adjoint_and_bilinear_forms n V G Z K Z₀ K₀ Φ d
  obtain ⟨e', coroot_commutes_with_other_e, -⟩ := H.lie_adjoint_and_bilinear_forms n V G Z₀ K₀ Z K Φ.symm ((H.poly_q n Z₀ Z Φ).1 d).1
  obtain ⟨v, v1, v2, v3⟩ := mem_and_inv_mem_implies_reduction_nonzero H.toextended_hypotheses_spectral_sl2_analytic_3 K
  obtain ⟨v₀, period_matrix_col0, -, third_moment_residual⟩ := mem_and_inv_mem_implies_reduction_nonzero H.toextended_hypotheses_spectral_sl2_analytic_3 K₀
  obtain ⟨k, hk⟩ := nz H.toextended_hypotheses_spectral_sl2_analytic_3.tobase_hypotheses_spectral_sl2_analytic_3 G
  have ev : e v = v₀ := K₀.inj (funext fun x => by
    have := he _ ((H.D1 n Z).1 _ (Z.c_prime_is_valid (Φ x))).1 v (lift_2 Φ (chartAt (E n) (Φ x)) x) (mem_chart_target _ (Φ x))
    rw [(((H.D2 n V G Z₀).1 (K₀.ι (e v)) x).2 _ (d (Φ x)) ⟨trivial, mem_chart_source _ (Φ x)⟩).1, this, v1, period_matrix_col0, clifford_module_structure.rep, G.gamma_det_eq, G.gamma_det_eq])
  have := q_invariant_under_isometry ((H.ideal_witness_finite_set_property n V G Z).2 K).1.1 ((H.ideal_witness_finite_set_property n V G Z₀).2 K₀).1.1 (H.matrix_bound_from_data n V G Z K Z₀ K₀ Φ d e e' he coroot_commutes_with_other_e).1
    (H.least_value_vanishing n V G Z K Z₀ K₀ Φ d e e' he coroot_commutes_with_other_e c) v2 k
  rw [ev, v3, third_moment_residual] at this
  exact (smul_left_injective ℝ hk this).symm
end ideal_saturation_main_theorems.spectral_sl2_analytic.gram_matrix_determinant
