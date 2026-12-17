module

public import Proofs.normed_cone_quadratic_form
public import Proofs.coeff_map_zmod_lift
import Proofs.scaled_grid_lattice

namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds (shifted_distance_infimum busemann_homogeneous sum_seminorm_le_seminorm_sum)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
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
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {j : ℕ}
variable [W.IsDense] {D : dense_data_structure W} {η l : ℝ} {G : divisibility_structure W j}

namespace scaled_grid_lattice
omit [W.IsDense] in
theorem sum_le_max_inner_product {M : finite_strict_complete_distance.{0} (positive_valuation_set p)} (C : Finset (OnePoint (ZMod p)))
    (z : OnePoint (ZMod p) → M.F) (s) (u : M.F) : ∑ v ∈ C, fin_sum_inclusion (z v) u ≤ fin_sum_inclusion (fibonacci_map_zmod_p p C z s) u := by
  simpa only [fibonacci_map_zmod_p, Finset.sum_map, Function.leftInverse_invFun (proportional_entries_from (K := positive_valuation_set p) p).injective _] using
    sum_seminorm_le_seminorm_sum p (C.map (proportional_entries_from p)) (fun v => z (Function.invFun (proportional_entries_from p) v)) (proportional_entries_from p s) u
omit [W.IsDense] in
theorem single_basis_nonvanishing (v : OnePoint (ZMod p)) :
    one_point_linear_evaluation p (Finsupp.single 0 1) (Finsupp.single 1 1) v ≠ 0 := by
  intro e
  cases v with
  | infty => simpa [one_point_linear_evaluation] using DFunLike.congr_fun e 1
  | coe s => simpa [one_point_linear_evaluation] using DFunLike.congr_fun e 0
omit [W.IsDense] in
theorem quadratic_form_identity_scaled_grid_lattice {M : finite_strict_complete_distance.{0} (positive_valuation_set p)} (B : admissible_data_probabilistic_independence_bounds p M) (c : ℝ≥0) :
    B.scaled_norm_sq_fourier_mellin_transform_3 c = p_adic_norm_formula (fibonacci_map_zmod_p p Finset.univ
      (fun v => B.F (c • 1) (one_point_linear_evaluation p (Finsupp.single 0 1) (Finsupp.single 1 1) v))
      OnePoint.infty) ^ 2 := by
  rw [admissible_data_probabilistic_independence_bounds.scaled_norm_sq_fourier_mellin_transform_3, dense_module_embedding.sum_map_congruence _ fun v _ =>
    (B.f_map_smul (show measurable_bdd_above_on_Ico p 1 from measurable_bdd_above_on_Ico.const 1) c (single_basis_nonvanishing v)).symm]
omit [W.IsDense] in
theorem pair_element_join_is_witness : proper_analytic_action_data (pair_height_add (lift_to_zmod_p_pow (single_finsupp_probabilistic_independence_bounds 0 : localization_at_prime_derivation_existence_localization p j)) (lift_to_zmod_p_pow (single_finsupp_probabilistic_independence_bounds 1 : localization_at_prime_derivation_existence_localization p j))) :=
  independent_family_measure.equiv_preserves_valid_config (independent_family_from_embedding_probabilistic_independence_bounds_3 (1 : transfer_structure_congruence p j) Fin.valEmbedding)
    (piFinTwoEquiv fun _ => ZMod (p ^ (j + 1)))
theorem scaling_commutes_with_operator (c : ℝ≥0) {γ : ℝ → ℝ≥0} (hγ : measurable_bdd_above_on_Ico p γ) {L : saturation_set → ZMod (p ^ (j + 1))}
    (hL : proper_analytic_action_data L) :
    digit_weighted_with_piecewise_gamma D η l j c (c • γ) L = c • digit_weighted_with_piecewise_gamma D η l j 1 γ L := by
  have hp := weighted_function_satisfies_condition (η := η) (l := l) (j := j) (ϱ := 1) hγ
  rw [digit_weighted_with_piecewise_gamma, digit_weighted_with_piecewise_gamma, ← (weight_family_linearity hp hp c hL).2.1]
  congr 1
  funext i μ
  simp only [piecewise_weight_coefficient, Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
  split_ifs <;> simp [mul_add, mul_assoc]
def scaled_grid_construction (G : divisibility_structure W j) (c : ℝ≥0) : OnePoint (ZMod p) → W.M.F :=
  scaled_ker_projection (fun L => c • lift_one_plus G L) (fun L => c • G.up (j + 1) L) (lift_to_zmod_p_pow (single_finsupp_probabilistic_independence_bounds 0)) (lift_to_zmod_p_pow (single_finsupp_probabilistic_independence_bounds 1))

omit [W.IsDense] in
theorem decomposition_of_scaled_grid_lattice (c : ℝ≥0) (v : OnePoint (ZMod p)) :
    scaled_grid_construction G c v = c • lift_one_plus G (lift_to_zmod_p_pow (morphism_phi_j j v)) ⊞₂ c • G.up (j + 1) (lift_to_zmod_p_pow (one_point_to_finsupp_alt j v)) := by
  rw [evaluation_of_decomposition_scaled_grid_lattice_2, evaluation_of_decomposition_scaled_grid_lattice_3]
  rfl
variable (h : valid_params_probabilistic_independence_bounds p η l) (hG : good_function_structure_probabilistic_independence_bounds D η l j G)
include h hG

theorem supremum_squared_upper_bound (c : ℝ≥0) : p_adic_norm_formula (fibonacci_map_zmod_p p Finset.univ (scaled_grid_construction G c) OnePoint.infty) ^ 2 ≤
    2 * ((Finset.univ : Finset (OnePoint (ZMod p))).card * c) ^ 2 * (j * log_ratio_expr η) +
      (D.B even_embedding).scaled_norm_sq_fourier_mellin_transform_3 c := by
  have one : measurable_bdd_above_on_Ico p (1 : ℝ → ℝ≥0) := measurable_bdd_above_on_Ico.const 1
  have subgroup_finiteness_property_base : ∀ {Ξ x y : W.M.F}, witt_congruence_pair Ξ x y → witt_congruence_pair Ξ (c • x) (c • y) := fun e => by
    rw [witt_congruence_pair, busemann_homogeneous, show shifted_distance_infimum _ _ _ = 0 from e, mul_zero]
  refine (main_variance_bound_probabilistic_independence_bounds_3 h (one.smul c)
    (fun g E hE => by beta_reduce; rw [smul_comm, (hG.transform_G_has_property h).eqv g E hE])
    (fun g E hE => by beta_reduce; rw [smul_comm, (G_satisfies_property h hG).eqv g E hE])
    (fun L hL => by rw [scaling_commutes_with_operator c one hL]; exact subgroup_finiteness_property_base (hG.gauss_sum_W_pairing h hL).1) (fun L hL => by
      have e := scaling_commutes_with_operator (D := D) (η := η) (l := l) c (show measurable_bdd_above_on_Ico p 0 from measurable_bdd_above_on_Ico.const 0) hL
      rw [_root_.smul_zero] at e
      exact e ▸ subgroup_finiteness_property_base (hG.gauss_sum_W_pairing h hL).2) pair_element_join_is_witness _ _).1.trans (add_le_add le_rfl (le_of_eq ?_))
  rw [quadratic_form_identity_scaled_grid_lattice,
    (existence_of_quadratic_form_Q _).choose_spec.2.2 _ (D.B even_embedding) _ _ (single_independent zero_ne_one) _ (one.smul c),
    D.commutator_identity_algebraic_group_decomposition, D.dense_system_measure_is_canonical (le_trans (by norm_num) h.prime_bound_3)]
theorem single_element_decomposition (g : transfer_structure_congruence p j) (i : ℕ) (c : ℝ≥0) :
    eventually_approximation_probabilistic_independence_bounds G g (Finsupp.single i c) (c • lift_one_plus G (lift_to_zmod_p_pow (apply_group_element_at_index g i))) ∧
    eventually_approximation_probabilistic_independence_bounds G g (Finsupp.single i c) (c • G.up (j + 1) (lift_to_zmod_p_pow (apply_group_element_at_index g i))) := by
  rw [← (by simp : (c : ℝ) • Finsupp.single i (1 : ℝ) = Finsupp.single i (c : ℝ))]
  constructor <;> refine eventually_approximation_probabilistic_independence_bounds.smul h hG ?_ c
  · simpa using single_weight_in_box h hG g i (hG.transform_G_has_property h).eqv (ϱ := 1) (by simpa using hG.gauss_sum_le_W_bound h)
      (by simpa using fun _ hL => (hG.gauss_sum_mixed_properties h hL).1)
  · simpa using single_weight_in_box h hG g i (G_satisfies_property h hG).eqv (ϱ := 1)
      (by simpa using (hG.G_up_properties h j.le_succ).2.2.1)
      (by simpa [norm_sq_eq_sq_norm] using fun L (hL : proper_analytic_action_data L) =>
        hG.norm_sq_of_G_eq_j_times_v h (hL.comp (reduction_injective_probabilistic_independence_bounds j.le_succ)))
theorem pair_single_decomposition (c : ℝ≥0) (v : OnePoint (ZMod p)) :
    eventually_approximation_probabilistic_independence_bounds G 1 (Finsupp.single 0 (c : ℝ) + Finsupp.single 1 (c : ℝ)) (scaled_grid_construction G c v) := by
  obtain ⟨g, h0, h1, hs⟩ := exists_generating_polynomial_for_projective_pair (j := j) v
  have hu := (single_element_decomposition h hG g 0 c).1.box h hG (single_element_decomposition h hG g 1 c).2
  rw [h0, h1, ← decomposition_of_scaled_grid_lattice] at hu
  refine hu.congr h hG (lift_eq_of_span_eq h hG g 1 {0, 1} {0, 1} hs c _ _ ?_ ?_) <;>
    intro i <;> rcases i with _ | _ | i <;> simp [Finsupp.single_apply] <;> omega
end scaled_grid_lattice

namespace valuation_lift_structure
variable (O : valuation_lift_structure D η l G) (h : valid_params_probabilistic_independence_bounds p η l) (hG : good_function_structure_probabilistic_independence_bounds D η l j G)
open scaled_grid_lattice
include h hG

omit h hG [W.IsDense] in
def scaled_pair_of_spectral_projections (c : ℝ≥0) (v : OnePoint (ZMod p)) : O.T.N.F := c • (O.G' (one_point_to_finsupp_alt j v) ⊞₂ O.G' (morphism_phi_j j v))

private theorem scaled_pair_action_equals_scalar_chain_submodule (c : ℝ≥0) (v : OnePoint (ZMod p)) : O.scaled_pair_of_spectral_projections c v = c • O.to_onnf_abbrev (mf_truncation G 2) := by
  obtain ⟨g, h0, h1, hs⟩ := exists_generating_polynomial_for_projective_pair (j := j) v
  rw [scaled_pair_of_spectral_projections, ← h0, ← h1, box_equivariant, ← O.T.O_map_smul, ← O.T.O_map_smul, ← (box_map_isometry_preserves_structure h hG O.T
      (subset_closure ⟨_, (single_element_decomposition h hG g 1 c).2⟩)
      (subset_closure ⟨_, (single_element_decomposition h hG g 0 c).2⟩)).2.1,
    ← box_equivariant, O.T.O_map_smul, op_commutativity, mf_truncation, (by decide : Finset.range 2 = {0, 1}),
    span_equality_implies_invariant_equality h hG 1 g _ _ hs.symm, lift_to_module_element,
    finite_sum_decomposition_scaled_grid_lattice_3 g (i := 0) (by simp) fun l => up_embedded_null_and_separated h hG (endo_coeff_nonzero g l),
    Finset.erase_insert (by simp), conditional_lift_independence.finprod_singleton]

theorem one_point_scaled_pair_decomposition (c : ℝ≥0) (v : OnePoint (ZMod p)) : O.Z.is_orthogonal_to_span (O.scaled_pair_of_spectral_projections c v) ∧ O.to_onnf_abbrev (scaled_grid_construction G c v) =
    O.Z.F (c • 1) (one_point_linear_evaluation p (Finsupp.single 0 1) (Finsupp.single 1 1) v) ⊞₂ O.scaled_pair_of_spectral_projections c v := by
  obtain ⟨g, h0, h1, -⟩ := exists_generating_polynomial_for_projective_pair (j := j) v
  have k := fun i => O.Z_property_of_G_prime h hG (endo_coeff_nonzero g i)
  have one : measurable_bdd_above_on_Ico p (1 : ℝ → ℝ≥0) := measurable_bdd_above_on_Ico.const 1
  obtain ⟨φ, hφ, h_phi_4⟩ := nonzero_element_has_nonvanishing_functional (endo_coeff_nonzero g 0)
  have cone := O.Z.orthogonal_set_is_nonempty.cone
  rw [scaled_pair_of_spectral_projections, decomposition_of_scaled_grid_lattice, ← coefficient_of (j := j), ← h0, ← h1]
  refine ⟨cone.smul c _ (cone.box _ (k 1) _ (k 0)), ?_⟩
  simp only [(box_map_isometry_preserves_structure h hG O.T (subset_closure ⟨_, (single_element_decomposition h hG g 0 c).1⟩)
    (subset_closure ⟨_, (single_element_decomposition h hG g 1 c).2⟩)).2.1, O.T.O_map_smul, O.norm_eq_add_of_nonzero h hG (endo_coeff_nonzero g 0),
    O.Z.f_map_smul one c (endo_coeff_nonzero g 0)]
  rw [← box_equivariant, ← box_equivariant]
  exact congrArg _ ((op_commutativity _ _).trans (((O.Z.weight_inverse_exists one hφ h_phi_4).smooth_add_assoc (k 1 _ φ hφ h_phi_4)
    (k 0 _ φ hφ h_phi_4)).symm.trans (op_commutativity _ _)))
theorem cardinality_scaled_lower_bound (c : ℝ≥0) (C : Finset (OnePoint (ZMod p))) (s) :
    2 * (C.card * c) ^ 2 * (j * log_ratio_expr η) ≤ p_adic_norm_formula (fibonacci_map_zmod_p p C (O.scaled_pair_of_spectral_projections c) s) ^ 2 := by
  have hP : j * log_ratio_expr η = p_adic_norm_formula (O.to_onnf_abbrev (mf_truncation G 2)) ^ 2 / 2 := by
    rw [O.quadratic_form_invariant_under_O, ← norm_sq_eq_sq_norm, self_evaluation_formula h hG]
    norm_num
  have lo := sum_le_max_inner_product C (O.scaled_pair_of_spectral_projections c) s (O.to_onnf_abbrev (mf_truncation G 2))
  simp only [O.scaled_pair_action_equals_scalar_chain_submodule h hG, inner_smul_left_nnreal, norm_sq_eq_sq_norm, Finset.sum_const, nsmul_eq_mul] at lo
  rw [hP]
  nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg C.card) c.coe_nonneg)
    (sub_nonneg.2 (lo.trans ((le_abs_self _).trans (inner_le_norm_mul_norm_normed_cone_structure_3 _ _)))),
    sq_nonneg (p_adic_norm_formula (fibonacci_map_zmod_p p C (O.scaled_pair_of_spectral_projections c) s) - C.card * c * p_adic_norm_formula (O.to_onnf_abbrev (mf_truncation G 2)))]
theorem diameter_scaled_norm_inequality (c : ℝ≥0) : O.Z.scaled_norm_sq_fourier_mellin_transform_3 c ≤ (D.B even_embedding).scaled_norm_sq_fourier_mellin_transform_3 c := by
  have one : measurable_bdd_above_on_Ico p (1 : ℝ → ℝ≥0) := measurable_bdd_above_on_Ico.const 1
  have sp := O.Z.convolution_split_over_finset (single_independent zero_ne_one) (one.smul c) Finset.univ
    (O.scaled_pair_of_spectral_projections c) (fun v _ => (O.one_point_scaled_pair_decomposition h hG c v).1) OnePoint.infty
  have up := supremum_squared_upper_bound h hG c
  have e := lift_finset_sum_decomposition h hG O.T Finset.univ (fun v _ => pair_single_decomposition h hG c v) OnePoint.infty
  rw [← O.quadratic_form_invariant_under_O] at up
  rw [show O.to_onnf_abbrev (fibonacci_map_zmod_p p Finset.univ (scaled_grid_construction G c) OnePoint.infty) = _ from e,
    dense_module_embedding.sum_map_congruence _ (fun v _ => (O.one_point_scaled_pair_decomposition h hG c v).2), sp.1, norm_sq_expansion, sp.2] at up
  rw [quadratic_form_identity_scaled_grid_lattice]
  linarith [O.cardinality_scaled_lower_bound h hG c Finset.univ OnePoint.infty]
theorem measure_m_equals_opaque_constant : O.Z.m = inverse_measure_on_Ico p := by
  rw [← D.dense_system_measure_is_canonical (le_trans (by norm_num) h.prime_bound_3), ← D.commutator_identity_algebraic_group_decomposition even_embedding]
  refine O.Z.measure_determined_by_scaled_norm (D.B even_embedding) ?_ (O.diameter_scaled_norm_inequality h hG)
  have double_poly_map : (D.B even_embedding).m.real Set.univ = Real.log p := by
    rw [D.commutator_identity_algebraic_group_decomposition]
    exact D.measure_properties_quadratic_form_energy_orthogonality_3.2.2
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1
    ((O.ZF_measure_univ_equals_log_p h hG).trans double_poly_map.symm)
end valuation_lift_structure

end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
