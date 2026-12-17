module

public import Proofs.stepped_point_degree_decomposition
import Proofs.invariant_bilinear_form
import Proofs.step_projection_bounds
import Proofs.step_function_infimum
import Proofs.step_function_copair_integral

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
namespace matrix_step_filtration_foundations
variable {K : Type} [Field K] [Infinite K] {M : finite_strict_complete_distance.{0} K} {k : ℕ}

theorem step_shift_under_embedding {k' : ℕ} (D : matrix_step_function_data_structure M k) (D' : matrix_step_function_data_structure M k') (e : Fin k ↪ Fin k') (q : Fin k → ℤ)
    (hg : ∀ v, ∃ c : K, D'.g (e v) 0 = c • D.g v 0) (hz : ∀ v, D'.z (e v) = (D.z v).bounded_shift (q v))
    (h0 : ∀ w ∉ Set.range e, D'.z w = 0) (a : ℝ) : D'.mk_step_function_data.step (a + (∑ v, q v : ℤ)) = D.mk_step_function_data.step a := by
  let R : Fin k → ℕ := fun v => D.R v + 2 * (q v).natAbs
  let R' : Fin k' → ℕ := Function.extend e (fun v => (R v + q v).toNat) 0
  have hR : ∀ v, (R' (e v) : ℤ) = R v + q v := fun v => by
    simp only [R', R, e.injective.extend_apply]
    omega
  have r_nonneg : ∀ w ∉ Set.range e, R' w = 0 := fun w hw => Function.extend_apply' _ _ _ hw
  have int : ∀ v, is_step_function_matrix_step_filtration_foundations (D.z v) (R v) := fun v => (D.int v).mono le_self_add
  have pair_snd_has_int_bound : ∀ w, is_step_function_matrix_step_filtration_foundations (D'.z w) (R' w) := fun w => by
    by_cases hw : w ∈ Set.range e
    · obtain ⟨v, rfl⟩ := hw
      have := hR v
      rw [hz]
      exact ((D.int v).bounded_shift (q v)).mono (by simp only [R] at this; omega)
    · rw [h0 w hw, r_nonneg w hw]
      exact is_step_function_matrix_step_filtration_foundations.zero_2
  have sum : ((∑ w, R' w : ℕ) : ℤ) = (∑ v, R v : ℕ) + ∑ v, q v := by
    rw [← Fintype.sum_of_injective e e.injective (fun v => R' (e v)) R' r_nonneg fun _ => rfl]
    simp only [Nat.cast_sum, hR, Finset.sum_add_distrib]
  rw [← step_data_invariance_submodule.step_a_invariant_under_R_update D R int, ← step_data_invariance_submodule.step_a_invariant_under_R_update D' R' pair_snd_has_int_bound]
  exact step_data_invariance_submodule.step_function_shift_invariance_step_data_invariance_submodule (step_data_invariance_submodule.invariant_invariance_under_embedding (D := step_data_invariance_submodule.update_R_field D R int) (D' := step_data_invariance_submodule.update_R_field D' R' pair_snd_has_int_bound) hg hz h0 hR r_nonneg) sum a
theorem scaling_under_embedding_shift {k' : ℕ} (D : matrix_step_function_data_structure M k) (D' : matrix_step_function_data_structure M k') (e : Fin k ↪ Fin k') (q : Fin k → ℤ)
    (hg : ∀ v, ∃ c : K, D'.g (e v) 0 = c • D.g v 0) (hz : ∀ v, D'.z (e v) = (D.z v).bounded_shift (q v))
    (h0 : ∀ w ∉ Set.range e, D'.z w = 0) (p : K × K) (c : K) (hc : c ≠ 0) :
    D'.mk_step_function_data.support_pair (c • p) = (D.mk_step_function_data.support_pair p).bounded_shift (∑ v, q v : ℤ) := by
  refine step_function_structure_entropy_decomposition_determinant.ext (funext fun a => ?_)
  change (D'.mk_step_function_data.step a).support_pair (c • p) = (D.mk_step_function_data.step (a - (∑ v, q v : ℤ))).support_pair p
  rw [integral_element_structure.scalar_multiplication_commutes_with_evaluation _ p hc, ← matrix_step_filtration_foundations.step_shift_under_embedding D D' e q hg hz h0, sub_add_cancel]
theorem step_monotonicity_from_z_ordering (D D' : matrix_step_function_data_structure M k) (hg : D.g = D'.g) (hz : ∀ v a, (D.z v).step a ≤ (D'.z v).step a) (a : ℝ) :
    D.mk_step_function_data.step a ≤ D'.mk_step_function_data.step a := fun e => by
  simpa only [matroid_structure_entropy_decomposition_determinant_2.Sub.map_algEndo_one] using
    step_data_invariance_submodule.bound_on_b_under_step_domination (f := 1) hg.symm (fun v b => (matroid_structure_entropy_decomposition_determinant_2.Sub.map_algEndo_one _).trans_le (hz v b)) a e
theorem step_transform_by_gl_action (D D' : matrix_step_function_data_structure M k) (γ : GL (Fin 2) K) (hg : ∀ v, D'.g v = D.g v * γ) (hz : D'.z = D.z) (a : ℝ) :
    D'.mk_step_function_data.step a = (D.mk_step_function_data.step a).F_gl_action_compat γ := by
  have int : ∀ v, is_step_function_matrix_step_filtration_foundations (D'.z v) (D.R v) := fun v => hz ▸ D.int v
  rw [← step_data_invariance_submodule.step_a_invariant_under_R_update D' D.R int]
  exact step_data_invariance_submodule.transform_under_GL (D' := step_data_invariance_submodule.update_R_field D' D.R int) γ hg hz rfl _
theorem step_transform_by_invertible_matrix (D D' : matrix_step_function_data_structure M k) (γ : Matrix (Fin 2) (Fin 2) K) (hγ : γ.det ≠ 0)
    (hg : ∀ v, D'.g v = D.g v * γ) (hz : D'.z = D.z) (p : K × K) :
    D'.mk_step_function_data.support_pair p = D.mk_step_function_data.support_pair (γ 0 0 * p.1 + γ 0 1 * p.2, γ 1 0 * p.1 + γ 1 1 * p.2) :=
  step_function_structure_entropy_decomposition_determinant.ext (funext fun a => (congrArg (integral_element_structure.support_pair · p)
    (step_transform_by_gl_action D D' (Matrix.GeneralLinearGroup.mkOfDetNeZero γ hγ) hg hz a)).trans (integral_element_structure.gl_action_on_point _ _ p))
theorem step_map_commutes {N : finite_strict_complete_distance.{0} K} (φ : M.tomatroid_structure_entropy_decomposition_determinant_2.Hom N.tomatroid_structure_entropy_decomposition_determinant_2)
    (hφ : ∀ A : M.Sub Unit, finite_strict_complete_distance.log_cubed_bound (M := N) (φ.app Unit A) = finite_strict_complete_distance.log_cubed_bound A) (D : matrix_step_function_data_structure M k) (D' : matrix_step_function_data_structure N k)
    (hg : D'.g = D.g) (hz : ∀ v, D'.z v = finite_strict_complete_distance.cone_maps_to_cone φ hφ (D.z v)) (a : ℝ) :
    D'.mk_step_function_data.step a = (D.mk_step_function_data.step a).hom φ := by
  obtain ⟨R, h, h'⟩ := step_data_invariance_submodule.common_R_exists D D'
  rw [← step_data_invariance_submodule.step_a_invariant_under_R_update D R h, ← step_data_invariance_submodule.step_a_invariant_under_R_update D' R h']
  exact integral_element_structure.ext (funext (step_data_invariance_submodule.equivariance_under_homomorphism (fun ι _ => measurable_card_app_eq φ hφ ι) (D := step_data_invariance_submodule.update_R_field D R h) (D' := step_data_invariance_submodule.update_R_field D' R h') hg
    (fun v b => congrArg (step_function_structure_entropy_decomposition_determinant.step · b) (hz v)) rfl _))
theorem eval_map_commutes_matrix_step_filtration_foundations {N : finite_strict_complete_distance.{0} K} (φ : M.tomatroid_structure_entropy_decomposition_determinant_2.Hom N.tomatroid_structure_entropy_decomposition_determinant_2)
    (hφ : ∀ A : M.Sub Unit, finite_strict_complete_distance.log_cubed_bound (M := N) (φ.app Unit A) = finite_strict_complete_distance.log_cubed_bound A) (D : matrix_step_function_data_structure M k) (D' : matrix_step_function_data_structure N k)
    (hg : D'.g = D.g) (hz : ∀ v, D'.z v = finite_strict_complete_distance.cone_maps_to_cone φ hφ (D.z v)) (p : K × K) :
    D'.mk_step_function_data.support_pair p = finite_strict_complete_distance.cone_maps_to_cone φ hφ (D.mk_step_function_data.support_pair p) :=
  step_function_structure_entropy_decomposition_determinant.ext (funext fun a => (congrArg (integral_element_structure.support_pair · p) (step_map_commutes φ hφ D D' hg hz a)).trans (integral_element_structure.hom_map_point _ φ hφ p))
theorem height_bound_under_morphism_matrix_step_filtration_foundations {N : finite_strict_complete_distance.{0} K} (d : finite_strict_complete_distance.submodule_morphism M N) (D : matrix_step_function_data_structure M k) (D' : matrix_step_function_data_structure N k) (hg : D'.g = D.g)
    (hz : ∀ v, D'.z v = d.to_module_map (D.z v)) (p p' : K × K) (hp : p ≠ 0) (hp' : p' ≠ 0) :
    norm_from_origin (D.mk_step_function_data.support_pair p) ≤ norm_from_origin (D'.mk_step_function_data.support_pair p') := by
  obtain ⟨R, h, h'⟩ := step_data_invariance_submodule.common_R_exists D D'
  rw [← step_data_invariance_submodule.invariant_under_R_update D R h, ← step_data_invariance_submodule.invariant_under_R_update D' R h']
  set D₁ := step_data_invariance_submodule.update_R_field D R h
  set D₁' := step_data_invariance_submodule.update_R_field D' R h'
  have range : D₁'.total_rank_sum = D₁.total_rank_sum := rfl
  have local_existence_main : ∑ v, (D₁'.z v).step_mean = ∑ v, (D₁.z v).step_mean :=
    Finset.sum_congr rfl fun v _ => (congrArg step_function_structure_entropy_decomposition_determinant.step_mean (hz v)).trans (d.field_preserved_under_projection_spectral_projection_determinant_3 _)
  have def_nu_bounds := Finset.sum_le_sum fun e (_ : e ∈ Finset.range (2 * D₁.total_rank_sum)) =>
    (d.length_preserved_by_graded _ _).ge.trans (finite_strict_complete_distance.rank_mono_x (degree_inequality_under_embedding d D₁ D₁' hg rfl hz (e + 1)))
  rw [D₁.quadratic_sum_formula hp, ← range, D₁'.quadratic_sum_formula hp', local_existence_main, d.top_val] at def_nu_bounds
  exact (sq_le_sq₀ (norm_nonneg_normed_cone_structure_2 _) (norm_nonneg_normed_cone_structure_2 _)).1 (by linarith)
theorem step_preserves_subspace_bound (D : matrix_step_function_data_structure M k) (f : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra) (hf : ∀ v a, ((D.z v).step a).map_algEndo f ≤ (D.z v).step a) :
    (∀ e, (D.step_infimum_submodule e).map_algEndo f ≤ D.step_infimum_submodule e) ∧ (∀ e e', (D.bounded_submodule_family e e').map_algEndo f ≤ D.bounded_submodule_family e e') ∧
      ∀ p ≠ 0, ∀ a, ((D.mk_step_function_data.support_pair p).step a).map_algEndo f ≤ (D.mk_step_function_data.support_pair p).step a :=
  ⟨step_data_invariance_submodule.invariant_monotonicity_under_domination rfl rfl hf, step_data_invariance_submodule.bound_on_under_step_domination rfl rfl hf, fun p _ a => step_data_invariance_submodule.basis_comparison_preserves_ordering (step_data_invariance_submodule.bound_on_b_under_step_domination rfl hf a) p⟩
theorem relation_preserved_under_eval (n n' : M.F) (hn : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair n n') (D : matrix_step_function_data_structure M k) (hk : ∀ v, step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels n n' (D.z v))
    (p : K × K) (hp : p ≠ 0) : step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels n n' (D.mk_step_function_data.support_pair p) := fun a => by
  have word : matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive {U | step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level n n' U} Unit ((D.mk_step_function_data.support_pair p).step a) := by
    rw [D.step_commutes_with_scaling_step_submodule_rank_defects, D.bound_element_eval_nonzero_point _ hp]
    exact (D.unit_set_membership_of_bounds (fun v b => .gen (hk v b)) _ _).1.map _
  simpa only [finite_strict_complete_distance.lift_unit_trivial] using finite_strict_complete_distance.filter_convergence_preservation hn (fun _ hU => hU) word
theorem eval_adds_shift (c : pair_with_step_bound M) (D D' : matrix_step_function_data_structure M k) (hg : D'.g = D.g)
    (hk : ∀ v, step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels c.z c.z' (D.z v)) (a : Fin k → ℕ) (hz : ∀ v, D'.z v = D.z v ⊞₂ (a v : ℝ≥0) • c.z)
    (p : K × K) (hp : p ≠ 0) : D'.mk_step_function_data.support_pair p = D.mk_step_function_data.support_pair p ⊞₂ ((∑ v, a v : ℕ) : ℝ≥0) • c.z := by
  obtain ⟨π, -, greedy_orthogonal_outside, total, mapped_sub, steps, -, step_bound_transfer⟩ := c.idempotent_decomposition_from_equivalence
  refine (step_function_structure_entropy_decomposition_determinant.binary_op_characterization (step_data_invariance_submodule.step_intersection_bound greedy_orthogonal_outside total steps fun m b => ?_) (le_of_eq ?_)).symm
  ·
    let hensel_lift_main : matrix_step_function_data_structure M k :=
      { D with z := fun v => (D.z v).bounded_shift (a v * m : ℤ), R := _, int := fun v => (D.int v).bounded_shift _ }
    have shift := step_shift_under_embedding D hensel_lift_main (.refl _) (fun v => a v * m) (fun v => ⟨1, (one_smul _ _).symm⟩) (fun _ => rfl)
      (fun w hw => (hw ⟨w, rfl⟩).elim) b
    rw [← Finset.sum_mul, ← Nat.cast_sum, Int.cast_mul, Int.cast_natCast] at shift
    change ((D.mk_step_function_data.step b).support_pair p).map_algEndo (π m) ≤ _
    rw [← shift]
    refine step_data_invariance_submodule.basis_comparison_preserves_ordering (step_data_invariance_submodule.bound_on_b_under_step_domination (D := hensel_lift_main) hg (fun v b' => ?_) _) p
    rw [hz]
    exact step_data_invariance_submodule.shifted_step_projection_bound_step_data_invariance_submodule_2 mapped_sub (fun b'' => (step_bound_transfer _).1 (hk v b'')) (a v) m b'
  · simp only [D.euclidean_sequence_length_sum hp, D'.euclidean_sequence_length_sum hp, hz, step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, step_function_structure_entropy_decomposition_determinant.mass_smul, Finset.sum_add_distrib,
      ← Finset.sum_mul, NNReal.coe_natCast, NNReal.coe_sum, Nat.cast_sum]
end matrix_step_filtration_foundations
end entropy_decomposition_determinant
