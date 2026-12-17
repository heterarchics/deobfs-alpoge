module
public import Proofs.step_projection_volume
import Proofs.divisor_class_invariant
import Proofs.step_projection_bounds
import Proofs.step_function_convolution_2
import Proofs.step_function_integration

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
namespace matrix_step_filtration_foundations
variable {K : Type} [Field K] [Infinite K] {M : finite_strict_complete_distance.{0} K} {k : ℕ}

theorem step_invariant_under_embedding {k' : ℕ} (D : matrix_step_function_data_structure M k) (D' : matrix_step_function_data_structure M k') (e : Fin k ↪ Fin k') (q : Fin k → ℤ)
    (hg : ∀ v, ∃ c : K, D'.g (e v) 0 = c • D.g v 0) (hz : ∀ v, D'.z (e v) = (D.z v).translate_step (q v))
    (h0 : ∀ w ∉ Set.range e, D'.z w = 0) (a : ℝ) : D'.mk_step_function_data.step (a + (∑ v, q v : ℤ)) = D.mk_step_function_data.step a := by
  let R₁ : Fin k → ℕ := fun v => D.R v + 2 * (q v).natAbs
  let R₂ : Fin k' → ℕ := Function.extend e (fun v => ((R₁ v : ℤ) + q v).toNat) 0
  have h₁ : ∀ v, is_step_function_matrix_step_filtration_foundations (D.z v) (R₁ v) := fun v => (D.int v).mono (Nat.le_add_right _ _)
  have hR : ∀ v, (R₂ (e v) : ℤ) = R₁ v + q v := fun v => by
    simp only [R₂, R₁, e.injective.extend_apply]
    omega
  have hoff : ∀ w ∉ Set.range e, R₂ w = 0 := fun w hw =>
    Function.extend_apply' _ _ _ (by simpa using hw)
  have h₂ : ∀ w, is_step_function_matrix_step_filtration_foundations (D'.z w) (R₂ w) := fun w => by
    by_cases hw : w ∈ Set.range e
    · obtain ⟨v, rfl⟩ := hw
      refine hz v ▸ ((D.int v).translate_step (q v)).mono ?_
      have := hR v
      simp only [R₁] at this ⊢
      omega
    · exact h0 w hw ▸ hoff w hw ▸ is_step_function_matrix_step_filtration_foundations.zero_2
  have h_matrix_eq : ((step_data_invariance_submodule.update_rank_function D' R₂ h₂).total_rank_sum : ℤ) = (step_data_invariance_submodule.update_rank_function D R₁ h₁).total_rank_sum + ∑ v, q v := by
    change ((∑ w, R₂ w : ℕ) : ℤ) = ((∑ v, R₁ v : ℕ) : ℤ) + ∑ v, q v
    push_cast
    rw [← Finset.sum_add_distrib]
    exact (Fintype.sum_of_injective e e.injective _ _ (by simpa using hoff) fun v => (hR v).symm).symm
  rw [← step_data_invariance_submodule.step_of_lifted_diagram_eq_original D' R₂ h₂, ← step_data_invariance_submodule.step_of_lifted_diagram_eq_original D R₁ h₁]
  exact step_data_invariance_submodule.divisor_step_shift_invariance (step_data_invariance_submodule.divisor_class_invariant_under_embedding (D := step_data_invariance_submodule.update_rank_function D R₁ h₁)
    (D' := step_data_invariance_submodule.update_rank_function D' R₂ h₂) hg hz h0 hR hoff) h_matrix_eq a

theorem shift_under_embedding {k' : ℕ} (D : matrix_step_function_data_structure M k) (D' : matrix_step_function_data_structure M k') (e : Fin k ↪ Fin k') (q : Fin k → ℤ)
    (hg : ∀ v, ∃ c : K, D'.g (e v) 0 = c • D.g v 0) (hz : ∀ v, D'.z (e v) = (D.z v).translate_step (q v))
    (h0 : ∀ w ∉ Set.range e, D'.z w = 0) (p : K × K) (c : K) (hc : c ≠ 0) :
    D'.mk_step_function_data.support_pair (c • p) = (D.mk_step_function_data.support_pair p).translate_step (∑ v, q v : ℤ) := by
  refine step_function_structure_entropy_decomposition_determinant.ext (funext fun b => ?_)
  change (D'.mk_step_function_data.step b).support_pair (c • p) = (D.mk_step_function_data.step (b - (∑ v, q v : ℤ))).support_pair p
  rw [integral_element_structure.smul_eq_filtration_winding_number_lattice _ _ hc, ← step_invariant_under_embedding D D' e q hg hz h0, sub_add_cancel]

theorem step_monotone_in_z (D D' : matrix_step_function_data_structure M k) (hg : D.g = D'.g) (hz : ∀ v a, (D.z v).step a ≤ (D'.z v).step a) (a : ℝ) :
    D.mk_step_function_data.step a ≤ D'.mk_step_function_data.step a :=
  integral_element_structure.le_iff_forall_b_le.2 fun e => by
    simpa only [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_by_endomorphism_one] using step_data_invariance_submodule.bound_on_b_under_step_domination (f := 1) hg.symm
      (fun v b => by simpa only [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_by_endomorphism_one] using hz v b) a e

theorem step_transforms_under_GL2 (D D' : matrix_step_function_data_structure M k) (γ : GL (Fin 2) K) (hg : ∀ v, D'.g v = D.g v * γ) (hz : D'.z = D.z) (a : ℝ) :
    D'.mk_step_function_data.step a = (D.mk_step_function_data.step a).gamma_order_equiv γ := by
  have h : ∀ v, is_step_function_matrix_step_filtration_foundations (D'.z v) (D.R v) := fun v => hz ▸ D.int v
  rw [← step_data_invariance_submodule.step_of_lifted_diagram_eq_original D' D.R h a]
  exact step_data_invariance_submodule.divisor_gl_transform (D := D) (D' := step_data_invariance_submodule.update_rank_function D' D.R h) γ hg hz rfl (D.top_index a)

theorem transforms_under_matrix (D D' : matrix_step_function_data_structure M k) (γ : Matrix (Fin 2) (Fin 2) K) (hγ : γ.det ≠ 0)
    (hg : ∀ v, D'.g v = D.g v * γ) (hz : D'.z = D.z) (p : K × K) :
    D'.mk_step_function_data.support_pair p = D.mk_step_function_data.support_pair (γ 0 0 * p.1 + γ 0 1 * p.2, γ 1 0 * p.1 + γ 1 1 * p.2) := by
  refine step_function_structure_entropy_decomposition_determinant.ext (funext fun a => ?_)
  change (D'.mk_step_function_data.step a).support_pair p = (D.mk_step_function_data.step a).support_pair _
  rw [step_transforms_under_GL2 D D' (Matrix.nonsingInvUnit γ (isUnit_iff_ne_zero.2 hγ)) hg hz a, integral_element_structure.gl_action_on]
  rfl

theorem step_map_under_hom {N : finite_strict_complete_distance.{0} K} (φ : M.tomatroid_structure_entropy_decomposition_determinant_4.Hom N.tomatroid_structure_entropy_decomposition_determinant_4)
    (hφ : ∀ A : M.Sub Unit, finite_strict_complete_distance.is_pow_of_succ (M := N) (φ.app Unit A) = finite_strict_complete_distance.is_pow_of_succ A) (D : matrix_step_function_data_structure M k) (D' : matrix_step_function_data_structure N k)
    (hg : D'.g = D.g) (hz : ∀ v, D'.z v = finite_strict_complete_distance.lift_filter_from_submodule φ hφ (D.z v)) (a : ℝ) :
    D'.mk_step_function_data.step a = (D.mk_step_function_data.step a).hom φ := by
  obtain ⟨R, hR, hR'⟩ := step_data_invariance_submodule.common_divisibility_bound_exists D D'
  rw [← step_data_invariance_submodule.step_of_lifted_diagram_eq_original D' R hR' a, ← step_data_invariance_submodule.step_of_lifted_diagram_eq_original D R hR a]
  exact integral_element_structure.ext (funext fun e => step_data_invariance_submodule.divisor_class_hom_compatible (D := step_data_invariance_submodule.update_rank_function D R hR)
    (D' := step_data_invariance_submodule.update_rank_function D' R hR') (measurable_card_app_eq φ hφ) hg (fun v b => hz v ▸ rfl) rfl
    ((step_data_invariance_submodule.update_rank_function D R hR).top_index a) e)

theorem eval_map_under_hom {N : finite_strict_complete_distance.{0} K} (φ : M.tomatroid_structure_entropy_decomposition_determinant_4.Hom N.tomatroid_structure_entropy_decomposition_determinant_4)
    (hφ : ∀ A : M.Sub Unit, finite_strict_complete_distance.is_pow_of_succ (M := N) (φ.app Unit A) = finite_strict_complete_distance.is_pow_of_succ A) (D : matrix_step_function_data_structure M k) (D' : matrix_step_function_data_structure N k)
    (hg : D'.g = D.g) (hz : ∀ v, D'.z v = finite_strict_complete_distance.lift_filter_from_submodule φ hφ (D.z v)) (p : K × K) :
    D'.mk_step_function_data.support_pair p = finite_strict_complete_distance.lift_filter_from_submodule φ hφ (D.mk_step_function_data.support_pair p) := by
  refine step_function_structure_entropy_decomposition_determinant.ext (funext fun a => ?_)
  change (D'.mk_step_function_data.step a).support_pair p = φ.app Unit ((D.mk_step_function_data.step a).support_pair p)
  rw [step_map_under_hom φ hφ D D' hg hz a, integral_element_structure.hom_app_unit _ φ hφ]

theorem eval_norm_inequality {N : finite_strict_complete_distance.{0} K} (d : finite_strict_complete_distance.chain_transfer_class M N) (D : matrix_step_function_data_structure M k) (D' : matrix_step_function_data_structure N k) (hg : D'.g = D.g)
    (hz : ∀ v, D'.z v = d.to_module_map (D.z v)) (p p' : K × K) (hp : p ≠ 0) (hp' : p' ≠ 0) :
    norm_from_origin (D.mk_step_function_data.support_pair p) ≤ norm_from_origin (D'.mk_step_function_data.support_pair p') := by
  obtain ⟨R, hR, hR'⟩ := step_data_invariance_submodule.common_divisibility_bound_exists D D'
  set E := step_data_invariance_submodule.update_rank_function D R hR
  set E' := step_data_invariance_submodule.update_rank_function D' R hR'
  have hE := E.sum_bound_quadratic_identity hp
  have h_k_exists_2 := E'.sum_bound_quadratic_identity hp'
  rw [step_data_invariance_submodule.evaluation_of_lifted_diagram_eq_original] at hE h_k_exists_2
  have hm : ∑ v, (E'.z v).step_mean = ∑ v, (E.z v).step_mean :=
    Finset.sum_congr rfl fun v _ => (congrArg step_function_structure_entropy_decomposition_determinant.step_mean (hz v)).trans (d.determinant_preserves_second_component _)
  rw [show E'.total_rank_sum = E.total_rank_sum from rfl, hm, d.top_val] at h_k_exists_2
  have hs := Finset.sum_le_sum (s := Finset.range (2 * E.total_rank_sum)) fun e _ =>
    (d.length_preserved_by_graded _ _).symm.trans_le (finite_strict_complete_distance.rank_monotone_in_naturals (monotone_map_preserves_bound d E E' hg rfl hz (e + 1)))
  nlinarith [norm_nonneg_normed_cone_structure_3 (D.mk_step_function_data.support_pair p), norm_nonneg_normed_cone_structure_3 (D'.mk_step_function_data.support_pair p')]

theorem step_bound_matrix_step_filtration_foundations (D : matrix_step_function_data_structure M k) (f : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra) (hf : ∀ v a, ((D.z v).step a).sub_map_by_endomorphism f ≤ (D.z v).step a) :
    (∀ e, (D.step_infimum_submodule e).sub_map_by_endomorphism f ≤ D.step_infimum_submodule e) ∧ (∀ e e', (D.full_convolution_bound e e').sub_map_by_endomorphism f ≤ D.full_convolution_bound e e') ∧
      ∀ p ≠ 0, ∀ a, ((D.mk_step_function_data.support_pair p).step a).sub_map_by_endomorphism f ≤ (D.mk_step_function_data.support_pair p).step a := by
  have h₂ : ∀ e e', (D.full_convolution_bound e e').sub_map_by_endomorphism f ≤ D.full_convolution_bound e e' := fun e e' => step_data_invariance_submodule.divisor_pair_valuation_le rfl rfl hf e e'
  refine ⟨fun e => step_data_invariance_submodule.divisor_class_monotone_in_submodule rfl rfl hf e, h₂, fun p _ a => ?_⟩
  rw [matrix_step_function_data_structure.step_of_eval_map_decomposition]
  exact step_data_invariance_submodule.basis_valuation_le_pointwise (𝔟 := D.make_bound_element (D.top_index a)) (approx_extension := D.make_bound_element (D.top_index a)) (h₂ _) p

theorem preserved_under_equiv_matrix_step_filtration_foundations (n n' : M.F) (hn : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair n n') (D : matrix_step_function_data_structure M k) (hk : ∀ v, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate n n' (D.z v))
    (p : K × K) (hp : p ≠ 0) : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate n n' (D.mk_step_function_data.support_pair p) := fun a => by
  have hw := (D.unit_step_membership (𝒰 := {S | step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level n n' S}) (fun v b => .gen (hk v b)) (D.top_index a) (D.top_index a)).1
  have h := finite_strict_complete_distance.le_from_cover hn (fun U hU => hU) (hw.map (row_vector_from_pair p _))
  rwa [finite_strict_complete_distance.coe_unit_id, finite_strict_complete_distance.coe_unit_id, ← D.div_pow_map_eq_map _ hp, ← matrix_step_function_data_structure.step_of_eval_map_decomposition] at h

theorem eval_adds_linear_combination (c : pair_with_step_bound M) (D D' : matrix_step_function_data_structure M k) (hg : D'.g = D.g)
    (hk : ∀ v, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate c.z c.z' (D.z v)) (a : Fin k → ℕ) (hz : ∀ v, D'.z v = D.z v ⊞₂ (a v : ℝ≥0) • c.z)
    (p : K × K) (hp : p ≠ 0) : D'.mk_step_function_data.support_pair p = D.mk_step_function_data.support_pair p ⊞₂ ((∑ v, a v : ℕ) : ℝ≥0) • c.z := by
  obtain ⟨π, -, main_inequality_decay, total, g_S_bound, steps, -, transitive_via⟩ := c.idempotent_step_decomposition
  refine (step_function_structure_entropy_decomposition_determinant.convolution_eq_of_step_bound (fun α β => step_data_invariance_submodule.step_shift_comparison (n := ∑ v, a v) main_inequality_decay total steps
    (fun m α => ?_) α β) ?_).symm
  ·
    let hensel_lift_main : matrix_step_function_data_structure M k := ⟨D.g, D.det, D.reduced_matrix_construction, fun v => (D.z v).translate_step (a v * m : ℤ),
      fun v => D.R v + (a v * m : ℤ).natAbs, fun v => (D.int v).translate_step _⟩
    have hs := step_invariant_under_embedding D hensel_lift_main (Function.Embedding.refl _) (fun v => (a v * m : ℤ))
      (fun v => ⟨1, (one_smul K _).symm⟩) (fun v => rfl) (fun w hw => absurd ⟨w, rfl⟩ hw) α
    have hb : α + ((∑ v, a v : ℕ) : ℝ) * m = α + ((∑ v, (a v * m : ℤ) : ℤ) : ℝ) := by
      push_cast [Finset.sum_mul]
      rfl
    change ((D.mk_step_function_data.step α).support_pair p).sub_map_by_endomorphism (π m) ≤ (D'.mk_step_function_data.step (α + ((∑ v, a v : ℕ) : ℝ) * m)).support_pair p
    rw [hb, ← hs]
    exact step_data_invariance_submodule.basis_valuation_le_pointwise (fun e => step_data_invariance_submodule.bound_on_b_under_step_domination (D := hensel_lift_main) hg (fun v b => by
      rw [hz v]; exact step_data_invariance_submodule.shifted_step_projection_bound_step_data_invariance_submodule_3 g_S_bound (fun b m => (transitive_via _).1 (hk v b) m) (a v) m b) _ e) p
  · rw [matrix_step_function_data_structure.equals_sum _ hp, matrix_step_function_data_structure.equals_sum _ hp]
    simp only [hz, step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous, Finset.sum_add_distrib]
    push_cast [Finset.sum_mul]
    rfl

end matrix_step_filtration_foundations
end entropy_decomposition_determinant
