module

public import Proofs.annihilator_idempotent
public import Proofs.cone_isometry_preservation
import Proofs.step_function_convolution_3

@[expose] public section

open MeasureTheory
open scoped NNReal
noncomputable section
namespace entropy_decomposition_determinant.submodule_rank_support
universe u
open matroid_structure_entropy_decomposition_determinant_4 matroid_structure_entropy_decomposition_determinant_4.Sub finite_strict_complete_distance normed_smul_metric_space

variable {R : Type} [CommRing R] {M : finite_strict_complete_distance.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem pairing_smul_coe (x y : M.F) :
    step_function_structure_entropy_decomposition_determinant.joint_step_measure (rank_of_pow_sub_def ι x) (rank_of_pow_sub_def ι y) = (Fintype.card ι : ℝ≥0) • step_function_structure_entropy_decomposition_determinant.joint_step_measure x y := by
  refine step_function_structure_entropy_decomposition_determinant.joint_measure_uniqueness _ _ fun a b => ?_
  rw [sub_module_step_eq_pow_step, sub_module_step_eq_pow_step, ← pow_inf_distrib, val_unfold, sub_measure_pow_scaling, ← val_unfold, ← step_function_structure_entropy_decomposition_determinant.joint_cdf_quadrant_formula]
  simp

theorem norm_smul_coe (x : M.F) : (rank_of_pow_sub_def ι x).measure_m_equals_opaque_constant = (Fintype.card ι : ℝ≥0) • x.measure_m_equals_opaque_constant := by
  simp only [step_function_structure_entropy_decomposition_determinant.measure_m_equals_opaque_constant, pairing_smul_coe]
  exact Measure.map_smul _ measurable_fst.aemeasurable

private theorem smul_coe_2 (x : M.F) : (rank_of_pow_sub_def ι x).step_mean = Fintype.card ι * x.step_mean := by
  simp only [step_function_structure_entropy_decomposition_determinant.step_mean, norm_smul_coe, integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul,
    NNReal.coe_natCast]

theorem coe_add_commutes (x y : M.F) : rank_of_pow_sub_def ι (x ⊞₂ y) = rank_of_pow_sub_def ι x ⊞₂ rank_of_pow_sub_def ι y := by
  refine (step_function_structure_entropy_decomposition_determinant.convolution_eq_of_step_bound (fun a b => ?_) ?_).symm
  · rw [sub_module_step_eq_pow_step, sub_module_step_eq_pow_step, sub_module_step_eq_pow_step, ← pow_inf_distrib]
    exact sub_pow_mono (step_function_structure_entropy_decomposition_determinant.step_inf_le_join_step x y a b)
  · rw [smul_coe_2, smul_coe_2, smul_coe_2, step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, mul_add]

theorem coe_zero_submodule_rank_support : rank_of_pow_sub_def ι (0 : M.F) = 0 := by
  refine step_function_structure_entropy_decomposition_determinant.step_eq_on_dense_implies_eq dense_univ fun a _ => ?_
  rw [sub_module_step_eq_pow_step, step_function_structure_entropy_decomposition_determinant.zero_step_in_distinguished_subset, step_function_structure_entropy_decomposition_determinant.zero_step_in_distinguished_subset]
  split_ifs <;> simp

theorem coe_preserves_le {x x' : M.F} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair x x') : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (rank_of_pow_sub_def ι x) (rank_of_pow_sub_def ι x') := by
  unfold step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair at *
  rw [← coe_add_commutes, h, coe_zero_submodule_rank_support]

theorem coe_unit_id (x : M.F) : rank_of_pow_sub_def Unit x = x :=
  step_function_structure_entropy_decomposition_determinant.step_eq_on_dense_implies_eq dense_univ fun a _ => by rw [sub_module_step_eq_pow_step, sub_pow_unit_eq_id]

theorem le_characterization_by_edges {x x' : M.F} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair x x') : ∃ E : Set M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra,
    ∀ (ι : Type) [Fintype ι] (S : M.Sub ι),
      step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level (rank_of_pow_sub_def ι x) (rank_of_pow_sub_def ι x') S ↔ ∀ e ∈ E, S.sub_map_by_endomorphism e ≤ S := by
  refine ⟨{e | ∃ a, x.measure_m_equals_opaque_constant {a} = 0 ∧ e * e = e ∧ sub_map_by_endomorphism e ⊤ = x.step a ∧
    sub_map_by_endomorphism (1 - e) ⊤ = x'.step (-a)}, fun ι _ S => ?_⟩
  rw [(coe_preserves_le h).equality_characterization]
  simp only [norm_smul_coe, sub_module_step_eq_pow_step]
  constructor
  · rintro hS e ⟨a, ha, he, h1, h2⟩
    rw [idempotent_decomposition_of_submodule he, annihilator_top_pow_relation, annihilator_top_pow_relation (1 - e), h1, h2]
    exact hS a (by simp [ha])
  · intro hS a ha
    by_cases h0 : x.measure_m_equals_opaque_constant {a} = 0
    · obtain ⟨e, he, h1, h2⟩ := compl_pair_gives_idempotent (h.is_compl h0)
      have := (idempotent_decomposition_of_submodule he S).1 (hS e ⟨a, h0, he, h1, h2⟩)
      rwa [annihilator_top_pow_relation, annihilator_top_pow_relation (1 - e), h1, h2] at this
    · have : IsEmpty ι := by simpa [h0, Fintype.card_eq_zero_iff] using ha
      refine Sub.ext fun y => ?_
      rw [show y = 0 from funext isEmptyElim]
      exact iff_of_true (zero_mem _) (zero_mem _)

theorem le_map_forward {x x' : M.F} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair x x') (t : Matrix κ ι R) {S : M.Sub ι}
    (hS : step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level (rank_of_pow_sub_def ι x) (rank_of_pow_sub_def ι x') S) :
    step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level (rank_of_pow_sub_def κ x) (rank_of_pow_sub_def κ x') (S.map t) := by
  obtain ⟨E, hE⟩ := le_characterization_by_edges h
  refine (hE κ _).2 fun e he => ?_
  rw [sub_map_commutativity]
  exact sub_map_mono t ((hE ι S).1 hS e he)

theorem le_map_backward {x x' : M.F} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair x x') (t : Matrix κ ι R) {S : M.Sub κ}
    (hS : step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level (rank_of_pow_sub_def κ x) (rank_of_pow_sub_def κ x') S) :
    step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level (rank_of_pow_sub_def ι x) (rank_of_pow_sub_def ι x') (S.preimage_2 t) := by
  obtain ⟨E, hE⟩ := le_characterization_by_edges h
  refine (hE ι _).2 fun e he => ?_
  have hS' := (hE κ S).1 hS e he
  rw [le_iff_forall_b_le]
  intro y hy
  obtain ⟨z, hz, rfl⟩ := mem_map_algEndo.1 hy
  rw [mem_preimage_iff_x] at hz ⊢
  have hc : multiplicative_action_instance _ t (fun i => e.1 (z i)) = fun k => e.1 (multiplicative_action_instance _ t z k) := by
    funext k
    simp [mulVec_apply_x, map_sum, map_smul]
  rw [hc]
  exact le_iff_forall_b_le.1 hS' (mem_map_algEndo.2 ⟨_, hz, rfl⟩)

theorem le_from_cover {x x' : M.F} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair x x') {𝒰 : Set (M.Sub Unit)}
    (h𝒰 : ∀ U ∈ 𝒰, step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level x x' U)
    {S : M.Sub ι} (hS : sub_module_closure_inductive 𝒰 ι S) : step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level (rank_of_pow_sub_def ι x) (rank_of_pow_sub_def ι x') S := by
  induction hS with
  | @gen U hU => rw [coe_unit_id, coe_unit_id]; exact h𝒰 U hU
  | bot ι => exact (coe_preserves_le h).sublattice_structure.1
  | inf _ _ ha hb => exact (coe_preserves_le h).sublattice_structure.2.2.2.1 ha hb
  | sup _ _ ha hb => exact (coe_preserves_le h).sublattice_structure.2.2.1 ha hb
  | map t _ ha => exact le_map_forward h t ha
  | comap t _ hb => exact le_map_backward h t hb

end entropy_decomposition_determinant.submodule_rank_support
