module
public import Proofs.matrix_map_submodule_elimination
import Proofs.permutation_matrix_submodule_eval
import Proofs.scaled_measure_triangle_rel

@[expose] public section

open scoped ENNReal

noncomputable section

namespace entropy_decomposition_determinant.translated_relation_scaled_measure
open valued_lattice ring_like_structure_on_relation scaled_increment_density

variable {A : matroid_structure_entropy_decomposition_determinant_3} {ι : Type} [Fintype ι] (ℓ : Nat.Primes) {U U' : A.M.Sub ι} {φ : ℝ}

abbrev rel_translated_distance (φ : ℝ) (U U' : A.M.Sub ι) : ℝ :=
  ((A.pl ℓ).T.rel (A.conjugate_tau ℓ U) ((A.pl ℓ).T.holds_for_small_eta φ (A.conjugate_tau ℓ U'))).toReal

variable {ℓ} in
private theorem rel_finite_under_transform (hφ : 0 ≤ φ) :
    (A.pl ℓ).T.rel (A.conjugate_tau ℓ U) ((A.pl ℓ).T.holds_for_small_eta φ (A.conjugate_tau ℓ U')) ≠ ∞ :=
  scaled_rel_finite (A.approx_dual_basis ℓ U).1.2.1 hφ _

private theorem rel_join_finite (d : entropy_structure A) (h : A.sub_module_closure_inductive U) (h' : A.sub_module_closure_inductive U') :
    (A.pl ℓ).T.rel (A.conjugate_tau ℓ (U ⊔ U')) (A.conjugate_tau ℓ U ⊔ A.conjugate_tau ℓ U') ≠ ∞ := by
  classical
  rw [← matroid_structure_entropy_decomposition_determinant_3.join_meet_identity]
  exact matroid_structure_entropy_decomposition_determinant_3.bilinear_pairing_finite ℓ (d.summable _ _ (matroid_structure_entropy_decomposition_determinant_3.good_closed_under_sum_type h h'))

theorem prime_log_weighted_summable (d : entropy_structure A) (h : A.sub_module_closure_inductive U) (h' : A.sub_module_closure_inductive U') :
    Summable fun ℓ : Nat.Primes => Real.log ℓ * A.prime_join_defect ℓ U U' := by
  classical
  simp only [matroid_structure_entropy_decomposition_determinant_3.eq_identity_cols]
  exact matroid_structure_entropy_decomposition_determinant_3.summable_log_primes_times (d.summable _ _ (matroid_structure_entropy_decomposition_determinant_3.good_closed_under_sum_type h h'))

theorem bounded_by_phi_rel (hφ : 0 ≤ φ) (U U' : A.M.Sub ι) : rel_translated_distance ℓ φ U U' ≤ φ * rel U U' := by
  have nn : ∀ V : A.M.Sub ι, 0 ≤ φ * finite_strict_complete_distance.theta_log_map V := fun V => mul_nonneg hφ (valued_complete_lattice.val_nonneg_orthogonal_pair_lattice_steps_3 V)
  have e := congrArg ENNReal.toReal
    (rel_split_le ((A.conjugate_tau ℓ).mono (inf_le_left (a := U) (b := U'))) φ)
  simp only [rel_invariance_under_scaling_scaled_increment_density_3 (A.approx_dual_basis ℓ _).1 hφ, rel_scaling_formula (A.approx_dual_basis ℓ _).1 hφ,
    (A.approx_dual_basis ℓ _).2, ENNReal.toReal_ofReal (nn _),
    ENNReal.toReal_add (rel_finite_under_transform (U' := U ⊓ U') hφ) ENNReal.ofReal_ne_top] at e
  have le : rel_translated_distance ℓ φ U U' ≤ rel_translated_distance ℓ φ U (U ⊓ U') := ENNReal.toReal_mono (rel_finite_under_transform hφ)
    ((A.pl ℓ).T.rel_antitone_right_submodule_relation_properties _ (sup_le_sup_right ((A.conjugate_tau ℓ).mono inf_le_right) _))
  show _ ≤ φ * (finite_strict_complete_distance.theta_log_map U - finite_strict_complete_distance.theta_log_map (U ⊓ U'))
  linarith

theorem triangle_inequality_translated_relation_scaled_measure (hφ : 0 ≤ φ) (U U' u_sub : A.M.Sub ι) :
    rel_translated_distance ℓ φ U u_sub ≤ rel_translated_distance ℓ φ U U' + rel_translated_distance ℓ φ U' u_sub :=
  ENNReal.toReal_le_add (rel_triangle_inequality_translated_relation_scaled_measure_3 φ _ _ _) (rel_finite_under_transform hφ) (rel_finite_under_transform hφ)

private theorem ennreal_sum_to_real {a b c e : ℝ≥0∞} (h : a ≤ b + c + e) (hb : b ≠ ∞) (hc : c ≠ ∞)
    (he : e ≠ ∞) : a.toReal ≤ b.toReal + c.toReal + e.toReal :=
  (ENNReal.toReal_le_add h (ENNReal.add_ne_top.2 ⟨hb, hc⟩) he).trans_eq
    (by rw [ENNReal.toReal_add hb hc])

theorem sup_bound_translated_relation_scaled_measure (d : entropy_structure A) (hφ : 0 ≤ φ) (h : A.sub_module_closure_inductive U) (h' : A.sub_module_closure_inductive U') (V : A.M.Sub ι) :
    rel_translated_distance ℓ φ (U ⊔ U') V ≤ rel_translated_distance ℓ φ U V + rel_translated_distance ℓ φ U' V + A.prime_join_defect ℓ U U' :=
  ennreal_sum_to_real (rel_subadditivity_bound _ _ _ _) (rel_finite_under_transform hφ) (rel_finite_under_transform hφ)
    (rel_join_finite ℓ d h h')

theorem inf_bound (d : entropy_structure A) (hφ : 0 ≤ φ) (h : A.sub_module_closure_inductive U) (h' : A.sub_module_closure_inductive U') (V : A.M.Sub ι) :
    rel_translated_distance ℓ φ V (U ⊓ U') ≤ rel_translated_distance ℓ φ V U + rel_translated_distance ℓ φ V U' + A.prime_join_defect ℓ U U' := by
  have key := rel_scaled_meet_subadditive_translated_relation_scaled_measure_3 (A.approx_dual_basis ℓ U).1 (A.approx_dual_basis ℓ U').1 (A.approx_dual_basis ℓ (U ⊔ U')).1
    (by simp only [← matroid_structure_entropy_decomposition_determinant_3.submodule_map_inf, (A.approx_dual_basis ℓ _).2, finite_strict_complete_distance.rank_modular_law_matroid_filtration_valuation]) hφ (A.conjugate_tau ℓ V)
  rw [← matroid_structure_entropy_decomposition_determinant_3.submodule_map_inf] at key
  exact ennreal_sum_to_real key (rel_finite_under_transform hφ) (rel_finite_under_transform hφ) (rel_join_finite ℓ d h h')

theorem phi_rel_bounded_by_plus_interaction (d : entropy_structure A) (hφ : 0 ≤ φ) (h : A.sub_module_closure_inductive U) (h' : A.sub_module_closure_inductive U') :
    φ * rel U U' ≤ rel_translated_distance ℓ φ U U' + A.prime_join_defect ℓ U U' := by
  have key := rel_scaled_lower_bound (A.approx_dual_basis ℓ U').1 (A.approx_dual_basis ℓ (U ⊔ U')).1 ((A.conjugate_tau ℓ).mono le_sup_right)
    hφ (A.conjugate_tau ℓ U)
  simp only [(A.approx_dual_basis ℓ _).2, ENNReal.ofReal_le_iff_le_toReal
    (ENNReal.add_ne_top.2 ⟨rel_finite_under_transform hφ, rel_join_finite ℓ d h h'⟩)] at key
  show φ * (finite_strict_complete_distance.theta_log_map U - finite_strict_complete_distance.theta_log_map (U ⊓ U')) ≤ _
  exact (le_of_eq (by linear_combination -φ * finite_strict_complete_distance.rank_modular_law_matroid_filtration_valuation U U')).trans
    (key.trans ENNReal.toReal_add_le)

end entropy_decomposition_determinant.translated_relation_scaled_measure
