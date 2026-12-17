module

public import Proofs.matrix_map_lattice_preservation
import Proofs.matrix_det_submodule_weight
import Proofs.relative_measure_inequalities

@[expose] public section

open scoped ENNReal

noncomputable section

namespace entropy_decomposition_determinant.translated_relation_scaled_measure
open valued_lattice

variable {A : adelic_structure} {ι : Type} [Fintype ι] (ℓ : Nat.Primes) {U U' : A.M.Sub ι} {φ : ℝ}

abbrev rel_translated_distance (φ : ℝ) (U U' : A.M.Sub ι) : ℝ :=
  ((A.pl ℓ).T.rel (A.map_stab ℓ U) ((A.pl ℓ).T.shift_join φ (A.map_stab ℓ U'))).toReal

private theorem translated_set_property (U : A.M.Sub ι) : (A.pl ℓ).T.is_admissible_sub (A.map_stab ℓ U) := (A.approx_dual_basis ℓ U).1

private theorem rel_finite_for_nonneg_phi (hφ : 0 ≤ φ) (U U' : A.M.Sub ι) :
    (A.pl ℓ).T.rel (A.map_stab ℓ U) ((A.pl ℓ).T.shift_join φ (A.map_stab ℓ U')) ≠ ∞ :=
  rel_shift_finite (translated_set_property ℓ U).2.1 hφ _

private theorem rel_join_finite (d : entropy_structure A) (h : A.sub_module_closure_inductive U) (h' : A.sub_module_closure_inductive U') :
    (A.pl ℓ).T.rel (A.map_stab ℓ (U ⊔ U')) (A.map_stab ℓ U ⊔ A.map_stab ℓ U') ≠ ∞ := by
  classical
  rw [← adelic_structure.prime_level_join_relation]
  exact adelic_structure.smith_invariant_finite_of_valuation_finite ℓ (d.summable _ _ (adelic_structure.vanishing_product h h'))

theorem prime_log_weighted_summable (d : entropy_structure A) (h : A.sub_module_closure_inductive U) (h' : A.sub_module_closure_inductive U') :
    Summable fun ℓ : Nat.Primes => Real.log ℓ * A.prime_join_defect ℓ U U' := by
  classical
  simp only [adelic_structure.adic_val_eq_smith_invariant_identity]
  exact adelic_structure.summable_log_adic_invariant (d.summable _ _ (adelic_structure.vanishing_product h h'))

theorem dist_le_phi_mul_rel (hφ : 0 ≤ φ) (U U' : A.M.Sub ι) : rel_translated_distance ℓ φ U U' ≤ φ * rel U U' := by
  have le := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (finite_strict_complete_distance.rank_relation_finite U U'))
    ((A.T_structure_bundle ℓ).rel_scaled_le_bound U U' hφ)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hφ, finite_strict_complete_distance.rel_toReal] at le

theorem dist_triangle_inequality_translated_relation_scaled_measure (hφ : 0 ≤ φ) (U U' u_sub : A.M.Sub ι) :
    rel_translated_distance ℓ φ U u_sub ≤ rel_translated_distance ℓ φ U U' + rel_translated_distance ℓ φ U' u_sub :=
  ENNReal.toReal_le_add (rel_triangle_inequality_translated_relation_scaled_measure_2 φ _ _ _) (rel_finite_for_nonneg_phi ℓ hφ U U') (rel_finite_for_nonneg_phi ℓ hφ U' u_sub)

private theorem ennreal_toReal_sum_le_translated_relation_scaled_measure {a b c e : ℝ≥0∞} (h : a ≤ b + c + e) (hb : b ≠ ∞) (hc : c ≠ ∞) (he : e ≠ ∞) :
    a.toReal ≤ b.toReal + c.toReal + e.toReal := by
  rw [← ENNReal.toReal_add hb hc]
  exact ENNReal.toReal_le_add h (ENNReal.add_ne_top.2 ⟨hb, hc⟩) he

theorem dist_sup_bound (d : entropy_structure A) (hφ : 0 ≤ φ) (h : A.sub_module_closure_inductive U) (h' : A.sub_module_closure_inductive U') (V : A.M.Sub ι) :
    rel_translated_distance ℓ φ (U ⊔ U') V ≤ rel_translated_distance ℓ φ U V + rel_translated_distance ℓ φ U' V + A.prime_join_defect ℓ U U' :=
  ennreal_toReal_sum_le_translated_relation_scaled_measure (rel_subadditivity_via_join _ _ _ _) (rel_finite_for_nonneg_phi ℓ hφ U V) (rel_finite_for_nonneg_phi ℓ hφ U' V) (rel_join_finite ℓ d h h')

theorem dist_inf_bound_translated_relation_scaled_measure (d : entropy_structure A) (hφ : 0 ≤ φ) (h : A.sub_module_closure_inductive U) (h' : A.sub_module_closure_inductive U') (V : A.M.Sub ι) :
    rel_translated_distance ℓ φ V (U ⊓ U') ≤ rel_translated_distance ℓ φ V U + rel_translated_distance ℓ φ V U' + A.prime_join_defect ℓ U U' := by
  refine ennreal_toReal_sum_le_translated_relation_scaled_measure ?_ (rel_finite_for_nonneg_phi ℓ hφ V U) (rel_finite_for_nonneg_phi ℓ hφ V U') (rel_join_finite ℓ d h h')
  rw [adelic_structure.lattice_map_inf]
  refine rel_scaled_meet_subadditive_translated_relation_scaled_measure_2 (translated_set_property ℓ U) (translated_set_property ℓ U') (translated_set_property ℓ _) ?_ hφ _
  simp only [← adelic_structure.lattice_map_inf, (A.approx_dual_basis ℓ _).2, finite_strict_complete_distance.modular_law]

theorem rel_le_dist_plus_overlap (d : entropy_structure A) (hφ : 0 ≤ φ) (h : A.sub_module_closure_inductive U) (h' : A.sub_module_closure_inductive U') :
    φ * rel U U' ≤ rel_translated_distance ℓ φ U U' + A.prime_join_defect ℓ U U' := by
  have le := ENNReal.toReal_le_add (scaled_sub_below_bound (translated_set_property ℓ U') (translated_set_property ℓ (U ⊔ U')) ((A.map_stab ℓ).mono le_sup_right) hφ _)
    (rel_finite_for_nonneg_phi ℓ hφ U U') (rel_join_finite ℓ d h h')
  rwa [(A.approx_dual_basis ℓ _).2, (A.approx_dual_basis ℓ _).2, ← finite_strict_complete_distance.val_unfold, ← finite_strict_complete_distance.val_unfold, ← rel_eq_val_join_sub_val_modular_lattice_metric_2,
    ENNReal.toReal_ofReal (mul_nonneg hφ (rel_nonneg_modular_lattice_metric_2 U U'))] at le

end entropy_decomposition_determinant.translated_relation_scaled_measure
