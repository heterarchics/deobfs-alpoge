module

public import Proofs.matrix_reindex_submodule

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.interval_module_maps
universe u
open matroid_structure_entropy_decomposition_determinant_4 matroid_structure_entropy_decomposition_determinant_4.Sub
variable {R : Type} [CommRing R]

theorem scaled_relation_is_bounded (M : distance_structure_entropy_decomposition_determinant.{u} R) (c : ℝ≥0) :
    distance_axioms_entropy_decomposition_determinant M.tomatroid_structure_entropy_decomposition_determinant_4 fun A B => c * M.rel A B where
  rel_zero_of_le h := by rw [M.rel_zero_of_le h, mul_zero]
  rel_inf_eq_rel A B := by rw [M.rel_inf_eq_rel]
  rel_add h₁ h₂ := by rw [M.rel_add h₁ h₂, mul_add]
  rel_map t A B := by rw [M.rel_map]

private theorem sup_not_infinite_under_scaling {c : ℝ≥0} (hc : c ≠ 0) {f : ℕ → ℝ≥0∞}
    (h : (⨆ n, c * f n) ≠ ∞) : (⨆ n, f n) ≠ ∞ :=
  fun h' => h (by rw [← ENNReal.mul_iSup, h', ENNReal.mul_top (by simpa)])

theorem scaled_matroid_is_matroid (M : finite_strict_complete_distance.{u} R) (c : ℝ≥0) (hc : c ≠ 0) (h) :
    strict_complete_finite_distance (distance_structure_entropy_decomposition_determinant.intro_2 M.tomatroid_structure_entropy_decomposition_determinant_4 (fun A B => c * M.rel A B) h) where
  strict hAB := M.strict ((mul_eq_zero.mp hAB).resolve_left (by simpa))
  complete := by
    refine ⟨fun A hA hs => ?_, fun A hA hs => ?_⟩
    · obtain ⟨B, h₁, h₂⟩ := M.complete.up A hA (sup_not_infinite_under_scaling hc hs)
      exact ⟨B, fun n => by simp [h₁ n], by simpa using ENNReal.Tendsto.const_mul h₂ (by simp)⟩
    · obtain ⟨B, h₁, h₂⟩ := M.complete.down A hA (sup_not_infinite_under_scaling hc hs)
      exact ⟨B, fun n => by simp [h₁ n], by simpa using ENNReal.Tendsto.const_mul h₂ (by simp)⟩
  fin := ENNReal.mul_ne_top ENNReal.coe_ne_top M.fin

section degree_bound_structure
variable {κ : Type} [Fintype κ]

theorem product_matroid_rel_is_matroid (M : distance_structure_entropy_decomposition_determinant.{u} R) (A B : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub κ) (hBA : B ≤ A) :
    distance_axioms_entropy_decomposition_determinant (matroid_structure_entropy_decomposition_determinant_4.quotient_submodule A B hBA) fun S T => M.rel (submoduleEmbedding S) (submoduleEmbedding T) where
  rel_zero_of_le h := M.rel_zero_of_le (subobject_map_order_iff.mpr h)
  rel_inf_eq_rel S T := by rw [submoduleEmbedding_inf, M.rel_inf_eq_rel]
  rel_add h₁ h₂ := M.rel_add (subobject_map_order_iff.mpr h₁) (subobject_map_order_iff.mpr h₂)
  rel_map t S T := by
    rw [submoduleEmbedding_sup, subobject_map_matrix_transform, sup_assoc, sup_eq_right.mpr (le_of_sub_mem_bound T), M.rel_map,
      subobject_comap_matrix_transform, ← M.rel_inf_eq_rel _ (_ ⊓ A.diagonal_product _), ← inf_assoc, inf_right_comm,
      inf_eq_left.mpr (sub_le_pow_of_comap S), M.rel_inf_eq_rel]

theorem product_module_rel_finite (M : strict_complete_distance.{u} R) (A B : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub κ) (hBA : B ≤ A) (h : M.rel A B ≠ ∞) (h') :
    strict_complete_finite_distance (distance_structure_entropy_decomposition_determinant.intro_2 (matroid_structure_entropy_decomposition_determinant_4.quotient_submodule A B hBA) (fun S T => M.rel (submoduleEmbedding S) (submoduleEmbedding T)) h') where
  strict hST := subobject_map_order_iff.mp (M.strict hST)
  complete := by
    refine ⟨fun {ι} _ S hS hs => ?_, fun {ι} _ S hS hs => ?_⟩
    · obtain ⟨X, h₁, h₂⟩ :=
        M.complete.up (fun n => submoduleEmbedding (S n)) (fun m n hmn => subobject_map_order_iff.mpr (hS hmn)) hs
      have hle n : submoduleEmbedding (S n) ≤ X ⊓ A.diagonal_product ι ⊔ B.diagonal_product ι :=
        le_sup_of_le_left (le_inf (M.strict (h₁ n)) (sub_le_pow_of_comap _))
      have hX : X ⊓ A.diagonal_product ι ⊔ B.diagonal_product ι ≤ X :=
        sup_le inf_le_left ((le_of_sub_mem_bound (S 0)).trans (M.strict (h₁ 0)))
      refine ⟨preimage_sub_x hBA X, fun n => ?_, ?_⟩ <;> simp only [preimage_sub_spec]
      · exact M.rel_zero_of_le (hle n)
      · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h₂ (fun _ => zero_le)
          fun n => le_add_self.trans_eq (M.rel_add (hle n) hX).symm
    · obtain ⟨X, h₁, h₂⟩ :=
        M.complete.down (fun n => submoduleEmbedding (S n)) (fun m n hmn => subobject_map_order_iff.mpr (hS hmn)) hs
      have hle n : X ⊓ A.diagonal_product ι ⊔ B.diagonal_product ι ≤ submoduleEmbedding (S n) :=
        sup_le (inf_le_left.trans (M.strict (h₁ n))) (le_of_sub_mem_bound _)
      have hX : X ≤ X ⊓ A.diagonal_product ι ⊔ B.diagonal_product ι :=
        le_sup_of_le_left (le_inf le_rfl ((M.strict (h₁ 0)).trans (sub_le_pow_of_comap _)))
      refine ⟨preimage_sub_x hBA X, fun n => ?_, ?_⟩ <;> simp only [preimage_sub_spec]
      · exact M.rel_zero_of_le (hle n)
      · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h₂ (fun _ => zero_le)
          fun n => le_self_add.trans_eq (M.rel_add hX (hle n)).symm
  fin := by
    have e (C : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub κ) : reindex_2 (Equiv.punitProd κ).symm C = C.diagonal_product Unit := by
      ext x
      rw [submodule_equiv_of_equiv_mem_fwd, Sub.mem_kernel_matrix_iff]
      exact ⟨fun hx _ => hx, fun hx => hx ()⟩
    simpa only [submoduleEmbedding_top, submoduleEmbedding_bot, ← e, rel_reindex_equiv_invariant]
end degree_bound_structure

section Pi
variable {J : Type} {ι κ : Type} [Fintype ι] [Fintype κ]
section Comp
variable {N : J → matroid_structure_entropy_decomposition_determinant_4.{u} R}
def pi_submodule_order_iso_interval_module_maps (N : J → matroid_structure_entropy_decomposition_determinant_4.{u} R) (ι : Type) [Fintype ι] : (∀ j, (N j).Sub ι) ≃o (matroid_structure_entropy_decomposition_determinant_4.iInf_mem_x N).Sub ι where
  toFun := pi_submodule_lift_algebraic_endomorphism_submodule
  invFun := piLift_sections
  left_inv := pi_submodule_left_inverse
  right_inv := piLift_sections_left_inverse
  map_rel_iff' := pi_submodule_order_iff

theorem pi_sub_eval_monotone {A B : (matroid_structure_entropy_decomposition_determinant_4.iInf_mem_x N).Sub ι} (h : A ≤ B) (j : J) : piLift_sections A j ≤ piLift_sections B j :=
  (pi_submodule_order_iso_interval_module_maps N ι).symm.monotone h j

theorem pi_sub_eval_preserves_inf (A B : (matroid_structure_entropy_decomposition_determinant_4.iInf_mem_x N).Sub ι) (j : J) :
    piLift_sections (A ⊓ B) j = piLift_sections A j ⊓ piLift_sections B j :=
  congrFun ((pi_submodule_order_iso_interval_module_maps N ι).symm.map_inf A B) j

theorem pi_sub_eval_preserves_sup (A B : (matroid_structure_entropy_decomposition_determinant_4.iInf_mem_x N).Sub ι) (j : J) :
    piLift_sections (A ⊔ B) j = piLift_sections A j ⊔ piLift_sections B j :=
  congrFun ((pi_submodule_order_iso_interval_module_maps N ι).symm.map_sup A B) j

theorem pi_sub_eval_preserves_map (t : Matrix κ ι R) (A : (matroid_structure_entropy_decomposition_determinant_4.iInf_mem_x N).Sub ι) (j : J) :
    piLift_sections (A.map t) j = (piLift_sections A j).map t := by
  rw [← piLift_sections_left_inverse A, ← pi_submodule_map_matrix_algebraic_endomorphism_submodule_3, pi_submodule_left_inverse, pi_submodule_left_inverse]

theorem sub_apply_matrix_mul (t : Matrix κ ι R) (A : (matroid_structure_entropy_decomposition_determinant_4.iInf_mem_x N).Sub κ) (j : J) :
    piLift_sections (A.preimage_2 t) j = (piLift_sections A j).preimage_2 t := by
  rw [← piLift_sections_left_inverse A, ← pi_submodule_comap_matrix_algebraic_endomorphism_submodule_3, pi_submodule_left_inverse, pi_submodule_left_inverse]
end Comp

variable [Fintype J]
theorem product_metric_is_metric (M : J → finite_strict_complete_distance.{u} R) : distance_axioms_entropy_decomposition_determinant (matroid_structure_entropy_decomposition_determinant_4.iInf_mem_x fun j => (M j).tomatroid_structure_entropy_decomposition_determinant_4)
    fun A B => ∑ j, (M j).rel (piLift_sections A j) (piLift_sections B j) where
  rel_zero_of_le h := Finset.sum_eq_zero fun j _ => (M j).rel_zero_of_le (pi_sub_eval_monotone h j)
  rel_inf_eq_rel A B := Finset.sum_congr rfl fun j _ => by rw [pi_sub_eval_preserves_inf, (M j).rel_inf_eq_rel]
  rel_add h₁ h₂ := (Finset.sum_congr rfl fun j _ =>
    (M j).rel_add (pi_sub_eval_monotone h₁ j) (pi_sub_eval_monotone h₂ j)).trans Finset.sum_add_distrib
  rel_map t A B := Finset.sum_congr rfl fun j _ => by
    rw [pi_sub_eval_preserves_sup, pi_sub_eval_preserves_map, sub_apply_matrix_mul, (M j).rel_map]

private theorem sup_sum_ne_infty_implies_term_ne_infty {f : ℕ → J → ℝ≥0∞} (h : (⨆ n, ∑ j, f n j) ≠ ∞) (j : J) :
    (⨆ n, f n j) ≠ ∞ :=
  ne_top_of_le_ne_top h <| iSup_mono fun _ =>
    Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ j)

theorem product_metric_strict (M : J → finite_strict_complete_distance.{u} R) (h) : strict_complete_finite_distance (distance_structure_entropy_decomposition_determinant.intro_2 (matroid_structure_entropy_decomposition_determinant_4.iInf_mem_x fun j => (M j).tomatroid_structure_entropy_decomposition_determinant_4)
    (fun A B => ∑ j, (M j).rel (piLift_sections A j) (piLift_sections B j)) h) where
  strict hAB := (pi_submodule_order_iso_interval_module_maps _ _).symm.le_iff_le.mp fun j =>
    (M j).strict (Finset.sum_eq_zero_iff.mp hAB j (Finset.mem_univ j))
  complete := by
    refine ⟨fun A hA hs => ?_, fun A hA hs => ?_⟩
    · choose X h₁ h₂ using fun j => (M j).complete.up (fun n => piLift_sections (A n) j)
        (fun m n hmn => pi_sub_eval_monotone (hA hmn) j) (sup_sum_ne_infty_implies_term_ne_infty hs j)
      refine ⟨pi_submodule_lift_algebraic_endomorphism_submodule X, fun n => ?_, ?_⟩ <;> simp only [pi_submodule_left_inverse]
      exacts [Finset.sum_eq_zero fun j _ => h₁ j n,
        by simpa using tendsto_finsetSum _ fun j _ => h₂ j]
    · choose X h₁ h₂ using fun j => (M j).complete.down (fun n => piLift_sections (A n) j)
        (fun m n hmn => pi_sub_eval_monotone (hA hmn) j) (sup_sum_ne_infty_implies_term_ne_infty hs j)
      refine ⟨pi_submodule_lift_algebraic_endomorphism_submodule X, fun n => ?_, ?_⟩ <;> simp only [pi_submodule_left_inverse]
      exacts [Finset.sum_eq_zero fun j _ => h₁ j n,
        by simpa using tendsto_finsetSum _ fun j _ => h₂ j]
  fin := by
    simp only [← pi_submodule_lift_preserves_top, ← pi_submodule_lift_preserves_bot, pi_submodule_left_inverse]
    exact ENNReal.sum_ne_top.mpr fun j _ => (M j).fin

end Pi

end entropy_decomposition_determinant.interval_module_maps
