module

public import Proofs.matrix_kronecker_submodule_maps

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.interval_module_maps
universe u
open matroid_structure_entropy_decomposition_determinant_2 matroid_structure_entropy_decomposition_determinant_2.Sub
variable {R : Type} [CommRing R]

theorem scaled_rel_is_pseudometric (M : distance_structure_entropy_decomposition_determinant.{u} R) (c : ℝ≥0) : distance_axioms_entropy_decomposition_determinant M.tomatroid_structure_entropy_decomposition_determinant_2 fun A B => c * M.rel A B where
  rel_eq_zero_of_le_modular_lattice_metric h := by rw [M.rel_eq_zero_of_le_modular_lattice_metric h, mul_zero]
  rel_inf_eq_rel A B := by rw [M.rel_inf_eq_rel]
  rel_add h h' := by rw [M.rel_add h h', mul_add]
  rel_map t A B := by rw [M.rel_map]

private theorem sup_ne_infinity_of_scaled_sup_ne_infinity {c : ℝ≥0} (hc : c ≠ 0) {f : ℕ → ℝ≥0∞} (h : (⨆ n, c * f n) ≠ ∞) :
    (⨆ n, f n) ≠ ∞ := fun e => h (by rw [← ENNReal.mul_iSup, e, ENNReal.mul_top (by simpa using hc)])

private theorem tendsto_zero_of_scaled (c : ℝ≥0) {f : ℕ → ℝ≥0∞} (h : Tendsto f atTop (𝓝 0)) :
    Tendsto (fun n => c * f n) atTop (𝓝 0) := by
  simpa using ENNReal.Tendsto.const_mul h (Or.inr (ENNReal.coe_ne_top (r := c)))

theorem scaled_matroid_is_matroid (M : finite_strict_complete_distance.{u} R) (c : ℝ≥0) (hc : c ≠ 0) (h) :
    strict_complete_finite_distance (distance_structure_entropy_decomposition_determinant.of_fintype_sum M.tomatroid_structure_entropy_decomposition_determinant_2 (fun A B => c * M.rel A B) h) where
  strict e := M.strict ((mul_eq_zero.1 e).resolve_left (by simpa using hc))
  complete :=
    { up A hA hb := by
        obtain ⟨B, h₀, lim⟩ := M.complete.up A hA (sup_ne_infinity_of_scaled_sup_ne_infinity hc hb)
        exact ⟨B, fun n => mul_eq_zero_of_right _ (h₀ n), tendsto_zero_of_scaled c lim⟩
      down A hA hb := by
        obtain ⟨B, h₀, lim⟩ := M.complete.down A hA (sup_ne_infinity_of_scaled_sup_ne_infinity hc hb)
        exact ⟨B, fun n => mul_eq_zero_of_right _ (h₀ n), tendsto_zero_of_scaled c lim⟩ }
  fin := ENNReal.mul_ne_top ENNReal.coe_ne_top M.fin

section degree_bound_structure
variable {κ : Type} [Fintype κ]

theorem sub_rel_is_pseudo_metric (M : distance_structure_entropy_decomposition_determinant.{u} R) (A B : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub κ) (hBA : B ≤ A) :
    distance_axioms_entropy_decomposition_determinant (matroid_structure_entropy_decomposition_determinant_2.product_matroid A B hBA) fun S T => M.rel (submoduleEmbedding S) (submoduleEmbedding T) where
  rel_eq_zero_of_le_modular_lattice_metric h := M.rel_eq_zero_of_le_modular_lattice_metric (submoduleEmbedding_le_iff.2 h)
  rel_inf_eq_rel S T := by rw [submoduleEmbedding_inf, M.rel_inf_eq_rel]
  rel_add h h' := M.rel_add (submoduleEmbedding_le_iff.2 h) (submoduleEmbedding_le_iff.2 h')
  rel_map t S T := by
    rw [submoduleEmbedding_sup, matrix_map_sub_join, matrix_map_sub_meet, sup_assoc, sup_eq_right.2 (image_above_B T), M.rel_map]
    refine M.rel_eq_of_inf_eq ?_
    rw [inf_comm (Sub.reindex_T _ _), ← inf_assoc, inf_eq_left.2 (image_below_A S)]

theorem sub_rel_is_emetric (M : strict_complete_distance.{u} R) (A B : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub κ) (hBA : B ≤ A) (h : M.rel A B ≠ ∞) (h') :
    strict_complete_finite_distance (distance_structure_entropy_decomposition_determinant.of_fintype_sum (matroid_structure_entropy_decomposition_determinant_2.product_matroid A B hBA) (fun S T => M.rel (submoduleEmbedding S) (submoduleEmbedding T)) h') where
  strict e := submoduleEmbedding_le_iff.1 (M.strict e)
  complete :=
    { up S hS hb := by
        obtain ⟨X, h₀, lim⟩ := M.complete.up (fun n => submoduleEmbedding (S n)) (fun _ _ l => submoduleEmbedding_le_iff.2 (hS l)) hb
        have low : B.row_at_label _ ≤ X := (image_above_B (S 0)).trans (M.strict (h₀ 0))
        have high : X ≤ A.row_at_label _ := M.strict <| le_zero_iff.1 <|
          ge_of_tendsto' lim fun n => M.rel_antimono_right X (image_below_A (S n))
        refine ⟨preimage_sub_x hBA X, ?_⟩
        change (∀ n, M.rel _ (submoduleEmbedding _) = 0) ∧ Tendsto (fun n => M.rel (submoduleEmbedding _) _) _ _
        rw [proj_interval_inv low high]
        exact ⟨h₀, lim⟩
      down S hS hb := by
        obtain ⟨X, h₀, lim⟩ := M.complete.down (fun n => submoduleEmbedding (S n)) (fun _ _ l => submoduleEmbedding_le_iff.2 (hS l)) hb
        have high : X ≤ A.row_at_label _ := (M.strict (h₀ 0)).trans (image_below_A (S 0))
        have low : B.row_at_label _ ≤ X := M.strict <| le_zero_iff.1 <|
          ge_of_tendsto' lim fun n => M.rel_mono_left_modular_lattice_metric_2 (image_above_B (S n)) X
        refine ⟨preimage_sub_x hBA X, ?_⟩
        change (∀ n, M.rel (submoduleEmbedding _) _ = 0) ∧ Tendsto (fun n => M.rel _ (submoduleEmbedding _)) _ _
        rw [proj_interval_inv low high]
        exact ⟨h₀, lim⟩ }
  fin := by
    change M.rel (submoduleEmbedding _) (submoduleEmbedding _) ≠ ∞
    rw [submoduleEmbedding_top, submoduleEmbedding_bot, M.rel_copy_card_scaling]
    simpa using h
end degree_bound_structure

section Pi
variable {J : Type} {ι κ : Type} [Fintype ι] [Fintype κ]
section Comp
variable {N : J → matroid_structure_entropy_decomposition_determinant_2.{u} R}
def pi_sub_equiv_order_iso (N : J → matroid_structure_entropy_decomposition_determinant_2.{u} R) (ι : Type) [Fintype ι] : (∀ j, (N j).Sub ι) ≃o (matroid_structure_entropy_decomposition_determinant_2.Sub_prod N).Sub ι where
  toFun := pi_submodule_lift_algebraic_endomorphism_submodule
  invFun := piLift_sections
  left_inv := piLift_sections_right_inverse
  right_inv := piLift_sections_left_inverse
  map_rel_iff' := pi_submodule_lift_order_preserving_iff
theorem pi_sub_equiv_monotone {A B : (matroid_structure_entropy_decomposition_determinant_2.Sub_prod N).Sub ι} (h : A ≤ B) (j : J) : piLift_sections A j ≤ piLift_sections B j :=
  (pi_sub_equiv_order_iso N ι).symm.monotone h j
theorem pi_sub_equiv_inf (A B : (matroid_structure_entropy_decomposition_determinant_2.Sub_prod N).Sub ι) (j : J) : piLift_sections (A ⊓ B) j = piLift_sections A j ⊓ piLift_sections B j :=
  congrFun ((pi_sub_equiv_order_iso N ι).symm.map_inf A B) j
theorem pi_sub_equiv_sup (A B : (matroid_structure_entropy_decomposition_determinant_2.Sub_prod N).Sub ι) (j : J) : piLift_sections (A ⊔ B) j = piLift_sections A j ⊔ piLift_sections B j :=
  congrFun ((pi_sub_equiv_order_iso N ι).symm.map_sup A B) j
theorem pi_sub_equiv_map (t : Matrix κ ι R) (A : (matroid_structure_entropy_decomposition_determinant_2.Sub_prod N).Sub ι) (j : J) : piLift_sections (A.map t) j = (piLift_sections A j).map t := by
  conv_lhs => rw [← piLift_sections_left_inverse A, ← piLift_map_commute, piLift_sections_right_inverse]
theorem pi_sub_equiv_comap (t : Matrix κ ι R) (A : (matroid_structure_entropy_decomposition_determinant_2.Sub_prod N).Sub κ) (j : J) :
    piLift_sections (A.reindex_T t) j = (piLift_sections A j).reindex_T t := by
  conv_lhs => rw [← piLift_sections_left_inverse A, ← piLift_vmap_commute, piLift_sections_right_inverse]
end Comp

variable [Fintype J]
theorem product_relation_exists (M : J → finite_strict_complete_distance.{u} R) : distance_axioms_entropy_decomposition_determinant (matroid_structure_entropy_decomposition_determinant_2.Sub_prod fun j => (M j).tomatroid_structure_entropy_decomposition_determinant_2)
    fun A B => ∑ j, (M j).rel (piLift_sections A j) (piLift_sections B j) where
  rel_eq_zero_of_le_modular_lattice_metric h := Finset.sum_eq_zero fun j _ => (M j).rel_eq_zero_of_le_modular_lattice_metric (pi_sub_equiv_monotone h j)
  rel_inf_eq_rel A B := by simp only [pi_sub_equiv_inf, distance_structure_entropy_decomposition_determinant.rel_inf_eq_rel]
  rel_add h h' := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => (M j).rel_add (pi_sub_equiv_monotone h j) (pi_sub_equiv_monotone h' j)
  rel_map t A B := by simp only [pi_sub_equiv_sup, pi_sub_equiv_map, pi_sub_equiv_comap, distance_structure_entropy_decomposition_determinant.rel_map]

private theorem component_sup_ne_infinity {f : ℕ → J → ℝ≥0∞} (h : (⨆ n, ∑ j, f n j) ≠ ∞) (j : J) : (⨆ n, f n j) ≠ ∞ :=
  ne_top_of_le_ne_top h (iSup_mono fun _ => Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ j))

private theorem tendsto_zero_sum_of_components {f : ℕ → J → ℝ≥0∞} (h : ∀ j, Tendsto (fun n => f n j) atTop (𝓝 0)) :
    Tendsto (fun n => ∑ j, f n j) atTop (𝓝 0) := by
  simpa using tendsto_finsetSum Finset.univ fun j _ => h j

theorem product_module_unique (M : J → finite_strict_complete_distance.{u} R) (h) : strict_complete_finite_distance (distance_structure_entropy_decomposition_determinant.of_fintype_sum (matroid_structure_entropy_decomposition_determinant_2.Sub_prod fun j => (M j).tomatroid_structure_entropy_decomposition_determinant_2)
    (fun A B => ∑ j, (M j).rel (piLift_sections A j) (piLift_sections B j)) h) where
  strict {_ _ A B} e := (pi_sub_equiv_order_iso _ _).symm.le_iff_le.1 fun j =>
    (M j).strict (Finset.sum_eq_zero_iff.1 e j (Finset.mem_univ j))
  complete :=
    { up A hA hb := by
        choose B h₀ lim using fun j => (M j).complete.up (fun n => piLift_sections (A n) j)
          (fun _ _ l => pi_sub_equiv_monotone (hA l) j) (component_sup_ne_infinity hb j)
        refine ⟨pi_submodule_lift_algebraic_endomorphism_submodule B, fun n => ?_, ?_⟩
        · exact Finset.sum_eq_zero fun j _ => by rw [piLift_sections_right_inverse, h₀]
        · exact tendsto_zero_sum_of_components fun j => by simpa only [piLift_sections_right_inverse] using lim j
      down A hA hb := by
        choose B h₀ lim using fun j => (M j).complete.down (fun n => piLift_sections (A n) j)
          (fun _ _ l => pi_sub_equiv_monotone (hA l) j) (component_sup_ne_infinity hb j)
        refine ⟨pi_submodule_lift_algebraic_endomorphism_submodule B, fun n => ?_, ?_⟩
        · exact Finset.sum_eq_zero fun j _ => by rw [piLift_sections_right_inverse, h₀]
        · exact tendsto_zero_sum_of_components fun j => by simpa only [piLift_sections_right_inverse] using lim j }
  fin := ENNReal.sum_ne_top.2 fun j _ => finite_strict_complete_distance.rank_relation_finite _ _

end Pi

end entropy_decomposition_determinant.interval_module_maps
