module

public import Proofs.submodule_relation_lattice
public import Proofs.modular_lattice_metric

@[expose] public section

open Filter Topology
open scoped ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.ultrafilter_limit_completeness
universe u
open matroid_structure_entropy_decomposition_determinant_4 matroid_structure_entropy_decomposition_determinant_4.Sub

section strict_complete_distance
variable {R : Type} [CommRing R] {M : finite_strict_complete_distance.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem rel_top_bot_cardinality :
    M.rel (⊤ : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) ⊥ = Fintype.card ι * M.rel (⊤ : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub Unit) ⊥ := by
  simpa using rel_pow_eq_card_mul_ultrafilter_limit_completeness_3 M.todistance_structure_entropy_decomposition_determinant ι (⊤ : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub Unit) ⊥

theorem rel_top_bot_ne_infinity : M.rel (⊤ : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) ⊥ ≠ ∞ :=
  rel_top_bot_cardinality (M := M) (ι := ι) ▸ ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) M.fin

theorem rel_C_L_finite (A B : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) : M.rel A B ≠ ∞ :=
  ne_top_of_le_ne_top rel_top_bot_ne_infinity (equivalence_preserves_inequality M.todistance_structure_entropy_decomposition_determinant le_top bot_le)

theorem suprel_ne_infinity (A B : ℕ → M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) : (⨆ n, M.rel (A n) (B n)) ≠ ∞ :=
  ne_top_of_le_ne_top rel_top_bot_ne_infinity (iSup_le fun _ => equivalence_preserves_inequality M.todistance_structure_entropy_decomposition_determinant le_top bot_le)

abbrev level_bound (A : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) : ℝ := (M.rel A ⊥).toReal

theorem rank_additivity (A B : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) : level_bound A = (M.rel A B).toReal + level_bound (A ⊓ B) := by
  unfold level_bound
  rw [M.rel_add (B := A ⊓ B) bot_le inf_le_left, M.rel_inf_eq_rel,
    ENNReal.toReal_add (rel_C_L_finite _ _) (rel_C_L_finite _ _)]

theorem rank_submodule_le {A B : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι} (h : B ≤ A) : level_bound A = (M.rel A B).toReal + level_bound B := by
  rw [rank_additivity A B, inf_eq_right.2 h]

theorem rank_modular_law_ultrafilter_limit_completeness_3 (A B : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) : level_bound (A ⊔ B) + level_bound (A ⊓ B) = level_bound A + level_bound B := by
  rw [rank_submodule_le (le_sup_right : B ≤ A ⊔ B), rel_sup_right_eq_submodule_relation_properties M.todistance_structure_entropy_decomposition_determinant A B, rank_additivity A B]
  ring

theorem rank_strict_mono_ultrafilter_limit_completeness_3 : StrictMono (level_bound : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι → ℝ) := fun A B hAB => by
  rw [rank_submodule_le hAB.le]
  linarith [ENNReal.toReal_pos (fun h => hAB.not_ge (M.strict h)) (rel_C_L_finite B A)]

theorem monotone_seq_has_limit_ultrafilter_limit_completeness (A : ℕ → M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) (h : Monotone A) :
    ∃ B, (∀ n, A n ≤ B) ∧ Tendsto (fun n => level_bound (A n)) atTop (𝓝 (level_bound B)) := by
  obtain ⟨B, hB, hT⟩ := M.complete.up A h (suprel_ne_infinity A fun _ => A 0)
  refine ⟨B, fun n => M.strict (hB n), ?_⟩
  simp_rw [fun n => eq_sub_of_add_eq' (rank_submodule_le (M.strict (hB n))).symm]
  simpa using tendsto_const_nhds.sub ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hT)

theorem antitone_seq_has_limit_ultrafilter_limit_completeness (A : ℕ → M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) (h : Antitone A) :
    ∃ B, (∀ n, B ≤ A n) ∧ Tendsto (fun n => level_bound (A n)) atTop (𝓝 (level_bound B)) := by
  obtain ⟨B, hB, hT⟩ := M.complete.down A h (suprel_ne_infinity (fun _ => A 0) A)
  refine ⟨B, fun n => M.strict (hB n), ?_⟩
  simp_rw [fun n => rank_submodule_le (M.strict (hB n))]
  simpa using ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hT).add tendsto_const_nhds

@[reducible] def to_riesz_norm_instance : valued_lattice (M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) where
  val := level_bound
  val_add_modular := rank_modular_law_ultrafilter_limit_completeness_3
  strict := rank_strict_mono_ultrafilter_limit_completeness_3
  up A h _ := monotone_seq_has_limit_ultrafilter_limit_completeness A h
  down A h _ := antitone_seq_has_limit_ultrafilter_limit_completeness A h

theorem submodule_set_has_lub (s : Set (M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι)) : ∃ B, IsLUB s B :=
  @valued_lattice.lub_exists_in_bounded_order _ _ (to_riesz_norm_instance (M := M) (ι := ι)) _ s

theorem submodule_set_has_glb (s : Set (M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι)) : ∃ B, IsGLB s B :=
  @valued_lattice.glb_exists_in_bounded_order _ _ (to_riesz_norm_instance (M := M) (ι := ι)) _ s

theorem rank_decomposition_via_relation {A K : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι} {A' : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub κ} (h : M.rel A' ⊥ = M.rel A K) :
    level_bound A = level_bound A' + level_bound (A ⊓ K) := by
  simpa only [level_bound, h] using rank_additivity A K
end strict_complete_distance

theorem sup_diagonal_map_eq_map_pi {R : Type} [CommRing R] {M : matroid_structure_entropy_decomposition_determinant_4.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι R) (U : ι → M.Sub Unit) : ⨆ i, (Sub.vec_single_of_vanishing (fun k => t k i) (U i)).1 =
      ((Sub.iInf_mem_x U).map (Matrix.of fun k (p : Unit × ι) => t k p.2)).1 := by
  classical
  refine le_antisymm (iSup_le fun i x hx => ?_) fun y hy => ?_
  · obtain ⟨w, hw, rfl⟩ := Sub.mem_smul_map_unit.1 hx
    refine Sub.mem_map_iff_exists.2 ⟨fun p => if p.2 = i then w else 0, Sub.mem_sub_iSup.2 fun j => ?_, ?_⟩
    · by_cases hj : j = i <;> simp_all [← Pi.zero_def]
    · ext k
      simp [mulVec_apply_x, Fintype.sum_prod_type]
  · obtain ⟨x, hx, rfl⟩ := Sub.mem_map_iff_exists.1 hy
    convert Submodule.sum_mem _ (t := .univ) fun i _ =>
      Submodule.mem_iSup_of_mem i (Sub.mem_smul_map_unit.2 ⟨x ((), i), Sub.mem_sub_iSup.1 hx i, rfl⟩) using 1
    ext k
    simp [mulVec_apply_x, Fintype.sum_prod_type]

section section_name_22
variable {L L' : Type*} [valued_complete_lattice L] [valued_complete_lattice L'] (f : BoundedLatticeHom L L')
  (boolean_component_weight : ∀ a, val (f a) = val a)
include boolean_component_weight

theorem map_preserves_supsup {J : Sort*} (a : J → L) : f (⨆ j, a j) = ⨆ j, f (a j) := by
  suffices ∀ {J : Type _} (a : J → L), f (⨆ j, a j) = ⨆ j, f (a j) by
    rw [← iSup_plift_down a, ← iSup_plift_down fun j => f (a j)]; 
    
    exact this _
  intro J a
  refine (valued_lattice.antisymmetry_of_val (OrderHomClass.mono f).le_map_iSup ?_).symm
  rw [boolean_component_weight]
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  obtain ⟨s, hs⟩ := valued_complete_lattice.iSup_approx_by_finset a hε
  have := valued_lattice.val_monotone_orthogonal_pair_lattice_steps_3 ((map_finset_sup f s a).trans_le
    (Finset.sup_le fun j _ => le_iSup (fun j => f (a j)) j))
  linarith [boolean_component_weight (s.sup a)]

theorem map_iInf_2 {J : Sort*} (a : J → L) : f (⨅ j, a j) = ⨅ j, f (a j) := by
  suffices ∀ {J : Type _} (a : J → L), f (⨅ j, a j) = ⨅ j, f (a j) by
    rw [← iInf_plift_down a, ← iInf_plift_down fun j => f (a j)]; exact this _
  intro J a
  refine valued_lattice.antisymmetry_of_val (OrderHomClass.mono f).map_iInf_le ?_
  rw [boolean_component_weight]
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  obtain ⟨s, hs⟩ := valued_complete_lattice.iInf_approx_by_finset a hε
  have := valued_lattice.val_monotone_orthogonal_pair_lattice_steps_3 ((Finset.le_inf fun j _ => iInf_le (fun j => f (a j)) j).trans_eq
    (map_finset_inf f s a).symm)
  linarith [boolean_component_weight (s.inf a)]
end section_name_22

end entropy_decomposition_determinant.ultrafilter_limit_completeness
