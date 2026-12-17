module

public import Proofs.submodule_relation_laws
public import Proofs.modular_lattice_metric

@[expose] public section

open Filter Topology
open scoped ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.ultrafilter_limit_completeness
universe u
open matroid_structure_entropy_decomposition_determinant_2 matroid_structure_entropy_decomposition_determinant_2.Sub

section strict_complete_distance
variable {R : Type} [CommRing R] {M : finite_strict_complete_distance.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem relation_top_bottom_cardinality_scaling : M.rel (⊤ : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι) ⊥ = Fintype.card ι * M.rel (⊤ : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub Unit) ⊥ := by
  rw [← rel_pow_eq_card_mul_ultrafilter_limit_completeness_2, submodule_unit_pow_top, submodule_unit_pow_bot]

theorem relation_top_bottom_finite : M.rel (⊤ : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι) ⊥ ≠ ∞ := by
  rw [relation_top_bottom_cardinality_scaling]
  exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) M.fin

theorem rank_relation_finite (A B : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι) : M.rel A B ≠ ∞ :=
  ne_top_of_le_ne_top relation_top_bottom_finite (height_equality_via_matrix_invertibility _ le_top bot_le)

theorem sup_relation_finite (A B : ℕ → M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι) : (⨆ n, M.rel (A n) (B n)) ≠ ∞ :=
  ne_top_of_le_ne_top relation_top_bottom_finite (iSup_le fun _ => height_equality_via_matrix_invertibility _ le_top bot_le)

abbrev edge_length (A : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι) : ℝ := (M.rel A ⊥).toReal

theorem rank_add_rank_inf_eq_rank (A B : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι) : edge_length A = (M.rel A B).toReal + edge_length (A ⊓ B) := by
  rw [edge_length, M.rel_add bot_le (inf_le_left : A ⊓ B ≤ A), M.rel_inf_eq_rel,
    ENNReal.toReal_add (rank_relation_finite _ _) (rank_relation_finite _ _)]

theorem rank_submodule_le {A B : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι} (h : B ≤ A) : edge_length A = (M.rel A B).toReal + edge_length B := by
  rw [rank_add_rank_inf_eq_rank A B, inf_eq_right.2 h]

theorem rank_modular_law_ultrafilter_limit_completeness_2 (A B : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι) : edge_length (A ⊔ B) + edge_length (A ⊓ B) = edge_length A + edge_length B := by
  rw [rank_submodule_le (le_sup_right : B ≤ A ⊔ B), rel_sup_right, rank_add_rank_inf_eq_rank A B, add_right_comm]

theorem rank_strict_mono_ultrafilter_limit_completeness_2 : StrictMono (edge_length : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι → ℝ) := fun A B h => by
  rw [rank_submodule_le h.le, lt_add_iff_pos_left]
  exact ENNReal.toReal_pos (fun h₀ => h.not_ge (M.strict h₀)) (rank_relation_finite _ _)

theorem rank_tendsto_monotone_seq (A : ℕ → M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι) (h : Monotone A) :
    ∃ B, (∀ n, A n ≤ B) ∧ Tendsto (fun n => edge_length (A n)) atTop (𝓝 (edge_length B)) := by
  obtain ⟨B, hB, lim⟩ := M.complete.up A h (sup_relation_finite _ _)
  refine ⟨B, fun n => M.strict (hB n), ?_⟩
  have := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp lim).const_sub (edge_length B)
  rw [ENNReal.toReal_zero, sub_zero] at this
  exact this.congr fun n => sub_eq_of_eq_add' (rank_submodule_le (M.strict (hB n)))

theorem rank_tendsto_antitone_seq (A : ℕ → M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι) (h : Antitone A) :
    ∃ B, (∀ n, B ≤ A n) ∧ Tendsto (fun n => edge_length (A n)) atTop (𝓝 (edge_length B)) := by
  obtain ⟨B, hB, lim⟩ := M.complete.down A h (sup_relation_finite _ _)
  refine ⟨B, fun n => M.strict (hB n), ?_⟩
  have := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp lim).add_const (edge_length B)
  rw [ENNReal.toReal_zero, zero_add] at this
  exact this.congr fun n => (rank_submodule_le (M.strict (hB n))).symm

@[reducible] def to_riesz_norm_instance : valued_lattice (M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι) where
  val := edge_length
  val_add_lattice := rank_modular_law_ultrafilter_limit_completeness_2
  strict := rank_strict_mono_ultrafilter_limit_completeness_2
  up A h _ := rank_tendsto_monotone_seq A h
  down A h _ := rank_tendsto_antitone_seq A h

theorem exists_lub_of_set (s : Set (M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι)) : ∃ B, IsLUB s B :=
  letI := to_riesz_norm_instance (M := M) (ι := ι)
  valued_lattice.exists_lub_bounded_order s

theorem exists_isGLB_submodule (s : Set (M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι)) : ∃ B, IsGLB s B :=
  letI := to_riesz_norm_instance (M := M) (ι := ι)
  valued_lattice.exists_glb_bounded_order s

theorem rank_decomposition_rel_bot {A K : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι} {A' : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub κ} (h : M.rel A' ⊥ = M.rel A K) :
    edge_length A = edge_length A' + edge_length (A ⊓ K) := by rw [rank_add_rank_inf_eq_rank A K, ← h]
end strict_complete_distance

theorem sup_span_matrix_eq_map {R : Type} [CommRing R] {M : matroid_structure_entropy_decomposition_determinant_2.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι R)
    (U : ι → M.Sub Unit) : ⨆ i, (Sub.Sub_scaled (fun k => t k i) (U i)).1 =
      ((Sub.Sub_prod U).map (Matrix.of fun k (p : Unit × ι) => t k p.2)).1 := by
  classical
  refine le_antisymm (iSup_le fun i y hy => ?_) ?_
  · obtain ⟨w, hw, rfl⟩ := mem_vector_image_iff.1 hy
    refine ⟨fun p => if p.2 = i then w else 0, mem_sub_iSup.2 fun j => ?_, funext fun k => ?_⟩
    · by_cases h : j = i
      · simpa [h] using hw
      · simp only [h, ite_false]
        exact (U j).1.zero_mem
    · simp [mulVec_apply_x, Fintype.sum_prod_type]
  · rintro _ ⟨x, hx, rfl⟩
    have sum : base_tag_true M.W (Matrix.of fun k (p : Unit × ι) => t k p.2) x = ∑ i, fun k => t k i • x ((), i) :=
      funext fun k => by simp [mulVec_apply_x, Fintype.sum_prod_type]
    rw [sum]
    exact Submodule.sum_mem _ fun i _ => Submodule.mem_iSup_of_mem i (mem_vector_image_iff.2 ⟨_, mem_sub_iSup.1 hx i, rfl⟩)

section section_name_10
variable {L L' : Type*} [valued_complete_lattice L] [valued_complete_lattice L'] (f : BoundedLatticeHom L L') (boolean_component_weight : ∀ a, val (f a) = val a)
include boolean_component_weight

theorem map_preserves_sup_ultrafilter_limit_completeness {J : Sort*} (a : J → L) : f (⨆ j, a j) = ⨆ j, f (a j) := by
  refine (valued_lattice.val_antisymm (iSup_le fun j => OrderHomClass.mono f (le_iSup a j)) ?_).symm
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨s, hs⟩ := valued_complete_lattice.val_iSup_approx_by_finset (fun j : PLift J => a j.down) hε
  rw [iSup_plift_down, ← boolean_component_weight (s.sup _), map_finset_sup] at hs
  rw [boolean_component_weight]
  exact hs.le.trans (add_le_add (valued_lattice.val_monotone_modular_lattice_metric_2 (Finset.sup_le fun j _ => le_iSup (fun j => f (a j)) j.down)) le_rfl)

theorem map_preserves_inf_ultrafilter_limit_completeness {J : Sort*} (a : J → L) : f (⨅ j, a j) = ⨅ j, f (a j) := by
  refine valued_lattice.val_antisymm (le_iInf fun j => OrderHomClass.mono f (iInf_le a j)) ?_
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨s, hs⟩ := valued_complete_lattice.exists_finset_inf_approximates_iInf (fun j : PLift J => a j.down) hε
  rw [iInf_plift_down, ← boolean_component_weight (s.inf _), map_finset_inf] at hs
  rw [boolean_component_weight]
  exact (valued_lattice.val_monotone_modular_lattice_metric_2 (Finset.le_inf fun j _ => iInf_le (fun j => f (a j)) j.down)).trans hs.le
end section_name_10

end entropy_decomposition_determinant.ultrafilter_limit_completeness
