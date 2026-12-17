module

public import Proofs.submodule_relation_properties

@[expose] public section

open Finset Filter Topology
open scoped ENNReal
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.submodule_lattice_relation

variable (M : strict_complete_distance.{0} ℚ) {ι : Type} [Fintype ι]

theorem glb_approximation_by_finite_infima (s : Set (M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι)) (B A₀ : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) (h₀ : A₀ ∈ s)
    (hB : ∀ A ∈ s, B ≤ A) (hfin : M.rel A₀ B ≠ ∞) :
    ∃ G, IsGLB s G ∧ ∀ ε > (0 : ℝ≥0∞), ∃ t : Finset (M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι),
      (t : Set _) ⊆ s ∧ M.rel (t.inf id) G ≤ ε := by
  classical
  set S : Set ℝ≥0∞ := {x | ∃ t : Finset (M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι), (t : Set _) ⊆ s ∧ M.rel (t.inf id) B = x}
  have hS (t : Finset (M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι)) (ht : (t : Set _) ⊆ s) : sInf S ≤ M.rel (t.inf id) B :=
    sInf_le ⟨t, ht, rfl⟩
  have h₀' : (({A₀} : Finset _) : Set (M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι)) ⊆ s := by simpa using h₀
  have hm : sInf S ≠ ∞ := ne_top_of_le_ne_top hfin (by simpa using hS _ h₀')
  obtain ⟨u, -, hu, h_subset_7⟩ := exists_seq_tendsto_sInf (S := S) ⟨_, _, h₀', rfl⟩ (OrderBot.bddBelow S)
  have h_update_in_s : ∀ n, ∃ t : Finset (M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι), (t : Set _) ⊆ s ∧ M.rel (t.inf id) B = u n := h_subset_7
  choose t height_one_spectrum_of_maximal htu using h_update_in_s
  let T (n : ℕ) : Finset (M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) := insert A₀ ((range (n + 1)).biUnion t)
  have hTs (n : ℕ) : (T n : Set _) ⊆ s := fun x hx => by
    rcases mem_insert.1 hx with rfl | hx
    · exact h₀
    · obtain ⟨k, -, hk⟩ := mem_biUnion.1 hx
      exact height_one_spectrum_of_maximal k hk
  have h_busemann_retraction_2 (n : ℕ) : B ≤ (T n).inf id := Finset.le_inf fun A hA => hB A (hTs n hA)
  have h_mem_filter (n : ℕ) : M.rel ((T n).inf id) B ≤ u n :=
    (M.rel_mono_left_modular_lattice_metric_3 (Finset.inf_mono ((subset_biUnion_of_mem t (self_mem_range_succ n)).trans
      (subset_insert _ _))) B).trans (htu n).le
  have hanti : Antitone fun n => (T n).inf id := fun a b hab =>
    Finset.inf_mono (insert_subset_insert _ (biUnion_subset_biUnion_of_subset_left _
      (range_mono (Nat.succ_le_succ hab))))
  obtain ⟨G, h_min_spec, h_aeval_ne_zero⟩ := M.complete.down _ hanti (ne_top_of_le_ne_top hfin (iSup_le fun n =>
    (M.rel_antitone_right_submodule_relation_properties _ (h_busemann_retraction_2 n)).trans (M.rel_mono_left_modular_lattice_metric_3 (Finset.inf_le (mem_insert_self _ _)) B)))
  have subordinate_pair (n : ℕ) : G ≤ (T n).inf id := M.strict (h_min_spec n)
  refine ⟨G, ⟨fun A hA => M.strict ?_, fun H hH => M.strict ?_⟩, fun ε hε => ?_⟩
  · have key (n : ℕ) : M.rel G A + sInf S ≤ u n := by
      have h1 := hS (insert A (T n)) (by rw [coe_insert]; exact Set.insert_subset hA (hTs n))
      simp only [Finset.inf_insert, id_eq] at h1
      calc M.rel G A + sInf S
          ≤ M.rel ((T n).inf id) (A ⊓ (T n).inf id) + M.rel (A ⊓ (T n).inf id) B := by
            refine add_le_add ?_ h1
            rw [inf_comm, M.rel_inf_eq_rel]
            exact M.rel_mono_left_modular_lattice_metric_3 (subordinate_pair n) A
        _ = M.rel ((T n).inf id) B :=
            (M.rel_add (_root_.le_inf (hB A hA) (h_busemann_retraction_2 n)) inf_le_right).symm
        _ ≤ u n := h_mem_filter n
    exact le_zero_iff.1 (ENNReal.le_of_add_le_add_right hm (by
      rw [zero_add]; exact ge_of_tendsto' hu key))
  · exact le_zero_iff.1 (ge_of_tendsto' h_aeval_ne_zero fun n =>
      M.rel_mono_left_modular_lattice_metric_3 (Finset.le_inf fun A hA => hH (hTs n hA)) G)
  · obtain ⟨n, hn⟩ := (ENNReal.tendsto_nhds_zero.1 h_aeval_ne_zero ε hε).exists
    exact ⟨T n, hTs n, hn⟩

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.submodule_lattice_relation
