module

public import Proofs.submodule_rel_tendsto

@[expose] public section

open Finset Filter Topology
open scoped ENNReal
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.submodule_lattice_relation

theorem approximate_glb_existence {L : Type*} [SemilatticeInf L] [OrderTop L] (rel : L → L → ℝ≥0∞)
    (mono : ∀ {A A'} B, A ≤ A' → rel A B ≤ rel A' B) (anti : ∀ A {B B'}, B ≤ B' → rel A B' ≤ rel A B)
    (add : ∀ {A B C}, C ≤ B → B ≤ A → rel A C = rel A B + rel B C) (strict : ∀ {A B}, rel A B = 0 → A ≤ B)
    (down : ∀ A : ℕ → L, Antitone A → (⨆ n, rel (A 0) (A n)) ≠ ∞ →
      ∃ G, (∀ n, rel G (A n) = 0) ∧ Tendsto (fun n => rel (A n) G) atTop (𝓝 0))
    (s : Set L) (B A₀ : L) (h₀ : A₀ ∈ s) (hB : ∀ A ∈ s, B ≤ A) (hfin : rel A₀ B ≠ ∞) :
    ∃ G, IsGLB s G ∧ ∀ ε > (0 : ℝ≥0∞), ∃ t : Finset L, (t : Set L) ⊆ s ∧ rel (t.inf id) G ≤ ε := by
  classical
  let f : {t : Finset L // (t : Set L) ⊆ s} → ℝ≥0∞ := fun t => rel (t.1.inf id) B
  have kernel_nonzero : Nonempty {t : Finset L // (t : Set L) ⊆ s} := ⟨⟨∅, by simp⟩⟩
  obtain ⟨u, -, lim, hu⟩ := exists_seq_tendsto_sInf (Set.range_nonempty f) (OrderBot.bddBelow _)
  choose t ht using hu
  set m := sInf (Set.range f)
  have kappa_m_bounded : ∀ T : Finset L, (T : Set L) ⊆ s → m ≤ rel (T.inf id) B := fun T hT => sInf_le ⟨⟨T, hT⟩, rfl⟩
  have m_ne_top_2 : m ≠ ∞ := ne_top_of_le_ne_top hfin (by simpa using kappa_m_bounded {A₀} (by simpa using h₀))
  let T : ℕ → Finset L := fun n => insert A₀ ((range (n + 1)).biUnion fun k => (t k).1)
  have hT : ∀ n, (T n : Set L) ⊆ s := fun n A hA => by
    rcases mem_insert.1 (mem_coe.1 hA) with rfl | hA
    · exact h₀
    · obtain ⟨k, -, hk⟩ := mem_biUnion.1 hA
      exact (t k).2 hk
  have low : ∀ T : Finset L, (T : Set L) ⊆ s → B ≤ T.inf id := fun T hT => Finset.le_inf fun A hA => hB A (hT hA)
  have antitone_inf_x : Antitone fun n => (T n).inf id := fun n n' h => inf_mono <| insert_subset_insert _ <|
    biUnion_subset_biUnion_of_subset_left _ (range_subset_range.2 (Nat.succ_le_succ h))
  have le_u : ∀ n, rel ((T n).inf id) B ≤ u n := fun n => (ht n) ▸ mono B (inf_mono fun A hA =>
    mem_insert_of_mem (mem_biUnion.2 ⟨n, self_mem_range_succ n, hA⟩))
  obtain ⟨G, hG, of_target⟩ := down _ antitone_inf_x <| ne_top_of_le_ne_top hfin <| iSup_le fun n =>
    (le_self_add.trans (add (low _ (hT n)) (antitone_inf_x (Nat.zero_le n))).ge).trans
      (mono B (inf_le (f := id) (mem_insert_self _ _)))
  refine ⟨G, ⟨fun A hA => ?_, fun H hH => ?_⟩, fun ε hε => ?_⟩
  ·
    have sub : ∀ n, ((insert A (T n) : Finset L) : Set L) ⊆ s := fun n => by
      rw [coe_insert]; exact Set.insert_subset hA (hT n)
    have step : ∀ n, rel G A + m ≤ u n := fun n =>
      calc rel G A + m ≤ rel ((T n).inf id) (A ⊓ (T n).inf id) + rel (A ⊓ (T n).inf id) B :=
            add_le_add ((mono A (strict (hG n))).trans (anti _ inf_le_left)) (by simpa using kappa_m_bounded _ (sub n))
        _ = rel ((T n).inf id) B := (add (le_inf (hB A hA) (low _ (hT n))) inf_le_right).symm
        _ ≤ u n := le_u n
    have : rel G A + m ≤ 0 + m := by simpa using ge_of_tendsto' lim step
    exact strict (le_zero_iff.1 ((ENNReal.add_le_add_iff_right m_ne_top_2).1 this))
  · exact strict (le_zero_iff.1 (ge_of_tendsto' of_target fun n => mono G (Finset.le_inf fun A hA => hH (hT n hA))))
  · obtain ⟨n, hn⟩ := ((ENNReal.tendsto_nhds_zero.1 of_target) ε hε).exists
    exact ⟨T n, hT n, hn⟩

variable (M : strict_complete_distance.{0} ℚ) {ι : Type} [Fintype ι]

theorem approximate_glb_for_subobjects (s : Set (M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι)) (B A₀ : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι) (h₀ : A₀ ∈ s) (hB : ∀ A ∈ s, B ≤ A)
    (hfin : M.rel A₀ B ≠ ∞) : ∃ G, IsGLB s G ∧ ∀ ε > (0 : ℝ≥0∞), ∃ t : Finset (M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι),
      (t : Set _) ⊆ s ∧ M.rel (t.inf id) G ≤ ε :=
  approximate_glb_existence M.rel (fun B h => M.rel_mono_left_modular_lattice_metric_2 h B) M.rel_antimono_right M.rel_add M.strict M.complete.down
    s B A₀ h₀ hB hfin

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.submodule_lattice_relation
