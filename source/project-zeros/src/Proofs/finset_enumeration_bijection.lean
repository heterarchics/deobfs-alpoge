module

public import Proofs.truncated_product_moment

@[expose] public section

noncomputable section
namespace spectral_character_approximation.lattice_approximation_and_height_bounds.finset_enumeration_bijection
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

theorem finset_bijective_enumeration {α : Type} (s : Finset α) :
    ∃ σ : Fin s.card → α, (Finset.univ : Finset (Fin s.card)).toList.map σ = s.toList := by
  have hl : (Finset.univ : Finset (Fin s.card)).toList.Nodup := Finset.nodup_toList _
  have hlen : (Finset.univ : Finset (Fin s.card)).toList.length = s.toList.length := by
    simp [Finset.length_toList]
  refine ⟨fun i => s.toList[(Finset.univ : Finset (Fin s.card)).toList.idxOf i]'(by
    rw [← hlen]; exact List.idxOf_lt_length_of_mem (Finset.mem_toList.2 (Finset.mem_univ i))), ?_⟩
  refine List.ext_getElem (by simp [Finset.length_toList]) fun j h1 h2 => ?_
  simp only [List.getElem_map, hl.idxOf_getElem]

theorem reindex_finset_enumeration_bijection {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] {α : Type} {s : Finset α} {n : ℕ}
    {σ : Fin n → α} (h : (Finset.univ : Finset (Fin n)).toList.map σ = s.toList) (u : α → X) :
    span_of_finset_pairwise s u = span_of_finset_pairwise Finset.univ (u ∘ σ) := by
  unfold span_of_finset_pairwise
  rw [← List.map_map, h]

theorem enumeration_injective_finset_enumeration_bijection {α : Type} {s : Finset α} {n : ℕ} {σ : Fin n → α}
    (h : (Finset.univ : Finset (Fin n)).toList.map σ = s.toList) : Function.Injective σ := by
  intro i j hij
  have hd : ((Finset.univ : Finset (Fin n)).toList.map σ).Nodup := h ▸ Finset.nodup_toList s
  exact List.inj_on_of_nodup_map hd (Finset.mem_toList.2 (Finset.mem_univ i))
    (Finset.mem_toList.2 (Finset.mem_univ j)) hij

theorem enumeration_mem_finset_enumeration_bijection {α : Type} {s : Finset α} {n : ℕ} {σ : Fin n → α}
    (h : (Finset.univ : Finset (Fin n)).toList.map σ = s.toList) (i : Fin n) : σ i ∈ s := by
  rw [← Finset.mem_toList, ← h]
  exact List.mem_map_of_mem (Finset.mem_toList.2 (Finset.mem_univ i))

theorem enumeration_surjective_finset_enumeration_bijection {α : Type} {s : Finset α} {n : ℕ} {σ : Fin n → α}
    (h : (Finset.univ : Finset (Fin n)).toList.map σ = s.toList) {a : α} (ha : a ∈ s) : ∃ i, σ i = a := by
  rw [← Finset.mem_toList, ← h, List.mem_map] at ha
  obtain ⟨i, -, hi⟩ := ha
  exact ⟨i, hi⟩

end spectral_character_approximation.lattice_approximation_and_height_bounds.finset_enumeration_bijection
