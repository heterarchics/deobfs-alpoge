module

public import Proofs.finite_sum_convex_fubini

@[expose] public section

noncomputable section
namespace spectral_character_approximation.prime_sum_bounded_measurable.rational_approximation_error_bounds
open entropy_decomposition_determinant normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds additive_combinatorics_sieve

variable {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] {K : Set X}

theorem sigma_decomposition_rational_approximation_error_bounds (h : convex_hull_like_set K) {β : Type} [Fintype β] [DecidableEq β] {σ : β → Type}
    [∀ b, Fintype (σ b)] [∀ b, DecidableEq (σ b)] (u : (Σ b, σ b) → X) (hu : ∀ k, u k ∈ K) :
    span_of_finset_pairwise Finset.univ u = span_of_finset_pairwise Finset.univ fun b => span_of_finset_pairwise Finset.univ fun α => u ⟨b, α⟩ := by
  have key : ∀ t : Finset β, span_of_finset_pairwise (t.sigma fun _ => Finset.univ) u =
      span_of_finset_pairwise t fun b => span_of_finset_pairwise Finset.univ fun α => u ⟨b, α⟩ := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      have he : (∅ : Finset β).sigma (fun b => (Finset.univ : Finset (σ b))) = ∅ := by ext x; simp
      rw [he, finite_sum_empty_eq_zero, finite_sum_empty_eq_zero]
    | @insert b t hb ih =>
      have hsplit : (insert b t).sigma (fun _ => (Finset.univ : Finset (σ _))) =
          (Finset.univ : Finset (σ b)).map (Function.Embedding.sigmaMk b) ∪
            t.sigma fun _ => Finset.univ := by
        ext ⟨a, α⟩
        simp only [Finset.mem_union, Finset.mem_sigma, Finset.mem_insert, Finset.mem_univ, and_true,
          Finset.mem_map, Function.Embedding.sigmaMk_apply, true_and]
        constructor
        · rintro (rfl | ha)
          · exact Or.inl ⟨α, rfl⟩
          · exact Or.inr ha
        · rintro (⟨x, hx⟩ | ha)
          · exact Or.inl (congrArg Sigma.fst hx).symm
          · exact Or.inr ha
      have hd : Disjoint ((Finset.univ : Finset (σ b)).map (Function.Embedding.sigmaMk b))
          (t.sigma fun _ => Finset.univ) := by
        rw [Finset.disjoint_left]
        rintro ⟨a, α⟩ h1 h2
        obtain ⟨x, -, hx⟩ := Finset.mem_map.mp h1
        have hab : b = a := congrArg Sigma.fst hx
        rw [Finset.mem_sigma] at h2
        exact hb (hab ▸ h2.1)
      rw [hsplit, finite_sum_disjoint_union_additive_combinatorics_sieve_3 h hd (fun k _ => hu k), ih,
        finite_sum_embedding_map h _ _ (fun k _ => hu k),
        independent_sum_insert h hb (fun j _ => cone_sum_in_cone h _ fun α _ => hu ⟨j, α⟩)]
      rfl
  rw [← key Finset.univ, Finset.univ_sigma_univ]

end spectral_character_approximation.prime_sum_bounded_measurable.rational_approximation_error_bounds
