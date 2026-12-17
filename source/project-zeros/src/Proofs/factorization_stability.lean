module

public import Proofs.zmod_lift_equidistribution
public import Proofs.zmod_sieve_equidistribution
public import Proofs.capped_weight_step_function

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_equidistribution.step_function_inner_product

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter spectral_character_approximation.matrix_word_data spectral_character_approximation.sieve_equidistribution

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

theorem factorization_stability {Γ : Type} [Fintype Γ] {Θ : Type} (X : product_finite_type → Γ) (hX : uniform_random_variable X) (g : ℕ → Γ → Θ)
    (hg : ∀ i j, i ≤ j → ∀ a b, g j a = g j b → g i a = g i b) :
    ∃ 𝒦 : Set w.A.M.F, convex_hull_like_set 𝒦 ∧ ∀ i, kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => g i (X o)) ∈ 𝒦 := by
  obtain ⟨I, hI⟩ := hX.1
  set Y : ℕ → tree_node_tree_pullback_submodule pair_index_type_entropy_decomposition_determinant := fun i => Setoid.ker fun o => g i (X o) with hY
  have hon : ∀ i, (Y i).is_pull_family I := by
    intro i
    rw [tree_node_tree_pullback_submodule.is_pull_family, Setoid.le_def]
    intro ω ω' h
    show g i (X ω) = g i (X ω')
    congr 1
    exact hI fun m hm => congrFun h ⟨m, hm⟩
  have anti : Antitone Y := by
    intro i j hij
    rw [Setoid.le_def]
    intro ω ω' h
    exact hg i j hij _ _ h
  have : Finite (Setoid Γ) :=
    Finite.of_injective (fun s : Setoid Γ => s.r) fun a b h => by cases a; cases b; cases h; rfl
  have hfin : (Set.range Y).Finite := by
    refine (Set.finite_range fun s : Setoid Γ => Setoid.comap X s).subset ?_
    rintro _ ⟨i, rfl⟩
    exact ⟨Setoid.ker (g i), Setoid.ext fun a b => Iff.rfl⟩
  obtain ⟨m, hm⟩ := hfin.exists_minimal (Set.range_nonempty Y)
  obtain ⟨n, hn⟩ := hm.prop
  have stab_u_alpha : ∀ i, n ≤ i → Y i = Y n := fun i hi =>
    le_antisymm (anti hi) (hn ▸ hm.2 ⟨i, rfl⟩ (hn ▸ anti hi))
  obtain ⟨𝒦, cone_indep_bounds, hmem⟩ := exists_compact_containing_staircase w.A.toadmissible_structure_entropy_decomposition_determinant hon anti stab_u_alpha
  exact ⟨𝒦, cone_indep_bounds, fun i => hmem i⟩

end spectral_character_approximation.sieve_equidistribution.step_function_inner_product
