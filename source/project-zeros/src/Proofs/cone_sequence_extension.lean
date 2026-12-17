module
public import Proofs.independent_sequence_convergence
public import Proofs.equidistribution_relabeling
public import Proofs.independence_factorization
public import Proofs.independent_family_props

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve.Cone.cone_truncation_and_extension
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds

theorem cone_sequence_extension {Γ : Type} [Fintype Γ] [Nonempty Γ] {E : product_finite_type → Γ} (hE : uniform_random_variable E) :
    ∃ true_side_finset : ℕ → product_finite_type → Γ, true_side_finset 0 = E ∧ sc_butterfly_convolution.independent_sequence true_side_finset := by
  classical
  obtain ⟨I₀, hI₀⟩ := hE.1
  have fr := fun I : Finset pair_index_type_entropy_decomposition_determinant => iterated_step.exists_independent_complement Γ I
  choose F J hdisj hunif not_indep_x using fr
  let acc : ℕ → Finset pair_index_type_entropy_decomposition_determinant := fun k => Nat.rec I₀ (fun _ A => A ∪ J A) k
  let true_side_finset : ℕ → product_finite_type → Γ := fun k => Nat.casesOn k E fun k => F (acc k)
  let Js : ℕ → Finset pair_index_type_entropy_decomposition_determinant := fun k => Nat.casesOn k I₀ fun k => J (acc k)
  have hsub : ∀ k, Js k ⊆ acc k := by
    intro k
    cases k with
    | zero => exact subset_rfl
    | succ k => exact Finset.subset_union_right
  have hmono : Monotone acc := monotone_nat_of_le_succ fun k => Finset.subset_union_left
  have hlt : ∀ i j, i < j → Disjoint (Js i) (Js j) := by
    intro i j hij
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    exact Disjoint.mono_left ((hsub i).trans (hmono (Nat.le_of_lt_succ hij))) (hdisj (acc k))
  have hd : ∀ k, DependsOn (true_side_finset k) {x | x ∈ Js k} := by
    intro k
    cases k with
    | zero => exact hI₀
    | succ k => exact not_indep_x (acc k)
  have hu : ∀ k, uniform_random_variable (true_side_finset k) := by
    intro k
    cases k with
    | zero => exact hE
    | succ k => exact hunif (acc k)
  refine ⟨true_side_finset, rfl, ?_⟩
  intro σ _ _ i
  refine indep_pi_iff.2 ⟨fun α => hu (i α),
    independent_family_measure.mutually_indep_of_disjoint_supports (I := fun α => Js (i α)) (fun α => hd (i α)) ?_⟩
  intro α β hαβ
  rcases lt_or_gt_of_ne (i.injective.ne hαβ) with h | h
  · exact hlt _ _ h
  · exact (hlt _ _ h).symm

end additive_combinatorics_sieve.Cone.cone_truncation_and_extension
