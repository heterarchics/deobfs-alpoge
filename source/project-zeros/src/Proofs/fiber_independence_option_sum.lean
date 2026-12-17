module

public import Proofs.product_pairwise_distance
public import Proofs.independent_sum_decompose

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.option_indexed_independence_and_orthogonality
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve L}

theorem value_independence {ν : Type} [Fintype ν] [DecidableEq ν] {Γ : ν → Type} [∀ i, Fintype (Γ i)]
    {X : ∀ i, product_finite_type → Γ i} (hX : uniform_random_variable (fun o i => X i o)) (i : ν) : uniform_random_variable (X i) :=
  (indep_pi_iff.mp hX).1 i

theorem option_indexed_sum_decomposition {ι : Type} [Fintype ι] [DecidableEq ι] {Γ : Option ι → Type} [∀ i, Fintype (Γ i)]
    {X : ∀ i, product_finite_type → Γ i} (hX : uniform_random_variable (fun o i => X i o)) (y : Option ι → w.W.M.F) (hy : ∀ i, is_nonpositive_on_special_set (y i))
    (hf : ∀ i, stabilizer_of_coloring (X i) (y i)) :
    span_of_finset_pairwise Finset.univ y = y none ⊞₂ span_of_finset_pairwise Finset.univ (fun i => y (some i)) :=
  spectral_character_approximation.sieve_data_structure_spectral_character_approximation.option_indexed_sum_decomposition hX y hy hf

theorem orthogonality_of_option_indexed_family {ι : Type} [Fintype ι] [DecidableEq ι] {Γ : Option ι → Type} [∀ i, Fintype (Γ i)]
    {X : ∀ i, product_finite_type → Γ i} (hX : uniform_random_variable (fun o i => X i o)) (y y' : Option ι → w.W.M.F) (hy : ∀ i, is_nonpositive_on_special_set (y i))
    (hy' : ∀ i, is_nonpositive_on_special_set (y' i)) (hf : ∀ i, stabilizer_of_coloring (X i) (y i)) (hf' : ∀ i, stabilizer_of_coloring (X i) (y' i)) :
    inner_product_form (y none) (span_of_finset_pairwise Finset.univ fun i => y' (some i)) = 0 := by
  have h0 : is_nonpositive_on_special_set (0 : w.W.M.F) := fun p _ => by simp
  let u : Option ι → w.W.M.F := fun i => Option.elim i (y none) fun _ => 0
  let u' : Option ι → w.W.M.F := fun i => Option.elim i 0 fun j => y' (some j)
  have h_is_unit_4 : ∀ i, is_nonpositive_on_special_set (u i) := by
    intro i; rcases i with _ | j
    · exact hy none
    · exact h0
  have derivation_const : ∀ i, is_nonpositive_on_special_set (u' i) := by
    intro i; rcases i with _ | j
    · exact h0
    · exact hy' (some j)
  have huf : ∀ i, stabilizer_of_coloring (X i) (u i) := by
    intro i; rcases i with _ | j
    · exact hf none
    · exact fun g _ => smul_zero_eq_zero_indexed_family_kernel_3 g
  have h_stabilizer_fixed_9 : ∀ i, stabilizer_of_coloring (X i) (u' i) := by
    intro i; rcases i with _ | j
    · exact fun g _ => smul_zero_eq_zero_indexed_family_kernel_3 g
    · exact hf' (some j)
  have hb : span_of_finset_pairwise Finset.univ u = y none :=
    modular_pair_constructions.finprod_single (Finset.mem_univ none) fun i _ hi => by
      rcases i with _ | j
      · exact absurd rfl hi
      · rfl
  have hb' : span_of_finset_pairwise Finset.univ u' = span_of_finset_pairwise Finset.univ fun i => y' (some i) := by
    rw [spectral_character_approximation.sieve_data_structure_spectral_character_approximation.option_indexed_sum_decomposition hX u' derivation_const h_stabilizer_fixed_9]
    show (0 : w.W.M.F) ⊞₂ span_of_finset_pairwise Finset.univ (fun i => y' (some i)) = _
    simp
  have key := spectral_character_approximation.sieve_data_structure_spectral_character_approximation.pairing_with_sum hX u u' h_is_unit_4 derivation_const huf h_stabilizer_fixed_9
  rw [hb, hb'] at key
  rw [key]
  refine Finset.sum_eq_zero fun i _ => ?_
  rcases i with _ | j
  · show inner_product_form (y none) 0 = 0
    simp
  · show inner_product_form 0 (y' (some j)) = 0
    simp

end spectral_character_approximation.main_structure_spectral_character_approximation.option_indexed_independence_and_orthogonality

end
