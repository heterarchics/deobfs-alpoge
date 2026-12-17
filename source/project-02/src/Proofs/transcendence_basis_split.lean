module
public import Proofs.algebraic_independence_bounding

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivation_height_main.transcendence_derivation_height
open bounded_height_framework.V.algebraic_independence_bounding

theorem transcendence_basis_algebraic_extension {E K : Type} [Field E] [Field K] [CharZero E] [CharZero K] [Algebra E K]
    [Algebra.IsAlgebraic ℚ E] {ι : Type} {x : ι → K} (h : IsTranscendenceBasis E x) : IsTranscendenceBasis ℚ x :=
  (Algebra.IsAlgebraic.isTranscendenceBasis_iff ℚ E).2 h

namespace embedded_finset_independence

variable {K : Type} [Field K] [CharZero K] {J : Type} {n : ℕ}

def sum_type_index_set (A : Finset J) (T' : Finset (Fin n)) : Set (J ⊕ Fin n) :=
  Sum.inl '' (A : Set J) ∪ Sum.inr '' (T' : Set (Fin n))

theorem sum_elim_image_eq_range_embedded_finset_independence (Y : J → K) (ξ : Fin n → K) (A : Finset J) (T' : Finset (Fin n)) :
    Sum.elim Y ξ '' sum_type_index_set A T' = Set.range (Sum.elim (fun j : A => Y j) fun t : T' => ξ t) := by
  ext z
  simp only [sum_type_index_set, Set.image_union, Set.image_image, Sum.elim_inl, Sum.elim_inr, Set.Sum.elim_range,
    Set.mem_union, Set.mem_image, Set.mem_range, Finset.mem_coe, Subtype.exists, exists_prop]

theorem algebraic_indep_on_implies_independent (Y : J → K) (ξ : Fin n → K) (A : Finset J) (T' : Finset (Fin n))
    (h : AlgebraicIndepOn ℚ (Sum.elim Y ξ) (sum_type_index_set A T')) :
    AlgebraicIndependent ℚ (Sum.elim (fun j : A => Y j) fun t : T' => ξ t) := by
  let g : A ⊕ T' → sum_type_index_set A T' := Sum.elim (fun j => ⟨Sum.inl j, Or.inl ⟨j, j.2, rfl⟩⟩)
    (fun t => ⟨Sum.inr t, Or.inr ⟨t, t.2, rfl⟩⟩)
  have hg : Function.Injective g := by
    rintro (a | a) (b | b) hab <;> have h := congrArg Subtype.val hab <;>
      simp only [g, Sum.elim_inl, Sum.elim_inr] at h
    · exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj h))
    · exact (Sum.inl_ne_inr h).elim
    · exact (Sum.inr_ne_inl h).elim
    · exact congrArg Sum.inr (Subtype.ext (Sum.inr.inj h))
  convert h.comp g hg using 1
  funext z
  rcases z with z | z <;> rfl

end embedded_finset_independence

open embedded_finset_independence in
theorem split_transcendence_basis {K : Type} [Field K] [CharZero K] {J : Type} [Fintype J] (Y : J → K) {n : ℕ}
    (ξ : Fin n → K) (T : Finset (Fin n)) (hT : IsTranscendenceBasis ℚ fun t : T => ξ t) :
    ∃ (A : Finset J) (T' : Finset (Fin n)), T' ⊆ T ∧ A.card + T'.card = T.card ∧
      IsTranscendenceBasis ℚ (Sum.elim (fun j : A => Y j) fun t : T' => ξ t) ∧
      ∀ j, IsAlgebraic (gen fun j : A => Y j) (Y j) := by
  classical
  obtain ⟨A, hA, h_a_in_span⟩ := Finset.exists_max_image
    (Finset.univ.filter fun A : Finset J => AlgebraicIndepOn ℚ (Sum.elim Y ξ) (sum_type_index_set A ∅)) Finset.card
    ⟨∅, Finset.mem_filter.2 ⟨Finset.mem_univ _, by
      simp only [sum_type_index_set, Finset.coe_empty, Set.image_empty, Set.union_empty]
      exact algebraicIndependent_empty_type⟩⟩
  have coeff_is_algebraic : AlgebraicIndepOn ℚ (Sum.elim Y ξ) (sum_type_index_set A ∅) := (Finset.mem_filter.1 hA).2
  have h_y_algebraic : ∀ j, IsAlgebraic (gen fun j : A => Y j) (Y j) := by
    intro j
    rw [gen, IntermediateField.isAlgebraic_adjoin_iff]
    have hr : Set.range (fun j : A => Y j) = Sum.elim Y ξ '' sum_type_index_set A ∅ := by
      rw [sum_elim_image_eq_range_embedded_finset_independence]; ext z; simp
    by_cases hj : j ∈ A
    · exact isAlgebraic_algebraMap (⟨Y j, Algebra.subset_adjoin ⟨⟨j, hj⟩, rfl⟩⟩ :
        Algebra.adjoin ℚ (Set.range fun j : A => Y j))
    · by_contra pred_trace
      have h_algebraic_indep : AlgebraicIndepOn ℚ (Sum.elim Y ξ) (sum_type_index_set (insert j A) ∅) := by
        have : sum_type_index_set (insert j A) (∅ : Finset (Fin n)) = insert (Sum.inl j) (sum_type_index_set A ∅) := by
          simp [sum_type_index_set, Set.image_insert_eq]
        rw [this]
        exact coeff_is_algebraic.insert (by rw [← hr]; exact pred_trace)
      have := h_a_in_span (insert j A) (Finset.mem_filter.2 ⟨Finset.mem_univ _, h_algebraic_indep⟩)
      rw [Finset.card_insert_of_notMem hj] at this
      omega
  obtain ⟨T', h_max_image_6, max_image_witness⟩ := Finset.exists_max_image
    (T.powerset.filter fun T' => AlgebraicIndepOn ℚ (Sum.elim Y ξ) (sum_type_index_set A T')) Finset.card
    ⟨∅, Finset.mem_filter.2 ⟨Finset.empty_mem_powerset _, coeff_is_algebraic⟩⟩
  obtain ⟨h_mul_eq_smul, h_transcendence_setup⟩ := Finset.mem_filter.1 h_max_image_6
  rw [Finset.mem_powerset] at h_mul_eq_smul
  have hB := algebraic_indep_on_implies_independent Y ξ A T' h_transcendence_setup
  set B := Sum.elim (fun j : A => Y j) fun t : T' => ξ t
  have halg : Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range B)) K := by
    rw [hT.isAlgebraic_iff]
    rintro ⟨t, ht⟩
    by_cases h_t_mem_t : t ∈ T'
    · exact isAlgebraic_algebraMap
        (⟨ξ t, Algebra.subset_adjoin ⟨Sum.inr ⟨t, h_t_mem_t⟩, rfl⟩⟩ : Algebra.adjoin ℚ (Set.range B))
    · by_contra pred_trace
      have h_algebraic_indep : AlgebraicIndepOn ℚ (Sum.elim Y ξ) (sum_type_index_set A (insert t T')) := by
        have : sum_type_index_set A (insert t T') = insert (Sum.inr t) (sum_type_index_set A T') := by
          simp [sum_type_index_set, Set.image_insert_eq, Set.union_insert]
        rw [this]
        exact h_transcendence_setup.insert (by rw [sum_elim_image_eq_range_embedded_finset_independence]; exact pred_trace)
      have := max_image_witness (insert t T') (Finset.mem_filter.2
        ⟨Finset.mem_powerset.2 (Finset.insert_subset ht h_mul_eq_smul), h_algebraic_indep⟩)
      rw [Finset.card_insert_of_notMem h_t_mem_t] at this
      omega
  have hbasis : IsTranscendenceBasis ℚ B := hB.isTranscendenceBasis_iff_isAlgebraic.2 halg
  have hcard := hbasis.cardinalMk_eq hT
  rw [Cardinal.mk_fintype, Cardinal.mk_fintype, Nat.cast_inj, Fintype.card_sum, Fintype.card_coe,
    Fintype.card_coe, Fintype.card_coe] at hcard
  exact ⟨A, T', h_mul_eq_smul, hcard, hbasis, h_y_algebraic⟩

end valuation_height_bounds_3.derivation_height_main.transcendence_derivation_height
