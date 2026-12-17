module
public import Proofs.schwarz_lemma_approximation

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open Matrix Finset

variable {R : Type} [CommRing R] {n s : ℕ}

theorem comb_index_strictly_monotone (I : Fin (n.choose s)) : StrictMono (index_to_s_subset n s I) := by
  unfold index_to_s_subset
  exact (Finset.orderEmbOfFin _ _).strictMono

theorem combinatorial_embedding_range (I : Fin (n.choose s)) :
    Set.range (index_to_s_subset n s I) = (((equiv_s_subsets_to_fin n s).symm I).1 : Set (Fin n)) := by
  unfold index_to_s_subset
  exact Finset.range_orderEmbOfFin _ _

theorem cauchy_binet_formula_height_and_lattice_definitions (A : Matrix (Fin s) (Fin n) R) (B : Matrix (Fin n) (Fin s) R) :
    (A * B).det = ∑ r : Fin s → Fin n, (∏ i, A i (r i)) * (B.submatrix r id).det := by
  rw [← det_transpose, transpose_mul, det_apply']
  simp only [mul_apply, transpose_apply, prod_univ_sum, Fintype.piFinset_univ, mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← det_transpose, det_apply', mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [transpose_apply, submatrix_apply, id, prod_mul_distrib]
  ring

theorem submatrix_det_zero_noninjective (B : Matrix (Fin n) (Fin s) R)
    {r : Fin s → Fin n} (h : ¬ Function.Injective r) : (B.submatrix r id).det = 0 := by
  simp only [Function.Injective, not_forall] at h
  obtain ⟨i, j, hij, kernel_nonzero⟩ := h
  exact det_zero_of_row_eq kernel_nonzero (by funext k; simp [hij])

theorem cauchy_binet_formula_perm (A : Matrix (Fin s) (Fin n) R) (B : Matrix (Fin n) (Fin s) R)
    (f : Fin s → Fin n) :
    ∑ σ : Equiv.Perm (Fin s), (∏ i, A i (f (σ i))) * (B.submatrix (f ∘ σ) id).det =
      (A.submatrix id f).det * (B.submatrix f id).det := by
  have hs : ∀ σ : Equiv.Perm (Fin s), (B.submatrix (f ∘ σ) id).det =
      Equiv.Perm.sign σ * (B.submatrix f id).det := by
    intro σ
    rw [← det_permute σ (B.submatrix f id), submatrix_submatrix]
    rfl
  have hA : (A.submatrix id f).det =
      ∑ σ : Equiv.Perm (Fin s), ((Equiv.Perm.sign σ : ℤ) : R) * ∏ i, A i (f (σ i)) := by
    rw [← det_transpose, det_apply']
    rfl
  simp only [hs]
  rw [hA, sum_mul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  ring

theorem injection_comb_perm_composition :
    Function.Injective (fun p : Fin (n.choose s) × Equiv.Perm (Fin s) => index_to_s_subset n s p.1 ∘ p.2) := by
  rintro ⟨I, σ⟩ ⟨J, τ⟩ h
  simp only at h
  have hr : Set.range (index_to_s_subset n s I) = Set.range (index_to_s_subset n s J) := by
    rw [← σ.surjective.range_comp (index_to_s_subset n s I), ← τ.surjective.range_comp (index_to_s_subset n s J), h]
  have hIJ : I = J := by
    apply (equiv_s_subsets_to_fin n s).symm.injective
    rw [combinatorial_embedding_range, combinatorial_embedding_range] at hr
    exact Subtype.ext (by exact_mod_cast hr)
  subst hIJ
  have hst : σ = τ := by
    ext i
    have hi := congrFun h i
    simp only [Function.comp] at hi
    exact congrArg Fin.val ((comb_index_strictly_monotone I).injective hi)
  subst hst
  rfl

theorem surjection_comb_perm_decomposition {r : Fin s → Fin n} (hr : Function.Injective r) :
    ∃ p : Fin (n.choose s) × Equiv.Perm (Fin s), index_to_s_subset n s p.1 ∘ p.2 = r := by
  classical
  have hc : (Finset.univ.image r).card = s := by
    rw [card_image_of_injective _ hr, card_univ, Fintype.card_fin]
  obtain ⟨I, hI⟩ : ∃ I, (equiv_s_subsets_to_fin n s).symm I = ⟨Finset.univ.image r, hc⟩ :=
    ⟨_, Equiv.symm_apply_apply _ _⟩
  have hmem : ∀ i, ∃ j, index_to_s_subset n s I j = r i := by
    intro i
    have hri : r i ∈ Set.range (index_to_s_subset n s I) := by
      rw [combinatorial_embedding_range, hI]
      simp
    exact hri
  choose τ hτ using hmem
  have hτi : Function.Injective τ := by
    intro i j hij
    apply hr
    rw [← hτ i, ← hτ j, hij]
  exact ⟨(I, Equiv.ofBijective τ (Finite.injective_iff_bijective.mp hτi)), funext fun i => hτ i⟩

theorem cauchy_binet_matrix_product (A : Matrix (Fin s) (Fin n) R) (B : Matrix (Fin n) (Fin s) R) :
    (A * B).det = ∑ I : Fin (n.choose s),
      (A.submatrix id (index_to_s_subset n s I)).det * (B.submatrix (index_to_s_subset n s I) id).det := by
  rw [cauchy_binet_formula_height_and_lattice_definitions]
  symm
  calc ∑ I : Fin (n.choose s),
        (A.submatrix id (index_to_s_subset n s I)).det * (B.submatrix (index_to_s_subset n s I) id).det
      = ∑ I : Fin (n.choose s), ∑ σ : Equiv.Perm (Fin s),
          (∏ i, A i ((index_to_s_subset n s I ∘ σ) i)) * (B.submatrix (index_to_s_subset n s I ∘ σ) id).det := by
        refine Finset.sum_congr rfl fun I _ => ?_
        rw [← cauchy_binet_formula_perm A B (index_to_s_subset n s I)]
        rfl
    _ = ∑ p : Fin (n.choose s) × Equiv.Perm (Fin s),
          (∏ i, A i ((index_to_s_subset n s p.1 ∘ p.2) i)) * (B.submatrix (index_to_s_subset n s p.1 ∘ p.2) id).det := by
        rw [Fintype.sum_prod_type]
    _ = ∑ r : Fin s → Fin n, (∏ i, A i (r i)) * (B.submatrix r id).det := by
        refine Fintype.sum_of_injective _ injection_comb_perm_composition _ _ (fun r hr => ?_) (fun p => rfl)
        by_cases hi : Function.Injective r
        · obtain ⟨p, hp⟩ := surjection_comb_perm_decomposition hi
          exact absurd ⟨p, hp⟩ hr
        · rw [submatrix_det_zero_noninjective B hi, mul_zero]

theorem minors_mul_multiplicative (M N : Matrix (Fin n) (Fin n) R) :
    compound_matrix s (M * N) = compound_matrix s M * compound_matrix s N := by
  ext I J
  simp only [compound_matrix, mul_apply]
  rw [submatrix_mul M N _ id _ Function.bijective_id, cauchy_binet_matrix_product]
  simp only [submatrix_submatrix, Function.comp_id, Function.id_comp]

theorem minors_identity_is_one : compound_matrix s (1 : Matrix (Fin n) (Fin n) R) = 1 := by
  classical
  ext I J
  simp only [compound_matrix]
  by_cases h : I = J
  · subst h
    have h1 : (1 : Matrix (Fin n) (Fin n) R).submatrix (index_to_s_subset n s I) (index_to_s_subset n s I) = 1 := by
      ext a b
      simp [one_apply, (comb_index_strictly_monotone I).injective.eq_iff]
    rw [h1, det_one, one_apply_eq]
  · rw [one_apply_ne h]
    have hsub : ¬ Set.range (index_to_s_subset n s I) ⊆ Set.range (index_to_s_subset n s J) := by
      intro hs
      rw [combinatorial_embedding_range, combinatorial_embedding_range, Finset.coe_subset] at hs
      apply h
      apply (equiv_s_subsets_to_fin n s).symm.injective
      exact Subtype.ext (Finset.eq_of_subset_of_card_le hs
        (((equiv_s_subsets_to_fin n s).symm J).2.trans ((equiv_s_subsets_to_fin n s).symm I).2.symm).le)
    obtain ⟨_, ⟨a, rfl⟩, ha⟩ := Set.not_subset.mp hsub
    apply det_eq_zero_of_row_eq_zero a
    intro b
    simp only [submatrix_apply]
    exact one_apply_ne fun hab => ha ⟨b, hab.symm⟩

theorem minors_map_vector_compat (M : Matrix (Fin n) (Fin n) R) (u : Fin s → Fin n → R) :
    max_minors_matrix (fun b => M *ᵥ u b) = compound_matrix s M *ᵥ max_minors_matrix u := by
  funext I
  have key : max_minors_matrix (fun b => M *ᵥ u b) I =
      (M.submatrix (index_to_s_subset n s I) id * Matrix.of fun i b => u b i).det := by
    simp only [max_minors_matrix]
    congr 1
  rw [key, cauchy_binet_matrix_product]
  simp only [mulVec, dotProduct]
  refine Finset.sum_congr rfl fun J _ => ?_
  simp only [compound_matrix, max_minors_matrix, submatrix_submatrix, Function.comp_id, Function.id_comp]
  rfl

theorem determinant_map_is_multiplicative : determinant_map_multiplicative := fun _ _ _ _ M N =>
  ⟨minors_mul_multiplicative M N, minors_identity_is_one, fun u => minors_map_vector_compat M u⟩

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
