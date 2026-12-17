module
public import Proofs.integrality_degree_monotone_2
public import Proofs.linear_form_nonvanishing

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations.single_map_equivalence_data.valuation_subring_approximation_4

open Matrix

theorem adjugate_matrix_mul_vector {K : Type} [CommRing K] {k : ℕ} (M : Matrix (Fin k) (Fin k) K) (r : Fin k → K) :
    r ᵥ* M.adjugate ᵥ* M = M.det • r := by
  rw [vecMul_vecMul, adjugate_mul, vecMul_smul, vecMul_one]

public theorem generalized_cramer_identity_cone_polynomials_valuations_2 : generalized_cramer_identity_cone_polynomials_valuations_3 := by
  intro K Q E _ g k A C E₀ P col hP hdiag hrank
  classical
  have height_bound_bilinear : ∀ i q, P⁻¹ * ∑ j, C (E₀ i) j * A j q = A i q := by
    intro i q
    simp only [hdiag, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [← mul_assoc, inv_mul_cancel₀ hP, one_mul]
  obtain ⟨I, hI⟩ : ∃ I, submatrix_det (fun e q => P⁻¹ * ∑ j, C e j * A j q) col I ≠ 0 := by
    by_contra h
    push_neg at h
    exact hrank.1 (funext h)
  have hI' : ((Matrix.of fun a j => C (I a) j) * Matrix.of fun j b => A j (col b)).det ≠ 0 := by
    intro h0
    apply hI
    have h : (Matrix.of fun a b => P⁻¹ * ∑ j, C (I a) j * A j (col b)) =
        P⁻¹ • ((Matrix.of fun a j => C (I a) j) * Matrix.of fun j b => A j (col b)) := by
      ext a b
      simp [Matrix.mul_apply]
    rw [submatrix_det, h, det_smul, h0, mul_zero]
  have hind : LinearIndependent K fun b : Fin k => fun j : Fin g => A j (col b) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h_chart_def : (Matrix.of fun j b => A j (col b)) *ᵥ c = 0 := by
      ext j
      have h := congrFun hc j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
      simp only [mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
      rw [← h]
      exact Finset.sum_congr rfl fun b _ => mul_comm _ _
    have h := Matrix.eq_zero_of_mulVec_eq_zero hI' (by rw [← mulVec_mulVec, h_chart_def, mulVec_zero])
    exact congrFun h
  obtain ⟨row_at_label, hrows⟩ := tangent_approximation_valuation_bounds.linear_independent_column_existence_alias K (Fin g) k _ hind
  have hinj : Function.Injective row_at_label := by
    intro a a' h
    by_contra kernel_nonzero
    exact hrows (Matrix.det_zero_of_column_eq kernel_nonzero fun i => by simp [h])
  have hk : k ≤ g := by simpa using Fintype.card_le_of_injective row_at_label hinj
  have hcard : Fintype.card {j // j ∉ Set.range row_at_label} = g - k := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin]
    congr 1
    have h := Set.card_range_of_injective hinj
    rw [Fintype.card_fin] at h
    convert h using 1
  let σ : Fin (g - k) ⊕ Fin k ≃ Fin g := (Equiv.sumComm _ _).trans ((Equiv.sumCongr (Equiv.ofInjective row_at_label hinj)
    (Fintype.equivFinOfCardEq hcard).symm).trans (Equiv.sumCompl (· ∈ Set.range row_at_label)))
  have sigma_inr_eq_sum : ∀ i, σ (.inr i) = row_at_label i := fun i => rfl
  have h_height_bound_35 : submatrix_from_sigma A col σ = (Matrix.of fun i i' => A (row_at_label i') (col i))ᵀ := by
    ext i j
    simp [submatrix_from_sigma, sigma_inr_eq_sum]
  have hμ : (submatrix_from_sigma A col σ).det ≠ 0 := by
    rw [h_height_bound_35, det_transpose]
    exact hrows
  refine ⟨hk, σ, hμ, ?_, ?_⟩
  · intro i q
    haveI : Invertible (submatrix_from_sigma A col σ) := (submatrix_from_sigma A col σ).invertibleOfIsUnitDet (isUnit_iff_ne_zero.mpr hμ)
    have hN : (Matrix.fromBlocks (submatrix_from_sigma A col σ) (Matrix.of fun s (_ : Unit) => A (σ (.inr s)) q)
        (Matrix.of fun (_ : Unit) t => A (σ (.inl i)) (col t))
        (Matrix.of fun (_ : Unit) (_ : Unit) => A (σ (.inl i)) q)).det = 0 := by
      let e : Fin k ⊕ Unit ≃ Fin (k + 1) := (Equiv.sumCongr (Equiv.refl _) finOneEquiv.symm).trans finSumFinEquiv
      let rank_bound_height_bound_monomial_system : Fin k ⊕ Unit → Fin g := Sum.elim (fun s => σ (.inr s)) fun _ => σ (.inl i)
      let cN : Fin k ⊕ Unit → Q := Sum.elim col fun _ => q
      have h0 := congrFun (hrank.2 (cN ∘ e.symm)) (E₀ ∘ rank_bound_height_bound_monomial_system ∘ e.symm)
      have hfb : Matrix.fromBlocks (submatrix_from_sigma A col σ) (Matrix.of fun s (_ : Unit) => A (σ (.inr s)) q)
          (Matrix.of fun (_ : Unit) t => A (σ (.inl i)) (col t))
          (Matrix.of fun (_ : Unit) (_ : Unit) => A (σ (.inl i)) q) = Matrix.of fun a b => A (rank_bound_height_bound_monomial_system a) (cN b) := by
        ext a b
        rcases a with a | a <;> rcases b with b | b <;> rfl
      rw [hfb, ← det_reindex_self e]
      rw [submatrix_det, Pi.zero_apply] at h0
      rw [← h0]
      congr 1
      ext a b
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply, Function.comp_apply, height_bound_bilinear]
    rw [det_fromBlocks₁₁, invOf_eq_nonsing_inv] at hN
    have h1 := (mul_eq_zero.mp hN).resolve_left hμ
    rw [det_unique] at h1
    simp only [Matrix.sub_apply, Matrix.of_apply, Matrix.mul_apply, Matrix.inv_def, Ring.inverse_eq_inv',
      Matrix.smul_apply, smul_eq_mul] at h1
    have hd := sub_eq_zero.mp h1
    rw [← Equiv.sum_comp σ, Fintype.sum_sum_type]
    simp only [cofactor_expansion_entry, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true, vecMul, dotProduct]
    rw [hd, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun s _ => ?_
    have h3 : ∑ t, A (σ (.inl i)) (col t) * ((submatrix_from_sigma A col σ).det⁻¹ * (submatrix_from_sigma A col σ).adjugate t s) =
        (submatrix_from_sigma A col σ).det⁻¹ * ∑ t, A (σ (.inl i)) (col t) * (submatrix_from_sigma A col σ).adjugate t s := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ => by ring
    rw [h3]
    field_simp
    ring
  · intro I
    set compatible_ring_hom_pair : Matrix (Fin (g - k)) (Fin k) K :=
      Matrix.of fun i s => cofactor_expansion_entry A col σ i (σ (.inr s)) / (submatrix_from_sigma A col σ).det with b_le_approximation
    set computable_and_monotone : Matrix (Fin k) (Fin (g - k)) K := Matrix.of fun a i => C (I a) (σ (.inl i)) with index_membership
    set data_structure_height_bounds_and_theta_series_approximation : Matrix (Fin k) (Fin k) K := Matrix.of fun a s => C (I a) (σ (.inr s)) with h_sum_le_height
    have h_reindex_equiv : (Matrix.of fun a b => Sum.elim (fun i j => cofactor_expansion_entry A col σ i j / (submatrix_from_sigma A col σ).det)
        (fun i => C (I i)) a (σ b)) = Matrix.fromBlocks 1 compatible_ring_hom_pair computable_and_monotone data_structure_height_bounds_and_theta_series_approximation := by
      ext a b
      rcases a with i | a <;> rcases b with i' | s
      · simp only [Matrix.of_apply, Sum.elim_inl, cofactor_expansion_entry, Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₁,
          Matrix.one_apply]
        split_ifs
        · exact div_self hμ
        · exact zero_div _
      · rfl
      · rfl
      · rfl
    have det_bound_divisibility := det_column_scaling_identity σ (cofactor_expansion_entry A col σ) (fun i => C (I i)) hμ
    rw [h_reindex_equiv, det_fromBlocks_one₁₁] at det_bound_divisibility
    have mul_inv_cancel_3 : ∀ i b, ∑ s, ((fun t => A (σ (.inl i)) (col t)) ᵥ* (submatrix_from_sigma A col σ).adjugate) s *
        A (σ (.inr s)) (col b) = (submatrix_from_sigma A col σ).det * A (σ (.inl i)) (col b) := by
      intro i b
      have h := congrFun (adjugate_matrix_mul_vector (submatrix_from_sigma A col σ) fun t => A (σ (.inl i)) (col t)) b
      simpa [vecMul, dotProduct, submatrix_from_sigma] using h
    have H_product_rule : (Matrix.of fun a b => ∑ j, C (I a) j * A j (col b)) = (data_structure_height_bounds_and_theta_series_approximation - computable_and_monotone * compatible_ring_hom_pair) * submatrix_from_sigma A col σ := by
      ext a b
      rw [Matrix.of_apply, ← Equiv.sum_comp σ, Fintype.sum_sum_type, Matrix.mul_apply]
      simp only [Matrix.sub_apply, Matrix.mul_apply, b_le_approximation, index_membership, h_sum_le_height, Matrix.of_apply, sub_mul, Finset.sum_sub_distrib]
      have v_le_bound_expr : ∑ s, (∑ i, C (I a) (σ (.inl i)) * (cofactor_expansion_entry A col σ i (σ (.inr s)) /
          (submatrix_from_sigma A col σ).det)) * submatrix_from_sigma A col σ s b = -∑ i, C (I a) (σ (.inl i)) * A (σ (.inl i)) (col b) := by
        simp only [cofactor_expansion_entry, Equiv.symm_apply_apply, Sum.elim_inr]
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have h := mul_inv_cancel_3 i b
        calc ∑ s, C (I a) (σ (.inl i)) * (-((fun t => A (σ (.inl i)) (col t)) ᵥ* (submatrix_from_sigma A col σ).adjugate) s /
              (submatrix_from_sigma A col σ).det) * submatrix_from_sigma A col σ s b =
            -(C (I a) (σ (.inl i)) / (submatrix_from_sigma A col σ).det) * ∑ s, ((fun t => A (σ (.inl i)) (col t)) ᵥ*
              (submatrix_from_sigma A col σ).adjugate) s * A (σ (.inr s)) (col b) := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun s _ => by simp only [submatrix_from_sigma, Matrix.of_apply]; ring
          _ = _ := by
              rw [h]
              field_simp
      rw [v_le_bound_expr]
      simp only [submatrix_from_sigma, Matrix.of_apply]
      ring
    rw [H_product_rule, det_mul, ← det_bound_divisibility]
    ring

end bounded_height_framework_2.gaussian_theta_transformations.single_map_equivalence_data.valuation_subring_approximation_4
