module

public import Proofs.degree_truncation_shift
public import Proofs.submodule_height_bounds
import Proofs.empty_module_10

@[expose] public section

open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant
namespace eisenstein_lattice_construction
open adelic_structure matroid_structure_entropy_decomposition_determinant_2.Sub Matrix
variable {A : adelic_structure} (d : entropy_structure A) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {Γ : A.M.Sub ι} {S : A.M.Sub κ} (r : Matrix κ ι ℤ)

omit [Fintype ι] [Fintype κ] [DecidableEq ι] in
theorem fromCols_rational_map_commutes : matrix_map_int_to_ring ℚ (fromCols r (1 : Matrix κ κ ℤ)) = fromCols (matrix_map_int_to_ring ℚ r) 1 := by
  ext k (i | i) <;> simp [one_apply]

omit [Fintype ι] [Fintype κ] [DecidableEq κ] in
theorem fromCols_zero_rational_map_commutes : matrix_map_int_to_ring ℚ (fromCols (1 : Matrix ι ι ℤ) (0 : Matrix ι κ ℤ)) = fromCols 1 0 := by
  ext k (i | i) <;> simp [one_apply]

theorem unit_graph_submodule (Γ : A.M.Sub ι) (S : A.M.Sub κ) :
    mapped_sub (fromCols (1 : Matrix ι ι ℤ) (0 : Matrix ι κ ℤ)) (psi_bot_comap (fromCols r (1 : Matrix κ κ ℤ)) (sub_equiv_congr Γ S)) =
               Γ ⊓ S.reindex_T (matrix_map_int_to_ring ℚ r) ∧
      psi_bot_comap (fromCols (1 : Matrix ι ι ℤ) (0 : Matrix ι κ ℤ)) (psi_bot_comap (fromCols r (1 : Matrix κ κ ℤ)) (sub_equiv_congr Γ S)) = ⊥ := by
  have mem_iff_zero_ht : ∀ {x}, x ∈ (psi_bot_comap (fromCols r (1 : Matrix κ κ ℤ)) (sub_equiv_congr Γ S)).1 ↔
      ((fun i => x (.inl i)) ∈ Γ.1 ∧ (fun k => x (.inr k)) ∈ S.1) ∧
        base_tag_true A.M.W (matrix_map_int_to_ring ℚ r) (fun i => x (.inl i)) = -fun k => x (.inr k) := by
    intro x
    simp only [psi_bot_comap, fromCols_rational_map_commutes, mem_submodule_inf_iff, mem_sub_sup, mem_sub_comap, mem_submodule_bot_iff, matrix_toLin_fromCols, mulVec_one_x,
      eq_neg_iff_add_eq_zero]
  have fst : ∀ x, base_tag_true A.M.W (matrix_map_int_to_ring ℚ (fromCols (1 : Matrix ι ι ℤ) (0 : Matrix ι κ ℤ))) x = fun i => x (.inl i) :=
    fun x => by rw [fromCols_zero_rational_map_commutes, matrix_toLin_fromCols, mulVec_one_x, mulVec_zero_2, add_zero]
  refine ⟨sub_ext_iff_mem fun y => ⟨?_, fun hy => ?_⟩, le_bot_iff.1 fun x hx => mem_submodule_bot_iff.2 ?_⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨⟨h₁, h₂⟩, e⟩ := mem_iff_zero_ht.1 hx
    rw [fst]
    exact ⟨h₁, mem_sub_comap.2 (e ▸ S.1.neg_mem h₂)⟩
  · exact ⟨Sum.elim y (-base_tag_true A.M.W (matrix_map_int_to_ring ℚ r) y), mem_iff_zero_ht.2 ⟨⟨hy.1, S.1.neg_mem hy.2⟩, (neg_neg _).symm⟩, fst _⟩
  · have h₁ : (fun i => x (.inl i)) = 0 := fst x ▸ mem_submodule_bot_iff.1 (mem_sub_comap.1 hx.2)
    have h₂ := (mem_iff_zero_ht.1 hx.1).2
    rw [h₁, LinearMap.map_zero, zero_eq_neg] at h₂
    funext k
    cases k
    exacts [congrFun h₁ _, congrFun h₂ _]

theorem rank_additivity_implies_top (h : finite_strict_complete_distance.log_cubed_bound Γ + finite_strict_complete_distance.log_cubed_bound S = finite_strict_complete_distance.log_cubed_bound (Γ ⊓ S.reindex_T (matrix_map_int_to_ring ℚ r)) + Fintype.card κ) :
    mapped_sub (fromCols r (1 : Matrix κ κ ℤ)) (sub_equiv_congr Γ S) = ⊤ := by
  have h₁ := finite_strict_complete_distance.entropy_map_add_comap (matrix_map_int_to_ring ℚ (fromCols r (1 : Matrix κ κ ℤ))) (sub_equiv_congr Γ S)
  have h₂ := finite_strict_complete_distance.entropy_map_add_comap (matrix_map_int_to_ring ℚ (fromCols (1 : Matrix ι ι ℤ) (0 : Matrix ι κ ℤ)))
    (psi_bot_comap (fromCols r (1 : Matrix κ κ ℤ)) (sub_equiv_congr Γ S))
  have e₁ := congrArg finite_strict_complete_distance.log_cubed_bound (unit_graph_submodule r Γ S).1
  have e₂ := congrArg finite_strict_complete_distance.log_cubed_bound (unit_graph_submodule r Γ S).2
  rw [finite_strict_complete_distance.val_bot_eq_zero_matroid_filtration_valuation] at e₂
  rw [finite_strict_complete_distance.entropy_of_sum_add] at h₁
  refine finite_strict_complete_distance.rank_antisymm_matroid_filtration_valuation_2 le_top ?_
  rw [finite_strict_complete_distance.val_top_formula, A.mass]
  linarith

theorem height_inequality_with_prime_sum (ν : geometric_data A) (hΓ : A.sub_module_closure_inductive Γ) (hS : A.sub_module_closure_inductive S)
    (top : mapped_sub (fromCols r (1 : Matrix κ κ ℤ)) (sub_equiv_congr Γ S) = ⊤) (s : Finset Nat.Primes) (hs : Disjoint s ν.supp)
    {q : ℚ} (hq : 0 < q) :
    d.degree_plus_weighted_log ν Γ + d.degree_plus_weighted_log ν S + ∑ ℓ ∈ s, Real.log ℓ * A.local_relative_measure ℓ (fromCols r (1 : Matrix κ κ ℤ)) (sub_equiv_congr Γ S) +
        finite_strict_complete_distance.log_cubed_bound S * Real.log q - d.entropy_adjusted_by_matrix (sub_equiv_congr Γ S) (fromCols (matrix_map_int_to_ring ℚ r) (q • 1)) -
        entropy_bound_m (Fintype.card ι + Fintype.card κ) ≤ d.degree_plus_weighted_log ν (Γ ⊓ S.reindex_T (matrix_map_int_to_ring ℚ r)) := by
  have hsum := vanishing_product hΓ hS
  have hK := vanishing_integer_map (fromCols r (1 : Matrix κ κ ℤ)) hsum
  have h₁ := d.height_lower_bound_height_and_prime_bounds ν (fromCols r (1 : Matrix κ κ ℤ)) hsum s hs
  have h₂ := d.height_lower_bound_height_and_prime_bounds ν (fromCols (1 : Matrix ι ι ℤ) (0 : Matrix ι κ ℤ)) hK ∅ (Finset.disjoint_empty_left _)
  have scale := d.dist_column_scaling_identity hΓ hS (matrix_map_int_to_ring ℚ r) (1 : Matrix κ κ ℚ) hq.ne'
  have cut := d.determinant_column_bound (vanishing_inter hsum (vanishing_map_backward (fromCols (matrix_map_int_to_ring ℚ r) (q • (1 : Matrix κ κ ℚ))) bot_vanishing))
  rw [top, d.degree_top_eq_zero_height_and_prime_bounds_3, d.degree_additive_height_and_prime_bounds ν hΓ hS, ← d.degree_coe_int_eq hsum, fromCols_rational_map_commutes] at h₁
  rw [(unit_graph_submodule r Γ S).1, (unit_graph_submodule r Γ S).2, d.degree_bot_eq_zero_height_and_prime_bounds_3, Finset.sum_empty, ← d.degree_coe_int_eq hK, fromCols_zero_rational_map_commutes] at h₂
  rw [matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_one, abs_of_pos (Rat.cast_pos.2 hq), ← fromCols_rational_map_commutes] at scale
  rw [← fromCols_rational_map_commutes] at h₁
  linarith

end eisenstein_lattice_construction
end entropy_decomposition_determinant
