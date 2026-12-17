module

public import Proofs.twist_valuation_split
public import Proofs.block_matrix_sigma_submodule
import Proofs.triangular_map_identity

@[expose] public section

open Polynomial hiding map_map
open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant
namespace matrix_step_filtration_foundations
namespace submodule_filtration_coefficient_maps
open matroid_structure_entropy_decomposition_determinant_2.Sub finite_strict_complete_distance cocycle_rotation_degree_bounds
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

variable {U : ℕ → M.Sub Unit}

def bool_injection (U : ℕ → M.Sub Unit) : good_tuple_structure_truncated_gauge_approximation M := fun e => singletons_iInf fun j : Fin e => U j

theorem filtration_map_upper_trangular (hU : Monotone U) {e e' : ℕ} {T : Matrix (Fin e') (Fin e) K}
    (hT : ∀ (i : Fin e') (j : Fin e), (i : ℕ) < j → T i j = 0) : (bool_injection U e).map T ≤ bool_injection U e' := by
  rintro _ ⟨x, hx, rfl⟩
  refine (pi_sub_mem_iff _ _).2 fun i => ?_
  have sum : (fun _ : Unit => base_tag_true M.W T x i) = ∑ j, T i j • fun _ : Unit => x j := by
    funext u
    simp [mulVec_apply_x]
  rw [sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  rcases lt_or_ge (i : ℕ) j with h | h
  · rw [hT i j h, zero_smul]
    exact Submodule.zero_mem _
  · exact Submodule.smul_mem _ _ (hU h ((pi_sub_mem_iff _ x).1 hx j))

theorem filtration_map_truncation (hU : Monotone U) (q e : ℕ) : (bool_injection U e).map (trunc K q e) ≤ bool_injection U q :=
  filtration_map_upper_trangular hU fun _ _ h => ite_eq_right h.ne

theorem filtration_is_admissible_submodule_filtration_coefficient_maps (hU : Monotone U) : (bool_injection U).valuation_step_increment := fun α β e =>
  filtration_map_upper_trangular hU fun i j h => by simp [bidiagonal_matrix, h.ne, show (i : ℕ) ≠ j + 1 by omega]

theorem filtration_step_quotient (hU : Monotone U) (α : K) {β : K} (hβ : β ≠ 0) (e : ℕ) :
    (bool_injection U (e + 1)).reindex_T (bidiagonal_matrix α β e) = bool_injection U e := by
  refine le_antisymm ?_ (sub_map_le_iff_le_comap.1 (filtration_is_admissible_submodule_filtration_coefficient_maps hU α β e))
  refine (sub_comap_mono _ (sub_map_le_iff_le_comap.1 (filtration_map_truncation hU e (e + 1)))).trans_eq ?_
  have entry : ∀ i j : Fin e, (trunc K e (e + 1) * bidiagonal_matrix α β e) i j =
      (if (i : ℕ) = j + 1 then α else 0) + if (i : ℕ) = j then β else 0 := fun i j => by
    simp [matrix_mul_col_add_vec_eq, trunc]
  rw [sub_comap_comap]
  refine unit_diagonal_triangular_map_eq_identity (fun _ _ h => hU h) (fun i j h => ?_) fun i => by simpa [entry] using hβ
  have h' : (i : ℕ) < j := h
  simp [entry, h'.ne, show (i : ℕ) ≠ j + 1 by omega]

theorem filtration_stabilizes_at_top (hU : Monotone U) {q : ℕ} (hq : U q = ⊤) (e : ℕ) :
    bool_injection U e = (bool_injection U q).reindex_T (trunc K q e) := by
  refine le_antisymm (sub_map_le_iff_le_comap.1 (filtration_map_truncation hU q e)) fun x hx => (pi_sub_mem_iff _ x).2 fun j => ?_
  rcases lt_or_ge (j : ℕ) q with h | h
  · have coeff : base_tag_true M.W (trunc K q e) x ⟨j, h⟩ = x j := by simp [mulVec_apply_x, trunc, Fin.val_inj]
    simpa only [coeff] using (pi_sub_mem_iff _ _).1 (mem_sub_comap.1 hx)      ⟨j, h⟩
  · exact hU h (hq.ge (top_sub_contains_all _))

variable {g : Matrix (Fin 2) (Fin 2) K}

def pair_index_to_nat (g : Matrix (Fin 2) (Fin 2) K) (U : ℕ → M.Sub Unit) : good_tuple_structure_truncated_gauge_approximation M := fun e => (bool_injection U e).map (matrix_to_companion_matrix g e)

theorem twisted_filtration_stabilizes (hg : g.det ≠ 0) (hU : Monotone U) {q : ℕ} (hq : U q = ⊤) (e : ℕ) :
    pair_index_to_nat g U e = (bool_injection U q).reindex_T (truncated_inverse_product g q e) := by
  have unit := (charpoly_det_nonzero hg e).isUnit
  rw [pair_index_to_nat, sub_map_eq_comap_of_inverse_submodule_lattice_operations_2 (Matrix.mul_nonsing_inv _ unit) (Matrix.nonsing_inv_mul _ unit),
    filtration_stabilizes_at_top hU hq e, sub_comap_comap, truncated_inverse_product]

theorem mobius_function_recurrence (hg : g.det ≠ 0) (α β : K) (e : ℕ) : bidiagonal_matrix α β e * matrix_to_companion_matrix g e = matrix_to_companion_matrix g (e + 1) *
    bidiagonal_matrix ((α * g 1 1 - β * g 1 0) / g.det) ((g 0 0 * β - g 0 1 * α) / g.det) e := by
  rw [linear_product_factorization_valuations.unit_succ_mul_triv_eq_triv_mul_unit]
  congr 2 <;> field_simp <;> rw [Matrix.det_fin_two] <;> ring

theorem is_monotone_submodule_filtration_coefficient_maps (hg : g.det ≠ 0) (hU : Monotone U) : (pair_index_to_nat g U).valuation_step_increment := fun α β e => by
  rw [pair_index_to_nat, pair_index_to_nat, map_map_composition_hahn_series_coefficients_and_embeddings, mobius_function_recurrence hg, ← map_map_composition_hahn_series_coefficients_and_embeddings]
  exact sub_map_mono _ (filtration_is_admissible_submodule_filtration_coefficient_maps hU _ _ e)

theorem step_identity (hg : g.det ≠ 0) (hU : Monotone U) {α β : K} (h : g 0 0 * β - g 0 1 * α ≠ 0) (e : ℕ) :
    (pair_index_to_nat g U (e + 1)).reindex_T (bidiagonal_matrix α β e) = pair_index_to_nat g U e := by
  rw [← map_comap_id_of_invertible (charpoly_det_nonzero hg e) (reindex_T _ _), sub_comap_comap, mobius_function_recurrence hg, ← sub_comap_comap, pair_index_to_nat,
    comap_map_id_of_invertible (charpoly_det_nonzero hg _), filtration_step_quotient hU _ (div_ne_zero h hg), pair_index_to_nat]

end submodule_filtration_coefficient_maps
end matrix_step_filtration_foundations
end entropy_decomposition_determinant
