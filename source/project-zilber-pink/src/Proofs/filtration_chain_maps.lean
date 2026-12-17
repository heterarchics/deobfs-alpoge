module
public import Proofs.bidiagonal_valuation_decomp
public import Proofs.product_bound_cocycles
import Proofs.lower_triangular_identity

@[expose] public section

open Polynomial hiding map_map
open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant
namespace matrix_step_filtration_foundations
namespace submodule_filtration_coefficient_maps
open matroid_structure_entropy_decomposition_determinant_4.Sub finite_strict_complete_distance cocycle_rotation_degree_bounds
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

variable {U : ℕ → M.Sub Unit}

def sigma_w_bound (U : ℕ → M.Sub Unit) : compatible_family_truncated_gauge_approximation M := fun e => singletons_iInf fun j : Fin e => U j

theorem upper_triangular_map_le (hU : Monotone U) {e e' : ℕ} {T : Matrix (Fin e') (Fin e) K}
    (hT : ∀ (i : Fin e') (j : Fin e), (i : ℕ) < j → T i j = 0) : (sigma_w_bound U e).map T ≤ sigma_w_bound U e' := by
  rintro _ ⟨x, hx, rfl⟩
  refine (pi_mem_iff_forall _ _).2 fun i => ?_
  rw [show (fun _ : Unit => multiplicative_action_instance M.W T x i) = ∑ j, T i j • fun _ : Unit => x j by funext; simp [multiplicative_action_instance]]
  refine Submodule.sum_mem _ fun j _ => (lt_or_ge (i : ℕ) j).elim (fun h => by simp [hT i j h]) fun h => ?_
  exact Submodule.smul_mem _ _ (hU h ((pi_mem_iff_forall _ x).1 hx j))

theorem truncation_map_le (hU : Monotone U) (q e : ℕ) : (sigma_w_bound U e).map (trunc K q e) ≤ sigma_w_bound U q := 
  upper_triangular_map_le hU fun _ _ h => by simp [trunc, h.ne]

theorem monotone_filtration_property (hU : Monotone U) : (sigma_w_bound U).is_stable_under_polynomials := fun _ _ _ =>
  upper_triangular_map_le hU fun i j h => by simp [bidiagonal_matrix, h.ne, show (i : ℕ) ≠ j + 1 by omega]

theorem step_map_identity_submodule_filtration_coefficient_maps (hU : Monotone U) (α : K) {β : K} (hβ : β ≠ 0) (e : ℕ) :
    (sigma_w_bound U (e + 1)).preimage_2 (bidiagonal_matrix α β e) = sigma_w_bound U e := by
  refine le_antisymm (fun x hx => ?_) (map_le_iff_le_comap_2.1 (monotone_filtration_property hU α β e))
  refine (lower_triangular_invertible_map_is_identity (T := .of fun i j : Fin e => bidiagonal_matrix α β e i.castSucc j) (fun _ _ h => hU h)
    (fun i j h => by simp [bidiagonal_matrix, Fin.val_ne_of_ne h.ne, show (i : ℕ) ≠ j + 1 by omega])
      fun i => by simp [bidiagonal_matrix, hβ]).le <| (pi_mem_iff_forall _ _).2 fun i => (pi_mem_iff_forall _ _).1 hx i.castSucc

theorem truncation_at_top (hU : Monotone U) {q : ℕ} (hq : U q = ⊤) (e : ℕ) :
    sigma_w_bound U e = (sigma_w_bound U q).preimage_2 (trunc K q e) := by
  refine le_antisymm (map_le_iff_le_comap_2.1 (truncation_map_le hU q e)) fun x hx => (pi_mem_iff_forall _ _).2 fun j => ?_
  by_cases h : (j : ℕ) < q
  · simpa [mulVec_apply_x, trunc, Fin.val_inj] using (pi_mem_iff_forall _ _).1 hx ⟨j, h⟩
  · simp [top_le_iff.1 (hq ▸ hU (not_lt.1 h))]

private theorem invertible_matrix_map_eq_preimage {n : ℕ} {F : Matrix (Fin n) (Fin n) K} (hF : IsUnit F.det) (A : M.Sub (Fin n)) :
    A.map F = A.preimage_2 F⁻¹ := sub_map_eq_comap_of_inverse_submodule_lattice_operations_3 (F.mul_nonsing_inv hF) (F.nonsing_inv_mul hF) A

variable {g : Matrix (Fin 2) (Fin 2) K}

def negated_fin_embedding (g : Matrix (Fin 2) (Fin 2) K) (U : ℕ → M.Sub Unit) : compatible_family_truncated_gauge_approximation M := fun e => (sigma_w_bound U e).map (left_J_negation g e)

theorem transformed_filtration_truncation (hg : g.det ≠ 0) (hU : Monotone U) {q : ℕ} (hq : U q = ⊤) (e : ℕ) :
    negated_fin_embedding g U e = (sigma_w_bound U q).preimage_2 (trunc_times_inverse g q e) := by
  dsimp only [negated_fin_embedding]
  rw [invertible_matrix_map_eq_preimage (isUnit_iff_ne_zero.2 (matrix_map_det_nonzero hg e)), truncation_at_top hU hq e, sub_comap_compose]; rfl

theorem step_transform_cocycle (hg : g.det ≠ 0) (α β : K) (e : ℕ) : bidiagonal_matrix α β e * left_J_negation g e = left_J_negation g (e + 1) *
    bidiagonal_matrix ((α * g 1 1 - β * g 1 0) / g.det) ((g 0 0 * β - g 0 1 * α) / g.det) e := by
  set a := (α * g 1 1 - β * g 1 0) / g.det
  set b := (g 0 0 * β - g 0 1 * α) / g.det
  have hL : C α * X + C β = matrix_row_to_poly g 0 * C a + matrix_row_to_poly g 1 * C b := by
    obtain ⟨h1, h2⟩ : a * g 0 0 + b * g 1 0 = α ∧ a * g 0 1 + b * g 1 1 = β := by
      constructor <;> (simp only [a, b]; field_simp; rw [Matrix.det_fin_two]; ring)
    rw [← h1, ← h2]
    simp only [matrix_row_to_poly, map_add, map_mul]
    ring
  ext i j
  rw [linear_poly_trunc_eq, show left_J_negation g e = growth_from_cols _ e from rfl, trunc_mul_coeff_compat _ (matrix_poly_degree_bound g)]
  have hm (k : Fin (e + 1)) : bidiagonal_matrix a b e k j = (if k = j.succ then a else 0) + if k = j.castSucc then b else 0 := by
    simp [bidiagonal_matrix, Fin.ext_iff]
  simp only [Matrix.mul_apply, hm, mul_add, mul_ite, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, growth_from_cols, left_J_negation]
  rw [← coeff_mul_C, ← coeff_mul_C, ← coeff_add, Fin.val_succ, Fin.val_castSucc,
    show e + 1 - 1 - (j + 1 : ℕ) = e - 1 - j by omega, show e + 1 - 1 - (j : ℕ) = e - 1 - j + 1 by omega, hL]
  ring_nf

theorem is_monotone_submodule_filtration_coefficient_maps (hg : g.det ≠ 0) (hU : Monotone U) : (negated_fin_embedding g U).is_stable_under_polynomials := fun α β e => by
  rw [negated_fin_embedding, negated_fin_embedding, sub_map_map_comp, step_transform_cocycle hg, ← sub_map_map_comp]
  exact sub_map_mono _ (monotone_filtration_property hU _ _ e)

theorem transformed_filtration_step_identity (hg : g.det ≠ 0) (hU : Monotone U) {α β : K} (h : g 0 0 * β - g 0 1 * α ≠ 0) (e : ℕ) :
    (negated_fin_embedding g U (e + 1)).preimage_2 (bidiagonal_matrix α β e) = negated_fin_embedding g U e := by
  have hu := fun n => isUnit_iff_ne_zero.2 (matrix_map_det_nonzero hg n)
  dsimp only [negated_fin_embedding]
  rw [invertible_matrix_map_eq_preimage (hu _), invertible_matrix_map_eq_preimage (hu _), sub_comap_compose,
    ← Matrix.mul_nonsing_inv_cancel_right _ (bidiagonal_matrix α β e) (hu e), step_transform_cocycle hg, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul_cancel_left _ _ (hu _), ← sub_comap_compose, step_map_identity_submodule_filtration_coefficient_maps hU _ (div_ne_zero h hg)]

end submodule_filtration_coefficient_maps
end matrix_step_filtration_foundations
end entropy_decomposition_determinant
