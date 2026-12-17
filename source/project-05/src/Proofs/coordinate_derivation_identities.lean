module
public import Proofs.equation_system_transform

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main.conditional_derivative_property
open MvPolynomial
variable {S : Type} [Fintype S] [DecidableEq S] {r : ℕ} {k : Type} [Field k] {ι : Type}
  {ρ : ι → MvPolynomial (Fin (r + 1)) k}

theorem empty_fiber_implies_none_and_empty {Λ : Fin (r + 1) → Finset (Fin (r + 1))} {j : Fin (dim S r + 1)}
    (h : neighborhood_filter_valuation_decomposition_conditions (S := S) Λ j = ∅) : ((stab_sup_pi S r).symm j).2 = none ∧ Λ ((stab_sup_pi S r).symm j).1 = ∅ := by
  constructor
  · by_contra kernel_nonzero
    have : j ∈ neighborhood_filter_valuation_decomposition_conditions (S := S) Λ j := by simp [neighborhood_filter_valuation_decomposition_conditions, kernel_nonzero]
    simp [h] at this
  · rw [Finset.eq_empty_iff_forall_notMem]
    intro l hl
    have : stab_sup_pi S r (l, ((stab_sup_pi S r).symm j).2) ∈ neighborhood_filter_valuation_decomposition_conditions (S := S) Λ j := by simp [neighborhood_filter_valuation_decomposition_conditions, hl]
    simp [h] at this

variable {L : Type} [Field L] [Algebra k L]

theorem evaluation_at_none_coord (ω : gluing_data_structure_derivation_height_main ρ) (a : Fin ω.g) (o : Fin (r + 1)) {x : Fin (dim S r + 1) → L}
    (hx : x (stab_sup_pi S r (o, none)) = 1) (D : L → L) :
    (eqns_step_construction S ω).gen_element_of_index_schanuel_main_existence (sum_equiv_fin S ω.g (.inl a)) (stab_sup_pi S r (o, none)) x D =
      ω.gen_element_of_index_schanuel_main_existence a o (fun l => x (stab_sup_pi S r (l, none))) D := by
  simp only [gluing_data_structure_derivation_height_main.gen_element_of_index_schanuel_main_existence, eqns_step_construction, coeff, Equiv.symm_apply_apply]
  rw [← Equiv.sum_comp (stab_sup_pi S r)]
  simp only [Equiv.symm_apply_apply, linear_coefficient, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_eq_single none]
  · simp [Y, hx, aeval_rename, Function.comp_def]
  · intro κ _ hκ
    simp [hκ]
  · simp

theorem derivation_action_on_basis_element (ω : gluing_data_structure_derivation_height_main ρ) (s : S) (j : Fin 2) (o : Fin (r + 1)) {x : Fin (dim S r + 1) → L}
    (hx : x (stab_sup_pi S r (o, none)) = 1) (D : Derivation k L L) :
    (eqns_step_construction S ω).gen_element_of_index_schanuel_main_existence (sum_equiv_fin S ω.g (.inr (s, j))) (stab_sup_pi S r (o, none)) x D =
      x (stab_sup_pi S r (o, den s j)) * D (x (stab_sup_pi S r (o, color_count s j))) := by
  simp only [gluing_data_structure_derivation_height_main.gen_element_of_index_schanuel_main_existence, eqns_step_construction, coeff, Equiv.symm_apply_apply]
  rw [← Equiv.sum_comp (stab_sup_pi S r)]
  simp only [Equiv.symm_apply_apply]
  have kernel_nonzero : ((o, none) : Fin (r + 1) × cell_type_valuation_decomposition_conditions S) ≠ (o, color_count s j) := by simp [color_count]
  rw [Fintype.sum_eq_add (o, none) (o, color_count s j) kernel_nonzero]
  · have h1 : (color_count s j : cell_type_valuation_decomposition_conditions S) ≠ none := by simp [color_count]
    simp [special_coefficient, Y, hx, h1]
  · rintro p ⟨h1, h2⟩
    simp [special_coefficient, h1, h2]

variable {x : Fin (dim S r + 1) → L} (hx : ∀ i, aeval x (eqns (S := S) ρ i) = 0)
include hx

theorem coordinate_multiplicative_property {o : Fin (r + 1)} (ho : x (stab_sup_pi S r (o, none)) = 1) (l : Fin (r + 1)) (κ : cell_type_valuation_decomposition_conditions S) :
    x (stab_sup_pi S r (l, κ)) = x (stab_sup_pi S r (l, none)) * x (stab_sup_pi S r (o, κ)) := by
  have h := hx (.inl ((l, κ), (o, none)))
  simp only [eqns, Y, map_sub, map_mul, aeval_X, ho] at h
  linear_combination h

theorem coordinate_identities_for_index (l : Fin (r + 1)) (s : S) :
    x (stab_sup_pi S r (l, some (s, 0))) * x (stab_sup_pi S r (l, some (s, 1))) = x (stab_sup_pi S r (l, none)) ^ 2 ∧
    x (stab_sup_pi S r (l, some (s, 2))) + x (stab_sup_pi S r (l, some (s, 0))) = x (stab_sup_pi S r (l, none)) ∧
    x (stab_sup_pi S r (l, some (s, 2))) * x (stab_sup_pi S r (l, some (s, 3))) = x (stab_sup_pi S r (l, none)) ^ 2 := by
  have h0 := hx (.inr (.inr (l, s, 0)))
  have h1 := hx (.inr (.inr (l, s, 1)))
  have h2 := hx (.inr (.inr (l, s, 2)))
  simp [eqns, constraint_vector, Y] at h0 h1 h2
  exact ⟨by linear_combination h0, by linear_combination h1, by linear_combination h2⟩

end valuation_height_bounds_4.derivation_height_main.conditional_derivative_property
