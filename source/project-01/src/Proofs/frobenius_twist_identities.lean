module
public import Proofs.diagram_isomorphism_measure

public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations.valuation_ring_division_transfer

open descent_data_frobenius_lifting

private theorem prod_frobenius_eq_pow {A : Type} [CommRing A] (u : A) (g : ℕ) :
    ∏ i : Fin (g + 1), first_entry_indicator u i = u ^ g := by
  simp [Fin.prod_univ_succ, first_entry_indicator]

private theorem frobenius_commutes_with_ring_hom {A A' : Type} [CommRing A] [CommRing A'] (f : A →+* A')
    (u : A) {g : ℕ} (i : Fin g) : f (first_entry_indicator u i) = first_entry_indicator (f u) i := by
  unfold first_entry_indicator
  split_ifs <;> simp

theorem minor_determinant_implies_determinant_one : main_implication_with_det_one := by
  intro hF R K _ _ _ g F B T _ _ _ _ _ π B' T' _ _ _ _ _ π' 𝒟 h_base_changed_data φ hg hR hφ
  obtain ⟨g, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hg.ne'
  have exists_orthogonal_nilpotent_element : ∀ E, φ.onBase (π.graded_localization.minor E) = π'.graded_localization.minor E := fun E => by
    rw [π.as_determinant, π'.as_determinant, hR]
  have hu : IsUnit (π'.graded_localization.minor π.base) := exists_orthogonal_nilpotent_element π.base ▸ π.h_minor_is_unit.map φ.onBase
  have det_bound_divisibility := (hF B' K _ _ _ _ π'.graded_localization π'.injective).2.2.2 π.base π'.base
  have h_matrix_def : Matrix.diagonal (fun b => algebraMap B' T'
      (π'.action_2 b * π'.graded_localization.minor π.base)) * φ.matrix =
      (algebraMap B' T').mapMatrix
        (Matrix.of fun b i => π'.graded_localization.minor (Function.update π'.base b (π.base i))) *
        Matrix.diagonal fun i =>
          algebraMap B' T' (first_entry_indicator (π'.graded_localization.minor π.base) i) := by
    ext b i
    have h := hφ.2.2 b i
    simp only [algebraic_patch_data.basis_enum, algebraic_patch_data.action_2, map_mul, exists_orthogonal_nilpotent_element, frobenius_commutes_with_ring_hom φ.onBase] at h
    simpa [Matrix.diagonal_mul, Matrix.mul_diagonal, algebraic_patch_data.action_2] using h
  have := congrArg (fun M => algebraMap B' T' (π'.graded_localization.minor π'.base) * M.det) h_matrix_def
  simp only [Matrix.det_mul, Matrix.det_diagonal, ← RingHom.map_det, ← map_prod,
    Finset.prod_mul_distrib, ← map_mul, algebraic_patch_data.action_2, prod_frobenius_eq_pow] at this
  have h := congrArg (fun x => algebraMap B' T' (π'.graded_localization.minor π.base ^ g * x)) det_bound_divisibility
  refine (((π'.h_minor_is_unit.pow (g + 1)).mul (hu.pow (g + 1))).map
    (algebraMap B' T')).mul_left_cancel ?_
  simp only [map_mul, map_pow, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this h ⊢
  linear_combination this + h

end bounded_height_framework_2.gaussian_theta_transformations.valuation_ring_division_transfer
