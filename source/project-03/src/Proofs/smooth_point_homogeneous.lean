import Proofs.weierstrass_elliptic_curve

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.valuation_independence_main_theorems.smooth_point_away_localization
open CategoryTheory AlgebraicGeometry MvPolynomial matrix_quadratic_forms

def is_smooth_point {O ι : Type} [CommRing O] {f : MvPolynomial ι O} (M : graded_cover_structure_matrix_quadratic_forms_2 (Ideal.span {f})) : Prop :=
  ∀ (F : Type) [Field F] (Q : Spec (.of F) ⟶ M.space.left), (∃ e y, weierstrass_data_local_condition M Q e y) ∧
    ∀ e y, weierstrass_data_local_condition M Q e y → y ≠ 0 ∧ eval₂ e y f = 0 ∧ Q ≫ M.space.hom = Spec.map (CommRingCat.ofHom e) ∧
      ∀ Q' y', weierstrass_data_local_condition M Q' e y' → (Q' = Q ↔ ∃ t : F, y' = t • y)

def additive_point_functor : Prop := ∀ (O ι : Type) [CommRing O] (f : MvPolynomial ι O) (d₀ : ℕ) (M : graded_cover_structure_matrix_quadratic_forms_2 (Ideal.span {f})),
  f.IsHomogeneous d₀ → is_smooth_point M

def rational_point_structure : Prop := ∀ (O ι : Type) [CommRing O] (f : MvPolynomial ι O) (d₀ : ℕ) (M : graded_cover_structure_matrix_quadratic_forms_2 (Ideal.span {f})),
  f.IsHomogeneous d₀ → is_smooth_point M → ∀ (N : ℕ) (d : Fin N → ℕ) (p : Fin N → ι → MvPolynomial ι O),
    IsReduced M.space.left → (∀ α i, (p α i).IsHomogeneous (d α)) →
    (∀ (F : Type) [Field F] (e : O →+* F) (y : ι → F), y ≠ 0 → eval₂ e y f = 0 →
      (∃ z, eval₂ e z f = 0 ∧ ∀ α, ∃ t : F, (fun i => eval₂ e y (p α i)) = t • z) ∧ ∃ α i, eval₂ e y (p α i) ≠ 0) →
    ∃ g : M.space ⟶ M.space, ∀ (F : Type) [Field F] Q (e : O →+* F) y α, weierstrass_data_local_condition M Q e y →
      (fun i => eval₂ e y (p α i)) ≠ 0 → weierstrass_data_local_condition M (Q ≫ g.left) e fun i => eval₂ e y (p α i)

theorem main_result_internal (hP : additive_point_functor) (hM : rational_point_structure) : smooth_point_away_localization := fun O ι _ f d₀ M hf =>
  ⟨hP O ι f d₀ M hf, hM O ι f d₀ M hf (hP O ι f d₀ M hf)⟩

end bounded_height_framework.gaussian_theta_transformations.valuation_independence_main_theorems.smooth_point_away_localization
