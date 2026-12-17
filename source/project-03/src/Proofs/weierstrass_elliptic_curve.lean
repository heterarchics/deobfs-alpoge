import Proofs.number_field_local_property
import Proofs.elliptic_curve_dual_construction

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.valuation_independence_main_theorems
open CategoryTheory AlgebraicGeometry NumberField smooth_frame_approximation_height_bounds Dual galois_stabilizer_arithmetic kz_exponential_property vanishing_ideal_cone_geometry MvPolynomial matrix_quadratic_forms

def weierstrass_data_local_condition {O ι R : Type} [CommRing O] [CommRing R] {I : Ideal (MvPolynomial ι O)} (M : graded_cover_structure_matrix_quadratic_forms_2 I)
    (Q : Spec (.of R) ⟶ M.space.left) (e : O →+* R) (y : ι → R) : Prop := ∃ (k : ι) (u : Rˣ) (α : M.ring k →+* R),
  Q = Spec.map (CommRingCat.ofHom α) ≫ M.adjoin_subalgebra k ∧ (∀ o, α (M.specialized_aeval k (C o)) = e o) ∧ ∀ i, y i = u * α (M.specialized_aeval k (X i))

def to_multilinear_map {O : Type} [CommRing O] (a : O) : WeierstrassCurve.Projective O := ⟨a, 0, 1, 0, 0⟩

def elliptic_curve_rational_point_existence_valuation_independence_main_theorems_2 : Prop := ∀ (K : intermediate_field_Q_galois_stabilizer_arithmetic) [NumberField K] (W : WeierstrassCurve.Projective K) [W.IsElliptic],
  ∃ (A : proper_integral_group_object_galois_stabilizer_arithmetic K) (c : affine_cover_data_vanishing_ideal_cone_geometry A.X (Fin 3)) (θ : kz_exponential_property.main_structure_unitary_approximation_setup A ≃+ (W.baseChange algebraic_closure_Q_galois_stabilizer_arithmetic).toProjective.Point), kz_exponential_property.dim A = 1 ∧
    coordinate_function_represents_curve A c W.polynomial ∧ ∀ P, ∃ y, c.solution_point_data P.additive_spec_hom_left_component y ∧ (θ P).point = ⟦y⟧

def scheme_gluing_and_spec_maps : Prop := ∀ (K : intermediate_field_Q_galois_stabilizer_arithmetic) [NumberField K] (W : WeierstrassCurve.Projective (𝓞 K)) (A : proper_integral_group_object_galois_stabilizer_arithmetic K)
  (c : affine_cover_data_vanishing_ideal_cone_geometry A.X (Fin 3)), IsUnit W.Δ → coordinate_function_represents_curve A c (map (algebraMap (𝓞 K) K) W.polynomial) →
    ∃ (M : graded_cover_structure_matrix_quadratic_forms_2 (Ideal.span {W.polynomial})) (j : A.X.left ⟶ M.space.left), Smooth M.space.hom ∧
      IsReduced M.space.left ∧ IsPullback j A.X.hom M.space.hom (Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) K))) ∧
      ∀ (R : Type) [CommRing R] (e : K →+* R) (P : tree_truncation_data A e) y, c.solution_point_data P.additive_spec_hom_left_component y →
        weierstrass_data_local_condition M (P.additive_spec_hom_left_component ≫ j) (e.comp (algebraMap (𝓞 K) K)) y

def scalar_multiplication_via_homogeneous_polys : Prop := ∀ (O : Type) [CommRing O] (a : O) (n : ℕ), 0 < n → ∃ (N : ℕ) (d : Fin N → ℕ)
  (p : Fin N → Fin 3 → MvPolynomial (Fin 3) O), (∀ α i, (p α i).IsHomogeneous (d α)) ∧
    ∀ (F : Type) [Field F] (e : O →+* F) (P : (to_multilinear_map (e a)).Point) (y z : Fin 3 → F), P.point = ⟦y⟧ →
      (n • P).point = ⟦z⟧ → (∀ α, ∃ t : F, (fun i => eval₂ e y (p α i)) = t • z) ∧ ∃ α i, eval₂ e y (p α i) ≠ 0

def finite_n_torsion_points : Prop := scalar_multiplication_via_homogeneous_polys → ∀ (F : Type) [Field F] (a : F) (n : ℕ), a ^ 3 = 28 → 0 < n →
  {P : (to_multilinear_map a).Point | n • P = 0}.Finite

def smooth_point_away_localization : Prop := ∀ (O ι : Type) [CommRing O] (f : MvPolynomial ι O) (d₀ : ℕ) (M : graded_cover_structure_matrix_quadratic_forms_2 (Ideal.span {f})),
  f.IsHomogeneous d₀ → (∀ (F : Type) [Field F] (Q : Spec (.of F) ⟶ M.space.left), (∃ e y, weierstrass_data_local_condition M Q e y) ∧
    ∀ e y, weierstrass_data_local_condition M Q e y → y ≠ 0 ∧ eval₂ e y f = 0 ∧ Q ≫ M.space.hom = Spec.map (CommRingCat.ofHom e) ∧
      ∀ Q' y', weierstrass_data_local_condition M Q' e y' → (Q' = Q ↔ ∃ t : F, y' = t • y)) ∧
  ∀ (N : ℕ) (d : Fin N → ℕ) (p : Fin N → ι → MvPolynomial ι O), IsReduced M.space.left →
    (∀ α i, (p α i).IsHomogeneous (d α)) → (∀ (F : Type) [Field F] (e : O →+* F) (y : ι → F), y ≠ 0 → eval₂ e y f = 0 →
      (∃ z, eval₂ e z f = 0 ∧ ∀ α, ∃ t : F, (fun i => eval₂ e y (p α i)) = t • z) ∧ ∃ α i, eval₂ e y (p α i) ≠ 0) →
    ∃ g : M.space ⟶ M.space, ∀ (F : Type) [Field F] Q (e : O →+* F) y α, weierstrass_data_local_condition M Q e y →
      (fun i => eval₂ e y (p α i)) ≠ 0 → weierstrass_data_local_condition M (Q ≫ g.left) e fun i => eval₂ e y (p α i)

def has_good_reduction_valuation_independence_main_theorems {K : Type} [Field K] (A : geometrically_integral_proper_over_spec K) : Prop :=
  ∃ 𝒩 : smooth_model_structure A (𝓞 K), locally_quasi_finite_condition 𝒩

def conditional_main : Prop := elliptic_curve_rational_point_existence_valuation_independence_main_theorems_2 → scheme_gluing_and_spec_maps → scalar_multiplication_via_homogeneous_polys → finite_n_torsion_points → smooth_point_away_localization →
  ∃ (K : intermediate_field_Q_galois_stabilizer_arithmetic) (_ : NumberField K) (A : geometrically_integral_proper_over_spec K), A.dim = 1 ∧ has_good_reduction_valuation_independence_main_theorems A

def final_implication : Prop :=
  (∃ (K : intermediate_field_Q_galois_stabilizer_arithmetic) (_ : NumberField K) (A : geometrically_integral_proper_over_spec K), A.dim = 1 ∧ has_good_reduction_valuation_independence_main_theorems A) → forall_g_exists_number_field_with_property

end bounded_height_framework.gaussian_theta_transformations.valuation_independence_main_theorems
