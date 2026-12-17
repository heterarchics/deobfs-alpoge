import Proofs.dual_galois_property
import Proofs.scheme_gluing_sections
import Proofs.vanishing_morphism_equivariant_bijection
import Mathlib.AlgebraicGeometry.EllipticCurve.Projective.Point

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.Dual
open AlgebraicGeometry NumberField smooth_frame_approximation_height_bounds galois_stabilizer_arithmetic kz_exponential_property vanishing_ideal_cone_geometry MvPolynomial

def abelian_variety_realizable {K : Type} [Field K] (A : geometrically_integral_proper_over_spec K) : Prop := ∃ 𝒩 : smooth_model_structure A (𝓞 K), IsProper 𝒩.hom

def admissible_base_change : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] (a : K →+* L)
  (A : geometrically_integral_proper_over_spec K), abelian_variety_realizable A → ∃ (A' : geometrically_integral_proper_over_spec L) (ψ : A.functionField_abelian_scheme_morphisms →+* A'.functionField_abelian_scheme_morphisms),
    commuting_square_compatible a (algebraMap K _) (algebraMap L _) ψ ∧ abelian_variety_realizable A'

def dual_tensor_product : Prop := ∀ (K : intermediate_field_Q_galois_stabilizer_arithmetic) [NumberField K], (∃ A : geometrically_integral_proper_over_spec K, A.dim = 0 ∧ abelian_variety_realizable A) ∧
  ∀ A B : geometrically_integral_proper_over_spec K, abelian_variety_realizable A → abelian_variety_realizable B →
    ∃ C : geometrically_integral_proper_over_spec K, C.dim = A.dim + B.dim ∧ abelian_variety_realizable C

def elliptic_curve_addition_formula : Prop := ∀ (W : WeierstrassCurve.Projective algebraic_closure_Q_galois_stabilizer_arithmetic) [W.IsElliptic] (x : W.Point → Fin 3 → algebraic_closure_Q_galois_stabilizer_arithmetic),
  (∀ P, P.point = ⟦x P⟧) →
    entropy_admissibility (RingHom.id algebraic_closure_Q_galois_stabilizer_arithmetic) (fun (a : W.Point × W.Point) (j : Fin 2) => x (![a.1, a.2] j)) fun a => x (a.1 - a.2)

def dual_elliptic_curve_polynomial : Prop := ∀ (W : WeierstrassCurve.Projective algebraic_closure_Q_galois_stabilizer_arithmetic) [W.IsElliptic], Prime W.polynomial ∧
  (∀ p : MvPolynomial (Fin 3) algebraic_closure_Q_galois_stabilizer_arithmetic, (∀ y, W.Equation y → eval y p = 0) → W.polynomial ∣ p) ∧
  (∀ y, y ≠ 0 → W.Equation y → W.Nonsingular y) ∧ Nat.card {P : W.Point // 2 • P = 0} = 4

def coordinate_function_represents_curve {K : intermediate_field_Q_galois_stabilizer_arithmetic} (A : proper_integral_group_object_galois_stabilizer_arithmetic K) (c : affine_cover_data_vanishing_ideal_cone_geometry A.X (Fin 3)) (f : MvPolynomial (Fin 3) K) : Prop :=
  ∀ (R : Type) [CommRing R] (e : K →+* R) (y : Fin 3 → R), (∃ j, IsUnit (y j)) →
    ((∃ P : tree_truncation_data A e, c.solution_point_data P.additive_spec_hom_left_component y) ↔ eval₂ e y f = 0)

def galois_weierstrass_points : Prop := elliptic_curve_addition_formula → dual_elliptic_curve_polynomial → ∀ (K : intermediate_field_Q_galois_stabilizer_arithmetic) [NumberField K] (W : WeierstrassCurve.Projective K)
  [W.IsElliptic], ∃ (A : proper_integral_group_object_galois_stabilizer_arithmetic K) (c : affine_cover_data_vanishing_ideal_cone_geometry A.X (Fin 3)), kz_exponential_property.dim A = 1 ∧ coordinate_function_represents_curve A c W.polynomial

def dual_nonsingular_weierstrass : Prop := ∀ (O B : Type) [CommRing O] [CommRing B] [Algebra O B] (W : WeierstrassCurve.Projective O)
  (k : Fin 3) (φ : MvPolynomial (Fin 3) O →ₐ[O] B), IsUnit W.Δ → Function.Surjective φ →
    RingHom.ker φ = Ideal.span {W.polynomial, X k - 1} → Algebra.Smooth O B

def dual_proper_from_smoothness : Prop := dual_nonsingular_weierstrass → ∀ (K : intermediate_field_Q_galois_stabilizer_arithmetic) [NumberField K] (W : WeierstrassCurve.Projective (𝓞 K)) (A : proper_integral_group_object_galois_stabilizer_arithmetic K)
  (c : affine_cover_data_vanishing_ideal_cone_geometry A.X (Fin 3)), IsUnit W.Δ → coordinate_function_represents_curve A c (map (algebraMap (𝓞 K) K) W.polynomial) →
    abelian_variety_realizable (⟨A.X, A.grp, A.proper, A.integral⟩ : geometrically_integral_proper_over_spec K)

def dual_cube_root_28 : Prop := admissible_base_change → dual_tensor_product → elliptic_curve_addition_formula → dual_elliptic_curve_polynomial → galois_weierstrass_points → dual_nonsingular_weierstrass →
  dual_proper_from_smoothness → dual_galois_property

end bounded_height_framework.gaussian_theta_transformations.Dual
