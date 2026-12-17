import Proofs.dual_galois_property
import Proofs.scheme_gluing_sections
import Proofs.vanishing_morphism_equivariant_bijection
import Mathlib.AlgebraicGeometry.EllipticCurve.Projective.Point

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.Dual
open AlgebraicGeometry NumberField smooth_frame_approximation_height_bounds galois_stabilizer_arithmetic axiom_bundle vanishing_ideal_cone_geometry MvPolynomial

def abelian_variety_realizable {K : Type} [Field K] (A : proper_integral_group_scheme K) : Prop := ∃ 𝒩 : smooth_model_structure A (𝓞 K), IsProper 𝒩.hom

def admissible_base_change : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] (a : K →+* L)
  (A : proper_integral_group_scheme K), abelian_variety_realizable A → ∃ (A' : proper_integral_group_scheme L) (ψ : A.function_field_adjoin →+* A'.function_field_adjoin),
    commuting_square_compatible a (algebraMap K _) (algebraMap L _) ψ ∧ abelian_variety_realizable A'

def dual_tensor_product : Prop := ∀ (K : field_structure_def) [NumberField K], (∃ A : proper_integral_group_scheme K, A.dim = 0 ∧ abelian_variety_realizable A) ∧
  ∀ A B : proper_integral_group_scheme K, abelian_variety_realizable A → abelian_variety_realizable B →
    ∃ C : proper_integral_group_scheme K, C.dim = A.dim + B.dim ∧ abelian_variety_realizable C

def elliptic_curve_addition_formula : Prop := ∀ (W : WeierstrassCurve.Projective algebraic_closure_Q_galois_stabilizer_arithmetic) [W.IsElliptic] (x : W.Point → Fin 3 → algebraic_closure_Q_galois_stabilizer_arithmetic),
  (∀ P, P.point = ⟦x P⟧) →
    entropy_admissibility (RingHom.id algebraic_closure_Q_galois_stabilizer_arithmetic) (fun (a : W.Point × W.Point) (j : Fin 2) => x (![a.1, a.2] j)) fun a => x (a.1 - a.2)

def dual_elliptic_curve_polynomial : Prop := ∀ (W : WeierstrassCurve.Projective algebraic_closure_Q_galois_stabilizer_arithmetic) [W.IsElliptic], Prime W.polynomial ∧
  (∀ p : MvPolynomial (Fin 3) algebraic_closure_Q_galois_stabilizer_arithmetic, (∀ y, W.Equation y → eval y p = 0) → W.polynomial ∣ p) ∧
  (∀ y, y ≠ 0 → W.Equation y → W.Nonsingular y) ∧ Nat.card {P : W.Point // 2 • P = 0} = 4

def single_swap_fiber_bound_structure {K : field_structure_def} (A : proper_integral_group_object_galois_stabilizer_arithmetic K) (c : affine_cover_data_vanishing_ideal_cone_geometry A.X (Fin 3)) (f : MvPolynomial (Fin 3) K) : Prop :=
  ∀ (R : Type) [CommRing R] (e : K →+* R) (y : Fin 3 → R), (∃ j, IsUnit (y j)) →
    ((∃ P : valuation_ring_structure A e, c.tale_point_data P.additive_spec_hom_left_component y) ↔ eval₂ e y f = 0)

def galois_weierstrass_points : Prop := elliptic_curve_addition_formula → dual_elliptic_curve_polynomial → ∀ (K : field_structure_def) [NumberField K] (W : WeierstrassCurve.Projective K)
  [W.IsElliptic], ∃ (A : proper_integral_group_object_galois_stabilizer_arithmetic K) (c : affine_cover_data_vanishing_ideal_cone_geometry A.X (Fin 3)), axiom_bundle.dim A = 1 ∧ single_swap_fiber_bound_structure A c W.polynomial

def dual_nonsingular_weierstrass : Prop := ∀ (O B : Type) [CommRing O] [CommRing B] [Algebra O B] (W : WeierstrassCurve.Projective O)
  (k : Fin 3) (φ : MvPolynomial (Fin 3) O →ₐ[O] B), IsUnit W.Δ → Function.Surjective φ →
    RingHom.ker φ = Ideal.span {W.polynomial, X k - 1} → Algebra.Smooth O B

def dual_proper_from_smoothness : Prop := dual_nonsingular_weierstrass → ∀ (K : field_structure_def) [NumberField K] (W : WeierstrassCurve.Projective (𝓞 K)) (A : proper_integral_group_object_galois_stabilizer_arithmetic K)
  (c : affine_cover_data_vanishing_ideal_cone_geometry A.X (Fin 3)), IsUnit W.Δ → single_swap_fiber_bound_structure A c (map (algebraMap (𝓞 K) K) W.polynomial) →
    abelian_variety_realizable (⟨A.X, A.grp, A.proper, A.integral⟩ : proper_integral_group_scheme K)

def dual_cube_root_28 : Prop := admissible_base_change → dual_tensor_product → elliptic_curve_addition_formula → dual_elliptic_curve_polynomial → galois_weierstrass_points → dual_nonsingular_weierstrass →
  dual_proper_from_smoothness → dual_galois_property

end bounded_height_framework_2.gaussian_theta_transformations.Dual
