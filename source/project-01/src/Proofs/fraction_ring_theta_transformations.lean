module
public import Proofs.cone_witt_polynomial
public import Proofs.parity_map_radical_nonvanishing
public import Proofs.frobenius_descent_data

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open MvPolynomial

variable {g : ℕ}

def fraction_ring_of_integral_domain (g : ℕ) : Type := FractionRing (localized_ring_gaussian_theta_transformations g)

instance fraction_ring_of_integral_domain.fraction_ring_is_field_gaussian_theta_transformations : Field (fraction_ring_of_integral_domain g) := inferInstanceAs (Field (FractionRing (localized_ring_gaussian_theta_transformations g)))

instance fraction_ring_of_integral_domain.fraction_ring_algebra_instance_gaussian_theta_transformations : Algebra (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g) :=
  inferInstanceAs (Algebra (localized_ring_gaussian_theta_transformations g) (FractionRing (localized_ring_gaussian_theta_transformations g)))

instance fraction_ring_of_integral_domain.fraction_ring_is_fraction_ring_instance_gaussian_theta_transformations : IsFractionRing (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g) :=
  inferInstanceAs (IsFractionRing (localized_ring_gaussian_theta_transformations g) (FractionRing (localized_ring_gaussian_theta_transformations g)))

instance fraction_ring_of_integral_domain.fraction_ring_complex_algebra_instance : Algebra ℂ (fraction_ring_of_integral_domain g) :=
  ((algebraMap (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g)).comp (algebraMap ℂ (localized_ring_gaussian_theta_transformations g))).toAlgebra

instance fraction_ring_of_integral_domain.fraction_ring_complex_scalar_tower : IsScalarTower ℂ (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

instance fraction_ring_of_integral_domain.fraction_ring_rational_algebra_instance : Algebra ℚ (fraction_ring_of_integral_domain g) :=
  ((algebraMap (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g)).comp (algebraMap ℚ (localized_ring_gaussian_theta_transformations g))).toAlgebra

instance fraction_ring_of_integral_domain.fraction_ring_rational_scalar_tower : IsScalarTower ℚ (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

def is_d_integral_element (d : ℕ) (x : fraction_ring_of_integral_domain g) : Prop :=
  ∃ (e : ℕ) (P Q : localized_ring_gaussian_theta_transformations g), Q ≠ 0 ∧ is_polynomial_of_degree (d + e) P ∧ is_polynomial_of_degree e Q ∧
    x * algebraMap (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g) Q = algebraMap (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g) P

namespace Cone

variable (𝒞 : Cone)

abbrev quotient_ring_2 : Type := MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ ⧸ 𝒞.I

abbrev int_to_zmod_map (G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) : 𝒞.quotient_ring_2 := Ideal.Quotient.mk 𝒞.I G

abbrev localization_away_x (u : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) : Type := Localization.Away (𝒞.int_to_zmod_map u)

def eval_ideal {k : Type} [Field k] (u : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) (ω : k) :
    Ideal (MvPolynomial (𝒞.θ ⊕ 𝒞.η) k) :=
  𝒞.I.map (MvPolynomial.map (Int.castRingHom k)) ⊔
    Ideal.span {MvPolynomial.map (Int.castRingHom k) u - MvPolynomial.C ω}

abbrev eval_map_2 {M : ℕ} (theta_equiv : 𝒞.θ ≃ derivation_rank_kernel_structure g M) (value : 𝒞.η → Matrix (Fin g) (Fin g) ℂ → ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) : 𝒞.θ ⊕ 𝒞.η → ℂ :=
  𝒞.cone_complex_evaluation theta_equiv (fun y => value y τ) τ

end Cone

structure ConeData (g M : ℕ) where
  cone : Cone
  theta_equiv : cone.θ ≃ derivation_rank_kernel_structure g M
  phi_equiv_frame : cone.Φ ≃ Frame g M
  value : cone.η → Matrix (Fin g) (Fin g) ℂ → ℂ
  c : ℕ
  quadratic_constant_positive : 0 < c
  k₁_eq : cone.k₁ = dimension_formula_g g
  existence_of_subalgebra_and_chart_height_bound_conjectures_3 : ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ →
    (∀ G ∈ cone.I, aeval (cone.eval_map_2 theta_equiv value τ) G = 0) ∧
    (∃ α, aeval (cone.eval_map_2 theta_equiv value τ) (cone.Δ α) ≠ 0) ∧
    (∃ f, aeval (cone.eval_map_2 theta_equiv value τ) (cone.W f) ≠ 0) ∧
    ∀ f, aeval (cone.eval_map_2 theta_equiv value τ) (cone.W f) = c * extended_frame_determinant M τ (phi_equiv_frame f)
  ρ : MvPolynomial (cone.θ ⊕ cone.η) ℤ →+* fraction_ring_of_integral_domain g
  ker_eq_i : RingHom.ker ρ = cone.I
  rho_inl_eq_theta : ∀ a, ρ (X (Sum.inl a)) = algebraMap (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g) (theta_series_with_characteristic M (theta_equiv a))
  cone_image_eq : ∀ f, ρ (cone.W f) = c * algebraMap (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g) (frame_polynomial_gaussian_theta_transformations M (phi_equiv_frame f))
  D : (Fin g → derivation_rank_kernel_structure g M) → MvPolynomial (cone.θ ⊕ cone.η) ℤ
  is_weighted_homogeneous : ∀ E, (D E).IsWeightedHomogeneous cone.action_2 (g + 2)
  h_rho_eq_scaled_det : ∀ E, ρ (D E) = c * algebraMap (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g) (frame_determinant_element M E)
  root : MvPolynomial (cone.θ ⊕ cone.η) ℤ
  action_homogeneous : root.IsWeightedHomogeneous cone.action_2 0
  rho_root_eq : ρ root = algebraMap ℂ (fraction_ring_of_integral_domain g) (root_of_unity_exponential M)
  r : ℕ
  ch : Fin r → MvPolynomial (cone.θ ⊕ cone.η) ℤ
  weighted_homog : ∀ k, (ch k).IsWeightedHomogeneous cone.action_2 (4 ^ g)
  height_function : ∀ k, ∃ n : (derivation_rank_kernel_structure g 2 → derivation_rank_kernel_structure g M) → ℤ,
    (∀ σ, n σ ≠ 0 → parity_preserving_map σ) ∧
      ρ (ch k) = ∑ σ, (n σ : fraction_ring_of_integral_domain g) *
        algebraMap (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g) (product_over_parity_maps M σ).1
  h_not_in_cone : ∀ k, ch k ∉ cone.I
  subalgebra_membership : ∀ F ∈ generated_subalgebra_closure g M, ∃ (n : ℕ) (G : MvPolynomial (cone.θ ⊕ cone.η) ℤ),
    0 < n ∧ ρ G = n * algebraMap (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g) F
  minimal_prime_element_annihilator_cramer_derivation_jacobian : ∀ (G : MvPolynomial (cone.θ ⊕ cone.η) ℤ) k, ∃ (m : ℕ) (F : localized_ring_gaussian_theta_transformations g),
    F ∈ generated_subalgebra_closure g M ∧ ρ G * ρ (ch k) ^ m = algebraMap (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g) F
  h_poly_bound_3 : ∀ (G : MvPolynomial (cone.θ ⊕ cone.η) ℤ) d,
    G.IsWeightedHomogeneous cone.action_2 d → is_d_integral_element d (ρ G)
  N₀ : ℕ
  cone_pos : 0 < N₀
  smooth : ∀ N : ℕ, N₀ ∣ N → ∀ k, Algebra.Smooth ℤ (cone.localization_away_x (C (N : ℤ) * ch k))
  witness_proportional_under_constraints : ∀ N : ℕ, N₀ ∣ N → ∀ k, Ideal.span (Set.range fun f =>
    algebraMap cone.quotient_ring_2 (cone.localization_away_x (C (N : ℤ) * ch k)) (cone.int_to_zmod_map (cone.W f))) = ⊤
  transcendence_basis_spans_kaehler : ∀ N : ℕ, N₀ ∣ N → ∀ k, Ideal.span (Set.range fun E =>
    algebraMap cone.quotient_ring_2 (cone.localization_away_x (C (N : ℤ) * ch k)) (cone.int_to_zmod_map (D E))) = ⊤
  comm_ring_polynomial_derivative_structure : ∀ N : ℕ, N₀ ∣ N → ∀ k f, cone.W f ∉ cone.I →
    descent_data_frobenius_lifting.kaehler_derivation_splitting ℤ (fun s => algebraMap cone.quotient_ring_2 (cone.localization_away_x (C (N : ℤ) * ch k))
      (cone.int_to_zmod_map (X (Sum.inl (theta_equiv.symm (phi_equiv_frame f s))))))
      (algebraMap cone.quotient_ring_2 (cone.localization_away_x (C (N : ℤ) * ch k)) (cone.int_to_zmod_map (cone.W f)))
  Φ : Polynomial ℤ
  monic_2 : Φ.Monic
  aeval_root_in_cone : Polynomial.aeval root Φ ∈ cone.I
  map_separable : ∀ p : ℕ, p.Prime → ¬p ∣ N₀ → (Φ.map (Int.castRingHom (ZMod p))).Separable
  k₁ : Fin r
  k₂ : Fin r
  fibre : ∀ p : ℕ, p.Prime → ¬p ∣ N₀ → ∀ (k : Type) [Field k] [CharP k p] (ω : k),
    Polynomial.aeval ω Φ = 0 →
    (cone.eval_ideal root ω).IsPrime ∧
    (∀ k', ch k' ∉ cone.I → MvPolynomial.map (Int.castRingHom k) (ch k') ∉ cone.eval_ideal root ω) ∧
    (∀ f, cone.W f ∉ cone.I → MvPolynomial.map (Int.castRingHom k) (cone.W f) ∉ cone.eval_ideal root ω) ∧
    (∀ E, D E ∉ cone.I → MvPolynomial.map (Int.castRingHom k) (D E) ∉ cone.eval_ideal root ω) ∧
    RingTheory.Sequence.IsRegular (MvPolynomial (cone.θ ⊕ cone.η) k ⧸ cone.eval_ideal root ω)
      [Ideal.Quotient.mk (cone.eval_ideal root ω) (MvPolynomial.map (Int.castRingHom k) (ch k₁)),
        Ideal.Quotient.mk (cone.eval_ideal root ω) (MvPolynomial.map (Int.castRingHom k) (ch k₂))]
  cone_div_cond : ∀ α, ∃ k f E, cone.W f ∉ cone.I ∧ D E ∉ cone.I ∧ ch k * D E * cone.W f ∣ cone.Δ α
  orthogonal_complement_in_submodule_mem_iff : ∀ k f E,
    C (N₀ : ℤ) * ch k * D E * cone.W f ∈ (cone.I ⊔ Ideal.span (Set.range cone.Δ)).radical

def main_conjecture_gaussian_theta_transformations : Prop :=
  ∀ g : ℕ, 2 ≤ g → ∃ M₀ : ℕ, ∀ M : ℕ, 0 < M → M₀ ≤ M → 4 ∣ M → Nonempty (ConeData g M)

theorem ConeData.some_property {M : ℕ} (T : ConeData g M) : T.cone.is_theta_compatible g M :=
  ⟨T.k₁_eq, T.theta_equiv, T.phi_equiv_frame, T.value, T.c, by exact_mod_cast T.quadratic_constant_positive.ne', T.existence_of_subalgebra_and_chart_height_bound_conjectures_3⟩

end bounded_height_framework_2.gaussian_theta_transformations
