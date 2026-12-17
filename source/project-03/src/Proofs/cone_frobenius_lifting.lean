module
public import Proofs.cone_lift_realizability

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial descent_data_frobenius_lifting

structure Cone.cone_structure_gaussian_theta_transformations_2 (𝒞 : Cone) {k : Type} [Field k]
    (J : Ideal (MvPolynomial (𝒞.θ ⊕ 𝒞.η) k)) {𝒮 : graded_ring_data k} (𝒜 : extended_polynomial_valuation_conditions 𝒮) where
  toBase : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ →+* 𝒮.Base
  alg_hom : MvPolynomial (𝒞.θ ⊕ 𝒞.η) k →ₐ[k] 𝒮.Red
  frame_integral_ring_hom_surjective : Function.Surjective toBase
  surjective_lift_x : Function.Surjective alg_hom
  ker_eq_ideal : RingHom.ker toBase = 𝒞.I
  kernel_eq_ideal_map : RingHom.ker alg_hom = 𝒞.I.map (map (Int.castRingHom k)) ⊔ J
  red_map_eq : ∀ G, 𝒮.red (toBase G) = alg_hom (map (Int.castRingHom k) G)
  zmodq_module_extension : ∀ d, ∀ c ∈ 𝒮.grade d, ∃ G, G.IsWeightedHomogeneous 𝒞.action_2 d ∧ alg_hom G = c
  index : 𝒮.Frame ↪ 𝒞.Φ
  good_pair_to_element : 𝒮.Frame → 𝒮.Coord → 𝒞.θ
  frame_eq : ∀ f i, 𝒮.frame f i = toBase (X (.inl (good_pair_to_element f i)))
  jacobian_of_up_G_h : ∀ f, 𝒮.jacobian f = toBase (𝒞.W (index f))
  cone_weight_vanish : ∀ φ, φ ∉ Set.range index → alg_hom (map (Int.castRingHom k) (𝒞.W φ)) = 0
  covers : ∀ (A : Type) [CommRing A] (x : 𝒮.Red →+* A) (α : 𝒞.A),
    IsUnit (x (𝒮.red (toBase (𝒞.Δ α)))) → 𝒜.locally_factorable x
  regular : ∀ (x : 𝒮.Red →ₐ[k] k) (α : 𝒞.A), x (𝒮.red (toBase (𝒞.Δ α))) ≠ 0 →
    𝒜.place_good_condition (x : 𝒮.Red →+* k) ∧ ∃ f, x (𝒮.red (𝒮.jacobian f)) ≠ 0

def Cone.cone_lift_structure.cone_bot_ideal_instance {𝒞 : Cone} {k : Type} [Field k] {𝒮 : graded_ring_data k} {𝒜 : extended_polynomial_valuation_conditions 𝒮}
    (ρ : 𝒞.cone_lift_structure 𝒜) : 𝒞.cone_structure_gaussian_theta_transformations_2 ⊥ 𝒜 :=
  { ρ with kernel_eq_ideal_map := by rw [sup_bot_eq, ρ.kernel_eq_ideal_map] }

def Cone.root_ideal_span (𝒞 : Cone) (root : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) {k : Type} [Field k] (ω : k) :
    Ideal (MvPolynomial (𝒞.θ ⊕ 𝒞.η) k) :=
  Ideal.span {map (Int.castRingHom k) root - C ω}

def Cone.cone_weighted_homogeneous_root_condition (𝒞 : Cone) (g e b : ℕ) : Prop :=
  ∃ (root : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) (q : Polynomial ℤ) (p₀ : ℕ),
    root.IsWeightedHomogeneous 𝒞.action_2 0 ∧ q.Monic ∧ Polynomial.aeval root q ∈ 𝒞.I ∧
    ∀ (p : ℕ) [Fact p.Prime], p₀ < p → (q.map (Int.castRingHom (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))).Separable ∧
      ∀ ω : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p, Polynomial.aeval ω q = 0 →
        ∃ (𝒮 : graded_ring_data (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (𝒜 : extended_polynomial_valuation_conditions 𝒮),
          Nonempty (𝒞.cone_structure_gaussian_theta_transformations_2 (𝒞.root_ideal_span root ω) 𝒜) ∧ 𝒮.dim = g ∧
            𝒮.action_2 p = (p * e + b : ℕ)

def Cone.cone_proliferation_property (𝒞 : Cone) (p : ℕ) [Fact p.Prime] {k : Type} [Field k]
    (J : Ideal (MvPolynomial (𝒞.θ ⊕ 𝒞.η) k)) (g w c : ℕ) : Prop :=
  ∀ (D : Type) [Finite D] (x : D → tree_truncation_data p (𝒞.θ ⊕ 𝒞.η) k), (∀ j, 𝒞.cone_good_point (x j)) →
    (∀ j, ∀ G ∈ J, aeval (fun l => (x j l).coeff 0) G = 0) →
      ∃ P : 𝒞.Φ → computable_with_exp_bound k 𝒞.depth,
        (∀ f, (P f).IsWeightedHomogeneous (fun v => 𝒞.action_2 v.1.1 * p ^ v.1.2) w ∧
          (P f).totalDegree ≤ w + c ∧ weightedTotalDegree (fun v => v.1.2) (P f) ≤ g) ∧
        (∀ j, ∃ f, ev k _ (x j) (P f) ≠ 0) ∧
        ∀ (A : Type) [CommRing A] [Algebra k A] (y : tree_truncation_data p (𝒞.θ ⊕ 𝒞.η) A), 𝒞.cone_good_point y →
          (∀ G ∈ J, aeval (fun l => (y l).coeff 0) G = 0) →
          (∀ f f', (aeval y (𝒞.W f')).coeff 0 ^ (p * g) * ev k _ y (P f) =
            (aeval y (𝒞.W f)).coeff 0 ^ (p * g) * ev k _ y (P f')) ∧
          ∀ f (t : WittVector p A), t.coeff 0 = 1 →
            ev k _ (fun l => t ^ 𝒞.action_2 l * y l) (P f) = ev k _ y (P f)

namespace descent_data_frobenius_lifting

def main_implication_statement_descent_data_frobenius_lifting : Prop :=
  ∀ (𝒞 : Cone) (g e b : ℕ), 0 < g → 𝒞.cone_weighted_homogeneous_root_condition g e b → 𝒞.affine_section_type g e b

def lifting_property_statement_descent_data_frobenius_lifting : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] (𝒞 : Cone)
    (J : Ideal (MvPolynomial (𝒞.θ ⊕ 𝒞.η) k)) (𝒮 : graded_ring_data k) (𝒜 : extended_polynomial_valuation_conditions 𝒮)
    (ρ : 𝒞.cone_structure_gaussian_theta_transformations_2 J 𝒜) (A : Type) [CommRing A] [Algebra k A]
    (y : tree_truncation_data p (𝒞.θ ⊕ 𝒞.η) A), (∀ G ∈ 𝒞.I, aeval y G = 0) →
    (∀ G ∈ J, aeval (fun l => (y l).coeff 0) G = 0) →
      ∃ (x : 𝒮.Red →ₐ[k] A) (δ : 𝒮.Base → A), p_derivative_structure p ((x : 𝒮.Red →+* A).comp 𝒮.red) 1 δ ∧
        (∀ l, x (ρ.alg_hom (X l)) = (y l).coeff 0) ∧
        (∀ G, x (𝒮.red (ρ.toBase G)) = (aeval y G).coeff 0) ∧
        ∀ G, δ (ρ.toBase G) = (aeval y G).coeff 1

def lifting_from_preliminary : Prop := witt_vector_coeff_one_property → lifting_property_statement_descent_data_frobenius_lifting

def graded_polynomial_approximation : Prop :=
  ∀ 𝒞 : Cone, ∃ c : ℕ, ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k]
    (J : Ideal (MvPolynomial (𝒞.θ ⊕ 𝒞.η) k)) (𝒮 : graded_ring_data k) (𝒜 : extended_polynomial_valuation_conditions 𝒮)
    (ρ : 𝒞.cone_structure_gaussian_theta_transformations_2 J 𝒜) (f : 𝒮.Frame) (w : ℕ) (P : MvPolynomial 𝒮.Coord 𝒮.Red),
    (∀ I : 𝒮.Coord →₀ ℕ, P.coeff I = 0 ∨
      ∃ d : ℕ, d + p * I.degree = w ∧ P.coeff I ∈ 𝒮.grade d) →
      ∃ Q : computable_with_exp_bound k 𝒞.depth, Q.IsWeightedHomogeneous (fun v => 𝒞.action_2 v.1.1 * p ^ v.1.2) w ∧
        Q.totalDegree ≤ w + c ∧ weightedTotalDegree (fun v => v.1.2) Q ≤ P.totalDegree ∧
        ∀ (A : Type) [CommRing A] [Algebra k A] (y : tree_truncation_data p (𝒞.θ ⊕ 𝒞.η) A) (x : 𝒮.Red →ₐ[k] A),
          (∀ l, x (ρ.alg_hom (X l)) = (y l).coeff 0) → ev k _ y Q =
            eval₂ (x : 𝒮.Red →+* A) (fun i => (y (.inl (ρ.good_pair_to_element f i))).coeff 1) P

def approximation_from_preliminary_descent_data_frobenius_lifting_3 : Prop := bounded_degree_representative_property → graded_polynomial_approximation

def cone_proliferation_with_infinite_field : Prop :=
  ∀ 𝒞 : Cone, ∃ c : ℕ, ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [Infinite k]
    (J : Ideal (MvPolynomial (𝒞.θ ⊕ 𝒞.η) k)) (𝒮 : graded_ring_data k) (𝒜 : extended_polynomial_valuation_conditions 𝒮) (w : ℕ),
    Nonempty (𝒞.cone_structure_gaussian_theta_transformations_2 J 𝒜) → 0 < 𝒮.dim → 𝒮.action_2 p = w →
      𝒞.cone_proliferation_property p J 𝒮.dim w c

def combined_implication_chain_descent_data_frobenius_lifting : Prop :=
  witt_vector_coeff_one_property → lifting_property_statement_descent_data_frobenius_lifting → graded_polynomial_approximation → simultaneous_nonvanishing_descent_data_frobenius_lifting_2 → cone_proliferation_with_infinite_field

def proliferation_implies_main : Prop := cone_proliferation_with_infinite_field → main_implication_statement_descent_data_frobenius_lifting

end descent_data_frobenius_lifting

end bounded_height_framework.gaussian_theta_transformations
