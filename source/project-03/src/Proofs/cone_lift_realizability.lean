module
public import Proofs.graded_presentation_atlas
public import Proofs.cone_witt_polynomial

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial descent_data_frobenius_lifting

structure Cone.cone_lift_structure (𝒞 : Cone) {k : Type} [Field k] {𝒮 : graded_ring_data k} (𝒜 : extended_polynomial_valuation_conditions 𝒮) where
  toBase : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ →+* 𝒮.Base
  alg_hom : MvPolynomial (𝒞.θ ⊕ 𝒞.η) k →ₐ[k] 𝒮.Red
  frame_integral_ring_hom_surjective : Function.Surjective toBase
  surjective_lift_x : Function.Surjective alg_hom
  ker_eq_ideal : RingHom.ker toBase = 𝒞.I
  kernel_eq_ideal_map : RingHom.ker alg_hom = 𝒞.I.map (map (Int.castRingHom k))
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

def Cone.cone_realizability_property (𝒞 : Cone) (g e b : ℕ) : Prop :=
  ∃ p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ < p →
    ∃ (𝒮 : graded_ring_data (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (𝒜 : extended_polynomial_valuation_conditions 𝒮), Nonempty (𝒞.cone_lift_structure 𝒜) ∧ 𝒮.dim = g ∧
      𝒮.action_2 p = (p * e + b : ℕ)

namespace descent_data_frobenius_lifting

def cone_main_consequence : Prop := ∀ (𝒞 : Cone) (g e b : ℕ), 0 < g → 𝒞.cone_realizability_property g e b → 𝒞.affine_section_type g e b

def bounded_degree_representative_property : Prop :=
  ∀ 𝒞 : Cone, ∃ c : ℕ, ∀ (k : Type) [CommRing k] (d : ℕ) (G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) k),
    G.IsWeightedHomogeneous 𝒞.action_2 d → ∃ G' : MvPolynomial (𝒞.θ ⊕ 𝒞.η) k,
      G'.IsWeightedHomogeneous 𝒞.action_2 d ∧ G'.totalDegree ≤ d + c ∧
        G - G' ∈ 𝒞.I.map (map (Int.castRingHom k))

def lifting_with_derivative_data : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] (𝒞 : Cone) (𝒮 : graded_ring_data k)
    (𝒜 : extended_polynomial_valuation_conditions 𝒮) (ρ : 𝒞.cone_lift_structure 𝒜) (A : Type) [CommRing A] [Algebra k A]
    (y : tree_truncation_data p (𝒞.θ ⊕ 𝒞.η) A), (∀ G ∈ 𝒞.I, aeval y G = 0) →
      ∃ (x : 𝒮.Red →ₐ[k] A) (δ : 𝒮.Base → A), p_derivative_structure p ((x : 𝒮.Red →+* A).comp 𝒮.red) 1 δ ∧
        (∀ l, x (ρ.alg_hom (X l)) = (y l).coeff 0) ∧
        (∀ G, x (𝒮.red (ρ.toBase G)) = (aeval y G).coeff 0) ∧
        ∀ G, δ (ρ.toBase G) = (aeval y G).coeff 1

def bounded_degree_implies_lifting : Prop := witt_vector_coeff_one_property → lifting_with_derivative_data

def polynomial_evaluation_factorization_property : Prop :=
  ∀ 𝒞 : Cone, ∃ c : ℕ, ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] (𝒮 : graded_ring_data k)
    (𝒜 : extended_polynomial_valuation_conditions 𝒮) (ρ : 𝒞.cone_lift_structure 𝒜) (f : 𝒮.Frame) (w : ℕ) (P : MvPolynomial 𝒮.Coord 𝒮.Red),
    (∀ I : 𝒮.Coord →₀ ℕ, P.coeff I = 0 ∨
      ∃ d : ℕ, d + p * I.degree = w ∧ P.coeff I ∈ 𝒮.grade d) →
      ∃ Q : computable_with_exp_bound k 𝒞.depth, Q.IsWeightedHomogeneous (fun v => 𝒞.action_2 v.1.1 * p ^ v.1.2) w ∧
        Q.totalDegree ≤ w + c ∧ weightedTotalDegree (fun v => v.1.2) Q ≤ P.totalDegree ∧
        ∀ (A : Type) [CommRing A] [Algebra k A] (y : tree_truncation_data p (𝒞.θ ⊕ 𝒞.η) A) (x : 𝒮.Red →ₐ[k] A),
          (∀ l, x (ρ.alg_hom (X l)) = (y l).coeff 0) → ev k _ y Q =
            eval₂ (x : 𝒮.Red →+* A) (fun i => (y (.inl (ρ.good_pair_to_element f i))).coeff 1) P

def degree_bound_implies_evaluation_factorization : Prop := bounded_degree_representative_property → polynomial_evaluation_factorization_property

def cone_main_consequence_prop : Prop :=
  witt_vector_coeff_one_property → lifting_with_derivative_data → polynomial_evaluation_factorization_property → simultaneous_nonvanishing_descent_data_frobenius_lifting_2 → cone_main_consequence

end descent_data_frobenius_lifting

end bounded_height_framework.gaussian_theta_transformations
