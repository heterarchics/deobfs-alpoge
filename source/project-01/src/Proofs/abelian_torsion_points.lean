import Proofs.complex_torus_lattice
import Proofs.proper_group_scheme_pullback

set_option autoImplicit false
noncomputable section
namespace complex_torus_lattice
open abelian_variety_computability CategoryTheory AlgebraicGeometry MonObj NumberField Module
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

abbrev degree_bound_structure (g : ℕ) (R : Type) := Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) R

section
variable {F : Type} [Field F] (i : F →+* algebraic_closure_Q_abelian_variety_classification) (G H : Grp (Over (Spec (.of F))))

def anti_isomorphism_exists (R : Type) [Ring R] : Prop := ∃ φ : R ≃ (G ⟶ G), ∀ a b,
  φ (a * b) = φ b ≫ φ a ∧ (φ (a + b)).hom.hom = (φ a).hom.hom * (φ b).hom.hom

variable {G H} in
def kernel (f : G ⟶ H) : Set (Over.mk (spec_map_of_ring_hom_abelian_variety_classification i) ⟶ G.X) := {P | P ≫ f.hom.hom = 1}

def witt_congruence_pair (X : ℕ) : Prop := (∃ f : G ⟶ H, (kernel i f).Finite) → ∃ f : G ⟶ H, (kernel i f).encard ≤ X
end

variable {K : intermediate_field_Q_abelian_variety_classification} (X : ℕ) (A B : proper_integral_group_scheme K)

abbrev d_minus : Grp (Over (Spec (.of algebraic_closure_Q_abelian_variety_classification))) := (Over.pullback (spec_map_of_ring_hom_abelian_variety_classification (algebraMap K algebraic_closure_Q_abelian_variety_classification))).mapGrp.obj A.toGrp

abbrev main_structure_unitary_approximation_setup : Type := A.pointed_stalk_hom (algebraMap K algebraic_closure_Q_abelian_variety_classification)

variable {A} in
def H_det_one (s : algebraic_closure_Q_abelian_variety_classification ≃ₐ[K] algebraic_closure_Q_abelian_variety_classification) (P : main_structure_unitary_approximation_setup A) : main_structure_unitary_approximation_setup A :=
  (Over.homMk (spec_map_of_ring_hom_abelian_variety_classification (s : algebraic_closure_Q_abelian_variety_classification →+* algebraic_closure_Q_abelian_variety_classification)) (by
    simp only [Over.mk_hom, spec_map_of_ring_hom_abelian_variety_classification, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun f => Spec.map (CommRingCat.ofHom f)) (RingHom.ext s.commutes)) :
    Over.mk (spec_map_of_ring_hom_abelian_variety_classification (algebraMap K algebraic_closure_Q_abelian_variety_classification)) ⟶ Over.mk (spec_map_of_ring_hom_abelian_variety_classification (algebraMap K algebraic_closure_Q_abelian_variety_classification))) ≫ P

variable {A B} in
def is_multiplicative_on_n_torsion (n : ℕ) (φ : main_structure_unitary_approximation_setup A → main_structure_unitary_approximation_setup B) : Prop := ∀ P Q, P ^ n = 1 → Q ^ n = 1 → φ (P * Q) = φ P * φ Q

def is_algebraic_conjugate (x : algebraic_closure_Q_abelian_variety_classification) : Prop := ∃ y, ∀ e : algebraic_closure_Q_abelian_variety_classification →+* ℂ, e y = starRingEnd ℂ (e x)

def bounded_isomorphism_condition : Prop := witt_congruence_pair (algebraMap K algebraic_closure_Q_abelian_variety_classification) A.toGrp B.toGrp X ∧ witt_congruence_pair (RingHom.id _) (d_minus A) (d_minus B) X

def torsion_map_power_factorization : Prop := ∃ N, 0 < N ∧ N ≤ X ∧ ∀ n ≠ 0, ∀ φ : main_structure_unitary_approximation_setup A → main_structure_unitary_approximation_setup B, is_multiplicative_on_n_torsion n φ →
  (∀ s P, P ^ n = 1 → φ (H_det_one s P) = H_det_one s (φ P)) →
    ∃ f : A.toGrp ⟶ B.toGrp, ∀ P : main_structure_unitary_approximation_setup A, P ^ n = 1 → P ≫ f.hom.hom = φ P ^ N

def galois_stable_subgroup_structure : Prop := ∀ n ≠ 0, ∀ H : Subgroup (main_structure_unitary_approximation_setup A), (∀ P ∈ H, P ^ n = 1 ∧ ∀ s, H_det_one s P ∈ H) →
  ∃ (N : ℕ) (u : A.toGrp ⟶ A.toGrp), 0 < N ∧ N ≤ X ∧ (∀ P : main_structure_unitary_approximation_setup A, P ^ n = 1 → P ≫ u.hom.hom ∈ H) ∧
    (∀ P ∈ H, ∃ Q : main_structure_unitary_approximation_setup A, Q ^ n = 1 ∧ Q ≫ u.hom.hom = P ^ N) ∧ (n.Prime → X < n → ∀ P ∈ H, P ≫ u.hom.hom = P)

def sign_type_decomposition_exists_sign_decomposition_obstruction : Prop := ∀ n ≠ 0, ∃ N, 0 < N ∧ N ≤ X ∧ ∀ φ : main_structure_unitary_approximation_setup A → main_structure_unitary_approximation_setup A, is_multiplicative_on_n_torsion n φ →
  (∀ (u : A.toGrp ⟶ A.toGrp) (P : main_structure_unitary_approximation_setup A), P ^ n = 1 → φ (P ≫ u.hom.hom) = φ P ≫ u.hom.hom) →
    ∃ l : List (algebraic_closure_Q_abelian_variety_classification ≃ₐ[K] algebraic_closure_Q_abelian_variety_classification), ∀ P, P ^ n = 1 → φ P ^ N = (l.map (H_det_one · P)).prod

def bounded_torsion_count : Prop :=
  {P : main_structure_unitary_approximation_setup A | IsOfFinOrder P ∧ ∀ s, (∀ x, is_algebraic_conjugate x → s x = x) → H_det_one s P = P}.encard ≤ X ∧
    {P : A.pointed_stalk_hom (RingHom.id K) | IsOfFinOrder P}.encard ≤ X

def prime_torsion_bound : Prop := A.topological_krull_dim_nat_ramification_uniformization ≠ 0 → ∀ l : ℕ, l.Prime →
  (∀ s : algebraic_closure_Q_abelian_variety_classification ≃ₐ[K] algebraic_closure_Q_abelian_variety_classification, (∀ ζ, IsOfFinOrder ζ → s ζ = ζ) →
    ∃ k, ∀ P : main_structure_unitary_approximation_setup A, P ^ l = 1 → H_det_one (s ^ l ^ k) P = P) → l ≤ X

def uniform_ring_bound : Prop := ∀ g d, ∃ S : Finset (Subring (degree_bound_structure g ℤ)), S.card ≤ bound g d ∧ (∀ R ∈ S, Order (bound g d) R) ∧
  ∀ (K : intermediate_field_Q_abelian_variety_classification) [NumberField K] (A : proper_integral_group_scheme K), finrank ℚ K ≤ d → A.topological_krull_dim_nat_ramification_uniformization = g →
    (∃ R ∈ S, anti_isomorphism_exists (d_minus A) R) ∧ ∃ R ∈ S, anti_isomorphism_exists A.toGrp R

def uniform_lie_algebra_bound : Prop := ∀ g d, ∃ S : Finset (LieSubalgebra ℚ (degree_bound_structure g ℚ) × degree_bound_structure g ℤ), S.card ≤ bound g d ∧
  (∀ x ∈ S, theta_structure_torus_fourier_theta_series (bound g d) x) ∧
  ∀ (K : intermediate_field_Q_abelian_variety_classification) [NumberField K] (A : proper_integral_group_scheme K), finrank ℚ K ≤ d → A.topological_krull_dim_nat_ramification_uniformization = g → ∀ σ,
    (∃ Λ, A.uniformization_condition σ Λ) ∧ ∀ Λ, A.uniformization_condition σ Λ → ∃ P j E, dual_tangent_basis_schmidt_evertse_ferretti_toolkit_2 Λ P j ∧ is_polarization_pair j E ∧ (rational_lie_subalgebra_of_real_matrix j, E) ∈ S

def galois_automorphisms_alg_closure : Prop := ∀ g d (K : intermediate_field_Q_abelian_variety_classification) [NumberField K] (A B : proper_integral_group_scheme K), finrank ℚ K ≤ d → A.topological_krull_dim_nat_ramification_uniformization ≤ g →
  B.topological_krull_dim_nat_ramification_uniformization ≤ g → bounded_isomorphism_condition (bound g d) A B ∧ torsion_map_power_factorization (bound g d) A B ∧ galois_stable_subgroup_structure (bound g d) A ∧ sign_type_decomposition_exists_sign_decomposition_obstruction (bound g d) A ∧
    bounded_torsion_count (bound g d) A ∧ prime_torsion_bound (bound g d) A

def evaluation_continuity_factorization : Prop := (∀ ζ, IsOfFinOrder ζ → is_algebraic_conjugate ζ) ∧ ∀ (F : intermediate_field_Q_abelian_variety_classification) [NumberField F],
  IsTotallyReal F ∨ IsCMField F → ∀ x ∈ F, is_algebraic_conjugate x

end complex_torus_lattice
