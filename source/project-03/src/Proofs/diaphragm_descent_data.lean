module
public import Proofs.vanishing_ideal_degree_bound

@[expose] public section

namespace bounded_height_framework.gaussian_theta_transformations.descent_data_frobenius_lifting

open MvPolynomial

def existence_of_diaphragm_structure_descent_data_frobenius_lifting_2 : Prop :=
  ∀ (B S R K C : Type) [CommRing B] [CommRing S] [CommRing R] [CommRing K] [Algebra B S]
    [Algebra B R] [Algebra B K] [Algebra R K] [Algebra S K] [IsScalarTower B R K]
    [IsScalarTower B S K] [Algebra.IsPushout B R S K] [Fintype C] [LinearOrder C] (g n n' : ℕ)
    (𝔞 : Ideal (MvPolynomial C R)) (x : C → Sˣ) (y : C → Kˣ) (o : C)
    (e : Module.Basis (Fin g) S Ω[S⁄B]), n < n' → x o = 1 →
    (∀ a, (y a : K) = algebraMap S K (x a)) →
    Algebra.adjoin B (Set.range (fun a => (x a : S)) ∪ Set.range fun a => (((x a)⁻¹ : Sˣ) : S))
      = ⊤ →
    (∀ c, Algebra.FormallySmooth B (ratio_subalgebra_descent_data_frobenius_lifting B x c)) →
    (∀ c a b, e.repr (KaehlerDifferential.D B S ((x a * (x c)⁻¹ : Sˣ) : S)) b ∈ ratio_subalgebra_descent_data_frobenius_lifting B x c) →
    (∀ c a, ∃ (m : ℕ) (u v : Fin m → S), (∀ i, u i ∈ ratio_subalgebra_descent_data_frobenius_lifting B x c ∧ v i ∈ ratio_subalgebra_descent_data_frobenius_lifting B x c) ∧
      e a = ∑ i, u i • KaehlerDifferential.D B S (v i)) →
    Function.Injective (algebraMap R K) → ideal_vanishing_condition 𝔞 y → quotient_degree_condition 𝔞 2 n →
      ∃ 𝒟 : geometric_setup_linear_recurrence_and_polynomial_bounds g n n' C B S R K, 𝒟.base = algebraMap B R ∧ 𝒟.red = algebraMap S K ∧
        𝒟.jacobian_alg_hom = ratio_subalgebra_descent_data_frobenius_lifting B x ∧ 𝒟.adjoin_subalgebra = ratio_subalgebra_descent_data_frobenius_lifting R y ∧
        (∀ c, 𝒟.pole c = ((y c)⁻¹ : Kˣ)) ∧ 𝒟.origin = o ∧ 𝒟.coframe = e ∧
        ∀ a v, 𝒟.derivation_family a v = e.repr (KaehlerDifferential.D B S v) a

def diaphragm_main_implication : Prop :=
  affine_approximation_property → unit_ratio_closure_property → derivation_extension_pushout → dual_basis_derivations_descent_data_frobenius_lifting →
    existence_of_diaphragm_structure_descent_data_frobenius_lifting_2

def derivation_extension_under_ring_map : Prop :=
  ∀ (R K R' K' C : Type) [CommRing R] [CommRing K] [CommRing R'] [CommRing K'] [Algebra R K]
    [Algebra R' K'] (g : ℕ) (D : Fin g → Derivation R K K) (D' : Derivation R' K' K')
    (φ : R →+* R') (ψ : K →+* K') (N : Fin g → R') (y : C → Kˣ),
    (∀ r, ψ (algebraMap R K r) = algebraMap R' K' (φ r)) →
    Algebra.adjoin R (Set.range (fun a => (y a : K)) ∪ Set.range fun a => (((y a)⁻¹ : Kˣ) : K))
      = ⊤ →
    (∀ c, D' (ψ (y c)) = ∑ a, N a • ψ (D a (y c))) → ∀ z, D' (ψ z) = ∑ a, N a • ψ (D a z)

def determinant_vanishing_from_rank_bound : Prop :=
  ∀ (g n n' r : ℕ) (ι B S R K J L : Type) [CommRing B] [CommRing S] [CommRing R] [IsReduced R]
    [CommRing K] [Algebra B S] [Algebra R K] (𝒟 : geometric_setup_linear_recurrence_and_polynomial_bounds g n n' ι B S R K) (μ : 𝒟.dual_basis_data_structure_descent_data_morphisms_pole_submodules J L),
    (∀ (A : Type) [Field A] (y : R →+* A), Module.rank A (Submodule.span A
      (Set.range fun z => μ.eval_variable_type y (𝒟.derivation_map_descent_data_morphisms_pole_submodules z))) ≤ r) →
    ∀ (z : Fin (r + 1) → 𝒟.degree_submodule n) (γ : Fin (r + 1) → L),
      (Matrix.of fun i j => μ.form (γ i) (𝒟.derivation_map_descent_data_morphisms_pole_submodules (z j))).det = 0

end bounded_height_framework.gaussian_theta_transformations.descent_data_frobenius_lifting
