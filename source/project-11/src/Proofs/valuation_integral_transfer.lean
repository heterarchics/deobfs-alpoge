import Proofs.mixed_matrix_nonsingular
import Proofs.homogeneous_polynomial_vanishing


section

noncomputable section

namespace multivariate_polynomial_homogeneous.recursive_system_structure

open MvPolynomial

def ideal_of_evaluation_map {γ K : Type} [CommRing K] (c : γ → K) : Ideal (MvPolynomial γ ℤ) :=
  RingHom.ker (aeval c : MvPolynomial γ ℤ →ₐ[ℤ] K)

def sum_elim_selector {γ ι Φ S : Type} (c : γ → S) (x : ι → S) (Θ : S) (v : Φ → S) :
    (γ ⊕ ι) ⊕ Option Φ → S :=
  Sum.elim (Sum.elim c x) fun o => o.elim Θ v

def polynomial_coefficient_vanishing_integral_over_ideal {γ ι K : Type} [CommRing K] (c : γ → K) (x : ι → K) (ϑ : K)
    (W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : Prop :=
  ∀ a, a.degree < W.degree → polynomial_eval_via_hom c x ϑ a = 0 → ∀ k, mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c x (a.coeff k) =
      0

def valuation_extension_conditions {γ Φ B S : Type} [CommRing S] {s : ℕ} (𝓜 : number_field_height_closure.recursive_system_structure γ s Φ B) (e : Φ) (c :
    γ → S)
    (T : Fin s → S) (Θ : S) (v : Φ → S) : Prop :=
  v e * polynomial_eval_via_hom c T Θ (Polynomial.derivative 𝓜.W) = 1 ∧ (∀ f, v f * v (𝓜.inv f) = 1) ∧
    (∀ i, v (𝓜.fr 𝓜.root i) = T i) ∧ v (𝓜.lattice_elem_from_scalars 𝓜.root) = ∏ i, T i ∧
    ∀ β ≠ 𝓜.root, mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c (𝓜.option_elim_map_recursive_system_solution v β) (𝓜.P β) = 0 ∧
      v (𝓜.u β) * mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c (𝓜.option_elim_map_recursive_system_solution v β) (pderiv (.inr none) (𝓜.P β)) = 1 ∧
      v (𝓜.u' β) * mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c (𝓜.option_elim_map_recursive_system_solution v β) (pderiv (.inr (some (𝓜.pos β))) (𝓜.P β)) =
          1 ∧
      v (𝓜.lattice_elem_from_scalars β) * v (𝓜.fr (𝓜.par β) (𝓜.pos β)) * v (𝓜.u' β) =
        -(v (𝓜.lattice_elem_from_scalars (𝓜.par β)) * v (𝓜.fr β (𝓜.pos β)) * v (𝓜.u β))

def algebraic_independence_preservation_integral_over_ideal : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K) (γ ι : Type) (c : γ → K)
    (x : ι → K), (∀ g, c g ∈ κ) → AlgebraicIndependent κ x →
    ∀ (S : Type) [CommRing S] (c' : γ → S) (x' : ι → S), ideal_vanishes_at_point_multivariate_polynomial_homogeneous (ideal_of_evaluation_map c) c' →
      ∀ f, mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c x f = 0 → mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c' x' f = 0

def valuation_transfer_property_integral_over_ideal : Prop :=
  ∀ (K S γ ι Φ : Type) [CommRing K] [CommRing S] (dl : MvPolynomial (γ ⊕ ι) ℤ)
    (W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) (el : Φ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ))
    (c : γ → K) (x : ι → K) (ϑ : K) (v : Φ → K) (c' : γ → S) (x' : ι → S) (Θ : S) (v' : Φ → S),
    W.Monic → polynomial_coefficient_vanishing_integral_over_ideal c x ϑ W → polynomial_eval_via_hom c x ϑ W = 0 →
    (∀ f, mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c x dl * v f = polynomial_eval_via_hom c x ϑ (el f)) →
    (∀ f, mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c x f = 0 → mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c' x' f = 0) → IsUnit (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c' x' dl)
        →
    polynomial_eval_via_hom c' x' Θ W = 0 → (∀ f, mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c' x' dl * v' f = polynomial_eval_via_hom c'
        x' Θ (el f)) →
    ideal_vanishes_at_point_multivariate_polynomial_homogeneous (ideal_of_evaluation_map (sum_elim_selector c x ϑ v)) (sum_elim_selector c' x' Θ v')

def valuation_conditions_transfer : Prop :=
  ∀ (K S γ Φ B : Type) [CommRing K] [CommRing S] (s : ℕ) (𝓜 : number_field_height_closure.recursive_system_structure γ s Φ B) (e : Φ)
    (c : γ → K) (T : Fin s → K) (ϑ : K) (v : Φ → K) (c' : γ → S) (T' : Fin s → S) (Θ : S)
    (v' : Φ → S),
    ideal_vanishes_at_point_multivariate_polynomial_homogeneous (ideal_of_evaluation_map (sum_elim_selector c T ϑ v)) (sum_elim_selector c' T' Θ v') →
    valuation_extension_conditions 𝓜 e c T ϑ v → valuation_extension_conditions 𝓜 e c' T' Θ v'

def matrix_permutation_nonsingular_gluing : Prop :=
  ∀ (K : Type) [Field K] (s : ℕ) (M N : Matrix (Fin s) (Fin s) K), M.det ≠ 0 → N.det ≠ 0 →
    ∃ π : Equiv.Perm (Fin s),
      ∀ k : ℕ, (Matrix.of fun a i : Fin s => if (i : ℕ) < k then M a (π i) else N a i).det ≠ 0

theorem matrix_permutation_nonsingular_gluing_proof : matrix_permutation_nonsingular_gluing := fun _ _ _ M N hM hN =>
  multivariate_polynomial_homogeneous.matrix_data_bundle.mixed_matrix_all_prefixes_nonsingular M N hM hN

end multivariate_polynomial_homogeneous.recursive_system_structure
