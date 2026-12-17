import Proofs.lattice_height_reduction
import Proofs.labeled_polynomial_conjectures

noncomputable section
namespace bounded_height_framework_2.diophantine_approximation_bounds.additive_point_functor.schanuel_height_main
open MvPolynomial NumberField diophantine_approximation_height_bounds bounded_height_framework_2.V bounded_height_framework_2.V.primcodable_structure bounded_height_framework_2.V.four_distinct_indices bounded_height_framework_2.V.four_distinct_indices.main_conjecture_statements
open bounded_height_framework_2.V.height_bound_framework_2.recursive_height_bound_chain (subst)
open bounded_height_framework_2.field_jacobian_criterion_main (tale_point_data conductor_sum)
open Fintype (card)

def poly_eval_specialization : Prop := ∀ (F γ ι K S : Type) [Field F] [Field K] [Algebra F K] [CommRing S] [Algebra F S]
  (c : γ → F) (T : ι → K) (Θ : K) (W P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)), AlgebraicIndependent F T →
  W.Monic → integral_over_ideal.separable_polynomial_condition (algebraMap F K ∘ c) T Θ W → poly_eval_via_split_hom (algebraMap F K ∘ c) T Θ W = 0 →
  poly_eval_via_split_hom (algebraMap F K ∘ c) T Θ P = 0 → ∀ (t : ι → S) (θ : S), poly_eval_via_split_hom (algebraMap F S ∘ c) t θ W = 0 →
    poly_eval_via_split_hom (algebraMap F S ∘ c) t θ P = 0

def specialization_transfer_def : Prop := ∀ (F γ ι K : Type) [Field F] [Fintype ι] [DecidableEq ι] [Field K] [Algebra F K]
  (A : Subring K) (φ : A →+* F) (c : γ → F) (combined_param : γ → A), (∀ k, (combined_param k : K) = algebraMap F K (c k)) →
  (∀ k, φ (combined_param k) = c k) → ∀ (T : Finset ι) (ρ : ι → MvPolynomial (γ ⊕ ι) ℤ) (xA : ι → A) (x : ι → F),
  (∀ l, φ (xA l) = x l) → (∀ i ∉ T, aeval (fun l => (xA l : K)) (subst c (ρ i)) = 0) →
  jacobian_nondegeneracy_algebraic_independence_bounding T (fun i => subst c (ρ i)) x → jacobian_nondegeneracy_algebraic_independence_bounding T (fun i => subst c (ρ i)) fun l => (xA l : K)

def height_bound_property_def (G : ℕ → ℕ) : Prop := ∀ (F γ K : Type) [Field F] [NumberField F] [Fintype γ] [Field K]
  [Algebra F K] (s N : ℕ) (c : γ → F) (T : Fin s → K) (q : MvPolynomial (γ ⊕ Fin s) ℤ) (t : Fin s → F),
  bounded_height_number_field_conditions N q → ring_hom_from_pq (algebraMap F K ∘ c) T q ≠ 0 → ring_hom_from_pq c t q = 0 →
    height_bound_exists_diophantine_approximation_framework_2 N (G N * (1 + ∑ k, ht (c k))) t

def schanuel_type_property_def : Prop := ∀ (F γ σ K : Type) [Field F] [Fintype γ] [Fintype σ] [DecidableEq σ] (s r : ℕ)
  [Field K] [Algebra F K] (𝒮 : structure_submodule_embedding_data γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (c : γ → F)
  (e : Fin s ↪ σ) (x' : σ ⊕ Fin r → K) (threshold_val : K), AlgebraicIndependent F (fun j => x' (.inl (e j))) →
  integral_over_ideal.separable_polynomial_condition (algebraMap F K ∘ c) (fun j => x' (.inl (e j))) threshold_val 𝒮.W →
  poly_eval_via_split_hom (algebraMap F K ∘ c) (fun j => x' (.inl (e j))) threshold_val 𝒮.W = 0 →
  poly_eval_via_split_hom (algebraMap F K ∘ c) (fun j => x' (.inl (e j))) threshold_val 𝒮.B ≠ 0 →
  (∀ l, poly_eval_via_split_hom (algebraMap F K ∘ c) (fun j => x' (.inl (e j))) threshold_val 𝒮.B * x' l =
    poly_eval_via_split_hom (algebraMap F K ∘ c) (fun j => x' (.inl (e j))) threshold_val (𝒮.A l)) →
  (∀ i, aeval x' (ρ i) = 0) → 𝒮.good_hypotheses ρ c e

end bounded_height_framework_2.diophantine_approximation_bounds.additive_point_functor.schanuel_height_main
