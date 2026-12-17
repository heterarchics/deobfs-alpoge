module
public import Proofs.witt_coefficient_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_implications.differential_operator_structure
open MvPolynomial valuation_weight_filtration entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework.height_bound_implications.bounded_pole_structure

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]

def wit_vector_eval_condition {R : Type} [CommRing R] [Algebra K R] {s m : ℕ} (V : Submodule K R) (κ : ℕ) (q : mv_poly_ring_witt_verschiebung_filtration R s m)
    (e : Fin s → ℤ) (ε N : ℕ) : Prop :=
  ∃ elementary_transform_set : MvPolynomial (index_type_witt_coefficient_bounds s m) R, (∀ a, elementary_transform_set.coeff a ∈ V) ∧ mv_polynomial_weight_bounded (index_to_nat_witt_coefficient_bounds p) κ elementary_transform_set ∧
    ∀ (A : Type) [CommRing A] [Algebra K A] (f : R →ₐ[K] A) (x u' : Fin s → WittVector p A) (u : WittVector p A)
      (x' t : Fin s → A), (∀ i, (x i).coeff 0 * x' i = 1) → IsUnit (u.coeff 0) →
      (∀ i, t i * (u' i).coeff 0 = u.coeff 0 ^ ε) →
      (∀ i, ∀ j ≤ m, (x i * u ^ (-e i).toNat).coeff j = (u ^ (e i).toNat * u' i).coeff j) →
      u.coeff 0 ^ N * eval₂ f.toRingHom (fun v => (x v.1).coeff (v.2 + 1) * x' v.1 ^ p ^ (v.2 + 1 : ℕ)) q =
        eval₂ f.toRingHom (witt_coeff_extraction_witt_coefficient_bounds p u u' t) elementary_transform_set

def base_case_coefficient_bound_witt_coefficient_bounds : Prop := ∀ (R : Type) [CommRing R] [Algebra K R] (s m W : ℕ) (V : Submodule K R) (q : mv_poly_ring_witt_verschiebung_filtration R s m),
  (∀ b, q.coeff b ∈ V) → mv_polynomial_weight_bounded (degree_weight_witt_verschiebung_filtration p) W q → wit_vector_eval_condition p K V (2 * W) q 0 0 0

def witt_filtration_ideal_membership : Prop := ∀ (R : Type) [CommRing R] [Algebra K R] (s m W : ℕ) (V : Submodule K R) (q : mv_poly_ring_witt_verschiebung_filtration R s m),
  (∀ b, q.coeff b ∈ V) → mv_polynomial_weight_bounded (degree_weight_witt_verschiebung_filtration p) W q → ∀ (e : Fin s → ℤ) (i₀ : Fin s) (N : ℕ), ¬ (p : ℤ) ∣ e i₀ →
    mv_polynomial_weight_bounded (weight_exponent p i₀) N (frobenius_like_endomorphism_witt_verschiebung_filtration_2 p R m e i₀ q) → wit_vector_eval_condition p K V (4 * W) q e 0 (min N W)

def final_coefficient_bound : Prop := ∀ (R : Type) [CommRing R] [Algebra K R] (s m W : ℕ) (V : Submodule K R) (q : mv_poly_ring_witt_verschiebung_filtration R s m),
  (∀ b, q.coeff b ∈ V) → mv_polynomial_weight_bounded (degree_weight_witt_verschiebung_filtration p) W q → ∀ e : Fin s → ℤ, wit_vector_eval_condition p K V (2 * W) q e 1 W

def witt_vector_teichmuller_coefficient_identity : Prop := ∀ (A : Type) [CommRing A] [CharP A p] (m : ℕ) (e : ℤ) (x u u' : WittVector p A) (x' a : A),
  x.coeff 0 * x' = 1 → u.coeff 0 * a = 1 → (∀ j ≤ m, (x * u ^ (-e).toNat).coeff j = (u ^ e.toNat * u').coeff j) →
  ∀ j ≤ m, (WittVector.teichmuller p x' * x).coeff j =
    ((WittVector.teichmuller p a * u) ^ (e % (p : ℤ) ^ m).toNat *
      (WittVector.teichmuller p (x' * u.coeff 0 ^ e.toNat * a ^ (-e).toNat) * u')).coeff j

def multivariate_polynomial_weighted_eval_identity : Prop := ∀ (R A ι κ : Type) [CommRing R] [CommRing A] (f : R →+* A) (d : ι → ℕ) (N : ℕ)
  (q : MvPolynomial ι R) (y : ι → A) (G : ι → MvPolynomial κ R) (z : κ → A) (i₀ : κ), mv_polynomial_weight_bounded d N q →
  (∀ v, z i₀ ^ d v * y v = eval₂ f z (G v)) →
  z i₀ ^ N * eval₂ f y q = eval₂ f z (∑ b ∈ q.support, C (q.coeff b) * X i₀ ^ (N - Finsupp.weight d b) *
    ∏ v ∈ b.support, G v ^ b v)

def bounded_linear_map_existence : Prop := ∀ (s g ρ : ℕ) (R G : Type) [CommRing R] [Algebra K R] (T : Fin s → R) (gen : G → R)
  (δ : MvPolynomial (Fin s) K) (ω : Fin (ρ + 1) → R), ω 0 = 1 → IsUnit (aeval T δ) → δ.totalDegree ≤ g → 0 < g →
  (∀ x a, ∃ μ : Fin (ρ + 1) → MvPolynomial (Fin s) K, (∀ b, (μ b).totalDegree ≤ g) ∧
    aeval T δ * gen x * ω a = ∑ b, aeval T (μ b) * ω b) →
  ∃ Φ : filtered_ring_structure_witt_verschiebung_filtration K R s ((ρ + 1) * g ^ s), ∀ D, Φ.F D = (restrictTotalDegree G K D).map (aeval gen).toLinearMap

def main_theorem_hypothesis_chain_witt_coefficient_bounds : Prop := witt_vector_weighted_frobenius p K → base_case_coefficient_bound_witt_coefficient_bounds p K → witt_filtration_ideal_membership p K → final_coefficient_bound p K →
  bounded_linear_map_existence K → main_wit_existence_statement p K

def base_case_from_eval_identity : Prop := multivariate_polynomial_weighted_eval_identity → base_case_coefficient_bound_witt_coefficient_bounds p K

def inductive_step_from_witt_and_eval_witt_coefficient_bounds : Prop := witt_vector_teichmuller_coefficient_identity p → multivariate_polynomial_weighted_eval_identity → witt_filtration_ideal_membership p K

def final_bound_from_witt_and_eval : Prop := witt_vector_teichmuller_coefficient_identity p → multivariate_polynomial_weighted_eval_identity → final_coefficient_bound p K

end bounded_height_framework.height_bound_implications.differential_operator_structure
