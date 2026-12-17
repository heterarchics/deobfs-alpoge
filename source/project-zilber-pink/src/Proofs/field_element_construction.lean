module
public import Proofs.lipschitz_approximation_predicate
public import Proofs.field_approximation_condition
public import Proofs.field_aut_filtration
public import Proofs.field_valuation_data

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace additive_combinatorics_sieve.Field.field_data_structure_field_valuation_galois
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field.field_galois_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable (w : additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve L) {sc : sieve_parameter_context} (G : field_data_structure_field_valuation_galois (w.ext_galois_basis 1) w.supported_by_K_only) {G₀ e₀ ε₀ : ℝ}
  (a : ℕ → (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0)

def family_from_indexed_data (J : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.approximation_structure_field_sieve_construction sc.ω τ' (G.modulus_exponent_shifted k) sc.n (a r τ') G₀ G₀ e₀ sc.τ ε₀) : w.W.M.F :=
  span_of_finset_pairwise (Finset.range G.n ×ˢ Finset.univ) fun computable_tau => (J (G.n - computable_tau.1) computable_tau.1 computable_tau.2).Y (G.X computable_tau.1)

def family_from_modified_indexed_data (J : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.approximation_structure_field_sieve_construction sc.ω τ' (G.M k) sc.n (a r τ') G₀ G₀ e₀ sc.τ ε₀) : w.W.M.F :=
  span_of_finset_pairwise (Finset.range G.n ×ˢ Finset.univ) fun computable_tau =>
    (J (G.n - computable_tau.1) computable_tau.1 computable_tau.2).Y fun o => basis_repr_to_zmod (w.ext_galois_basis 1) (G.M computable_tau.1) (G.tower_one_lower_bound computable_tau.1 o)

structure parameter_constraints_modular_lift_approximations (c : ℕ) (sc : sieve_parameter_context) (g : Parameters) (p₀ : transcendental_witness L) (τ₀ τ₁ : L ≃ₐ[ℚ] L) (G₀ e₀ ε₀ : ℝ) : Prop where
  jacobian_u_bound_exp : w.full_approximation_property_field_sieve_construction c sc g
  p_eq_q : p₀.1.P = G.q₀
  h_vanish_2 : ∀ k < G.n, p₀.1.ι (field_aut_switch G.n τ₀ τ₁ (G.n - 1 - k) • G.π k) = 0
  q_le_two_x : ((G.q₀ : ℕ) : ℝ) ≤ sc.T
  discriminant_n_bound : G.n ≤ sc.n + 1
  card_le : ((G.n : ℝ) + 2) * (Fintype.card w.D : ℝ) ≤ sc.T
  tendsto_bound : sc.T ^ c ≤ (G.u : ℝ)
  cubic_bound_inequality_2 : 8 * ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) / G.u ≤ sc.τ
  exists_good_approximation : ∀ P ∈ sc.ω.S,
    4 * ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ sc.n / (G.has_sesquilinear_decomposition : ℝ) ≤ sc.τ / 8
  cubic_bound_inequality_3 : sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ (G.has_sesquilinear_decomposition : ℝ)
  size_le : ((G.n : ℝ) + 2) * (Fintype.card w.D : ℝ) * Real.log ((G.S * G.u * G.B₀ * G.has_sesquilinear_decomposition : ℕ) : ℝ) ≤ sc.T
  e_positive : 0 < e₀
  share : ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) * ε₀ + sc.e / 2 ≤ 1 / 10
  cubic_bound_7 : 60 * ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) * e₀ ≤ sc.e
  g0_lower_bound : 1 ≤ G₀
  log_ratio_bound : Real.log (G₀ / e₀) ≤ sc.T
  cubic_bound_2 : 50 * w.supported_by_K_only * (((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ)) ^ 2 * sc.T * G₀ ≤ sc.G
  cubic_bound_5 : 3600 * ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) * e₀ ≤ sc.e
  h_cubic_bound_4 : (50 * w.supported_by_K_only * (((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) + 2) ^ 2 * sc.T) ^ 2 * G₀ ≤ sc.G

end additive_combinatorics_sieve.Field.field_data_structure_field_valuation_galois
