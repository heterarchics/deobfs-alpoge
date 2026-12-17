module
public import Proofs.sieve_parameter_context
public import Proofs.modular_data_recursive_lift

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

def flat_sequence.trunc {g : Parameters} {L : ℕ} (t : flat_sequence g L) (r : ℕ) : CoefficientData g where
  φ := fun _ => 1
  f := fun i => min (t.amf_construction i) r - min (t.amf_construction (i + L)) r
  phi_le_one := fun _ => le_rfl
  φ_one := fun _ _ => rfl

namespace modular_data_structure
variable (w : main_construction_data_additive_combinatorics_sieve) {sc : sieve_parameter_context} (L : modular_data_structure) {G₀ e₀ ε₀ : ℝ} (a : ℕ → ℕ → ℝ → ℝ≥0)

def family_from_indexed_data (J : ∀ r k, w.approximation_structure_field_sieve_construction sc.ω (L.modulus_exponent_shifted k) sc.n (a r) G₀ G₀ e₀ sc.τ ε₀) : w.A.M.F :=
  span_of_finset_pairwise (Finset.range L.n) fun k => (J (L.n - k) k).Y (L.X k)

def family_from_modified_indexed_data (J : ∀ r k, w.approximation_structure_field_sieve_construction sc.ω (L.M k) sc.n (a r) G₀ G₀ e₀ sc.τ ε₀) : w.A.M.F :=
  span_of_finset_pairwise (Finset.range L.n) fun k => (J (L.n - k) k).Y (real_span_lie (L.M k) (L.tower_one_lower_bound k))

structure parameter_constraints_modular_lift_approximations (L : modular_data_structure) (c : ℕ) (sc : sieve_parameter_context) (g : Parameters) {Lp : ℕ} (t : flat_sequence g Lp) (G₀ e₀ ε₀ : ℝ) :
    Prop where
  jacobian_u_bound_exp : parameter_constraints_main_result_estimates c sc g
  q_le_two_x : ((L.q₀ : ℕ) : ℝ) ≤ sc.T
  n_eq : t.n = L.n
  discriminant_n_bound : L.n ≤ sc.n
  card_le : (L.n : ℝ) + 2 ≤ sc.T
  weight_formula_mid_range : Real.exp (Lp * g.η) ≤ ((L.q₀ : ℕ) : ℝ) * (1 - 1 / sc.T)
  tendsto_bound : sc.T ^ c ≤ (L.u : ℝ)
  cubic_bound_inequality_2 : 8 * ((L.n : ℝ) + 1) / L.u ≤ sc.τ
  exists_good_approximation : ∀ P ∈ sc.ω.S, 4 * ((L.n : ℝ) + 1) * ((P : ℕ) : ℝ) ^ sc.n / ((L.q₀ : ℕ) : ℝ) ^ L.b₁ ≤ sc.τ / 8
  cubic_bound_inequality_3 : sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ ((L.q₀ : ℕ) : ℝ) ^ L.b₁
  size_le : ((L.n : ℝ) + 2) * (2 * L.b * L.n + L.b + L.b₀ + L.b₁) * Real.log (L.q₀ : ℕ) ≤ sc.T
  e_positive : 0 < e₀
  share : ((L.n : ℝ) + 1) * ε₀ + sc.e / 2 ≤ 1 / 10
  cubic_bound_7 : 60 * ((L.n : ℝ) + 1) * e₀ ≤ sc.e
  g0_lower_bound : 1 ≤ G₀
  log_ratio_bound : Real.log (G₀ / e₀) ≤ sc.T
  cubic_bound_2 : 10 ^ 5 * ((L.n : ℝ) + 1) ^ 2 * sc.T * G₀ ≤ sc.G

end modular_data_structure
end additive_combinatorics_sieve
