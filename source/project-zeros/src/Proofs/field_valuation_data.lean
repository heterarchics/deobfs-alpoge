module
public import Proofs.field_encoding_injectivity
public import Proofs.zmod_approximation_equidistribution

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]

structure field_data_structure_field_valuation_galois (b : Module.Basis D ℤ (𝓞 L)) (c : ℝ) where
  q₀ : Nat.Primes
  e : ℕ
  n : ℕ
  N : ℕ
  B₀ : ℕ
  R' : ℕ
  [ne_zero_b0 : NeZero B₀]
  [ne_zero_ring : NeZero R']
  π : ℕ → 𝓞 L
  field_val : ℝ
  law : field_good_constant b c
  e_at_least_one : 1 ≤ e
  h_valuation_bound_20 : 1 ≤ field_val
  house_bound_by_infinite_places_place_valuation_product_bounds : ∀ k, NumberField.house (π k : L) ≤ field_val
  le_u : c ^ 4 * field_val ≤ (((q₀ : ℕ) ^ e : ℕ) : ℝ)
  h_bound_ineq_4 : c ^ 4 * field_val * (((q₀ : ℕ) ^ (2 * e * n) * R' : ℕ) : ℝ) ≤ (B₀ : ℝ)
  q0_pow_e_dvd_b0 : (q₀ : ℕ) ^ e ∣ B₀
  X : (k : ℕ) → product_finite_type → vec_mod_q D ((q₀ : ℕ) ^ (e + 2 * e * (n - k - 1)) * B₀)
  Z : product_finite_type → vec_mod_q D B₀
  R : product_finite_type → vec_mod_q D ((q₀ : ℕ) ^ (2 * e * n) * R')
  sign_order_encard_bounds : ℕ → product_finite_type → vec_mod_q D ((q₀ : ℕ) ^ (2 * e * n) * R')
  polynomial_closure : ℕ → product_finite_type → vec_mod_q D B₀
  unit_interval_measure : uniform_random_variable fun ω => ((fun k : Fin n => X k ω), Z ω, R ω, fun j : Fin N => (sign_order_encard_bounds j ω, polynomial_closure j ω))

namespace field_data_structure_field_valuation_galois
variable {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : field_data_structure_field_valuation_galois b c)

attribute [instance] field_data_structure_field_valuation_galois.ne_zero_b0 field_data_structure_field_valuation_galois.ne_zero_ring

abbrev u : ℕ := (G.q₀ : ℕ) ^ G.e
abbrev s : ℕ := (G.q₀ : ℕ) ^ (2 * G.e)
abbrev S : ℕ := (G.q₀ : ℕ) ^ (2 * G.e * G.n)
abbrev M (k : ℕ) : ℕ := (G.q₀ : ℕ) ^ (2 * G.e * (G.n - k)) * G.B₀
abbrev modulus_exponent_shifted (k : ℕ) : ℕ := (G.q₀ : ℕ) ^ (G.e + 2 * G.e * (G.n - k - 1)) * G.B₀
abbrev field_R_bound : ℕ := (G.q₀ : ℕ) ^ (2 * G.e * G.n) * G.R'

instance m_alpha_ne_zero (k : ℕ) : NeZero (G.M k) := ⟨Nat.mul_ne_zero (pow_ne_zero _ G.q₀.2.ne_zero) (NeZero.ne _)⟩
instance field_intermediate_ne_zero (k : ℕ) : NeZero (G.modulus_exponent_shifted k) := ⟨Nat.mul_ne_zero (pow_ne_zero _ G.q₀.2.ne_zero) (NeZero.ne _)⟩
instance field_R_bound_ne_zero : NeZero G.field_R_bound := ⟨Nat.mul_ne_zero (pow_ne_zero _ G.q₀.2.ne_zero) (NeZero.ne _)⟩

theorem prime_bound_positive : 0 < G.B₀ := Nat.pos_of_ne_zero (NeZero.ne _)

def weighted_sum_motive (k : ℕ) : 𝓞 L := ∏ j ∈ Finset.Ico k G.n, G.π j

def reversed_polynomial_eval : 𝓞 L := ∑ k ∈ Finset.range G.n, (G.s : 𝓞 L) ^ k * G.weighted_sum_motive k

def recursive_lift_sequence : ℕ → product_finite_type → 𝓞 L
  | 0 => fun ω => lift_vec_to_O b (G.Z ω)
  | j + 1 => fun ω => lift_vec_to_O b (basis_repr_to_zmod b (G.M (G.n - (j + 1)))
      (lift_vec_to_O b (G.X (G.n - (j + 1)) ω) + (G.s : 𝓞 L) * recursive_lift_sequence j ω))

def lambda_at_least_100 (k : ℕ) : product_finite_type → 𝓞 L := G.recursive_lift_sequence (G.n - k)

def generic_lift_sequence (top : product_finite_type → 𝓞 L) : ℕ → product_finite_type → 𝓞 L
  | 0 => top
  | j + 1 => fun ω => lift_vec_to_O b (basis_repr_to_zmod b (G.modulus_exponent_shifted (G.n - (j + 1)))
      (lift_vec_to_O b (G.X (G.n - (j + 1)) ω) + G.π (G.n - (j + 1)) * generic_lift_sequence top j ω))

def small (top : product_finite_type → 𝓞 L) (k : ℕ) : product_finite_type → 𝓞 L := G.generic_lift_sequence top (G.n - k)

def conditional_generator (k j : ℕ) : product_finite_type → 𝓞 L := if j < k then fun ω => lift_vec_to_O b (G.X j ω) else G.lambda_at_least_100 j

def scaled_R_element (c₀ : ℤ) : product_finite_type → 𝓞 L := fun ω => (c₀ : 𝓞 L) * lift_vec_to_O b (G.R ω)

def piecewise_lift_or_scaled (c₀ : ℤ) (k j : ℕ) : product_finite_type → 𝓞 L :=
  if j < k then fun ω => lift_vec_to_O b (G.X j ω) else if j = G.n then fun ω => lift_vec_to_O b (G.R ω) else G.small (G.scaled_R_element c₀) j

end field_data_structure_field_valuation_galois
end additive_combinatorics_sieve.Field
