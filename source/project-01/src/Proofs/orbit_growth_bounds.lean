import Proofs.diophantine_lower_bound
import Proofs.level_set_iteration_bounds
import Proofs.homogeneous_morphism_degree
set_option autoImplicit false

namespace canonical_height_and_annihilator_conjectures.exp_dominance_condition
open MvPolynomial Module E291425 height_chain_conjectures height_chain_conjectures.C
noncomputable section
variable {K : Type} [Field K] [NumberField K] {δ : ℕ}

structure orbit_structure (f : height_chain_conjectures.rigid_polynomial_system K δ) (δ0 : 0 < δ) (D a : ℕ) (x : finsupp_zmod_p K 2) : Type 1 where
  σ : Type
  [fin : Finite σ]
  C : σ → valuation_ring_structure (alg_closure K) 2
  iterate_99 : σ → σ
  o : ∀ s, Over (d_minus f δ0) (C s) (C (iterate_99 s))
  affine_transform : ∃ l, 0 < l ∧ l ≤ D ∧ ∀ s, iterate_99^[l] s = s
  all : ∃ s₀, ∀ s, ∃ j ≤ D, iterate_99^[j] s₀ = s
  le : ∀ s, (C s).e ≤ D
  rel_iff_char_equiv : ∀ s, is_eigenform_under_fixing_subgroup (C s)
  co : ∀ s, ∃ O z, stabilizer_of_fixed_point (C s) O ∧ FiniteDimAlgebraicClosure (C s) O z ∧ ∃ j ≤ a, O.special_inverse_set (C s).y (up (f.H_det_one^[j] x))
def spectral_data_statement : Prop := ∀ δ (δ0 : 0 < δ), ∃ c : ℕ, ∀ (K : Type) [Field K] [NumberField K] (f : height_chain_conjectures.rigid_polynomial_system K δ) (D : ℕ) (x : finsupp_zmod_p K 2),
  x ≠ 0 → ¬ f.exterior_clifford_module_structure x → ¬ field_data D {y | ∃ j ≤ c * D ^ c, y = f.H_det_one^[j] x} → Nonempty (orbit_structure f δ0 D (c * D ^ c) x)
def construct_submodule_family {σ : Type} (iterate_99 : σ → σ) {e : σ → ℕ} (ψ : ∀ s, height_chain_conjectures.homogeneous_injective_system K 1 (e s)) (z : σ × finsupp_zmod_p K 1) : σ × finsupp_zmod_p K 1 :=
  (iterate_99 z.1, (ψ z.1).H_det_one z.2)
def subexponential_growth_set {σ : Type} (T : σ × finsupp_zmod_p K 1 → σ × finsupp_zmod_p K 1) (δ : ℕ) (s : σ) (ε : ℝ) : Set (finsupp_zmod_p K 1) :=
  {t | t ≠ 0 ∧ ∃ C : ℝ, ∀ n, ht (T^[n] (s, t)).2 ≤ ε * (δ : ℝ) ^ n + C}
def uniform_growth_bound_statement : Prop := ∀ δ, 2 ≤ δ → ∃ c : ℕ, ∀ (K : Type) [Field K] [NumberField K] (σ : Type) [Finite σ] (iterate_99 : σ → σ) (e m : σ → ℕ)
  (ψ : ∀ s, height_chain_conjectures.homogeneous_injective_system K 1 (e s)) (D : ℕ) (ε : ℝ), (∃ s₀, ∀ s, ∃ j ≤ D, iterate_99^[j] s₀ = s) →
  (∀ s, 0 < m s ∧ m s ≤ D ∧ e s ≤ δ ^ 2 ∧ e s * m (iterate_99 s) = δ * m s) →
  (∀ s, field_data (c * finrank ℚ K ^ c) (subexponential_growth_set (construct_submodule_family iterate_99 ψ) δ s ε)) → 1 ≤ (δ : ℝ) ^ (c * (finrank ℚ K * D)) * ε
def main_implication_step_one_def : Prop := shrinking_height_conjecture → uniform_growth_bound_statement
def homomorphism_height_bound : Prop := ∀ δ (δ0 : 0 < δ), 2 ≤ δ → ∃ c : ℕ, ∀ (K : Type) [Field K] [NumberField K] (f : height_chain_conjectures.rigid_polynomial_system K δ) (D a : ℕ)
  (x : finsupp_zmod_p K 2) (ε : ℝ) (Z : orbit_structure f δ0 D a x), ¬ f.exterior_clifford_module_structure x → x ∈ sublevel_set f.additive_spec_hom_left_component ε → (∀ s, ¬ no_valuation_minus_one (Z.C s)) →
    1 ≤ (δ : ℝ) ^ (a + c * (finrank ℚ K * D) ^ c) * ε
def main_implication_denominator : Prop := uniform_growth_bound_statement → homomorphism_height_bound
def algebraic_integer_fixed_vector : Prop := ∃ c : ℕ, ∀ δ (δ0 : 0 < δ), 2 ≤ δ → ∀ (K : Type) [Field K] [NumberField K] (f : height_chain_conjectures.rigid_polynomial_system K δ) (P : valuation_ring_structure (alg_closure K) 2)
  (O : surjective_valuation_structure (alg_closure K) P.Φ) (z : P.Φ) (x : finsupp_zmod_p K 2) (ε : ℝ), Over (d_minus f δ0) P P → is_eigenform_under_fixing_subgroup P → no_valuation_minus_one P → stabilizer_of_fixed_point P O → FiniteDimAlgebraicClosure P O z →
    O.special_inverse_set P.y (up x) → ¬ f.exterior_clifford_module_structure x → x ∈ sublevel_set f.additive_spec_hom_left_component ε → 1 ≤ (δ : ℝ) ^ (c * (finrank ℚ K * P.e) ^ c) * ε
def bounded_value_group_property : Prop := ∀ (K : Type) [Field K] [NumberField K] (P : valuation_ring_structure (alg_closure K) 2) (O : surjective_valuation_structure (alg_closure K) P.Φ) (z : P.Φ), is_regular_at_valuation_homogeneous_polynomials_3 O z →
  O.to_fin_conversion z = -2 → ∃ (T : Set (surjective_valuation_structure (alg_closure K) P.Φ)) (C : ℝ), T.Finite ∧ ∀ v ∉ T, ∀ (p : finsupp_zmod_p K 2) (c : K), v.special_inverse_set P.y (up p) →
    Val P z v c → ht (![c, 1] : finsupp_zmod_p K 1) ≤ (2 * P.e + 4) * ht p + C
def cubic_height_bound : Prop := ∀ (K : Type) [Field K] [NumberField K] (p q r : K), ∃ C : ℝ, ∀ a b c : K, a ^ 3 + p * a ^ 2 + q * a + r ≠ 0 →
  (c - a) ^ 2 * (b - a) ^ 2 - 2 * (c - a) * (2 * (a ^ 3 + p * a ^ 2 + q * a + r) + (3 * a ^ 2 + 2 * p * a + q) * (b - a)) +
    (3 * a ^ 2 + 2 * p * a + q) ^ 2 - 4 * (a ^ 3 + p * a ^ 2 + q * a + r) * (b + p + 2 * a) = 0 →
  ht (![c, 1] : finsupp_zmod_p K 1) ≤ 40 * (ht (![a, 1] : finsupp_zmod_p K 1) + ht (![b, 1] : finsupp_zmod_p K 1)) + C
def main_implication_step_three : Prop := final_contradiction → bounded_value_group_property → cubic_height_bound → algebraic_integer_fixed_vector
def main_implication_full_chain_def : Prop := final_contradiction → spectral_data_statement → homomorphism_height_bound → algebraic_integer_fixed_vector → lower_bound_nonvanishing

end
end canonical_height_and_annihilator_conjectures.exp_dominance_condition
