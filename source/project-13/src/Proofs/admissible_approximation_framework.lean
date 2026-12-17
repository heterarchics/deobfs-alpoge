import Proofs.indexed_element_transference
import Proofs.hilbert_nullstellensatz_core
import Proofs.monotone_bounded_height

namespace bounded_height_framework.E
open height_bound_monomial_system
def define_F_of_D_P (D P : ℕ → ℕ) (k : ℕ) : ℕ := P (2 * k * D (20 * k ^ 4))

def squared_polynomial_bound (F : ℕ → ℕ) (k : ℕ) : ℕ := (10 ^ 4 * k ^ 8 * (F (1000 * k ^ 8) + 1)) ^ 2
end bounded_height_framework.E

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions MvPolynomial height_bound_monomial_system
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula ultrafilter_data)

structure admissible_data_approximation_framework_2 (T : problem_data) (Q : ℕ) (J : ℝ) (q : ℕ) (y : T.V → T.ι → ℤ) (e : T.V → T.ι → ℕ) : Prop where
  zero : y T.o = 0
  adm : ∀ v l, e v l * Real.log q ≤ (T.τ l - 1 / T.k) * J ∧ Q * (negation_vector (y v l) - e v l * Real.log q) ≤ J
  small : ∀ v ∈ T.small, e v = 0
  wt : ∀ r ∈ T.rules, ∀ l, r.ω l = T.τ l ∨ r.ω l = 0 ∧ y r.z l = 0
  index_to_variable : ∀ r ∈ T.rules, (∀ f ∈ r.pl, 0 < y r.z f.ϖ ∧ ¬ (q : ℤ) ∣ y r.z f.ϖ ∧
                    2 * negation_vector (y r.z f.ϖ) ≤ (T.τ f.ϖ - 1 / T.k) * J) ∧
    r.pl.Pairwise fun f f' => IsCoprime (y r.z f.ϖ) (y r.z f'.ϖ)
def congruence_modulus_condition {α : Type} (q : ℕ) (m : ℤ) (y : α → ℤ) (e : α → ℕ) (y' : α → ℤ) : Prop :=
  ∀ l, (q : ℤ) ^ e l * y' l ≡ y l [ZMOD m]

def good_function_property_approximation_framework (F : ℕ → ℕ) : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n k : ℕ), Nonempty ι → (∀ l, 0 < dep l ∧ dep l ≤ n) →
    Fintype.card ι ≤ k → n ≤ k → ∃ s : ultrafilter_data, s.A ≤ F k ∧ s.ε ≤ 1 ∧ s.N ≤ 1 ∧ 1 ≤ F k * s.N ∧
    ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p) (ζ : greedy_basis_inductive W n) (σ : ℝ)
      (E : G.is_norm_on_R2 dep → probabilistic_independence_bounds.product_finite_type → ZMod (p ^ n)) {V : Type} (y : V → ι → ℤ),
      module_map_teichmuller.global_zeta_properties ζ (σ ^ 2) → probabilistic_independence_bounds.uniform_random_variable (fun ω α => E α ω) → F k ≤ σ → σ ^ 3 ≤ p →
      1 ≤ F k * G.rel_distance_mod_p_transference_main_3 s ζ E σ ∧ ∀ x x' : boolean_formula (move_type ι V), x.holds_free_lattice_evaluation (move_type.valid_encoding_structure_conditional_midpoint_protocol k) → x'.holds_free_lattice_evaluation (move_type.valid_encoding_structure_conditional_midpoint_protocol k) →
        module_map_teichmuller.unitary_approximation_setup.expression_node_count x + module_map_teichmuller.unitary_approximation_setup.expression_node_count x' ≤ k →
        |valued_lattice.rel (G.eval_mod_p_integer_lift s ζ E σ y x) (G.eval_mod_p_integer_lift s ζ E σ y x') - G.rel_distance_mod_p_transference_main_3 s ζ E σ * height_data_distance p dep (s.N * σ) y x x'| ≤
          1 / k * G.rel_distance_mod_p_transference_main_3 s ζ E σ
def exists_good_function : Prop := ∃ F : ℕ → ℕ, Computable F ∧ Monotone F ∧ good_function_property_approximation_framework F
def length_bound_condition (T : problem_data) (len : boolean_formula (move_type T.ι T.V) → boolean_formula (move_type T.ι T.V) → ℝ) (dp : T.V → T.ι → ℝ) (e : ℝ) : Prop :=
  ∀ r ∈ T.rules, ((r.pl.map fun f => dp r.z f.ϖ * f.g).sum - r.γ) * len r.S (r.K T.o) ≤
    (r.pl.map fun f => dp r.z f.ϖ * f.g * (len r.S f.P + len r.S (.atom (.t r.z {f.ϖ} r.θ)))).sum + e

def main_pigeonhole_condition (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k J₀ Q : ℕ) : Prop :=
  ∀ (J : ℝ) (pl : ℕ → φ → ι) (w : ℕ → φ → ℤ) (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : ℤ), J₀ ≤ J →
    (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j < s, (∀ f, g j f ≤ k ∧ 0 < w j f ∧ w j f ∣ M ∧ negation_vector (w j f) ≤ J / 4) ∧
      Pairwise (fun f f' => IsCoprime (w j f) (w j f')) ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ ∑ f, g j f * (negation_vector (w j f) / J)) →
    M ≠ 0 → negation_vector M ≤ k * J → ∃ q : ℕ, q.Prime ∧ ¬ (q : ℤ) ∣ M ∧ (q : ℝ) ≤ 2 * J ^ 10 ∧
    ∀ (y : ι → ℤ) (e : ι → ℕ) (ρ : κ → MvPolynomial ι ℤ),
      (∀ l, e l * Real.log q ≤ τ l * J ∧ Q * (negation_vector (y l) - e l * Real.log q) ≤ J) →
      (∀ i, height_bound_algebraic_independence k Q J (ρ i) ∧ aeval (fun l => (y l : ℚ) / (q : ℚ) ^ e l) (ρ i) = 0) →
      (∀ j < s, ∀ f, y (pl j f) = w j f) →
      ∃ (p : ℕ) (_ : Fact p.Prime), ¬ (p : ℤ) ∣ q * M ∧ k < p ∧
        ∀ z, congruence_modulus_condition q ((p : ℤ) ^ n) y e z → hilbert_nullstellensatz_core.vanishing_condition_def_hilbert_nullstellensatz_core n s k p z ρ (fun j f => X (pl j f)) g τ γ

end bounded_height_framework.E
