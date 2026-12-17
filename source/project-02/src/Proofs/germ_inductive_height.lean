module
public import Proofs.hasse_derivative_valuation

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.height_bound_roth_theorem
open Matrix Height bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.adelic_transcendence_setup
open Fintype (card)

namespace Germ
variable (𝒢 : Germ ℚ) (a X L : ℕ) (J : ℝ) {ι β : Type} [Fintype ι] [Fintype β] [DecidableEq β] {r : ℕ} (f : ι → 𝒢.K)
  (v : Fin r → Derivation ℚ 𝒢.K 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K)

def germ_base_hypothesis : Prop := 𝒢.finite_intermediate_fields a X L J f ∧ LinearIndependent ℚ (𝒢.row_at_label 𝒢.D f).row ∧ 𝒢.is_t_function_of_n X L v u ∧
  lie_subalgebra_adelic_transcendence_setup (Submodule.span 𝒢.K (Set.range v))

def germ_height_bound (G : ℝ) : Prop := witt_vector_bound (𝒢.z.val ∘ f) (𝒢.row_at_label v f) (𝒢.row_at_label u f) G

def germ_existence_condition : Prop := ∃ (I : Fin r → ι) (n : ℕ) (y : Fin n → 𝒢.K), wronskian_determinant_diophantine_approximation_framework_2_2 v (f ∘ I) ≠ 0 ∧ n ≤ a ∧
  (∀ k, 𝒢.is_wth_power_form X L (y k) ∧ ∀ i, v i (y k) = 0) ∧ ∑ k, logHeight₁ (𝒢.z.val (y k)) ≤ a * J ∧ separated_polynomial_existence a y (f ∘ I) f

def germ_extension_condition (Λ : ℝ) : Prop := ∃ (n : ℕ) (f' : Fin n → 𝒢.K), 𝒢.finite_intermediate_fields a X L J (Sum.elim f f') ∧
  exists_nonzero_small_dual (𝒢.z.val ∘ Sum.elim f f') (𝒢.row_at_label v (Sum.elim f f')) (Real.exp Λ)
end Germ

def up (r a : ℕ) : ℕ := (a + 3) ^ (40 * (r + 1) ^ 2)

def summand_weight : ℕ → ℕ → ℕ
  | 0, _ => 1
  | r + 1, a => (threshold_power (tower_exponent_bound_height_bound_roth_theorem r (up r (up r a)) ^ 4) 13 * summand_weight r (up r (up r a))) ^ (2 * r + 6)

def germ_inductive_step_one : Prop := ∀ (𝒢 : Germ ℚ) (a a' k X L r : ℕ) (J : ℝ) (ι β : Type) [Fintype ι] [Fintype β] (f : ι → 𝒢.K)
  (v : Fin r → Derivation ℚ 𝒢.K 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K), 0 < k → k ≤ a → up r a ≤ a' →
  𝒢.commutator_square_condition a' X L (L + threshold_power a' 7) J → 𝒢.germ_base_hypothesis a X L J f v u →
    𝒢.germ_extension_condition a' X (L + threshold_power a' 7) J f v (J / k) ∨ 𝒢.germ_existence_condition a' X (L + threshold_power a' 7) J f v

def main_assembly_and_implication_chain : Prop := ∀ (𝒢 : Germ ℚ) (a a' k X L r : ℕ) (J : ℝ) (ι β : Type) [Fintype ι] [Fintype β] [DecidableEq β]
  (f : ι → 𝒢.K) (v : Fin r → Derivation ℚ 𝒢.K 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K), 0 < k → k ≤ a →
  tower_exponent_bound_height_bound_roth_theorem r a ^ 4 ≤ a' → 𝒢.commutator_square_condition a' X L (threshold_power a' 11 * L) J → 𝒢.germ_base_hypothesis a X L J f v u →
  𝒢.germ_existence_condition a X L J f v → ¬ 𝒢.germ_height_bound f v u (2 * J / k)

def germ_inductive_step_three : Prop := ∀ (𝒢 : Germ ℚ) (a a' k A X L r : ℕ) (J G Λ : ℝ) (ι β : Type) [Fintype ι] [Fintype β]
  [DecidableEq β] (f : ι → 𝒢.K) (v : Fin r → Derivation ℚ 𝒢.K 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K), 0 < k → k ≤ a →
  up r a ≤ a' → threshold_power a' 10 ≤ A → 𝒢.commutator_square_condition a' X L (A ^ (2 * r + 3) * L) J → 𝒢.germ_base_hypothesis a X L J f v u → 0 ≤ G →
  𝒢.germ_height_bound f v u G → -J ≤ Λ → exists_nonzero_small_dual (𝒢.z.val ∘ f) (𝒢.row_at_label v f) (Real.exp (-Λ)) →
    ∃ (𝒢' : Germ ℚ) (X' L' n r' b : ℕ) (f' : Fin n → 𝒢'.K) (v' : Fin r' → Derivation ℚ 𝒢'.K 𝒢'.K)
      (u' : Fin b → Derivation ℚ 𝒢'.K 𝒢'.K), r' < r ∧ 𝒢'.commutator_square_condition a' X' L' (A * L') J ∧ 𝒢'.germ_base_hypothesis a' X' L' J f' v' u' ∧
        𝒢'.germ_height_bound f' v' u' (G + min Λ (r * Λ) - 2 * J / k)

def germ_inductive_step_four : Prop := ∀ (n : ℕ) (𝒢 : Germ ℚ) (a k X L r : ℕ) (J : ℝ) (ι β : Type) [Fintype ι] [Fintype β]
  [DecidableEq β] (f : ι → 𝒢.K) (v : Fin r → Derivation ℚ 𝒢.K 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K), r < n → 0 < k →
  k ≤ a → 𝒢.commutator_square_condition a X L (summand_weight n a * L) J → 𝒢.germ_base_hypothesis a X L J f v u → ¬ 𝒢.germ_height_bound f v u ((n + 2) ^ 2 * J / k)

def germ_linear_independence_bound : Prop := ∀ (𝒢 : Germ ℚ) (s a k X L : ℕ) (J : ℝ) (ι : Type) [Fintype ι] (f : ι → 𝒢.K), 𝒢.s ≤ s → 0 < k →
  k ≤ a → 𝒢.commutator_square_condition a X L (summand_weight (s + 1) a * L) J → 𝒢.finite_intermediate_fields a X L J f → LinearIndependent ℚ (𝒢.row_at_label 𝒢.D f).row →
    good_frame_structure_lattice_embedding_norm_bounds (𝒢.z.val ∘ f) (𝒢.row_at_label 𝒢.D f) (Real.exp ((s + 4) ^ 2 * J / k))

def growth_function_monotonicity_and_bound_height_bound_roth_theorem_2 : Prop := (∀ r r' a a', r ≤ r' → a ≤ a' → a ≤ up r a ∧ up r a ≤ up r' a' ∧ a ≤ tower_exponent_bound_height_bound_roth_theorem r a ∧
    tower_exponent_bound_height_bound_roth_theorem r a ≤ tower_exponent_bound_height_bound_roth_theorem r' a' ∧ 0 < summand_weight r a ∧ summand_weight r a ≤ summand_weight r' a') ∧
  ∀ r a, summand_weight r a ≤ 2 ^ ((100 * (r + 1)) ^ (10 * (r + 1)) * (Nat.log 2 a + 3))

def valuation_weight_and_derivation_bounds : Prop := modular_forms_eisenstein_galois.main_hypotheses_bundle_main_approximation_theorem → local_graded_module_axiom → germ_closure_properties_height_bound_roth_theorem_2 → wit_jacobian_composition → germ_dual_derivations → independent_derivations_injectivity_height_bound_roth_theorem_2 →
  growth_function_monotonicity_and_bound_height_bound_roth_theorem_2 → germ_linear_independent_polynomials → matrix_word_data → main_assembly_and_implication_chain
def germ_strip_height_bounds : Prop := submatrix_bound_and_trivial_cases → germ_closure_properties_height_bound_roth_theorem_2 → growth_function_monotonicity_and_bound_height_bound_roth_theorem_2 → germ_inductive_step_one → main_assembly_and_implication_chain → germ_inductive_step_three → germ_inductive_step_four
def main_implication_chain_three_height_bound_roth_theorem : Prop := submatrix_bound_and_trivial_cases → main_alternative → germ_closure_properties_height_bound_roth_theorem_2 → growth_function_monotonicity_and_bound_height_bound_roth_theorem_2 → germ_inductive_step_three → germ_inductive_step_four → germ_linear_independence_bound

end bounded_height_framework.V.height_bound_roth_theorem
