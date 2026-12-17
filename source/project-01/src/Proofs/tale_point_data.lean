import Proofs.matrix_reduction_bundle
import Proofs.inductive_framework_bounds

noncomputable section
namespace bounded_height_framework_2.field_jacobian_criterion_main
open MvPolynomial NumberField Module bounded_height_framework_2.V bounded_height_framework_2.V.four_distinct_indices bounded_height_framework_2.V.primcodable_structure bounded_height_framework_2.One number_field_data
open bounded_height_framework_2.algebraic_number_theory_minkowski bounded_height_framework_2.algebraic_number_theory_minkowski.approximation_teichmuller
open bounded_height_framework_2.V.height_bound_framework_2.recursive_height_bound_chain (subst)
open bounded_height_framework_2.V.graded_valuation_witt_vectors (frame_structure_ideal_saturation_main_theorems)
open bounded_height_framework_2.height_bound_implications.Core (cone_data_transcendence_cone_existence)
open diophantine_approximation_height_bounds (ht)
open Fintype (card)

section Defs
variable {F : Type} [Field F] [NumberField F]

def order (w : FinitePlace F) (x : F) : ℤ := -WithZero.log (w.maximalIdeal.valuation F x)

def padic_valuation_condition {ι : Type} (w : FinitePlace F) (x v : ι → F) : Prop :=
  ∃ c : F, w c ≤ Ideal.absNorm w.maximalIdeal.asIdeal ∧ ∀ l, w (v l / x l - c * order w (x l)) ≤ 1

def green_function_bound {σ ι : Type} [Fintype σ] [DecidableEq σ] (x : ι → F) (V : Matrix σ ι F) (G : ℝ) : Prop :=
  ∃ (S : Finset (FinitePlace F)) (o : FinitePlace F → ℝ) (o' : InfinitePlace F → ℝ), (∀ w ∉ S, o w = 0) ∧
    finrank ℚ F * G ≤ ∑ w ∈ S, o w + ∑ w : InfinitePlace F, w.mult * o' w ∧ ∀ C : Matrix σ σ F, C.det ≠ 0 →
      (∀ w, (∀ a, padic_valuation_condition w x ((C * V) a)) → o w ≤ -Real.log (w C.det)) ∧
      ∀ w : InfinitePlace F, (∀ a l, w ((C * V) a l / x l) ≤ 1) → o' w ≤ -Real.log (w C.det)

def conductor_sum {γ : Type} [Fintype γ] (c : γ → F) : ℝ := 1 + ∑ k, ht (c k)

variable {σ : Type} [Fintype σ] [DecidableEq σ] {r : ℕ} (𝓛 : system_data σ r) (c : 𝓛.γ → F)

def tangent_direction_condition (x v : σ ⊕ Fin r → F) : Prop := ∀ i, ∑ l, ring_hom_from_pq c x (pderiv (.inr l) (𝓛.ρ i)) * v l = 0

structure tale_point_data (x : σ ⊕ Fin r → F) (V : Matrix σ (σ ⊕ Fin r) F) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F) : Prop where
  ne_zero : ∀ l, x l ≠ 0
  zero : ∀ i, ring_hom_from_pq c x (𝓛.ρ i) = 0
  h_det_ne_zero_14 : aeval x (det_ratio_def fun i => subst c (𝓛.ρ i)) ≠ 0
  etale : jacobian_nondegeneracy_algebraic_independence_bounding (Finset.univ.map 𝓛.e) (fun i => subst c (𝓛.R i)) (x ∘ .inl)
  dual : ∀ i j, V i (.inl j) = if i = j then 1 else 0
  tangent : ∀ i, tangent_direction_condition 𝓛 c x (V i)
  rational_independence_exponentiation : ∀ i j, A i (.inl (𝓛.e j)) = if i = j then 1 else 0
  shift_le_x : ∀ k, tangent_direction_condition 𝓛 c x (A k) ∧
    ∀ i ∉ Finset.univ.map 𝓛.e, ∑ l, ring_hom_from_pq c (x ∘ .inl) (pderiv (.inr l) (𝓛.R i)) * A k (.inl l) = 0

def hermite_reduction_conditions {s r' : ℕ} {ι : Type} (x : ι → F) (A : Matrix (Fin s) ι F) (ν : Matrix (Fin r') ι F) (q : F → Prop) : Prop :=
  ∃ B : Fin s → ι, (A.submatrix id B).det ≠ 0 ∧ ∀ b y, (∀ j, (ν b + Matrix.vecMul y A) (B j) = 0) →
    ∀ l, q ((ν b + Matrix.vecMul y A) l / x l)

def sub_equiv_mapped_inductive {r' : ℕ} (x : σ ⊕ Fin r → F) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F) (ν : Matrix (Fin r') (σ ⊕ Fin r) F)
    (Λ : ℝ) : Prop :=
  (∀ b, tangent_direction_condition 𝓛 c x (ν b)) ∧ (∀ z : σ → F, ∃ y y', ∀ i, z i = (Matrix.vecMul y A + Matrix.vecMul y' ν) (.inl i)) ∧
    ∃ m : 𝓞 F, m ≠ 0 ∧ log_house m ≤ Λ ∧ (∀ w : FinitePlace F, hermite_reduction_conditions x A ν fun t => w (m * t) ≤ 1) ∧
      ∀ w : InfinitePlace F, hermite_reduction_conditions x A ν fun t => w t ≤ Real.exp Λ

def existence_of_auxiliary_data_solution_point_auxiliary_data (x : σ ⊕ Fin r → F) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F) (g : ℕ) (Λ : ℝ) : Prop :=
  ∃ (γ' : Type) (_ : Fintype γ') (c' : γ' → F) (r' : ℕ) (ν : Matrix (Fin r') (σ ⊕ Fin r) F), card γ' ≤ g ∧
    (∀ k, ht (c' k) ≤ Λ) ∧ r' ≤ card σ ∧ (∀ b l, bounded_rational_expression g (Sum.elim c' x) (ν b l)) ∧ sub_equiv_mapped_inductive 𝓛 c x A ν Λ

def build_normalized_data {ι : Type} {s s' r' : ℕ} (ε : Fin s → σ) (x : ι → F) (V : Matrix σ ι F) (A : Matrix (Fin s') ι F)
    (ν : Matrix (Fin r') ι F) : matrix_data_bundle ι s s' r' F :=
  ⟨x, fun l a => V (ε a) l / x l, fun l a => A a l / x l, fun l a => ν a l / x l⟩

def scaled_difference (u : Bool × Bool → Fˣ) (b : Bool) (y : F × F × ℤ × ℤ) : F :=
  y.1 / y.2.1 * (u (false, b) : F) ^ y.2.2.1 * (u (true, b) : F) ^ y.2.2.2
end Defs

def main_statement_part_one : Prop := ∀ (F : Type) [Field F] [NumberField F] (σ : Type) [Fintype σ] [DecidableEq σ]
  (r r' s K k D W l' : ℕ) (𝓛 : system_data σ r) (c : 𝓛.γ → F) (ε : Fin s ≃ σ) (x : σ ⊕ Fin r → F) (V : Matrix σ (σ ⊕ Fin r) F)
  (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F) (ν : Matrix (Fin r') (σ ⊕ Fin r) F) (J Λ : ℝ), 0 < r → s + r ≤ K → 0 < k → l' ≤ D →
  D ≤ W → 2 * k * (K * (D - l') + 4 * (K + 1) ^ 2) ≤ l' → tale_point_data 𝓛 c x V A → sub_equiv_mapped_inductive 𝓛 c x A ν Λ →
  (100 * (K + 1) * (W + 1) ^ 2 : ℕ) * (height_bound_constant_def F + Λ) ≤ J → ∑ l, ht (x l) ≤ K * J → green_function_bound x V (J / k) →
  let z := build_normalized_data ε x V A ν
  ∃ (u : Bool × Bool → Fˣ) (infinite_place_coefficient_data : InfinitePlace F → refined_local_solution_data σ s 𝓛.s r) (κ₁ : FinitePlace F → refined_local_solution_data σ s 𝓛.s r),
    (∀ b, ht (u b : F) ≤ (6 * K + 1) * J) ∧ (∀ κ ∈ Set.range infinite_place_coefficient_data ∪ Set.range κ₁, κ.analytic_extension_into_cone z W) ∧
    (∀ (w : InfinitePlace F) i, w (scaled_difference u (infinite_place_coefficient_data w).real ((infinite_place_coefficient_data w).indicator_map z i)) ≤ 1) ∧
    (∀ (w : FinitePlace F) i, w (scaled_difference u (κ₁ w).real ((κ₁ w).indicator_map z i)) ≤ 1) ∧
    finrank ℚ F * J ≤ logarithmic_height_sum_diophantine_approximation_framework_2 (fun κ : refined_local_solution_data σ s 𝓛.s r => scaled_difference u κ.real (κ.modified_energy_functional z D W l')) infinite_place_coefficient_data κ₁

variable (a : ℕ) (G : ℕ → ℕ)

def growth_bound_dichotomy : Prop := ∀ (F : Type) [Field F] [NumberField F] (σ γ' : Type) [Fintype σ] [DecidableEq σ] [Fintype γ']
  (s r r' δ g D W l' : ℕ) (𝓛 : system_data σ r) (c₀ : 𝓛.γ → F) (ε : Fin s ≃ σ) (c' : γ' → F) (x : σ ⊕ Fin r → F) V A
  (ν : Matrix (Fin r') (σ ⊕ Fin r) F) (Λ : ℝ), 0 < 𝓛.s → s + r ≤ a → r' ≤ s → l' ≤ D → D ≤ W → W ≤ a ^ 3 → 𝓛.size_bound_class g →
  card γ' ≤ g → (∀ k, ht (c' k) ≤ Λ) → (∀ i, (subst c₀ (𝓛.ρ i)).totalDegree ≤ 2 ^ δ) → tale_point_data 𝓛 c₀ x V A →
  sub_equiv_mapped_inductive 𝓛 c₀ x A ν Λ → (∀ b l, bounded_rational_expression g (Sum.elim c' x) (ν b l)) →
  (height_bound_exists_diophantine_approximation_framework_2 (G g) (G g * (conductor_sum c₀ + Λ)) fun i => x (.inl (𝓛.e i))) ∨
  ∃ (γ Φ ψ : Type) (_ : Fintype γ) (_ : Fintype Φ) (_ : Fintype ψ) (𝓜 : cone_data_transcendence_cone_existence γ 𝓛.s Φ Unit) (I : Ideal (MvPolynomial γ ℤ))
    (c : γ → F) (j : 𝓛.γ → γ) (𝒩 : auxiliary_structure_hensel_lift_main_2 σ s 𝓛.s r r' Φ ψ) (ϑ : F) (v : Φ → F), good_hypotheses (G g) 𝓜 I ∧ 𝒩.classes.size_bound_class (G g) ∧
    ideal_vanishes_at_point_diophantine_approximation_framework_2_2 I c ∧ (∀ k, ht (c k) ≤ G g * (conductor_sum c₀ + Λ)) ∧
    (∀ (S : Type) [CommRing S] (c'' : γ → S) T Θ (v' : Φ → S), ideal_vanishes_at_point_diophantine_approximation_framework_2_2 I c'' → frame_structure_ideal_saturation_main_theorems 𝓜 c'' T Θ v' →
      𝒩.parameter_size_constraints_complexity_degree_bounds 𝓛 δ D W l' (c'' ∘ j) T v') ∧
    frame_structure_ideal_saturation_main_theorems 𝓜 c (fun i => x (.inl (𝓛.e i))) ϑ v ∧ (∀ f, ht (v f) ≤ G g * (conductor_sum c₀ + Λ + ∑ l, ht (x l))) ∧
    (𝒩.name.map fun o => o.elim 0 v) = build_normalized_data ε x V A ν ∧
    ∀ κ : refined_local_solution_data σ s 𝓛.s r, κ.analytic_extension_into_cone (build_normalized_data ε x V A ν) W → κ ∈ Set.range 𝒩.fin2_decompose

def main_statement_part_three : Prop := ∀ (F : Type) [Field F] [NumberField F] (σ : Type) [Fintype σ] [DecidableEq σ] (r : ℕ) (𝓛 : system_data σ r)
  (c : 𝓛.γ → F) (K k δ l y g Q : ℕ) (x : σ ⊕ Fin r → F) V A (J Λ : ℝ), 0 < r → 0 < 𝓛.s → 0 < k → card σ + r ≤ K →
  (∀ i, (subst c (𝓛.ρ i)).totalDegree ≤ 2 ^ δ) → (K + 1) * (2 * l + δ + 10 * K + 20) ≤ 2 ^ y →
  100 * k * (K + 1) ^ 2 * (y + K + 1) ≤ l → 2 ^ (l + 1) ≤ a → 𝓛.size_bound_class g → tale_point_data 𝓛 c x V A → existence_of_auxiliary_data_solution_point_auxiliary_data 𝓛 c x A g Λ →
  (Q + 2) ^ G g * (conductor_sum c + Λ + height_bound_threshold (G g) F) ≤ J → ∑ l, ht (x l) ≤ K * J → green_function_bound x V (J / k) →
    height_bound_exists_diophantine_approximation_framework_2 (G g) (J / (Q + 1)) fun i => x (.inl (𝓛.e i))

def main_statement_specialized : Prop := ∀ (F : Type) [Field F] [NumberField F] (K k L Q s r : ℕ) (𝓛 : system_data (Fin s) r) (c : 𝓛.γ → F)
  (x : Fin s ⊕ Fin r → F) V A (J : ℝ), 0 < k → k ≤ 2 ^ L → 0 < s → 0 < r → s + r ≤ K → 𝓛.s = s → 𝓛.size_bound_class (2 ^ 2 ^ L) →
  tale_point_data 𝓛 c x V A → ((Q + 2) ^ 2 ^ 2 ^ threshold_parameter K k L : ℕ) * (conductor_sum c + height_bound_threshold (2 ^ 2 ^ threshold_parameter K k L) F) ≤ J →
  ∑ l, ht (x l) ≤ K * J → green_function_bound x V (J / k) → height_bound_exists_diophantine_approximation_framework_2 (2 ^ 2 ^ threshold_parameter K k L) (J / (Q + 1)) (x ∘ .inl)

def implication_chain_1_hensel_lift_main_2 : Prop := pi_transcendence_via_valuation → infinite_place_height_bound_number_field_height_approximation → main_statement_part_one
def theorem_chain_two_field_jacobian_criterion_main : Prop := polynomial_l1_norm_height → growth_hierarchy_axioms_number_field_approximation_and_witt_vectors → ∀ a G G', four_distinct_indices.matrix_reduction_relation a G G' → symmetry_extension_statement a G → growth_bound_dichotomy a G'
def implication_chain_3_hensel_lift_main_2 : Prop := degree_function_properties → growth_hierarchy_axioms_number_field_approximation_and_witt_vectors → main_statement_part_one → parametric_space_conclusion → ∀ a G G', four_distinct_indices.matrix_reduction_relation a G G' →
  growth_bound_dichotomy a G → prop_height_bound_statement a G → main_statement_part_three a G'
def tower_exponential_bounds : Prop := degree_function_properties → growth_hierarchy_axioms_number_field_approximation_and_witt_vectors → (∀ a, main_statement_part_three a (step_three a 8)) → main_statement_specialized

end bounded_height_framework_2.field_jacobian_criterion_main
