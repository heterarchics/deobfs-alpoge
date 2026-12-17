module
public import Proofs.diophantine_auxiliary_estimate

@[expose] public section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.One
open MvPolynomial NumberField entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework.V bounded_height_framework.V.four_distinct_indices bounded_height_framework.V.algebraic_independence_bounding
open bounded_height_framework.V.height_bound_framework_2.recursive_height_bound_chain (subst)
open Fintype (card)
open bounded_height_framework.V.graded_valuation_witt_vectors (is_cone_point)
open bounded_height_framework.height_bound_implications.Core (auxiliary_polynomial_system_height_bound_transcendence)

section nonvanishing_index_type_field_extension_transfer
variable {ι S : Type} [CommRing S] {n : ℕ} (M : Matrix ι (Fin n) S) (τ : Fin n → ι)

def lead (i : Fin (n + 1)) : S := (M.submatrix (τ ∘ Fin.castLE i.is_le) (Fin.castLE i.is_le)).det

def reindexed_matrix_det (i : Fin n) (l : ι) : S := lead M (Function.update τ i l) i.succ
end nonvanishing_index_type_field_extension_transfer

def matrix_reduction_existence_hensel_lift_main_2_2 : Prop := ∀ (L ι : Type) [Field L] (w : AbsoluteValue L ℝ) (n : ℕ) (M : Matrix ι (Fin n) L) (τ₀ : Fin n ≃ ι),
  lead M τ₀ (Fin.last n) ≠ 0 → ∃ τ : Fin n ≃ ι, (∀ i, lead M τ i ≠ 0) ∧ ∀ i : Fin n,
    (∀ l, w (reindexed_matrix_det M τ i l) ≤ w (lead M τ i.succ)) ∧ ∀ B : ℝ, (∀ l, w (M l i) ≤ B) →
      w (lead M τ i.succ) ≤ 2 ^ n * B * w (lead M τ i.castSucc) ∧
        (IsNonarchimedean w → w (lead M τ i.succ) ≤ B * w (lead M τ i.castSucc))

def coefficient_expansion_of_next_lead_hensel_lift_main_2_2 : Prop := ∀ (L ι : Type) [Field L] (n : ℕ) (M : Matrix ι (Fin n) L) (τ : Fin n → ι) (i : Fin n),
  lead M τ i.castSucc ≠ 0 → ∃ c : Fin n → L, c i = 1 ∧ (∀ j, i < j → c j = 0) ∧
    ∀ l, reindexed_matrix_det M τ i l = lead M τ i.castSucc * ∑ j, M l j * c j

structure matrix_data_bundle (ι : Type) (s s' r' : ℕ) (S : Type) where
  x : ι → S
  V : ι → Fin s → S
  A : ι → Fin s' → S
  ν : ι → Fin r' → S

def matrix_data_bundle.map {ι S S' : Type} {s s' r' : ℕ} (f : S → S') (z : matrix_data_bundle ι s s' r' S) : matrix_data_bundle ι s s' r' S' :=
  ⟨fun l => f (z.x l), fun l a => f (z.V l a), fun l a => f (z.A l a), fun l a => f (z.ν l a)⟩

def make_rational_matrix_data {σ ι : Type} {s s' r' : ℕ} (ε : Fin s → σ) (x : ι → ℚ) (V : Matrix σ ι ℚ) (A : Matrix (Fin s') ι ℚ)
    (ν : Matrix (Fin r') ι ℚ) : matrix_data_bundle ι s s' r' ℚ :=
  ⟨x, fun l a => V (ε a) l / x l, fun l a => A a l / x l, fun l a => ν a l / x l⟩

structure reduction_problem_data (σ : Type) (s s' r : ℕ) where
  kind : Fin 3
  real : Bool
  e : σ ⊕ Fin r → ℤ
  i₀ : σ ⊕ Fin r
  τ : Fin (s + r) ≃ σ ⊕ Fin r
  B : Fin s' → σ ⊕ Fin r

namespace reduction_problem_data
variable {σ : Type} [Fintype σ] [DecidableEq σ] {s s' r r' : ℕ} (κ : reduction_problem_data σ s s' r) {S : Type} [CommRing S]
  (z : matrix_data_bundle (σ ⊕ Fin r) s s' r' S)

def branch_shift_constraint (W : ℕ) : Prop := (∀ l, (κ.e l).natAbs ≤ W) ∧ (κ.kind = 0 → κ.e = 0) ∧ (κ.kind = 1 → κ.e κ.i₀ ≠ 0)

def sup_det_log_bound (D W : ℕ) : ℕ := ![0, D + 2 * ∑ l, (κ.e l).natAbs, W + ∑ l, (κ.e l).natAbs] κ.kind

def triple_from_pair : Matrix (σ ⊕ Fin r) (Fin (s + r)) S := fun l c =>
  let col := fun l => Fin.append (z.V l) (fun j => if l = .inr j then (1 : S) else 0) c
  if κ.kind = 1 ∧ l ≠ κ.i₀ then κ.e κ.i₀ * col l - κ.e l * col κ.i₀ else col l

def indicator_polynomial (i : Fin (s + r + 1)) : S := lead (κ.triple_from_pair z) κ.τ i

def lift_to_extended_index : S := (Matrix.of fun i j => z.A (κ.B i) j).det

def kind_one_indicator (i : ℕ) : ℤ := if κ.kind = 1 ∧ (κ.τ.symm κ.i₀ : ℕ) < i then 1 else 0

def indicator_map : index_type_for_elimination (σ ⊕ Fin r) r' r → S × S × ℤ × ℤ
  | .inl (.inl (.inl none)) => (1, 1, 1, 0)
  | .inl (.inl (.inl (some l))) => (z.x l, 1, -κ.e l, 0)
  | .inl (.inl (.inr l)) => (1, z.x l, κ.e l + if κ.kind = 2 then 1 else 0, 0)
  | .inl (.inr (none, .inl _)) => (0, 1, 0, 0)
  | .inl (.inr (some l, .inl a)) => ((if κ.kind = 1 then (κ.e κ.i₀ : S) else 1) *
      lead (Matrix.of fun l' => Fin.snoc (α := fun _ => S) (z.A l') (z.ν l' a))
        (Fin.snoc (α := fun _ => σ ⊕ Fin r) κ.B l) (Fin.last _), κ.lift_to_extended_index z, 0, 1)
  | .inl (.inr (none, .inr j)) => (if κ.kind = 1 then reindexed_matrix_det (κ.triple_from_pair z) κ.τ (j.natAdd s) κ.i₀ else 0,
      κ.indicator_polynomial z (j.natAdd s).succ, 1 - κ.kind_one_indicator (s + j + 1), 0)
  | .inl (.inr (some l, .inr j)) => (if κ.kind = 1 ∧ l = κ.i₀ then 0 else reindexed_matrix_det (κ.triple_from_pair z) κ.τ (j.natAdd s) l,
      κ.indicator_polynomial z (j.natAdd s).succ, κ.kind_one_indicator (s + j) - κ.kind_one_indicator (s + j + 1), 0)
  | .inr none => (1, 1, 0, 1)
  | .inr (some j) => (κ.indicator_polynomial z (j.natAdd s).succ, (if κ.real then 2 ^ (s + r) else 1) * κ.indicator_polynomial z (j.natAdd s).castSucc,
      κ.kind_one_indicator (s + j + 1) - κ.kind_one_indicator (s + j), 0)

def modified_energy_functional (D W l' : ℕ) : S × S × ℤ × ℤ :=
  ((∏ l, z.x l) ^ D * κ.indicator_polynomial z (Fin.last _) ^ l', κ.indicator_polynomial z ⟨s, by omega⟩ ^ l',
    l' * (κ.kind_one_indicator (s + r) - κ.kind_one_indicator s) - κ.sup_det_log_bound D W, -(card (σ ⊕ Fin r) * (D + 1) : ℕ))

def analytic_extension_into_cone (W : ℕ) : Prop := κ.branch_shift_constraint W ∧ IsUnit (κ.lift_to_extended_index z) ∧ ∀ i, IsUnit (κ.indicator_polynomial z i)
end reduction_problem_data

def derivation_quotient_rule_derivation_quotient_extension (u : Bool × Bool → ℚˣ) (b : Bool) (y : ℚ × ℚ × ℤ × ℤ) : ℚ :=
  y.1 / y.2.1 * (u (false, b) : ℚ) ^ y.2.2.1 * (u (true, b) : ℚ) ^ y.2.2.2

def finite_place_product_formula : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (r r' s K k D W l' : ℕ) (𝓛 : number_field_data_structure_derivations_and_power_series_independence σ r) (ε : Fin s ≃ σ)
  (x : σ ⊕ Fin r → ℚ) (V : Matrix σ (σ ⊕ Fin r) ℚ) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ) (ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ)
  (J Λ : ℝ), 0 < r → s + r ≤ K → 0 < k → l' ≤ D → D ≤ W → 2 * k * (K * (D - l') + 4 * (K + 1) ^ 2) ≤ l' → 𝓛.solution_point_data x V A →
  𝓛.sub_equiv_mapped_inductive x A ν Λ → (8 * (K + 1) * (W + 1) ^ 2 : ℕ) * (1 + Λ) ≤ J → ∑ l, Height.logHeight₁ (x l) ≤ K * J →
  green_function_bound x V (J / k) → let z := make_rational_matrix_data ε x V A ν
  ∃ (u : Bool × Bool → ℚˣ) (infinite_place_coefficient_data : InfinitePlace ℚ → reduction_problem_data σ s 𝓛.s r) (κ₁ : FinitePlace ℚ → reduction_problem_data σ s 𝓛.s r),
    (∀ b, diophantine_approximation_height_bounds.ht (u b : ℚ) ≤ (4 * K + 1) * J) ∧ (∀ κ ∈ Set.range infinite_place_coefficient_data ∪ Set.range κ₁, κ.analytic_extension_into_cone z W) ∧
    (∀ (w : InfinitePlace ℚ) i, w (derivation_quotient_rule_derivation_quotient_extension u (infinite_place_coefficient_data w).real ((infinite_place_coefficient_data w).indicator_map z i)) ≤ 1) ∧
    (∀ (w : FinitePlace ℚ) i, w (derivation_quotient_rule_derivation_quotient_extension u (κ₁ w).real ((κ₁ w).indicator_map z i)) ≤ 1) ∧
    J ≤ logarithmic_height_sum_diophantine_approximation_framework_2 (fun κ : reduction_problem_data σ s 𝓛.s r => derivation_quotient_rule_derivation_quotient_extension u κ.real (κ.modified_energy_functional z D W l')) infinite_place_coefficient_data κ₁

structure auxiliary_structure_hensel_lift_main_2 (σ : Type) (s s' r r' : ℕ) (Φ ψ : Type) where
  ε : Fin s ≃ σ
  name : matrix_data_bundle (σ ⊕ Fin r) s s' r' (Option Φ)
  span : σ → Fin s' ⊕ Fin r'
  local_deriv_bound : ψ → reduction_problem_data σ s s' r
  classes : computation_structure Φ (Bool × Bool) ψ (index_type_for_elimination (σ ⊕ Fin r) r' r)

def lifts_to_algebra_hom {Φ S : Type} [CommRing S] (v : Φ → S) (b : Bool) (μ : Option (Φ × (Bool × Bool → ℤ))) (y : S × S × ℤ × ℤ) :
    Prop := μ.elim (y.1 = 0) fun μ =>
  y.2.1 * v μ.1 = y.1 ∧ μ.2 = Pi.single (false, b) y.2.2.1 + Pi.single (true, b) y.2.2.2

def auxiliary_structure_hensel_lift_main_2.parameter_size_constraints_complexity_degree_bounds {σ Φ ψ S : Type} [Fintype σ] [DecidableEq σ] [CommRing S] {s r r' : ℕ} (𝓛 : number_field_data_structure_derivations_and_power_series_independence σ r)
    (𝒩 : auxiliary_structure_hensel_lift_main_2 σ s 𝓛.s r r' Φ ψ) (δ D W l' : ℕ) (c : 𝓛.γ → S) (T : Fin 𝓛.s → S) (v : Φ → S) : Prop :=
  let z := 𝒩.name.map fun o => o.elim 0 v
  let tangent := fun y : σ ⊕ Fin r → S => ∀ i, ∑ l, ring_hom_from_pq c z.x (pderiv (.inr l) (𝓛.ρ i)) * (z.x l * y l) = 0
  ((∀ l, IsUnit (z.x l)) ∧ (∀ i, z.x (.inl (𝓛.e i)) = T i) ∧
    (∀ i, ring_hom_from_pq c z.x (𝓛.ρ i) = 0 ∧ (subst c (𝓛.ρ i)).totalDegree ≤ 2 ^ δ) ∧
    IsUnit (eval z.x (wit_jacobian_determinant fun i => subst c (𝓛.ρ i))) ∧
    (∀ i ∉ Finset.univ.map 𝓛.e, ring_hom_from_pq c (z.x ∘ .inl) (𝓛.R i) = 0) ∧
    IsUnit (Matrix.of fun i j => if i ∈ Finset.univ.map 𝓛.e then (if i = j then 1 else 0)
      else ring_hom_from_pq c (z.x ∘ .inl) (pderiv (.inr j) (𝓛.R i))).det) ∧
  ((∀ a b, z.x (.inl (𝒩.ε b)) * z.V (.inl (𝒩.ε b)) a = if a = b then 1 else 0) ∧ (∀ a, tangent (z.V · a)) ∧
    (∀ a, tangent (z.A · a)) ∧ (∀ a, tangent (z.ν · a)) ∧ (∀ a, ∀ i ∉ Finset.univ.map 𝓛.e,
      ∑ l, ring_hom_from_pq c (z.x ∘ .inl) (pderiv (.inr l) (𝓛.R i)) * (z.x (.inl l) * z.A (.inl l) a) = 0) ∧
    IsUnit (Matrix.of fun i j => Sum.elim (z.A (.inl i)) (z.ν (.inl i)) (𝒩.span j)).det) ∧
  ∀ f, (𝒩.local_deriv_bound f).analytic_extension_into_cone z W ∧ lifts_to_algebra_hom v (𝒩.local_deriv_bound f).real (some (𝒩.classes.β f)) ((𝒩.local_deriv_bound f).modified_energy_functional z D W l') ∧
    ∀ i, lifts_to_algebra_hom v (𝒩.local_deriv_bound f).real (𝒩.classes.z f i) ((𝒩.local_deriv_bound f).indicator_map z i)

def parametric_space_conclusion : Prop := ∀ (σ γ Φ ψ : Type) [Fintype σ] [DecidableEq σ] (s r r' K δ l y l' : ℕ) (𝓛 : number_field_data_structure_derivations_and_power_series_independence σ r)
  (𝓜 : auxiliary_polynomial_system_height_bound_transcendence γ 𝓛.s Φ Unit) (𝒩 : auxiliary_structure_hensel_lift_main_2 σ s 𝓛.s r r' Φ ψ) (j : 𝓛.γ → γ) (I : Ideal (MvPolynomial γ ℤ)),
  let D := l + 10 * K + 10
  let W := K * 2 ^ l * D
  0 < r → s + r ≤ K → (K + 1) * (2 * l + δ + 10 * K + 20) ≤ 2 ^ y → l' + (r - 1) * (D + 1) = r * (l - y - 4) →
  (∀ (S : Type) [CommRing S] (c : γ → S) T Θ (v : Φ → S), complex_algebraic_independence_condition I c → is_cone_point 𝓜 c T Θ v →
    𝒩.parameter_size_constraints_complexity_degree_bounds 𝓛 δ D W l' (c ∘ j) T v) →
  ∀ (p : ℕ) [Fact p.Prime], W < p → ∀ c, complex_algebraic_independence_condition I c → bounded_degree_existence_number_field_approximation_and_witt_vectors 𝓜 𝒩.classes p (2 ^ l + 1) c (20 * K * W)

def growth_bound_dichotomy (a : ℕ) (G : ℕ → ℕ) : Prop := ∀ (σ γ' : Type) [Fintype σ] [DecidableEq σ] [Fintype γ'] (s r r' δ g D W l' : ℕ)
  (𝓛 : number_field_data_structure_derivations_and_power_series_independence σ r) (ε : Fin s ≃ σ) (c' : γ' → ℚ) (x : σ ⊕ Fin r → ℚ) V A (ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ) (Λ : ℝ),
  0 < 𝓛.s → s + r ≤ a → r' ≤ s → l' ≤ D → D ≤ W → W ≤ a ^ 3 → 𝓛.has_nat_size g → card γ' ≤ g → (∀ k, diophantine_approximation_height_bounds.ht (c' k) ≤ Λ) →
  (∀ i, (subst 𝓛.c (𝓛.ρ i)).totalDegree ≤ 2 ^ δ) → 𝓛.solution_point_data x V A → 𝓛.sub_equiv_mapped_inductive x A ν Λ →
  (∀ b l, bounded_rational_expression g (Sum.elim c' x) (ν b l)) →
  (height_bound_exists_diophantine_approximation_framework_2 (G g) (G g * (𝓛.log_height_with_one + Λ)) fun i => x (.inl (𝓛.e i))) ∨
  ∃ (γ Φ ψ : Type) (_ : Fintype γ) (_ : Fintype Φ) (_ : Fintype ψ) (𝓜 : auxiliary_polynomial_system_height_bound_transcendence γ 𝓛.s Φ Unit) (I : Ideal (MvPolynomial γ ℤ))
    (c : γ → ℚ) (j : 𝓛.γ → γ) (𝒩 : auxiliary_structure_hensel_lift_main_2 σ s 𝓛.s r r' Φ ψ) (ϑ : ℚ) (v : Φ → ℚ), good_hypotheses (G g) 𝓜 I ∧ 𝒩.classes.has_nat_size (G g) ∧
    complex_algebraic_independence_condition I c ∧ (∀ k, diophantine_approximation_height_bounds.ht (c k) ≤ G g * (𝓛.log_height_with_one + Λ)) ∧
    (∀ (S : Type) [CommRing S] (c'' : γ → S) T Θ (v' : Φ → S), complex_algebraic_independence_condition I c'' → is_cone_point 𝓜 c'' T Θ v' →
      𝒩.parameter_size_constraints_complexity_degree_bounds 𝓛 δ D W l' (c'' ∘ j) T v') ∧
    is_cone_point 𝓜 c (fun i => x (.inl (𝓛.e i))) ϑ v ∧ (∀ f, diophantine_approximation_height_bounds.ht (v f) ≤ G g * (𝓛.log_height_with_one + Λ + ∑ l, diophantine_approximation_height_bounds.ht (x l))) ∧
    (𝒩.name.map fun o => o.elim 0 v) = make_rational_matrix_data ε x V A ν ∧
    ∀ κ : reduction_problem_data σ s 𝓛.s r, κ.analytic_extension_into_cone (make_rational_matrix_data ε x V A ν) W → κ ∈ Set.range 𝒩.local_deriv_bound

def core_height_transfer_hensel_lift_main_2_2 : Prop := ∀ (s e m : ℕ) (J : ℝ) (t : Fin s → ℚ), 0 ≤ J →
  height_bound_exists_diophantine_approximation_framework_2 e (J / ((m * (e + 1) ^ s : ℕ) + 1)) t → height_bound_implications.Core.uniform_shift_bound_section_bundle_quotient e m J t

def implication_chain_1_hensel_lift_main_2 : Prop := matrix_reduction_existence_hensel_lift_main_2_2 → coefficient_expansion_of_next_lead_hensel_lift_main_2_2 → finite_place_product_formula
def implication_chain_2_hensel_lift_main_2 : Prop :=
  abelian_data.witt_filtration_axioms_witt_vector_valuation_filtration_2 → coefficient_expansion_of_next_lead_hensel_lift_main_2_2 → wit_good_polynomial_existence → weight_predicate_ideal → teichmuller_lift_norm_bounds → parametric_space_conclusion
def theorem_chain_two_field_jacobian_criterion_main : Prop := polynomial_l1_norm_height → growth_hierarchy_axioms_number_field_approximation_and_witt_vectors → ∀ a G G', four_distinct_indices.matrix_reduction_step a G G' → symmetry_extension_statement a G → growth_bound_dichotomy a G'
def implication_chain_3_hensel_lift_main_2 : Prop := growth_hierarchy_axioms_number_field_approximation_and_witt_vectors → finite_place_product_formula → parametric_space_conclusion → ∀ a G G', four_distinct_indices.matrix_reduction_step a G G' → growth_bound_dichotomy a G →
  witt_vector_height_bound_number_field_approximation_and_witt_vectors a G → main_estimate_number_field_approximation_and_witt_vectors a G'
def tower_exponential_bounds : Prop := growth_hierarchy_axioms_number_field_approximation_and_witt_vectors → core_height_transfer_hensel_lift_main_2_2 → (∀ a, main_estimate_number_field_approximation_and_witt_vectors a (tower_growth_function_number_field_approximation_and_witt_vectors a)^[9 ^ 8]) → main_theorem_statement_hensel_lift_main_2

end bounded_height_framework.One
