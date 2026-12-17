import Proofs.auxiliary_data_height_bound

section

open scoped BigOperators
noncomputable section
namespace multivariate_polynomial_homogeneous.witt_vector_height_assembly.hensel_lift_transcendence
open bounded_height_framework MvPolynomial NumberField entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework.V
    witt_vector_height_assembly.step_finite_decomposition
  bounded_height_framework.V.algebraic_independence_bounding
open Fintype (card)

section nonvanishing_index_type_height_bound_algebraic_independence
variable {ι S : Type} [CommRing S] {n : ℕ} (M : Matrix ι (Fin n) S) (τ : Fin n → ι)

def lead (i : Fin (n + 1)) : S := (M.submatrix (τ ∘ Fin.castLE i.is_le) (Fin.castLE i.is_le)).det

def matrix_det_of_places (i : Fin n) (l : ι) : S := lead M (Function.update τ i l) i.succ
end nonvanishing_index_type_height_bound_algebraic_independence

def matrix_column_reordering_existence : Prop := ∀ (L ι : Type) [Field L] (w : AbsoluteValue L ℝ) (n : ℕ)
  (M : Matrix ι (Fin n) L) (τ₀ : Fin n ≃ ι), lead M τ₀ (Fin.last n) ≠ 0 → ∃ τ : Fin n ≃ ι,
    (∀ i, lead M τ i ≠ 0) ∧ ∀ i : Fin n, (∀ l, w (matrix_det_of_places M τ i l) ≤ w (lead M τ i.succ)) ∧ ∀ B : ℝ,
      (∀ l, w (M l i) ≤ B) → w (lead M τ i.succ) ≤ 2 ^ n * B * w (lead M τ i.castSucc) ∧
        (IsNonarchimedean w → w (lead M τ i.succ) ≤ B * w (lead M τ i.castSucc))

def column_elimination_coefficient_existence : Prop := ∀ (L ι : Type) [Field L] (n : ℕ) (M : Matrix ι (Fin n) L) (τ : Fin n → ι)
  (i : Fin n), lead M τ i.castSucc ≠ 0 → ∃ c : Fin n → L, c i = 1 ∧ (∀ j, i < j → c j = 0) ∧
    ∀ l, matrix_det_of_places M τ i l = lead M τ i.castSucc * ∑ j, M l j * c j

structure matrix_data_bundle (ι : Type) (s s' r' : ℕ) (S : Type) where
  x : ι → S
  V : ι → Fin s → S
  A : ι → Fin s' → S
  ν : ι → Fin r' → S

def matrix_data_bundle.map {ι S S' : Type} {s s' r' : ℕ} (f : S → S') (z : matrix_data_bundle ι s s' r' S) :
    matrix_data_bundle ι s s' r' S' :=
  ⟨fun l => f (z.x l), fun l a => f (z.V l a), fun l a => f (z.A l a), fun l a => f (z.ν l a)⟩

def data_structure_from_components {σ ι : Type} {s s' r' : ℕ} (ε : Fin s → σ) (x : ι → ℚ) (V : Matrix σ ι ℚ)
    (A : Matrix (Fin s') ι ℚ)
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
variable {σ : Type} [Fintype σ] [DecidableEq σ] {s s' r r' : ℕ} (κ : reduction_problem_data σ s s' r) {S : Type}
  [CommRing S]
  (z : matrix_data_bundle (σ ⊕ Fin r) s s' r' S)

def bounded_error_term (W : ℕ) : Prop := (∀ l, (κ.e l).natAbs ≤ W) ∧ (κ.kind = 0 → κ.e = 0) ∧
    (κ.kind = 1 → κ.e κ.i₀ ≠ 0)

def degree_bound_from_kind (D W : ℕ) : ℕ := ![0, D + 2 * ∑ l, (κ.e l).natAbs, W + ∑ l, (κ.e l).natAbs] κ.kind

def eval_finsupp_at_omega : Matrix (σ ⊕ Fin r) (Fin (s + r)) S := fun l c =>
  let col := fun l => Fin.append (z.V l) (fun j => if l = .inr j then (1 : S) else 0) c
  if κ.kind = 1 ∧ l ≠ κ.i₀ then κ.e κ.i₀ * col l - κ.e l * col κ.i₀ else col l

def reduction_leading_minor (i : Fin (s + r + 1)) : S := lead (κ.eval_finsupp_at_omega z) κ.τ i

def sieve_main_bound : S := (Matrix.of fun i j => z.A (κ.B i) j).det

def kind_one_indicator (i : ℕ) : ℤ := if κ.kind = 1 ∧ (κ.τ.symm κ.i₀ : ℕ) < i then 1 else 0

def indicator_map : index_type_for_evaluation (σ ⊕ Fin r) r' r → S × S × ℤ × ℤ
  | .inl (.inl (.inl none)) => (1, 1, 1, 0)
  | .inl (.inl (.inl (some l))) => (z.x l, 1, -κ.e l, 0)
  | .inl (.inl (.inr l)) => (1, z.x l, κ.e l + if κ.kind = 2 then 1 else 0, 0)
  | .inl (.inr (none, .inl _)) => (0, 1, 0, 0)
  | .inl (.inr (some l, .inl a)) => ((if κ.kind = 1 then (κ.e κ.i₀ : S) else 1) *
      lead (Matrix.of fun l' => Fin.snoc (α := fun _ => S) (z.A l') (z.ν l' a))
        (Fin.snoc (α := fun _ => σ ⊕ Fin r) κ.B l) (Fin.last _), κ.sieve_main_bound z, 0, 1)
  | .inl (.inr (none, .inr j)) => (if κ.kind =
                                    1 then matrix_det_of_places (κ.eval_finsupp_at_omega z) κ.τ (j.natAdd s) κ.i₀ else 0,
      κ.reduction_leading_minor z (j.natAdd s).succ, 1 - κ.kind_one_indicator (s + j + 1), 0)
  | .inl (.inr (some l, .inr j)) => (if κ.kind = 1 ∧ l =
                                      κ.i₀ then 0 else matrix_det_of_places (κ.eval_finsupp_at_omega z) κ.τ (j.natAdd s) l,
      κ.reduction_leading_minor z (j.natAdd s).succ, κ.kind_one_indicator (s + j) - κ.kind_one_indicator (s + j + 1), 0)
  | .inr none => (1, 1, 0, 1)
  | .inr (some j) => (κ.reduction_leading_minor z (j.natAdd s).succ,
                       (if κ.real then 2 ^ (s + r) else 1) * κ.reduction_leading_minor z (j.natAdd s).castSucc,
      κ.kind_one_indicator (s + j + 1) - κ.kind_one_indicator (s + j), 0)

def power_param (D W l' : ℕ) : S × S × ℤ × ℤ :=
  ((∏ l, z.x l) ^ D * κ.reduction_leading_minor z (Fin.last _) ^ l', κ.reduction_leading_minor z ⟨s, by omega⟩ ^ l',
    l' * (κ.kind_one_indicator (s + r) - κ.kind_one_indicator s) - κ.degree_bound_from_kind D W, -(card (σ ⊕ Fin r) * (D + 1) : ℕ))

def place_good_condition (W : ℕ) : Prop := κ.bounded_error_term W ∧ IsUnit (κ.sieve_main_bound z) ∧ ∀ i, IsUnit (κ.reduction_leading_minor z i)
end reduction_problem_data

def scaled_difference (u : Bool × Bool → ℚˣ) (b : Bool) (y : ℚ × ℚ × ℤ × ℤ) : ℚ :=
  y.1 / y.2.1 * (u (false, b) : ℚ) ^ y.2.2.1 * (u (true, b) : ℚ) ^ y.2.2.2

def finite_place_product_formula : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (r r' s K k D W l' : ℕ)
    (𝓛 : system_data σ r) (ε : Fin s ≃ σ)
  (x : σ ⊕ Fin r → ℚ) (V : Matrix σ (σ ⊕ Fin r) ℚ) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ)
  (ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ)
  (J Λ : ℝ), 0 < r → s + r ≤ K → 0 < k → l' ≤ D → D ≤ W → 2 * k * (K * (D - l') + 4 * (K + 1) ^ 2) ≤
      l' → 𝓛.good_point_structure_auxiliary_data_good_points x V A →
  𝓛.sub_equiv_mapped_inductive x A ν Λ → (8 * (K + 1) * (W + 1) ^ 2 : ℕ) * (1 + Λ) ≤ J → ∑ l,
      Height.logHeight₁ (x l) ≤ K * J →
  auxiliary_bound_property_hensel_lift_transcendence x V (J / k) → let z := data_structure_from_components ε x V A ν
  ∃ (u : Bool × Bool → ℚˣ) (infinite_place_coefficient_data : InfinitePlace ℚ → reduction_problem_data σ s 𝓛.s r)
    (κ₁ : FinitePlace ℚ → reduction_problem_data σ s 𝓛.s r), (∀ b, diophantine_approximation_height_bounds.ht (u b : ℚ) ≤ (4 * K + 1) * J) ∧
        (∀ κ ∈ Set.range infinite_place_coefficient_data ∪ Set.range κ₁, κ.place_good_condition z W) ∧
    (∀ (w : InfinitePlace ℚ) i, w (scaled_difference u (infinite_place_coefficient_data w).real ((infinite_place_coefficient_data w).indicator_map z i)) ≤ 1) ∧
    (∀ (w : FinitePlace ℚ) i, w (scaled_difference u (κ₁ w).real ((κ₁ w).indicator_map z i)) ≤ 1) ∧
    J ≤ multivariate_polynomial_homogeneous.logarithmic_height_sum_multivariate_polynomial_homogeneous (fun κ : reduction_problem_data σ s 𝓛.s r => scaled_difference u κ.real (κ.power_param z D W l')) infinite_place_coefficient_data κ₁

structure auxiliary_structure_hensel_lift_main_2 (σ : Type) (s s' r r' : ℕ) (Φ ψ : Type) where
  ε : Fin s ≃ σ
  name : matrix_data_bundle (σ ⊕ Fin r) s s' r' (Option Φ)
  span : σ → Fin s' ⊕ Fin r'
  adjoin_subalgebra : ψ → reduction_problem_data σ s s' r
  classes : computation_structure Φ (Bool × Bool) ψ (index_type_for_evaluation (σ ⊕ Fin r) r' r)

def local_constraint_prop {Φ S : Type} [CommRing S] (v : Φ → S) (b : Bool) (μ : Option (Φ × (Bool × Bool → ℤ)))
    (y : S × S × ℤ × ℤ) :
    Prop := μ.elim (y.1 = 0) fun μ =>
  y.2.1 * v μ.1 = y.1 ∧ μ.2 = Pi.single (false, b) y.2.2.1 + Pi.single (true, b) y.2.2.2

def auxiliary_structure_hensel_lift_main_2.parameter_size_constraints_complexity_degree_bounds {σ Φ ψ S : Type} [Fintype σ] [DecidableEq σ] [CommRing S] {s r r' : ℕ} (𝓛 : system_data σ r)
    (𝒩 : auxiliary_structure_hensel_lift_main_2 σ s 𝓛.s r r' Φ ψ) (δ D W l' : ℕ) (c : 𝓛.γ → S) (T : Fin 𝓛.s → S)
    (v : Φ → S) : Prop :=
  let z := 𝒩.name.map fun o => o.elim 0 v
  let tangent := fun y : σ ⊕ Fin r → S => ∀ i, ∑ l,
      mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c z.x (pderiv (.inr l) (𝓛.ρ i)) * (z.x l * y l) = 0
  ((∀ l, IsUnit (z.x l)) ∧ (∀ i, z.x (.inl (𝓛.e i)) = T i) ∧
    (∀ i, mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c z.x (𝓛.ρ i) = 0 ∧ (height_bound_framework_3.recursive_height_bound_chain.subst c (𝓛.ρ i)).totalDegree ≤
        2 ^ δ) ∧
    IsUnit (eval z.x (jacobian_matrix_outside_set fun i => height_bound_framework_3.recursive_height_bound_chain.subst c (𝓛.ρ i))) ∧
    (∀ i ∉ Finset.univ.map 𝓛.e, mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c (z.x ∘ .inl) (𝓛.R i) = 0) ∧
    IsUnit (Matrix.of fun i j => if i ∈ Finset.univ.map 𝓛.e then (if i = j then 1 else 0)
      else mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c (z.x ∘ .inl) (pderiv (.inr j) (𝓛.R i))).det) ∧
  ((∀ a b, z.x (.inl (𝒩.ε b)) * z.V (.inl (𝒩.ε b)) a = if a = b then 1 else 0) ∧
    (∀ a, tangent (z.V · a)) ∧ (∀ a, tangent (z.A · a)) ∧ (∀ a, tangent (z.ν · a)) ∧
      (∀ a, ∀ i ∉ Finset.univ.map 𝓛.e, ∑ l,
        mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c (z.x ∘ .inl) (pderiv (.inr l) (𝓛.R i)) * (z.x (.inl l) * z.A (.inl l) a) =
            0) ∧
    IsUnit (Matrix.of fun i j => Sum.elim (z.A (.inl i)) (z.ν (.inl i)) (𝒩.span j)).det) ∧
  ∀ f, (𝒩.adjoin_subalgebra f).place_good_condition z W ∧ local_constraint_prop v (𝒩.adjoin_subalgebra f).real (some (𝒩.classes.β f))
    ((𝒩.adjoin_subalgebra f).power_param z D W l') ∧ ∀ i, local_constraint_prop v (𝒩.adjoin_subalgebra f).real (𝒩.classes.z f i)
        ((𝒩.adjoin_subalgebra f).indicator_map z i)

def main_nullstellensatz_statement_hensel_lift_transcendence : Prop := ∀ (σ γ Φ ψ : Type) [Fintype σ] [DecidableEq σ] (s r r' K δ l y l' : ℕ)
    (𝓛 : system_data σ r)
  (𝓜 : number_field_height_closure.recursive_system_structure γ 𝓛.s Φ Unit) (𝒩 : auxiliary_structure_hensel_lift_main_2 σ s 𝓛.s r r' Φ ψ) (j : 𝓛.γ → γ)
  (I : Ideal (MvPolynomial γ ℤ)),
  let D := l + 10 * K + 10
  let W := K * 2 ^ l * D
  0 < r → s + r ≤ K → (K + 1) * (2 * l + δ + 10 * K + 20) ≤ 2 ^ y → l' + (r - 1) * (D + 1) =
      r * (l - y - 4) →
  (∀ (S : Type) [CommRing S] (c : γ → S) T Θ (v : Φ → S), ideal_vanishes_at_point_multivariate_polynomial_homogeneous I c →
      hensel_lifting_filtration.is_solution_def 𝓜 c T Θ v →
    𝒩.parameter_size_constraints_complexity_degree_bounds 𝓛 δ D W l' (c ∘ j) T v) →
  ∀ (p : ℕ) [Fact p.Prime], W < p → ∀ c, ideal_vanishes_at_point_multivariate_polynomial_homogeneous I c →
      bounded_degree_nonvanishing 𝓜 𝒩.classes p (2 ^ l + 1) c (20 * K * W)

def degree_bound_or_constructive_witness (a : ℕ) (G : ℕ → ℕ) : Prop :=
  ∀ (σ γ' : Type) [Fintype σ] [DecidableEq σ] [Fintype γ'] (s r r' δ g D W l' : ℕ)
  (𝓛 : system_data σ r) (ε : Fin s ≃ σ) (c' : γ' → ℚ) (x : σ ⊕ Fin r → ℚ) V A
  (ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ) (Λ : ℝ),
  0 < 𝓛.s → s + r ≤ a → r' ≤ s → l' ≤ D → D ≤ W → W ≤ a ^ 3 → 𝓛.size_parameter_class g → card γ' ≤ g →
      (∀ k, diophantine_approximation_height_bounds.ht (c' k) ≤ Λ) →
  (∀ i, (height_bound_framework_3.recursive_height_bound_chain.subst 𝓛.c (𝓛.ρ i)).totalDegree ≤ 2 ^ δ) → 𝓛.good_point_structure_auxiliary_data_good_points x V A → 𝓛.sub_equiv_mapped_inductive x A
      ν Λ →
  (∀ b l, bounded_rational_expression g (Sum.elim c' x) (ν b l)) →
  (small_height_root_exists (G g) (G g * (𝓛.height_sum_solution_point_auxiliary_data + Λ)) fun i => x (.inl (𝓛.e i))) ∨
  ∃ (γ Φ ψ : Type) (_ : Fintype γ) (_ : Fintype Φ) (_ : Fintype ψ) (𝓜 : number_field_height_closure.recursive_system_structure γ 𝓛.s Φ
      Unit)
      (I : Ideal (MvPolynomial γ ℤ))
    (c : γ → ℚ) (j : 𝓛.γ → γ) (𝒩 : auxiliary_structure_hensel_lift_main_2 σ s 𝓛.s r r' Φ ψ) (ϑ : ℚ) (v : Φ → ℚ), is_basis_x (G g) 𝓜 I ∧
        𝒩.classes.size_parameter_class (G g) ∧
    ideal_vanishes_at_point_multivariate_polynomial_homogeneous I c ∧ (∀ k, diophantine_approximation_height_bounds.ht (c k) ≤ G g * (𝓛.height_sum_solution_point_auxiliary_data + Λ)) ∧
    (∀ (S : Type) [CommRing S] (c'' : γ → S) T Θ (v' : Φ → S), ideal_vanishes_at_point_multivariate_polynomial_homogeneous I c'' →
      hensel_lifting_filtration.is_solution_def 𝓜 c'' T Θ v' → 𝒩.parameter_size_constraints_complexity_degree_bounds 𝓛 δ D W l' (c'' ∘ j) T v') ∧
    hensel_lifting_filtration.is_solution_def 𝓜 c (fun i => x (.inl (𝓛.e i))) ϑ v ∧
        (∀ f, diophantine_approximation_height_bounds.ht (v f) ≤ G g * (𝓛.height_sum_solution_point_auxiliary_data + Λ + ∑ l, diophantine_approximation_height_bounds.ht (x l))) ∧
    (𝒩.name.map fun o => o.elim 0 v) = data_structure_from_components ε x V A ν ∧
    ∀ κ : reduction_problem_data σ s 𝓛.s r, κ.place_good_condition (data_structure_from_components ε x V A ν) W → κ ∈ Set.range 𝒩.adjoin_subalgebra

def height_scaling_lemma : Prop := ∀ (s e m : ℕ) (J : ℝ) (t : Fin s → ℚ), 0 ≤ J →
  small_height_root_exists e (J / ((m * (e + 1) ^ s : ℕ) + 1)) t → number_field_height_closure.small_height_root_exists e m J t

def implication_chain_1_hensel_lift_main_2 : Prop := matrix_column_reordering_existence → column_elimination_coefficient_existence → finite_place_product_formula
def main_implication_chain_hensel_lift_transcendence : Prop :=
  valuation_filtration_witt_vectors.witt_filter_properties → column_elimination_coefficient_existence → existence_of_Q_for_polynomial_system_witt_vector_approximation_2_2 → weight_predicate_ideal → teichmuller_lift_norm_bounds →
      main_nullstellensatz_statement_hensel_lift_transcendence
def degree_bound_transfer_hensel_lift_transcendence : Prop := polynomial_l1_norm_height → fast_growing_hierarchy_witness → ∀ a G G', witt_vector_height_assembly.step_finite_decomposition.field_lifting_and_implicit_function a G G' →
    rational_function_separation_witt_vector_approximation_2 a G → degree_bound_or_constructive_witness a G'
def witness_transfer : Prop := fast_growing_hierarchy_witness → finite_place_product_formula → main_nullstellensatz_statement_hensel_lift_transcendence → ∀ a G G',
  witt_vector_height_assembly.step_finite_decomposition.field_lifting_and_implicit_function a G G' → degree_bound_or_constructive_witness a G → number_field_height_bound_witt_vector_approximation_2 a G → main_height_bound_statement_witt_vector_approximation_2 a G'
def tower_exponential_bounds : Prop := fast_growing_hierarchy_witness → height_scaling_lemma → (∀ a, main_height_bound_statement_witt_vector_approximation_2 a (tower_growth_function_number_field_approximation_and_witt_vectors a)^[9 ^ 8]) → main_theorem_statement_hensel_lift_main_2

end multivariate_polynomial_homogeneous.witt_vector_height_assembly.hensel_lift_transcendence
