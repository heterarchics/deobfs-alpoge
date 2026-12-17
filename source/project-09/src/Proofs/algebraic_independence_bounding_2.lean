module
public import Proofs.auxiliary_height_bounds
public import Proofs.algebraic_independence_bounding
public import Proofs.diophantine_approximation_witt
public import Proofs.bounded_height_computation

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding
open diophantine_approximation_height_bounds NumberField Height MvPolynomial Module
open bounded_height_framework.height_bound_implications.Core (generating_tuple_data)

def uniform_bound_existence_algebraic_independence_bounding (G : ℕ → ℕ) : Prop := ∀ (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ), Fintype.card ι ≤ k →
  Fintype.card κ ≤ k → d ≤ k → 0 < n → n ≤ k → s ≤ k → number_field_smoothness d ι κ n s k (G k) (G k)

def system_size_bound (g : ℕ) {γ Φ B : Type} [Fintype γ] [Fintype Φ] [Fintype B] {s : ℕ} (𝓜 : generating_tuple_data γ s Φ B) : Prop :=
  s + Fintype.card γ + Fintype.card Φ + Fintype.card B ≤ g ∧ main_estimates_and_descent g 𝓜.dl ∧ bounded_univariate_poly_of_mv g 𝓜.W ∧
    (∀ f, bounded_univariate_poly_of_mv g (𝓜.el f)) ∧ ∀ β, main_estimates_and_descent g (𝓜.P β)

def main_bounding_property (G : ℕ → ℕ) : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : generating_tuple_data γ s Φ B) (I : Ideal (MvPolynomial γ ℤ))
    (g : ℕ) (δ C : ℝ), 0 < s → implicit_function_property 𝓜 I → nondegeneracy_property 𝓜 I → system_size_bound g 𝓜 → 1 ≤ g * δ → C ≤ g →
    ∃ e ≤ G g, ∀ (d g' : ℕ) (r : ℝ), g + d ≤ g' → 1 ≤ g' * r → ∃ ρ : ℝ, 1 ≤ G g' * ρ ∧
      ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
        ∀ (J : ℝ) (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F), 1 + Real.log |(discr F : ℝ)| ≤ ρ * J →
          ideal_vanishes_at_point_diophantine_approximation_framework_2_2 I c → (∀ g, ht (c g) ≤ ρ * J) → ht ϑ ≤ C * J → (∀ f, ht (v f) ≤ C * J) →
          ring_hom_from_pq c t 𝓜.dl ≠ 0 → poly_eval_via_split_hom c t ϑ 𝓜.W = 0 → (∀ f, ring_hom_from_pq c t 𝓜.dl * v f = poly_eval_via_split_hom c t ϑ (𝓜.el f)) →
          ∀ a b, δ * d * J ≤ height_sum_diophantine_approximation_framework_2_2 (fun β => (v (𝓜.lattice_elem_from_scalars β))⁻¹) (fun β i => v (𝓜.fr β i)) a b →
            height_bound_exists_diophantine_approximation_framework_2 e (r * J) t

structure galois_descent_data_galois_descent_heights (σ : Type) : Type 1 where
  γ : Type
  [fintype : Fintype γ]
  U : Finset γ
  H : γ → MvPolynomial γ ℤ
  T : Finset σ
  R : σ → MvPolynomial (γ ⊕ σ) ℤ

attribute [instance] galois_descent_data_galois_descent_heights.fintype

def galois_descent_data_galois_descent_heights.bounded_complexity_framework {σ : Type} (S : galois_descent_data_galois_descent_heights σ) (g : ℕ) : Prop :=
  Fintype.card S.γ ≤ g ∧ (∀ j, main_estimates_and_descent g (S.H j)) ∧ ∀ i, main_estimates_and_descent g (S.R i)

def galois_descent_data_galois_descent_heights.extended_graph_type {σ F : Type} [Fintype σ] [Field F] (S : galois_descent_data_galois_descent_heights σ) (c : S.γ → F) (t : σ → F) : Prop :=
  jacobian_nondegeneracy_algebraic_independence_bounding S.U S.H c ∧ jacobian_nondegeneracy_algebraic_independence_bounding S.T (fun i => (aeval (Sum.elim (fun j => C (c j)) X) (S.R i) : MvPolynomial σ F)) t

def galois_descent_data_galois_descent_heights.combined_evaluation_algebraic_independence_bounding {σ F : Type} (S : galois_descent_data_galois_descent_heights σ) (c : S.γ → F) (t : σ → F) : S.U ⊕ S.T → F :=
  Sum.elim (fun j => c j) fun i => t i

def height_bound_condition_height_bound_generator_system (g : ℕ) {σ ι F : Type} [Fintype σ] [DecidableEq σ] [Fintype ι] [Field F] [NumberField F] (x : ι → F)
    (v : σ → ι → F) : Prop := ∃ (a : InfinitePlace F → σ → ι) (b : FinitePlace F → σ → ι),
  (∀ w, cauchy_determinant x v (a w) ≠ 0) ∧ (∀ w, cauchy_determinant x v (b w) ≠ 0) ∧
    (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) < height_sum_diophantine_approximation_framework_2_2 (cauchy_determinant x v) (fun I s => x (I s)) a b

def elimination_bound_property (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ)
    (S : galois_descent_data_galois_descent_heights σ), Fintype.card (σ ⊕ ν) ≤ g → (∀ i, main_estimates_and_descent g (ρ i)) → S.bounded_complexity_framework g →
    ∀ (F : Type) [Field F] [NumberField F] (g' : ℕ) (r : ℝ), g + finrank ℚ F ≤ g' → 1 ≤ g' * r →
      ∀ (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (c : S.γ → F), trivial_square_zero_spec ρ x v → S.extended_graph_type c (x ∘ .inl) → height_bound_condition_height_bound_generator_system g x v →
        G g' * (1 + Real.log |(discr F : ℝ)|) ≤ ∑ l, ht (x l) → (∀ j, G g' * ht (c j) ≤ ∑ l, ht (x l)) →
        has_small_degree_annihilator (G g) (x ∘ .inl) ∨ has_small_degree_annihilator (G g) (S.combined_evaluation_algebraic_independence_bounding c (x ∘ .inl)) ∨
          height_bound_exists_diophantine_approximation_framework_2 (G g) (r * ∑ l, ht (x l)) fun i : S.T => x (.inl i)

def iterative_reduction_property (G : ℕ → ℕ) : Prop := ∀ (g : ℕ) (σ F : Type) [Fintype σ] [Field F] [NumberField F] (S : galois_descent_data_galois_descent_heights σ)
  (c : S.γ → F) (t : σ → F), Fintype.card σ ≤ g → S.bounded_complexity_framework g → S.extended_graph_type c t →
  (has_small_degree_annihilator g (S.combined_evaluation_algebraic_independence_bounding c t) → ∃ (S' : galois_descent_data_galois_descent_heights σ) (c' : S'.γ → F), S'.bounded_complexity_framework (G g) ∧ S'.extended_graph_type c' t ∧ (∀ j', ∃ j, c' j' = c j) ∧
    (S'.T.card < S.T.card ∨ S'.T = S.T ∧ S'.U.card < S.U.card)) ∧
  ∀ r : ℝ, (height_bound_exists_diophantine_approximation_framework_2 g r fun i : S.T => t i) → ∃ (S' : galois_descent_data_galois_descent_heights σ) (c' : S'.γ → F), S'.bounded_complexity_framework (G g) ∧ S'.extended_graph_type c' t ∧
    (∀ j', (∃ j, c' j' = c j) ∨ ht (c' j') ≤ r) ∧ S'.T.card < S.T.card

def direct_vanishing_property (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ),
    Fintype.card (σ ⊕ ν) ≤ g → (∀ i, main_estimates_and_descent g (ρ i)) → ∀ (F : Type) [Field F] [NumberField F] (x : σ ⊕ ν → F)
      (v : σ → σ ⊕ ν → F), trivial_square_zero_spec ρ x v → height_bound_condition_height_bound_generator_system g x v →
      G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) ≤ ∑ l, ht (x l) → has_small_degree_annihilator (G g) (x ∘ .inl)

def height_bound_from_witness (G : ℕ → ℕ) : Prop := ∀ (g : ℕ) (F ι : Type) [Field F] [NumberField F] [Fintype ι] (w : ι → F) (x : F),
  bounded_rational_expression g w x → ht x ≤ G g * (1 + ∑ l, ht (w l))

def unique_witness_height_bound (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (σ ν F : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field F]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F), Fintype.card (σ ⊕ ν) ≤ g →
    (∀ i, main_estimates_and_descent g (ρ i)) → trivial_square_zero_spec ρ x v → (∀ v', trivial_square_zero_spec ρ x v' → v' = v) ∧ (∀ s l, bounded_rational_expression (G g) x (v s l)) ∧
      ∀ I, bounded_rational_expression (G g) x (cauchy_determinant x v I)

def shifted_bound_function_algebraic_independence_bounding (G : ℕ → ℕ) (g d : ℕ) : ℕ := G (g + d)

def all_height_bounds_conjunction_algebraic_independence_bounding (G : ℕ → ℕ) : Prop := auxiliary_height_bound_multivariable G (shifted_bound_function_algebraic_independence_bounding G) ∧ elimination_height_bounds.growth_valuation_discriminant_bounds G (shifted_bound_function_algebraic_independence_bounding G) ∧ auxiliary_height_bound_single G (shifted_bound_function_algebraic_independence_bounding G) ∧
  auxiliary_integer_sum_zero_bound G G ∧ auxiliary_singularity_bound G (shifted_bound_function_algebraic_independence_bounding G) ∧ main_auxiliary_statement G (shifted_bound_function_algebraic_independence_bounding G)

def tower_bound_function_algebraic_independence_bounding (B combined_degree_bound_bounded_height_framework : ℕ → ℕ) (k : ℕ) : ℕ :=
  (k + 2) ^ (k + 2) + ∑ j ∈ Finset.range (k + 1), (B (combined_degree_bound_bounded_height_framework j) + 1) * (combined_degree_bound_bounded_height_framework j + 1)

def iterated_tower_bound_algebraic_independence_bounding (B combined_degree_bound_bounded_height_framework : ℕ → ℕ) : ℕ → ℕ := iterated_99_composition^[7] (tower_bound_function_algebraic_independence_bounding B combined_degree_bound_bounded_height_framework)

def tower_bound_monotonicity : Prop := ∀ B combined_degree_bound_bounded_height_framework : ℕ → ℕ, finite_type_bound_property B → oracle_property combined_degree_bound_bounded_height_framework →
  good_function_structure_probabilistic_independence_bounds (tower_bound_function_algebraic_independence_bounding B combined_degree_bound_bounded_height_framework) ∧ uniform_bound_existence_algebraic_independence_bounding (tower_bound_function_algebraic_independence_bounding B combined_degree_bound_bounded_height_framework)
def log_height_bounds : Prop := ∀ G G', Lift G G' → height_bound_from_witness G'
def divisibility_cramer_rule : Prop := ∀ G G', Lift G G' → unique_witness_height_bound G'
def lift_preserves_jacobian_perturbation : Prop := ∀ G G', Lift G G' → iterative_reduction_property G'
def triple_lift_preserves_all_properties : Prop := ∀ G G', level_relation 3 G G' → bounded_complexity_framework.entropy_admissibility G'
def triple_lift_gate_property : Prop := ∀ G G', level_relation 3 G G' → uniform_bound_existence_algebraic_independence_bounding G → main_bounding_property G'
def single_lift_elimination_bound : Prop := ∀ G G', level_relation 1 G G' → lift_chain_structure G bounded_complexity_framework.entropy_admissibility → lift_chain_structure G main_bounding_property → elimination_bound_property G'
def double_lift_direct_vanishing : Prop := ∀ G G', level_relation 2 G G' → iterative_reduction_property G → elimination_bound_property G → direct_vanishing_property G'
def single_lift_goodness_transfer : Prop := ∀ G G', level_relation 1 G G' → lift_chain_structure G bounded_complexity_framework.entropy_admissibility → lift_chain_structure G direct_vanishing_property → all_height_bounds_conjunction_algebraic_independence_bounding G'

theorem main_tower_goodness_from_single_lift (f_is_additive : growth_hierarchy_axioms_algebraic_independence_bounding) (base : tower_bound_monotonicity) (next : lift_preserves_jacobian_perturbation) (size : triple_lift_preserves_all_properties) (gate : triple_lift_gate_property)
    (step : single_lift_elimination_bound) (reduce_to_single_pivot : double_lift_direct_vanishing) (extend_nnreal_function : single_lift_goodness_transfer) {B combined_degree_bound_bounded_height_framework : ℕ → ℕ}
    (bound_with_fin_indices : finite_type_bound_property B) (pass : oracle_property combined_degree_bound_bounded_height_framework) : all_height_bounds_conjunction_algebraic_independence_bounding (iterated_tower_bound_algebraic_independence_bounding B combined_degree_bound_bounded_height_framework) := by
  obtain ⟨h₀, hc⟩ := base B combined_degree_bound_bounded_height_framework bound_with_fin_indices pass
  unfold iterated_tower_bound_algebraic_independence_bounding
  generalize tower_bound_function_algebraic_independence_bounding B combined_degree_bound_bounded_height_framework = G at h₀ hc
  have up : ∀ i j, level_relation i G (iterated_99_composition^[i + j] G) := (f_is_additive _ h₀).2.2.2.2.2.2.2.2.2.1
  have good : ∀ i, good_function_structure_probabilistic_independence_bounds (iterated_99_composition^[i] G) := fun i => by
    induction i with
    | zero => exact h₀
    | succ i ih => rw [Function.iterate_succ_apply']; exact (f_is_additive _ ih).2.2.1
  have mid : ∀ i j, level_relation j (iterated_99_composition^[i] G) (iterated_99_composition^[j + i] G) := fun i j =>
    ⟨good i, fun b => by rw [Function.iterate_add_apply]⟩
  have hs : elimination_bound_property (iterated_99_composition^[4] G) :=
    step _ _ (mid 3 1) (fun _ h => size _ _ ⟨h₀, h⟩) fun _ h => gate _ _ ⟨h₀, h⟩ hc
  have hn : iterative_reduction_property (iterated_99_composition^[4] G) := next _ _ ((f_is_additive _ h₀).2.2.2.2.2.2.2.2.2.2 0 _ (up 1 3)).1
  exact extend_nnreal_function _ _ (mid 6 1) (fun _ h => size _ _ ⟨h₀, fun b => ((up 3 3).2 b).trans (h b)⟩)
    fun _ h => reduce_to_single_pivot _ _ ⟨good 4, fun b => ((mid 4 2).2 b).trans (h b)⟩ hn hs

def computable_tower_goodness_implication : Prop := computability_preservation_algebraic_independence_bounding → ∀ B combined_degree_bound_bounded_height_framework : ℕ → ℕ, Computable B → Computable combined_degree_bound_bounded_height_framework →
  all_height_bounds_conjunction_algebraic_independence_bounding (iterated_tower_bound_algebraic_independence_bounding B combined_degree_bound_bounded_height_framework) → Computable (iterated_tower_bound_algebraic_independence_bounding B combined_degree_bound_bounded_height_framework) ∧ elimination_height_bounds.exists_computable_pair_relation_with_computability

def edge_property_implies_growth_bound : Prop := ∀ e C, main_auxiliary_statement e C → pointwise_linear_growth_bound
def kernel_property_implies_diophantine_bound : Prop := ∀ e K, auxiliary_integer_sum_zero_bound e K → diophantine_approximation_bound_diophantine_approximation_height_bounds

end bounded_height_framework.V.algebraic_independence_bounding
