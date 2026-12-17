import Proofs.iterative_lattice_bound
import Proofs.modified_derivative_jacobian
import Proofs.tale_point_data

noncomputable section
namespace bounded_height_framework.number_field_height
open MvPolynomial NumberField Module Height bounded_height_framework.V bounded_height_framework.V.four_distinct_indices bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.approximation_teichmuller
open bounded_height_framework.field_jacobian_criterion_main (tale_point_data conductor_sum existence_of_auxiliary_data_solution_point_auxiliary_data green_function_bound)
open diophantine_approximation_height_bounds (ht sub_fin_succ)
open Fintype (card)

def auxiliary_height_bound_multivariable (E : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ),
    card (σ ⊕ ν) ≤ g → (∀ i, main_estimates_and_descent (2 ^ 2 ^ g) (ρ i)) →
    ∀ (F : Type) [Field F] [NumberField F] (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F), trivial_square_zero_spec ρ x v →
      has_small_degree_annihilator (E g) (x ∘ .inl) ∨ ∀ (a : InfinitePlace F → σ → σ ⊕ ν) (b : FinitePlace F → σ → σ ⊕ ν),
        (∀ w, cauchy_determinant x v (a w) ≠ 0) → (∀ w, cauchy_determinant x v (b w) ≠ 0) →
        height_sum_diophantine_approximation_framework_2_2 (cauchy_determinant x v) (fun I s => x (I s)) a b ≤
          (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) + finrank ℚ F * height_error_bound (E g) F

def height_bound_conjunction_for_g : Prop := auxiliary_height_bound_multivariable fun g => sub_fin_succ 3 (10 ^ 15 * (g + 1) ^ 5)

variable (a : ℕ) (G : ℕ → ℕ)

def iterate_growth_bounds_3 (Y : ℕ → ℕ) : Prop := ∀ (F : Type) [Field F] [NumberField F] (σ : Type) [Fintype σ] [DecidableEq σ] (r : ℕ)
  (𝓛 : system_data σ r) (c₀ : 𝓛.γ → F) (g : ℕ) (x : σ ⊕ Fin r → F) V A, (card σ + r + 1) ^ (card σ + 1) ≤ a →
  (∀ i, ∃ f, 𝓛.ρ i = rename .inr f) → 𝓛.size_bound_class g → tale_point_data 𝓛 c₀ x V A → has_small_degree_annihilator (Y g) (x ∘ .inl) ∨
    (height_bound_exists_diophantine_approximation_framework_2 (G g) (Y g * (conductor_sum c₀ + height_bound_constant_def F)) fun i => x (.inl (𝓛.e i))) ∨
    existence_of_auxiliary_data_solution_point_auxiliary_data 𝓛 c₀ x A (G g) (Y g * (conductor_sum c₀ + height_bound_constant_def F))

def algebraic_integer_approximation : Prop := ∀ (F γ σ E : Type) [Field F] [NumberField F] [Fintype γ] [Fintype σ] [DecidableEq σ] [Field E]
  [NumberField E] [Algebra F E] (s r n N : ℕ) (𝒮 : structure_submodule_embedding_data γ s (σ ⊕ Fin r)) ρ (c : γ → F) (h : ℝ) (y : Finset E)
  (z : Fin (card σ) → γ → E) q t₀ h_total_degree_bound_4, 𝒮.integral_dependence_condition ρ (algebraMap F E ∘ c) n z q t₀ h_total_degree_bound_4 → finrank F E ≤ N → y.card ≤ N →
  (n + 1) ^ ((card σ + r) ^ s + 1) ≤ N → 1 ≤ h → (∀ x ∈ y, ht x ≤ h) → (∀ b k, z b k ∈ y) →
  (∀ b I l k α, (q b I l k).coeff α ∈ insert 0 (y : Set E)) → ∃ z' : Fin (card σ) → γ → F,
    (∀ b k, ht (z' b k) ≤ (N + 2) ^ 6 * (h + height_bound_constant_def F)) ∧
    𝒮.bounded_basis_structure (algebraMap F E ∘ c) t₀ h_total_degree_bound_4 (fun b k => algebraMap F E (z' b k)) ∧
    ∀ (t : Fin s → F) (ϑ : F), 𝒮.place_good_condition c t ϑ → ∀ b, 𝒮.pderivative_vanishing_condition ρ c t ϑ (z' b) ∧ ∀ I v, 𝒮.next_lead_determinant c t ϑ I ≠ 0 →
      (∀ j, 𝒮.partial_derivative_log_ratio c t ϑ (Sum.elim (z' b) v) (I j) = 0) → ∀ l,
        (∀ w : FinitePlace F, (∀ I', w (𝒮.next_lead_determinant c t ϑ I') ≤ w (𝒮.next_lead_determinant c t ϑ I)) →
          w (𝒮.partial_derivative_log_ratio c t ϑ (Sum.elim (z' b) v) l) ≤ 1) ∧
        ∀ w : InfinitePlace F, (∀ I', w (𝒮.next_lead_determinant c t ϑ I') ≤ w (𝒮.next_lead_determinant c t ϑ I)) →
          w (𝒮.partial_derivative_log_ratio c t ϑ (Sum.elim (z' b) v) l) ≤ Real.exp ((N + 2) ^ 6 * (h + height_bound_constant_def F))

def main_height_dichotomy : Prop := ∀ (F : Type) [Field F] [NumberField F] (σ : Type) [Fintype σ] [DecidableEq σ] (r : ℕ)
  (𝓛 : system_data σ r) (c₀ : 𝓛.γ → F) (g : ℕ) (x : σ ⊕ Fin r → F) V A (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ), card σ + r ≤ a →
  (∀ i, 𝓛.ρ i = rename .inr (ρ i)) → 𝓛.size_bound_class g → tale_point_data 𝓛 c₀ x V A →
  let t := fun i => x (.inl (𝓛.e i))
  height_bound_exists_diophantine_approximation_framework_2 (G g) (G g * conductor_sum c₀) t ∨ ∃ (γ : Type) (_ : Fintype γ) (𝒮 : structure_submodule_embedding_data γ 𝓛.s (σ ⊕ Fin r)) (c : γ → F) (ϑ : F),
    𝒮.size_bound_class ρ (G g) ∧ (∀ k, ht (c k) ≤ G g * conductor_sum c₀) ∧ 𝒮.is_basis_x ρ c 𝓛.e ∧ 𝒮.place_good_condition c t ϑ ∧ 𝒮.single_entry_row c t ϑ = x ∧
    bounded_rational_expression (G g) (Sum.elim c x) ϑ ∧ (∀ j l, 𝒮.partial_derivative_log_ratio c t ϑ (Sum.elim 0 (Pi.single j 1)) l = A j l / x l) ∧
    ∀ (E : Type) [Field E] [Algebra F E] (z : Fin (card σ) → γ → F) (t₀ : Fin 𝓛.s → E) (h_total_degree_bound_4 : E) (h : ℝ),
      (∀ b k, ht (z b k) ≤ h) → 𝒮.place_good_condition (algebraMap F E ∘ c) t₀ h_total_degree_bound_4 →
      𝒮.bounded_basis_structure (algebraMap F E ∘ c) t₀ h_total_degree_bound_4 (fun b k => algebraMap F E (z b k)) →
        height_bound_exists_diophantine_approximation_framework_2 (G g) (G g * (conductor_sum c₀ + |h|)) t ∨ 𝒮.bounded_basis_structure c t ϑ z

def lattice_size_reduction : Prop := ∀ (F : Type) [Field F] [NumberField F] (σ : Type) [Fintype σ] [DecidableEq σ] (r g : ℕ)
  (𝓛 : system_data σ r) (c₀ : 𝓛.γ → F) (x : σ ⊕ Fin r → F) V A (h : ℝ), card σ ≤ a → 𝓛.size_bound_class g → tale_point_data 𝓛 c₀ x V A →
  (height_bound_exists_diophantine_approximation_framework_2 g h fun i => x (.inl (𝓛.e i))) → ∃ (witness_and_props : system_data σ r) (c' : witness_and_props.γ → F) (A' : _), witness_and_props.size_bound_class (G g) ∧
    tale_point_data witness_and_props c' x V A' ∧ witness_and_props.s < 𝓛.s ∧ conductor_sum c' ≤ conductor_sum c₀ + G g * h ∧ ∀ i f, 𝓛.ρ i = rename .inr f → witness_and_props.ρ i = rename .inr f

def height_bound_zero_lattice : Prop := ∀ (F : Type) [Field F] [NumberField F] (σ : Type) [Fintype σ] [DecidableEq σ] (r g : ℕ)
  (𝓛 : system_data σ r) (c₀ : 𝓛.γ → F) (x : σ ⊕ Fin r → F) V A, card σ + r ≤ a → 𝓛.size_bound_class g → tale_point_data 𝓛 c₀ x V A → 𝓛.s = 0 →
  ∑ l, ht (x l) ≤ G g * conductor_sum c₀

def initial_lattice_construction : Prop := ∀ (F : Type) [Field F] [NumberField F] (σ : Type) [Fintype σ] [DecidableEq σ] (r g : ℕ)
  (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (x : σ ⊕ Fin r → F) (v : σ → σ ⊕ Fin r → F), (∀ i, main_estimates_and_descent g (ρ i)) →
  (∀ l, x l ≠ 0) → trivial_square_zero_spec ρ x v → ∃ (𝓛 : system_data σ r) (c₀ : 𝓛.γ → F) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F), 𝓛.size_bound_class g ∧
    tale_point_data 𝓛 c₀ x (Matrix.of v) A ∧ 𝓛.s = card σ ∧ conductor_sum c₀ = 1 ∧ ∀ i, 𝓛.ρ i = rename .inr (ρ i)

def main_iterative_step : Prop := ∀ (F : Type) [Field F] [NumberField F] (σ : Type) [Fintype σ] [DecidableEq σ]
  (r K k δ l y g Q : ℕ) (𝓛 : system_data σ r) (c₀ : 𝓛.γ → F) (x : σ ⊕ Fin r → F) (V : Matrix σ (σ ⊕ Fin r) F)
  (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F) (H η : ℝ), 0 < r → 0 < 𝓛.s → 0 < k → card σ + r ≤ K →
  (∀ i, ∃ f : MvPolynomial (σ ⊕ Fin r) ℤ, 𝓛.ρ i = rename .inr f ∧ f.totalDegree ≤ 2 ^ δ) →
  (K + 1) * (2 * l + δ + 10 * K + 20) ≤ 2 ^ y → 100 * k * (K + 1) ^ 2 * (y + K + 1) ≤ l → 2 ^ (l + 1) ≤ a →
  𝓛.size_bound_class g → tale_point_data 𝓛 c₀ x V A → ∑ i, ht (x i) = H → green_function_bound x V (H / k) → height_bound_threshold (G (G g)) F ≤ η →
  ((Q : ℝ) + 2) ^ G (G g) * (1 + 2 ^ G g) * (conductor_sum c₀ + η) ≤ H →
    has_small_degree_annihilator (2 ^ G g) (x ∘ .inl) ∨ ∃ (witness_and_props : system_data σ r) (c' : witness_and_props.γ → F) (A' : Matrix (Fin witness_and_props.s) (σ ⊕ Fin r) F),
      witness_and_props.size_bound_class (G^[3] g) ∧ tale_point_data witness_and_props c' x V A' ∧ witness_and_props.s < 𝓛.s ∧ (∀ i f, 𝓛.ρ i = rename .inr f → witness_and_props.ρ i = rename .inr f) ∧
      conductor_sum c' ≤ conductor_sum c₀ + G^[3] g * max (2 ^ G g * (conductor_sum c₀ + η)) (H / ((Q : ℝ) + 1))

def main_diophantine_approximation_number_field_approximation_and_witt_vectors : Prop := ∀ (F : Type) [Field F] [NumberField F] (σ : Type) [Fintype σ] [DecidableEq σ] (r K k δ l y g : ℕ)
  (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (x : σ ⊕ Fin r → F) (v : σ → σ ⊕ Fin r → F), 0 < r → 0 < k → card σ + r ≤ K →
  (∀ i, (ρ i).totalDegree ≤ 2 ^ δ ∧ main_estimates_and_descent g (ρ i)) → (K + 1) * (2 * l + δ + 10 * K + 20) ≤ 2 ^ y →
  100 * k * (K + 1) ^ 2 * (y + K + 1) ≤ l → 2 ^ (l + 1) ≤ a → (∀ l, x l ≠ 0) → trivial_square_zero_spec ρ x v →
  (2 ^ G^[3 * K + 3] g ^ (2 * K + 2) : ℕ) * (1 + height_bound_threshold (G^[3 * K + 3] g) F) ≤ ∑ l, ht (x l) →
  green_function_bound x (Matrix.of v) ((∑ l, ht (x l)) / k) → has_small_degree_annihilator (2 ^ G^[3 * K + 3] g) (x ∘ .inl)

def transfer_along_index_map : Prop := ∀ (F σ ι ι' : Type) [Field F] [NumberField F] [Fintype σ] [DecidableEq σ] [Fintype ι] (x : ι → F)
  (v : σ → ι → F) (x' : ι' → F) (v' : σ → ι' → F) (f : ι → ι') (a : InfinitePlace F → σ → ι) (b : FinitePlace F → σ → ι),
  (∀ l, x l ≠ 0 → x' (f l) = x l ∧ ∀ s, v' s (f l) = v s l) → (∀ w, cauchy_determinant x v (a w) ≠ 0) →
  (∀ w, cauchy_determinant x v (b w) ≠ 0) →
    green_function_bound x' (Matrix.of v') (height_sum_diophantine_approximation_framework_2_2 (cauchy_determinant x v) (fun I s => x (I s)) a b / finrank ℚ F - card σ ^ 2)

def polynomial_system_normalization_number_field_approximation_and_witt_vectors : Prop := ∀ (F : Type) [Field F] [NumberField F] (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν]
  [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F), 0 < g → (∀ i, main_estimates_and_descent g (ρ i)) →
  trivial_square_zero_spec ρ x v → (∀ s, x (.inl s) ≠ 0) → ∃ (ρ' : Fin (card ν + 1) → MvPolynomial (σ ⊕ Fin (card ν + 1)) ℤ) (x' : _ → F)
    (v' : σ → _ → F) (f : σ ⊕ ν → σ ⊕ Fin (card ν + 1)), (∀ i, (ρ' i).totalDegree ≤ g ∧ main_estimates_and_descent (2 * g) (ρ' i)) ∧
      trivial_square_zero_spec ρ' x' v' ∧ (∀ l, x' l ≠ 0) ∧ x' ∘ .inl = x ∘ .inl ∧ ∑ l, logHeight₁ (x' l) = ∑ l, logHeight₁ (x l) ∧
      ∀ l, x l ≠ 0 → x' (f l) = x l ∧ ∀ s, v' s (f l) = v s l

def height_bound_main_2 : Prop := height_discriminant_bounds → algebraic_integer_approximation
def schanuel_height_main : Prop := height_bound_framework_2.recursive_height_bound_chain.extension_field_existence → ∀ a G G', field_lifting_and_implicit_function a G G' → height_bound_from_witness G →
  jacobian_determinant_valuation_bounds a G → growth_function_lower_bounds a G → resultant_height_bounds_3 G → coefficient_height_bound_number_field_approximation_and_witt_vectors a G → main_height_dichotomy a G'
def number_field_height_bound : Prop := degree_function_properties → option_elimination_reduction.transcendence_height_bounds → option_elimination_reduction.diophantine_vanishing → algebraic_integer_approximation →
  ∀ a G G', field_lifting_and_implicit_function a G G' → main_height_dichotomy a G → existence_of_integral_dependence_data a G → parameterization_transfer a G → definability_of_solution_set a G →
  iterate_growth_bounds_3 a G' fun g => 2 ^ G' g
def prop_universal_simple_implication : Prop := dual_extension_main_theorem.main_sieve_estimate → ∀ a G G', field_lifting_and_implicit_function a G G' → lattice_size_reduction a G'
def prop_universal_conditional_with_opaque_conclusion : Prop := ∀ a G G', field_lifting_and_implicit_function a G G' → parametrized_height_bounds.log_height_bounds_2 G → jacobian_determinant_valuation_bounds a G → height_bound_zero_lattice a G'
def prop_universal_with_power_hypothesis_conclusion : Prop := degree_function_properties → ∀ a G, dominates_tower a G → (iterate_growth_bounds_3 a G fun g => 2 ^ G g) →
  field_jacobian_criterion_main.main_statement_part_three a G → lattice_size_reduction a G → main_iterative_step a G
def main_proposition_conjunction : Prop := degree_function_properties → initial_lattice_construction → diophantine_approximation_bounds.entropy_method_data.dual_extension_main_theorem.auxiliary_sequence_bound_iterative_lattice_bound_3 → ∀ a G, dominates_tower a G →
  main_iterative_step a G → height_bound_zero_lattice a G → main_diophantine_approximation_number_field_approximation_and_witt_vectors a G
def transfer_consequence : Prop := adelic_transcendence_setup.weighted_family.nonarchimedean_bounds → transfer_along_index_map
def implication_to_frame_existence : Prop := degree_function_properties → growth_hierarchy_axioms_number_field_approximation_and_witt_vectors → height_bound_algebraic_independence.weighted_height_sum_bound_height_bound_algebraic_independence_2 → induction_scheme_wrapper_number_field_approximation_and_witt_vectors height_bound_from_witness → induction_scheme_wrapper_number_field_approximation_and_witt_vectors unique_witness_height_bound → transfer_along_index_map →
  polynomial_system_normalization_number_field_approximation_and_witt_vectors → parameter_inequality_for_approximation → (∀ a, main_diophantine_approximation_number_field_approximation_and_witt_vectors a (tower_growth_function_number_field_approximation_and_witt_vectors a)^[9 ^ 9]) → height_bound_conjunction_for_g

end bounded_height_framework.number_field_height
