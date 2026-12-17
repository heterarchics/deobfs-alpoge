module

public import Proofs.bounded_vector_construction
public import Proofs.tensor_table_approximation
public import Proofs.abc_conjecture_formulation

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators

noncomputable section

namespace entropy_decomposition_determinant.module_map_teichmuller
open measure_minkowski_constructions

abbrev update_nat_field (R : ultrafilter_growth_data) (n : ℕ) : ultrafilter_growth_data := { R with n := n }

structure diophantine_triple_conditions (R : ultrafilter_growth_data) (δ : ℝ) (a b c : ℕ → ℕ) : Prop where
  pos : ∀ i, 0 < a i ∧ a i < b i
  add : ∀ i, a i + b i = c i
  distance_bound_for_approximants_probabilistic_independence_bounds : ∀ i, Nat.Coprime (a i) (b i)
  scale : ∀ i, R.J i = 2 * Real.log (c i)
  max_distance : ∀ i, Real.log (UniqueFactorizationMonoid.radical (a i * b i * c i) : ℕ) ≤ (1 - δ) * Real.log (c i)

structure factorization_data_structure (R : ultrafilter_growth_data) (r₀ : ℕ) (a b c : ℕ → ℕ) : Type 1 where
  ι : Type
  [fin : Fintype ι]
  v : ι → Fin 3
  e : ι → ℕ
  u : ι → ℕ → ℕ
  u' : ι → ℕ → ℕ
  he : ∀ f, 1 ≤ e f ∧ e f ≤ r₀ ^ 2
  eq : ∀ f i, ![a, b, c] (v f) i = u f i ^ e f * u' f i
  ok : ∀ f, (transcendental_witness.fin (u f)).base_change_data R ∧ 0 < (transcendental_witness.fin (u f)).depth R
  disjoint_spans_preserved : Pairwise fun f f' => (transcendental_witness.fin (u f)).places_are_coprime R (.fin (u f'))

attribute [instance] factorization_data_structure.fin

def natural_params_struct.τ (k : natural_params_struct) : Fin 7 → ℝ≥0 := ![k.nonneg_real_field, k.transition_from_sum_type, k.nonneg_real_field, k.transition_from_sum_type, 1, 1, 3 / 2]

section Points
variable (a b c : ℕ → ℕ)
def z₁ : triplet_structure integer_sequences := ![ring_hom_agreement_on_vanishing_elements a, ring_hom_agreement_on_vanishing_elements b, 0, 0, 0, 0, 0]
def z₂ : triplet_structure integer_sequences := ![ring_hom_agreement_on_vanishing_elements a, ring_hom_agreement_on_vanishing_elements b, ring_hom_agreement_on_vanishing_elements a, ring_hom_agreement_on_vanishing_elements b, 0, 0, 0]
def vector_x (u u' : ℕ → ℕ) : triplet_structure integer_sequences := ![ring_hom_agreement_on_vanishing_elements a, ring_hom_agreement_on_vanishing_elements b, 0, 0, ring_hom_agreement_on_vanishing_elements u, ring_hom_agreement_on_vanishing_elements u', ring_hom_agreement_on_vanishing_elements u]
def evaluate_over_D (u : ℕ → ℕ) : triplet_structure integer_sequences := ![ring_hom_agreement_on_vanishing_elements a, ring_hom_agreement_on_vanishing_elements b, ring_hom_agreement_on_vanishing_elements a, ring_hom_agreement_on_vanishing_elements b, 0, 0, ring_hom_agreement_on_vanishing_elements u]
end Points

abbrev pair_of_bounded_degree_submodules (V : Type) := boolean_formula (move_type V) × boolean_formula (move_type V)

namespace natural_params_struct
variable (k : natural_params_struct) {R : ultrafilter_growth_data} {a b c : ℕ → ℕ}
def S₁ (a b : ℕ → ℕ) : boolean_formula (move_type (triplet_structure integer_sequences)) := .atom (.t (z₁ a b) one_2 (3 * k.θ))
def S₂ (a b : ℕ → ℕ) : boolean_formula (move_type (triplet_structure integer_sequences)) := .atom (.t (z₂ a b) Finset.univ k.θ)
def edge_list_f (F : factorization_data_structure R k.r₀ a b c) (f : F.ι) : List (pair_of_bounded_degree_submodules (triplet_structure integer_sequences)) :=
  let z := vector_x a b (F.u f) (F.u' f)
  [(k.S₁ a b, .atom (.t z one_2 (3 * k.θ + k.θ)) ⊔ k.h),
    (.atom (.t z one_2 (3 * k.θ + k.θ)), up _ (k.a (F.v f) (F.e f))),
    (.atom (.t z one_2 (3 * k.θ + k.θ)), .atom (.t z {6} (3 * k.θ + k.θ)))]
def edge_list_v (a b c : ℕ → ℕ) (v : Fin 3) : List (pair_of_bounded_degree_submodules (triplet_structure integer_sequences)) :=
  let z := evaluate_over_D a b (![a, b, c] v)
  [(k.S₂ a b, .atom (.t z Finset.univ (k.θ + k.θ)) ⊔ k.h),
    (.atom (.t z Finset.univ (k.θ + k.θ)), .atom (.t (z₁ a b) one_2 (k.θ + k.θ + k.θ)) ⊔ k.h),
    (.atom (.t z Finset.univ (k.θ + k.θ)), up _ (k.d v)),
    (.atom (.t z Finset.univ (k.θ + k.θ)), .atom (.t z {6} (k.θ + k.θ)))]
open Classical in
def rule_pair_list (F : factorization_data_structure R k.r₀ a b c) : List (pair_of_bounded_degree_submodules (triplet_structure integer_sequences)) :=
  ((Finset.univ.filter fun f => 0 < k.g (F.e f)).toList.flatMap (k.edge_list_f F)) ++ k.edge_list_v a b c 1 ++ k.edge_list_v a b c 2
def last_active_index (a b : ℕ → ℕ) : pair_of_bounded_degree_submodules (triplet_structure integer_sequences) := (k.S₂ a b, up _ k.k₂)
structure parameter_constraints_weight_vector_atoms : Prop where
  θ : 0 < k.θ
  nonneg_real_field : 0 < k.nonneg_real_field ∧ k.nonneg_real_field ≤ 1
  transition_from_sum_type : 1 / 2 < k.transition_from_sum_type ∧ k.transition_from_sum_type ≤ 1
  γ₁ : 0 ≤ k.γ₁
  γ₂ : 0 ≤ k.γ₂ ∧ k.γ₂ < k.g₂
end natural_params_struct

def move_type.good_sequence_properties (R : ultrafilter_growth_data) (τ : Fin 7 → ℝ≥0) : move_type (triplet_structure integer_sequences) → Prop
  | .t z _ _ => module_map_teichmuller.good_sequence_properties R τ z
  | .c _ _ => True

def filtration_structure_module_map_teichmuller_2.ev {X : root_system_parameters} {R : ultrafilter_growth_data} {τ} (W : filtration_structure_module_map_teichmuller_2 X R τ) (s : sieve_parameter_context) (x : boolean_formula (move_type (triplet_structure integer_sequences))) : W.𝔏 :=
  (x.bind_2 (s.S R.n)).eval W.val

end entropy_decomposition_determinant.module_map_teichmuller
