import Proofs.transcendence_conditions
import Proofs.transcendence_adjoin_prop
import Proofs.iterated_ackermann_bounds

set_option autoImplicit false
noncomputable section
namespace transcendence_main_conjectures.W
open MvPolynomial IntermediateField Set GT Module
open derivation_approximation_framework (uniform_bound_alg_closed for_alg_closed_char_zero for_all_finite_index_char_zero uniform_bound_forall entropy_method_data tangent_space_structure field_extension_finitely_generated cone_small_valuation full_diophantine_data derivation_on_ideal_derivation_extension_algebraic transcendence_basis_special_element uniform_random_variable is_orthogonal_all_levels cubic_rational_function_identity growth_parameters algebraic_elements_in_bottom ht pred_intersection)
open reduction_valuation_roth (witt_ideal Over value_group_of_family)
open transcendence_bounded_freeness.dual_pair_separation.J (wronskian_det_derivation_valuation_bounds_6)
open Fintype (card)
open special_subvariety_dynamical_conjectures (dual_algebraic_closure_Q)
open scoped Classical
def bounded_growth_witness (d : ℕ) (P : ℕ → ℕ → Prop) : Prop := ∃ c : ℕ → ℕ, (∀ s, c s ≤ E (100 ^ d) s) ∧ ∀ s, P s (c s)
section feasible_set_def
variable (k : Type) {K ι κ : Type} [Field k] [Field K] [Algebra k K] [Fintype ι] [Fintype κ]
def hensel_lift_main (z : ι → K) (c : ℕ) (x : κ → K) : Prop := ∃ φ ≠ (0 : K), ∀ O, Over k O → O.valuation φ * ht x O ≤ ht z O ^ c
def stabilized_up_to_n (A : Finset K) (a : K) : Prop := ∀ O : ValuationSubring K, Over k O → (∀ b ∈ A, b ∈ O) → a ∈ O
def entropy_condition (F : Set K) (O : ValuationSubring K) : Prop := ∀ δ : Derivation ℤ K K, is_orthogonal_all_levels δ O F → is_orthogonal_all_levels δ O univ
variable (σ : Type) [Fintype σ] [DecidableEq σ]
def valuation_derivation_degree (A : Finset K) (O : ValuationSubring K) : Prop := (∀ b ∈ A, b ∈ O) ∧ ∃ (u : σ → K) (i : σ), transcendence_basis_special_element k O u i ∧ ∀ j ≠ i, u j ∈ A
variable {σ}
structure valuation_triviality_structure (T : Set K) (A : Finset K) (β : K) (h : σ → K) : Prop where
  mem : β ∈ A ∧ β ≠ 0 ∧ ∀ i, h i ∈ A
  unit : ∀ O : ValuationSubring K, Over k O → (∀ b ∈ A, b ∈ O) → O.valuation β = 1 → ∀ τ ∈ T ∪ range h, O.valuation τ = 1
  shift_deriv : ∃ D, tangent_space_structure (k := k) h D ∧ ∀ i, stabilized_up_to_n k A (h i * D i β / β) ∧ ∀ a, stabilized_up_to_n k A a → stabilized_up_to_n k A (h i * D i a)
variable (σ) in
def type_c (T Ξ : Set K) : Prop := ∀ O : ValuationSubring K, Over k O → ∃ (A : Finset K) (β : K) (h : σ → K), ↑A ⊆ Ξ ∧ (∀ b ∈ A, b ∈ O) ∧ valuation_triviality_structure k T A β h
def ratio_shift_condition (x : ι → K) (O : ValuationSubring K) (b : ι) (J : σ → ι) : Prop := let y := fun a => x (J a) / x b; pivot_condition k x σ O b ∧ (valuation_subring_integrality_condition_def k O y ∨ range y ⊆ range x ∧ ∃ i, transcendence_basis_special_element k O y i)
variable {k}
def bounded_degree_condition_witness_weighted_valuation (D : σ → Derivation k K K) (x : ι → K) : Prop := ∀ m g, (∀ O b (J : σ → ι), ratio_shift_condition k x O b J → cone_small_valuation D O m g 1) → g ∈ cubic_rational_function_identity D m
end feasible_set_def

def complexity_bound_axioms_ackermann_growth_bounds_2 : Prop := uniform_bound_alg_closed fun k K _ _ _ => ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (z : ι → K) (x : κ → K) c c', (range x ⊆ insert 1 (range z) → hensel_lift_main k z 1 x) ∧ (hensel_lift_main k z c x → (c ≤ c' → hensel_lift_main k z c' x) ∧
  (∀ i, hensel_lift_main k z c ![x i]) ∧ ∀ (μ : Type) [Fintype μ] (w : μ → K), hensel_lift_main k x c' w → hensel_lift_main k z (c * c') w) ∧ ((∀ i, hensel_lift_main k z c ![x i]) → hensel_lift_main k z (card κ * c) x ∧ hensel_lift_main k z (card κ * c) fun I : Finset κ => ∏ i ∈ I, x i) ∧
  ∀ a b, hensel_lift_main k z c ![a] → hensel_lift_main k z c' ![b] → hensel_lift_main k z (c + c') ![a * b] ∧ hensel_lift_main k z (c + c') ![a / b] ∧ hensel_lift_main k z (c + c') ![a - b] ∧ ∀ p, hensel_lift_main k z (p * c) ![a ^ p]
def algebraic_integral_closure : Prop := uniform_bound_forall fun k K σ _ _ _ _ _ _ _ => ∀ A : Finset K, Algebra.IsAlgebraic (adjoin k (A : Set K)) K → ∀ a, (∀ O, valuation_derivation_degree k σ A O → a ∈ O) → stabilized_up_to_n k A a
def reduction_condition_transcendence_bounded_freeness : Prop := for_all_finite_index_char_zero fun k K σ _ _ _ _ _ => ∀ A O (δ : Derivation k K K), valuation_derivation_degree k σ A O → (∀ R : Subalgebra k K, (∀ b ∈ A, b ∈ R) → adjoin k (R : Set K) = ⊤ → (∀ a ∈ R, a ∈ O ∧ δ a ∈ R) → is_orthogonal_all_levels δ O univ) ∧
  ∀ β ≠ (0 : K), O.valuation β < 1 → (∀ b ∈ A, δ b ∈ O) → δ β / β ∈ O → ∀ c, O.valuation (δ c) ≤ O.valuation c
def derivation_scaling_condition : Prop := uniform_bound_forall fun k _ σ _ _ _ _ _ h D => ∀ T A β, valuation_triviality_structure k T A β h → (∀ i, ∀ τ ∈ T, stabilized_up_to_n k A (h i * D i τ / τ)) ∧
  ∀ O, valuation_derivation_degree k σ A O → (O.valuation β = 1 → valuation_subring_integrality_condition_def k O h) ∧ (O.valuation β < 1 → ∀ i c, O.valuation (h i * D i c) ≤ O.valuation c)
def transcendental_extension_step : Prop := entropy_method_data fun k F K _ _ _ _ _ _ => ∀ n (t : K) (S : Finset F) (T Ξ : Set F), Transcendental F t → adjoin F {t} = ⊤ → S.Nonempty → (∀ a ∈ S, ∀ a' ∈ S, a ≠ a' → a - a' ∈ T) →
  type_c k (Fin n) T Ξ → let j := algebraMap F K; let G := insert 1 ((fun a => t - j a) '' S ∪ image2 (fun a a' => j (a - a')) S S)
    type_c k (Fin (n + 1)) (j '' T ∪ (fun a => t - j a) '' S) {w | ∃ c ∈ insert 1 Ξ, ∃ p ∈ G, ∃ q ∈ G, w = j c * p / q}
def prop_covering_without_solutions : Prop := entropy_method_data fun k F K _ _ _ _ _ _ => FiniteDimensional F K → ∀ n (T₀ Ξ : Set F) (T : Set K), type_c k (Fin n) T₀ Ξ → (∀ O : ValuationSubring K, Over k O →
  (∀ τ ∈ T₀, O.valuation (algebraMap F K τ) = 1) → entropy_condition (range (algebraMap F K)) O ∧ ∀ τ ∈ T, O.valuation τ = 1) → type_c k (Fin n) T (algebraMap F K '' Ξ)
def polynomial_factorization_bound_ackermann_growth_bounds_2 : Prop := uniform_bound_alg_closed fun k F _ _ _ => ∀ (d : ℕ) (Δ : Polynomial F), Δ.Monic → Δ.natDegree ≤ d → ∃ (f : Polynomial F) (S : Finset F) (N : ℕ), f.Monic ∧ 0 < f.natDegree ∧ f.natDegree ≤ d.factorial ∧
  S.Nonempty ∧ S.card ≤ d + 1 ∧ Δ * f.derivative ∣ (∏ a ∈ S, (f - Polynomial.C a)) ^ N ∧ ∀ O : ValuationSubring F, Over k O → ∀ γ ≥ 1, (∀ i, O.valuation (Δ.coeff i) ≤ γ) →
    ∀ a ∈ ↑S ∪ range f.coeff, O.valuation a ≤ γ ^ (d + 1) ^ (3 * d)
def transcendence_basis_witness (k : Type) {K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ} (s : ℕ) (z : Fin n → K) (θ : K) (T : Finset K) : Prop := n ≤ s ∧ IsTranscendenceBasis k z ∧
  adjoin k (insert θ (range z)) = ⊤ ∧ finrank (adjoin k (range z)) K ≤ s ∧ T.card ≤ s ∧ 0 ∉ T ∧ ∀ τ ∈ insert θ T, hensel_lift_main k z s ![τ]
def mv_polynomial_valuation_unit : Prop := uniform_bound_alg_closed fun k K _ _ _ => ∀ n s (z : Fin (n + 1) → K) θ T, transcendence_basis_witness k s z θ T → ∃ p ≠ (0 : MvPolynomial (Fin (n + 1)) k), p.totalDegree ≤ (s + 2) ^ 4 ∧
  ∀ O, Over k O → (∀ i, z i ∈ O) → O.valuation (aeval z p) = 1 → entropy_condition (adjoin k (range z) : Set K) O ∧ ∀ τ ∈ T, O.valuation τ = 1
def vanishing_ideal_cone_geometry (n s B : ℕ) : Prop := uniform_bound_alg_closed fun k K _ _ _ => ∀ (z : Fin n → K) θ T, transcendence_basis_witness k s z θ T → ∃ Ξ : Finset K, Ξ.card ≤ B ∧ (∀ ξ ∈ Ξ, hensel_lift_main k z B ![ξ]) ∧ type_c k (Fin n) (T : Set K) Ξ
def inductive_bound_step : Prop := ∀ n s B, vanishing_ideal_cone_geometry n ((s + 2) ^ (s + 2) ^ 9) B → vanishing_ideal_cone_geometry (n + 1) s ((B + (s + 2) ^ (s + 2) ^ 9) ^ 2)
def uniform_bounded_configuration : Prop := bounded_growth_witness 1 fun s B => ∀ n, vanishing_ideal_cone_geometry n s B

def derivation_complexity_bound_ackermann_growth_bounds_2 : Prop := bounded_growth_witness 1 fun s C => inductive_step_on_derivations fun k _ σ _ _ _ _ _ _ _ D x => card σ ≤ s → ∀ l u, bounded_degree_growth_condition_def D s l x u → root_coefficient_relations k C x
def valuation_encard_bound : Prop := inductive_step_on_derivations fun k K σ _ _ _ _ _ _ _ D x => ∀ s (y : σ → K) i, 1 ∈ range x → root_coefficient_relations k s x → range y ⊆ range x → {O | transcendence_basis_special_element k O y i}.encard ≤ s ∧ ∀ O π, transcendence_basis_special_element k O y i → uniform_random_variable O π →
  (∀ p ≠ (0 : MvPolynomial σ k), O.valuation π ^ (s * p.totalDegree) ≤ O.valuation (aeval y p)) ∧ (∀ l, x l ≠ 0 → O.valuation π ^ (s * s) ≤ O.valuation (x l)) ∧
    ∀ u : σ → K, (∀ j, u j ∈ O) → O.valuation (π ^ s * wronskian_det_derivation_valuation_bounds_6 D u) ≤ O.valuation (wronskian_det_derivation_valuation_bounds_6 D y)
def godel_class_exists : Prop := uniform_bound_forall fun k K σ _ _ _ _ _ _ D => ∀ O (v h : σ → K) i N, transcendence_basis_special_element k O v i → uniform_random_variable O (v i) → (∀ j, h j ∈ O ∧ O.valuation (v i) ^ N ≤ O.valuation (h j)) →
  O.valuation (wronskian_det_derivation_valuation_bounds_6 D h) ≤ O.valuation (wronskian_det_derivation_valuation_bounds_6 D v * ∏ j, h j) ∨ ∃ (i₀ : σ) (y : σ → K), transcendence_basis_special_element k O y i₀ ∧ y i₀ = h i₀ ∧ ∀ j ≠ i₀, ∃ p ≤ N, ∃ q ≤ N, y j = h j ^ p / h i₀ ^ q
def ideal_membership_transfer_ackermann_growth_bounds_2 : Prop := inductive_step_on_derivations fun k K σ _ _ _ _ _ _ _ D ξ => ∀ s m g, 1 ∈ range ξ → root_coefficient_relations k s ξ → type_c k σ ∅ (range ξ) → (∀ O (u y : σ → K) i, transcendence_basis_special_element k O u i →
  ((∀ j ≠ i, u j ∈ range ξ) ∧ range y ⊆ range ξ ∧ valuation_subring_integrality_condition_def k O y) ∨ (∀ j, ∃ a b, ∃ p ≤ s ^ 4, ∃ q ≤ s ^ 4, u j = ξ a ^ p / ξ b ^ q) → cone_small_valuation D O m g 1) → g ∈ cubic_rational_function_identity D m
def bounded_extension_property_ackermann_growth_bounds_2 : Prop := bounded_growth_witness 1 fun s C => inductive_step_on_derivations fun k K σ ι _ _ _ _ _ _ D ξ => card ι ≤ s → 1 ∈ range ξ → root_coefficient_relations k s ξ → type_c k σ ∅ (range ξ) →
  ∃ M ≤ C, ∃ x : Fin M → K, range ξ ⊆ range x ∧ hensel_lift_main k ξ C x ∧ bounded_degree_condition_witness_weighted_valuation D x

def multivariate_polynomial_vanishing_condition : Prop := bounded_growth_witness 1 fun σ C => for_alg_closed_char_zero fun k _ => ∀ N ≤ σ, ∀ (X : Set (Fin N → k)) (L : Type) [Field L] [Algebra k L] (ξ : Fin N → L) (a : Fin σ → MvPolynomial (Fin N) k) (b : MvPolynomial (Fin N) k),
  derivation_approximation_framework.span_relation_weighted_sum_generators.main_sieve_estimate σ X → (∀ P, aeval ξ P = 0 ↔ ∀ x ∈ X, eval x P = 0) → (∀ i, (a i).totalDegree ≤ σ) → b.totalDegree ≤ σ → root_coefficient_relations k C fun i => aeval ξ (a i) / aeval ξ b
def bounded_degree_vanishing_implies_membership : Prop := bounded_growth_witness 1 fun σ c => ∀ N ≤ σ, ∀ m ≤ σ, uniform_bound_forall fun k K κ _ _ _ _ _ y D => ∀ ξ : Fin N → K, range y ⊆ range ξ → adjoin k (range ξ) = ⊤ →
  (∀ θ ∈ derivation_approximation_framework.span_of_images k ξ, ∃ P ≠ (0 : MvPolynomial (Option κ) k), P.totalDegree ≤ σ ∧ aeval (Option.elim · θ y) P = 0) →
    ∃ d ≠ 0, ∀ g, full_diophantine_data D m (fun O => derivation_approximation_framework.ht ξ O ^ (2 * N * m)) g → d * g ∈ Submodule.span k (insert 1 (range ξ)) ^ c
def property_closed_under_supremum : Prop := bounded_growth_witness 2 fun σ B => for_alg_closed_char_zero fun k _ => Uncountable k → ∀ N ≤ σ, ∀ X : Set (Fin N → k), derivation_approximation_framework.span_relation_weighted_sum_generators.main_sieve_estimate σ X → ∃ 𝒵 : Set (Set _), 𝒵.encard ≤ B ∧ ⋃₀ 𝒵 = X ∧ ∀ Z ∈ 𝒵, special_subvariety_dynamical_conjectures.is_prime_variety X Z ∧ derivation_approximation_framework.span_relation_weighted_sum_generators.main_sieve_estimate B Z
def finite_net_property : Prop := bounded_growth_witness 3 fun σ B => for_alg_closed_char_zero fun k _ => Uncountable k → ∀ N ≤ σ, ∀ X : Set (Fin N → k), derivation_approximation_framework.span_relation_weighted_sum_generators.main_sieve_estimate σ X → ∃ S : Set (Fin N → k), S.encard ≤ B ∧ ∀ x ∈ X, ∃ s ∈ S, x = s ∨ separated_set_def X x s
def prime_divisor_transfer : Prop := bounded_growth_witness 1 fun σ B => for_alg_closed_char_zero fun k _ => ∀ (τ ι ν : Type) [Fintype τ] [Fintype ι] [Fintype ν] (N : MvPolynomial (τ ⊕ ι ⊕ ν) k), card τ + card ι + card ν ≤ σ → N.totalDegree ≤ σ → ∀ δ,
  ∃ M ≤ B, ∃ (X : Set (Fin M → k)) (e : ν ↪ Fin M), derivation_approximation_framework.span_relation_weighted_sum_generators.main_sieve_estimate B X ∧ (· ∘ e) '' X = {t | ∃ c ≠ (0 : MvPolynomial ι k), ∃ P : MvPolynomial τ (MvPolynomial ι k), condition_P δ P ∧ eval_sum_poly t N = C c * P}
def vector_dominance_inequality : Prop := bounded_growth_witness 4 fun s B => for_all_finite_index_char_zero fun k K σ _ _ _ _ _ => IsAlgClosed k → Uncountable k → ∀ M ≤ s, ∀ x : Fin M → K, 1 ∈ range x → adjoin k (range x) = ⊤ → root_coefficient_relations k s x → ∀ U : Fin (B + 1) → Fin s → K,
  (∀ i, U i ≠ 0 ∧ ∀ l, U i l ∈ derivation_approximation_framework.span_of_images k x ^ s) → ∃ i j, i < j ∧ ∃ g, ∀ J, ∃ φ ≠ (0 : K), ∀ O b, pivot_condition k x σ O b → O.valuation φ * value_group_of_family O (U j) ^ J ≤ value_group_of_family O (U i) ^ J * ht x O ^ g
def parametric_abhyankar_scholch : Prop := bounded_growth_witness 1 fun s a => uniform_bound_forall fun k K σ _ _ _ _ _ _ D => card σ ≤ s → ∀ (ι : Type) [Fintype ι] (x : ι → K) l u b (J : σ → ι), bounded_degree_growth_condition_def D s l x u → let y := fun i => x (J i) / x b
  AlgebraicIndependent k y → ∀ j > 0, ∀ t ∈ cubic_rational_function_identity D (l * j), ∀ t' ∈ cubic_rational_function_identity D (l * j), ∃ p ≠ (0 : MvPolynomial σ k), p.totalDegree ≤ a * j ∧ ∀ O, Over k O → O.valuation (aeval y p * (t / t')) ≤ ht y O ^ (a * j)
def universal_property_predicate (s : ℕ) (p : ∀ (k K σ : Type) [Field k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ], (σ → Derivation k K K) → ∀ M, (Fin M → K) → ℕ → Prop) : Prop :=
  uniform_bound_forall fun k K σ _ _ _ _ _ _ D => IsAlgClosed k → Uncountable k → Nonempty σ → ∀ M ≤ s, ∀ (x : Fin M → K) l u, 1 ∈ range x → adjoin k (range x) = ⊤ → bounded_degree_condition_witness_weighted_valuation D x → root_coefficient_relations k s x → bounded_degree_growth_condition_def D s l x u → nontrivial_span D s x →
    p k K σ D M x l
def valuation_ideal_bound : Prop := bounded_growth_witness 2 fun s e => universal_property_predicate s fun k K σ _ _ _ _ _ D M x l => ∀ m > 0, m < l → ∀ O b (J : σ → Fin M) π, ratio_shift_condition k x O b J → uniform_random_variable O π → atom_collection D (l * (2 * s + 1)) O π ∨
  ∃ r ≤ e * (2 * s + 1), ((valuation_subring_integrality_condition_def k O fun a => x (J a) / x b) → r = 0) ∧ ∃ g, full_diophantine_data D (m + 2 * e) (fun O => ht x O ^ (s + 4 * card σ * e)) g ∧
    ∀ u : σ → K, (∀ j, u j ∈ O) → O.valuation (π ^ r * x b ^ (s + 4 * card σ * e) * wronskian_det_derivation_valuation_bounds_6 D u ^ (m + 2 * e)) ≤ O.valuation g
def module_generation_property_ackermann_growth_bounds_2 : Prop := bounded_growth_witness 2 fun s B => universal_property_predicate s fun k K _ _ _ _ _ _ D _ x l => ∀ m < l, ∀ c ≤ s, ∃ ψ ≠ (0 : K), ∃ U : Fin B → K, derivation_approximation_framework.span_of_images k U = pred_intersection D m (fun O => ht x O ^ c) ∧ ∀ i, ψ * U i ∈ derivation_approximation_framework.span_of_images k x ^ B
def algebraicity_criterion : Prop := ∀ s, universal_property_predicate s fun k K σ _ _ _ _ _ D M x l => ∀ j, ∀ f : K, (∀ O b (J : σ → Fin M) π, ratio_shift_condition k x O b J → uniform_random_variable O π → atom_collection D (l * j) O π ∨ f ∈ O) → IsAlgebraic k f
def parametric_bounded_length : Prop := bounded_growth_witness 5 fun s B => universal_property_predicate s fun _ _ _ _ _ _ _ _ _ _ _ l => l ≤ B
def complex_base_case : Prop := bounded_growth_witness 6 fun s B => lattice_reindexing_linear_maps s B True ℂ
def bounded_degree_valuation_property : Prop := bounded_growth_witness 7 fun s B => ∀ (k : Type) [Field k] [Algebra dual_algebraic_closure_Q k], field_extension_finitely_generated dual_algebraic_closure_Q k → lattice_reindexing_linear_maps s B False k
def computable_bound_property_derivation_kernel_properties : Prop := ∃ C : ℕ → ℕ → ℕ, (∀ n m, C n m ≤ E 100 (n + m)) ∧ ∀ n, ∀ m > 0, (∀ d < n, bounded_degree_property_transcendence_main_conjectures d m) → uniform_bound_forall fun k K σ _ _ _ _ _ _ D => ∀ [Algebra dual_algebraic_closure_Q k], field_extension_finitely_generated dual_algebraic_closure_Q k → algebraic_elements_in_bottom k K → transcendence_basis_derivation_property k K → card σ = n →
  ∀ μ > 0, ∀ w, ∀ b > 0, w ≤ μ * b → b ^ n < finrank k (cubic_rational_function_identity D w) → ∃ l > 0, l ≤ C n m * μ ∧ growth_parameters k K l
def additive_combinatorics_sieve : Prop := ∃ f : ℕ → ℕ → ℕ, (∀ n m, f n m ≤ E (100 ^ 8) (n + m)) ∧ ∀ n, ∀ m > 0, (∀ d < n, bounded_degree_property_transcendence_main_conjectures d m) → 0 < f n m ∧ bounded_degree_property_transcendence_main_conjectures n (f n m)
def field_transfer_and_trivial_core_implies_main_ackermann_growth_bounds_2 : Prop := additive_combinatorics_sieve → growth_bound_monotonicity
end transcendence_main_conjectures.W
