import Proofs.valuation_transcendence_2
import Proofs.smooth_transcendence_basis
import Proofs.bounded_degree_composition
import Proofs.effective_nullstellensatz_conjectures

set_option autoImplicit false
noncomputable section
namespace transcendence_main_conjectures
open MvPolynomial IntermediateField Set GT Module
open derivation_approximation_framework (uniform_bound_alg_closed for_alg_closed_char_zero for_all_finite_index_char_zero uniform_bound_forall tangent_space_structure field_extension_finitely_generated cone_small_valuation full_diophantine_data transcendence_basis_special_element uniform_random_variable is_orthogonal_all_levels cubic_rational_function_identity growth_parameters algebraic_elements_in_bottom ht pred_intersection)
open derivation_frame_existence.algebraic_independence_bounding (computable_function_closure_3)
open reduction_valuation_roth (witt_ideal Over)
open transcendence_bounded_freeness.dual_pair_separation.J (wronskian_det_derivation_valuation_bounds_6)
open Fintype (card)
open special_subvariety_dynamical_conjectures (dual_algebraic_closure_Q)
open arithmetical_definability.evaluation_construction_data
section feasible_set_def
variable (k : Type) {K ι : Type} (σ : Type) [Field k] [Field K] [Algebra k K] [Fintype ι]
def mu_bound_def (ξ : ι → K) : Prop := ∀ q : ι → k, witt_ideal k ξ ≤ witt_ideal k q → ∃ J : σ → ι, ∀ w : ι → k, (∀ F ∈ witt_ideal k ξ, ∑ i, w i * eval q (pderiv i F) = 0) → w ∘ J = 0 → w = 0
def cost_structure (x : ι → K) : Prop := ∀ b, x b ≠ 0 ∧ mu_bound_def k σ fun l => x l / x b
variable {σ} [Fintype σ] [DecidableEq σ]
def jacobian_delta_transcendence_condition (ξ : ι → K) (J : σ → ι) (Δ : K) : Prop := Δ ∈ Algebra.adjoin k (range ξ) ∧ ∀ i ∉ range J, ∃ F ∈ witt_ideal k ξ, aeval ξ (pderiv i F) = Δ ∧ ∀ l ∉ range J, l ≠ i → aeval ξ (pderiv l F) = 0
def valuation_subring_integrality_condition_def (O : ValuationSubring K) (y : σ → K) : Prop := (∀ i, y i ∈ O) ∧ ∃ D', tangent_space_structure (k := k) y D' ∧ ∀ a, is_orthogonal_all_levels (D' a) O univ
variable {k} (D : σ → Derivation k K K)
def bounded_degree_growth_condition_def (s l : ℕ) (x : ι → K) (u : K) : Prop := 0 < l ∧ u ≠ 0 ∧ full_diophantine_data D l (fun O => (ht x O)⁻¹) u ∧ ∀ b > 0, finrank k (cubic_rational_function_identity D (l * b)) ≤ (s * b) ^ card σ
def nontrivial_span (c : ℕ) (x : ι → K) : Prop := ∀ m > 0, ∃ g ≠ 0, full_diophantine_data D m (fun O => ht x O ^ c) g
def atom_collection (l : ℕ) (O : ValuationSubring K) (π : K) : Prop := ∀ j, ∀ t ∈ cubic_rational_function_identity D (l * j), cone_small_valuation D O (l * j) t (O.valuation π ^ j)
end feasible_set_def
def universal_property_predicate (s : ℕ) (p : ∀ (k K σ : Type) [Field k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ], (σ → Derivation k K K) → ∀ M, (Fin M → K) → ℕ → Prop) : Prop :=
  uniform_bound_forall fun k K σ _ _ _ _ _ _ D => IsAlgClosed k → Nonempty σ → ∀ M ≤ s, ∀ (x : Fin M → K) l u, 1 ∈ range x → adjoin k (range x) = ⊤ → cost_structure k σ x → root_coefficient_relations k s x → bounded_degree_growth_condition_def D s l x u → nontrivial_span D s x → p k K σ D M x l
def inductive_step_on_derivations (p : ∀ (k K σ ι : Type) [Field k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] [Fintype ι], (σ → Derivation k K K) → (ι → K) → Prop) : Prop :=
  uniform_bound_forall fun k K σ _ _ _ _ _ _ D => ∀ (ι : Type) [Fintype ι] (ξ : ι → K), adjoin k (range ξ) = ⊤ → p k K σ ι D ξ

def smooth_implies_ratio_property : Prop := inductive_step_on_derivations fun k _ σ _ _ _ _ _ _ _ _ ξ => Algebra.Smooth k (Algebra.adjoin k (range ξ)) → mu_bound_def k σ ξ
def alg_closed_transcendence_decomposition : Prop := inductive_step_on_derivations fun k _ σ ι _ _ _ _ _ _ _ ξ => IsAlgClosed k → mu_bound_def k σ ξ → ∀ O, Over k O → (∀ l, ξ l ∈ O) →
  ∃ (J : σ → ι) (Δ : _), jacobian_delta_transcendence_condition k ξ J Δ ∧ O.valuation Δ = 1 ∧ IsTranscendenceBasis k (ξ ∘ J)
def valuation_integrality_from_jacobian : Prop := inductive_step_on_derivations fun k K σ ι _ _ _ _ _ _ _ ξ => ∀ (J : σ → ι) Δ O (u : σ → K) i, jacobian_delta_transcendence_condition k ξ J Δ → IsTranscendenceBasis k (ξ ∘ J) → (∀ l, ξ l ∈ O) → O.valuation Δ = 1 →
  transcendence_basis_special_element k O u i → (∀ j ≠ i, u j ∈ range ξ) → valuation_subring_integrality_condition_def k O (ξ ∘ J)
def valuation_separation_property_transcendence_main_conjectures : Prop := inductive_step_on_derivations fun k K σ _ _ _ _ _ _ _ _ ξ => ∀ Δ ∈ Algebra.adjoin k (range ξ), ∀ a, let p := fun O : ValuationSubring K => (∀ l, ξ l ∈ O) ∧ O.valuation Δ = 1 ∧ a ∉ O
  (∃ O, Over k O ∧ p O) → ∃ (O : _) (u : σ → K) (i : σ), transcendence_basis_special_element k O u i ∧ (∀ j ≠ i, u j ∈ range ξ) ∧ p O
def valuation_discriminant_nonzero_bound : Prop := uniform_bound_forall fun k K σ _ _ _ _ _ _ D => ∀ O (y : σ → K), Over k O → valuation_subring_integrality_condition_def k O y → wronskian_det_derivation_valuation_bounds_6 D y ≠ 0 ∧ (∀ m g γ, cone_small_valuation D O m g γ ↔ O.valuation g ≤ γ * O.valuation (wronskian_det_derivation_valuation_bounds_6 D y) ^ m) ∧
  ∀ π, uniform_random_variable O π → ∀ p ≠ (0 : MvPolynomial σ k), O.valuation π ^ p.totalDegree ≤ O.valuation (aeval y p)
def alg_closed_reindexing_and_membership_transcendence_main_conjectures : Prop := inductive_step_on_derivations fun k _ σ ι _ _ _ _ _ _ D x => IsAlgClosed k → 1 ∈ range x → cost_structure k σ x → (∀ O b, pivot_condition k x σ O b → ∃ J : σ → ι, valuation_subring_integrality_condition_def k O fun a => x (J a) / x b) ∧
  ∀ m g, (∀ O b, pivot_condition k x σ O b → cone_small_valuation D O m g 1) → g ∈ cubic_rational_function_identity D m
def residue_field_of_W (b : ℕ) {n : ℕ} (P : MvPolynomial (Fin (n + 1)) ℂ) : Prop := ∃ M ≤ b, ∃ (A : Fin (M + 1) → MvPolynomial (Fin (n + 1)) ℂ) (Q : Option (Fin (n + 1)) → MvPolynomial (Fin (M + 1)) ℂ)
  (F : Fin (M + 1) → Fin b → MvPolynomial (Fin (M + 1)) ℂ), (∀ i, (A i).totalDegree ≤ b) ∧ (∀ o, (Q o).totalDegree ≤ b) ∧ (∀ c l, (F c l).totalDegree ≤ b) ∧
  let im := fun z c q => eval z P = 0 ∧ eval z (A c) ≠ 0 ∧ ∀ i, eval z (A c) * q i = eval z (A i)
  (∃ z q, im z 0 q ∧ (∀ i, q i ≠ 0) ∧ eval q (Q none) ≠ 0) ∧ (∀ z q, im z 0 q → ∀ i, eval q (Q (some i)) = z i * eval q (Q none)) ∧ (∀ z c q, im z c q → ∀ l, eval q (F c l) = 0) ∧
    ∀ c q, (∀ l, eval q (F c l) = 0) → ∃ J : Fin n → Fin (M + 1), ∀ w : Fin (M + 1) → ℂ, (∀ l, ∑ i, w i * eval q (pderiv i (F c l)) = 0) → w ∘ J = 0 → w = 0
def uniform_bounded_degree_claim : Prop := ∀ n (P : MvPolynomial (Fin (n + 1)) ℂ), Irreducible P → ∃ b, residue_field_of_W b P
def indexed_family_bounded_claim : Prop := ∀ (Γ : low_rank_decomposition_circuit_complexity_encoding_3) b n (P : ∀ a, MvPolynomial (Fin (n a + 1)) ℂ), prime_ideal_with_homogeneous_conditions Γ b → prime_ideal_with_homogeneous_conditions Γ n → transcendence_period_bounds Γ P → formula_in_context Γ fun a => Irreducible (P a) → residue_field_of_W (b a) (P a)
def uniform_bounded_oestreicher : Prop := computable_function_closure_3 fun s c => ∀ n ≤ s, ∀ P : MvPolynomial (Fin (n + 1)) ℂ, P.totalDegree ≤ s → Irreducible P → ∃ b ≤ c, residue_field_of_W b P
def main_implication_oestreicher : Prop := uniform_bounded_degree_claim → indexed_family_bounded_claim → uniform_bounded_oestreicher
def parametric_martin_masser_conjecture : Prop := ∀ (K : Type) [Field K] [Algebra ℂ K] n b (z : Fin (n + 1) → K) P, witt_ideal ℂ z = Ideal.span {P} → residue_field_of_W b P → ∃ M ≤ b, ∃ A : Fin (M + 1) → MvPolynomial (Fin (n + 1)) ℂ, (∀ i, (A i).totalDegree ≤ b) ∧
  let x := fun i => aeval z (A i) / aeval z (A 0); cost_structure ℂ (Fin n) x ∧ (∀ i, z i ∈ adjoin ℂ (range x)) ∧ ∃ φ ≠ (0 : K), ∀ O, Over ℂ O → O.valuation φ * ht z O ≤ ht x O ^ b

def parametric_abhyankar_scholch : Prop := computable_function_closure_3 fun s a => uniform_bound_forall fun k K σ _ _ _ _ _ _ D => card σ ≤ s → ∀ (ι : Type) [Fintype ι] (x : ι → K) l u b (J : σ → ι), bounded_degree_growth_condition_def D s l x u → let y := fun i => x (J i) / x b
  AlgebraicIndependent k y → ∀ j > 0, ∀ t ∈ cubic_rational_function_identity D (l * j), ∀ t' ∈ cubic_rational_function_identity D (l * j), ∃ p ≠ (0 : MvPolynomial σ k), p.totalDegree ≤ a * j ∧ ∀ O, Over k O → O.valuation (aeval y p * (t / t')) ≤ ht y O ^ (a * j)
def valuation_inequality_step_transcendence_main_conjectures : Prop := uniform_bound_forall fun k K σ _ _ _ _ _ _ D => ∀ (ι : Type) [Fintype ι] (x : ι → K) O b (J : σ → ι) π m c e g, let w := wronskian_det_derivation_valuation_bounds_6 D fun a => x (J a) / x b
  1 ∈ range x → pivot_condition k x σ O b → (valuation_subring_integrality_condition_def k O fun a => x (J a) / x b) → uniform_random_variable O π → full_diophantine_data D m (fun O => ht x O ^ c) g → O.valuation (π ^ (e + 1) * x b ^ c * w ^ m) ≤ O.valuation g →
    ∃ g', full_diophantine_data D (m + 2) (fun O => ht x O ^ (c + 4 * card σ)) g' ∧ O.valuation (π ^ e * x b ^ (c + 4 * card σ) * w ^ (m + 2)) ≤ O.valuation g'
def valuation_ideal_bound : Prop := computable_function_closure_3 fun s e => universal_property_predicate s fun k _ σ _ _ _ _ _ D M x l => ∀ m > 0, m < l → ∀ O b (J : σ → Fin M) π, pivot_condition k x σ O b → (valuation_subring_integrality_condition_def k O fun a => x (J a) / x b) → uniform_random_variable O π → atom_collection D (l * (2 * s + 1)) O π ∨
  ∃ g, full_diophantine_data D (m + 2 * e) (fun O => ht x O ^ (s + 4 * card σ * e)) g ∧ O.valuation (x b ^ (s + 4 * card σ * e) * (wronskian_det_derivation_valuation_bounds_6 D fun a => x (J a) / x b) ^ (m + 2 * e)) ≤ O.valuation g
def module_generation_property_ackermann_growth_bounds_2 : Prop := computable_function_closure_3 fun s B => universal_property_predicate s fun k K _ _ _ _ _ _ D _ x l => ∀ m < l, ∀ c ≤ s, ∃ ψ ≠ (0 : K), ∃ U : Fin B → K, derivation_approximation_framework.span_of_images k U = pred_intersection D m (fun O => ht x O ^ c) ∧ ∀ i, ψ * U i ∈ derivation_approximation_framework.span_of_images k x ^ B
def algebraicity_criterion : Prop := ∀ s, universal_property_predicate s fun k K σ _ _ _ _ _ D _ x l => ∀ j, ∀ f : K, (∀ O b π, pivot_condition k x σ O b → uniform_random_variable O π → atom_collection D (l * j) O π ∨ f ∈ O) → IsAlgebraic k f
def parametric_bounded_length : Prop := computable_function_closure_3 fun s B => universal_property_predicate s fun _ _ _ _ _ _ _ _ _ _ _ l => l ≤ B
def main_implication_chain_full_special_prime_conditions : Prop := vector_dominance_inequality → valuation_ideal_bound → module_generation_property_ackermann_growth_bounds_2 → algebraicity_criterion → parametric_bounded_length

def lattice_reindexing_linear_maps (s B : ℕ) (v : Prop) (k : Type) [Field k] : Prop := ∀ (K : Type) [Field K] [Algebra k K], algebraic_elements_in_bottom k K → ∀ n ≤ s, ∀ (z : Fin (n + 1) → K) D l u, 0 < n → tangent_space_structure (k := k) (z ∘ Fin.succ) D →
  adjoin k (range z) = ⊤ → (∃ P ≠ (0 : MvPolynomial _ k), P.totalDegree ≤ s ∧ aeval z P = 0) → bounded_degree_growth_condition_def D s l z u → (v → nontrivial_span D (n + 1) z) → l ≤ B
def complex_base_case : Prop := computable_function_closure_3 fun s B => lattice_reindexing_linear_maps s B True ℂ
def bounded_degree_valuation_property : Prop := computable_function_closure_3 fun s B => ∀ (k : Type) [Field k] [Algebra dual_algebraic_closure_Q k], field_extension_finitely_generated dual_algebraic_closure_Q k → lattice_reindexing_linear_maps s B False k
def main_implication_chain_three_transcendence_main_conjectures : Prop := uniform_bounded_oestreicher → parametric_martin_masser_conjecture → parametric_bounded_length → complex_base_case
def parametric_zariski_from_algebra : Prop := uniform_bound_forall fun k _ σ _ _ _ _ _ z D => ∀ [Algebra dual_algebraic_closure_Q k], field_extension_finitely_generated dual_algebraic_closure_Q k → ∀ l > 0, cubic_rational_function_identity D l ≠ ⊥ → nontrivial_span D (card σ + 1) z
def main_implication_chain_transcendence_main_conjectures_3 : Prop := parametric_zariski_from_algebra → complex_base_case → bounded_degree_valuation_property
def bounded_degree_property_transcendence_main_conjectures (n m : ℕ) : Prop := uniform_bound_alg_closed fun k K _ _ _ => ∀ [Algebra dual_algebraic_closure_Q k], field_extension_finitely_generated dual_algebraic_closure_Q k → algebraic_elements_in_bottom k K → Algebra.trdeg k K = n → transcendence_basis_derivation_property k K → growth_parameters k K m
def computable_bound_property_derivation_kernel_properties : Prop := ∃ C : ℕ → ℕ → ℕ, Computable₂ C ∧ ∀ n, ∀ m > 0, (∀ d < n, bounded_degree_property_transcendence_main_conjectures d m) → uniform_bound_forall fun k K σ _ _ _ _ _ _ D => ∀ [Algebra dual_algebraic_closure_Q k], field_extension_finitely_generated dual_algebraic_closure_Q k → algebraic_elements_in_bottom k K → transcendence_basis_derivation_property k K → card σ = n →
  ∀ μ > 0, ∀ w, ∀ b > 0, w ≤ μ * b → b ^ n < finrank k (cubic_rational_function_identity D w) → ∃ l > 0, l ≤ C n m * μ ∧ growth_parameters k K l
def additive_combinatorics_sieve : Prop := ∃ f : ℕ → ℕ → ℕ, Computable₂ f ∧ ∀ n, ∀ m > 0, (∀ d < n, bounded_degree_property_transcendence_main_conjectures d m) → 0 < f n m ∧ bounded_degree_property_transcendence_main_conjectures n (f n m)
def computable_bound_implies_degree_function_transcendence_main_conjectures : Prop := computable_bound_property_derivation_kernel_properties → bounded_degree_valuation_property → additive_combinatorics_sieve
def uniform_bounded_property : Prop := computable_function_closure_3 fun n m => 0 < m ∧ uniform_bound_alg_closed fun k K _ _ _ => algebraic_elements_in_bottom k K → Algebra.trdeg k K ≤ n → transcendence_basis_derivation_property k K → growth_parameters k K m
def degree_function_implies_uniform_bound : Prop := additive_combinatorics_sieve → uniform_bounded_property
def approximation_germ_main : Prop := uniform_bounded_property → bounded_intermediate_subfields → adjugate_height_bound → span_relation_weighted_sum_generators.extends_concentration_data
def p_adic_density_averaging : Prop := uniform_bounded_property → def_main_hypothesis_A → def_main_hypothesis_B → noetherian_fiberwise_analysis → span_relation_weighted_sum_generators.number_field_height
def uniform_bound_to_conclusion_3_transcendence_main_conjectures : Prop := uniform_bounded_property → main_multivariable_approximation → valuation_bound_instance → parameter_constraints_structure_lattice_approximation_construction → span_relation_weighted_sum_generators.measure_minkowski_constructions
theorem step_three (tb : vector_dominance_inequality) (norm_tuple : valuation_ideal_bound) (emb : module_generation_property_ackermann_growth_bounds_2) (fix : algebraicity_criterion) (co : main_implication_chain_full_special_prime_conditions) (rc : uniform_bounded_degree_claim) (m_theorem : indexed_family_bounded_claim) (reduction_mod_W : main_implication_oestreicher) (fin_n_vector : parametric_martin_masser_conjecture) (lc : main_implication_chain_three_transcendence_main_conjectures) (fin_function_fin_equiv_combinatorics : parametric_zariski_from_algebra) (lq : main_implication_chain_transcendence_main_conjectures_3) (cl : computable_bound_property_derivation_kernel_properties) (st : computable_bound_implies_degree_function_transcendence_main_conjectures)
    (le : degree_function_implies_uniform_bound) : uniform_bounded_property := le (st cl (lq fin_function_fin_equiv_combinatorics (lc (reduction_mod_W rc m_theorem) fin_n_vector (co tb norm_tuple emb fix))))
end transcendence_main_conjectures
