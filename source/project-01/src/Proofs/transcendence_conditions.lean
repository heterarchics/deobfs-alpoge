import Proofs.valuation_transcendence
import Proofs.smooth_transcendence_basis
import Proofs.bounded_degree_composition
import Proofs.effective_nullstellensatz_conjectures

set_option autoImplicit false
noncomputable section
namespace transcendence_main_conjectures
open MvPolynomial IntermediateField Set GT Module
open derivation_approximation_framework (for_all_char_zero_fields for_alg_closed_char_zero induction_scheme_height_bound_dynamical_systems for_all_tuples_derivations tangent_space_structure field_extension_finitely_generated tale_point_data full_data_transcendence_bounded_freeness transcendence_basis_special_element proper_analytic_action_data good_matrix_predicate quadratic_fourier_condition growth_parameters algebraic_elements_in_bottom ht pred_intersection)
open derivation_frame_existence.primcodable_structure (prime_ideal_containment_set)
open reduction_valuation_roth (witt_ideal Over)
open transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent.J (wronskian_2x2)
open Fintype (card)
open special_subvariety_dynamical_conjectures (dual_algebraic_closure_Q)
open arithmetical_definability.construction_data_bounded_families_cusp_forms
section feasible_set_def
variable (k : Type) {K ι : Type} (σ : Type) [Field k] [Field K] [Algebra k K] [Fintype ι]
def mu_bound_def (ξ : ι → K) : Prop := ∀ q : ι → k, witt_ideal k ξ ≤ witt_ideal k q → ∃ J : σ → ι, ∀ w : ι → k, (∀ F ∈ witt_ideal k ξ, ∑ i, w i * eval q (pderiv i F) = 0) → w ∘ J = 0 → w = 0
def cost_structure (x : ι → K) : Prop := ∀ b, x b ≠ 0 ∧ mu_bound_def k σ fun l => x l / x b
variable {σ} [Fintype σ] [DecidableEq σ]
def trivial_action_mod_p (ξ : ι → K) (J : σ → ι) (Δ : K) : Prop := Δ ∈ Algebra.adjoin k (range ξ) ∧ ∀ i ∉ range J, ∃ F ∈ witt_ideal k ξ, aeval ξ (pderiv i F) = Δ ∧ ∀ l ∉ range J, l ≠ i → aeval ξ (pderiv l F) = 0
def valuation_subring_integrality_condition_def (O : ValuationSubring K) (y : σ → K) : Prop := (∀ i, y i ∈ O) ∧ ∃ D', tangent_space_structure (k := k) y D' ∧ ∀ a, good_matrix_predicate (D' a) O univ
variable {k} (D : σ → Derivation k K K)
def bounded_degree_growth_condition_def (s l : ℕ) (x : ι → K) (u : K) : Prop := 0 < l ∧ u ≠ 0 ∧ full_data_transcendence_bounded_freeness D l (fun O => (ht x O)⁻¹) u ∧ ∀ b > 0, finrank k (quadratic_fourier_condition D (l * b)) ≤ (s * b) ^ card σ
def denominator_clearing_condition_def (c : ℕ) (x : ι → K) : Prop := ∀ m > 0, ∃ g ≠ 0, full_data_transcendence_bounded_freeness D m (fun O => ht x O ^ c) g
def atom_collection (l : ℕ) (O : ValuationSubring K) (π : K) : Prop := ∀ j, ∀ t ∈ quadratic_fourier_condition D (l * j), tale_point_data D O (l * j) t (O.valuation π ^ j)
end feasible_set_def
def induction_on_setup (s : ℕ) (p : ∀ (k K σ : Type) [Field k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ], (σ → Derivation k K K) → ∀ M, (Fin M → K) → ℕ → Prop) : Prop :=
  for_all_tuples_derivations fun k K σ _ _ _ _ _ _ D => IsAlgClosed k → Nonempty σ → ∀ M ≤ s, ∀ (x : Fin M → K) l u, 1 ∈ range x → adjoin k (range x) = ⊤ → cost_structure k σ x → root_coefficient_relations k s x → bounded_degree_growth_condition_def D s l x u → denominator_clearing_condition_def D s x → p k K σ D M x l
def induction_on_iteration_data (p : ∀ (k K σ ι : Type) [Field k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] [Fintype ι], (σ → Derivation k K K) → (ι → K) → Prop) : Prop :=
  for_all_tuples_derivations fun k K σ _ _ _ _ _ _ D => ∀ (ι : Type) [Fintype ι] (ξ : ι → K), adjoin k (range ξ) = ⊤ → p k K σ ι D ξ

def smooth_implies_ratio_property : Prop := induction_on_iteration_data fun k _ σ _ _ _ _ _ _ _ _ ξ => Algebra.Smooth k (Algebra.adjoin k (range ξ)) → mu_bound_def k σ ξ
def projection_finite_fiber_property : Prop := induction_on_iteration_data fun k _ σ ι _ _ _ _ _ _ _ ξ => IsAlgClosed k → mu_bound_def k σ ξ → ∀ O, Over k O → (∀ l, ξ l ∈ O) →
  ∃ (J : σ → ι) (Δ : _), trivial_action_mod_p k ξ J Δ ∧ O.valuation Δ = 1 ∧ IsTranscendenceBasis k (ξ ∘ J)
def valuation_integrality_from_jacobian : Prop := induction_on_iteration_data fun k K σ ι _ _ _ _ _ _ _ ξ => ∀ (J : σ → ι) Δ O (u : σ → K) i, trivial_action_mod_p k ξ J Δ → IsTranscendenceBasis k (ξ ∘ J) → (∀ l, ξ l ∈ O) → O.valuation Δ = 1 →
  transcendence_basis_special_element k O u i → (∀ j ≠ i, u j ∈ range ξ) → valuation_subring_integrality_condition_def k O (ξ ∘ J)
def valuation_separation_property_transcendence_main_conjectures : Prop := induction_on_iteration_data fun k K σ _ _ _ _ _ _ _ _ ξ => ∀ Δ ∈ Algebra.adjoin k (range ξ), ∀ a, let p := fun O : ValuationSubring K => (∀ l, ξ l ∈ O) ∧ O.valuation Δ = 1 ∧ a ∉ O
  (∃ O, Over k O ∧ p O) → ∃ (O : _) (u : σ → K) (i : σ), transcendence_basis_special_element k O u i ∧ (∀ j ≠ i, u j ∈ range ξ) ∧ p O
def valuation_discriminant_nonzero_bound : Prop := for_all_tuples_derivations fun k K σ _ _ _ _ _ _ D => ∀ O (y : σ → K), Over k O → valuation_subring_integrality_condition_def k O y → wronskian_2x2 D y ≠ 0 ∧ (∀ m g γ, tale_point_data D O m g γ ↔ O.valuation g ≤ γ * O.valuation (wronskian_2x2 D y) ^ m) ∧
  ∀ π, proper_analytic_action_data O π → ∀ p ≠ (0 : MvPolynomial σ k), O.valuation π ^ p.totalDegree ≤ O.valuation (aeval y p)
def automorphism_preserves_coefficients : Prop := induction_on_iteration_data fun k _ σ ι _ _ _ _ _ _ D x => IsAlgClosed k → 1 ∈ range x → cost_structure k σ x → (∀ O b, bounded_degree_representability k x σ O b → ∃ J : σ → ι, valuation_subring_integrality_condition_def k O fun a => x (J a) / x b) ∧
  ∀ m g, (∀ O b, bounded_degree_representability k x σ O b → tale_point_data D O m g 1) → g ∈ quadratic_fourier_condition D m
def lattice_structure (b : ℕ) {n : ℕ} (P : MvPolynomial (Fin (n + 1)) ℂ) : Prop := ∃ M ≤ b, ∃ (A : Fin (M + 1) → MvPolynomial (Fin (n + 1)) ℂ) (Q : Option (Fin (n + 1)) → MvPolynomial (Fin (M + 1)) ℂ)
  (F : Fin (M + 1) → Fin b → MvPolynomial (Fin (M + 1)) ℂ), (∀ i, (A i).totalDegree ≤ b) ∧ (∀ o, (Q o).totalDegree ≤ b) ∧ (∀ c l, (F c l).totalDegree ≤ b) ∧
  let im := fun z c q => eval z P = 0 ∧ eval z (A c) ≠ 0 ∧ ∀ i, eval z (A c) * q i = eval z (A i)
  (∃ z q, im z 0 q ∧ (∀ i, q i ≠ 0) ∧ eval q (Q none) ≠ 0) ∧ (∀ z q, im z 0 q → ∀ i, eval q (Q (some i)) = z i * eval q (Q none)) ∧ (∀ z c q, im z c q → ∀ l, eval q (F c l) = 0) ∧
    ∀ c q, (∀ l, eval q (F c l) = 0) → ∃ J : Fin n → Fin (M + 1), ∀ w : Fin (M + 1) → ℂ, (∀ l, ∑ i, w i * eval q (pderiv i (F c l)) = 0) → w ∘ J = 0 → w = 0
def irreducible_polynomial_bounded_decomposition : Prop := ∀ n (P : MvPolynomial (Fin (n + 1)) ℂ), Irreducible P → ∃ b, lattice_structure b P
def parametric_oestreicher_conjecture : Prop := ∀ (Γ : low_rank_decomposition_circuit_complexity_encoding_3) b n (P : ∀ a, MvPolynomial (Fin (n a + 1)) ℂ), prime_ideal_with_homogeneous_conditions Γ b → prime_ideal_with_homogeneous_conditions Γ n → transcendence_period_bounds Γ P → formula_in_context Γ fun a => Irreducible (P a) → lattice_structure (b a) (P a)
def uniform_bounded_oestreicher : Prop := prime_ideal_containment_set fun s c => ∀ n ≤ s, ∀ P : MvPolynomial (Fin (n + 1)) ℂ, P.totalDegree ≤ s → Irreducible P → ∃ b ≤ c, lattice_structure b P
def main_implication_oestreicher : Prop := irreducible_polynomial_bounded_decomposition → parametric_oestreicher_conjecture → uniform_bounded_oestreicher
def parametric_martin_masser_conjecture : Prop := ∀ (K : Type) [Field K] [Algebra ℂ K] n b (z : Fin (n + 1) → K) P, witt_ideal ℂ z = Ideal.span {P} → lattice_structure b P → ∃ M ≤ b, ∃ A : Fin (M + 1) → MvPolynomial (Fin (n + 1)) ℂ, (∀ i, (A i).totalDegree ≤ b) ∧
  let x := fun i => aeval z (A i) / aeval z (A 0); cost_structure ℂ (Fin n) x ∧ (∀ i, z i ∈ adjoin ℂ (range x)) ∧ ∃ φ ≠ (0 : K), ∀ O, Over ℂ O → O.valuation φ * ht z O ≤ ht x O ^ b

def property_with_bound : Prop := prime_ideal_containment_set fun s a => for_all_tuples_derivations fun k K σ _ _ _ _ _ _ D => card σ ≤ s → ∀ (ι : Type) [Fintype ι] (x : ι → K) l u b (J : σ → ι), bounded_degree_growth_condition_def D s l x u → let y := fun i => x (J i) / x b
  AlgebraicIndependent k y → ∀ j > 0, ∀ t ∈ quadratic_fourier_condition D (l * j), ∀ t' ∈ quadratic_fourier_condition D (l * j), ∃ p ≠ (0 : MvPolynomial σ k), p.totalDegree ≤ a * j ∧ ∀ O, Over k O → O.valuation (aeval y p * (t / t')) ≤ ht y O ^ (a * j)
def transcendence_basis_coefficient_relations : Prop := for_all_tuples_derivations fun k K σ _ _ _ _ _ _ D => ∀ (ι : Type) [Fintype ι] (x : ι → K) O b (J : σ → ι) π m c e g, let w := wronskian_2x2 D fun a => x (J a) / x b
  1 ∈ range x → bounded_degree_representability k x σ O b → (valuation_subring_integrality_condition_def k O fun a => x (J a) / x b) → proper_analytic_action_data O π → full_data_transcendence_bounded_freeness D m (fun O => ht x O ^ c) g → O.valuation (π ^ (e + 1) * x b ^ c * w ^ m) ≤ O.valuation g →
    ∃ g', full_data_transcendence_bounded_freeness D (m + 2) (fun O => ht x O ^ (c + 4 * card σ)) g' ∧ O.valuation (π ^ e * x b ^ (c + 4 * card σ) * w ^ (m + 2)) ≤ O.valuation g'
def parametric_valuation_alternative : Prop := prime_ideal_containment_set fun s e => induction_on_setup s fun k _ σ _ _ _ _ _ D M x l => ∀ m > 0, m < l → ∀ O b (J : σ → Fin M) π, bounded_degree_representability k x σ O b → (valuation_subring_integrality_condition_def k O fun a => x (J a) / x b) → proper_analytic_action_data O π → atom_collection D (l * (2 * s + 1)) O π ∨
  ∃ g, full_data_transcendence_bounded_freeness D (m + 2 * e) (fun O => ht x O ^ (s + 4 * card σ * e)) g ∧ O.valuation (x b ^ (s + 4 * card σ * e) * (wronskian_2x2 D fun a => x (J a) / x b) ^ (m + 2 * e)) ≤ O.valuation g
def extension_rank_statement : Prop := prime_ideal_containment_set fun s B => induction_on_setup s fun k K _ _ _ _ _ _ D _ x l => ∀ m < l, ∀ c ≤ s, ∃ ψ ≠ (0 : K), ∃ U : Fin B → K, derivation_approximation_framework.card_product_bound_T k U = pred_intersection D m (fun O => ht x O ^ c) ∧ ∀ i, ψ * U i ∈ derivation_approximation_framework.card_product_bound_T k x ^ B
def unique_fixed_point_nearby : Prop := ∀ s, induction_on_setup s fun k K σ _ _ _ _ _ D _ x l => ∀ j, ∀ f : K, (∀ O b π, bounded_degree_representability k x σ O b → proper_analytic_action_data O π → atom_collection D (l * j) O π ∨ f ∈ O) → IsAlgebraic k f
def parametric_bounded_length : Prop := prime_ideal_containment_set fun s B => induction_on_setup s fun _ _ _ _ _ _ _ _ _ _ _ l => l ≤ B
def main_implication_chain_two_group_action_analytic_solution : Prop := algebraically_closed_height_comparison → parametric_valuation_alternative → extension_rank_statement → unique_fixed_point_nearby → parametric_bounded_length

def lattice_reindexing_linear_maps (s B : ℕ) (v : Prop) (k : Type) [Field k] : Prop := ∀ (K : Type) [Field K] [Algebra k K], algebraic_elements_in_bottom k K → ∀ n ≤ s, ∀ (z : Fin (n + 1) → K) D l u, 0 < n → tangent_space_structure (k := k) (z ∘ Fin.succ) D →
  adjoin k (range z) = ⊤ → (∃ P ≠ (0 : MvPolynomial _ k), P.totalDegree ≤ s ∧ aeval z P = 0) → bounded_degree_growth_condition_def D s l z u → (v → denominator_clearing_condition_def D (n + 1) z) → l ≤ B
def complex_parametric_zariski_bound : Prop := prime_ideal_containment_set fun s B => lattice_reindexing_linear_maps s B True ℂ
def covering_set_existence_property : Prop := prime_ideal_containment_set fun s B => ∀ (k : Type) [Field k] [Algebra dual_algebraic_closure_Q k], field_extension_finitely_generated dual_algebraic_closure_Q k → lattice_reindexing_linear_maps s B False k
def main_implication_chain_three_transcendence_main_conjectures : Prop := uniform_bounded_oestreicher → parametric_martin_masser_conjecture → parametric_bounded_length → complex_parametric_zariski_bound
def parametric_zariski_from_algebra : Prop := for_all_tuples_derivations fun k _ σ _ _ _ _ _ z D => ∀ [Algebra dual_algebraic_closure_Q k], field_extension_finitely_generated dual_algebraic_closure_Q k → ∀ l > 0, quadratic_fourier_condition D l ≠ ⊥ → denominator_clearing_condition_def D (card σ + 1) z
def main_implication_chain_transcendence_main_conjectures_3 : Prop := parametric_zariski_from_algebra → complex_parametric_zariski_bound → covering_set_existence_property
def equivariant_matrix (n m : ℕ) : Prop := for_all_char_zero_fields fun k K _ _ _ => ∀ [Algebra dual_algebraic_closure_Q k], field_extension_finitely_generated dual_algebraic_closure_Q k → algebraic_elements_in_bottom k K → Algebra.trdeg k K = n → transcendence_basis_derivation_property k K → growth_parameters k K m
def computable_bound_existence_transcendence_main_conjectures : Prop := ∃ C : ℕ → ℕ → ℕ, Computable₂ C ∧ ∀ n, ∀ m > 0, (∀ d < n, equivariant_matrix d m) → for_all_tuples_derivations fun k K σ _ _ _ _ _ _ D => ∀ [Algebra dual_algebraic_closure_Q k], field_extension_finitely_generated dual_algebraic_closure_Q k → algebraic_elements_in_bottom k K → transcendence_basis_derivation_property k K → card σ = n →
  ∀ μ > 0, ∀ w, ∀ b > 0, w ≤ μ * b → b ^ n < finrank k (quadratic_fourier_condition D w) → ∃ l > 0, l ≤ C n m * μ ∧ growth_parameters k K l
def additive_combinatorics_sieve : Prop := ∃ f : ℕ → ℕ → ℕ, Computable₂ f ∧ ∀ n, ∀ m > 0, (∀ d < n, equivariant_matrix d m) → 0 < f n m ∧ equivariant_matrix n (f n m)
def computable_bound_implies_degree_function_transcendence_main_conjectures : Prop := computable_bound_existence_transcendence_main_conjectures → covering_set_existence_property → additive_combinatorics_sieve
def uniform_bounded_property : Prop := prime_ideal_containment_set fun n m => 0 < m ∧ for_all_char_zero_fields fun k K _ _ _ => algebraic_elements_in_bottom k K → Algebra.trdeg k K ≤ n → transcendence_basis_derivation_property k K → growth_parameters k K m
def level_raising_implies_lift : Prop := additive_combinatorics_sieve → uniform_bounded_property
def approximation_germ_main : Prop := uniform_bounded_property → bounded_intermediate_subfields → rational_point_structure → field_data.extends_concentration_data
def uniform_valuation_realizable : Prop := uniform_bounded_property → def_main_hypothesis_A → def_main_hypothesis_B → noetherian_fiberwise_analysis → field_data.additive_point_functor
def theta_series_theta_series_analytic_framework : Prop := uniform_bounded_property → main_multivariable_approximation → valuation_bound_instance → parameter_constraints_germ_weight_and_complexity_bounds → field_data.measure_minkowski_constructions
theorem step_three (tb : algebraically_closed_height_comparison) (norm_tuple : parametric_valuation_alternative) (emb : extension_rank_statement) (fix : unique_fixed_point_nearby) (co : main_implication_chain_two_group_action_analytic_solution) (rc : irreducible_polynomial_bounded_decomposition) (m_theorem : parametric_oestreicher_conjecture) (real_span_lie : main_implication_oestreicher) (fin_n_vector : parametric_martin_masser_conjecture) (lc : main_implication_chain_three_transcendence_main_conjectures) (fin_function_fin_equiv_combinatorics : parametric_zariski_from_algebra) (lq : main_implication_chain_transcendence_main_conjectures_3) (cl : computable_bound_existence_transcendence_main_conjectures) (st : computable_bound_implies_degree_function_transcendence_main_conjectures)
    (le : level_raising_implies_lift) : uniform_bounded_property := le (st cl (lq fin_function_fin_equiv_combinatorics (lc (real_span_lie rc m_theorem) fin_n_vector (co tb norm_tuple emb fix))))
end transcendence_main_conjectures
