import Proofs.galois_bounded_approximation
import Proofs.valuation_main_theorems

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.main_approximation_theorem

open Module reduced_basis_valuation NumberField special_subvariety_dynamical_conjectures Polynomial Val
open scoped NNReal Classical

def induction_on_degree (p : ∀ (F K : Type) [Field F] [NumberField F] [Algebra F dual_algebraic_closure_Q] [Field K] [Algebra dual_algebraic_closure_Q K] (n : ℕ),
    integral_data F K n → Prop) : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Algebra F dual_algebraic_closure_Q] [Field K] [Algebra dual_algebraic_closure_Q K]
  [alg_closed_char_zero_with_transcendental_ext dual_algebraic_closure_Q K] (n : ℕ) (C : integral_data F K n), p F K n C

def universal_quantification_over_frames_main_approximation_theorem (p : ∀ (K : Type) [Field K] [Algebra dual_algebraic_closure_Q K] (_ : Frame dual_algebraic_closure_Q K) (s : ℕ), (Fin s → dual_algebraic_closure_Q) → Prop) : Prop :=
  ∀ (K : Type) [Field K] [Algebra dual_algebraic_closure_Q K] [alg_closed_char_zero_with_transcendental_ext dual_algebraic_closure_Q K] (X : Frame dual_algebraic_closure_Q K) (s : ℕ) (b : Fin s → dual_algebraic_closure_Q),
    tower_solution X b → p K X s b

section

variable {F K : Type} [Field F] [Algebra F dual_algebraic_closure_Q] [Field K] [Algebra dual_algebraic_closure_Q K] {n : ℕ} (C : integral_data F K n)
  (β : Valuation dual_algebraic_closure_Q ℝ≥0) (X : Frame dual_algebraic_closure_Q K) {s : ℕ} (b : Fin s → dual_algebraic_closure_Q) (W : Finset ℕ) {g : ℕ}
  (G : ∀ w, Fin (dim g w) → K)

structure frame_branch_points_bound (N : ℕ) : Prop where
  branch : tower_solution X b
  points : injective_nonzero_galois_stable F b
  rat : C.is_fixed F X.x
  le : degree_2 X + s ≤ N

def main_arithmetic_geometry_results : Prop := ∀ w ∈ W, ∀ j c, ∀ ρ > 0, ∀ μ, local_data_structure_discriminant_height_main β X.x c ρ μ → μ (G w j) * ρ ^ w ≤ 1

def thin_condition (ν : ℕ) : Prop := ∀ i, ∃ Z : Finset ℝ, ∀ ρ > 0, ρ ∉ Z → ∀ μ, local_data_structure_discriminant_height_main β X.x (b i) ρ μ →
  (∀ w ∈ W, ∀ j j', μ (G w j * X.D (G w j') - G w j' * X.D (G w j)) * ρ ^ (2 * w + 1) < 1) ∧
    ∀ j : Fin (dim g 2), ν ≤ j → μ (G 2 j) * ρ ^ 2 < 1

structure good_function_structure_probabilistic_independence_bounds (ν : ℕ) : Prop where
  of_target : ∀ w ∈ W, witt_congruence_pair (weight_function_sieve_bilinear_intersection_axioms β) X b w (G w) 0
  low : main_arithmetic_geometry_results β X W G
  thin : thin_condition β X b W G ν

abbrev map_4 (c : ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) F) (w : ℕ) (i : Fin (dim g w)) : K :=
  ∑ j, up (c w i j) • G w j

variable (F) in
def stewart_theorem_identity [NumberField F] (N : ℕ) (B : ℝ) : Prop := ∃ κ : FinitePlace F → ℝ, 0 ≤ κ ∧
  (∀ S : Finset (FinitePlace F), ∑ l ∈ S, κ l ≤ B) ∧ ∀ l : FinitePlace F, l N.factorial = 1 →
    ∃ (v : AbsoluteValue dual_algebraic_closure_Q ℝ) (t : ℝ), IsNonarchimedean v ∧ 0 < t ∧ (∀ a : F, v (up a) = l a ^ t) ∧
      ∀ w ∈ W, witt_congruence_pair v X b w (G w) (t * κ l)

end

def scalar_compatibility_main_approximation_theorem : Prop := induction_on_degree fun F K _ _ _ _ _ _ C =>
  (∀ X : Frame dual_algebraic_closure_Q K, C.is_fixed F X.x → ∀ γ φ, C.ρ γ (X.D φ) = X.D (C.ρ γ φ)) ∧
  (∀ (r : ℕ) (e : Fin r → K) (a : Fin r → dual_algebraic_closure_Q), LinearIndependent dual_algebraic_closure_Q e → (∀ i, C.is_fixed F (e i)) →
    C.is_fixed F (∑ i, a i • e i) → ∀ i, is_rational_over F (a i)) ∧
  ∀ (r : ℕ) (a : Fin r → dual_algebraic_closure_Q) (ψ : Fin r → K), LinearIndependent F a → (∀ i, C.is_fixed F (ψ i)) →
    ∑ i, a i • ψ i = 0 → ∀ i, ψ i = 0
def scalar_compat_main : Prop := conjecture_bundle_reduced_basis_valuation → main_hypotheses_bundle_main_approximation_theorem → scalar_compatibility_main_approximation_theorem

def galois_invariance_main_approximation_theorem : Prop := induction_on_degree fun F K _ _ _ _ _ _ C => ∀ (X : Frame dual_algebraic_closure_Q K) (s N : ℕ) (b : Fin s → dual_algebraic_closure_Q),
  frame_branch_points_bound C X b N → C.is_fixed F (minimal_poly_product X b) ∧ ∀ φ, C.is_fixed F φ → trace_via_adjoin_simple X φ → ∀ γ : dual_algebraic_closure_Q ≃ₐ[F] dual_algebraic_closure_Q,
    (sqrt_eight_lambda_eta X φ).map (γ : dual_algebraic_closure_Q →+* dual_algebraic_closure_Q) = sqrt_eight_lambda_eta X φ
def galois_invariance_main : Prop := Val.entropy_admissibility → galois_invariance_main_approximation_theorem

def galois_rationality_transfer : Prop := induction_on_degree fun F K _ _ _ _ _ _ C => ∀ (X : Frame dual_algebraic_closure_Q K) (s N : ℕ) (b u : Fin s → dual_algebraic_closure_Q),
  frame_branch_points_bound C X b N → (∀ (γ : dual_algebraic_closure_Q ≃ₐ[F] dual_algebraic_closure_Q) i j, γ (b i) = b j → γ (u i) = u j) →
    ∀ η ∈ X.R 2 0, C.is_fixed F η → is_rational_over F (prod_mk_2 X b u η)
def prod_erase_reindex : Prop := main_hypotheses_bundle_main_approximation_theorem → Val.entropy_admissibility → galois_invariance_main_approximation_theorem → galois_rationality_transfer

def bundled_prop_structure_with_evaluation_and_reduction : Prop := ∀ (K : Type) [Field K] [Algebra dual_algebraic_closure_Q K] [alg_closed_char_zero_with_transcendental_ext dual_algebraic_closure_Q K] (X : Frame dual_algebraic_closure_Q K),
  (∀ g w : ℕ, genus_2 dual_algebraic_closure_Q K = g → 2 ≤ g → 2 ≤ w → finrank dual_algebraic_closure_Q (X.R w 0) = dim g w ∧ ∀ e : Fin (dim g w) → K,
    Submodule.span dual_algebraic_closure_Q (.range e) = X.R w 0 → LinearIndependent dual_algebraic_closure_Q e) ∧
  (∀ w i : ℕ, ∀ φ ∈ X.R w 0, φ ^ i ∈ X.R (w * i : ℕ) 0) ∧
  ∀ Y : Frame dual_algebraic_closure_Q K, Y.D X.x ≠ 0 ∧ (∀ u, Y.D u = Y.D X.x * X.D u) ∧ ∀ w : ℕ,
    (∀ φ, φ ∈ X.R w 0 ↔ φ * Y.D X.x ^ w ∈ Y.R w 0) ∧ (∀ A φ, element_has_weight_w_form X A w φ → element_has_weight_w_form Y A w (φ * Y.D X.x ^ w)) ∧
    ∀ (r : ℕ) (e : Fin r → K), Submodule.span dual_algebraic_closure_Q (.range e) = X.R w 0 →
      Submodule.span dual_algebraic_closure_Q (.range fun j => e j * Y.D X.x ^ w) = Y.R w 0
def prop_c_cone_bound_implication_chain : Prop := conjecture_bundle_reduced_basis_valuation → bundled_prop_structure_with_evaluation_and_reduction

def place_invariance : Prop := induction_on_degree fun F K _ _ _ _ _ _ C => ∀ (X Y : Frame dual_algebraic_closure_Q K) (g ν : ℕ) (l : FinitePlace F),
  C.is_fixed F X.x → C.is_fixed F Y.x → special_place_condition C X g l ν → special_place_condition C Y g l ν
def place_invariance_main : Prop := scalar_compatibility_main_approximation_theorem → bundled_prop_structure_with_evaluation_and_reduction → place_invariance

def power_series_coefficient_bound_main_approximation_theorem : Prop := ∀ (v : AbsoluteValue dual_algebraic_closure_Q ℝ) (e p : ℕ → dual_algebraic_closure_Q) (n : ℕ) (z : dual_algebraic_closure_Q) (t : ℝ), 0 ≤ t → e 0 = 1 →
  (∀ j : ℕ, j * e j = -∑ i ∈ Finset.range j, e i * p (j - i)) → ∑ j ∈ Finset.range (n + 1), e j * z ^ (n - j) = 0 →
  (∀ i < n, v (p (i + 1)) ≤ t ^ (i + 1)) →
    ((∀ j : ℕ, v j = j) → v z ≤ n * t) ∧ (IsNonarchimedean v → v n.factorial * v z ≤ t)
def power_series_coefficient_bound_alias : Prop := power_series_coefficient_bound_main_approximation_theorem

def existence_of_recurrence_for_frame_elements : Prop := universal_quantification_over_frames_main_approximation_theorem fun K _ _ X _ b => ∀ w : ℕ, ∀ φ ∈ X.R w 0, ∀ Q : valuation_subring_data_reduced_basis_valuation dual_algebraic_closure_Q K, Q.upper_tail_sup 0 X.x →
  Q.val X.x ∉ Set.range b → Q.upper_tail_sup 0 φ ∧ ∃ e : ℕ → dual_algebraic_closure_Q, e 0 = 1 ∧
    (∀ j : ℕ, j * e j = -∑ i ∈ Finset.range j, e i * (sqrt_eight_lambda_eta X ((φ * minimal_poly_product X b ^ w) ^ (j - i))).eval (Q.val X.x)) ∧
    ∑ j ∈ Finset.range (degree_2 X + 1), e j * (Q.val φ * (∏ i, (Q.val X.x - b i)) ^ w) ^ (degree_2 X - j) = 0
def recurrence_implication_chain_1 : Prop := conjecture_bundle_reduced_basis_valuation → Val.entropy_admissibility → jacobian_approximation → existence_of_recurrence_for_frame_elements

def polynomial_integral_lower_bound : Prop := ∀ (N : ℕ) (α : ℝ), 0 ≤ α → ∃ A > (0 : ℝ), ∀ (p : ℂ[X]) (c : ℂ) (ρ : ℝ), p.natDegree ≤ N → 0 < ρ →
  ENNReal.ofReal (A * ‖p.eval c‖ ^ α * ρ ^ 2) ≤ ∫⁻ T in Metric.ball c ρ, ENNReal.ofReal (‖p.eval T‖ ^ α)
def polynomial_integral_lower_bound_alias : Prop := polynomial_integral_lower_bound

def archimedean_approximation_statement : Prop := ∀ N m : ℕ, 0 < m → ∃ A : ℝ, 0 ≤ A ∧ induction_on_degree fun _ K _ _ _ _ _ _ C => ∀ (X Y : Frame dual_algebraic_closure_Q K)
  (s : ℕ) (b : Fin s → dual_algebraic_closure_Q) (σ : dual_algebraic_closure_Q →+* ℂ), frame_branch_points_bound C Y b N → ∀ φ ∈ X.R m 0, trace_integral_bound C X σ m φ →
    ∀ Q : valuation_subring_data_reduced_basis_valuation dual_algebraic_closure_Q K, Q.upper_tail_sup 0 Y.x → ∀ ρ > (0 : ℝ), (∀ j, ρ ≤ ‖σ (Q.val Y.x - b j)‖) →
      ‖σ (Q.val (φ * Y.D X.x ^ m))‖ * ρ ^ m ≤ Real.exp A
def loc_prop_g : Prop := Val.entropy_admissibility → bundled_prop_structure_with_evaluation_and_reduction → power_series_coefficient_bound_main_approximation_theorem → existence_of_recurrence_for_frame_elements → polynomial_integral_lower_bound → archimedean_approximation_statement

def valuation_subring_membership_and_decay : Prop := universal_quantification_over_frames_main_approximation_theorem fun K _ _ X _ _ => ∀ (v : AbsoluteValue dual_algebraic_closure_Q ℝ) (β : Valuation dual_algebraic_closure_Q ℝ≥0) (N : ℕ),
  ⇑v = weight_function_sieve_bilinear_intersection_axioms β → degree_2 X ≤ N → ∀ c, ∀ ρ > 0, ∀ μ, local_data_structure_discriminant_height_main β X.x c ρ μ → valuation_subring_iff_abs_val_le_one μ.valuationSubring v ∧
    (∀ a, μ (algebraMap dual_algebraic_closure_Q K a) = β a) ∧ ∀ (w : ℕ) (φ : K),
    (element_has_weight_w_form X μ.valuationSubring w φ → v N.factorial ^ (N ^ 2 * w) * (μ φ * ρ ^ w) ≤ 1) ∧
    (element_has_weight_w_form X μ.valuationSubring.nonunits w φ → v N.factorial ^ (N ^ 2 * w) * (μ φ * ρ ^ w) < 1)
def valuation_subring_implication_main_approximation_theorem : Prop := Val.entropy_admissibility → valuation_subring_membership_and_decay

def nonarchimedean_frame_element_bound : Prop := universal_quantification_over_frames_main_approximation_theorem fun K _ _ X _ b => ∀ (v : AbsoluteValue dual_algebraic_closure_Q ℝ) (N m : ℕ), IsNonarchimedean v →
  degree_2 X ≤ N → ∀ φ ∈ X.R m 0, (∀ V : ValuationSubring K, valuation_subring_iff_abs_val_le_one V v → element_has_weight_w_form X V m φ) → ∀ Q : valuation_subring_data_reduced_basis_valuation dual_algebraic_closure_Q K, Q.upper_tail_sup 0 X.x → ∀ ρ > (0 : ℝ),
    (∀ j, ρ ≤ v (Q.val X.x - b j)) → v N.factorial ^ (N ^ 2 * m + 1) * (v (Q.val φ) * ρ ^ m) ≤ 1
def loc_prop_f : Prop := Val.entropy_admissibility → power_series_coefficient_bound_main_approximation_theorem → existence_of_recurrence_for_frame_elements → valuation_subring_membership_and_decay → nonarchimedean_frame_element_bound

def finiteness_of_valuation_subring_set : Prop := induction_on_degree fun F K _ _ _ _ _ _ C => ∀ (X : Frame dual_algebraic_closure_Q K) (s N : ℕ) (b : Fin s → dual_algebraic_closure_Q)
  (β : Valuation dual_algebraic_closure_Q ℝ≥0) (p : ℕ) (T : Finset (Set K)) (i : Fin s), frame_branch_points_bound C X b N → p ≠ 0 → β p < 1 →
    {ρ | 0 < ρ ∧ ∃ μ, local_data_structure_discriminant_height_main β X.x (b i) ρ μ ∧ {φ ∈ μ.valuationSubring | C.is_fixed F φ} ∈ T}.Finite
def finiteness_implication : Prop := Val.entropy_admissibility → galois_invariance_main_approximation_theorem → finiteness_of_valuation_subring_set

def frame_span_condition : Prop := universal_quantification_over_frames_main_approximation_theorem fun K _ _ X _ _ => ∀ (β : Valuation dual_algebraic_closure_Q ℝ≥0) (N w : ℕ), degree_2 X ≤ N →
  β N.factorial = 1 → ∀ c, ∀ ρ > 0, ∀ μ, local_data_structure_discriminant_height_main β X.x c ρ μ → ∀ (θ φ ψ : K) (a a' : dual_algebraic_closure_Q), θ ≠ 0 → μ θ * ρ ≤ 1 →
    μ (φ / θ ^ w) ≤ 1 → μ (ψ / θ ^ w) ≤ 1 → μ (φ / θ ^ w - algebraMap dual_algebraic_closure_Q K a) < 1 →
    μ (ψ / θ ^ w - algebraMap dual_algebraic_closure_Q K a') < 1 → μ (φ * X.D ψ - ψ * X.D φ) * ρ ^ (2 * w + 1) < 1
def wronskian_decay_from_lattice_axioms : Prop := Val.entropy_admissibility → frame_span_condition

def main_approximation_property_main_approximation_theorem : Prop := universal_quantification_over_frames_main_approximation_theorem fun K _ _ X _ b => ∀ (v : AbsoluteValue dual_algebraic_closure_Q ℝ) (β : Valuation dual_algebraic_closure_Q ℝ≥0)
  (N w r p : ℕ) (e : Fin r → K), ⇑v = weight_function_sieve_bilinear_intersection_axioms β → degree_2 X ≤ N → v N.factorial = 1 → p ≠ 0 → v p < 1 → 0 < w →
  LinearIndependent dual_algebraic_closure_Q e → Submodule.span dual_algebraic_closure_Q (.range e) = X.R w 0 →
  (∀ j c, ∀ ρ > 0, ∀ μ, local_data_structure_discriminant_height_main β X.x c ρ μ → μ (e j) * ρ ^ w ≤ 1) →
  (∀ (a : Fin r → dual_algebraic_closure_Q) (U : Finset K), (∀ j, v (a j) ≤ 1) → (∃ j, v (a j) = 1) → ∃ V, valuation_subring_iff_abs_val_le_one V v ∧
    ∀ u ∈ U, (X.D u / u) ^ w / ∑ j, a j • e j ∈ V) → witt_congruence_pair v X b w e 0
def main_approximation_under_val_hypothesis : Prop := Val.entropy_admissibility → main_approximation_property_main_approximation_theorem

def existence_of_good_bases : Prop := induction_on_degree fun F K _ _ _ _ _ _ C => ∀ (X : Frame dual_algebraic_closure_Q K) (s N g ν : ℕ) (b : Fin s → dual_algebraic_closure_Q)
  (l : FinitePlace F) (W : Finset ℕ), frame_branch_points_bound C X b N → genus_2 dual_algebraic_closure_Q K = g → 2 ≤ g → (∀ w ∈ W, 2 ≤ w) →
  l N.factorial = 1 → special_place_condition C X g l ν → ∃ G : ∀ w, Fin (dim g w) → K, (∀ w ∈ W, ∀ j, C.is_fixed F (G w j)) ∧
    ∀ v β, weighted_homogeneous_support_condition v l → ⇑v = weight_function_sieve_bilinear_intersection_axioms β → good_function_structure_probabilistic_independence_bounds β X b W G ν
def valuation_power_bound : Prop := main_hypotheses_bundle_main_approximation_theorem → bundled_prop_structure_with_evaluation_and_reduction → valuation_subring_membership_and_decay → finiteness_of_valuation_subring_set → frame_span_condition → main_approximation_property_main_approximation_theorem → existence_of_good_bases

def perturbation_stability_main_approximation_theorem : Prop := universal_quantification_over_frames_main_approximation_theorem fun K _ _ X _ b => ∀ (β : Valuation dual_algebraic_closure_Q ℝ≥0) (W : Finset ℕ) (g ν : ℕ)
  (G G' : ∀ w, Fin (dim g w) → K), 2 ∈ W → good_function_structure_probabilistic_independence_bounds β X b W G ν → (∀ w ∈ W, ∃ A : Matrix (Fin (dim g w)) (Fin (dim g w)) dual_algebraic_closure_Q,
    (∀ i j, β (A i j) < 1) ∧ ∀ i, G' w i = G w i + ∑ j, A i j • G w j) → good_function_structure_probabilistic_independence_bounds β X b W G' ν
def perturbation_stability_conditional : Prop := Val.entropy_admissibility → perturbation_stability_main_approximation_theorem

def finiteness_of_valuation_conditions : Prop := universal_quantification_over_frames_main_approximation_theorem fun K _ _ X _ b => ∀ (β : Valuation dual_algebraic_closure_Q ℝ≥0) (g ν n₀ n₁ : ℕ)
  (G : ∀ w, Fin (dim g w) → K) (q : dual_algebraic_closure_Q), 0 < n₀ → Odd n₁ → β q < 1 → good_function_structure_probabilistic_independence_bounds β X b (weight_set n₀ n₁) G ν →
    ∀ η ∈ special_element_set_scheme_height_bounds_2 (weight_function_sieve_bilinear_intersection_axioms β) X n₀ n₁ G q ν, η ∈ X.R 2 0 ∧ ∀ i, {ρ | 0 < ρ ∧ 1 ≤ g_image_finset (weight_function_sieve_bilinear_intersection_axioms β) X b 2 η (b i) ρ}.Finite
def finiteness_conditional_main_approximation_theorem_2 : Prop := Val.entropy_admissibility → bundled_prop_structure_with_evaluation_and_reduction → finiteness_of_valuation_conditions

def integrality_preservation_main_approximation_theorem : Prop := induction_on_degree fun F K _ _ _ _ _ _ C => ∀ (X : Frame dual_algebraic_closure_Q K) (g ν n₀ n₁ : ℕ)
  (G : ∀ w, Fin (dim g w) → K) (q : F) (v : AbsoluteValue dual_algebraic_closure_Q ℝ) (l : FinitePlace F), C.is_fixed F X.x → weighted_homogeneous_support_condition v l →
  (∀ w ∈ weight_set n₀ n₁, ∀ j, C.is_fixed F (G w j)) → ∀ η ∈ special_element_set_scheme_height_bounds_2 v X n₀ n₁ G (up q) ν,
    η ∈ bounded_hull (k := dual_algebraic_closure_Q) v {η' ∈ special_element_set_scheme_height_bounds_2 v X n₀ n₁ G (up q) ν | C.is_fixed F η'}
def integrality_conditional : Prop := main_hypotheses_bundle_main_approximation_theorem → scalar_compatibility_main_approximation_theorem → integrality_preservation_main_approximation_theorem

def height_bound_property_main_approximation_theorem_3 : Prop := induction_on_degree fun F K _ _ _ _ _ _ C => ∀ (P : minkowski_data F) (X : Frame dual_algebraic_closure_Q K) (s r N g ν n₀ n₁ : ℕ)
  (b : Fin s → dual_algebraic_closure_Q) (u : Fin r → Fin s → dual_algebraic_closure_Q) (η : ℝ) (G : ∀ w, Fin (dim g w) → K) (q : F)
  (v : AbsoluteValue dual_algebraic_closure_Q ℝ) (β : Valuation dual_algebraic_closure_Q ℝ≥0) (l : FinitePlace F), frame_branch_points_bound C X b N → galois_compatible_bounded_structure F b u η →
  0 < n₀ → Odd n₁ → weighted_homogeneous_support_condition v l → ⇑v = weight_function_sieve_bilinear_intersection_axioms β → q ≠ 0 → l q < 1 → (∀ w ∈ weight_set n₀ n₁, ∀ j, C.is_fixed F (G w j)) →
  good_function_structure_probabilistic_independence_bounds β X b (weight_set n₀ n₁) G ν → step_case v X b n₀ n₁ G (up q) ν u 0 (Real.log (v (up (P.π l / P.p l))))
def vandermonde_determinant_and_nonarchimedean_bounds : Prop := Val.entropy_admissibility → pole_bound_property → galois_rationality_transfer → finiteness_of_valuation_conditions → integrality_preservation_main_approximation_theorem → height_bound_property_main_approximation_theorem_3

def matrix_perturbation_existence : Prop := induction_on_degree fun F K _ _ _ _ _ _ C => ∀ (X : Frame dual_algebraic_closure_Q K) (s N g ν : ℕ) (b : Fin s → dual_algebraic_closure_Q)
  (l : FinitePlace F) (W : Finset ℕ) (e : ∀ w, Fin (dim g w) → K) (v₀ : AbsoluteValue dual_algebraic_closure_Q ℝ) (t κ : ℝ),
  frame_branch_points_bound C X b N → genus_2 dual_algebraic_closure_Q K = g → 2 ≤ g → (∀ w ∈ W, 2 ≤ w) → 2 ∈ W → l N.factorial = 1 → special_place_condition C X g l ν →
  (∀ w ∈ W, ∀ j, C.is_fixed F (e w j)) → IsNonarchimedean v₀ → 0 < t → 0 ≤ κ → (∀ a : F, v₀ (up a) = l a ^ t) →
  (∀ w ∈ W, witt_congruence_pair v₀ X b w (e w) (t * κ)) → ∃ c₀ : ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) F,
    (∀ w i j, l (c₀ w i j) ≤ Real.exp κ) ∧ ∀ c : ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) F,
      (∀ w ∈ W, ∀ i j, l (c w i j - c₀ w i j) < Real.exp (-κ)) →
        (∀ w ∈ W, (c w).det ≠ 0) ∧ ∀ v β, weighted_homogeneous_support_condition v l → ⇑v = weight_function_sieve_bilinear_intersection_axioms β → good_function_structure_probabilistic_independence_bounds β X b W (map_4 e c) ν
def matrix_perturbation_conditional : Prop := Val.entropy_admissibility → scalar_compatibility_main_approximation_theorem → bundled_prop_structure_with_evaluation_and_reduction → existence_of_good_bases → perturbation_stability_main_approximation_theorem → matrix_perturbation_existence

def delta_bound_property : Prop := ∀ d : ℕ, ∃ A : ℝ, 0 ≤ A ∧ induction_on_degree fun F K _ _ _ _ _ _ C => finrank ℚ F ≤ d → ∀ (P : minkowski_data F)
  (X : Frame dual_algebraic_closure_Q K) (s r N g n₀ n₁ : ℕ) (b : Fin s → dual_algebraic_closure_Q) (u : Fin r → Fin s → dual_algebraic_closure_Q) (η B : ℝ)
  (e : ∀ w, Fin (dim g w) → K) (S : Finset (FinitePlace F)) (ν : FinitePlace F → Fin g), frame_branch_points_bound C X b N →
  galois_compatible_bounded_structure F b u η → genus_2 dual_algebraic_closure_Q K = g → 2 ≤ g → 2 ≤ n₀ → 2 ≤ n₁ → Odd n₁ → (∀ w ∈ weight_set n₀ n₁, ∀ j, C.is_fixed F (e w j)) →
  stewart_theorem_identity F X b (weight_set n₀ n₁) e N B → (∀ l ∈ S, l N.factorial = 1 ∧ special_place_condition C X g l (ν l)) →
  ∃ (c : Fin g → ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) F) (q : F), q ≠ 0 ∧
    ht (fun _ : Fin g => up q) ≤ A * (B + ∑ l ∈ S, index_shift_fn l + safe_pair_index F + 1) ∧
    (∀ k, ∀ w ∈ weight_set n₀ n₁, (c k w).det ≠ 0 ∧
      ∀ i, ht (fun j => up (c k w i j)) ≤ A * (B + ∑ l ∈ S, index_shift_fn l + safe_pair_index F + 1)) ∧
    ∀ l ∈ S, l q = l (P.π l) ∧ ∀ v, weighted_homogeneous_support_condition v l →
      step_case v X b n₀ n₁ (map_4 e (c (ν l))) (up q) (ν l) u 0 (Real.log (v (up (P.π l / P.p l))))
def implies_to_main_conjecture_and_valuation_frame_9 : Prop := main_hypotheses_bundle_main_approximation_theorem → Val.entropy_admissibility → height_bound_property_main_approximation_theorem_3 → matrix_perturbation_existence → delta_bound_property

structure frame_extension_data_bundle : Prop where
  form : bundled_prop_structure_with_evaluation_and_reduction
  place_invariance_2 : place_invariance
  eq : existence_of_recurrence_for_frame_elements
  inf : archimedean_approximation_statement
  fin : nonarchimedean_frame_element_bound
  uniform_height_bound_conclusion : delta_bound_property

end bounded_height_framework.scheme_height_bounds.main_approximation_theorem
