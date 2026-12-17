import Proofs.good_triples_height
import Proofs.theta_series_analytic

set_option autoImplicit false
noncomputable section
namespace good_triples_height.C
open matrix_quadratic_form_bounds Matrix Complex Filter Topology
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (upper_triangle_function finset_inr_univ sym restrict_upper transcendence_flatness_framework)
open approximation_growth_bounds (E iterated_power_tower_bounded_height_finiteness growth_param_conditions divisibility_structure transcendental_witness bounded_degree_property_approximation_growth_bounds re_im_in_power_of_W complex_valued_function Ext smooth_complex_function tail_2)
open approximation_growth_bounds.P (congruent_mod_n maximal_ideal_lift_condition submatrix_2 tau_condition section_retraction_structure spec_condition_a shifted_basis_orthogonal h_lift_zmod real_to_complex triangular_action_conditions int_weight_to_lie auxiliary_structure_hypotheses_transcendence_flatness_framework)
open theta_series_lie_algebra (extended_siegel_domain delta_i twist_unit coefficient_sum_type)
open zero_count_main (bracket_structure theta_function_properties_trace_identities_and_valuation_bounds list_is_alpha_good)
variable {g r : ℕ}

def good_symmetric_matrix (τ : triplet_structure g) : Prop := τ.IsSymm ∧ (∀ i j, |(τ i j).re| ≤ 3 / 4) ∧
  ∃ (ν : Matrix (Fin g) (Fin g) ℝ) (d : Fin g → ℝ), (∀ i, ν i i = 1) ∧ (∀ i j, j < i → ν i j = 0) ∧
    (∀ i j, i < j → |ν i j| ≤ 3 / 4) ∧ (∀ i, 0 < d i) ∧ (∀ i j : Fin g, (i : ℕ) + 1 = j → d i ≤ 3 * d j) ∧
    (∀ i : Fin g, (i : ℕ) = 0 → 1 / 3 ≤ d i) ∧ τ.map im = νᵀ * diagonal d * ν
def basis_product (i : Option (Fin g)) (u : congruent_mod_n g) : ℂ := i.elim 1 u
abbrev monic_weighted_homogeneous_structure (g M : ℕ) := separating_model_data g M × Option (Fin g) × Option (Fin g)
def monomial_to_poly (M : ℕ) (a : monic_weighted_homogeneous_structure g M) (p : upper_triangle_function g × congruent_mod_n g) : ℂ :=
  tau_condition M a.1 (fun u => basis_product a.2.1 u * basis_product a.2.2 u * int_weight_to_lie p.2 u) p.1 / spec_condition_a M p.1
def case_split_complex_function (M : ℕ) : triangular_action_conditions g M ⊕ (Fin g × Fin g) ⊕ Fin g × Fin g → upper_triangle_function g → ℂ :=
  Sum.elim (real_to_complex M) (Sum.elim (fun p v => shifted_basis_orthogonal M v p.1 p.2) fun p v => h_lift_zmod M v p.1 p.2)
def nonvanishing_evaluation_set (g M : ℕ) : Set (upper_triangle_function g × congruent_mod_n g) := {p | p.1 ∈ divisibility_structure g ∧ section_retraction_structure M 0 0 (int_weight_to_lie p.2) p.1 ≠ 0}
def good_pair_structure_good_pair_approximation (M : ℕ) {ν : Type} (φ : ν → upper_triangle_function g × congruent_mod_n g → ℂ) (b : ℕ) (f : upper_triangle_function g × congruent_mod_n g → ℂ) : Prop :=
  ∃ P : MvPolynomial ν ℂ, P.totalDegree ≤ b ∧ ∀ p ∈ nonvanishing_evaluation_set g M, f p = MvPolynomial.eval (fun a => φ a p) P
def double_poly_map (M : ℕ) : monic_weighted_homogeneous_structure g M ⊕ monic_weighted_homogeneous_structure g M → upper_triangle_function g × congruent_mod_n g → ℂ := Sum.elim (fun a p => monomial_to_poly M a (p.1, 0)) (monomial_to_poly M)
def p_lifts_to_ring (τ : upper_triangle_function g) (z : congruent_mod_n g) (w : ℂ) : upper_triangle_function (g + 1) := restrict_upper (of fun i j =>
  Fin.lastCases (Fin.lastCases w z j) (fun i => Fin.lastCases (z i) (sym τ i) j) i)
def inverse_norm_list (I : Type) [Fintype I] : List (bracket_structure I) := Finset.univ.toList.map fun l x => (√(1 + x l * x l))⁻¹
def map_submodule_by_linear (o : Option (finset_inr_univ r)) (j : Fin r) : ℂ := o.elim 0 fun p => if j = p.1.1 ∨ j = p.1.2 then 1 else 0
def bound_n_H (T : triplet_structure (g + r)) : triplet_structure r := T.submatrix (Fin.natAdd g) (Fin.natAdd g)
def bounded_strip_region (T : triplet_structure (g + r)) : Prop := T.IsSymm ∧ good_symmetric_matrix (delta_i T) ∧ (∀ i j, |(T i j).re| ≤ (g + 2) ^ 2) ∧
  ∃ α : Matrix (Fin g) (Fin r) ℝ, (∀ i j, |α i j| ≤ 3 / 2) ∧ (twist_unit T).map im = (delta_i T).map im * α

def quality_predicate_fourier_bounds : Prop := ∀ g M, auxiliary_structure_hypotheses_transcendence_flatness_framework g M → ∀ (c : separating_model_data g M) i j k l,
  transcendental_witness (case_split_complex_function M) 100 fun v => tau_condition M c (fun u => basis_product i u * basis_product j u * basis_product k u * basis_product l u) v / spec_condition_a M v
def main_parametrization_existence_analytic_parametrization_2 : Prop := (∀ g (v : upper_triangle_function g), good_symmetric_matrix (sym v) → v ∈ divisibility_structure g) ∧ ∀ g M b, approximation_growth_bounds.good_function_structure_probabilistic_independence_bounds g M b →
  ∃ (Λ : Type) (_ : Fintype Λ) (_ : DecidableEq Λ) (L : List (bracket_structure Λ)) (T : (Λ → ℝ) → upper_triangle_function g),
    Fintype.card Λ = 2 * Fintype.card (finset_inr_univ g) ∧ bounded_degree_property_approximation_growth_bounds L 10 (E 3 b) ∧ (∀ f ∈ L, theta_function_properties_trace_identities_and_valuation_bounds f) ∧
    (∀ t, T t ∈ divisibility_structure g ∧ Function.Injective (fderiv ℝ T t)) ∧ (∀ v, good_symmetric_matrix (sym v) → v ∈ Set.range T) ∧
    (∀ p, re_im_in_power_of_W L (E 3 b) fun t => T t p) ∧ ∀ a, re_im_in_power_of_W L (E 4 b) fun t => monomial_to_poly M a (T t, 0)
def arc_relation_property : Prop := ∀ g r, ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (Y : (I → ℝ) → triplet_structure (g + r)),
  Fintype.card I ≤ 2 * (g + r) ^ 2 ∧ list_is_alpha_good 4 (inverse_norm_list I) ∧ Function.Injective Y ∧
  (∀ i j, re_im_in_power_of_W (inverse_norm_list I) (3 * g + 9) fun x => Y x i j) ∧ (∀ x, bounded_strip_region (Y x)) ∧
  ∀ b, iterated_power_tower_bounded_height_finiteness 3 (g + 8) ≤ b → ∀ T, witt_congruence_pair b T → T ∈ Set.range Y
def strong_lift_property : Prop := ∀ g (τ : upper_triangle_function g) (z : congruent_mod_n g) (w : ℂ) (α : Fin g → ℝ),
  (sym (p_lifts_to_ring τ z w) (Fin.last g) (Fin.last g) = w ∧ ∀ i, sym (p_lifts_to_ring τ z w) i.castSucc (Fin.last g) = z i ∧
    sym (p_lifts_to_ring τ z w) (Fin.last g) i.castSucc = z i ∧ ∀ j, sym (p_lifts_to_ring τ z w) i.castSucc j.castSucc = sym τ i j) ∧
  (good_symmetric_matrix (sym τ) → (∀ i, |(z i).re| ≤ 3 / 4) → |w.re| ≤ 3 / 4 → (∀ i, (g + 1) * |α i| ≤ 3 / 4) →
    (fun i => (z i).im) = (sym τ).map im *ᵥ α → 2 * ∑ i, ∑ j, |tail_2 τ i j| + 1 ≤ w.im → good_symmetric_matrix (sym (p_lifts_to_ring τ z w)))
def affine_functional_hahn_banach : Prop := ∀ g Λ (a b : Fin g → ℝ) F (p : upper_triangle_function g × congruent_mod_n g), 0 < Λ → maximal_ideal_lift_condition F → p.1 ∈ transcendence_flatness_framework g →
  AnalyticAt ℂ (fun p : upper_triangle_function g × congruent_mod_n g => submatrix_2 Λ a b (fun u => F u * int_weight_to_lie p.2 u) p.1) p ∧
  ∀ ξ, fderiv ℂ (fun p : upper_triangle_function g × congruent_mod_n g => submatrix_2 Λ a b (fun u => F u * int_weight_to_lie p.2 u) p.1) p ξ =
    submatrix_2 Λ a b (fun u => (Real.pi * I * (u ⬝ᵥ sym ξ.1 *ᵥ u) + u ⬝ᵥ ξ.2) * F u * int_weight_to_lie p.2 u) p.1
def nonvanishing_on_set_homogeneous_polynomial_nonvanishing : Prop := ∀ g M, auxiliary_structure_hypotheses_transcendence_flatness_framework g M → ∀ v ∈ divisibility_structure g, ∀ (z : congruent_mod_n g) (α : Fin g → ℝ), (∀ j, |α j| ≤ 3) →
  (fun i => (z i).im) = (sym v).map im *ᵥ α → section_retraction_structure M 0 0 (int_weight_to_lie ((2 * Real.pi * I) • z)) v ≠ 0
def coefficient_integral_formula : Prop := ∀ g r M (T : triplet_structure (g + r)) (k : coefficient_sum_type g r M), T.IsSymm → theta_series_lie_algebra.co M T k =
  ex (map_submodule_by_linear k.1 ⬝ᵥ bound_n_H T *ᵥ map_submodule_by_linear k.1 / 2) * tau_condition M k.2 (int_weight_to_lie ((2 * Real.pi * I) • twist_unit T *ᵥ map_submodule_by_linear k.1)) (restrict_upper (delta_i T))
def analytic_quotient_approximant_construction : Prop := ∀ g M, auxiliary_structure_hypotheses_transcendence_flatness_framework g M → ∃ (ν : Type) (_ : Fintype ν) (den : ν → upper_triangle_function g × congruent_mod_n g → ℂ),
  Fintype.card ν ≤ (g + 1) ^ 2 * M ^ (2 * g) + 2 ∧ (∀ a, good_pair_structure_good_pair_approximation M (double_poly_map M) (g + 1) (den a) ∧ ∀ p ∈ nonvanishing_evaluation_set g M, den a p ≠ 0) ∧
  ∀ a, AnalyticOnNhd ℂ (Sum.elim (double_poly_map M) (fun a p => (den a p)⁻¹) a) (nonvanishing_evaluation_set g M) ∧ ∀ ξ,
    good_pair_structure_good_pair_approximation M (Sum.elim (double_poly_map M) fun a p => (den a p)⁻¹) M fun p => fderiv ℂ (Sum.elim (double_poly_map M) (fun a p => (den a p)⁻¹) a) p ξ
def cont_diff_power_series : Prop := ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] (ι : Type) (c : ι → ℂ) (ℓ : ι → V →L[ℂ] ℂ)
  (j : ι → ℕ) (v : V) (s ρ : ℝ), 0 < s → 0 < ρ → Summable (fun n => ‖c n‖ * Real.exp ((ℓ n v).re + s * ‖ℓ n‖) * ρ ^ j n) →
  ContDiffAt ℂ 1 (fun p : V × ℂ => ∑' n, c n * exp (ℓ n p.1) * p.2 ^ j n) (v, 0)
def heat_kernel_expansion : Prop := ∀ g M (K : ℕ), auxiliary_structure_hypotheses_transcendence_flatness_framework (g + 1) M → 2 * K < M → ∀ a : monic_weighted_homogeneous_structure g M,
  ∃ (Φ : upper_triangle_function (g + 1) × ℝ → ℂ) (c : monic_weighted_homogeneous_structure (g + 1) M → ℂ), ∀ τ z w,
    (τ ∈ divisibility_structure g → (∃ l : ℝ, p_lifts_to_ring τ z (w + l * I) ∈ transcendence_flatness_framework (g + 1)) → ContDiffAt ℝ 1 Φ (p_lifts_to_ring τ z w, 0) ∧
      Φ (p_lifts_to_ring τ z w, 0) = ex (K ^ 2 * w / 2) * monomial_to_poly M a (τ, (2 * Real.pi * I * K) • z)) ∧
    ∀ l : ℝ, p_lifts_to_ring τ z (w + l * I) ∈ transcendence_flatness_framework (g + 1) → Φ (p_lifts_to_ring τ z w, Real.exp (-(Real.pi * l))) =
      Real.exp (Real.pi * l * K ^ 2) * ∑ d, c d * monomial_to_poly M d (p_lifts_to_ring τ z (w + l * I), 0)
def parametric_extension_lemma : Prop := ∀ (I Λ N B ν : Type) [Fintype I] [DecidableEq I] [Fintype Λ] [DecidableEq Λ] [Fintype N] [Fintype B]
  [Fintype ν] (L : List (bracket_structure Λ)) (L' : List (bracket_structure I)) (c b : ℕ) (T : (Λ → ℝ) → B → ℂ) (Y : ℝ → N → (I → ℝ) → B → ℂ)
  (f : ℝ → ν → (B → ℂ) → ℂ) (φ : N × ν → complex_valued_function I) (Φ : N × ν → (I → ℝ) × ℝ → ℂ), 16 ≤ b → bounded_degree_property_approximation_growth_bounds L c b → (∀ u ∈ L, theta_function_properties_trace_identities_and_valuation_bounds u) →
  Fintype.card I ≤ b → Fintype.card N ≤ b → Fintype.card Λ ≤ b → Fintype.card Λ = 2 * Fintype.card B →
  (∀ j, re_im_in_power_of_W L b fun t => T t j) → (∀ t, Function.Injective (fderiv ℝ T t)) → (∀ q k j, re_im_in_power_of_W (inverse_norm_list I) b fun x => Y q k x j) →
  (∀ q a, (re_im_in_power_of_W L b fun t => f q a (T t)) ∧ ∀ t, DifferentiableAt ℝ (f q a) (T t)) → (∀ a, smooth_complex_function (φ a)) →
  (∀ a x, ContDiffAt ℝ 1 (Φ a) (x, 0) ∧ Φ a (x, 0) = φ a x) →
  (∀ x₀, ∀ᶠ p in 𝓝 ((x₀, 0) : (I → ℝ) × ℝ), 0 < p.2 → ∀ k, Y p.2 k p.1 ∈ Set.range T ∧
    ∀ a, Φ (k, a) p = f p.2 a (Y p.2 k p.1)) → Ext (inverse_norm_list I) φ L' → bounded_degree_property_approximation_growth_bounds L' (c + 3) b
def good_parametrization_with_coefficients (g r M b b' : ℕ) : Prop := ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (L : List (bracket_structure I)) (K : zero_count_main.local_data_structure_local_embedding_approximation_2 14)
  (Y : (I → ℝ) → triplet_structure (g + r)) (s : complex_valued_function I), Fintype.card I ≤ b' ∧
  (∀ (κ : Type) [Fintype κ] [DecidableEq κ] (e : I ↪ κ) (S : ℕ), b' ≤ S → Fintype.card κ ≤ S →
    K.ok S (L.map (zero_count_main.pull e))) ∧ Continuous Y ∧ Function.Injective Y ∧ (∀ t, Y t ∈ extended_siegel_domain g r ∧ s t ≠ 0) ∧
  (∀ p, witt_congruence_pair b p → p ∈ Set.range Y) ∧ (∀ i j, re_im_in_power_of_W L b' fun t => Y t i j) ∧ ∀ k, re_im_in_power_of_W L b' fun t => s t * theta_series_lie_algebra.co M (Y t) k
def adjoin_generation_property : Prop := ∀ g r M b R, approximation_growth_bounds.good_function_structure_probabilistic_independence_bounds (g + 1) M b → b ≤ R → g + r ≤ R → good_parametrization_with_coefficients g r M R (E 8 R)
def main_theorem_implication_analytic_parametrization : Prop := main_parametrization_existence_analytic_parametrization_2 → arc_relation_property → strong_lift_property → nonvanishing_on_set_homogeneous_polynomial_nonvanishing → coefficient_integral_formula → analytic_quotient_approximant_construction → heat_kernel_expansion → parametric_extension_lemma → adjoin_generation_property
def central_finiteness_implies_main : Prop := (∀ g M, OpSubgroupStructure 5 g M → approximation_growth_bounds.good_function_structure_probabilistic_independence_bounds g M (E 20 M)) → coefficient_integral_formula → affine_functional_hahn_banach → adjoin_generation_property → analytic_continuation_principle_good_triples_height

end good_triples_height.C
