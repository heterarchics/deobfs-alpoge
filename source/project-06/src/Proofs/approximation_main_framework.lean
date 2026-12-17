import Proofs.bounding_property_framework
import Proofs.transference_equidistribution

open Filter MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.evaluation_continuity_factorization.main_theorem_framework
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions entropy_decomposition_determinant.module_map_teichmuller entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 alg_closure_zmod_p_probabilistic_independence_bounds)

def main_implication_goal : Prop := main_theorem_statement_general → approximation_bound_property_algebraic_number_theory_minkowski E.pair_correlation_complexity.diagonal_complexity

def auxiliary_implication_chain_main_theorem_framework : Prop := evaluation_well_definedness_algebraic_number_theory_minkowski → main_theorem_statement_simplified → main_theorem_statement_general

def zero_map_module_commutes : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (p : ℕ) [Fact p.Prime] [NeZero p]
  (W : alg_closure_zmod_p_probabilistic_independence_bounds p) (n : ℕ) (ζ : greedy_basis_inductive W n) (ξ : encoding_function_type W n) (κ : ℝ) (l : ℝ≥0) (E : G.almost_commutes_with_matrix dep → product_finite_type → ZMod (p ^ n)),
  full_conditions_bundle ζ ξ κ l → uniform_random_variable (fun ω α => E α ω) → ∀ (σ : ℝ) (s : ultrafilter_data),
    (G.ultrafilter_data.M dep s (V := ι → witt_vector_over_Zp p)).eval (step_map_x ξ E (single_embedding_main_theorem_framework dep p) σ) =
      (G.ultrafilter_data.M dep s (V := ι → ZMod (p ^ n))).eval (G.step_construction ζ E σ) ∧
    (G.ultrafilter_data.computable_with_exp_bound dep s (V := ι → witt_vector_over_Zp p)).eval (step_map_x ξ E (single_embedding_main_theorem_framework dep p) σ) =
      (G.ultrafilter_data.computable_with_exp_bound dep s (V := ι → ZMod (p ^ n))).eval (G.step_construction ζ E σ) ∧
    relative_ratio ξ E (single_embedding_main_theorem_framework dep p) σ s = G.rel_distance_mod_p_transference_main_2 s ζ E σ ∧
    ∀ (ω : ι → ℝ≥0) (γ : ℝ), (G.ultrafilter_data.S dep s (V := ι → witt_vector_over_Zp p) (.c ω γ)).eval (step_map_x ξ E (single_embedding_main_theorem_framework dep p) σ) =
      (G.ultrafilter_data.S dep s (V := ι → ZMod (p ^ n)) (.c ω γ)).eval (G.step_construction ζ E σ)

def S_eval_meets_bound : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (p : ℕ) [Fact p.Prime] [NeZero p]
  (W : alg_closure_zmod_p_probabilistic_independence_bounds p) (n : ℕ) (ζ : greedy_basis_inductive W n) (ξ : encoding_function_type W n) (κ : ℝ) (l : ℝ≥0) (E : G.almost_commutes_with_matrix dep → product_finite_type → ZMod (p ^ n))
  (d : filtered_measure_data ζ κ (alg_hom_rename dep) E) (P : sieve_parameter_conditions) (s : ultrafilter_data) (σ : ℝ), full_conditions_bundle ζ ξ κ l → Nonempty (G.partition_block dep) →
  P.A = s.A * σ → P.N = s.N * σ → P.Δ = s.ε * P.N → ∀ (z : ι → witt_vector_over_Zp p) (T : Finset ι) (θ : ℝ),
    (G.ultrafilter_data.S dep s (.t z T θ)).eval (step_map_x ξ E (single_embedding_main_theorem_framework dep p) σ) =
      d.is_isometric_embedding_convex_comb.M P ⊓ sub_unit_construction_main_theorem_framework ξ E z T ((gen_set_at_j dep T).card * P.A - θ * P.N) ⊔ d.is_isometric_embedding_convex_comb.computable_with_exp_bound P

def existence_of_covering_family_main_theorem_framework : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (p : ℕ) [Fact p.Prime]
  (Ω : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (κ : ℝ) (X : main_structure_unitary_approximation_setup p Ω (alg_hom_rename dep) κ) (P : sieve_parameter_conditions) (D : ℕ) (m : cell_lifting_data X P D), main_lifting_existence_algebraic_number_theory_minkowski →
  P.valid_encoding_structure_conditional_midpoint_protocol (alg_hom_rename dep) κ → P.R + P.Δ + 3 ≤ p →
  ∃ (h : lifted_basis_structure p (dep := dep) m.a.T D P.N) (χ : (ι → witt_vector_over_Zp p) → computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) dep),
    (∀ y, lifting_coefficient_condition h.π (χ y) y) ∧ ∀ x y, place_compatible D x y → valuation_approximation_property_algebraic_number_theory_minkowski D m.a.T h.ϱ (χ y) x

def lift_bound_inequality_main_theorem_framework : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (p : ℕ) [Fact p.Prime] [NeZero p]
  (W : alg_closure_zmod_p_probabilistic_independence_bounds p) (n : ℕ) (ζ : greedy_basis_inductive W n) (ξ : encoding_function_type W n) (κ : ℝ) (l : ℝ≥0) (E : G.almost_commutes_with_matrix dep → product_finite_type → ZMod (p ^ n))
  (P : sieve_parameter_conditions) (s : Finset (ι → witt_vector_over_Zp p)), bounded_lift_existence → asymptotic_existence_statement → p ≠ 2 → (∀ i, dep i ≤ n) →
  full_conditions_bundle ζ ξ κ l → uniform_random_variable (fun ω α => E α ω) → P.valid_encoding_structure_conditional_midpoint_protocol (alg_hom_rename dep) κ →
  ∃ (d : filtered_measure_data ζ κ (alg_hom_rename dep) E) (D : ℕ) (m : cell_lifting_data d.is_isometric_embedding_convex_comb P D), ∀ y ∈ s, ∀ x, place_compatible D x y → ∀ T : Finset ι,
    (gen_set_at_j dep T).Nonempty → ∀ d' (a : ℝ), a ≤ ∑ β ∈ gen_set_at_j dep T, (P.A + P.Δ - 3 - unitary_approximation_setup.height_data_distance p (alg_hom_rename dep) D d' β) →
      (m.a.G.sub_2 {d'}).map_algEndo (option_elim_selector m.a.T x) ≤
        m.lift (sub_unit_construction_main_theorem_framework ξ E (fun i => (WittVector.frobenius)^[dep i - 1] (y i)) T a)

def invariance_main_theorem_framework : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (p : ℕ) [Fact p.Prime] [NeZero p]
  (W : alg_closure_zmod_p_probabilistic_independence_bounds p) (n : ℕ) (ζ : greedy_basis_inductive W n) (ξ : encoding_function_type W n) (κ : ℝ) (l : ℝ≥0) (E : G.almost_commutes_with_matrix dep → product_finite_type → ZMod (p ^ n))
  (d : filtered_measure_data ζ κ (alg_hom_rename dep) E) (P : sieve_parameter_conditions), evaluation_well_definedness_algebraic_number_theory_minkowski → full_conditions_bundle ζ ξ κ l → P.valid_encoding_structure_conditional_midpoint_protocol (alg_hom_rename dep) κ →
  ∀ (z : ι → witt_vector_over_Zp p) (T : Finset ι) (a : ℝ), (gen_set_at_j dep T).Nonempty →
    finite_strict_complete_distance.log_cubed_bound (d.is_isometric_embedding_convex_comb.M P ⊓ sub_unit_construction_main_theorem_framework ξ E z T a ⊔ d.is_isometric_embedding_convex_comb.computable_with_exp_bound P) =
      finite_strict_complete_distance.log_cubed_bound (d.is_isometric_embedding_convex_comb.M P ⊓ d.is_isometric_embedding_convex_comb.Y 0 (finset_sum_zf (gen_set_at_j dep T)) 0 a ⊔ d.is_isometric_embedding_convex_comb.computable_with_exp_bound P)

def witt_vector_frobenius_2 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (p : ℕ) [Fact p.Prime] (D : ℕ)
  (y : ι → witt_vector_over_Zp p), ∃ x : tree_node_tree_pullback_submodule dep → witt_vector_over_Zp p, place_compatible D x y

def holds_for_all : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (p : ℕ) [Fact p.Prime] [NeZero p]
  (W : alg_closure_zmod_p_probabilistic_independence_bounds p) (n : ℕ) (ζ : greedy_basis_inductive W n) (ξ : encoding_function_type W n) (κ : ℝ) (l : ℝ≥0) (E : G.almost_commutes_with_matrix dep → product_finite_type → ZMod (p ^ n))
  (P : sieve_parameter_conditions) (ok : P.valid_encoding_structure_conditional_midpoint_protocol (alg_hom_rename dep) κ) (h_k_g_snd : P.R + P.Δ + 3 ≤ p) (s : Finset (ι → witt_vector_over_Zp p)), p ≠ 2 →
  (∀ i, dep i ≤ n) → full_conditions_bundle ζ ξ κ l → uniform_random_variable (fun ω α => E α ω) →
  ∃ (d : filtered_measure_data ζ κ (alg_hom_rename dep) E) (D : ℕ) (m : cell_lifting_data d.is_isometric_embedding_convex_comb P D) (h : lifted_basis_structure p (dep := dep) m.a.T D P.N), ∀ y ∈ s,
    ∀ T : Finset ι, (gen_set_at_j dep T).Nonempty →
      lift_data_structure (G.packaged_transference_data d ok h_k_g_snd h) y T (sub_unit_construction_main_theorem_framework ξ E (fun i => (WittVector.frobenius)^[dep i - 1] (y i)) T)

def main_proposition_implication_main_theorem_framework : Prop := main_lifting_existence_algebraic_number_theory_minkowski → bounded_lift_existence → evaluation_well_definedness_algebraic_number_theory_minkowski → asymptotic_existence_statement → existence_of_covering_family_main_theorem_framework →
  lift_bound_inequality_main_theorem_framework → invariance_main_theorem_framework → witt_vector_frobenius_2 → holds_for_all

def evaluation_bound_main_theorem_framework : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (p : ℕ) [Fact p.Prime] [NeZero p]
  (W : alg_closure_zmod_p_probabilistic_independence_bounds p) (n : ℕ) (ζ : greedy_basis_inductive W n) (ξ : encoding_function_type W n) (κ : ℝ) (l : ℝ≥0) (E : G.almost_commutes_with_matrix dep → product_finite_type → ZMod (p ^ n))
  (d : filtered_measure_data ζ κ (alg_hom_rename dep) E) (P : sieve_parameter_conditions) (ok : P.valid_encoding_structure_conditional_midpoint_protocol (alg_hom_rename dep) κ) (h_k_g_snd : P.R + P.Δ + 3 ≤ p) (D : ℕ) (m : cell_lifting_data d.is_isometric_embedding_convex_comb P D)
  (h : lifted_basis_structure p (dep := dep) m.a.T D P.N) (s : ultrafilter_data) (σ : ℝ) (k : ℕ) {V : Type} (y : V → ι → witt_vector_over_Zp p) (a : move_type ι V),
  zero_map_module_commutes → S_eval_meets_bound → full_conditions_bundle ζ ξ κ l → (∀ i, 0 < dep i ∧ dep i ≤ n) →
  P.A = s.A * σ → P.N = s.N * σ → P.Δ = s.ε * P.N → a.valid_encoding_structure_conditional_midpoint_protocol k →
  (∀ v T θ, a = .t v T θ → (gen_set_at_j dep T).Nonempty → lift_data_structure (G.packaged_transference_data d ok h_k_g_snd h) (y v) T
      (sub_unit_construction_main_theorem_framework ξ E (fun i => (WittVector.frobenius)^[dep i - 1] (y v i)) T)) →
  good_pair_condition_algebraic_number_theory_minkowski_3 (G.packaged_transference_data d ok h_k_g_snd h)
    ((G.ultrafilter_data.S dep s (G.map_3 (fun v i => (WittVector.frobenius)^[dep i - 1] (y v i)) a)).eval
      (step_map_x ξ E (single_embedding_main_theorem_framework dep p) σ)) (teichmuller_lift_algebraic_number_theory_minkowski p dep P.N y a)

def final_implication_to_goal : Prop := holds_for_all → zero_map_module_commutes → S_eval_meets_bound → evaluation_bound_main_theorem_framework → submodule_epsilon_bound → main_theorem_statement_simplified

end bounded_height_framework.algebraic_number_theory_minkowski.evaluation_continuity_factorization.main_theorem_framework
