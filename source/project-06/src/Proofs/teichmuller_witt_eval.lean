import Proofs.coprime_unit_mod_p
import Proofs.support_weight_truncation

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_4
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial
open bounded_height_framework.E.diophantine_approximation_main_4 (index_type_v1 zero_label sum_lo_sq_times real_weight_function_witt_vector_weight_filtration nat_weight_function specialized_shifted_monomial_map witt_algebra_map support_exact_submodule main_truncation_properties ghost_map_properties_witt_vector_weight_filtration_2)

def teichmuller_scalar_property : Prop := ∀ (ι : Type) (s n k : ℕ) (τ : ι → ℝ) (p : ℕ) [Fact p.Prime] (N : ℕ)
  (F : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : index_type_v1 ι Unit s => n)), F ∈ support_exact_submodule p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k τ N →
  ∀ (x : index_type_v1 ι Unit s → witt_vector_over_Zp p) (c : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p),
    ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun l => WittVector.teichmuller p (c ^ nat_weight_function n k τ l) * x l) F = c ^ N * ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ x F

def unit_coeff_one_eval_invariance : Prop := ∀ (ι : Type) (s n k : ℕ) (hn : 0 < n) (τ : ι → ℝ) (p : ℕ) [Fact p.Prime] (E : ℕ)
  (F : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : index_type_v1 ι Unit s => n)) (x : index_type_v1 ι Unit s → witt_vector_over_Zp p), (x zero_label).coeff 0 = 1 →
    ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ x (specialized_shifted_monomial_map p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k hn τ E F) = ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ x F

def teichmuller_weighted_eval_identity : Prop := ∀ (ι : Type) (s n k : ℕ) (τ : ι → ℝ) (p : ℕ) [Fact p.Prime]
  (P : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => n)) (x : index_type_v1 ι Unit s → witt_vector_over_Zp p) (v : witt_vector_over_Zp p), 0 < n →
    (x zero_label).coeff 0 = 1 → v * x zero_label = 1 →
    ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ x (witt_algebra_map (s := s) (φ := Unit) p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k τ P) =
      ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun l => v ^ sum_lo_sq_times n k τ l * x (Sum.inl l)) P

def vanishing_weighted_eval_transfer : Prop := ∀ (ι : Type) (s n k : ℕ) (hn : 0 < n) (τ : ι → ℝ) (p : ℕ) [Fact p.Prime] (E : ℕ)
  (P : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => n)),
  witt_algebra_map (s := s) (φ := Unit) p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k τ P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (real_weight_function_witt_vector_weight_filtration n k τ) E →
  ∀ (m : witt_vector_over_Zp p) (z' : index_type_v1 ι Unit s → witt_vector_over_Zp p), m * z' zero_label = 1 →
    ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ z' (specialized_shifted_monomial_map p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k hn τ E (witt_algebra_map (s := s) (φ := Unit) p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k τ P)) = 0 →
    ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun l => m ^ sum_lo_sq_times n k τ l * z' (Sum.inl l)) P = 0

def weight_exponent_support_bounds : Prop := main_truncation_properties → ghost_map_properties_witt_vector_weight_filtration_2 → teichmuller_scalar_property → unit_coeff_one_eval_invariance → teichmuller_weighted_eval_identity → vanishing_weighted_eval_transfer

end bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_4
