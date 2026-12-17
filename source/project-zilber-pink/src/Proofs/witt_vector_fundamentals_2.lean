import Proofs.witt_vector_frobenius_4

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle
open bounded_height_framework.algebraic_number_theory_minkowski entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller
open entropy_decomposition_determinant.probabilistic_independence_bounds (positive_valuation_set localization_at_prime_derivation_existence_localization transfer_structure_congruence single_finsupp_probabilistic_independence_bounds alg_closure_zmod_p_probabilistic_independence_bounds dense_data_structure Core)

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {D : dense_data_structure W}

structure structure_data_witt_vector_fundamentals (S : zeta_measure_structure D) (U : Set ℝ) (lam : ℝ≥0) (m : ℕ) where
  Ω : finite_strict_complete_distance.{0} (positive_valuation_set p)
  X : equivariant_zeta_structure m Ω (inner_product_module_map_teichmuller p (indicator_nnreal_module_map_teichmuller U) (indicator_nnreal_module_map_teichmuller U))
  φ : Ω.tomatroid_structure_entropy_decomposition_determinant_4.Hom W.M.tomatroid_structure_entropy_decomposition_determinant_4
  hφ : finite_strict_complete_distance.preserves_length φ
  val : ∀ N, fg_or_eventually N → transported_element hφ (X.ζ N) = S.modular_filter_def (indicator_nnreal_module_map_teichmuller U) lam (Function.Embedding.refl ℕ) N
  Λ : witt_vector_line_structure X

def decode_node (A : Type) [Fintype A] : A ↪ ℕ :=
  (Fintype.equivFin A).toEmbedding.trans ⟨fun k => k.val + 1, fun _ _ h => Fin.ext (Nat.succ_injective h)⟩

def witt_vector_finsupp_sum {A : Type} [Fintype A] (r : A → witt_vector_over_Zp p) : witt_vector_finsupp p := ∑ k, Finsupp.single (decode_node A k) (r k)

open Classical in
def module_action_property {A : Type} [Fintype A] (m : ℕ) (Z : A → saturation_set → ZMod (p ^ (m + 1))) : exists_renaming_subgroup :=
  if h : ∃ g : exists_renaming_subgroup, ∀ k, loc_action g (theta_specialization (Function.Embedding.refl ℕ) (single_finsupp_probabilistic_independence_bounds (decode_node A k) : localization_at_prime_derivation_existence_localization p m)) = Z k then h.choose else 1

def build_multilinear_map_from_structure {S : zeta_measure_structure D} {U : Set ℝ} {lam : ℝ≥0} {m : ℕ} (R : structure_data_witt_vector_fundamentals S U lam m) : encoding_function_type W (m + 1) :=
  fun {_ _} _ _ Z w a => module_action_property m Z • probabilistic_independence_bounds.span_of_finset_pairwise Finset.univ fun α => probabilistic_independence_bounds.span_of_finset_pairwise Finset.univ fun j : Fin (m + 1) =>
    a (α, j) • transported_element R.hφ (R.Λ.line (witt_vector_finsupp_sum (w α)) ((j : ℕ) + 1))

def map_element_via_homomorphism {S : zeta_measure_structure D} {U : Set ℝ} {lam : ℝ≥0} {m : ℕ} (R : structure_data_witt_vector_fundamentals S U lam m) (h : exists_renaming_subgroup) (a : ℕ) : filtration_pair W.M :=
  filtration_pair.map (R.hφ.comp (W.log_bound_invariant h)) (R.X.coordinate_cell a)

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle
