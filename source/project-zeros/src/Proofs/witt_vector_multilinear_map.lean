module

public import Proofs.witt_vector_frobenius
public import Proofs.normed_lattice_inner_product
public import Proofs.cotorsion_add_identities
public import Proofs.zeta_measure_existence
public import Proofs.asymptotic_relation_properties
public import Proofs.matroid_filtration_valuation
public import Proofs.convex_cone_partial_sums
public import Proofs.measurable_function_basics

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.witt_vector_p_adic_framework.witt_vector_fundamentals
open spectral_character_approximation.witt_vector_p_adic_framework entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 finsupp_zmod_p_pow transfer_structure_congruence single_finsupp_probabilistic_independence_bounds alg_closure_zmod_p_probabilistic_independence_bounds dense_data_structure Core)

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {D : dense_data_structure W}

structure structure_data_witt_vector_fundamentals (S : zeta_measure_structure D) (U : Set ℝ) (lam : ℝ≥0) (m : ℕ) where
  Ω : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)
  X : equivariant_zeta_structure m Ω (inner_product_module_map_teichmuller p (combined_subspace U) (combined_subspace U))
  φ : Ω.tomatroid_structure_entropy_decomposition_determinant_4.Hom W.M.tomatroid_structure_entropy_decomposition_determinant_4
  hφ : finite_strict_complete_distance.preserves_length φ
  val : ∀ N, fg_or_eventually N → transported_element hφ (X.ζ N) = S.modular_filter_def (combined_subspace U) lam (Function.Embedding.refl ℕ) N
  Λ : witt_vector_line_structure X

def decode_node (A : Type) [Fintype A] : A ↪ ℕ :=
  (Fintype.equivFin A).toEmbedding.trans ⟨fun k => k.val + 1, fun _ _ h => Fin.ext (Nat.succ_injective h)⟩

def witt_vector_finsupp_sum {A : Type} [Fintype A] (r : A → witt_vector_over_Zp p) : witt_vector_finsupp p := ∑ k, Finsupp.single (decode_node A k) (r k)

open Classical in
def equivariant_homomorphism_construction {A : Type} [Fintype A] (m : ℕ) (Z : A → product_finite_type → ZMod (p ^ (m + 1))) : exists_renaming_subgroup :=
  if h : ∃ g : exists_renaming_subgroup, ∀ k, loc_action g (teichmuller_rep_eval (Function.Embedding.refl ℕ) (single_finsupp_probabilistic_independence_bounds (decode_node A k) : finsupp_zmod_p_pow p m)) = Z k then h.choose else 1

def build_multilinear_map_from_structure {S : zeta_measure_structure D} {U : Set ℝ} {lam : ℝ≥0} {m : ℕ} (R : structure_data_witt_vector_fundamentals S U lam m) : encoding_function_type W (m + 1) :=
  fun {_ _} _ _ Z w a => equivariant_homomorphism_construction m Z • probabilistic_independence_bounds.span_of_finset_pairwise Finset.univ fun α => probabilistic_independence_bounds.span_of_finset_pairwise Finset.univ fun j : Fin (m + 1) =>
    a (α, j) • transported_element R.hφ (R.Λ.line (witt_vector_finsupp_sum (w α)) ((j : ℕ) + 1))

def map_element_via_homomorphism {S : zeta_measure_structure D} {U : Set ℝ} {lam : ℝ≥0} {m : ℕ} (R : structure_data_witt_vector_fundamentals S U lam m) (h : exists_renaming_subgroup) (a : ℕ) : filtration_pair W.M :=
  filtration_pair.map (R.hφ.comp (W.log_bound_invariant h)) (R.X.coordinate_cell a)

end spectral_character_approximation.witt_vector_p_adic_framework.witt_vector_fundamentals
