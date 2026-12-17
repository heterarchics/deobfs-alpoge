import Proofs.witt_vector_frobenius_7
import Proofs.witt_vector_equivariance
import Proofs.approximation_distance_conv

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 finsupp_zmod_p_pow transfer_structure_congruence single_finsupp_probabilistic_independence_bounds alg_closure_zmod_p_probabilistic_independence_bounds dense_data_structure Core)

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ}

def embedding_matrix (y : witt_vector_over_Zp p) : Matrix Unit Bool (witt_vector_over_Zp p) := Matrix.of fun _ b => if b then y else 1

def bool_indexed_family_zmod (Z X : product_finite_type → ZMod (p ^ n)) (z : ZMod (p ^ n)) : Bool → product_finite_type → ZMod (p ^ n) :=
  fun b ω => if b then X ω else Z ω + z * X ω

def teichmuller_shift_invariance (ξ : morphism_family_type W n) (V : Bool → product_finite_type → ZMod (p ^ n))
    (L : ZMod (p ^ n) → filtration_pair W.M) : Prop :=
  ∀ (z : ZMod (p ^ n)) (t : (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)ˣ) (y : witt_vector_over_Zp p) (a : Unit × Fin n → ℝ≥0),
    cauchy_seq_witt_vector p (fun D => units_to_order_iso ((L z).tor p D (inverse_iterate_frobenius_units_algebraic_number_theory_minkowski_3 D t)) • ξ V (embedding_matrix y) a)
      (ξ V (embedding_matrix ((z.val : witt_vector_over_Zp p) + WittVector.teichmuller p ((t⁻¹ : (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)ˣ) : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) *
          (y - (z.val : witt_vector_over_Zp p)))) a)

def teichmuller_additive_shift_invariance (ξ : morphism_family_type W n) (V : Bool → product_finite_type → ZMod (p ^ n))
    (L : ZMod (p ^ n) → filtration_pair W.M) : Prop :=
  ∀ (w : ZMod (p ^ n)) (t : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (y : witt_vector_over_Zp p) (a : Unit × Fin n → ℝ≥0),
    cauchy_seq_witt_vector p (fun D => units_to_order_iso (conjugated_toral_element L D w (inverse_iterate_frobenius D t)) • ξ V (embedding_matrix y) a)
      (ξ V (embedding_matrix (y + WittVector.teichmuller p t * (w.val : witt_vector_over_Zp p))) a)

def frobenius_orbit_asymptotic_bound {D : dense_data_structure W} (S : zeta_function_structure D) (U : Set ℝ) (lam : ℝ≥0) : Prop :=
  ∀ (o : ℕ) (ξ : morphism_family_type W (o + 1)) (ι : ℕ ↪ ℕ) (Ω : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))
      (X : equivariant_zeta_structure o Ω (inner_product_module_map_teichmuller p (indicator_nnreal_module_map_teichmuller U) (indicator_nnreal_module_map_teichmuller U)))
    (φ : Ω.tomatroid_structure_entropy_decomposition_determinant_2.Hom W.M.tomatroid_structure_entropy_decomposition_determinant_2) (hφ : finite_strict_complete_distance.preserves_length φ), full_level_property S U lam o ξ →
    (∀ N, fg_or_eventually N → finite_strict_complete_distance.cone_maps_to_cone φ (hφ Unit) (X.ζ N) = S.conditional_majorant_definition (indicator_nnreal_module_map_teichmuller U) lam ι N) → ∀ z : witt_vector_over_Zp p, ∃ c : ℝ,
        ∀ᶠ D in atTop,
      ∀ x : witt_vector_over_Zp p, (WittVector.frobenius)^[D + o] x = z →
        witt_congruence_pair (units_to_order_iso (witt_vector_unit (fun y => (X.half_module y).map hφ) D x) • ((X.half_module 0).map hφ).up)
          (ξ (bool_indexed_family_zmod (teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds 0 : finsupp_zmod_p_pow p o)) (teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds 1 : finsupp_zmod_p_pow p o)) 0) (embedding_matrix z)
              (Pi.single ((), Fin.last o) 1))
          (c / (p : ℝ) ^ D)

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 finsupp_zmod_p_pow transfer_structure_congruence single_finsupp_probabilistic_independence_bounds alg_closure_zmod_p_probabilistic_independence_bounds dense_data_structure Core)

def witt_vector_character_sum : Prop := dense_subring_predicate_quantifier fun {p} _ _ {W} _ S U lam m =>
  ∀ (o : ℕ) (ho : o < m + 1) (ξ : morphism_family_type W (m + 1)) (index_map_x : morphism_family_type W (o + 1)),
      full_level_property S U lam m ξ →
    full_level_property S U lam o index_map_x → ∀ {A : Type} [Fintype A] [DecidableEq A]
        (Z : A → product_finite_type → ZMod (p ^ (m + 1)))
      (w : Matrix Unit A (witt_vector_over_Zp p)), uniform_random_variable (fun ω α => Z α ω) → matrix_submodule_retraction w →
      (∀ k, ∃ r : ℤ, (p : witt_vector_over_Zp p) ^ (o + 1) ∣ w () k - r) →
      index_map_x (fun α ω => probabilistic_independence_bounds.subgroup_map p (o + 1) (Z α ω)) w (Pi.single ((), Fin.last o) 1) =
        ξ Z w (Pi.single ((), ⟨o, ho⟩) 1)

def torus_twisted_asymptotic_bound : Prop := dense_subring_predicate_quantifier fun {p} _ _ {W} _ S U lam m =>
  ∀ (o : ℕ), o < m + 1 → ∀ (ι : ℕ ↪ ℕ) (c : ℕ) (t : (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)ˣ) (lift_family_to : product_finite_type → ZMod (p ^ (m + 1)))
      (N N' : filtration_pair W.M), c ≤ o →
    (fun ω => probabilistic_independence_bounds.subgroup_map p (o + 1) (lift_family_to ω)) = teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds 0 : finsupp_zmod_p_pow p o) →
    uniform_random_variable (fun ω b => bool_indexed_family_zmod lift_family_to (teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds 1 : finsupp_zmod_p_pow p m)) 0 b ω) →
    N.up = S.conditional_majorant_definition (indicator_nnreal_module_map_teichmuller U) lam ι (to_subspace_family (single_finsupp_probabilistic_independence_bounds 1 : finsupp_zmod_p_pow p m)) → N.eval_composed_with_w_nonzero =
        S.conditional_majorant_definition (indicator_nnreal_module_map_teichmuller U) lam ι (hyp (1 : transfer_structure_congruence p m) 1) →
    N'.up = S.conditional_majorant_definition (indicator_nnreal_module_map_teichmuller U) lam ι (to_subspace_family (single_finsupp_probabilistic_independence_bounds 0 : finsupp_zmod_p_pow p o)) → N'.eval_composed_with_w_nonzero =
        S.conditional_majorant_definition (indicator_nnreal_module_map_teichmuller U) lam ι (hyp (1 : transfer_structure_congruence p o) 0) →
    ∃ C : ℝ, ∀ᶠ D in atTop,
      witt_congruence_pair (units_to_order_iso (N'.tor p D (inverse_iterate_frobenius_units_algebraic_number_theory_minkowski_3 D t⁻¹)) •
          S.G (indicator_nnreal_module_map_teichmuller U) (o + 1) (o + 1) (fun ω =>
              probabilistic_independence_bounds.subgroup_map p (o + 1) (lift_family_to ω + (p : ZMod (p ^ (m + 1))) ^ c *
            teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds 1 : finsupp_zmod_p_pow p m) ω)))
        (units_to_order_iso (N.tor p D (inverse_iterate_frobenius_units_algebraic_number_theory_minkowski_3 D t)) •
          S.G (indicator_nnreal_module_map_teichmuller U) (o + 1) (o + 1) (fun ω =>
              probabilistic_independence_bounds.subgroup_map p (o + 1) (lift_family_to ω + (p : ZMod (p ^ (m + 1))) ^ c *
            teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds 1 : finsupp_zmod_p_pow p m) ω)))
        (C / (p : ℝ) ^ D)

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 finsupp_zmod_p_pow transfer_structure_congruence single_finsupp_probabilistic_independence_bounds alg_closure_zmod_p_probabilistic_independence_bounds dense_data_structure Core)

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ}

def witt_vector_col_matrix {A : Type} (r : A → witt_vector_over_Zp p) : Matrix Unit A (witt_vector_over_Zp p) := Matrix.of fun _ => r

def weighted_teichmuller_sum {A L : Type} [Fintype L] [DecidableEq A] (k : L → A) (c : L → ℕ) (t : L → algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) : A →
    witt_vector_over_Zp p :=
  ∑ l, Pi.single (k l) ((p : witt_vector_over_Zp p) ^ c l * WittVector.teichmuller p (t l))

def mixed_indexed_bilinear_form (ξ : morphism_family_type W n) {A L N : Type} [Fintype A] [Fintype L] [Fintype N] [DecidableEq A]
    [DecidableEq L]
    [DecidableEq N] (Z : A → product_finite_type → ZMod (p ^ n)) (V : N × L → product_finite_type → ZMod (p ^ n)) (k : L → A)
        (c : L → ℕ)
    (t : L → algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (j : Fin n) (i : N) : W.M.F :=
  ξ (Sum.elim Z V) (witt_vector_col_matrix (Sum.elim 0 fun q => if q.1 = i then 1 else 0))
      (Pi.single ((), j) 1) ⊞₂
    probabilistic_independence_bounds.box_finset_sum Finset.univ fun l => ξ (Sum.elim Z V)
      (witt_vector_col_matrix (Sum.elim (Pi.single (k l) ((p : witt_vector_over_Zp p) ^ c l * WittVector.teichmuller p (t l)))
          (Pi.single (i, l) 1)))
      (Pi.single ((), j) 1)

def indicator_matrix_construction : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : alg_closure_zmod_p_probabilistic_independence_bounds p) (n : ℕ) (ζ : greedy_basis_inductive W n) (ξ : morphism_family_type W n)
      (κ : ℝ),
    good_morphism_structure ζ ξ κ → ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → product_finite_type → ZMod (p ^ n))
        (N L : ℕ)
      (V : Fin (N + 1) × Fin L → product_finite_type → ZMod (p ^ n)) (k : Fin L → A) (c : Fin L → ℕ)
      (t : Fin L → algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (j : Fin n),
      uniform_random_variable (fun ω α => Sum.elim Z V α ω) → matrix_submodule_retraction (witt_vector_col_matrix (weighted_teichmuller_sum k c t)) →
      dist (ξ Z (witt_vector_col_matrix (weighted_teichmuller_sum k c t)) (Pi.single ((), j) 1))
          (probabilistic_independence_bounds.box_finset_sum Finset.univ fun i =>
              ((N + 1 : ℕ) : ℝ≥0)⁻¹ • mixed_indexed_bilinear_form ξ Z V k c t j i) ^ 2 ≤
        L * ((j : ℝ) + 1) * κ / (N + 1)

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 finsupp_zmod_p_pow transfer_structure_congruence single_finsupp_probabilistic_independence_bounds alg_closure_zmod_p_probabilistic_independence_bounds dense_data_structure Core)

def norm_existence_with_dependence : Prop := dense_subring_predicate_quantifier fun {p} _ _ {W} _ S U lam m =>
  ∀ (o : ℕ), o < m + 1 → ∀ (ξ : morphism_family_type W (m + 1)) (index_map_x : morphism_family_type W (o + 1)) (ι : ℕ ↪ ℕ)
    (lift_family_to : product_finite_type → ZMod (p ^ (m + 1))), full_level_property S U lam m ξ → full_level_property S U lam o index_map_x →
    (fun ω => probabilistic_independence_bounds.subgroup_map p (o + 1) (lift_family_to ω)) = teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds 0 : finsupp_zmod_p_pow p o) →
    (∃ I : Finset pair_index_type_entropy_decomposition_determinant, combined_selection p m ι 1 ∉ I ∧ DependsOn lift_family_to (I : Set pair_index_type_entropy_decomposition_determinant)) →
    uniform_random_variable (fun ω b => bool_indexed_family_zmod lift_family_to (teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds 1 : finsupp_zmod_p_pow p m)) 0 b ω) →
    (∃ N : filtration_pair W.M, tor_semi_invariance_property (S.weighted_sum_of_generators (indicator_nnreal_module_map_teichmuller U) (m + 1)) ξ
        (bool_indexed_family_zmod lift_family_to (teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds 1 : finsupp_zmod_p_pow p m)) 0) true N ∧
      N.up = S.conditional_majorant_definition (indicator_nnreal_module_map_teichmuller U) lam ι (to_subspace_family (single_finsupp_probabilistic_independence_bounds 1 : finsupp_zmod_p_pow p m)) ∧ N.eval_composed_with_w_nonzero =
          S.conditional_majorant_definition (indicator_nnreal_module_map_teichmuller U) lam ι (hyp (1 : transfer_structure_congruence p m) 1)) ∧
    ∃ N' : filtration_pair W.M, tor_semi_invariance_property (S.weighted_sum_of_generators (indicator_nnreal_module_map_teichmuller U) (o + 1)) index_map_x
        (fun b ω => probabilistic_independence_bounds.subgroup_map p (o + 1) (bool_indexed_family_zmod lift_family_to (teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds 1 : finsupp_zmod_p_pow p m)) 0 b ω)) false N' ∧
      N'.up = S.conditional_majorant_definition (indicator_nnreal_module_map_teichmuller U) lam ι (to_subspace_family (single_finsupp_probabilistic_independence_bounds 0 : finsupp_zmod_p_pow p o)) ∧ N'.eval_composed_with_w_nonzero =
          S.conditional_majorant_definition (indicator_nnreal_module_map_teichmuller U) lam ι (hyp (1 : transfer_structure_congruence p o) 0)

def bool_indexed_selection : Prop := equivariance_property_witt_vector_fundamentals → hyp_one_meet_low → norm_existence_with_dependence

def level_morphism_teichmuller_evaluation : Prop := dense_subring_predicate_quantifier fun {p} _ _ {W} _ S U lam m =>
  ∀ (o : ℕ) (ho : o < m + 1) (ξ : morphism_family_type W (m + 1)) (index_map_x : morphism_family_type W (o + 1)) (ι : ℕ ↪ ℕ)
    (lift_family_to : product_finite_type → ZMod (p ^ (m + 1))) (c : ℕ) (t : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p), full_level_property S U lam m ξ →
                    full_level_property S U lam o index_map_x →
    (fun ω => probabilistic_independence_bounds.subgroup_map p (o + 1) (lift_family_to ω)) = teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds 0 : finsupp_zmod_p_pow p o) →
    (∃ I : Finset pair_index_type_entropy_decomposition_determinant, combined_selection p m ι 1 ∉ I ∧ DependsOn lift_family_to (I : Set pair_index_type_entropy_decomposition_determinant)) →
    uniform_random_variable (fun ω b => bool_indexed_family_zmod lift_family_to (teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds 1 : finsupp_zmod_p_pow p m)) 0 b ω) →
    index_map_x (fun b ω => probabilistic_independence_bounds.subgroup_map p (o + 1) (bool_indexed_family_zmod lift_family_to (teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds 1 : finsupp_zmod_p_pow p m)) 0 b ω))
                 (embedding_matrix ((p : witt_vector_over_Zp p) ^ c * WittVector.teichmuller p t)) (Pi.single ((), Fin.last o) 1) =
      ξ (bool_indexed_family_zmod lift_family_to (teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds 1 : finsupp_zmod_p_pow p m)) 0)
          (embedding_matrix ((p : witt_vector_over_Zp p) ^ c * WittVector.teichmuller p t))
        (Pi.single ((), ⟨o, ho⟩) 1)

def main_implication_chain_witt_vector_fundamentals_3 : Prop := p_adic_separation_and_convergence → witt_vector_character_sum → norm_existence_with_dependence → torus_twisted_asymptotic_bound →
    level_morphism_teichmuller_evaluation

def zmod_lift_discrete_transform : Prop := level_morphism_teichmuller_evaluation → dense_subring_predicate_quantifier fun S U lam m =>
    truncation_compatibility_algebraic_number_theory_minkowski S U lam m two_column_witt_vector

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 finsupp_zmod_p_pow transfer_structure_congruence single_finsupp_probabilistic_independence_bounds alg_closure_zmod_p_probabilistic_independence_bounds dense_data_structure Core)

def wronskian_disjoint_support : Prop := dense_subring_predicate_quantifier fun {p} _ _ {W} _ S U lam m =>
  ∀ (o : ℕ), o < m + 1 → ∀ (ι : ℕ ↪ ℕ) (N N' : filtration_pair W.M),
    N.up = S.conditional_majorant_definition (indicator_nnreal_module_map_teichmuller U) lam ι (to_subspace_family (single_finsupp_probabilistic_independence_bounds 1 : finsupp_zmod_p_pow p m)) → N.eval_composed_with_w_nonzero =
        S.conditional_majorant_definition (indicator_nnreal_module_map_teichmuller U) lam ι (hyp (1 : transfer_structure_congruence p m) 1) →
    N'.up = S.conditional_majorant_definition (indicator_nnreal_module_map_teichmuller U) lam ι (to_subspace_family (single_finsupp_probabilistic_independence_bounds 0 : finsupp_zmod_p_pow p o)) → N'.eval_composed_with_w_nonzero =
        S.conditional_majorant_definition (indicator_nnreal_module_map_teichmuller U) lam ι (hyp (1 : transfer_structure_congruence p o) 0) →
    step_function_structure_entropy_decomposition_determinant.pairwise_orthogonality (fun b : Bool => if b then N.up else N'.up) (fun b => if b then N.eval_composed_with_w_nonzero else N'.eval_composed_with_w_nonzero)

def norm_sum_compatibility : Prop := dense_subring_predicate_quantifier fun {p} _ _ {W} _ S U lam m =>
  ∀ (o : ℕ), o < m + 1 → ∀ (ι : ℕ ↪ ℕ) (c : ℕ) (lift_family_to : product_finite_type → ZMod (p ^ (m + 1)))
      (N N' : filtration_pair W.M), c ≤ o →
    (fun ω => probabilistic_independence_bounds.subgroup_map p (o + 1) (lift_family_to ω)) = teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds 0 : finsupp_zmod_p_pow p o) →
    uniform_random_variable (fun ω b => bool_indexed_family_zmod lift_family_to (teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds 1 : finsupp_zmod_p_pow p m)) 0 b ω) →
    N.up = S.conditional_majorant_definition (indicator_nnreal_module_map_teichmuller U) lam ι (to_subspace_family (single_finsupp_probabilistic_independence_bounds 1 : finsupp_zmod_p_pow p m)) → N.eval_composed_with_w_nonzero =
        S.conditional_majorant_definition (indicator_nnreal_module_map_teichmuller U) lam ι (hyp (1 : transfer_structure_congruence p m) 1) →
    N'.up = S.conditional_majorant_definition (indicator_nnreal_module_map_teichmuller U) lam ι (to_subspace_family (single_finsupp_probabilistic_independence_bounds 0 : finsupp_zmod_p_pow p o)) → N'.eval_composed_with_w_nonzero =
        S.conditional_majorant_definition (indicator_nnreal_module_map_teichmuller U) lam ι (hyp (1 : transfer_structure_congruence p o) 0) →
    step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (N'.up ⊞₂ N.up) (N'.eval_composed_with_w_nonzero ⊞₂ N.eval_composed_with_w_nonzero)
      (S.G (indicator_nnreal_module_map_teichmuller U) (o + 1) (o + 1) (fun ω =>
          probabilistic_independence_bounds.subgroup_map p (o + 1) (lift_family_to ω + (p : ZMod (p ^ (m + 1))) ^ c *
        teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds 1 : finsupp_zmod_p_pow p m) ω)))

def norm_asymptotic_decay : Prop := dense_subring_predicate_quantifier fun {p} _ _ {W} _ S U lam m =>
  ∀ (o : ℕ), o < m + 1 → ∀ (ι : ℕ ↪ ℕ) (c : ℕ) (lift_family_to : product_finite_type → ZMod (p ^ (m + 1)))
      (N' : filtration_pair W.M), c ≤ o →
    (fun ω => probabilistic_independence_bounds.subgroup_map p (o + 1) (lift_family_to ω)) = teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds 0 : finsupp_zmod_p_pow p o) →
    uniform_random_variable (fun ω b => bool_indexed_family_zmod lift_family_to (teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds 1 : finsupp_zmod_p_pow p m)) 0 b ω) →
    N'.up = S.conditional_majorant_definition (indicator_nnreal_module_map_teichmuller U) lam ι (to_subspace_family (single_finsupp_probabilistic_independence_bounds 0 : finsupp_zmod_p_pow p o)) → N'.eval_composed_with_w_nonzero =
        S.conditional_majorant_definition (indicator_nnreal_module_map_teichmuller U) lam ι (hyp (1 : transfer_structure_congruence p o) 0) →
    ∃ c' : ℝ, ∀ᶠ D in atTop, N'.bounded_lattice_approximation p D c'
      (S.G (indicator_nnreal_module_map_teichmuller U) (o + 1) (o + 1) (fun ω =>
          probabilistic_independence_bounds.subgroup_map p (o + 1) (lift_family_to ω + (p : ZMod (p ^ (m + 1))) ^ c *
        teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds 1 : finsupp_zmod_p_pow p m) ω)))

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle

end

end

section

open MeasureTheory Filter
open scoped NNReal
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller bounded_height_framework.algebraic_number_theory_minkowski

namespace torus_twist_bound
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

theorem torus_twist_bound_from_pair {p D : ℕ} (hp : p ≠ 0) {N₁ N₂ : filtration_pair M}
    (hC : step_function_structure_entropy_decomposition_determinant.pairwise_orthogonality (fun b : Bool => if b then N₂.up else N₁.up)
        (fun b => if b then N₂.eval_composed_with_w_nonzero else N₁.eval_composed_with_w_nonzero))
    {y : M.F} (hk : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (N₁.up ⊞₂ N₂.up) (N₁.eval_composed_with_w_nonzero ⊞₂ N₂.eval_composed_with_w_nonzero) y) {c : ℝ} (hF : N₁.bounded_lattice_approximation p D c y)
    (t : Kˣ) :
    witt_congruence_pair (units_to_order_iso (N₁.tor p D t⁻¹) • y) (units_to_order_iso (N₂.tor p D t) • y) ((c + c) / (p : ℝ) ^ D) := by
  obtain ⟨C, coord, -⟩ := hC.pairing_extension
  have H₁ : measurable_sq_integrable C fun q => q false :=
    ⟨measurable_pi_apply _, measurable_filtration_measure.measurable_cell_determines_Lp2 C (measurable_pi_apply _) fun a =>
        (coord false a).1⟩
  have H₂ : measurable_sq_integrable C fun q => q true :=
    ⟨measurable_pi_apply _, measurable_filtration_measure.measurable_cell_determines_Lp2 C (measurable_pi_apply _) fun a =>
        (coord true a).1⟩
  have e₁ : element_from_sq_integrable H₁ = N₁ := uniqueness_from_step_data H₁ (fun a => (coord false a).1) fun a => (coord false a).2
  have e₂ : element_from_sq_integrable H₂ = N₂ := uniqueness_from_step_data H₂ (fun a => (coord true a).1) fun a => (coord true a).2
  have eL : (H₁.add H₂).mem.toLp (fun q => q false + q true) = H₁.mem.toLp _ + H₂.mem.toLp _ :=
    H₁.mem.toLp_add H₂.mem
  have up : (element_from_sq_integrable (H₁.add H₂)).up = N₁.up ⊞₂ N₂.up := by
    rw [← e₁, ← e₂]
    show C.tag_of _ = C.tag_of _ ⊞₂ C.tag_of _
    rw [← C.to_stepFunction_add]
    exact congrArg C.tag_of eL
  have eval_composed_with_w_nonzero : (element_from_sq_integrable (H₁.add H₂)).eval_composed_with_w_nonzero = N₁.eval_composed_with_w_nonzero ⊞₂ N₂.eval_composed_with_w_nonzero := by
    rw [← e₁, ← e₂]
    show C.tag_of _ = C.tag_of _ ⊞₂ C.tag_of _
    rw [← C.to_stepFunction_add, ← neg_add]
    exact congrArg (fun f => C.tag_of (-f)) eL
  have step_bound_transfer : (element_from_sq_integrable (H₁.add H₂)).good_matrix_predicate y := by
    show step_function_structure_entropy_decomposition_determinant.good_matrix_predicate _ _ y
    rw [up, eval_composed_with_w_nonzero]
    exact hk
  have F₀ : (element_from_sq_integrable (H₁.add H₂)).bounded_lattice_approximation p D 0 y := filtration_pair.bounded_lattice_approximation.norm_at_zero_bound step_bound_transfer
  have F₁ : (element_from_sq_integrable H₁).bounded_lattice_approximation p D c y := e₁ ▸ hF
  have F₂ : (element_from_sq_integrable H₂).bounded_lattice_approximation p D c y := by
    intro f hf hper
    have back : ∀ a, f (a - 1 / (p : ℝ) ^ D) = f a := fun a => by
      rw [← hper (a - 1 / (p : ℝ) ^ D), sub_add_cancel]
    have sh := bilinear_pairing_bound H₁ (H₁.add H₂) F₁ F₀ (φ := fun q : ℝ × ℝ => f (q.2 - q.1))
      (hf.comp (measurable_snd.sub measurable_fst))
      (fun b a => by simp only; rw [sub_add_eq_sub_sub, back])
      (fun a b => by simp only; rw [add_sub_right_comm, hper])
    rw [add_zero] at sh
    rw [evaluation_via_composition H₂ hf]
    convert sh using 2
    funext q
    simp
  have fix : units_to_order_iso ((element_from_sq_integrable (H₁.add H₂)).tor p D t) • y = y :=
    smul_eq_self_of_stab_all_steps fun a => by rw [filtration_pair.tor_coe]; exact filtration_pair.stab_lift (step_bound_transfer a) _
  have of_target := torsion_point_approximation H₁ H₂ hp F₁ F₂ t
  rw [fix, e₁, e₂, map_mul, mul_smul] at of_target
  have := of_target.symm.smul (units_to_order_iso (N₁.tor p D t))⁻¹
  rw [inv_smul_smul, ← map_inv, ← map_inv] at this
  exact this.symm

end torus_twist_bound
end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle

end

end

section

open Filter
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller bounded_height_framework.algebraic_number_theory_minkowski

theorem torus_twisted_bound_from_comm_and_step_transfer (comm : wronskian_disjoint_support) (step_bound_transfer : norm_sum_compatibility) (setoid_ker_on_subset : norm_asymptotic_decay) :
    torus_twisted_asymptotic_bound := by
  intro p _ _ W _ Dg S U lam m hU hI ok o ho ι c t lift_family_to N N' hc h_main_bound_2 hunif h_nu_in_lattice h_det_nonzero term_nbjrne h_second_component_5
  obtain ⟨c', hc'⟩ := setoid_ker_on_subset p W Dg S U lam m hU hI ok o ho ι c lift_family_to N' hc h_main_bound_2 hunif term_nbjrne h_second_component_5
  have hC := comm p W Dg S U lam m hU hI ok o ho ι N N' h_nu_in_lattice h_det_nonzero term_nbjrne h_second_component_5
  have hk := step_bound_transfer p W Dg S U lam m hU hI ok o ho ι c lift_family_to N N' hc h_main_bound_2 hunif h_nu_in_lattice h_det_nonzero term_nbjrne h_second_component_5
  refine ⟨c' + c', hc'.mono fun D hD => ?_⟩
  have e : inverse_iterate_frobenius_units_algebraic_number_theory_minkowski_3 D t⁻¹ = (inverse_iterate_frobenius_units_algebraic_number_theory_minkowski_3 D t)⁻¹ := by simp [inverse_iterate_frobenius_units_algebraic_number_theory_minkowski_3]
  rw [e]
  exact torus_twist_bound.torus_twist_bound_from_pair (Fact.out : p.Prime).ne_zero hC hk hD (inverse_iterate_frobenius_units_algebraic_number_theory_minkowski_3 D t)

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle

end

end

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle
open bounded_height_framework.algebraic_number_theory_minkowski

theorem multi_hypothesis_implies_leaf_hypothesis (prodLift_x : witt_vector_character_sum) (levels : bool_indexed_selection)
    (comm : wronskian_disjoint_support)
    (step_bound_transfer : norm_sum_compatibility) (setoid_ker_on_subset : norm_asymptotic_decay) (recursive_finset : main_implication_chain_witt_vector_fundamentals_3)
    (standard : zmod_lift_discrete_transform)
    (move : equivariance_property_witt_vector_fundamentals) (inductive_step_property_holds_witt_vector_fundamentals : hyp_one_meet_low) : leaf_hypothesis :=
  fun lim => standard (recursive_finset lim prodLift_x (levels move inductive_step_property_holds_witt_vector_fundamentals) (torus_twisted_bound_from_comm_and_step_transfer comm step_bound_transfer setoid_ker_on_subset))

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle

end
