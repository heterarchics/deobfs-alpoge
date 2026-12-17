import Proofs.convolution_index_submodularity
import Proofs.modular_law_relations

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.modular_lattice_convolution
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

namespace index_join_meet_identities
variable {A : masking_structure}

theorem lattice_map_inf (ℓ : Nat.Primes) (S S' : A.M.Sub Unit) :
    A.B.map_stab ℓ (S ⊓ S') = A.B.map_stab ℓ S ⊓ A.B.map_stab ℓ S' := by
  have h1 : matrix_map_int_to_ring A.F (1 : Matrix Unit Unit ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
  simpa only [h1, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_comap_one] using A.B.index_map_matrix ℓ 1 S S'

theorem rel_from_cols_identity (ℓ : Nat.Primes) (S S' : A.M.Sub Unit) :
    A.B.local_relation_at_prime ℓ (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (S.Sub_sum S') =
      (A.prime_subgroup ℓ).T.rel (A.B.map_stab ℓ (S ⊔ S')) (A.B.map_stab ℓ S ⊔ A.B.map_stab ℓ S') := by
  have : matrix_map_int_to_ring A.F (Matrix.fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ)) = Matrix.fromCols 1 1 := by
    ext i (j | j) <;> simp [matrix_map_int_to_ring]
  rw [witt_vector_structure_algebraic_number_theory_minkowski.local_relation_at_prime, this, A.B.sub_module_cond, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_fromCols, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_fromCols]
  simp only [matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_one]

theorem join_relation_holds_for_valid_subobjects {S S' : A.M.Sub Unit} (h : A.sub_module_closure_inductive S) (h' : A.sub_module_closure_inductive S') :
    summable_log_weighted fun ℓ => (A.prime_subgroup ℓ).T.rel (A.B.map_stab ℓ (S ⊔ S')) (A.B.map_stab ℓ S ⊔ A.B.map_stab ℓ S') := by
  simp only [← rel_from_cols_identity]
  exact A.dg.summable _ _ (matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive.Sub_sum h h')

theorem index_at_prime_is_zero (S : A.M.Sub Unit) (ℓ : Nat.Primes) : (delta_object S).index ℓ = 0 :=
  (A.prime_subgroup ℓ).T.rel_eq_zero_of_le_modular_lattice_metric le_rfl

theorem conv_sub_unit_is_conv_sub {S : A.M.Sub Unit} (h : A.sub_module_closure_inductive S) : (delta_object S).good_function_structure_probabilistic_independence_bounds :=
  ⟨h, fun _ => le_rfl, summable_log_weighted.zero_2.mono fun ℓ => (index_at_prime_is_zero S ℓ).le⟩

variable {a b : product_lattice_type A}

theorem index_join_meet_formula (ha : a.good_function_structure_probabilistic_independence_bounds) (hb : b.good_function_structure_probabilistic_independence_bounds) (ℓ : Nat.Primes) :
    (a ⊔ b).index ℓ + (a ⊓ b).index ℓ =
      a.index ℓ + b.index ℓ + (A.prime_subgroup ℓ).T.rel (A.B.map_stab ℓ (a.1 ⊔ b.1)) (A.B.map_stab ℓ a.1 ⊔ A.B.map_stab ℓ b.1) := by
  have hle : A.B.map_stab ℓ a.1 ⊔ A.B.map_stab ℓ b.1 ≤ A.B.map_stab ℓ (a.1 ⊔ b.1) := (A.B.map_stab ℓ).mono.le_map_sup _ _
  simp only [product_lattice_type.index, Prod.fst_sup, Prod.snd_sup, Prod.fst_inf, Prod.snd_inf, Pi.sup_apply, Pi.inf_apply]
  rw [lattice_map_inf, (A.prime_subgroup ℓ).T.rel_add (sup_le_sup (ha.le ℓ) (hb.le ℓ)) hle, add_assoc,
    ← (A.prime_subgroup ℓ).T.rel_modular_law_pair (ha.le ℓ) (hb.le ℓ), add_comm]

theorem good_function_structure_probabilistic_independence_bounds.sup_2 (ha : a.good_function_structure_probabilistic_independence_bounds) (hb : b.good_function_structure_probabilistic_independence_bounds) : (a ⊔ b).good_function_structure_probabilistic_independence_bounds where
  word := matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive.sup ha.word hb.word
  le ℓ := (sup_le_sup (ha.le ℓ) (hb.le ℓ)).trans ((A.B.map_stab ℓ).mono.le_map_sup _ _)
  fin := ((ha.fin.add hb.fin).add (join_relation_holds_for_valid_subobjects ha.word hb.word)).mono fun ℓ =>
    le_self_add.trans (index_join_meet_formula ha hb ℓ).le

theorem good_function_structure_probabilistic_independence_bounds.combine_x (ha : a.good_function_structure_probabilistic_independence_bounds) (hb : b.good_function_structure_probabilistic_independence_bounds) : (a ⊓ b).good_function_structure_probabilistic_independence_bounds where
  word := matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive.inf ha.word hb.word
  le ℓ := (inf_le_inf (ha.le ℓ) (hb.le ℓ)).trans (lattice_map_inf ℓ _ _).ge
  fin := ((ha.fin.add hb.fin).add (join_relation_holds_for_valid_subobjects ha.word hb.word)).mono fun ℓ =>
    le_add_self.trans (index_join_meet_formula ha hb ℓ).le

theorem weighted_index_sum_identity (ha : a.good_function_structure_probabilistic_independence_bounds) (hb : b.good_function_structure_probabilistic_independence_bounds) {w : Nat.Primes → ℝ} {c : ℝ}
    (hw : ∀ ℓ, |w ℓ| ≤ c * Real.log ℓ) :
    ∑' ℓ, w ℓ * ((a ⊔ b).index ℓ).toReal + ∑' ℓ, w ℓ * ((a ⊓ b).index ℓ).toReal =
      ∑' ℓ, w ℓ * (a.index ℓ).toReal + ∑' ℓ, w ℓ * (b.index ℓ).toReal + ∑' ℓ, w ℓ * A.B.sup_relation_real ℓ a.1 b.1 := by
  have hs := join_relation_holds_for_valid_subobjects ha.word hb.word
  have hsup := good_function_structure_probabilistic_independence_bounds.sup_2 ha hb
  have hinf := good_function_structure_probabilistic_independence_bounds.combine_x ha hb
  rw [← (hsup.fin.summable_log_weighted_bounded_product hw).tsum_add (hinf.fin.summable_log_weighted_bounded_product hw),
    ← (ha.fin.summable_log_weighted_bounded_product hw).tsum_add (hb.fin.summable_log_weighted_bounded_product hw)]
  refine Eq.trans (tsum_congr fun ℓ => ?_)
    (((ha.fin.summable_log_weighted_bounded_product hw).add (hb.fin.summable_log_weighted_bounded_product hw)).tsum_add (hs.summable_log_weighted_bounded_product hw))
  rw [← mul_add, ← ENNReal.toReal_add (hsup.fin.summable_log_weighted_finite_values ℓ) (hinf.fin.summable_log_weighted_finite_values ℓ),
    index_join_meet_formula ha hb, ENNReal.toReal_add ((ha.fin.add hb.fin).summable_log_weighted_finite_values ℓ) (hs.summable_log_weighted_finite_values ℓ),
    ENNReal.toReal_add (ha.fin.summable_log_weighted_finite_values ℓ) (hb.fin.summable_log_weighted_finite_values ℓ), mul_add, mul_add]
  rfl

end index_join_meet_identities

open index_join_meet_identities in
theorem main_result_instance_modular_lattice_convolution : index_join_meet_identities := fun _ =>
  ⟨fun _ h => conv_sub_unit_is_conv_sub h, fun _ _ ha hb =>
    ⟨good_function_structure_probabilistic_independence_bounds.sup_2 ha hb, good_function_structure_probabilistic_independence_bounds.combine_x ha hb, fun _ _ hw => weighted_index_sum_identity ha hb hw⟩⟩

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.modular_lattice_convolution
