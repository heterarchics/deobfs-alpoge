import Proofs.witt_vector_equivariance
import Proofs.witt_vector_frobenius_7
import Proofs.approximation_distance_conv

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle
open bounded_height_framework.algebraic_number_theory_minkowski entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 finsupp_zmod_p_pow transfer_structure_congruence single_finsupp_probabilistic_independence_bounds alg_closure_zmod_p_probabilistic_independence_bounds dense_data_structure Core)

namespace hyp_one_meet_low
open probabilistic_independence_bounds low_filtration_decomposition conditional_lift_independence

variable {p m : ℕ}

theorem hyp_one_meet_low_eq_low_hyp_one_meet_low_2_3 (l : ℕ) : (hyp (1 : transfer_structure_congruence p m) l ⊓ low p m (l + 1) : cost_structure p m) = low p m l := by
  ext v
  simp only [Submodule.mem_inf, co_ideal_hyperplane_decomposition.mem_hyperplane_iff_eval_zero, low, Finsupp.mem_supported',
      Set.mem_Iio, not_lt]
  constructor
  · rintro ⟨h₁, h₂⟩ x hx
    rcases hx.eq_or_lt with rfl | hx
    · exact h₁
    · exact h₂ x hx
  · intro h
    exact ⟨h l le_rfl, fun x hx => h x (Nat.le_of_succ_le hx)⟩

theorem in_hyp_one {l k : ℕ} (hk : l + 1 ≤ k) : (single_finsupp_probabilistic_independence_bounds k : finsupp_zmod_p_pow p m) ∈ hyp (1 : transfer_structure_congruence p m) l := by
  rw [co_ideal_hyperplane_decomposition.mem_hyperplane_iff_eval_zero]
  simp [Finsupp.single_apply]
  omega

end hyp_one_meet_low

open probabilistic_independence_bounds low_filtration_decomposition conditional_lift_independence hyp_one_meet_low in
theorem inductive_step_property_holds_witt_vector_fundamentals : hyp_one_meet_low := by
  intro p _ _ W _ D S U lam m ι l _ _ ok
  set E := teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds l : finsupp_zmod_p_pow p m)
  set I₀ := variable_set_upto_n (p ^ (m + 1)) ι l
  set B := box_finset_sum (Finset.range l) fun k => S.co (indicator_nnreal_module_map_teichmuller U) lam (m + 1) (teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds k : finsupp_zmod_p_pow p m))
  have h_cone_mem := co_in_cone S ok.pf (zmod_nat_indep (ι := ι) (m := m) l) lam
  have unit_generator_divisibility : DependsOn E ({combined_selection p m ι l} : Finset pair_index_type_entropy_decomposition_determinant) :=
      depends_on_special_element (Finset.mem_singleton_self _)
  have le_power_sum_bound := partial_sum_support_and_property (fun k => co_in_cone S ok.pf (zmod_nat_indep (ι := ι) (m := m) k) lam) l
  have h_measurable_2 := norm_bound_on_truncated_submodule (ι := ι) S ok.pf (le_refl (low p m l))
  have union : variable_set_upto_n (p ^ (m + 1)) ι (l + 1) = {combined_selection p m ι l} ∪ I₀ := by
    rw [succ_union, Finset.union_comm]
    simp [mapped_finset_image]
    rfl
  have disjoint_spans_preserved : Disjoint ({combined_selection p m ι l} : Finset pair_index_type_entropy_decomposition_determinant) I₀ := by
    simpa [mapped_finset_image] using (disjoint_singleton_2 (ι := ι) (p ^ (m + 1)) l).symm
  have h_subset_union : I₀ ⊆ variable_set_upto_n (p ^ (m + 1)) ι (l + 1) := union ▸ Finset.subset_union_right
  have h_mono_support := (h_measurable_2.atom_in_empty_support (reindex_depends_on _)).mono h_subset_union
  have h_atom_support_mono := (le_power_sum_bound.2.atom_in_empty_support (reindex_depends_on _)).mono h_subset_union
  have h_empty_support := (support_inclusion_below_d (Nat.lt_succ_self l) h_cone_mem.2).atom_in_empty_support (reindex_depends_on _)
  have atom_empty_support := (satisfies_probabilistic_independence_bounds_2 (W := W) ⟨_, reindex_depends_on I₀⟩).atom_in_empty_support (reindex_depends_on I₀) |>.mono h_subset_union
  have swap := (pythagorean_independent_families (v_d_indep_complement (ι := ι) (m := m) l) zero_is_nonzero_element h_cone_mem.1
      (by rw [midpoint_zero_left]; exact h_cone_mem.1)
    ((config_range_nonempty_closed _).1.zero) h_cone_mem.2 h_measurable_2 le_power_sum_bound.2).2.2
  rw [midpoint_zero_left, midpoint_zero_left] at swap
  have range : (Finset.range (l + 1)).erase l = Finset.range l := by
    rw [Finset.range_add_one, Finset.erase_insert Finset.notMem_range_self]
  have eq : S.conditional_majorant_definition (indicator_nnreal_module_map_teichmuller U) lam ι (hyp (1 : transfer_structure_congruence p m) l) =
      S.co (indicator_nnreal_module_map_teichmuller U) lam (m + 1) E ⊞₂ lam • indexed_module_construction W {combined_selection p m ι l} := by
    rw [S.decomposition_2 ok (d := l + 1) fun k hk => in_hyp_one hk, hyp_one_meet_low_eq_low_hyp_one_meet_low_2_3, zeta_function_structure.weight_majorant_definition,
      S.sum_decomposition_at_l ok (Nat.lt_succ_self l), range,
      inf_add_assoc_with_span h_mono_support ((indexed_set_nonempty_closed _).1.box _ h_empty_support _ h_atom_support_mono), swap, sup_of_g_and_co_equals_scaled_module S ok.pf ok.le l,
      ← inf_add_assoc_with_span h_empty_support ((indexed_set_nonempty_closed _).1.smul lam _ atom_empty_support), ← smul_sup_2, outer_measure_decomposition disjoint_spans_preserved, ← union]
  refine ⟨eq, ?_⟩
  rw [eq]
  exact (indexed_set_nonempty_closed _).1.box _ (h_cone_mem.2.atom_in_empty_support unit_generator_divisibility) _
      ((indexed_set_nonempty_closed _).1.smul lam _ (coordinate_projection_support.finite_set_is_measurable _))

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle
open bounded_height_framework.algebraic_number_theory_minkowski entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 finsupp_zmod_p_pow transfer_structure_congruence single_finsupp_probabilistic_independence_bounds alg_closure_zmod_p_probabilistic_independence_bounds dense_data_structure Core)

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {D : dense_data_structure W}

structure structure_data_witt_vector_fundamentals (S : zeta_function_structure D) (U : Set ℝ) (lam : ℝ≥0) (m : ℕ) where
  Ω : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
  X : equivariant_zeta_structure m Ω (inner_product_module_map_teichmuller p (indicator_nnreal_module_map_teichmuller U) (indicator_nnreal_module_map_teichmuller U))
  φ : Ω.tomatroid_structure_entropy_decomposition_determinant_2.Hom W.M.tomatroid_structure_entropy_decomposition_determinant_2
  hφ : finite_strict_complete_distance.preserves_length φ
  val : ∀ N, fg_or_eventually N → map_field_element hφ (X.ζ N) = S.conditional_majorant_definition (indicator_nnreal_module_map_teichmuller U) lam (Function.Embedding.refl ℕ) N
  Λ : line_structure X

def decode_node (A : Type) [Fintype A] : A ↪ ℕ :=
  (Fintype.equivFin A).toEmbedding.trans
      ⟨fun k => k.val + 1, fun _ _ h => Fin.ext (Nat.succ_injective h)⟩

def finsupp_sum_from_function {A : Type} [Fintype A] (r : A → witt_vector_over_Zp p) : witt_vector_finsupp p :=
  ∑ k, Finsupp.single (decode_node A k) (r k)

open Classical in
def module_action_property {A : Type} [Fintype A] (m : ℕ) (Z : A → product_finite_type → ZMod (p ^ (m + 1))) : exists_renaming_subgroup :=
  if h : ∃ g : exists_renaming_subgroup, ∀ k, loc_rename g (teichmuller_rep_eval (Function.Embedding.refl ℕ) (single_finsupp_probabilistic_independence_bounds (decode_node A k) : finsupp_zmod_p_pow p m)) =
      Z k then h.choose else 1

def evaluate_operator_expansion {S : zeta_function_structure D} {U : Set ℝ} {lam : ℝ≥0} {m : ℕ} (R : structure_data_witt_vector_fundamentals S U lam m) :
    morphism_family_type W (m + 1) :=
  fun {_ _} _ _ Z w a => module_action_property m Z • probabilistic_independence_bounds.box_finset_sum Finset.univ fun α =>
      probabilistic_independence_bounds.box_finset_sum Finset.univ fun j : Fin (m + 1) =>
    a (α, j) • map_field_element R.hφ (R.Λ.line (finsupp_sum_from_function (w α)) ((j : ℕ) + 1))

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle
open bounded_height_framework.algebraic_number_theory_minkowski entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 finsupp_zmod_p_pow transfer_structure_congruence single_finsupp_probabilistic_independence_bounds alg_closure_zmod_p_probabilistic_independence_bounds dense_data_structure Core)

def existence_implication_prop : Prop := (forall_odd_prime_implies fun X => Nonempty (line_structure X)) →
  dense_subring_predicate_quantifier fun S U lam m => Nonempty (structure_data_witt_vector_fundamentals S U lam m)

def modular_system_solvability_prop : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (m : ℕ) {A : Type} [Fintype A]
    [DecidableEq A]
  (Z : A → product_finite_type → ZMod (p ^ (m + 1))), uniform_random_variable (fun ω α => Z α ω) →
    ∀ k, loc_rename (module_action_property m Z) (teichmuller_rep_eval (Function.Embedding.refl ℕ) (single_finsupp_probabilistic_independence_bounds (decode_node A k) : finsupp_zmod_p_pow p m)) = Z k

def operator_equivariance_prop : Prop := dense_subring_predicate_quantifier fun {p} _ _ {_} _ S U lam m =>
  ∀ (R : structure_data_witt_vector_fundamentals S U lam m) (h h' : exists_renaming_subgroup) (g : transfer_structure_congruence p m) (v : witt_vector_finsupp p) (j : ℕ), v 0 = 0 →
      v.witt_vector_is_unit_coeff → j ≤ m + 1 →
    g.1 (single_finsupp_probabilistic_independence_bounds 0) = single_finsupp_probabilistic_independence_bounds 0 → map_scalar_mult g (hyp 1 0) = hyp 1 0 →
    (∀ l, v l ≠ 0 → loc_rename h' (teichmuller_rep_eval (Function.Embedding.refl ℕ) (single_finsupp_probabilistic_independence_bounds l : finsupp_zmod_p_pow p m)) =
      loc_rename h (teichmuller_rep_eval (Function.Embedding.refl ℕ) (g.1 (single_finsupp_probabilistic_independence_bounds l)))) →
    h' • map_field_element R.hφ (R.Λ.line v j) = h • map_field_element R.hφ (R.Λ.line (apply_g_to_sum g v) j)

def group_action_laws : Prop := line_equivariance_under_homomorphism_algebraic_number_theory_minkowski_3 → operator_equivariance_prop

def unipotent_linear_equiv : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) {A A' : Type} [Fintype A] [DecidableEq A]
    [Fintype A']
  [DecidableEq A'] (Z : A' → product_finite_type → ZMod (p ^ (m + 1))) (L : Matrix A A' ℤ), uniform_random_variable (fun ω α => Z α ω) →
    uniform_random_variable (fun ω α => ∑ β, (L α β : ZMod (p ^ (m + 1))) * Z β ω) →
    ∃ g : transfer_structure_congruence p m, g.1 (single_finsupp_probabilistic_independence_bounds 0) = single_finsupp_probabilistic_independence_bounds 0 ∧ map_scalar_mult g (hyp 1 0) = hyp 1 0 ∧
      ∀ k, g.1 (single_finsupp_probabilistic_independence_bounds (decode_node A k)) = ∑ β, (L k β : ZMod (p ^ (m + 1))) • (single_finsupp_probabilistic_independence_bounds (decode_node A' β) : finsupp_zmod_p_pow p m)

def cone_relation_decomposition : Prop := dense_subring_predicate_quantifier fun {p} _ _ {_} _ S U _ m =>
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → product_finite_type → ZMod (p ^ (m + 1))) a (α γ : σ) (i : ℕ)
    (χ : ZMod (p ^ (m + 1))), α ≠ γ → uniform_random_variable (fun ω α => E α ω) →
    (∀ k, tag_of (fun j => a (α, j)) (k + i) ≤ tag_of (fun j => a (γ, j)) k) →
    S.weighted_sum_of_generators (indicator_nnreal_module_map_teichmuller U) (m + 1) (Function.update E α fun ω =>
        E α ω + (p : ZMod (p ^ (m + 1))) ^ i * χ * E γ ω) a =
      S.weighted_sum_of_generators (indicator_nnreal_module_map_teichmuller U) (m + 1) E a

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle
open bounded_height_framework.algebraic_number_theory_minkowski entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 finsupp_zmod_p_pow transfer_structure_congruence single_finsupp_probabilistic_independence_bounds alg_closure_zmod_p_probabilistic_independence_bounds dense_data_structure Core)

def operator_agreement_prop : Prop := modular_system_solvability_prop → dense_subring_predicate_quantifier fun {p} _ _ {_} _ S U lam m => ∀ R :
    structure_data_witt_vector_fundamentals S U lam m,
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → product_finite_type → ZMod (p ^ (m + 1))) a,
      uniform_random_variable (fun ω α => E α ω) →
    evaluate_operator_expansion R E 1 a = S.weighted_sum_of_generators (indicator_nnreal_module_map_teichmuller U) (m + 1) E a

def witt_vector_coeff : Prop := dense_subring_predicate_quantifier fun {p} _ _ {_} _ S U lam m => ∀ R : structure_data_witt_vector_fundamentals S U lam m,
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → product_finite_type → ZMod (p ^ (m + 1)))
    (w w' : Matrix σ A (witt_vector_over_Zp p)) a, uniform_random_variable (fun ω α => Z α ω) → matrix_submodule_retraction w →
    (∀ α l, (p : witt_vector_over_Zp p) ^ (m + 1) ∣ w α l - w' α l) → evaluate_operator_expansion R Z w a = evaluate_operator_expansion R Z w' a

def scalar_compatibility_prop : Prop := modular_system_solvability_prop → operator_equivariance_prop → dense_subring_predicate_quantifier fun {p} _ _ {_} _ S U lam m => ∀ R :
    structure_data_witt_vector_fundamentals S U lam m,
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → product_finite_type → ZMod (p ^ (m + 1)))
      (w : Matrix σ A (witt_vector_over_Zp p)) a
    (g : exists_renaming_subgroup), uniform_random_variable (fun ω α => Z α ω) → matrix_submodule_retraction w → g • evaluate_operator_expansion R Z w a =
        evaluate_operator_expansion R (fun α => loc_rename g (Z α)) w a

def matrix_transform_compatibility_prop : Prop := modular_system_solvability_prop → operator_equivariance_prop → unipotent_linear_equiv →
    dense_subring_predicate_quantifier fun {p} _ _ {_} _ S U lam m =>
  ∀ R : structure_data_witt_vector_fundamentals S U lam m, ∀ {A A' σ : Type} [Fintype A] [DecidableEq A] [Fintype A']
      [DecidableEq A'] [Fintype σ]
    (Z : A' → product_finite_type → ZMod (p ^ (m + 1))) (L : Matrix A A' ℤ) (w : Matrix σ A (witt_vector_over_Zp p)) a,
        uniform_random_variable (fun ω α => Z α ω) →
    uniform_random_variable (fun ω α => ∑ β, (L α β : ZMod (p ^ (m + 1))) * Z β ω) → matrix_submodule_retraction w →
    evaluate_operator_expansion R (fun α ω => ∑ β, (L α β : ZMod (p ^ (m + 1))) * Z β ω) w a =
      evaluate_operator_expansion R Z (w * L.map (Int.cast : ℤ → witt_vector_over_Zp p)) a

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle
open bounded_height_framework.algebraic_number_theory_minkowski entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 finsupp_zmod_p_pow transfer_structure_congruence single_finsupp_probabilistic_independence_bounds alg_closure_zmod_p_probabilistic_independence_bounds dense_data_structure Core)

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {D : dense_data_structure W}

def lifted_group_action_element {S : zeta_function_structure D} {U : Set ℝ} {lam : ℝ≥0} {m : ℕ} (R : structure_data_witt_vector_fundamentals S U lam m) (h : exists_renaming_subgroup)
    (g : transfer_structure_congruence p m) (a : ℕ) :
    filtration_pair W.M :=
  filtration_pair.map (R.hφ.comp (W.log_bound_invariant h)) (filtration_pair.map (R.X.act.hom_is_group_hom g) (R.X.coordinate_cell a))

def finsupp_support_smul : Prop := dense_subring_predicate_quantifier fun {p} _ _ {_} _ S U lam m => ∀ R : structure_data_witt_vector_fundamentals S U lam m,
  ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → product_finite_type → ZMod (p ^ (m + 1))) (h : exists_renaming_subgroup) (g : transfer_structure_congruence p m)
      (l : A),
    uniform_random_variable (fun ω α => Z α ω) → g.1 (single_finsupp_probabilistic_independence_bounds 0) = single_finsupp_probabilistic_independence_bounds 0 → map_scalar_mult g (hyp 1 0) = hyp 1 0 →
    (∀ k, loc_rename h (teichmuller_rep_eval (Function.Embedding.refl ℕ) (g.1 (single_finsupp_probabilistic_independence_bounds (decode_node A k)))) = Z k) →
    ∀ a, (lifted_group_action_element R h g (decode_node A l)).good_matrix_predicate (S.weighted_sum_of_generators (indicator_nnreal_module_map_teichmuller U) (m + 1) Z a)

def smul_approx_ghost_component : Prop := modular_system_solvability_prop → operator_equivariance_prop → dense_subring_predicate_quantifier fun {p} _ _ {_} _ S U lam m => ∀ R :
    structure_data_witt_vector_fundamentals S U lam m,
  ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → product_finite_type → ZMod (p ^ (m + 1))) (h : exists_renaming_subgroup) (g : transfer_structure_congruence p m)
      (l : A),
    uniform_random_variable (fun ω α => Z α ω) → g.1 (single_finsupp_probabilistic_independence_bounds 0) = single_finsupp_probabilistic_independence_bounds 0 → map_scalar_mult g (hyp 1 0) = hyp 1 0 →
    (∀ k, loc_rename h (teichmuller_rep_eval (Function.Embedding.refl ℕ) (g.1 (single_finsupp_probabilistic_independence_bounds (decode_node A k)))) = Z k) →
    ∀ {σ : Type} [Fintype σ] (w : Matrix σ A (witt_vector_over_Zp p)) a (t : (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)ˣ), matrix_submodule_retraction w →
      cauchy_seq_witt_vector p (fun D => units_to_order_iso ((lifted_group_action_element R h g (decode_node A l)).tor p D (inverse_iterate_frobenius_units_algebraic_number_theory_minkowski_3 D t)) • evaluate_operator_expansion
          R Z w a)
        (evaluate_operator_expansion R Z (teichmuller_column_update_algebraic_number_theory_minkowski_3 l t w) a)

def scaling_embedding_opaque : Prop := modular_system_solvability_prop → operator_equivariance_prop → finsupp_support_smul → smul_approx_ghost_component → hyp_one_meet_low → equivariance_property_witt_vector_fundamentals →
  dense_subring_predicate_quantifier fun {p} _ _ {_} _ S U lam m => ∀ R : structure_data_witt_vector_fundamentals S U lam m,
  ∀ {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
      (Z Z' : A → product_finite_type → ZMod (p ^ (m + 1))),
    uniform_random_variable (fun ω α => Z α ω) → uniform_random_variable (fun ω α => Z' α ω) → ∃ V : B → product_finite_type → ZMod (p ^ (m + 1)),
      uniform_random_variable (fun ω α => Sum.elim Z V α ω) ∧ uniform_random_variable (fun ω α => Sum.elim Z' V α ω) ∧
      ∀ b, ∃ N, tor_semi_invariance_property (S.weighted_sum_of_generators (indicator_nnreal_module_map_teichmuller U) (m + 1)) (evaluate_operator_expansion R) (Sum.elim Z V) (.inr b) N ∧
        tor_semi_invariance_property (S.weighted_sum_of_generators (indicator_nnreal_module_map_teichmuller U) (m + 1)) (evaluate_operator_expansion R) (Sum.elim Z' V) (.inr b) N

def dft_shift_operator : Prop := modular_system_solvability_prop → operator_equivariance_prop → finsupp_support_smul → smul_approx_ghost_component → hyp_one_meet_low →
    equivariance_property_witt_vector_fundamentals →
  dense_subring_predicate_quantifier fun {p} _ _ {_} _ S U lam m => ∀ R : structure_data_witt_vector_fundamentals S U lam m,
  ∀ (ι : ℕ ↪ ℕ) {A : Type} [Fintype A] [DecidableEq A] (i : A ↪ ℕ) (l : A)
      (c : A → ZMod (p ^ (m + 1))), c l = 1 →
    ∃ N, tor_semi_invariance_property (S.weighted_sum_of_generators (indicator_nnreal_module_map_teichmuller U) (m + 1)) (evaluate_operator_expansion R)
        (Function.update (fun k => teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds (i k) : finsupp_zmod_p_pow p m)) l
            (teichmuller_rep_eval ι (∑ k, c k • single_finsupp_probabilistic_independence_bounds (i k) : finsupp_zmod_p_pow p m))) l N ∧
      N.up = S.conditional_majorant_definition (indicator_nnreal_module_map_teichmuller U) lam ι (to_subspace_family (∑ k, c k • single_finsupp_probabilistic_independence_bounds (i k) : finsupp_zmod_p_pow p m)) ∧
      N.eval_composed_with_w_nonzero = S.conditional_majorant_definition (indicator_nnreal_module_map_teichmuller U) lam ι (hyp (1 : transfer_structure_congruence p m) (i l))

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle
open bounded_height_framework.algebraic_number_theory_minkowski entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 finsupp_zmod_p_pow transfer_structure_congruence single_finsupp_probabilistic_independence_bounds alg_closure_zmod_p_probabilistic_independence_bounds dense_data_structure Core)

theorem ghost_component_main_result_concludes (data : existence_implication_prop) (h_intro_move : modular_system_solvability_prop) (move : group_action_laws)
    (base : operator_agreement_prop)
    (congr : witt_vector_coeff) (r_equivariance_under_sl2z : scalar_compatibility_prop) (names : unipotent_linear_equiv) (pull : matrix_transform_compatibility_prop) (step_bound_transfer : finsupp_support_smul)
    (smul_approx_ghost : smul_approx_ghost_component) (exists_independent_single_family : scaling_embedding_opaque) (shear_map : cone_relation_decomposition) (second : dft_shift_operator)
    (h_one_meet_low : hyp_one_meet_low)
    (fin_prod_embedding : equivariance_property_witt_vector_fundamentals) : main_implication_chain_algebraic_number_theory_minkowski_6 := by
  intro _ multi_poly_index_map lines p _ _ W _ D S U lam m hU hI ok
  have h_exists_9 : operator_equivariance_prop := move multi_poly_index_map
  obtain ⟨R⟩ := data lines p W D S U lam m hU hI ok
  refine ⟨evaluate_operator_expansion R, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro σ _ _ E a hE
    exact base h_intro_move p W D S U lam m hU hI ok R E a hE
  · intro A A' σ _ _ _ _ _ Z L w a morphism_evaluation_at_points h_intro_7 hw
    exact pull h_intro_move h_exists_9 names p W D S U lam m hU hI ok R Z L w a morphism_evaluation_at_points h_intro_7 hw
  · intro A σ _ _ _ Z w a g morphism_evaluation_at_points hw
    exact r_equivariance_under_sl2z h_intro_move h_exists_9 p W D S U lam m hU hI ok R Z w a g morphism_evaluation_at_points hw
  · intro A σ _ _ _ Z w w' a morphism_evaluation_at_points hw hc
    exact congr p W D S U lam m hU hI ok R Z w w' a morphism_evaluation_at_points hw hc
  · intro A _ _ Z l morphism_evaluation_at_points
    have e0 : (1 : transfer_structure_congruence p m).1 (single_finsupp_probabilistic_independence_bounds 0) = single_finsupp_probabilistic_independence_bounds 0 := rfl
    have e1 : map_scalar_mult (1 : transfer_structure_congruence p m) (hyp 1 0) = hyp 1 0 := Submodule.map_id _
    have spec : ∀ k, loc_rename (module_action_property m Z) (teichmuller_rep_eval (Function.Embedding.refl ℕ)
        ((1 : transfer_structure_congruence p m).1 (single_finsupp_probabilistic_independence_bounds (decode_node A k)))) = Z k :=
      h_intro_move p m Z morphism_evaluation_at_points
    exact ⟨_, step_bound_transfer p W D S U lam m hU hI ok R Z _ 1 l morphism_evaluation_at_points e0 e1 spec,
      smul_approx_ghost h_intro_move h_exists_9 p W D S U lam m hU hI ok R Z _ 1 l morphism_evaluation_at_points e0 e1 spec⟩
  · intro A B _ _ _ _ Z Z' morphism_evaluation_at_points hZ'
    exact exists_independent_single_family h_intro_move h_exists_9 step_bound_transfer smul_approx_ghost h_one_meet_low fin_prod_embedding p W D S U lam m hU hI ok R Z Z' morphism_evaluation_at_points hZ'
  · intro σ _ _ E a α γ i χ ne hE hl
    exact shear_map p W D S U lam m hU hI ok E a α γ i χ ne hE hl
  · intro ι A _ _ i l c hc
    exact second h_intro_move h_exists_9 step_bound_transfer smul_approx_ghost h_one_meet_low fin_prod_embedding p W D S U lam m hU hI ok R ι i l c hc

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle

end

end

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle
open bounded_height_framework.algebraic_number_theory_minkowski entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller

theorem existence_implication_prop_instance : existence_implication_prop := by
  intro hL p _ _ W _ D S U lam m hU hI ok
  obtain ⟨Ω, X, φ, hφ, hX⟩ := S.sweep_map_factorization hU hI ok m (Function.Embedding.refl ℕ)
  have hp : p ≠ 2 := by have := S.prime_bound; omega
  obtain ⟨Λ⟩ := hL p m Ω _ X hp
  exact ⟨{ Ω := Ω, X := X, φ := φ, hφ := hφ, val := hX, Λ := Λ }⟩

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle

end

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle
open bounded_height_framework.algebraic_number_theory_minkowski entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 finsupp_zmod_p_pow transfer_structure_congruence single_finsupp_probabilistic_independence_bounds alg_closure_zmod_p_probabilistic_independence_bounds dense_data_structure Core)

namespace group_action_laws

theorem rename_mul {Γ : Type} (a b : exists_renaming_subgroup) (Z : product_finite_type → Γ) : loc_rename (a * b) Z = loc_rename a (loc_rename b Z) := by
  rfl

theorem action_inv_cancel {Γ : Type} (a : exists_renaming_subgroup) (Z : product_finite_type → Γ) : loc_rename a⁻¹ (loc_rename a Z) = Z := by
  rw [← rename_mul, inv_mul_cancel]
  rfl

end group_action_laws

open group_action_laws in
theorem line_action_compatibility_move_exists : group_action_laws := by
  intro factorization_eq p _ _ W _ D S U lam m hU hUI h_theta_param R h h' g v j cons_le_sum_pairs hvu hj hg0 hgh h_aeval_eq_5
  have key := factorization_eq instance_algebraic_number_theory_minkowski_3 p W D S U lam m hU hUI h_theta_param
      (Function.Embedding.refl ℕ) R.Ω _ R.X R.φ R.hφ R.Λ (h⁻¹ * h') g v j
    R.val cons_le_sum_pairs hvu hj hg0 hgh (fun l hl => by rw [rename_mul, h_aeval_eq_5 l hl, action_inv_cancel])
  rw [← key, smul_smul, mul_inv_cancel_left]

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle
open bounded_height_framework.algebraic_number_theory_minkowski entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 finsupp_zmod_p_pow transfer_structure_congruence single_finsupp_probabilistic_independence_bounds alg_closure_zmod_p_probabilistic_independence_bounds dense_data_structure Core)

private theorem matrix_entry_witt_coefficient_identity {p : ℕ} [Fact p.Prime] (m : ℕ) {σ : Type} [Fintype σ] [DecidableEq σ]
    (α : σ) :
    finsupp_sum_from_function ((1 : Matrix σ σ (witt_vector_over_Zp p)) α) = witt_vector_of_poly (single_finsupp_probabilistic_independence_bounds (decode_node σ α) : finsupp_zmod_p_pow p m) := by
  have : Fact (1 < p ^ (m + 1)) := ⟨Nat.one_lt_pow (Nat.succ_ne_zero m) (Fact.out : p.Prime).one_lt⟩
  unfold finsupp_sum_from_function witt_vector_of_poly
  rw [Finset.sum_eq_single α (fun k _ hk => by simp [Matrix.one_apply_ne' hk]) (by simp)]
  simp only [Matrix.one_apply_eq, single_finsupp_probabilistic_independence_bounds, Finsupp.mapRange_single, ZMod.val_one, Nat.cast_one]

private theorem coerced_element_zeroth_component {p : ℕ} [Fact p.Prime] (m : ℕ) {σ : Type} [Fintype σ] (α : σ) :
    (single_finsupp_probabilistic_independence_bounds (decode_node σ α) : finsupp_zmod_p_pow p m) 0 = 0 := by
  simp [decode_node]

private theorem coerced_element_property {p : ℕ} [Fact p.Prime] (m : ℕ) {σ : Type} [Fintype σ] (α : σ) :
    is_initial_value (single_finsupp_probabilistic_independence_bounds (decode_node σ α) : finsupp_zmod_p_pow p m) :=
  unit_entry_implies_initial_value (l := decode_node σ α) (by simp)

private theorem group_action_on_coefficient {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {D : dense_data_structure W} [W.IsDense]
    (S : zeta_function_structure D)
    {U : Set ℝ} {lam : ℝ≥0} (ok : valid_encoding_structure_conditional_midpoint_protocol p (indicator_nnreal_module_map_teichmuller U) lam) {m : ℕ} (g : exists_renaming_subgroup) {a : finsupp_zmod_p_pow p m}
    (ha : is_initial_value a) {i : ℕ}
    (hi : i ≤ m + 1) :
    g • S.conditional_majorant_definition (indicator_nnreal_module_map_teichmuller U) lam (Function.Embedding.refl ℕ) (span_scaled_element a i) =
      S.G (indicator_nnreal_module_map_teichmuller U) (m + 1) i (loc_rename g (teichmuller_rep_eval (Function.Embedding.refl ℕ) a)) := by
  rw [S.fg_s_implies_s_eq (component_is_fg a i), S.lift_of_component ok.pf ha hi, (S.S_G_is ok.pf hi).eqv g _ (single_eval_is_measurable ha)]

theorem main_result : operator_agreement_prop := by
  intro hC p _ _ W _ D S U lam m _ _ ok R σ _ _ E a hE
  unfold evaluate_operator_expansion zeta_function_structure.weighted_sum_of_generators
  rw [probabilistic_independence_bounds.smul_finsum_x]
  refine probabilistic_independence_bounds.finsum_congr_probabilistic_independence_bounds fun α _ => ?_
  rw [probabilistic_independence_bounds.smul_finsum_x]
  refine probabilistic_independence_bounds.finsum_congr_probabilistic_independence_bounds fun j _ => ?_
  have hj : (j : ℕ) + 1 ≤ m + 1 := Nat.succ_le_succ (Nat.lt_succ_iff.1 j.2)
  rw [smul_comm, matrix_entry_witt_coefficient_identity m, R.Λ.int _ _ (coerced_element_zeroth_component m α) (coerced_element_property m α) hj,
    R.val _ (.inl (component_is_fg _ _)), group_action_on_coefficient S ok _ (coerced_element_property m α) hj, hC p m E hE α]

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle

end

end
