import Proofs.witt_vector_decomposition_2
import Proofs.approximation_distance_conv
import Proofs.witt_vector_equivariance

section

open Filter
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.main_theorems_and_valuation_conditions
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 finsupp_zmod_p_pow transfer_structure_congruence single_finsupp_probabilistic_independence_bounds)

namespace eigenvalue_fixed_points

variable {p m : ℕ}

theorem fixed_point_of_basis_vector_under_section {s : transfer_structure_congruence p m} {i a : ℕ} (hs : permutation_action_condition s i) (ha0 : a ≠ 0) (hai : a ≠ i) : s.1 (single_finsupp_probabilistic_independence_bounds a) =
    single_finsupp_probabilistic_independence_bounds a := by
  rw [hs, Equiv.swap_apply_of_ne_of_ne ha0 hai]

variable [Fact p.Prime]

theorem shift_maps_unit_vector {s : transfer_structure_congruence p m} {i a : ℕ} (hs : permutation_action_condition s i) (ha0 : a ≠ 0) (hai : a ≠ i) :
    map_scalar_mult s (hyp 1 a) = hyp 1 a := by
  have hsa : Equiv.swap 0 i a = a := Equiv.swap_apply_of_ne_of_ne ha0 hai
  have ne : ∀ l, l ≠ a → Equiv.swap 0 i l ≠ a := fun l hl h =>
    hl ((Equiv.swap 0 i).injective (h.trans hsa.symm))
  rw [map_of_hyp_submodule, mul_one, hyp, hyp]
  congr 1
  ext v
  constructor
  · rintro ⟨l, hl, rfl⟩
    exact ⟨Equiv.swap 0 i l, ne l hl, (hs l).symm⟩
  · rintro ⟨l, hl, rfl⟩
    refine ⟨Equiv.swap 0 i l, ne l hl, ?_⟩
    change s.1 (single_finsupp_probabilistic_independence_bounds _) = single_finsupp_probabilistic_independence_bounds l
    rw [hs, Equiv.swap_apply_self]

variable {Ω : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)} {κ : ℝ}

theorem fixed_point_of_basis_vector_under_morphism (X : equivariant_zeta_structure m Ω κ) {s : transfer_structure_congruence p m} {i a : ℕ} (hs : permutation_action_condition s i) (ha0 : a ≠ 0)
    (hai : a ≠ i) :
    X.busemann_linf_action s (X.coordinate_cell a) = X.coordinate_cell a := by
  refine filtration_pair.ext ?_ ?_
  · change X.act.to_module_map s (X.coordinate_cell a).up = (X.coordinate_cell a).up
    rw [X.coordinate_cell_up_is_zeta, X.r_equivariance_under_sl2z s _ (.inl (Submodule.fg_span_singleton _)), to_subspace_family, map_preserves_span_module_map_teichmuller,
        Set.image_singleton,
      fixed_point_of_basis_vector_under_section hs ha0 hai]
  · change X.act.to_module_map s (X.coordinate_cell a).eval_composed_with_w_nonzero = (X.coordinate_cell a).eval_composed_with_w_nonzero
    rw [X.single_index_downward_eq_zeta, X.r_equivariance_under_sl2z s _ (.inr (co_ideal_hyperplane_decomposition.hyperplane_eventually_in_submodule a)), shift_maps_unit_vector hs ha0 hai]

end eigenvalue_fixed_points

open eigenvalue_fixed_points in
theorem alias_eigenvalue_fixed_point : eigenvalue_fixed_points := by
  intro h_intro_6 p _ m Ω κ X s i a t y y' hs ha0 hai hy hT
  have comm : ∀ D, X.a s • units_to_order_iso ((X.coordinate_cell a).tor p D (inverse_iterate_frobenius_units_algebraic_number_theory_minkowski_3 D t)) • y =
      units_to_order_iso ((X.coordinate_cell a).tor p D (inverse_iterate_frobenius_units_algebraic_number_theory_minkowski_3 D t)) • y := fun D => by
    rw [smul_smul, X.tor_action_commute, fixed_point_of_basis_vector_under_morphism X hs ha0 hai, mul_smul, hy]
  have hT' : cauchy_seq_witt_vector p (fun D => units_to_order_iso ((X.coordinate_cell a).tor p D (inverse_iterate_frobenius_units_algebraic_number_theory_minkowski_3 D t)) • y) (X.a s • y') := by
    obtain ⟨c, hc⟩ := hT
    refine ⟨c, hc.mono fun D hD => ?_⟩
    have h := hD.smul (X.a s)
    rwa [comm D] at h
  exact ((h_intro_6 p Ω _).2.1 _ _ hT hT').symm

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.main_theorems_and_valuation_conditions

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.main_theorems_and_valuation_conditions
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 finsupp_zmod_p_pow transfer_structure_congruence single_finsupp_probabilistic_independence_bounds alg_closure_zmod_p_probabilistic_independence_bounds dense_data_structure Core)

def line_point_additivity_condition : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (κ : ℝ)
    (X : equivariant_zeta_structure m Ω κ) (Λ : line_structure X) (s : transfer_structure_congruence p m) (i : ℕ)
  (v : witt_vector_finsupp p) (j : ℕ), permutation_action_condition s i → v 0 = 0 → v i = 0 → v.witt_vector_is_unit_coeff → j ≤ m + 1 →
  X.Over {N | condition_at_index 1 i N} (Λ.line v j) ∧
    (Λ.line v j ⊞₂ X.ζ (span_scaled_element (single_finsupp_probabilistic_independence_bounds i) (m + 1 - j))) ⊞₂ X.ζ (to_subspace_family (single_finsupp_probabilistic_independence_bounds i)) =
      X.a s • Λ.pt ((p : witt_vector_over_Zp p) ^ (m + 1 - j) • v) ⊞₂ X.ζ (to_subspace_family (single_finsupp_probabilistic_independence_bounds i))

def exists_straight_line : Prop := ∀ (p : ℕ) [Fact p.Prime] (m i : ℕ), ∃ s : transfer_structure_congruence p m, permutation_action_condition s i

def ghost_map_reduce_witt_coefficients : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (g : transfer_structure_congruence p m) (v : witt_vector_finsupp p) (i : ℕ),
    v 0 = 0 →
  g.1 (single_finsupp_probabilistic_independence_bounds 0) = single_finsupp_probabilistic_independence_bounds 0 → map_scalar_mult g (hyp 1 0) = hyp 1 0 → v.witt_vector_is_unit_coeff →
  (apply_g_to_sum g v) 0 = 0 ∧ (apply_g_to_sum g v).witt_vector_is_unit_coeff ∧
      ((∀ l, v l ≠ 0 → g.1 (single_finsupp_probabilistic_independence_bounds l) i = 0) → (apply_g_to_sum g v) i = 0) ∧
    ∀ c : witt_vector_over_Zp p, apply_g_to_sum g (c • v) = c • apply_g_to_sum g v

def renaming_independence : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : alg_closure_zmod_p_probabilistic_independence_bounds p) (m : ℕ) (ι : ℕ ↪ ℕ)
    (h : exists_renaming_subgroup) (L : Finset ℕ),
  ∃ i ∉ L, loc_rename h (teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds i : finsupp_zmod_p_pow p m)) = teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds i) ∧ ∀ x : W.M.F,
      probabilistic_independence_bounds.renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 {combined_selection p m ι i} x → h • x = x

def conditional_majorant_identities : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : alg_closure_zmod_p_probabilistic_independence_bounds p) [W.IsDense]
    (D : dense_data_structure W) (S : zeta_function_structure D) (U : Set ℝ) (lam : ℝ≥0)
  (m : ℕ), IsOpen U → U ⊆ support_interval p → valid_encoding_structure_conditional_midpoint_protocol p (indicator_nnreal_module_map_teichmuller U) lam →
  ∀ (ι : ℕ ↪ ℕ) (i k : ℕ), k ≤ m + 1 →
    probabilistic_independence_bounds.renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 {combined_selection p m ι i} (S.conditional_majorant_definition (indicator_nnreal_module_map_teichmuller U) lam ι (span_scaled_element (single_finsupp_probabilistic_independence_bounds i : finsupp_zmod_p_pow p m) k)) ∧
      probabilistic_independence_bounds.renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 {combined_selection p m ι i} (S.conditional_majorant_definition (indicator_nnreal_module_map_teichmuller U) lam ι (to_subspace_family (single_finsupp_probabilistic_independence_bounds i : finsupp_zmod_p_pow p m)))

def action_compatibility_with_embedding : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : alg_closure_zmod_p_probabilistic_independence_bounds p) [W.IsDense]
    (D : dense_data_structure W) (S : zeta_function_structure D) (U : Set ℝ) (lam : ℝ≥0)
  (m : ℕ), IsOpen U → U ⊆ support_interval p → valid_encoding_structure_conditional_midpoint_protocol p (indicator_nnreal_module_map_teichmuller U) lam →
  ∀ (ι : ℕ ↪ ℕ) (h : exists_renaming_subgroup) (a a' : finsupp_zmod_p_pow p m) (j : ℕ), is_initial_value a → is_initial_value a' → j ≤ m + 1 → loc_rename h (teichmuller_rep_eval ι a) =
      teichmuller_rep_eval ι a' →
    h • S.conditional_majorant_definition (indicator_nnreal_module_map_teichmuller U) lam ι (span_scaled_element a j) = S.conditional_majorant_definition (indicator_nnreal_module_map_teichmuller U) lam ι (span_scaled_element a' j)

def vector_decomposition_existence : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (w : witt_vector_finsupp p),
  ∃ u : List (finsupp_zmod_p_pow p m × algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p), (∀ l ∈ u, ∃ k, w k ≠ 0 ∧ ∃ c : ℕ, l.1 =
      (p : ZMod (p ^ (m + 1))) ^ c • single_finsupp_probabilistic_independence_bounds k) ∧
    (witt_vector_word_sum u).sub_module_monotone_structure (m + 1) w

def finsupp_single_eq_smul_basis : Prop := witt_vector_teichmuller_approximation → vector_decomposition_existence

def teichmuller_cocycle_properties : Prop := hyp_one_meet_low → action_compatibility_with_embedding → ∀ (p : ℕ) [Fact p.Prime] [NeZero p]
    (W : alg_closure_zmod_p_probabilistic_independence_bounds p) [W.IsDense] (D : dense_data_structure W) (S : zeta_function_structure D) (U : Set ℝ) (lam : ℝ≥0)
  (m : ℕ), IsOpen U → U ⊆ support_interval p → valid_encoding_structure_conditional_midpoint_protocol p (indicator_nnreal_module_map_teichmuller U) lam →
  ∀ (ι : ℕ ↪ ℕ) (Ω : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (κ : ℝ) (X : equivariant_zeta_structure m Ω κ)
  (φ : Ω.tomatroid_structure_entropy_decomposition_determinant_2.Hom W.M.tomatroid_structure_entropy_decomposition_determinant_2) (hφ : finite_strict_complete_distance.preserves_length φ),
      (∀ N, fg_or_eventually N → map_field_element hφ (X.ζ N) = S.conditional_majorant_definition (indicator_nnreal_module_map_teichmuller U) lam ι N) →
  ∀ (h : exists_renaming_subgroup) (g s : transfer_structure_congruence p m) (i E : ℕ) (u : List (finsupp_zmod_p_pow p m × algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)), permutation_action_condition s i → i ≠ 0 →
    (∀ l ∈ u, l.1 0 = 0 ∧ l.1 i = 0 ∧ g.1 l.1 0 = 0 ∧ g.1 l.1 i = 0 ∧ loc_rename h (teichmuller_rep_eval ι l.1) =
        teichmuller_rep_eval ι (g.1 l.1)) →
    loc_rename h (teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds i : finsupp_zmod_p_pow p m)) = teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds i) →
               (∀ x : W.M.F, probabilistic_independence_bounds.renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 {combined_selection p m ι i} x → h • x = x) →
    h • map_field_element hφ (X.a s • X.power_2 E u) = map_field_element hφ (X.a s • X.power_2 E (u.map fun l => (g.1 l.1, l.2)))

def scalar_invariance_construction : Prop :=
  p_adic_separation_and_convergence → vector_decomposition_existence → teichmuller_cocycle_properties → hyp_one_meet_low → action_compatibility_with_embedding → ∀ (p : ℕ) [Fact p.Prime]
      [NeZero p] (W : alg_closure_zmod_p_probabilistic_independence_bounds p) [W.IsDense] (D : dense_data_structure W) (S : zeta_function_structure D) (U : Set ℝ) (lam : ℝ≥0)
  (m : ℕ), IsOpen U → U ⊆ support_interval p → valid_encoding_structure_conditional_midpoint_protocol p (indicator_nnreal_module_map_teichmuller U) lam →
  ∀ (ι : ℕ ↪ ℕ) (Ω : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (κ : ℝ) (X : equivariant_zeta_structure m Ω κ)
  (φ : Ω.tomatroid_structure_entropy_decomposition_determinant_2.Hom W.M.tomatroid_structure_entropy_decomposition_determinant_2) (hφ : finite_strict_complete_distance.preserves_length φ),
      (∀ N, fg_or_eventually N → map_field_element hφ (X.ζ N) = S.conditional_majorant_definition (indicator_nnreal_module_map_teichmuller U) lam ι N) →
  ∀ (O : witt_vector_limit_structure X) (h : exists_renaming_subgroup) (g s : transfer_structure_congruence p m) (i : ℕ) (w : witt_vector_finsupp p), permutation_action_condition s i → i ≠ 0 → w 0 =
      0 → w i = 0 →
    g.1 (single_finsupp_probabilistic_independence_bounds 0) = single_finsupp_probabilistic_independence_bounds 0 → map_scalar_mult g (hyp 1 0) = hyp 1 0 →
    (∀ l, w l ≠ 0 → g.1 (single_finsupp_probabilistic_independence_bounds l) i = 0 ∧ loc_rename h (teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds l : finsupp_zmod_p_pow p m)) = teichmuller_rep_eval ι (g.1 (single_finsupp_probabilistic_independence_bounds l))) →
    loc_rename h (teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds i : finsupp_zmod_p_pow p m)) = teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds i) →
               (∀ x : W.M.F, probabilistic_independence_bounds.renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 {combined_selection p m ι i} x → h • x = x) →
    h • map_field_element hφ (X.a s • O.pt w) = map_field_element hφ (X.a s • O.pt (apply_g_to_sum g w))

def local_relation_equivalence : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : alg_closure_zmod_p_probabilistic_independence_bounds p) [W.IsDense]
    (D : dense_data_structure W) (S : zeta_function_structure D) (U : Set ℝ) (lam : ℝ≥0)
  (m : ℕ), IsOpen U → U ⊆ support_interval p → valid_encoding_structure_conditional_midpoint_protocol p (indicator_nnreal_module_map_teichmuller U) lam →
  ∀ (ι : ℕ ↪ ℕ) (Ω : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (κ : ℝ) (X : equivariant_zeta_structure m Ω κ)
  (φ : Ω.tomatroid_structure_entropy_decomposition_determinant_2.Hom W.M.tomatroid_structure_entropy_decomposition_determinant_2) (hφ : finite_strict_complete_distance.preserves_length φ),
      (∀ N, fg_or_eventually N → map_field_element hφ (X.ζ N) = S.conditional_majorant_definition (indicator_nnreal_module_map_teichmuller U) lam ι N) →
  ∀ (i : ℕ) (y : Ω.F) (n : filtration_pair W.M), X.Over {N | condition_at_index 1 i N} y →
      probabilistic_independence_bounds.renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 {combined_selection p m ι i} n.up →
    probabilistic_independence_bounds.renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 {combined_selection p m ι i} n.eval_composed_with_w_nonzero → n.good_matrix_predicate (map_field_element hφ y)

def additive_and_stabilizing_action : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : alg_closure_zmod_p_probabilistic_independence_bounds p) (h : exists_renaming_subgroup),
  (∀ x y : W.M.F, h • (x ⊞₂ y) = h • x ⊞₂ h • y) ∧
    ∀ (n : filtration_pair W.M) (x : W.M.F), h • n.up = n.up → h • n.eval_composed_with_w_nonzero = n.eval_composed_with_w_nonzero → n.good_matrix_predicate x → n.good_matrix_predicate (h • x)

def equality_from_valuation_closeness : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : alg_closure_zmod_p_probabilistic_independence_bounds p) [W.IsDense]
    (D : dense_data_structure W) (S : zeta_function_structure D) (U : Set ℝ) (lam : ℝ≥0)
  (m : ℕ), IsOpen U → U ⊆ support_interval p → valid_encoding_structure_conditional_midpoint_protocol p (indicator_nnreal_module_map_teichmuller U) lam →
  ∀ (ι : ℕ ↪ ℕ) (i k : ℕ) (x y : W.M.F), k ≤ m + 1 →
    (∀ n : filtration_pair W.M, probabilistic_independence_bounds.renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 {combined_selection p m ι i} n.up → probabilistic_independence_bounds.renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 {combined_selection p m ι i} n.eval_composed_with_w_nonzero →
      n.good_matrix_predicate x ∧ n.good_matrix_predicate y) →
    (x ⊞₂ S.conditional_majorant_definition (indicator_nnreal_module_map_teichmuller U) lam ι (span_scaled_element (single_finsupp_probabilistic_independence_bounds i : finsupp_zmod_p_pow p m) k)) ⊞₂ S.conditional_majorant_definition (indicator_nnreal_module_map_teichmuller U) lam ι (to_subspace_family (single_finsupp_probabilistic_independence_bounds i : finsupp_zmod_p_pow p m)) =
      (y ⊞₂ S.conditional_majorant_definition (indicator_nnreal_module_map_teichmuller U) lam ι (span_scaled_element (single_finsupp_probabilistic_independence_bounds i : finsupp_zmod_p_pow p m) k)) ⊞₂ S.conditional_majorant_definition (indicator_nnreal_module_map_teichmuller U) lam ι
          (to_subspace_family (single_finsupp_probabilistic_independence_bounds i : finsupp_zmod_p_pow p m)) → x = y

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.main_theorems_and_valuation_conditions

end

end

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.main_theorems_and_valuation_conditions
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 finsupp_zmod_p_pow transfer_structure_congruence single_finsupp_probabilistic_independence_bounds alg_closure_zmod_p_probabilistic_independence_bounds dense_data_structure Core)

private theorem scalar_mult_preserves_zero {p : ℕ} [Fact p.Prime] {v : witt_vector_finsupp p} {l : ℕ} (c : witt_vector_over_Zp p)
    (h : v l = 0) :
    (c • v) l = 0 := by
  rw [Finsupp.smul_apply, h, _root_.smul_zero]

private theorem nonzero_scalar_mult_implies_nonzero {p : ℕ} [Fact p.Prime] {v : witt_vector_finsupp p} {l : ℕ} {c : witt_vector_over_Zp p}
    (h : (c • v) l ≠ 0) :
    v l ≠ 0 := fun e => h (scalar_mult_preserves_zero c e)

theorem main_existence_under_fourteen_hypotheses (tail_span : line_point_additivity_condition) (h_index_swap_equiv : exists_straight_line) (h_witt_coefficients : ghost_map_reduce_witt_coefficients) (fname : renaming_independence)
    (h_majorant : conditional_majorant_identities) (h_equivariant_shift : action_compatibility_with_embedding) (feasible_set_def : vector_decomposition_existence) (h_teichmuller_cocycle : teichmuller_cocycle_properties)
    (scalar_invariance : scalar_invariance_construction)
    (hz : hyp_one_meet_low) (h_local_relation_equiv : local_relation_equivalence) (h_additive_stabilizing : additive_and_stabilizing_action) (h_val_eq_from_close : equality_from_valuation_closeness) :
        line_equivariance_under_homomorphism_algebraic_number_theory_minkowski_3 := by
  intro lim p _ _ W _ D S U lam m hU hI ok ι Ω κ X φ hφ Λ h g v j link h0 hu hj hg0 hgh alg_hom_result
  obtain ⟨i, ik_le_jk_plus_lk, h_homogeneous, hfix⟩ := fname p W m ι h
    (insert 0 (v.support ∪ v.support.biUnion fun l => (g.1 (single_finsupp_probabilistic_independence_bounds l)).support))
  have kernel_preservation_bounded_height_polynomials_and_eigenform_exi : i ≠ 0 := fun e => ik_le_jk_plus_lk (e ▸ Finset.mem_insert_self _ _)
  have tendsto_v : v i = 0 := by
    by_contra kernel_nonzero
    exact ik_le_jk_plus_lk (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finsupp.mem_support_iff.2 kernel_nonzero)))
  have hgi : ∀ l, v l ≠ 0 → g.1 (single_finsupp_probabilistic_independence_bounds l) i = 0 := fun l hl => by
    by_contra kernel_nonzero
    exact ik_le_jk_plus_lk (Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_biUnion.2 ⟨l, Finsupp.mem_support_iff.2 hl, Finsupp.mem_support_iff.2 kernel_nonzero⟩)))
  obtain ⟨s, hs⟩ := h_index_swap_equiv p m i
  obtain ⟨k_nonneg_2, hu', hi', aeval_scaling_homogeneous_norm_and_integral_dependence⟩ := h_witt_coefficients p m g v i h0 hg0 hgh hu
  obtain ⟨normalized_valuation_ratio_core_diophantine_approximation, e1⟩ := tail_span p m Ω κ X Λ s i v j hs h0 tendsto_v hu hj
  obtain ⟨over_k_op, e2⟩ := tail_span p m Ω κ X Λ s i (apply_g_to_sum g v) j hs k_nonneg_2 (hi' hgi) hu' hj
  have orbit_action := scalar_invariance lim feasible_set_def h_teichmuller_cocycle hz h_equivariant_shift p W D S U lam m hU hI ok ι Ω κ X φ hφ link
      Λ.towitt_vector_limit_structure h g s i
    ((p : witt_vector_over_Zp p) ^ (m + 1 - j) • v) hs kernel_preservation_bounded_height_polynomials_and_eigenform_exi (scalar_mult_preserves_zero _ h0) (scalar_mult_preserves_zero _ tendsto_v) hg0 hgh
    (fun l hl => ⟨hgi l (nonzero_scalar_mult_implies_nonzero hl), alg_hom_result l (nonzero_scalar_mult_implies_nonzero hl)⟩) h_homogeneous hfix
  rw [aeval_scaling_homogeneous_norm_and_integral_dependence] at orbit_action
  have h_fg : fg_or_eventually (span_scaled_element (single_finsupp_probabilistic_independence_bounds i : finsupp_zmod_p_pow p m) (m + 1 - j)) := .inl (component_is_fg _ _)
  have h_fg_span_singleton : fg_or_eventually (to_subspace_family (single_finsupp_probabilistic_independence_bounds i : finsupp_zmod_p_pow p m)) := .inl (Submodule.fg_span_singleton _)
  have on := h_majorant p W D S U lam m hU hI ok ι i (m + 1 - j) (Nat.sub_le _ _)
  replace e1 := congrArg (map_field_element hφ) e1
  replace e2 := congrArg (map_field_element hφ) e2
  simp only [map_field_element, finite_strict_complete_distance.isometry_preserves_addition_matroid_filtration_valuation] at e1 e2
  rw [← map_field_element, ← map_field_element, ← map_field_element, ← map_field_element, link _ h_fg, link _ h_fg_span_singleton] at e1 e2
  replace e1 := congrArg (h • ·) e1
  simp only [(h_additive_stabilizing p W h).1, hfix _ on.1, hfix _ on.2] at e1
  rw [orbit_action] at e1
  refine h_val_eq_from_close p W D S U lam m hU hI ok ι i (m + 1 - j) _ _ (Nat.sub_le _ _)
      (fun n bound_monotone_exponent hdn => ⟨?_, ?_⟩)
    (e1.trans e2.symm)
  · exact (h_additive_stabilizing p W h).2 n _ (hfix _ bound_monotone_exponent) (hfix _ hdn)
      (h_local_relation_equiv p W D S U lam m hU hI ok ι Ω κ X φ hφ link i _ n normalized_valuation_ratio_core_diophantine_approximation bound_monotone_exponent hdn)
  · exact h_local_relation_equiv p W D S U lam m hU hI ok ι Ω κ X φ hφ link i _ n over_k_op bound_monotone_exponent hdn

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.main_theorems_and_valuation_conditions

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.main_theorems_and_valuation_conditions
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 finsupp_zmod_p_pow transfer_structure_congruence single_finsupp_probabilistic_independence_bounds)

namespace line_point_additivity_condition

variable {p : ℕ} {m : ℕ} {s : transfer_structure_congruence p m} {i : ℕ}

theorem equiv_swap_coefficient_identity (hs : permutation_action_condition s i) (l : ℕ) : probabilistic_independence_bounds.step_update s l =
    probabilistic_independence_bounds.step_update 1 (Equiv.swap 0 i l) := by
  simp only [probabilistic_independence_bounds.step_update, hs l]
  rfl

theorem action_on_generator (hs : permutation_action_condition s i) : s.1 (single_finsupp_probabilistic_independence_bounds 0) = single_finsupp_probabilistic_independence_bounds i := by
  rw [hs 0, Equiv.swap_apply_left]

theorem hyp_level_identity (hs : permutation_action_condition s i) : hyp s 0 = hyp 1 i := by
  unfold hyp
  congr 1
  ext x
  constructor
  · rintro ⟨l, hl, rfl⟩
    refine ⟨Equiv.swap 0 i l, fun h => hl ?_, (equiv_swap_coefficient_identity hs l).symm⟩
    rw [Set.mem_singleton_iff] at h ⊢
    exact (Equiv.swap 0 i).injective (h.trans (Equiv.swap_apply_left 0 i).symm)
  · rintro ⟨l, hl, rfl⟩
    refine ⟨Equiv.swap 0 i l, fun h => hl ?_, ?_⟩
    · rw [Set.mem_singleton_iff] at h ⊢
      exact (Equiv.swap 0 i).injective (h.trans (Equiv.swap_apply_right 0 i).symm)
    · rw [equiv_swap_coefficient_identity hs, Equiv.swap_apply_self]

theorem coefficient_transfer_across_index [Fact p.Prime] (hs : permutation_action_condition s i) {N : cost_structure p m} (h : condition_at_index 1 0 N) :
    condition_at_index 1 i (map_scalar_mult s N) := by
  have indicator_weighted_sum_circuit_complexity_encoding := h.map_scalar_mult s
  rw [mul_one] at indicator_weighted_sum_circuit_complexity_encoding
  unfold condition_at_index at indicator_weighted_sum_circuit_complexity_encoding ⊢
  rw [hyp_level_identity hs, equiv_swap_coefficient_identity hs, Equiv.swap_apply_left] at indicator_weighted_sum_circuit_complexity_encoding
  exact indicator_weighted_sum_circuit_complexity_encoding

variable [Fact p.Prime] {Ω : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)} {κ : ℝ} {X : equivariant_zeta_structure m Ω κ}

theorem equivariant_map_commutes_with_action (g : transfer_structure_congruence p m) {M : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)} {Φ : Ω.tomatroid_structure_entropy_decomposition_determinant_2.Hom M.tomatroid_structure_entropy_decomposition_determinant_2} (h : finite_strict_complete_distance.preserves_length Φ)
    (x : Ω.F) :
    map_field_element h (X.a g • x) = map_field_element ((X.act.hom_is_group_hom g).comp h) x :=
  step_function_structure_entropy_decomposition_determinant.ext (funext fun _ => rfl)

theorem over_level_action (hs : permutation_action_condition s i) {y : Ω.F} (hy : X.Over {N | condition_at_index 1 0 N} y) :
    X.Over {N | condition_at_index 1 i N} (X.a s • y) := fun M Φ h n hn => by
  rw [equivariant_map_commutes_with_action]
  refine hy M _ _ n fun N hN => ?_
  rw [← equivariant_map_commutes_with_action, X.action_on_zeta_equiv s (condition_at_index.implies_module_map_teichmuller_3 hN)]
  exact hn _ (coefficient_transfer_across_index hs hN)

end line_point_additivity_condition

open line_point_additivity_condition in
theorem line_point_additivity_holds : line_point_additivity_condition := by
  intro p _ m Ω κ X Λ s i v j hs cons_le_sum_pairs tendsto_v boolean_component_weight hj
  have fix : X.a s • Λ.line v j = Λ.line v j := Λ.swap s i v j cons_le_sum_pairs tendsto_v boolean_component_weight hj hs
  refine ⟨fix ▸ over_level_action hs (Λ.line_condition v j cons_le_sum_pairs boolean_component_weight hj), ?_⟩
  have law := congrArg (X.a s • ·) (Λ.val_add_lattice v j cons_le_sum_pairs boolean_component_weight hj)
  simp only [val_preserving_equiv_subgroup.smul_sup_2] at law
  rwa [fix, X.action_on_zeta_equiv s (.inl (component_is_fg (single_finsupp_probabilistic_independence_bounds 0) (m + 1 - j))),
    X.action_on_zeta_equiv s (.inl (Submodule.fg_span_singleton (single_finsupp_probabilistic_independence_bounds 0 : finsupp_zmod_p_pow p m))), map_commutes_with_generator, map_preserves_span_module_map_teichmuller,
        Set.image_singleton,
    action_on_generator hs] at law

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.main_theorems_and_valuation_conditions

end

end

section

open Filter
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.main_theorems_and_valuation_conditions
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds

namespace exists_straight_line

def swap_index_linear_equiv (p m i : ℕ) : finsupp_zmod_p_pow p m ≃ₗ[ZMod (p ^ (m + 1))] finsupp_zmod_p_pow p m :=
  Finsupp.domLCongr (Equiv.swap 0 i)

theorem swap_equiv_on_basis (p m i l : ℕ) : swap_index_linear_equiv p m i (single_finsupp_probabilistic_independence_bounds l) = single_finsupp_probabilistic_independence_bounds (Equiv.swap 0 i l) := by
  simp [swap_index_linear_equiv, single_finsupp_probabilistic_independence_bounds]

theorem swap_equiv_in_group (p m i : ℕ) : swap_index_linear_equiv p m i ∈ transfer_structure_congruence p m := by
  show ∀ᶠ n in atTop, swap_index_linear_equiv p m i (Finsupp.single n 1) = Finsupp.single n 1
  filter_upwards [eventually_gt_atTop (max 0 i)] with n hn
  have h0 : n ≠ 0 := by omega
  have hi : n ≠ i := by omega
  have := swap_equiv_on_basis p m i n
  simpa [single_finsupp_probabilistic_independence_bounds, Equiv.swap_apply_of_ne_of_ne h0 hi] using this

end exists_straight_line

open exists_straight_line in
theorem opaque_exists_straight_line : exists_straight_line := fun p _ m i =>
  ⟨⟨swap_index_linear_equiv p m i, swap_equiv_in_group p m i⟩, fun l => swap_equiv_on_basis p m i l⟩

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.main_theorems_and_valuation_conditions

end

end

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.main_theorems_and_valuation_conditions
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller entropy_decomposition_determinant.probabilistic_independence_bounds

namespace renaming_independence

theorem exists_periodic_extremal_path (p m : ℕ) (ι : ℕ ↪ ℕ) (L : Finset ℕ) (I : Finset pair_index_type_entropy_decomposition_determinant) :
    ∃ i ∉ L, combined_selection p m ι i ∉ I := by
  have fin : ((L : Set ℕ) ∪ (fun l => combined_selection p m ι l) ⁻¹' (I : Set pair_index_type_entropy_decomposition_determinant)).Finite :=
    L.finite_toSet.union (I.finite_toSet.preimage fun a _ b _ e =>
        ι.injective (index_pairing_independence.injective_matrix_row_operations_rref.1 e))
  obtain ⟨i, hi⟩ := fin.infinite_compl.nonempty
  simp only [Set.mem_compl_iff, Set.mem_union, Finset.mem_coe, Set.mem_preimage, not_or] at hi
  exact ⟨i, hi.1, hi.2⟩

theorem renaming_fixes_independent_function {Γ : Type} {h : equiv_relabeling_as_monodromy_matrix} {I J : Finset pair_index_type_entropy_decomposition_determinant} (hI : Renaming h.1 I)
    (hd : Disjoint J I)
    {Z : product_finite_type → Γ} (morphism_evaluation_at_points : DependsOn Z (J : Set pair_index_type_entropy_decomposition_determinant)) : loc_rename h Z = Z := by
  have symm := (kernel_distance_bounds.renaming_iff_characterization.1 (renaming_permutation_actions.renaming_symm_is_renaming hI)).1
  refine funext fun ω => morphism_evaluation_at_points fun n hn => symm ω n ?_
  exact Finset.disjoint_left.1 hd hn

end renaming_independence

open renaming_independence in
theorem eigenvalue_existence_for_embedding_holds : renaming_independence := by
  intro p _ _ W m ι h L
  obtain ⟨I, hI⟩ := h.2
  obtain ⟨i, ik_le_jk_plus_lk, h_upper_bound_7⟩ := exists_periodic_extremal_path p m ι L I
  have hd : Disjoint {combined_selection p m ι i} I := Finset.disjoint_singleton_left.2 h_upper_bound_7
  refine ⟨i, ik_le_jk_plus_lk, renaming_fixes_independent_function hI hd (depends_on_special_element (Finset.mem_singleton_self _)),
      fun x hx => ?_⟩
  exact hx h I hI hd

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.main_theorems_and_valuation_conditions

end

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.main_theorems_and_valuation_conditions
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 finsupp_zmod_p_pow transfer_structure_congruence single_finsupp_probabilistic_independence_bounds alg_closure_zmod_p_probabilistic_independence_bounds dense_data_structure Core)

private theorem smul_coefficient_formula {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W}
    (S : zeta_function_structure D)
    {U : Set ℝ} {lam : ℝ≥0} {m : ℕ} (ok : valid_encoding_structure_conditional_midpoint_protocol p (indicator_nnreal_module_map_teichmuller U) lam) (ι : ℕ ↪ ℕ) (h : exists_renaming_subgroup) {a : finsupp_zmod_p_pow p m}
    (ha : is_initial_value a)
    {j : ℕ} (hj : j ≤ m + 1) :
    h • S.conditional_majorant_definition (indicator_nnreal_module_map_teichmuller U) lam ι (span_scaled_element a j) = S.G (indicator_nnreal_module_map_teichmuller U) (m + 1) j (loc_rename h (teichmuller_rep_eval ι a)) := by
  rw [S.fg_s_implies_s_eq (component_is_fg a j), S.lift_of_component ok.pf ha hj, (S.S_G_is ok.pf hj).eqv h _ (single_eval_is_measurable ha)]

theorem trivial_consequence : action_compatibility_with_embedding := by
  intro p _ _ W _ D S U lam m _ _ ok ι h a a' j ha ha' hj boolean_component_weight
  rw [smul_coefficient_formula S ok ι h ha hj, boolean_component_weight]
  exact ((one_smul _ _).symm.trans (smul_coefficient_formula S ok ι 1 ha' hj)).symm

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.main_theorems_and_valuation_conditions

end

end
