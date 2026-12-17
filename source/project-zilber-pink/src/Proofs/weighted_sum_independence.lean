module
public import Proofs.weighted_sum_pair_decomposition
public import Proofs.field_isometry_surjection
public import Proofs.quotient_seminorm_projection
public import Proofs.bilinear_form_monotonicity

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

section

variable {ι : Type} [Fintype ι] {Γ : ι → Type}

theorem weighted_sum_of_pair_decomposition {h : masking_structure L} {Δ : ι → Type} (Z : ∀ j, saturation_set → Γ j) (Z' : ∀ j, saturation_set → Δ j)
    (hP : mutually_independent fun j => pair_height_add (Z j) (Z' j)) (hi : ∀ j, Indep (Z j) (Z' j)) (t : ι → ℝ≥0) :
    convex_combination_probabilistic_independence_bounds_3 h.W (fun j => pair_height_add (Z j) (Z' j)) t = convex_combination_probabilistic_independence_bounds_3 h.W Z t ⊞₂ convex_combination_probabilistic_independence_bounds_3 h.W Z' t := by
  classical
  haveI := h.toExt.is_dense_field_ext
  have hc := Ext.norm_add_nonneg_smul h.toExt
  let x : ∀ y : ι ⊕ ι, h.W.M.F := fun y => Sum.rec (motive := fun _ => h.W.M.F)
    (fun j => t j • gamma_condition h.W (Z j)) (fun j => t j • gamma_condition h.W (Z' j)) y
  have hx : ∀ y, is_nonpositive_on_special_set (x y) ∧ stabilizer_of_coloring (Sum.rec (motive := fun x => saturation_set → Sum.elim Γ Δ x) Z Z' y) (x y) := by
    intro y
    cases y with
    | inl j =>
      exact ⟨hc.2.2 _ _ (implies_probabilistic_independence_bounds_5 (kernel_quotient_valid (hi j).1)), (fixed_set_of_cocycle_nonempty_closed _).1.smul _ _ (W_Z_satisfies_predicate (hi j).1)⟩
    | inr j =>
      exact ⟨hc.2.2 _ _ (implies_probabilistic_independence_bounds_5 (kernel_quotient_valid (hi j).2.1)), (fixed_set_of_cocycle_nonempty_closed _).1.smul _ _ (W_Z_satisfies_predicate (hi j).2.1)⟩
  obtain ⟨𝒦, cone_indep_bounds, hmem, -⟩ := exists_normed_set_containing_family (independence_of_sum_injections hP hi) hx
  unfold convex_combination_probabilistic_independence_bounds_3
  have hb := cone_indep_bounds.finset_sum_distributes_over_binary_op (s := Finset.univ) (fun j _ => hmem (Sum.inl j)) (fun j _ => hmem (Sum.inr j))
  refine Eq.trans ?_ hb
  refine finite_sum_congruence_scaled_grid_lattice_3 fun j _ => ?_
  show t j • gamma_condition h.W (pair_height_add (Z j) (Z' j)) = t j • gamma_condition h.W (Z j) ⊞₂ t j • gamma_condition h.W (Z' j)
  rw [(indep_pair_map_add_and_orthogonal (hi j)).1, box_equivariant]

theorem weighted_sum_property_preservation {h : masking_structure L} (Z : ∀ j, saturation_set → Γ j) (one_point_weighted_sum_probabilistic_independence_bounds : mutually_independent Z) (t : ι → ℝ≥0) :
    field_surj_onto h (convex_combination_probabilistic_independence_bounds_3 h.W Z t) := by
  classical
  obtain ⟨g, I, hI, not_indep_x⟩ := one_point_weighted_sum_probabilistic_independence_bounds.exists_disjoint_pair
  have homogeneous_component_preserved_under_move : g • convex_combination_probabilistic_independence_bounds_3 h.W Z t = convex_combination_probabilistic_independence_bounds_3 h.W (fun j => loc_action g (Z j)) t := by
    unfold convex_combination_probabilistic_independence_bounds_3
    rw [smul_finite_sum]
    refine finite_sum_congruence_scaled_grid_lattice_3 fun j _ => ?_
    rw [scalar_mul_commute_probabilistic_independence_bounds, W_equivariance g (one_point_weighted_sum_probabilistic_independence_bounds.1 j)]
  have key : ∀ l : List ι, l.Nodup → ∃ (p : path_x pair_index_type_entropy_decomposition_determinant) (J : Finset pair_index_type_entropy_decomposition_determinant), p.is_valid_path J ∧
      (∀ j, j ∉ l → Disjoint J (I j)) ∧
      h.W.F p = (l.map fun j => t j • gamma_condition h.W (loc_action g (Z j))).foldr (· ⊞₂ ·) 0 := by
    intro l
    induction l with
    | nil =>
      intro _
      exact ⟨path_x.integrable_zero_2, ∅, path_x.monotone_on_empty, fun _ _ => Finset.disjoint_empty_left _, h.W.B_F_zero_is_zero⟩
    | cons a l ih =>
      intro hnd
      obtain ⟨p, J, hp, left_kernel_of_one_minus_eps, uniformizer_prop⟩ := ih (List.nodup_cons.1 hnd).2
      have ha : a ∉ l := (List.nodup_cons.1 hnd).1
      have hJ' : ∀ j, j ∉ a :: l → Disjoint J (I j) := fun j hj => left_kernel_of_one_minus_eps j fun h => hj (List.mem_cons_of_mem _ h)
      by_cases h0 : t a = 0
      · refine ⟨p, J, hp, hJ', ?_⟩
        rw [List.map_cons, List.foldr_cons, h0, normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3, midpoint_zero_left, uniformizer_prop]
      · have hon : (path_x.F (Setoid.ker (loc_action g (Z a)))).is_valid_path (I a) :=
          path_x.map_F_preserves_support ((depends_on_iff_ker_partition).1 (not_indep_x a))
        have h_t_pos : (0 : ℝ) < t a := lt_of_le_of_ne (t a).2 (fun h => h0 (NNReal.coe_eq_zero.1 h.symm))
        have eval2_homogeneous_scaling_compatible_embedding_lifting := hon.scaling h_t_pos
        have hd : Disjoint (I a) J := (left_kernel_of_one_minus_eps a ha).symm
        refine ⟨((path_x.F (Setoid.ker (loc_action g (Z a)))).scaling (t a)).add p, I a ∪ J, eval2_homogeneous_scaling_compatible_embedding_lifting.add hp hd, ?_, ?_⟩
        · intro j hj
          have h_val_lt_one_2 : a ≠ j := fun h => hj (h ▸ List.mem_cons_self)
          exact Finset.disjoint_union_left.2 ⟨hI h_val_lt_one_2, hJ' j hj⟩
        · rw [h.W.add _ _ _ _ eval2_homogeneous_scaling_compatible_embedding_lifting hp hd, h.W.scale _ _ h0 ⟨I a, hon⟩, uniformizer_prop,
            List.map_cons, List.foldr_cons]
          rfl
  obtain ⟨p, J, hp, -, uniformizer_prop⟩ := key Finset.univ.toList (Finset.nodup_toList _)
  have intertwining_structured_decomposition_partition_3 : p.exact_normal_structure := ⟨J, hp⟩
  refine ⟨p.move (g⁻¹).1, intertwining_structured_decomposition_partition_3.move (g⁻¹).2, ?_⟩
  rw [← smul_F_eq_F_move (W := h.W) g⁻¹ intertwining_structured_decomposition_partition_3, uniformizer_prop]
  have : convex_combination_probabilistic_independence_bounds_3 h.W (fun j => loc_action g (Z j)) t =
      (Finset.univ.toList.map fun j => t j • gamma_condition h.W (loc_action g (Z j))).foldr (· ⊞₂ ·) 0 := rfl
  rw [← this, ← homogeneous_component_preserved_under_move, inv_smul_smul]

end

variable {h : masking_structure L}

end additive_combinatorics_sieve.Field.field_galois_approximation
