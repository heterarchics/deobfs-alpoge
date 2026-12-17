module

public import Proofs.independent_poly_bilinear
public import Proofs.convex_sum_rearrangement
public import Proofs.family_independence
public import Proofs.bilinear_monotonicity_bound

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace additive_combinatorics_sieve.weighted_sum_pair_decomposition
open entropy_decomposition_determinant normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds

section

variable {K : Type} [Field K] (W : admissible_structure_entropy_decomposition_determinant K) {ι : Type} [Fintype ι] {Γ : ι → Type}

theorem zero_is_in_zero_set : convex_cone_with_addition {x : W.M.F | x.step_mean = 0} where
  zero := step_function_structure_entropy_decomposition_determinant.F_map_mean_zero
  smul c x hx := by
    simp only [Set.mem_setOf_eq] at hx ⊢
    rw [step_function_structure_entropy_decomposition_determinant.rho_uniform_decomposition, hx, mul_zero]
  box x hx y hy := by
    simp only [Set.mem_setOf_eq] at hx hy ⊢
    rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, hx, hy, add_zero]

theorem dist_weighted_sum_bound {Δ : ι → Type} (Z : ∀ j, saturation_set → Γ j) (Z' : ∀ j, saturation_set → Δ j) {φ : ℝ}
    (hφ : ∀ j, dist (gamma_condition W (Z j)) (gamma_condition W (Z' j)) ≤ φ) (t : ι → ℝ≥0) {s₀ : ℝ≥0} (hs : ∀ j, t j ≤ s₀) :
    dist (convex_combination_probabilistic_independence_bounds_3 W Z t) (convex_combination_probabilistic_independence_bounds_3 W Z' t) ≤ Fintype.card ι * s₀ * φ := by
  unfold convex_combination_probabilistic_independence_bounds_3
  refine (dist_weighted_avg_le_sum_dist Finset.univ _ _).trans ?_
  have log_height_bound_2 : ∀ j, dist (t j • gamma_condition W (Z j)) (t j • gamma_condition W (Z' j)) ≤ s₀ * φ := by
    intro j
    rw [normed_smul_metric_space.dist_smul_nnreal]
    have moller_character_formula : 0 ≤ dist (gamma_condition W (Z j)) (gamma_condition W (Z' j)) := dist_nonneg
    have height_one_spectrum_of_maximal : (t j : ℝ) ≤ s₀ := by exact_mod_cast hs j
    have height_of_finite_family_nonneg : (0 : ℝ) ≤ t j := (t j).2
    nlinarith [hφ j]
  calc ∑ j ∈ Finset.univ, dist (t j • gamma_condition W (Z j)) (t j • gamma_condition W (Z' j))
      ≤ ∑ j ∈ Finset.univ, ((s₀ : ℝ) * φ) := Finset.sum_le_sum fun j _ => log_height_bound_2 j
    _ = Fintype.card ι * s₀ * φ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring

theorem weighted_sum_of_pair_decomposition {A : matroid_structure_entropy_decomposition_determinant_3} {Δ : ι → Type} (Z : ∀ j, saturation_set → Γ j) (Z' : ∀ j, saturation_set → Δ j)
    (hP : mutually_independent fun j => pair_height_add (Z j) (Z' j)) (hi : ∀ j, Indep (Z j) (Z' j)) (t : ι → ℝ≥0) :
    convex_combination_probabilistic_independence_bounds_3 A.toadmissible_structure_entropy_decomposition_determinant (fun j => pair_height_add (Z j) (Z' j)) t = convex_combination_probabilistic_independence_bounds_3 A.toadmissible_structure_entropy_decomposition_determinant Z t ⊞₂ convex_combination_probabilistic_independence_bounds_3 A.toadmissible_structure_entropy_decomposition_determinant Z' t := by
  classical
  let x : ∀ y : ι ⊕ ι, A.M.F := fun y => Sum.rec (motive := fun _ => A.M.F)
    (fun j => t j • gamma_condition A.toadmissible_structure_entropy_decomposition_determinant (Z j)) (fun j => t j • gamma_condition A.toadmissible_structure_entropy_decomposition_determinant (Z' j)) y
  have hx : ∀ y, is_nonpositive_on_special_set (x y) ∧ stabilizer_of_coloring (Sum.rec (motive := fun x => saturation_set → Sum.elim Γ Δ x) Z Z' y) (x y) := by
    intro y
    cases y with
    | inl j =>
      refine ⟨zero_norm_implies_special_property ?_, (fixed_set_of_cocycle_nonempty_closed _).1.smul _ _ (W_Z_satisfies_predicate (hi j).1)⟩
      rw [step_function_structure_entropy_decomposition_determinant.rho_uniform_decomposition, show step_function_structure_entropy_decomposition_determinant.step_mean (gamma_condition A.toadmissible_structure_entropy_decomposition_determinant (Z j)) = 0 from
        (A.toadmissible_structure_entropy_decomposition_determinant.F_d_vanishes (kernel_quotient_valid (hi j).1)).1, mul_zero]
    | inr j =>
      refine ⟨zero_norm_implies_special_property ?_, (fixed_set_of_cocycle_nonempty_closed _).1.smul _ _ (W_Z_satisfies_predicate (hi j).2.1)⟩
      rw [step_function_structure_entropy_decomposition_determinant.rho_uniform_decomposition, show step_function_structure_entropy_decomposition_determinant.step_mean (gamma_condition A.toadmissible_structure_entropy_decomposition_determinant (Z' j)) = 0 from
        (A.toadmissible_structure_entropy_decomposition_determinant.F_d_vanishes (kernel_quotient_valid (hi j).2.1)).1, mul_zero]
  obtain ⟨𝒦, cone_indep_bounds, hmem, -⟩ := exists_normed_set_containing_family (independence_of_sum_injections hP hi) hx
  unfold convex_combination_probabilistic_independence_bounds_3
  have hb := cone_indep_bounds.finset_sum_distributes_over_binary_op (s := Finset.univ) (fun j _ => hmem (Sum.inl j)) (fun j _ => hmem (Sum.inr j))
  refine Eq.trans ?_ hb
  refine finite_sum_congruence_scaled_grid_lattice_3 fun j _ => ?_
  show t j • gamma_condition A.toadmissible_structure_entropy_decomposition_determinant (pair_height_add (Z j) (Z' j)) =
    t j • gamma_condition A.toadmissible_structure_entropy_decomposition_determinant (Z j) ⊞₂ t j • gamma_condition A.toadmissible_structure_entropy_decomposition_determinant (Z' j)
  rw [(indep_pair_map_add_and_orthogonal (hi j)).1, box_equivariant]

theorem weighted_sum_property_preservation {A : matroid_structure_entropy_decomposition_determinant_3} (Z : ∀ j, saturation_set → Γ j) (one_point_weighted_sum_probabilistic_independence_bounds : mutually_independent Z) (t : ι → ℝ≥0) :
    field_surj_onto A (convex_combination_probabilistic_independence_bounds_3 A.toadmissible_structure_entropy_decomposition_determinant Z t) := by
  classical
  obtain ⟨g, I, hI, not_indep_x⟩ := one_point_weighted_sum_probabilistic_independence_bounds.exists_disjoint_pair
  have homogeneous_component_preserved_under_move : g • convex_combination_probabilistic_independence_bounds_3 A.toadmissible_structure_entropy_decomposition_determinant Z t = convex_combination_probabilistic_independence_bounds_3 A.toadmissible_structure_entropy_decomposition_determinant (fun j => loc_action g (Z j)) t := by
    unfold convex_combination_probabilistic_independence_bounds_3
    rw [smul_finite_sum]
    refine finite_sum_congruence_scaled_grid_lattice_3 fun j _ => ?_
    rw [scalar_mul_commute_probabilistic_independence_bounds, W_equivariance g (one_point_weighted_sum_probabilistic_independence_bounds.1 j)]
  have key : ∀ l : List ι, l.Nodup → ∃ (p : path_x pair_index_type_entropy_decomposition_determinant) (J : Finset pair_index_type_entropy_decomposition_determinant), p.is_valid_path J ∧
      (∀ j, j ∉ l → Disjoint J (I j)) ∧
      A.F p = (l.map fun j => t j • gamma_condition A.toadmissible_structure_entropy_decomposition_determinant (loc_action g (Z j))).foldr (· ⊞₂ ·) 0 := by
    intro l
    induction l with
    | nil =>
      intro _
      exact ⟨path_x.integrable_zero_2, ∅, path_x.monotone_on_empty, fun _ _ => Finset.disjoint_empty_left _, A.toadmissible_structure_entropy_decomposition_determinant.B_F_zero_is_zero⟩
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
        · rw [A.toadmissible_structure_entropy_decomposition_determinant.add _ _ _ _ eval2_homogeneous_scaling_compatible_embedding_lifting hp hd, A.toadmissible_structure_entropy_decomposition_determinant.scale _ _ h0 ⟨I a, hon⟩, uniformizer_prop,
            List.map_cons, List.foldr_cons]
          rfl
  obtain ⟨p, J, hp, -, uniformizer_prop⟩ := key Finset.univ.toList (Finset.nodup_toList _)
  have intertwining_structured_decomposition_partition_3 : p.exact_normal_structure := ⟨J, hp⟩
  refine ⟨p.move (g⁻¹).1, intertwining_structured_decomposition_partition_3.move (g⁻¹).2, ?_⟩
  rw [← smul_F_eq_F_move (W := A.toadmissible_structure_entropy_decomposition_determinant) g⁻¹ intertwining_structured_decomposition_partition_3, uniformizer_prop]
  have : convex_combination_probabilistic_independence_bounds_3 A.toadmissible_structure_entropy_decomposition_determinant (fun j => loc_action g (Z j)) t =
      (Finset.univ.toList.map fun j => t j • gamma_condition A.toadmissible_structure_entropy_decomposition_determinant (loc_action g (Z j))).foldr (· ⊞₂ ·) 0 := rfl
  rw [← this, ← homogeneous_component_preserved_under_move, inv_smul_smul]

end

variable {A : matroid_structure_entropy_decomposition_determinant_3}

end additive_combinatorics_sieve.weighted_sum_pair_decomposition
