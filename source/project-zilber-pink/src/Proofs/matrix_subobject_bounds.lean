module
public import Proofs.empty_module_placeholder_4
public import Proofs.counting_function_matrix
public import Proofs.pow_submodule_relation

@[expose] public section

open Filter Topology
open scoped ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.symmetric_excess_distance
open matroid_structure_entropy_decomposition_determinant_4 matroid_structure_entropy_decomposition_determinant_4.Sub
universe u

section PP
variable {R : Type} [CommRing R] {M : matroid_structure_entropy_decomposition_determinant_4.{u} R} {ρ κ : Type} [Fintype ρ] [Fintype κ]

theorem column_bound_single (v : Matrix ρ κ R) (U : κ → M.Sub Unit) (i : κ) : (U i).vec_single_of_vanishing (fun j => v j i) ≤ matrix_image v U :=
  Finset.le_sup (f := fun i => (U i).vec_single_of_vanishing fun j => v j i) (Finset.mem_univ i)

theorem monotone_matrix_sub (v : Matrix ρ κ R) {U V : κ → M.Sub Unit} (h : ∀ i, U i ≤ V i) : matrix_image v U ≤ matrix_image v V :=
  Finset.sup_mono_fun fun i _ => matroid_structure_entropy_decomposition_determinant_4.Sub.image_monotone_subset _ (h i)

theorem sub_vector_le_pow (v : ρ → R) (U : M.Sub Unit) : U.vec_single_of_vanishing v ≤ U.pow ρ := by
  refine matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le.2 fun x hx => ?_
  obtain ⟨w, hw, rfl⟩ := matroid_structure_entropy_decomposition_determinant_4.Sub.mem_smul_map_unit.1 hx
  exact matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_pow.2 fun i => U.1.smul_mem (v i) hw

theorem matrix_sub_le_pow (v : Matrix ρ κ R) {U : κ → M.Sub Unit} {V : M.Sub Unit} (h : ∀ i, U i ≤ V) :
    matrix_image v U ≤ V.pow ρ :=
  Finset.sup_le fun i _ => (sub_vector_le_pow _ _).trans (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_pow_mono (h i))

theorem from_cols_sub_decomposition [DecidableEq ρ] (v : Matrix ρ κ R) {U : κ ⊕ ρ → M.Sub Unit} {V : M.Sub Unit}
    (h : ∀ j, U (.inr j) = V) : matrix_image (Matrix.fromCols v 1) U = matrix_image v (fun i => U (.inl i)) ⊔ V.pow ρ := by
  have hp : V.pow ρ ≤ matrix_image (1 : Matrix ρ ρ R) fun _ => V := by
    refine matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le.2 fun x hx => ?_
    rw [show x = ∑ j, fun k => (1 : Matrix ρ ρ R) k j • x j by funext k; simp [Matrix.one_apply]]
    exact Submodule.sum_mem _ fun j _ => matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le.1 (column_bound_single (1 : Matrix ρ ρ R) (fun _ => V) j)
      (matroid_structure_entropy_decomposition_determinant_4.Sub.mem_smul_map_unit.2 ⟨x j, matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_pow.1 hx j, rfl⟩)
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    rcases i with i | j
    · exact le_trans (by simpa using column_bound_single v (fun i => U (.inl i)) i) le_sup_left
    · exact le_trans (by rw [h j]; exact sub_vector_le_pow _ _) le_sup_right
  · refine sup_le (Finset.sup_le fun i _ => ?_) (hp.trans (Finset.sup_le fun j _ => ?_))
    · simpa using column_bound_single (Matrix.fromCols v 1) U (.inl i)
    · simpa [h j] using column_bound_single (Matrix.fromCols v 1) U (.inr j)
end PP

theorem rel_matrix_sub_bound {R : Type} [CommRing R] (M : distance_structure_entropy_decomposition_determinant.{u} R) {ρ κ : Type} [Fintype ρ] [Fintype κ]
    (v : Matrix ρ κ R) (U : κ → M.tomatroid_structure_entropy_decomposition_determinant_4.Sub Unit) {V : κ → M.tomatroid_structure_entropy_decomposition_determinant_4.Sub Unit} {B : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ρ}
    (h : ∀ i, (V i).vec_single_of_vanishing (fun j => v j i) ≤ B) : M.rel (matrix_image v U) B ≤ ∑ i, M.rel (U i) (V i) := by
  classical
  suffices ∀ s : Finset κ, M.rel (s.sup fun i => (U i).vec_single_of_vanishing fun j => v j i) B ≤ ∑ i ∈ s, M.rel (U i) (V i) from
    this Finset.univ
  intro s
  refine Finset.induction_on s ?_ ?_
  · rw [Finset.sup_empty, M.rel_zero_of_le bot_le, Finset.sum_empty]
  · intro a s ha ih
    rw [Finset.sup_insert, Finset.sum_insert ha]
    refine le_self_add.trans ((M.rel_sup_add_inf_le_add _ _ _).trans (add_le_add ?_ ih))
    exact (M.rel_antitone_right_submodule_relation_properties _ (h a)).trans (M.rel_monotone_map_le _ _ _)

theorem length_difference_bound {R : Type} [CommRing R] {M : finite_strict_complete_distance.{u} R} {ρ κ : Type} [Fintype ρ] [Fintype κ]
    (v : Matrix ρ κ R) {U V : κ → M.Sub Unit} (h : ∀ i, V i ≤ U i) :
    finite_strict_complete_distance.theta_log_map (M := M) (matrix_image v U) - finite_strict_complete_distance.theta_log_map (M := M) (matrix_image v V) ≤ ∑ i, (finite_strict_complete_distance.theta_log_map (U i) - finite_strict_complete_distance.theta_log_map (V i)) := by
  have key := rel_matrix_sub_bound M.todistance_structure_entropy_decomposition_determinant v U (V := V) (B := matrix_image v V) fun i => column_bound_single v V i
  rw [← finite_strict_complete_distance.rel_toReal_eq_rank_diff (monotone_matrix_sub v h), ← Finset.sum_congr rfl fun i _ => finite_strict_complete_distance.rel_toReal_eq_rank_diff (h i),
    ← ENNReal.toReal_sum fun i _ => finite_strict_complete_distance.rel_C_L_finite _ _]
  exact ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun i _ => finite_strict_complete_distance.rel_C_L_finite _ _) key

section Closed
variable {T : ring_like_structure_on_relation} {ρ κ : Type} [Fintype ρ] [Fintype κ] {S S' : T.Sub ρ}

theorem rel_finite_under_pow_symmetric_excess_distance_3 (ho : S ≤ T.o.pow ρ) (φ : ℝ) : T.rel S (T.nat_poly_bound_growth_bound_predicates φ (T.o.pow ρ)) ≠ ∞ :=
  ne_top_of_le_ne_top (T.fin _ (ring_like_structure_on_relation.eval_of_le_member_in_le φ (T.o_in_C_unit ρ))).2 (T.todistance_structure_entropy_decomposition_determinant.rel_mono_left_modular_lattice_metric_3 ho _)

theorem monotone_in_subset (ho : S' ≤ T.o.pow ρ) (le : S ≤ S') (φ : ℝ) : T.cross_rel S φ ≤ T.cross_rel S' φ :=
  ENNReal.toReal_mono (rel_finite_under_pow_symmetric_excess_distance_3 ho φ) (T.todistance_structure_entropy_decomposition_determinant.rel_mono_left_modular_lattice_metric_3 le _)

theorem monotone_normalized_measure (hS : S ∈ T.C ρ) (hS' : S' ∈ T.C ρ) (ho : S' ≤ T.o.pow ρ) (le : S ≤ S') :
    T.rank_in_subset (T.theta_image_set S) ≤ T.rank_in_subset (T.theta_image_set S') := by
  obtain ⟨hp, hle, -⟩ := ring_like_structure_on_relation.extreme_closure_properties hS' ho
  exact monotone_in_subset hp.2.1 (ring_like_structure_on_relation.extreme_closure_le hS hp (le.trans hle)) 1

theorem normalized_measure_of_full_pow : T.rank_in_subset (T.theta_image_set (T.o.pow ρ)) = Fintype.card ρ := by
  rw [le_antisymm (ring_like_structure_on_relation.extreme_closure_le ring_like_structure_on_relation.pow_in_class ring_like_structure_on_relation.full_space_is_valid.1 le_rfl) (ring_like_structure_on_relation.extreme_closure_properties ring_like_structure_on_relation.pow_in_class le_rfl).2.1]
  exact ring_like_structure_on_relation.full_space_is_valid.2

theorem monotone_ratio_on_positive (hS : S ∈ T.C ρ) (ho : S ≤ T.o.pow ρ) :
    MonotoneOn (fun φ => T.cross_rel S φ / φ) (Set.Ioi 0) := by
  have h0 : T.cross_rel S 0 = 0 := by
    rw [ring_like_structure_on_relation.cross_rel, ring_like_structure_on_relation.shift_zero_eq_id_shift_lift_convexity ring_like_structure_on_relation.pow_in_class, T.rel_zero_of_le ho, ENNReal.toReal_zero]
  intro x hx y hy hxy
  have := (ring_like_structure_on_relation.convex_on hS ho).secant_mono (a := 0) (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 (le_of_lt hx))
    (Set.mem_Ici.2 (le_of_lt hy)) (ne_of_gt hx) (ne_of_gt hy) hxy
  simpa [h0] using this

theorem integer_matrix_length_difference (v : Matrix ρ κ ℤ) {U V : κ → T.Sub Unit} (hU : ∀ i, T.is_admissible_sub (U i)) (hV : ∀ i, T.is_admissible_sub (V i))
    (h : ∀ i, V i ≤ U i) :
    T.rank_in_subset (T.theta_image_set (matrix_image v U)) - T.rank_in_subset (T.theta_image_set (matrix_image v V)) ≤ ∑ i, (T.rank_in_subset (U i) - T.rank_in_subset (V i)) := by
  have h_sum_le_l : T.o.pow Unit = T.o := ring_like_structure_on_relation.sub_pow_unit_eq_id _
  have h_valuation_eq : T.o ∈ T.C Unit := by simpa [h_sum_le_l] using ring_like_structure_on_relation.pow_in_class (T := T) (ι := Unit)
  have mem : ∀ W : κ → T.Sub Unit, (∀ i, T.is_admissible_sub (W i)) → matrix_image v W ∈ T.C ρ ∧ matrix_image v W ≤ T.o.pow ρ :=
    fun W hW => ⟨ring_like_structure_on_relation.matrix_sub_mem_closed v fun i => (hW i).1, matrix_sub_le_pow v fun i => (hW i).2.1.trans h_sum_le_l.le⟩
  have d (i) : 0 ≤ T.rank_in_subset (U i) - T.rank_in_subset (V i) := sub_nonneg.2 (monotone_in_subset (hU i).2.1 (h i) 1)
  have step (φ : ℝ) (hφ : 0 ≤ φ) :
      T.cross_rel (matrix_image v U) φ ≤ φ * ∑ i, (T.rank_in_subset (U i) - T.rank_in_subset (V i)) + T.cross_rel (matrix_image v V) φ := by
    have hcol (i) : (T.holds_for_small_eta φ (V i)).vec_single_of_vanishing (fun j => v j i) ≤ T.nat_poly_bound_growth_bound_predicates φ (T.o.pow ρ) ⊔ matrix_image v V := by
      rw [ring_like_structure_on_relation.holds_for_small_eta, matroid_structure_entropy_decomposition_determinant_4.Sub.vec_single_of_vanishing, matroid_structure_entropy_decomposition_determinant_4.Sub.l_modular_identity, sup_comm]
      exact sup_le_sup ((sub_vector_le_pow _ _).trans_eq (by rw [h_sum_le_l, ring_like_structure_on_relation.power_le_exp_ge_two φ h_valuation_eq])) (column_bound_single v V i)
    have hi (i) : T.rel (U i) (T.holds_for_small_eta φ (V i)) ≤ ENNReal.ofReal (φ * (T.rank_in_subset (U i) - T.rank_in_subset (V i))) := by
      have := (hU i).rel_scaled_le_bound (hV i) hφ; rwa [inf_eq_right.2 (h i)] at this
    have three_way_shifted_sum := (T.todistance_structure_entropy_decomposition_determinant.rel_triangle_ineq _ _ _).trans (add_le_add ((rel_matrix_sub_bound T.todistance_structure_entropy_decomposition_determinant v U hcol).trans
      ((Finset.sum_le_sum fun i _ => hi i).trans_eq (ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg hφ (d i)).symm))
      (T.todistance_structure_entropy_decomposition_determinant.rel_sup_of_le_right le_rfl (matrix_image v V)).le)
    have fin := rel_finite_under_pow_symmetric_excess_distance_3 (mem V hV).2 φ
    refine (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, fin⟩) three_way_shifted_sum).trans_eq ?_
    rw [ENNReal.toReal_add ENNReal.ofReal_ne_top fin, ENNReal.toReal_ofReal (Finset.sum_nonneg fun i _ =>
      mul_nonneg hφ (d i)), Finset.mul_sum]; rfl
  have := le_of_tendsto_of_tendsto (ring_like_structure_on_relation.extreme_closure_properties (mem U hU).1 (mem U hU).2).2.2
    ((ring_like_structure_on_relation.extreme_closure_properties (mem V hV).1 (mem V hV).2).2.2.const_add (∑ i, (T.rank_in_subset (U i) - T.rank_in_subset (V i)))) <| by
      filter_upwards [eventually_gt_atTop 0] with φ hφ
      rw [div_le_iff₀ hφ, add_mul, div_mul_cancel₀ _ hφ.ne']
      linarith [step φ hφ.le]
  linarith
end Closed

end entropy_decomposition_determinant.symmetric_excess_distance
