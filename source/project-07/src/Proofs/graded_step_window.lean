module

public import Proofs.step_function_complementarity

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space matroid_structure_entropy_decomposition_determinant_2 matroid_structure_entropy_decomposition_determinant_2.Sub
namespace matrix_step_filtration_foundations.step_idempotent_family_filtration
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]

def meet_step_sub (z z' : M.F) (m : ℤ) (S : M.Sub ι) : M.Sub ι :=
  ((S ⊓ singletons_iInf fun _ => z.step m) ⊔ singletons_iInf fun _ => z.step (m + 1)) ⊓ singletons_iInf fun _ => z'.step (-m)
def full_step_window_sub (z z' : M.F) (S : M.Sub ι) : M.Sub ι := ⨆ m : ℤ, meet_step_sub z z' m S

variable {z z' : M.F} {R : ℕ} {e : ℤ → M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra}

theorem sup_step_monotone : Monotone (full_step_window_sub z z' : M.Sub ι → M.Sub ι) := fun _ _ h =>
  iSup_mono fun _ => inf_le_inf_right _ (sup_le_sup_right (inf_le_inf_right _ h) _)

theorem graded_component_le_full (m : ℤ) (S : M.Sub ι) : meet_step_sub z z' m S ≤ full_step_window_sub z z' S := le_iSup (fun m => meet_step_sub z z' m S) m

theorem pi_unit_const (U : M.Sub Unit) : (singletons_iInf fun _ : Unit => U) = U :=
  Sub.ext fun x => (pi_sub_mem_iff _ x).trans ⟨fun h => h (), fun h _ => h⟩

theorem endomorphism_mul_apply {f g k : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra} (h : f * g = k) (w : M.W) : f.1 (g.1 w) = k.1 w :=
  LinearMap.congr_fun (congrArg Subtype.val h) w

theorem projection_difference_formula (m : ℤ) (w : M.W) : (stab_sup_pi e m).1 w = (e m).1 w - (e (m + 1)).1 w := rfl

namespace step_idempotent_structure
variable (c : step_idempotent_structure z z' R e)
include c

theorem mem_sub_pow {m : ℤ} {x : ι → M.W} : x ∈ (singletons_iInf fun _ : ι => z.step m).1 ↔ ∀ i, (e m).1 (x i) = x i := by
  simp only [pi_sub_mem_iff, ← c.mapped_sub, sub_map_top_idempotent_mem_iff (c.idem m), forall_const]

theorem step_m_plus_one_membership {m : ℤ} {x : ι → M.W} :
    x ∈ (singletons_iInf fun _ : ι => z.step (m + 1)).1 ↔ ∀ i, (e (m + 1)).1 (x i) = x i := by
  rw [← c.mem_sub_pow, Int.cast_add, Int.cast_one]

theorem negative_step_membership {m : ℤ} {x : ι → M.W} : x ∈ (singletons_iInf fun _ : ι => z'.step (-m)).1 ↔ ∀ i, (e (m + 1)).1 (x i) = 0 := by
  simp only [pi_sub_mem_iff, ← c.ker_one_minus_em_shifted, sub_map_top_idempotent_mem_iff (c.one_minus_em_idempotent _), forall_const]
  exact forall_congr' fun i => sub_eq_self

omit [Fintype ι] in
theorem telescoping_sum_decomposition_graded_component_idempotent_decomposition (x : ι → M.W) : ∑ m ∈ Finset.Icc (-(R : ℤ)) R, (fun i => (stab_sup_pi e m).1 (x i)) = x := by
  funext i
  have h := LinearMap.congr_fun (congrArg Subtype.val c.idempotent_sum_equals_one) (x i)
  rw [AddSubmonoidClass.coe_finsetSum, LinearMap.sum_apply] at h
  rw [Finset.sum_apply]
  exact h

theorem graded_component_as_intersection_projection (m : ℤ) (S : M.Sub ι) : meet_step_sub z z' m S = (S ⊓ singletons_iInf fun _ => z.step m).map_algEndo (stab_sup_pi e m) := by
  refine le_antisymm ?_ (sub_mem_iff.2 fun s hs => ⟨submodule_sup_mem_iff.2 ⟨s, hs, fun i => -(e (m + 1)).1 (s i), ?_, ?_⟩, ?_⟩)
  · rintro x ⟨hx, hx'⟩
    obtain ⟨s, hs, t, ht, rfl⟩ := submodule_sup_mem_iff.1 hx
    refine ⟨s, hs, funext fun i => ?_⟩
    have := c.negative_step_membership.1 hx' i
    rw [Pi.add_apply, map_add, c.step_m_plus_one_membership.1 ht i] at this
    change (stab_sup_pi e m).1 (s i) = s i + t i
    rw [projection_difference_formula, c.mem_sub_pow.1 hs.2 i, sub_eq_add_neg, eq_neg_of_add_eq_zero_right this]
  · exact c.step_m_plus_one_membership.2 fun i => by rw [map_neg, endomorphism_mul_apply (c.idem _)]
  · funext i
    rw [Pi.add_apply, projection_difference_formula, c.mem_sub_pow.1 hs.2 i, sub_eq_add_neg]
  · exact c.negative_step_membership.2 fun i => endomorphism_mul_apply (c.el_mul_step_diff_eq_zero (by omega)) _

theorem graded_component_membership_graded_component_idempotent_decomposition {m : ℤ} {S : M.Sub ι} {x : ι → M.W} : x ∈ (meet_step_sub z z' m S).1 ↔
    ∃ s ∈ S.1, (∀ i, (e m).1 (s i) = s i) ∧ (fun i => (stab_sup_pi e m).1 (s i)) = x := by
  rw [c.graded_component_as_intersection_projection, mem_map_algEndo]
  simp only [mem_submodule_inf_iff, c.mem_sub_pow, and_assoc]

theorem projection_in_sort {S : M.Sub ι} {x : ι → M.W} :
    x ∈ (full_step_window_sub z z' S).1 ↔ ∀ m, (fun i => (stab_sup_pi e m).1 (x i)) ∈ (meet_step_sub z z' m S).1 := by
  refine ⟨fun hx m => ?_, fun hx => ?_⟩
  · have le : full_step_window_sub z z' S ≤ (meet_step_sub z z' m S).comap_algEndo (stab_sup_pi e m) := iSup_le fun l y hy => by
      obtain ⟨s, -, -, rfl⟩ := c.graded_component_membership_graded_component_idempotent_decomposition.1 hy
      rw [mem_comap_algEndo]
      rcases eq_or_ne m l with rfl | hl
      · simpa only [endomorphism_mul_apply (c.idempotent_idempotent m)] using hy
      · exact Set.mem_of_eq_of_mem (funext fun i => endomorphism_mul_apply (c.orthogonal_idempotent_symmetric hl) _) (Submodule.zero_mem _)
    exact le hx
  · rw [← c.telescoping_sum_decomposition_graded_component_idempotent_decomposition x]
    exact Submodule.sum_mem _ fun m _ => graded_component_le_full m S (hx m)

theorem graded_component_idempotent (m : ℤ) (S : M.Sub ι) : meet_step_sub z z' m (full_step_window_sub z z' S) = meet_step_sub z z' m S := by
  refine le_antisymm (fun x hx => ?_) fun x hx => ?_
  · obtain ⟨s, hs, -, rfl⟩ := c.graded_component_membership_graded_component_idempotent_decomposition.1 hx
    exact c.projection_in_sort.1 hs m
  · obtain ⟨s, -, -, rfl⟩ := c.graded_component_membership_graded_component_idempotent_decomposition.1 hx
    exact c.graded_component_membership_graded_component_idempotent_decomposition.2 ⟨_, graded_component_le_full m S hx, fun i => endomorphism_mul_apply (c.el_mul_step_diff_eq_step_diff le_rfl) _,
      funext fun i => endomorphism_mul_apply (c.idempotent_idempotent m) _⟩

theorem length_graded_piece (m : ℤ) (S : M.Sub ι) : finite_strict_complete_distance.log_cubed_bound (M := M) (S ⊓ singletons_iInf fun _ => z.step m) =
    finite_strict_complete_distance.log_cubed_bound (meet_step_sub z z' m S) + finite_strict_complete_distance.log_cubed_bound (M := M) (S ⊓ singletons_iInf fun _ => z.step (m + 1 : ℤ)) := by
  rw [finite_strict_complete_distance.entropy_comap_add (stab_sup_pi e m), c.graded_component_as_intersection_projection]
  congr 2
  refine Sub.ext fun x => ?_
  simp only [mem_submodule_inf_iff, mem_comap_algEndo, mem_submodule_bot_iff, c.mem_sub_pow, funext_iff, Pi.zero_apply, projection_difference_formula, sub_eq_zero, and_assoc]
  refine and_congr_right fun _ => ⟨fun hx i => (hx.2 i).symm.trans (hx.1 i), fun hx => ?_⟩
  have fix : ∀ i, (e m).1 (x i) = x i := fun i => by rw [← hx i, endomorphism_mul_apply (c.em_left_mul_em_right (by omega))]
  exact ⟨fix, fun i => (fix i).trans (hx i).symm⟩

theorem length_invariance_under_graded (m : ℤ) (S : M.Sub ι) :
    finite_strict_complete_distance.log_cubed_bound (M := M) (full_step_window_sub z z' S ⊓ singletons_iInf fun _ => z.step m) = finite_strict_complete_distance.log_cubed_bound (M := M) (S ⊓ singletons_iInf fun _ => z.step m) := by
  have high : ∀ l : ℤ, R < l →
      finite_strict_complete_distance.log_cubed_bound (M := M) (full_step_window_sub z z' S ⊓ singletons_iInf fun _ => z.step l) = finite_strict_complete_distance.log_cubed_bound (M := M) (S ⊓ singletons_iInf fun _ => z.step l) :=
    fun l hl => by rw [step_above_bound_is_bot c.int hl, map_bot_family_eq_bot, inf_bot_eq, inf_bot_eq]
  rcases le_or_gt m (R + 1) with hm | hm
  · induction m, hm using Int.leInductionDown with
    | base => exact high _ (by omega)
    | pred m _ ih => rw [c.length_graded_piece, c.length_graded_piece (m - 1) S, c.graded_component_idempotent, sub_add_cancel, ih]
  · exact high m (by omega)

theorem length_preserved_by_graded (S : M.Sub ι) : finite_strict_complete_distance.log_cubed_bound (full_step_window_sub z z' S) = finite_strict_complete_distance.log_cubed_bound S := by
  have := c.length_invariance_under_graded (-R) S
  rwa [step_at_large_value_is_top c.int le_rfl, pi_submodule_top_eq_top, inf_top_eq, inf_top_eq] at this

theorem map_top_is_top : full_step_window_sub z z' (⊤ : M.Sub ι) = ⊤ := finite_strict_complete_distance.rank_antisymm_matroid_filtration_valuation_2 le_top (c.length_preserved_by_graded ⊤).ge

theorem projection_of_bot_is_bot_spectral_projection_determinant : full_step_window_sub z z' (⊥ : M.Sub ι) = ⊥ := (finite_strict_complete_distance.rank_antisymm_matroid_filtration_valuation_2 bot_le (c.length_preserved_by_graded ⊥).le).symm

theorem map_map_le_map_submodule (t : Matrix κ ι K) (A : M.Sub ι) : (full_step_window_sub z z' A).map t ≤ full_step_window_sub z z' (A.map t) := by
  rintro _ ⟨x, hx, rfl⟩
  refine c.projection_in_sort.2 fun m => ?_
  obtain ⟨s, hs, fix, eq⟩ := c.graded_component_membership_graded_component_idempotent_decomposition.1 (c.projection_in_sort.1 hx m)
  refine c.graded_component_membership_graded_component_idempotent_decomposition.2 ⟨_, ⟨s, hs, rfl⟩, fun k => ?_, ?_⟩
  · rw [← congrFun (end_commutes_with_matrix_linear_combination (e m).1 t s) k, funext fix]
  · rw [← end_commutes_with_matrix_linear_combination, ← end_commutes_with_matrix_linear_combination, eq]

theorem map_comap_le_map_submodule (t : Matrix κ ι K) (B : M.Sub κ) : full_step_window_sub z z' (B.reindex_T t) ≤ (full_step_window_sub z z' B).reindex_T t :=
  sub_map_le_iff_le_comap.1 ((c.map_map_le_map_submodule t _).trans (sup_step_monotone (sub_map_le_iff_le_comap.2 le_rfl)))

theorem prod_meet_join_distrib (m : ℤ) (A : M.Sub ι) (B : M.Sub κ) :
    meet_step_sub z z' m (A.Sub_sum B) = (meet_step_sub z z' m A).Sub_sum (meet_step_sub z z' m B) := by
  refine Sub.ext fun x => ?_
  simp only [mem_sub_sup, c.graded_component_membership_graded_component_idempotent_decomposition]
  constructor
  · rintro ⟨s, hs, fix, rfl⟩
    exact ⟨⟨_, hs.1, fun i => fix _, rfl⟩, _, hs.2, fun i => fix _, rfl⟩
  · rintro ⟨⟨s, hs, fix, eq⟩, t, ht, fix', eq'⟩
    refine ⟨Sum.elim s t, ⟨hs, ht⟩, Sum.rec fix fix', funext (Sum.rec (congrFun eq) (congrFun eq'))⟩

theorem mul_commutes_graded_component_idempotent_decomposition_3 (A : M.Sub ι) (B : M.Sub κ) : full_step_window_sub z z' (A.Sub_sum B) = (full_step_window_sub z z' A).Sub_sum (full_step_window_sub z z' B) :=
  Sub.ext fun x => by simp only [mem_sub_sup, c.projection_in_sort, c.prod_meet_join_distrib, forall_and]

theorem of_unit_submodule_satisfies_property (S : M.Sub Unit) : step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level z z' (full_step_window_sub z z' S) :=
  (c.stab_iff_stabilizes_all_pi _).2 fun m => sub_mem_iff.2 fun _ hx => graded_component_le_full m S (c.projection_in_sort.1 hx m)

theorem id_on_unit_submodule {S : M.Sub Unit} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level z z' S) : full_step_window_sub z z' S = S := by
  refine finite_strict_complete_distance.rank_antisymm_matroid_filtration_valuation_2 (iSup_le fun m => ?_) (c.length_preserved_by_graded S).ge
  rw [c.graded_component_as_intersection_projection]
  exact (sub_map_le_of_le _ inf_le_left).trans ((c.stab_iff_stabilizes_all_pi S).1 h m)

theorem invariant_under_graded_component_idempotent_decomposition (S : M.Sub Unit) (b : ℝ) :
    finite_strict_complete_distance.log_cubed_bound (M := M) (full_step_window_sub z z' S ⊓ z.step b) = finite_strict_complete_distance.log_cubed_bound (M := M) (S ⊓ z.step b) := by
  simpa only [pi_unit_const, ← c.int.1 b] using c.length_invariance_under_graded ⌈b⌉ S
end step_idempotent_structure

end matrix_step_filtration_foundations.step_idempotent_family_filtration
end entropy_decomposition_determinant
