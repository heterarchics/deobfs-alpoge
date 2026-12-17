module

public import Proofs.step_level_submodule
public import Proofs.valuation_data_approximation

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.submodule_filtration_floor_decomposition
open normed_smul_metric_space matrix_step_filtration_foundations
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {I J : Type} [Fintype I] [Fintype J]

theorem preserves_step_filtration {S : M.Sub Unit} {u : Module.End K M.W} : S.filter_structure_shift_lift_convexity u ↔ ∀ w ∈ submodule_of_sub S, u w ∈ submodule_of_sub S :=
  ⟨fun h _ hw => h _ hw, fun h x hx => h (x ()) hx⟩
theorem sub_mem_iff_le {ι : Type} [Fintype ι] {S : M.Sub ι} {u : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra} : S.filter_structure_shift_lift_convexity u.1 ↔ S.map_algEndo u ≤ S :=
  ⟨fun h _ ⟨x, hx, e⟩ => e ▸ h x hx, fun h x hx => h ⟨x, hx, rfl⟩⟩
theorem compl_kernel_iff {P N : M.Sub Unit} {q : Module.End K M.W} (hP : ∀ w, w ∈ submodule_of_sub P ↔ q w = w)
    (hq : ∀ w, q w ∈ submodule_of_sub P) (h : IsCompl P N) (hN : N.filter_structure_shift_lift_convexity q) (w : M.W) : w ∈ submodule_of_sub N ↔ q w = 0 := by
  have zero : ∀ w ∈ submodule_of_sub N, q w = 0 := fun w hw => mem_bot_sub_unit_to_submodule_iff.1 (h.inf_eq_bot ▸ ⟨hq w, preserves_step_filtration.1 hN w hw⟩)
  refine ⟨zero w, fun h0 => ?_⟩
  obtain ⟨u, hu, v, boolean_component_weight, rfl⟩ := mem_sup_sub_unit_to_submodule_iff.1 (h.sup_eq_top ▸ mem_top_iff_x w)
  rw [map_add, zero v boolean_component_weight, (hP u).1 hu, add_zero] at h0
  rwa [h0, zero_add]
theorem commute_of_compl_invariant {P N : M.Sub Unit} {q u : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra} (hq : q * q = q)
    (hP : ∀ w, w ∈ submodule_of_sub P ↔ q.1 w = w) (hN : ∀ w, w ∈ submodule_of_sub N ↔ q.1 w = 0) (h : P.filter_structure_shift_lift_convexity u.1) (h' : N.filter_structure_shift_lift_convexity u.1) :
    Commute u q := by
  have idem : ∀ w, q.1 (q.1 w) = q.1 w := fun w => LinearMap.congr_fun (congrArg Subtype.val hq) w
  refine Subtype.ext (LinearMap.ext fun w => ?_)
  have h₁ := (hP _).1 (preserves_step_filtration.1 h _ ((hP _).2 (idem w)))
  have h₂ := (hN _).1 (preserves_step_filtration.1 h' (w - q.1 w) ((hN _).2 (by rw [map_sub, idem, sub_self])))
  rw [map_sub, map_sub, h₁, sub_eq_zero] at h₂
  exact h₂.symm
theorem filtration_step_compl (c : matrix_step_filtration_foundations.pair_with_step_bound M) (n : ℤ) : IsCompl (c.z.step (n + 1 : ℤ)) (c.z'.step (-n : ℤ)) := by
  have box := c.int.add_step c.pair_snd_has_int_bound
  rw [c.H_dominates_image] at box
  constructor
  · have := box 1
    rw [step_function_structure_entropy_decomposition_determinant.zero_step_eq_ite, ite_eq_right (by norm_num)] at this
    refine disjoint_iff.2 (bot_unique (this ▸ le_iSup_of_le (n + 1) (le_of_eq ?_)))
    congr 3; ring
  · have := box 0
    rw [step_function_structure_entropy_decomposition_determinant.zero_step_eq_ite, ite_eq_left (by norm_num)] at this
    refine codisjoint_iff.2 (top_unique (this ▸ iSup_le fun a => ?_))
    rcases le_or_gt (n + 1) a with h | h
    · exact inf_le_left.trans ((c.z.anti (Int.cast_le.2 h)).trans le_sup_left)
    · exact inf_le_right.trans ((c.z'.anti (Int.cast_le.2 (by omega))).trans le_sup_right)

namespace orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition
theorem filtration_decomp_from_step (F : orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition M I) {c : matrix_step_filtration_foundations.pair_with_step_bound M} {f : I → ℤ} (hz : ∀ n : ℤ, c.z.step n = F.E {k | n ≤ f k})
    (hz' : ∀ a A, (c.z'.step a).filter_structure_shift_lift_convexity (F.p A)) : F.homogeneous_eval_membership_relation c f := fun a => by
  constructor
  · rw [c.int.1, hz]; simp only [Int.ceil_le]
  · rw [c.pair_snd_has_int_bound.1]
    have h := filtration_step_compl c (-⌈a⌉)
    rw [hz, neg_neg] at h
    have e := compl_kernel_iff (fun _ => F.mem_submodule_iff_fixed) (F.proj_mem_submodule _) h (hz' _ _)
    have le : ∀ k, a ≤ -f k ↔ ⌈a⌉ ≤ -f k := fun k => by rw [Int.ceil_le, Int.cast_neg]
    simp only [le]
    exact le_antisymm (submodule_le_imp_sub_le fun w hw => proj_zero_implies_mem_closure (F.mem_submodule_iff_fixed.2 (F.central_proj_univ w)) ((e w).1 hw) (by tiles))
      (submodule_le_imp_sub_le fun w hw => (e w).2 (proj_zero_on_disjoint hw (by tiles)))
theorem sub_eq_meet_decomp (F : orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition M I) {S : M.Sub Unit} {m : I → ℤ} (hS : F.common_fixed_set m S) {A : ℤ → Set I}
    (h : ∀ k, S ⊓ F.E {l | m l = m k} = F.E (A (m k)) ⊓ F.E {l | m l = m k}) : S = F.E {k | k ∈ A (m k)} := by
  refine le_antisymm (submodule_le_imp_sub_le fun w hw => ?_) (F.closure_le_of_singletons fun k hk => le_trans ?_ ((h k).ge.trans inf_le_left))
  · rw [← F.central_proj_univ w, ← F.central_proj_partition m]
    refine Submodule.sum_mem _ fun n hn => ?_
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hn
    rw [Set.univ_inter]
    have : F.p {l | m l = m k} w ∈ submodule_of_sub (S ⊓ F.E {l | m l = m k}) := ⟨hS _ w hw, F.proj_mem_submodule _ w⟩
    rw [h, ← closure_inter_eq_inf] at this
    exact sub_unit_le_implies_mem (closure_monotone_central_idempotent_projection fun l hl => by rw [Set.mem_ofPred_eq, show m l = m k from hl.2]; exact hl.1) this
  · exact le_inf (closure_monotone_central_idempotent_projection (Set.singleton_subset_iff.2 hk)) (closure_monotone_central_idempotent_projection (Set.singleton_subset_iff.2 rfl))
theorem sub_le_of_all_pr_le (F : orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition M I) {S : M.Sub Unit} (h : ∀ k, S.filter_structure_shift_lift_convexity (F.pr k).1) (A : Set I) : S.filter_structure_shift_lift_convexity (F.p A) := by
  refine preserves_step_filtration.2 fun w hw => ?_
  simp only [p, P, AddSubmonoidClass.coe_finsetSum, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun k _ => ?_
  split_ifs
  exacts [preserves_step_filtration.1 (h k) w hw, Submodule.zero_mem _]
theorem P_singleton_eq_pr_central_idempotent_projection_2 (F : orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition M I) (k : I) : F.P {k} = F.pr k := by
  rw [P, Finset.sum_eq_single k (fun l _ hl => by simp [hl]) (by simp), ite_eq_left (Set.mem_singleton k)]

def finset_prod_x (F : orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition M I) (G : orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition M J) (h : ∀ k l, Commute (F.pr k) (G.pr l)) : orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition M (I × J) where
  pr q := F.pr q.1 * G.pr q.2
  idem q := by rw [(h q.1 q.2).symm.mul_mul_mul_comm, F.idem, G.idem]
  greedy_orthogonal_outside q q' hq := by
    rw [(h q'.1 q.2).symm.mul_mul_mul_comm]
    by_cases e : q.1 = q'.1
    · rw [G.greedy_orthogonal_outside _ _ fun e' => hq (Prod.ext e e'), mul_zero]
    · rw [F.greedy_orthogonal_outside _ _ e, zero_mul]
  sum := by rw [Fintype.sum_prod_type, ← Finset.sum_mul_sum, F.sum, G.sum, one_mul]
theorem prod_P_fst_eq (F : orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition M I) (G : orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition M J) (h) (A : Set I) : (F.finset_prod_x G h).P {q | q.1 ∈ A} = F.P A := by
  simp only [P, finset_prod_x, Fintype.sum_prod_type, Set.mem_ofPred_eq]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> simp [← Finset.mul_sum, G.sum]
theorem prod_P_snd_eq (F : orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition M I) (G : orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition M J) (h) (B : Set J) : (F.finset_prod_x G h).P {q | q.2 ∈ B} = G.P B := by
  simp only [P, finset_prod_x, Fintype.sum_prod_type_right, Set.mem_ofPred_eq]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> simp [← Finset.sum_mul, F.sum]

def telescope_indexed_family (Q : ℕ → M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra) (n : ℕ) (h₀ : Q 0 = 1) (hn : Q n = 0) (mul : ∀ i j, Q i * Q j = Q (max i j)) :
    orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition M (Fin n) where
  pr i := Q i - Q (i + 1)
  idem i := by simp [mul_sub, sub_mul, mul]
  greedy_orthogonal_outside i j h := by
    simp only [mul_sub, sub_mul, mul]
    rcases (Fin.val_ne_of_ne h).lt_or_gt with h | h
    · rw [max_eq_right h.le, max_eq_right h, max_eq_right (by omega), max_eq_right (by omega)]; simp
    · rw [max_eq_left h.le, max_eq_left (by omega), max_eq_left h, max_eq_left (by omega)]; simp
  sum := by rw [Fin.sum_univ_eq_sum_range (fun i => Q i - Q (i + 1)), Finset.sum_range_sub', h₀, hn, sub_zero]
theorem telescope_P_upper_set (Q : ℕ → M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra) (n : ℕ) (h₀ hn mul) (k : Fin n) :
    (telescope_indexed_family Q n h₀ hn mul).P {i | k ≤ i} = Q k := by
  simp only [P, telescope_indexed_family, Set.mem_ofPred_eq, Fin.le_def]
  have := Fin.sum_univ_eq_sum_range (fun i => if (k : ℕ) ≤ i then Q i - Q (i + 1) else 0) n
  rw [← Finset.sum_filter (s := Finset.range n),
    show (Finset.range n).filter ((k : ℕ) ≤ ·) = Finset.Ico (k : ℕ) n by ext; simp [and_comm],
    Finset.sum_Ico_eq_sub _ k.2.le, Finset.sum_range_sub', Finset.sum_range_sub', hn] at this
  convert this using 1
  abel
end orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition

theorem exists_spectral_decomp (p : ℕ) [Fact p.Prime] {α α' : M.F} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair α α') (t : ℝ) :
    ∃ (q : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra) (y : M.F), q * q = q ∧ (∀ w, w ∈ submodule_of_sub (α.step t) ↔ q.1 w = w) ∧
      (∀ w, w ∈ submodule_of_sub (y.step 0) ↔ q.1 w = 0) ∧ step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels α α' y ∧
      (∀ u u', step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair u u' → step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels u u' α → step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels u u' α' → step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels u u' y) ∧
      ∀ x, step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels α α' x → ∀ b, (x.step b).filter_structure_shift_lift_convexity q.1 := by
  let c := choose_valuation_data p h 0 (1 - t) 1
  obtain ⟨π, idem, -, -, im, -, -, keep⟩ := c.idempotent_decomposition_from_equivalence
  have st : ∀ x, step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels α α' x → ∀ b, (x.step b).filter_structure_shift_lift_convexity (π 1).1 := fun x hx b =>
    sub_mem_iff_le.2 ((keep _).1 (z_components_approximate_n h 0 (1 - t) 1 hx b) 1)
  have hR : c.R = 1 := (pairing_extension h (inverse_power_nonzero_probabilistic_independence_bounds_2 p 0) (1 - t) (1 * p ^ 0)).choose_spec.1.trans (by simp)
  have z₁ : c.z.step (0 + 1 : ℤ) = α.step t := by
    rw [z_component_formula, step_function_truncate, step_function_structure_entropy_decomposition_determinant.ceil_shift_step_eq, step_function_structure_entropy_decomposition_determinant.restrict_step_eq_ite, ite_eq_right (by norm_num), ite_eq_left (by norm_num)]
    simp
  have low := c.pair_snd_has_int_bound.2.1
  have hP : ∀ w, w ∈ submodule_of_sub (α.step t) ↔ (π 1).1 w = w := fun w => by
    rw [← mem_idempotent_sub_unit_iff (idem 1), im, ← z₁, show c.z'.step (-(1 : ℤ)) = ⊤ by simpa [hR] using low]
    simp
  have compl := filtration_step_compl c 0
  rw [z₁, neg_zero, Int.cast_zero] at compl
  exact ⟨π 1, c.z', idem 1, hP, compl_kernel_iff hP (fun w => (hP _).2 (LinearMap.congr_fun
    (congrArg Subtype.val (idem 1)) w)) compl (st _ (box_product_projection_bound h 0 (1 - t) 1).2 0), (box_product_projection_bound h 0 (1 - t) 1).2,
    fun u u' hu h₁ h₂ => (approximation_under_equivalence h 0 (1 - t) 1 hu h₁ h₂).2, st⟩

structure filtration_data_structure_submodule_filtration_floor_decomposition (e : matrix_step_filtration_foundations.pair_with_step_bound M) (α α' : M.F) (ϱ : ℕ) (Γ : Set ℝ) (I : Type) [Fintype I] extends orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition M I where
  m : I → ℤ
  a : I → ℝ
  m_leq_D_n : ∀ k, |m k| ≤ e.R
  action_closes_on_set : ∀ k, a k ∈ Set.Icc (-ϱ : ℝ) ϱ
  graded_component_as_intersection_projection : ∀ k, toorthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition.E {l | m l = m k} = meet_step_sub e (m k)
  step_bound_transfer : ∀ n S, step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level e.z e.z' S → S.map_algEndo (toorthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition.P {l | m l = n}) ≤ S
  le : ∀ s, toorthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition.E {k | s ≤ a k} ≤ (α.truncate_step ϱ).step s
  good : ∀ t ∈ Γ, toorthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition.E {k | t ≤ a k} = (α.truncate_step ϱ).step t
  upper_range_set_is_closed : ∀ x : M.F, step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels e.z e.z' x → step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels α α' x → ∀ t A, (x.step t).filter_structure_shift_lift_convexity (toorthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition.p A)

theorem exists_filtration_family (e : matrix_step_filtration_foundations.pair_with_step_bound M) : ∃ F : orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition M (Finset.Icc (-e.R : ℤ) e.R),
    (∀ k, F.E {k} = meet_step_sub e k) ∧ ∀ k S, step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level e.z e.z' S → S.filter_structure_shift_lift_convexity (F.pr k).1 := by
  obtain ⟨π, idem, greedy_orthogonal_outside, sum, im, -, -, keep⟩ := e.idempotent_decomposition_from_equivalence
  refine ⟨⟨fun k => π k, fun k => idem k, fun k l h => greedy_orthogonal_outside k l fun e => h (Subtype.ext e), ?_⟩, fun k => ?_,
    fun k S hS => sub_mem_iff_le.2 ((keep S).1 hS k)⟩
  · rw [Finset.sum_coe_sort _ π, sum]
  · rw [orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition.E, orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition.P_singleton_eq_pr_central_idempotent_projection_2]; exact im k

theorem approximation_existence_finite (p : ℕ) [Fact p.Prime] {α α' : M.F} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair α α') (ϱ : ℕ) :
    ∃ q : ℝ → M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra, (∀ t, matroid_structure_entropy_decomposition_determinant_2.Sub.map_algEndo (q t) ⊤ = (α.truncate_step ϱ).step t) ∧ (∀ t ≤ (-ϱ : ℝ), q t = 1) ∧
      (∀ s t, q s * q t = q (max s t)) ∧ (∀ x, step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels α α' x → ∀ t b, (x.step b).filter_structure_shift_lift_convexity (q t).1) ∧
      ∀ (e : matrix_step_filtration_foundations.pair_with_step_bound M) (u : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra), step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels e.z e.z' α → step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels e.z e.z' α' →
        (∀ S, step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level e.z e.z' S → S.filter_structure_shift_lift_convexity u.1) → ∀ t, Commute u (q t) := by
  choose q y idem im ker hy hy' st using exists_spectral_decomp p h
  have self : step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels α α' α := (h.step_decomposition_iff α).2 (zero_mem_congruence_set h)
  have comm : ∀ s t, Commute (q s) (q t) := fun s t =>
    commute_of_compl_invariant (idem t) (im t) (ker t) (st s α self t) (st s _ (hy t) 0)
  have mul : ∀ s t, s ≤ t → q s * q t = q t := fun s t hst => Subtype.ext (LinearMap.ext fun w =>
    (im s _).1 (sub_unit_le_implies_mem (α.anti hst) ((im t _).2 (LinearMap.congr_fun (congrArg Subtype.val (idem t)) w))))
  let q' : ℝ → M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra := fun t => if t ≤ -ϱ then 1 else if t ≤ ϱ then q t else 0
  have cases : ∀ t, q' t = 1 ∨ q' t = q t ∨ q' t = 0 := fun t => by simp only [q']; split_ifs <;> simp
  have mul' : ∀ s t, s ≤ t → q' s * q' t = q' t ∧ q' t * q' s = q' t := fun s t hst => by
    simp only [q']
    split_ifs <;> first | (exfalso; linarith) | simp [mul s t hst, (comm t s).eq]
  refine ⟨q', fun t => ?_, fun t ht => ite_eq_left ht, fun s t => ?_, fun x hx t b => ?_, fun e u h₁ h₂ hu t => ?_⟩
  · have one_minus_em_idempotent := (mul' t t le_rfl).1
    refine matroid_structure_entropy_decomposition_determinant_2.Sub.ext fun x => (mem_idempotent_sub_unit_iff one_minus_em_idempotent (w := x ())).trans ?_
    simp only [q', step_function_structure_entropy_decomposition_determinant.restrict_step_eq_ite, NNReal.coe_natCast]
    split_ifs
    · exact iff_of_true rfl trivial
    · exact (im t _).symm
    · exact eq_comm.trans mem_bot_sub_unit_to_submodule_iff.symm
  · rcases le_total s t with hst | hst
    · rw [max_eq_right hst, (mul' s t hst).1]
    · rw [max_eq_left hst, (mul' t s hst).2]
  · rcases cases t with e | e | e <;> rw [e]
    exacts [fun _ hw => hw, st t x hx b, fun _ _ => Submodule.zero_mem _]
  · rcases cases t with e' | e' | e' <;> rw [e']
    exacts [Commute.one_right u, commute_of_compl_invariant (idem t) (im t) (ker t) (hu _ (h₁ t))
      (hu _ (hy' t _ _ e.H_dominates_image h₁ h₂ 0)), Commute.zero_right u]

theorem finite_partition_of_step_family {q : ℝ → M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra} {ϱ : ℝ} (h_kernel_cond : 0 ≤ ϱ) (one : ∀ t ≤ -ϱ, q t = 1)
    (mul : ∀ s t, q s * q t = q (max s t)) {Γ : Set ℝ} (hΓ : (Γ ∩ Set.Icc (-ϱ) ϱ).Finite) :
    ∃ (n : ℕ) (G : orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition M (Fin n)) (t : Fin n → ℝ), (∀ i, t i ∈ Set.Icc (-ϱ) ϱ) ∧
      (∀ s ∈ Γ ∩ Set.Icc (-ϱ) ϱ, ∃ i, t i = s) ∧ (∀ i, G.P {j | t i ≤ t j} = q (t i)) ∧
      ∀ i, ∃ s s', G.pr i = q s - q s' ∨ G.pr i = q s := by
  classical
  obtain ⟨T, hT⟩ : ∃ T : Finset ℝ, T = insert (-ϱ) hΓ.toFinset := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : Fin T.card ↪o ℝ, Set.range t = T := ⟨_, T.range_orderEmbOfFin rfl⟩
  have mem : ∀ i, t i ∈ Set.Icc (-ϱ) ϱ := fun i => by
    have : t i ∈ insert (-ϱ) hΓ.toFinset := hT ▸ Finset.mem_coe.1 (ht ▸ Set.mem_range_self i)
    rcases Finset.mem_insert.1 this with e | e
    · rw [e]; exact Set.left_mem_Icc.2 (neg_le_self h_kernel_cond)
    · exact (hΓ.mem_toFinset.1 e).2
  have surj : ∀ s ∈ insert (-ϱ) hΓ.toFinset, ∃ i, t i = s := fun s hs =>
    show s ∈ Set.range t from ht ▸ Finset.mem_coe.2 (hT ▸ hs)
  obtain ⟨i₀, hi₀⟩ := surj _ (Finset.mem_insert_self _ _)
  let Q : ℕ → M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra := fun i => if h : i < T.card then q (t ⟨i, h⟩) else 0
  have h_val_lt_one_4 : ∀ i : Fin T.card, Q i = q (t i) := fun i => dite_eq_left i.2
  have h_zero_outside : ∀ i, ¬i < T.card → Q i = 0 := fun i hi => dite_eq_right hi
  have vandermonde_and_nonvanishing : Q 0 = 1 := (h_val_lt_one_4 ⟨0, i₀.pos⟩).trans (one _ (hi₀ ▸ t.monotone (Nat.zero_le _)))
  have h_mul_max : ∀ i j, Q i * Q j = Q (max i j) := fun i j => by
    by_cases hi : i < T.card
    · by_cases hj : j < T.card
      · rw [h_val_lt_one_4 ⟨i, hi⟩, h_val_lt_one_4 ⟨j, hj⟩, mul, ← t.monotone.map_max]; exact (h_val_lt_one_4 _).symm
      · rw [h_zero_outside j hj, h_zero_outside (max i j) (by omega), mul_zero]
    · rw [h_zero_outside i hi, h_zero_outside (max i j) (by omega), zero_mul]
  refine ⟨_, orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition.telescope_indexed_family Q T.card vandermonde_and_nonvanishing (h_zero_outside _ (lt_irrefl _)) h_mul_max, t, mem,
    fun s hs => surj s (Finset.mem_insert_of_mem (hΓ.mem_toFinset.2 hs)), fun i => ?_, fun i => ?_⟩
  · simp only [t.le_iff_le]
    rw [orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition.telescope_P_upper_set, h_val_lt_one_4]
  · by_cases hi : (i : ℕ) + 1 < T.card
    · exact ⟨_, _, .inl (congrArg₂ (· - ·) (h_val_lt_one_4 i) (h_val_lt_one_4 ⟨_, hi⟩))⟩
    · exact ⟨_, 0, .inr ((congrArg₂ (· - ·) (h_val_lt_one_4 i) (h_zero_outside _ hi)).trans (sub_zero _))⟩

theorem exists_gaussian_embedding (p : ℕ) [Fact p.Prime] {α α' : M.F} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair α α') (ϱ : ℕ) (e : matrix_step_filtration_foundations.pair_with_step_bound M)
    (h₁ : step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels e.z e.z' α) (h₂ : step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels e.z e.z' α') {Γ : Set ℝ} (hΓ : (Γ ∩ Set.Icc (-ϱ : ℝ) ϱ).Finite) :
    ∃ (I : Type) (_ : Fintype I), Nonempty (filtration_data_structure_submodule_filtration_floor_decomposition e α α' ϱ Γ I) := by
  obtain ⟨F, hF, hF'⟩ := exists_filtration_family e
  obtain ⟨q, im, one, mul, st, comm⟩ := approximation_existence_finite p h ϱ
  obtain ⟨n, G, t, mem, surj, hG, hG'⟩ := finite_partition_of_step_family ϱ.cast_nonneg one mul hΓ
  have h_commute_pr : ∀ k i, Commute (F.pr k) (G.pr i) := fun k i => by
    have c := comm e _ h₁ h₂ (hF' k)
    obtain ⟨s, s', e' | e'⟩ := hG' i <;> rw [e']
    exacts [(c s).sub_right (c s'), c s]
  have left := F.prod_P_fst_eq G h_commute_pr
  have right := F.prod_P_snd_eq G h_commute_pr
  have pr : ∀ k, (F.finset_prod_x G h_commute_pr).pr k = F.pr k.1 * G.pr k.2 := fun _ => rfl
  generalize F.finset_prod_x G h_commute_pr = H at left right pr
  have cut : ∀ i, H.E {k | t i ≤ t k.2} = (α.truncate_step ϱ).step (t i) := fun i => by
    rw [← im, ← hG, ← right]; rfl
  refine ⟨_, _, ⟨⟨H, fun k => k.1, fun k => t k.2, fun k => abs_le.2 (Finset.mem_Icc.1 k.1.2), fun k => mem _,
    fun k => ?_, fun n S hS => ?_, fun s => ?_, fun s hs => ?_, fun x hx hx' b => H.sub_le_of_all_pr_le fun k => ?_⟩⟩⟩
  · rw [← hF, orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition.E, orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition.E, ← left]
    simp only [Set.mem_singleton_iff, Subtype.ext_iff]
  · have := F.sub_le_of_all_pr_le (fun k => hF' k S hS) {l | (l : ℤ) = n}
    rw [orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition.p, ← left] at this
    exact sub_mem_iff_le.1 this
  · refine H.closure_le_of_singletons fun k hk => le_trans (orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition.closure_monotone_central_idempotent_projection ?_) ((cut k.2).le.trans ((α.truncate_step ϱ).anti hk))
    rintro l rfl
    exact le_refl (t l.2)
  · by_cases hs' : s ∈ Set.Icc (-ϱ : ℝ) ϱ
    · obtain ⟨i, rfl⟩ := surj s ⟨hs, hs'⟩
      exact cut i
    · rw [step_function_structure_entropy_decomposition_determinant.restrict_step_eq_ite, NNReal.coe_natCast]
      rcases not_and_or.1 hs' with h' | h'
      · rw [ite_eq_left (not_le.1 h').le]
        exact H.closure_full_set_is_top fun k => (not_le.1 h').le.trans (mem _).1
      · rw [ite_eq_right fun h'' => h' (h''.trans (neg_le_self ϱ.cast_nonneg)), ite_eq_right h']
        exact H.closure_empty_set_is_bot fun k hk => h' (le_trans hk (mem _).2)
  · have sq : ∀ s, ∀ w ∈ submodule_of_sub (x.step b), (q s).1 w ∈ submodule_of_sub (x.step b) := fun s => preserves_step_filtration.1 (st x hx' s b)
    refine preserves_step_filtration.2 fun w hw => pr k ▸ preserves_step_filtration.1 (hF' k.1 _ (hx b)) _ ?_
    obtain ⟨s, s', e' | e'⟩ := hG' k.2 <;> rw [e']
    exacts [Submodule.sub_mem _ (sq s w hw) (sq s' w hw), sq s w hw]
end entropy_decomposition_determinant.probabilistic_independence_bounds.submodule_filtration_floor_decomposition
