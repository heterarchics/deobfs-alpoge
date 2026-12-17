module

public import Proofs.indexed_extension_data
public import Proofs.index_agreement_congruence

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.step_function_valuation
variable {I I' : Finset Nat_index_type} {x x' : path_x Nat_index_type}

theorem renaming_symm_is_renaming {g : Equiv.Perm (coordinate_function_space Nat_index_type)} (hg : Renaming g I) : Renaming g.symm I := by
  have h1 : ∀ ω, sqrt_2 I (g.symm ω) ω := fun ω => (sqrt_2 I).symm (by simpa using hg.1 (g.symm ω))
  refine ⟨h1, fun ω ω' e => ?_⟩
  let η : coordinate_function_space Nat_index_type := fun n => if n ∈ I then g.symm ω' n else g.symm ω n
  have hη : setoid_ker_on_subset I η (g.symm ω') := nonzero_eval_subtype.agrees_on_finset_iff.2 fun n hn => ite_eq_left hn
  have hg' : g η = ω := funext fun n => by
    by_cases hn : n ∈ I
    · rw [nonzero_eval_subtype.agrees_on_finset_iff.1 (hg.2 _ _ hη) n hn, g.apply_symm_apply]
      exact (nonzero_eval_subtype.agrees_on_finset_iff.1 e n hn).symm
    · rw [nonzero_eval_subtype.agree_off_iff.1 (hg.1 η) n hn, ← nonzero_eval_subtype.agree_off_iff.1 (h1 ω) n hn]
      exact ite_eq_right hn
  rwa [← hg', g.symm_apply_apply]

theorem agreement_relations_complementary (I : Finset Nat_index_type) : setoid_ker_on_subset I ⊓ sqrt_2 I = ⊥ := by
  refine le_bot_iff.1 fun ω ω' e => funext fun n => ?_
  by_cases hn : n ∈ I
  exacts [nonzero_eval_subtype.agrees_on_finset_iff.1 e.1 n hn, nonzero_eval_subtype.agree_off_iff.1 e.2 n hn]

theorem step_function_construction (mono : Monotone x) (finite : (Set.range x).Finite)
    (left : ∀ t, 0 < t → ∃ ε > 0, ∀ s ∈ Set.Ioc (t - ε) t, x s = x t) (high : ∃ t, x t = ⊤)
    (pos : ∀ t, 0 < t → tree_node_tree_pullback_submodule.is_pull_family (x t) I) (neg : ∀ t ≤ 0, x t = ⊥) : is_valid_indexed_element I x := by
  have on : x.is_valid_path I :=
    { mono, finite, high, pos
      left := fun t => by
        rcases le_or_gt t 0 with ht | ht
        · exact ⟨1, one_pos, fun s hs => by rw [neg s (hs.2.trans ht), neg t ht]⟩
        · exact left t ht
      low := ⟨0, neg 0 le_rfl⟩
      neg := fun t ht => by rw [path_x.mv_to_adjoin, neg t ht, bot_sup_eq, agreement_relations_complementary] }
  exact ⟨⟨⟨I, on⟩, neg⟩, on⟩

theorem step_function_monotone_in_I (h : is_valid_indexed_element I x) (hI : I ⊆ I') : is_valid_indexed_element I' x := ⟨h.1, nonzero_eval_subtype.congruence_mono_index_renaming_agreement h.2 hI⟩

theorem zero_step_function (I : Finset Nat_index_type) : is_valid_indexed_element I path_x.zero_2 :=
  step_function_monotone_in_I ⟨⟨⟨∅, nonzero_eval_subtype.is_mono⟩, fun t ht => by rw [nonzero_eval_subtype.step_function_index_renaming_agreement, ite_eq_left ht]⟩, nonzero_eval_subtype.is_mono⟩
    (Finset.empty_subset I)

theorem step_function_scalar_mult_step_function_valuation_2 (h : is_valid_indexed_element I x) {y : ℝ} (hy : 0 < y) : is_valid_indexed_element I (x.loc_scale y) := by
  refine step_function_construction (fun s t hst => h.2.mono (div_le_div_of_nonneg_right hst hy.le))
    (h.2.finite.subset (by rintro _ ⟨t, rfl⟩; exact ⟨_, rfl⟩)) (fun t _ => ?_) ?_
    (fun t ht => h.2.pos _ (div_pos ht hy)) fun t ht => h.1.2 _ (div_nonpos_of_nonpos_of_nonneg ht hy.le)
  · obtain ⟨ε, hε, eq⟩ := h.2.left (t / y)
    refine ⟨ε * y, mul_pos hε hy, fun s hs => eq _ ⟨?_, div_le_div_of_nonneg_right hs.2 hy.le⟩⟩
    rw [lt_div_iff₀ hy, sub_mul, div_mul_cancel₀ t hy.ne']
    exact hs.1
  · obtain ⟨t, ht⟩ := h.2.high
    exact ⟨t * y, by rw [path_x.loc_scale, mul_div_cancel_right₀ t hy.ne', ht]⟩

theorem add_zero_identity_mixed_sub_approximation_convergence (x : path_x Nat_index_type) : truncated_shift x 0 = path_x.zero_2 := ite_eq_left le_rfl

theorem step_function_translation (h : is_valid_indexed_element I x) (y : ℝ) : is_valid_indexed_element I (truncated_shift x y) := by
  unfold truncated_shift
  split_ifs with hy
  exacts [zero_step_function I, step_function_scalar_mult_step_function_valuation_2 h (not_le.1 hy)]

theorem translation_preserves (h : x.shift_admissible_point) (y : ℝ) : (truncated_shift x y).shift_admissible_point :=
  let ⟨_, on⟩ := h.1
  (step_function_translation ⟨h, on⟩ y).1

private theorem step_function_add_same_I (h : is_valid_indexed_element I x) (h' : is_valid_indexed_element I x') : is_valid_indexed_element I (x.add x') := by
  have neg : ∀ t ≤ 0, x.add x' t = ⊥ := fun t ht => by simp [path_x.add, ht, h.1.2 t ht, h'.1.2 t ht]
  have pos : ∀ t, 0 < t → x.add x' t = x t ⊓ x' t := fun t ht => ite_eq_right ht.not_ge
  refine step_function_construction (fun s t hst => ?_) (((h.2.finite.image2 (· ⊓ ·) h'.2.finite).insert ⊥).subset ?_) (fun t ht => ?_)
    ?_ (fun t ht => (le_inf (h.2.pos t ht) (h'.2.pos t ht)).trans (pos t ht).ge) neg
  · rcases le_or_gt s 0 with hs | hs
    · rw [neg s hs]
      exact bot_le
    · rw [pos s hs, pos t (hs.trans_le hst)]
      exact inf_le_inf (h.2.mono hst) (h'.2.mono hst)
  · rintro _ ⟨t, rfl⟩
    rcases le_or_gt t 0 with ht | ht
    · exact .inl (neg t ht)
    · exact .inr ⟨_, ⟨t, rfl⟩, _, ⟨t, rfl⟩, (pos t ht).symm⟩
  · obtain ⟨a, ha, eq⟩ := h.2.left t
    obtain ⟨b, hb, eq'⟩ := h'.2.left t
    refine ⟨min t (min a b), by positivity, fun s hs => ?_⟩
    have of_target := hs.1
    simp only [sub_lt_comm, lt_min_iff] at of_target
    rw [pos s (by linarith [of_target.1]), pos t ht, eq s ⟨by linarith [of_target.2.1], hs.2⟩,
      eq' s ⟨by linarith [of_target.2.2], hs.2⟩]
  · obtain ⟨a, ha⟩ := h.2.high
    obtain ⟨b, hb⟩ := h'.2.high
    refine ⟨max 1 (max a b), ?_⟩
    rw [pos _ (one_pos.trans_le (le_max_left ..)), inf_eq_top_iff]
    exact ⟨top_le_iff.1 (ha ▸ h.2.mono ((le_max_left a b).trans (le_max_right ..))),
      top_le_iff.1 (hb ▸ h'.2.mono ((le_max_right a b).trans (le_max_right ..)))⟩

theorem step_function_add_union_I (h : is_valid_indexed_element I x) (h' : is_valid_indexed_element I' x') : is_valid_indexed_element (I ∪ I') (x.add x') :=
  step_function_add_same_I (step_function_monotone_in_I h Finset.subset_union_left) (step_function_monotone_in_I h' Finset.subset_union_right)

theorem step_function_rename_step_function_valuation_2 (h : is_valid_indexed_element I x) {g : Equiv.Perm (coordinate_function_space Nat_index_type)} (hg : Renaming g I) : is_valid_indexed_element I (x.move g) := by
  have on := nonzero_eval_subtype.move_preserves_mono h.2 hg (renaming_symm_is_renaming hg)
  refine ⟨⟨⟨I, on⟩, fun t ht => ?_⟩, on⟩
  rw [path_x.move, h.1.2 t ht]
  exact (nonzero_eval_subtype.move_order_equiv g).map_bot

theorem zero_add_identity (x : path_x Nat_index_type) : x.add path_x.zero_2 = x ∧ path_x.zero_2.add x = x := by
  constructor <;> funext t <;> rw [path_x.add, nonzero_eval_subtype.step_function_index_renaming_agreement] <;> split_ifs <;> simp

theorem move_zero_eq_zero (g : Equiv.Perm (coordinate_function_space Nat_index_type)) : (path_x.zero_2 : path_x Nat_index_type).move g = path_x.zero_2 := by
  funext t
  rw [path_x.move, nonzero_eval_subtype.step_function_index_renaming_agreement]
  split_ifs
  exacts [(nonzero_eval_subtype.move_order_equiv g).map_bot, (nonzero_eval_subtype.move_order_equiv g).map_top]

theorem translation_commutes_with_move (x : path_x Nat_index_type) (g : Equiv.Perm (coordinate_function_space Nat_index_type)) (y : ℝ) : truncated_shift (x.move g) y = (truncated_shift x y).move g := by
  unfold truncated_shift
  split_ifs
  exacts [(move_zero_eq_zero g).symm, rfl]

theorem scalar_mul_distributes_over_add (x x' : path_x Nat_index_type) (y : ℝ) : truncated_shift (x.add x') y = (truncated_shift x y).add (truncated_shift x' y) := by
  unfold truncated_shift
  split_ifs with hy
  · exact (zero_add_identity _).1.symm
  · funext t
    simp only [path_x.add, path_x.loc_scale, div_le_iff₀ (not_le.1 hy), zero_mul]

theorem coupling_reflexive (h : x.is_valid_path I) : path_x.comparable_admissible_path_inner_product I x x :=
  ⟨h, h, fun s t => (le_total s t).imp (fun l => sup_le_sup_right (h.mono l) _) fun l => sup_le_sup_right (h.mono l) _⟩

theorem nonneg_ultrafilter_limit_functionals_2 (I : Finset Nat_index_type) (Y : tree_node_tree_pullback_submodule Nat_index_type) : 0 ≤ entropy_entropy_decomposition_determinant I Y :=
  Finset.expect_nonneg fun _ _ => neg_nonneg.2 (Real.log_nonpos (by positivity) (mod_cast Finset.dens_le_one))

theorem self_inner_nonneg (I : Finset Nat_index_type) (x : path_x Nat_index_type) : 0 ≤ path_x.step_repr_inner_product_formula I x x :=
  intervalIntegral.integral_nonneg (nonneg_ultrafilter_limit_functionals_2 I _) fun _ _ => mul_self_nonneg _

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.step_function_valuation
