module

public import Proofs.indexed_norm_and_extensions
public import Proofs.agreement_on_index_sets

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.step_function_valuation
variable {I I' : Finset Nat_index_type} {x x' : path_x Nat_index_type}

theorem rename_symm_is_renaming {g : Equiv.Perm (coordinate_function_space Nat_index_type)} (hg : Renaming g I) : Renaming g.symm I := by
  classical
  have hoff (ω : coordinate_function_space Nat_index_type) n (hn : n ∉ I) : g.symm ω n = ω n := by
    simpa using (nonzero_eval_subtype.agree_outside_finset.1 (hg.1 (g.symm ω)) n hn).symm
  refine ⟨fun ω => nonzero_eval_subtype.agree_outside_finset.2 fun n hn => hoff ω n hn,
    fun ω ω' h => nonzero_eval_subtype.agree_on_finset.2 fun n hn => ?_⟩
  let η : coordinate_function_space Nat_index_type := fun m => if m ∈ I then g.symm ω' m else g.symm ω m
  have hη : g η = ω := funext fun m => by
    by_cases hm : m ∈ I
    · have h1 := nonzero_eval_subtype.agree_on_finset.1 (hg.2 η (g.symm ω')
        (nonzero_eval_subtype.agree_on_finset.2 fun k hk => by simp [η, hk])) m hm
      rw [h1, Equiv.apply_symm_apply, nonzero_eval_subtype.agree_on_finset.1 h m hm]
    · rw [nonzero_eval_subtype.agree_outside_finset.1 (hg.1 η) m hm]
      simp [η, hm, hoff ω m hm]
  rw [← show η = g.symm ω by simp [← hη]]
  simp [η, hn]

theorem step_function_criterion (mono : Monotone x) (finite : (Set.range x).Finite)
    (left : ∀ t, 0 < t → ∃ ε > 0, ∀ s ∈ Set.Ioc (t - ε) t, x s = x t) (high : ∃ t, x t = ⊤)
    (pos : ∀ t, 0 < t → tree_node_tree_pullback_submodule.is_pull_family (x t) I) (neg : ∀ t ≤ 0, x t = ⊥) : is_valid_indexed_element I x := by
  have hon : x.is_valid_path I := by
    refine ⟨mono, finite, fun t => ?_, ⟨0, neg 0 le_rfl⟩, high, pos, fun t ht => ?_⟩
    · rcases lt_or_ge 0 t with ht | ht
      · exact left t ht
      · exact ⟨1, one_pos, fun s hs => by rw [neg t ht, neg s (hs.2.trans ht)]⟩
    · classical
      refine (neg t ht).trans (le_antisymm bot_le fun a b hab => ?_)
      rw [path_x.for_large_Z_power, neg t ht, bot_sup_eq, Setoid.inf_iff_and, nonzero_eval_subtype.agree_on_finset, nonzero_eval_subtype.agree_outside_finset] at hab
      rw [Setoid.bot_def]
      exact funext fun n => if hn : n ∈ I then hab.1 n hn else hab.2 n hn
  exact ⟨⟨⟨I, hon⟩, neg⟩, hon⟩

theorem step_function_monotone_in_I (h : is_valid_indexed_element I x) (hI : I ⊆ I') : is_valid_indexed_element I' x := ⟨h.1, nonzero_eval_subtype.agree_on_subset_monotone h.2 hI⟩

theorem constant_is_step_function (I : Finset Nat_index_type) : is_valid_indexed_element I path_x.zero_2 :=
  ⟨⟨⟨∅, nonzero_eval_subtype.monotone_on_empty⟩, fun t ht => by simp [nonzero_eval_subtype.step_function_index_renaming_agreement, ht]⟩,
    nonzero_eval_subtype.agree_on_subset_monotone nonzero_eval_subtype.monotone_on_empty (Finset.empty_subset I)⟩

theorem step_function_scalar_mult_step_function_valuation_3 (h : is_valid_indexed_element I x) {y : ℝ} (hy : 0 < y) : is_valid_indexed_element I (x.scaling y) := by
  refine step_function_criterion (fun s t hst => h.2.mono (div_le_div_of_nonneg_right hst hy.le))
    (h.2.finite.subset (Set.range_comp_subset_range (· / y) x)) (fun t _ => ?_) ?_
    (fun t ht => h.2.pos _ (div_pos ht hy))
    (fun t ht => h.1.2 _ (div_nonpos_of_nonpos_of_nonneg ht hy.le))
  · obtain ⟨ε, hε, hc⟩ := h.2.left (t / y)
    refine ⟨ε * y, mul_pos hε hy, fun s hs => hc _ ⟨?_, div_le_div_of_nonneg_right hs.2 hy.le⟩⟩
    rw [sub_lt_comm, ← sub_div, div_lt_iff₀ hy]
    linarith [hs.1]
  · obtain ⟨t, ht⟩ := h.2.high
    exact ⟨t * y, by simp [path_x.scaling, hy.ne', ht]⟩

theorem eval_zero_eq_default (x : path_x Nat_index_type) : supported_smul x 0 = path_x.zero_2 := by simp [supported_smul]

theorem step_function_shift_step_function_valuation (h : is_valid_indexed_element I x) (y : ℝ) : is_valid_indexed_element I (supported_smul x y) := by
  unfold supported_smul; split_ifs with hy
  exacts [constant_is_step_function I, step_function_scalar_mult_step_function_valuation_3 h (not_le.1 hy)]

theorem step_function_shift_preserves_property (h : x.filtration_data_field_galois_approximation) (y : ℝ) : (supported_smul x y).filtration_data_field_galois_approximation :=
  let ⟨_, hI⟩ := h.1; (step_function_shift_step_function_valuation ⟨h, hI⟩ y).1

private theorem step_function_add (h : is_valid_indexed_element I x) (h' : is_valid_indexed_element I x') : is_valid_indexed_element I (x.add x') := by
  have e : x.add x' = fun t => x t ⊓ x' t := funext fun t => by
    unfold path_x.add; split_ifs with ht
    exacts [by simp [h.1.2 t ht, h'.1.2 t ht], rfl]
  rw [e]
  refine step_function_criterion (fun s t hst => inf_le_inf (h.2.mono hst) (h'.2.mono hst))
    ((h.2.finite.image2 (· ⊓ ·) h'.2.finite).subset ?_) (fun t _ => ?_) ?_
    (fun t ht => le_inf (h.2.pos t ht) (h'.2.pos t ht))
    (fun t ht => by simp [h.1.2 t ht, h'.1.2 t ht])
  · rintro _ ⟨t, rfl⟩; exact Set.mem_image2_of_mem ⟨t, rfl⟩ ⟨t, rfl⟩
  · obtain ⟨a, ha, hc⟩ := h.2.left t
    obtain ⟨b, hb, hc'⟩ := h'.2.left t
    refine ⟨min a b, lt_min ha hb, fun s hs => ?_⟩
    simp only [hc s ⟨by linarith [hs.1, min_le_left a b], hs.2⟩,
      hc' s ⟨by linarith [hs.1, min_le_right a b], hs.2⟩]
  · obtain ⟨a, ha⟩ := h.2.high
    obtain ⟨b, hb⟩ := h'.2.high
    exact ⟨max a b, eq_top_iff.2 (le_inf (ha.symm.trans_le (h.2.mono (le_max_left a b)))
      (hb.symm.trans_le (h'.2.mono (le_max_right a b))))⟩

theorem step_function_add_union_I (h : is_valid_indexed_element I x) (h' : is_valid_indexed_element I' x') : is_valid_indexed_element (I ∪ I') (x.add x') :=
  step_function_add (step_function_monotone_in_I h Finset.subset_union_left) (step_function_monotone_in_I h' Finset.subset_union_right)

theorem step_function_rename_step_function_valuation_3 (h : is_valid_indexed_element I x) {g : Equiv.Perm (coordinate_function_space Nat_index_type)} (hg : Renaming g I) :
    is_valid_indexed_element I (x.move g) := by
  have hon := nonzero_eval_subtype.move_preserves_monotone_property h.2 hg (rename_symm_is_renaming hg)
  refine ⟨⟨⟨I, hon⟩, fun t ht => ?_⟩, hon⟩
  show nonzero_eval_subtype.move_order_equiv g (x t) = ⊥
  rw [h.1.2 t ht, map_bot]

theorem zero_path_is_additive_identity (x : path_x Nat_index_type) : x.add path_x.zero_2 = x ∧ path_x.zero_2.add x = x := by
  constructor <;> funext t <;> unfold path_x.add <;> split_ifs <;> simp [nonzero_eval_subtype.step_function_index_renaming_agreement, *]

theorem move_zero_fixed (g : Equiv.Perm (coordinate_function_space Nat_index_type)) : (path_x.zero_2 : path_x Nat_index_type).move g = path_x.zero_2 := by
  funext t
  show nonzero_eval_subtype.move_order_equiv g _ = _
  rw [nonzero_eval_subtype.step_function_index_renaming_agreement]
  split_ifs <;> simp

theorem move_commutes_with_eval (x : path_x Nat_index_type) (g : Equiv.Perm (coordinate_function_space Nat_index_type)) (y : ℝ) :
    supported_smul (x.move g) y = (supported_smul x y).move g := by
  unfold supported_smul; split_ifs
  exacts [(move_zero_fixed g).symm, rfl]

theorem smul_add_distributes (x x' : path_x Nat_index_type) (y : ℝ) : supported_smul (x.add x') y = (supported_smul x y).add (supported_smul x' y) := by
  unfold supported_smul; split_ifs with hy
  · exact (zero_path_is_additive_identity _).1.symm
  · funext t
    simp [path_x.add, path_x.scaling, div_le_iff₀ (not_le.1 hy)]

theorem implies_refl_public (h : x.is_valid_path I) : path_x.comparable_admissible_path_inner_product I x x :=
  ⟨h, h, fun s t => (le_total s t).imp (fun hst => sup_le_sup_right (h.mono hst) _)
    (fun height_one_spectrum_of_maximal => sup_le_sup_right (h.mono height_one_spectrum_of_maximal) _)⟩

theorem self_inner_nonneg (I : Finset Nat_index_type) (x : path_x Nat_index_type) : 0 ≤ path_x.pairing_formula_via_coefficients I x x := by
  refine intervalIntegral.integral_nonneg (Finset.expect_nonneg fun a _ => ?_)
    fun _ _ => mul_self_nonneg _
  exact neg_nonneg.2 (Real.log_nonpos (by positivity) (by exact_mod_cast Finset.dens_le_one))

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.step_function_valuation
