module
public import Proofs.bit_decode_coordinate_bounds
public import Proofs.tree_distance_bound

@[expose] public section

open MeasureTheory Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.approximation_probability_convergence
open path_x gl_index_type
set_option warn.classDefReducibility false

section valuation_linear_combination_transcendence
variable {N N' : Type} [class_with_size_at_least_two N] [DecidableEq N] [class_with_size_at_least_two N'] [DecidableEq N'] {I : Finset N}
  {J : Finset N'} {x : path_x N} {A A' : coordinate_function_space N' → coordinate_function_space N}

def setoid_comap_def (A : coordinate_function_space N' → coordinate_function_space N) (x : path_x N) : path_x N' := step_indicator_diff_orthogonal_pair_lattice_steps fun t => Setoid.comap A (x t)

omit [DecidableEq N] [DecidableEq N'] in
theorem sub_comap_mono (A : coordinate_function_space N' → coordinate_function_space N) : Monotone (Setoid.comap A : tree_node_tree_pullback_submodule N → tree_node_tree_pullback_submodule N') :=
  fun _ _ h _ _ hab => h hab

private theorem setoid_eq_iff_agree_on_finset {M : Type} [class_with_size_at_least_two M] {K : Finset M} {u v : coordinate_function_space M} :
    rescaled_eta K u v ↔ (fun n : K => u n) = fun n : K => v n := Iff.rfl

omit [DecidableEq N] [DecidableEq N'] in
private theorem setoid_comap_top_is_top (A : coordinate_function_space N' → coordinate_function_space N) : Setoid.comap A (⊤ : tree_node_tree_pullback_submodule N) = ⊤ :=
  eq_top_iff.2 fun _ _ _ => trivial

omit [DecidableEq N] [DecidableEq N'] in
private theorem filtration_comap_eq {t : ℝ} (ht : 0 < t) : setoid_comap_def A x t = Setoid.comap A (x t) :=
  apply_eq_x _ ht

omit [DecidableEq N] in
theorem move_preserves_membership_and_nontrivial (h : x.is_valid_path I) (hA : rescaled_eta J ≤ Setoid.comap A (rescaled_eta I)) :
    (setoid_comap_def A x).filtration_data_field_galois_approximation ∧ (setoid_comap_def A x).is_valid_path J :=
  properties_approximation_probability_convergence_2 ((sub_comap_mono A).comp h.mono)
    ((h.finite.image _).subset (Set.range_comp (Setoid.comap A) x).le)
    (fun t => (h.left t).imp fun _ ⟨hε, hs⟩ =>
      ⟨hε, fun s hs' => congrArg (Setoid.comap A) (hs s hs')⟩)
    (h.high.imp fun _ ht => (congrArg _ ht).trans (setoid_comap_top_is_top A))
    fun t ht => hA.trans (sub_comap_mono A (h.pos t ht))

theorem embed_extract (I : Finset N) (b : (n : I) → Fin (class_with_size_at_least_two.size (n : N))) :
    (fun n : I => extend_fin_fun I b n) = b := by
  funext n
  simp [extend_fin_fun]

theorem encode_iff_eq {ω : coordinate_function_space N} {b : (n : I) → Fin (class_with_size_at_least_two.size (n : N))} :
    rescaled_eta I ω (extend_fin_fun I b) ↔ (fun n : I => ω n) = b := by
  rw [setoid_eq_iff_agree_on_finset, embed_extract]

theorem fin_enum_roundtrip (I : Finset N) (ω : coordinate_function_space N) : rescaled_eta I ω (extend_fin_fun I fun n => ω n) :=
  encode_iff_eq.2 rfl

omit [DecidableEq N] in
theorem entropy_comap_eq_quotient_image (J : Finset N') (A : coordinate_function_space N' → coordinate_function_space N) (Y : tree_node_tree_pullback_submodule N) :
    main_entropy_bound_existence J (Setoid.comap A Y) = H fun a => Quotient.mk Y (A (extend_fin_fun J a)) :=
  (eq_quotient_mk J _).trans (entropy_eq_under_bijection fun _ _ => by
    simp only [Quotient.eq]
    rfl)

omit [DecidableEq N] in
theorem entropy_difference_as_join (J : Finset N') (A A' : coordinate_function_space N' → coordinate_function_space N) (Y : tree_node_tree_pullback_submodule N) :
    main_entropy_bound_existence J (Setoid.comap A Y ⊓ Setoid.comap A' Y) - main_entropy_bound_existence J (Setoid.comap A' Y) =
      conditional_entropy_finite_probability_entropy (fun a => Quotient.mk Y (A (extend_fin_fun J a))) fun a => Quotient.mk Y (A' (extend_fin_fun J a)) := by
  rw [entropy_comap_eq_quotient_image J A' Y, eq_quotient_mk, conditional_entropy_finite_probability_entropy]
  congr 1
  exact entropy_eq_under_bijection fun _ _ => by
    simp only [Prod.ext_iff, Quotient.eq]
    rfl

theorem comap_entropy_continuity (I : Finset N) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ (J : Finset N')
    (A A' : coordinate_function_space N' → coordinate_function_space N) (Y : tree_node_tree_pullback_submodule N), Y.is_pull_family I → approx_probability J (fun ω => ¬ rescaled_eta I (A ω) (A' ω)) ≤ δ →
      distance_p1X_2L J (Setoid.comap A Y) (Setoid.comap A' Y) ≤ ε := by
  classical
  obtain ⟨δ, hδ, hF⟩ := entropy_continuity_epsilon_delta (Fintype.card ((n : I) → Fin (class_with_size_at_least_two.size (n : N))))
    (pow_pos (half_pos hε) 2)
  refine ⟨δ, hδ, fun J A A' Y hY hp => ?_⟩
  have key : ∀ B B' : coordinate_function_space N' → coordinate_function_space N, approx_probability J (fun ω => ¬ rescaled_eta I (B ω) (B' ω)) ≤ δ →
      √(main_entropy_bound_existence J (Setoid.comap B Y ⊓ Setoid.comap B' Y) - main_entropy_bound_existence J (Setoid.comap B' Y)) ≤ ε / 2 := by
    intro B B' hB
    rw [entropy_difference_as_join, Real.sqrt_le_left (half_pos hε).le]
    exact (hF _ _ (Finset.univ.image fun b => Quotient.mk Y (extend_fin_fun I b))
      (Finset.card_image_le.trans_eq Finset.card_univ)
      (fun a => Finset.mem_image.2 ⟨fun n : I => B (extend_fin_fun J a) n, Finset.mem_univ _,
        (Quotient.sound (hY (fin_enum_roundtrip I _))).symm⟩)
      ((entropy_monotone_in_event fun _ h hf => h (Quotient.sound (hY hf))).trans hB))
  have h2 := key A' A ((probability_congr fun _ => not_congr ⟨(rescaled_eta I).symm, (rescaled_eta I).symm⟩).trans_le hp)
  rw [inf_comm] at h2
  unfold distance_p1X_2L
  linarith [key A A' hp]

theorem move_continuity (m : mass_distribution_structure_entropy_decomposition_determinant_3 N') (h : x.is_valid_path I) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (J : Finset N') (A A' : coordinate_function_space N' → coordinate_function_space N),
      rescaled_eta J ≤ Setoid.comap A (rescaled_eta I) → rescaled_eta J ≤ Setoid.comap A' (rescaled_eta I) →
      approx_probability J (fun ω => ¬ rescaled_eta I (A ω) (A' ω)) ≤ δ →
      dist (m.F (setoid_comap_def A x)) (m.F (setoid_comap_def A' x)) ≤ ε := by
  obtain ⟨t₀, ht₀⟩ := h.high
  have hT : (0 : ℝ) < max t₀ 1 := lt_max_of_lt_right one_pos
  obtain ⟨δ, hδ, hg⟩ := comap_entropy_continuity (N' := N') I (div_pos hε hT)
  refine ⟨δ, hδ, fun J A A' hA hA' hp => ?_⟩
  obtain ⟨c, o⟩ := move_preserves_membership_and_nontrivial h hA
  obtain ⟨c', o'⟩ := move_preserves_membership_and_nontrivial h hA'
  refine (dist_bound_by_tail_epsilon m (T := max t₀ 1) (ε := ε / max t₀ 1) c c' o o' hT.le (fun t ht => ?_)
    fun t ht => ?_).trans_eq (by field_simp)
  · simp only [filtration_comap_eq (hT.trans ht), setoid_comap_top_is_top,
      top_unique (ht₀.symm.trans_le (h.mono ((le_max_left _ _).trans ht.le)))]
  · simp only [filtration_comap_eq ht]
    exact hg J A A' (x t) (h.pos t ht) hp

omit [DecidableEq N] [DecidableEq N'] in
theorem move_perm_composition (A : coordinate_function_space N' → coordinate_function_space N) (g : Equiv.Perm (coordinate_function_space N')) (x : path_x N) :
    (setoid_comap_def A x).move g = setoid_comap_def (A ∘ g.symm) x := by
  funext t
  by_cases ht : t ≤ 0
  · simp only [path_x.move, setoid_comap_def, step_indicator_diff_orthogonal_pair_lattice_steps, ite_eq_left ht]
    exact eq_bot_iff.2 fun a b h => g.symm.injective h
  · simp only [path_x.move, setoid_comap_def, step_indicator_diff_orthogonal_pair_lattice_steps, ite_eq_right ht]
    rfl

theorem comap_entropy_log_bound (J : Finset N') (A : coordinate_function_space N' → coordinate_function_space N) {Y : tree_node_tree_pullback_submodule N} (hY : Y.is_pull_family I) :
    main_entropy_bound_existence J (Setoid.comap A Y) ≤ Real.log (Fintype.card ((n : I) → Fin (class_with_size_at_least_two.size (n : N)))) := by
  rw [entropy_comap_eq_quotient_image]
  exact (entropy_monotone_under_factor_finite_probability_entropy (Z := fun a => fun n : I => A (extend_fin_fun J a) n)
    fun a a' h => Quotient.sound (hY h)).trans (entropy_upper_bound_log_card _)

theorem cross_entropy_integral_formula (hx : x.filtration_data_field_galois_approximation) (h : x.is_valid_path I) {x' : path_x N} (hx' : x'.filtration_data_field_galois_approximation) (h' : x'.is_valid_path I)
    {L : ℝ} (hL : ∀ t, 0 < t → main_entropy_bound_existence I (x t) ≤ L) :
    pairing_formula_via_coefficients I x x' = ∫ r in Set.Ioc 0 L, sSup (gen_set_at_j I x r) * sSup (gen_set_at_j I x' r) := by
  have off : ∀ M, ∀ r ∈ Set.Ioc 0 M \ Set.Ioc 0 (min L (main_entropy_bound_existence I (rescaled_eta I))),
      sSup (gen_set_at_j I x r) * sSup (gen_set_at_j I x' r) = 0 := fun M r hr => by
    rw [Set.eq_empty_of_forall_notMem (s := gen_set_at_j I x r) fun t ⟨ht, monic_root_height_bound⟩ => hr.2 ⟨hr.1.1,
      le_min (monic_root_height_bound.trans (hL t ht)) (monic_root_height_bound.trans (antitone_in_Y I (h.pos t ht)))⟩, Real.sSup_empty, zero_mul]
  rw [pairing_formula_via_coefficients, intervalIntegral.integral_of_le (weight_nonneg_entropy_decomposition_determinant _ _)]
  calc _ = ∫ r in Set.Ioc 0 (main_entropy_bound_existence I (rescaled_eta I)), sSup (gen_set_at_j I x r) * sSup (gen_set_at_j I x' r) :=
        setIntegral_congr_fun measurableSet_Ioc fun r hr => by
          simp only [eq_sSup hx h hr.1, eq_sSup hx' h' hr.1]
    _ = _ := by
      rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc
          (Set.Ioc_subset_Ioc_right (min_le_right _ _)) (off _),
        setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc
          (Set.Ioc_subset_Ioc_right (min_le_left _ _)) (off _)]

theorem sup_level_antitone (h : x.is_valid_path I) :
    AntitoneOn (fun r => sSup (gen_set_at_j I x r)) (Set.Ioi 0) := by
  intro r hr r' _ hrr'
  dsimp only
  rcases (gen_set_at_j I x r').eq_empty_or_nonempty with e | e
  · rw [e, Real.sSup_empty]
    exact sSup_nonneg_2 r
  · exact csSup_le_csSup (bdd_above_approximation_probability_convergence h hr) e fun t ht => ⟨ht.1, hrr'.trans ht.2⟩

theorem sup_level_bound_by_top (h : Monotone x) {T : ℝ} (h₀ : 0 ≤ T) (hT : x T = ⊤) {r : ℝ} (hr : 0 < r) :
    sSup (gen_set_at_j I x r) ≤ T :=
  Real.sSup_le (fun _ ht => mem_bounded_by_top h hT hr ht) h₀

private def perm_extend_by_identity (J : Finset N') (e : Equiv.Perm ((n : J) → Fin (class_with_size_at_least_two.size (n : N')))) :
    Equiv.Perm (coordinate_function_space N') where
  toFun ω n := if hn : n ∈ J then e (fun m : J => ω m) ⟨n, hn⟩ else ω n
  invFun ω n := if hn : n ∈ J then e.symm (fun m : J => ω m) ⟨n, hn⟩ else ω n
  left_inv ω := funext fun n => by by_cases hn : n ∈ J <;> simp [hn]
  right_inv ω := funext fun n => by by_cases hn : n ∈ J <;> simp [hn]

private theorem perm_extend_restrict (e : Equiv.Perm ((n : J) → Fin (class_with_size_at_least_two.size (n : N'))))
    (ω : coordinate_function_space N') :
    (fun m : J => perm_extend_by_identity J e ω m) = e fun m : J => ω m := funext fun m => dite_eq_left m.2

theorem renaming_entropy_bound (A : coordinate_function_space N' → coordinate_function_space N) (hA' : rescaled_eta J ≤ Setoid.comap A' (rescaled_eta I)) :
    ∃ h, Renaming h J ∧ approx_probability J (fun ω => ¬ rescaled_eta I (A ω) (A' (h.symm ω))) ≤
      ∑ b : (n : I) → Fin (class_with_size_at_least_two.size (n : N)),
        |probability_x (fun a => (fun n : I => A (extend_fin_fun J a) n) = b) -
          probability_x fun a => (fun n : I => A' (extend_fin_fun J a) n) = b| := by
  obtain ⟨e, he⟩ := exists_permutation_bounding_disagreement (fun a => fun n : I => A (extend_fin_fun J a) n)
    fun a => fun n : I => A' (extend_fin_fun J a) n
  refine ⟨perm_extend_by_identity J e.symm, ⟨fun ω => nonzero_eval_subtype.agree_outside_finset.2 fun n hn => dite_eq_right hn, fun ω ω' hω =>
    setoid_eq_iff_agree_on_finset.2 (by rw [perm_extend_restrict, perm_extend_restrict, setoid_eq_iff_agree_on_finset.1 hω])⟩,
    (probability_congr fun a => ?_).trans_le he⟩
  have h1 : rescaled_eta I (A' ((perm_extend_by_identity J e.symm).symm (extend_fin_fun J a))) (A' (extend_fin_fun J (e a))) :=
    hA' (encode_iff_eq.2 ((perm_extend_restrict e _).trans (congrArg e (embed_extract J a))))
  dsimp only
  rw [setoid_eq_iff_agree_on_finset, setoid_eq_iff_agree_on_finset.1 h1, eq_comm]

private theorem renaming_encode_equiv {g : Equiv.Perm (coordinate_function_space N)} (hg : Renaming g I) (u : coordinate_function_space N)
    (b : (n : I) → Fin (class_with_size_at_least_two.size (n : N))) :
    (fun n : I => g.symm u n) = b ↔ (fun n : I => u n) = fun n : I => g (extend_fin_fun I b) n := by
  have key : ∀ v : coordinate_function_space N, (fun n : I => v n) = fun n : I => g (extend_fin_fun I fun n : I => g.symm v n) n :=
    fun v => by
      have := hg.2 _ _ (fin_enum_roundtrip I (g.symm v))
      rwa [Equiv.apply_symm_apply] at this
  have inj : Function.Injective fun c => fun n : I => g (extend_fin_fun I c) n :=
    Finite.injective_iff_surjective.2 fun d => ⟨_, (key _).symm.trans (embed_extract I d)⟩
  exact ⟨fun hb => hb ▸ key u, fun hu => inj ((key u).symm.trans hu)⟩
end valuation_linear_combination_transcendence

variable {I : Finset pair_index_type_entropy_decomposition_determinant} {x x' : path_x pair_index_type_entropy_decomposition_determinant}

theorem pull_equals_approx (k : ℕ) (x : path_x pair_index_type_entropy_decomposition_determinant) : x.pull k = setoid_comap_def (pair_index_type_entropy_decomposition_determinant.approx k) x := rfl

theorem pull_preserves_properties_admissible_path_inner_product (k : ℕ) (h : x.is_valid_path I) : (x.pull k).filtration_data_field_galois_approximation ∧ (x.pull k).is_valid_path (pair_index_type_entropy_decomposition_determinant.function_from_p k I) :=
  move_preserves_membership_and_nontrivial h (approx_index_set_covers_measure subset_rfl)

theorem approx_eq_prob_converges_to_inverse_card (I : Finset pair_index_type_entropy_decomposition_determinant) (b : (n : I) → Fin (class_with_size_at_least_two.size (n : pair_index_type_entropy_decomposition_determinant))) :
    Tendsto (fun k => probability_x fun a => (fun n : I => pair_index_type_entropy_decomposition_determinant.approx k (extend_fin_fun (pair_index_type_entropy_decomposition_determinant.function_from_p k I) a) n) = b)
      atTop (𝓝 (1 / Fintype.card ((n : I) → Fin (class_with_size_at_least_two.size (n : pair_index_type_entropy_decomposition_determinant))))) := by
  simpa only [approx_probability, encode_iff_eq] using approx_measure_tendsto_uniform I (extend_fin_fun I b)

theorem renamed_approx_eq_prob_converges_to_inverse_card {g : Equiv.Perm (coordinate_function_space pair_index_type_entropy_decomposition_determinant)} (hg : Renaming g I)
    (b : (n : I) → Fin (class_with_size_at_least_two.size (n : pair_index_type_entropy_decomposition_determinant))) :
    Tendsto (fun k => probability_x fun a =>
        (fun n : I => g.symm (pair_index_type_entropy_decomposition_determinant.approx k (extend_fin_fun (pair_index_type_entropy_decomposition_determinant.function_from_p k I) a)) n) = b)
      atTop (𝓝 (1 / Fintype.card ((n : I) → Fin (class_with_size_at_least_two.size (n : pair_index_type_entropy_decomposition_determinant))))) :=
  (approx_eq_prob_converges_to_inverse_card I fun n : I => g (extend_fin_fun I b) n).congr fun _ =>
    probability_congr fun _ => (renaming_encode_equiv hg _ b).symm

theorem entropy_of_comap_approx_converges {Y : tree_node_tree_pullback_submodule pair_index_type_entropy_decomposition_determinant} (hY : Y.is_pull_family I) :
    Tendsto (fun k => main_entropy_bound_existence (pair_index_type_entropy_decomposition_determinant.function_from_p k I) (Setoid.comap (pair_index_type_entropy_decomposition_determinant.approx k) Y)) atTop
      (𝓝 (main_entropy_bound_existence I Y)) := by
  rw [eq_quotient_mk]
  refine (entropy_continuity_under_uniform_convergence (fun k (a : (n : pair_index_type_entropy_decomposition_determinant.function_from_p k I) → Fin (class_with_size_at_least_two.size (n : Nat_index_type))) =>
    fun n : I => pair_index_type_entropy_decomposition_determinant.approx k (extend_fin_fun (pair_index_type_entropy_decomposition_determinant.function_from_p k I) a) n) (approx_eq_prob_converges_to_inverse_card I)
    fun b => Quotient.mk Y (extend_fin_fun I b)).congr fun k => ?_
  rw [entropy_comap_eq_quotient_image]
  exact congrArg H <| funext fun _ => (Quotient.sound (hY (fin_enum_roundtrip I _))).symm

theorem measure_stabilizes_for_non_range_point (h : x.is_valid_path I) {r : ℝ} (hr : r ∉ main_entropy_bound_existence I '' Set.range x) :
    ∀ᶠ k in atTop, gen_set_at_j (pair_index_type_entropy_decomposition_determinant.function_from_p k I) (x.pull k) r = gen_set_at_j I x r := by
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ Y ∈ Set.range x ∩ {Y | tree_node_tree_pullback_submodule.is_pull_family Y I}, ∀ᶠ k in atTop,
      (r ≤ main_entropy_bound_existence (pair_index_type_entropy_decomposition_determinant.function_from_p k I) (Setoid.comap (pair_index_type_entropy_decomposition_determinant.approx k) Y) ↔ r ≤ main_entropy_bound_existence I Y) := by
    rintro Y ⟨⟨t, rfl⟩, hY⟩
    rcases lt_or_gt_of_ne (fun e => hr ⟨x t, ⟨t, rfl⟩, e.symm⟩ : r ≠ main_entropy_bound_existence I (x t)) with hl | hl
    · exact ((entropy_of_comap_approx_converges hY).eventually (lt_mem_nhds hl)).mono fun k hk =>
        iff_of_true hk.le hl.le
    · exact ((entropy_of_comap_approx_converges hY).eventually (gt_mem_nhds hl)).mono fun k hk =>
        iff_of_false hk.not_ge hl.not_ge
  refine ((Filter.eventually_all_finite (h.finite.inter_of_left _)).2 homogeneous_form_eval_diophantine_approximation_main_2).mono fun k hk =>
    Set.ext fun t => ?_
  simp only [gen_set_at_j, Set.mem_ofPred_eq]
  refine and_congr_right fun ht => ?_
  rw [pull_equals_approx, filtration_comap_eq ht]
  exact hk _ ⟨⟨t, rfl⟩, h.pos t ht⟩

theorem exists_common_top_time (h : x.is_valid_path I) (h' : x'.is_valid_path I) : ∃ T, 0 < T ∧ x T = ⊤ ∧ x' T = ⊤ := by
  obtain ⟨⟨t, ht⟩, ⟨t', ht'⟩⟩ := And.intro h.high h'.high
  exact ⟨max (max t t') 1, lt_max_of_lt_right one_pos,
    top_unique (ht.symm.trans_le (h.mono (by simp))),
    top_unique (ht'.symm.trans_le (h'.mono (by simp)))⟩

theorem relation_tendsto_limit (hx : x.filtration_data_field_galois_approximation) (hx' : x'.filtration_data_field_galois_approximation) (h : x.is_valid_path I) (h' : x'.is_valid_path I) :
    Tendsto (fun k => pairing_formula_via_coefficients (pair_index_type_entropy_decomposition_determinant.function_from_p k I) (x.pull k) (x'.pull k)) atTop
      (𝓝 (pairing_formula_via_coefficients I x x')) := by
  obtain ⟨T, hT, h_prod_ne_zero, h_x'_mem⟩ := exists_common_top_time h h'
  set L := Real.log (Fintype.card ((n : I) → Fin (class_with_size_at_least_two.size (n : pair_index_type_entropy_decomposition_determinant))))
  have top : ∀ {y : path_x pair_index_type_entropy_decomposition_determinant}, y.is_valid_path I → y T = ⊤ → ∀ k r, 0 < r →
      ‖sSup (gen_set_at_j (pair_index_type_entropy_decomposition_determinant.function_from_p k I) (y.pull k) r)‖ ≤ T := fun hy hyT k r hr => by
    rw [Real.norm_of_nonneg (sSup_nonneg_2 r)]
    exact sup_level_bound_by_top (pull_preserves_properties_admissible_path_inner_product k hy).2.mono hT.le
      (by rw [pull_equals_approx, filtration_comap_eq hT, hyT, setoid_comap_top_is_top]) hr
  have measurable_coe_x : ∀ {y : path_x Nat_index_type} {J : Finset Nat_index_type}, y.is_valid_path J →
      AEMeasurable (fun r => sSup (gen_set_at_j J y r)) (volume.restrict (Set.Ioc 0 L)) := fun hy =>
    aemeasurable_restrict_of_antitoneOn measurableSet_Ioc
      ((sup_level_antitone hy).mono Set.Ioc_subset_Ioi_self)
  rw [cross_entropy_integral_formula hx h hx' h' (L := L) fun t ht => comap_entropy_log_bound I id (h.pos t ht)]
  refine Tendsto.congr (fun k => (cross_entropy_integral_formula (pull_preserves_properties_admissible_path_inner_product k h).1 (pull_preserves_properties_admissible_path_inner_product k h).2
    (pull_preserves_properties_admissible_path_inner_product k h').1 (pull_preserves_properties_admissible_path_inner_product k h').2 (L := L) fun t ht => ?_).symm) ?_
  · rw [pull_equals_approx, filtration_comap_eq ht]
    exact comap_entropy_log_bound _ _ (h.pos t ht)
  refine tendsto_integral_of_dominated_convergence (fun _ => T * T)
    (fun k => ((measurable_coe_x (pull_preserves_properties_admissible_path_inner_product k h).2).mul (measurable_coe_x (pull_preserves_properties_admissible_path_inner_product k h').2)).aestronglyMeasurable)
    (integrable_const _) (fun k => ?_) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    rw [norm_mul]
    exact mul_le_mul (top h h_prod_ne_zero k r hr.1) (top h' h_x'_mem k r hr.1) (norm_nonneg _) hT.le
  · filter_upwards [ae_restrict_of_ae (((h.finite.image (main_entropy_bound_existence I)).union
      (h'.finite.image (main_entropy_bound_existence I))).countable.ae_notMem volume)] with r hr
    exact tendsto_const_nhds.congr' (((measure_stabilizes_for_non_range_point h fun e => hr (Or.inl e)).and
      (measure_stabilizes_for_non_range_point h' fun e => hr (Or.inr e))).mono fun k hk => by
        simp only [hk.1, hk.2])

theorem renaming_lifts_with_vanishing_discrepancy {g : Equiv.Perm (coordinate_function_space pair_index_type_entropy_decomposition_determinant)} (hg : Renaming g I) :
    ∃ h : ℕ → Equiv.Perm (coordinate_function_space Nat_index_type), (∀ k, Renaming (h k) (pair_index_type_entropy_decomposition_determinant.function_from_p k I)) ∧
      Tendsto (fun k => approx_probability (pair_index_type_entropy_decomposition_determinant.function_from_p k I) fun ω =>
        ¬ rescaled_eta I (g.symm (pair_index_type_entropy_decomposition_determinant.approx k ω)) (pair_index_type_entropy_decomposition_determinant.approx k ((h k).symm ω))) atTop (𝓝 0) := by
  choose h hh hb using fun k => renaming_entropy_bound (J := pair_index_type_entropy_decomposition_determinant.function_from_p k I) (I := I)
    (fun ω => g.symm (pair_index_type_entropy_decomposition_determinant.approx k ω)) (approx_index_set_covers_measure (k := k) subset_rfl)
  refine ⟨h, hh, squeeze_zero (fun k => nonneg_modular_update_probability _) hb ?_⟩
  simpa only [sub_self, abs_zero, Finset.sum_const_zero] using
    tendsto_finsetSum Finset.univ fun b _ =>
    ((renamed_approx_eq_prob_converges_to_inverse_card hg b).sub (approx_eq_prob_converges_to_inverse_card I b)).abs

end entropy_decomposition_determinant.approximation_probability_convergence
