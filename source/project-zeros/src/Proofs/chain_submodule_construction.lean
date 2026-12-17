module

public import Proofs.sub_unit_submodule_filtration
public import Proofs.step_function_lattice_metric

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.submodule_filtration_floor_decomposition
open normed_smul_metric_space matrix_step_filtration_foundations
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {I : Type} [Fintype I]
namespace orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition
variable (F : orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition M I) {f g h : I → ℤ} {Y Z : M.Sub Unit} {A B : Set I}
def color_indicator (f : I → ℤ) (Z : M.Sub Unit) (n : ℤ) : M.Sub Unit :=
  ((Z ⊓ F.E {k | n ≤ f k}) ⊔ F.E {k | n < f k}) ⊓ F.E {k | f k ≤ n}
def to_onnf_abbrev (f : I → ℤ) (Z : M.Sub Unit) : M.Sub Unit := ⨆ n, F.color_indicator f Z n
def weight_function_bounds (h : I → ℤ) (Z : M.Sub Unit) : Prop := ∀ m, ∀ w ∈ submodule_of_sub Z, F.p {k | h k = m} w ∈ submodule_of_sub Z
variable {F}
theorem homogeneous_eval_membership_relation.nat_cast_shift {c : matrix_step_filtration_foundations.pair_with_step_bound M} (hc : F.homogeneous_eval_membership_relation c f) (n : ℤ) : c.z.step n = F.E {k | n ≤ f k} := by
  rw [(hc n).1]; congr 1; ext; simp
theorem homogeneous_eval_membership_relation.step_backward_equals_lower_level_set {c : matrix_step_filtration_foundations.pair_with_step_bound M} (hc : F.homogeneous_eval_membership_relation c f) (n : ℤ) :
    c.z'.step (-n) = F.E {k | f k ≤ n} := by
  rw [(hc _).2]; congr 1; ext; simp
theorem homogeneous_eval_membership_relation.chain_equals {c : matrix_step_filtration_foundations.pair_with_step_bound M} (hc : F.homogeneous_eval_membership_relation c f) (Z : M.Sub Unit) :
    c.chain_equals Unit Z = F.to_onnf_abbrev f Z := by
  refine iSup_congr fun m => ?_
  have e : c.z.step ((m : ℝ) + 1) = F.E {k | m < f k} := by
    rw [(hc _).1]; congr 1; ext k; change (m : ℝ) + 1 ≤ f k ↔ m + 1 ≤ f k; norm_cast
  simp only [pi_unit_id, color_indicator, e, hc.nat_cast_shift, hc.step_backward_equals_lower_level_set]
theorem homogeneous_eval_membership_relation.eq {c c' : matrix_step_filtration_foundations.pair_with_step_bound M} (hc : F.homogeneous_eval_membership_relation c f) (hc' : F.homogeneous_eval_membership_relation c' f) :
    c'.z = c.z ∧ c'.z' = c.z' :=
  ⟨step_function_structure_entropy_decomposition_determinant.ext (funext fun a => (hc' a).1.trans (hc a).1.symm),
    step_function_structure_entropy_decomposition_determinant.ext (funext fun a => (hc' a).2.trans (hc a).2.symm)⟩
variable (F)
theorem monotone_of_graded_component (f : I → ℤ) : Monotone (F.to_onnf_abbrev f) := fun _ _ h =>
  iSup_mono fun _ => inf_le_inf_right _ (sup_le_sup_right (inf_le_inf_right _ h) _)
theorem preserves_val_central_idempotent_projection (f : I → ℤ) (Z : M.Sub Unit) : val (F.to_onnf_abbrev f Z) = val Z := by
  obtain ⟨c, hc⟩ := F.integer_seq_has_cover f
  rw [← hc.chain_equals]; exact c.pair_filter_map_preserves_measure Unit Z
theorem dist_diam_le_dist (f : I → ℤ) (Y Z : M.Sub Unit) : valued_lattice.D1_lt_d (F.to_onnf_abbrev f Y) (F.to_onnf_abbrev f Z) ≤ valued_lattice.D1_lt_d Y Z :=
  valued_lattice.sub_map_inequality (F.monotone_of_graded_component f) (F.preserves_val_central_idempotent_projection f) Y Z
theorem step_distance_bound_by_compl {c c' : matrix_step_filtration_foundations.pair_with_step_bound M} (hc : F.homogeneous_eval_membership_relation c f) (hc' : F.homogeneous_eval_membership_relation c' g)
    (hB : ∀ k ∉ B, f k = g k) (X : integral_element_structure M) {γ : Matrix (Fin 2) (Fin 2) K} (hγ : γ.det ≠ 0) :
    valued_lattice.D1_lt_d (X.proj_map_x γ c) (X.proj_map_x γ c') ≤ 4 * val (F.E B) := by
  have off : ∀ P : ℤ → Prop, F.E {k | P (f k)} ⊓ F.E Bᶜ = F.E {k | P (g k)} ⊓ F.E Bᶜ := fun P => by
    rw [← E_inter_eq_inf, ← E_inter_eq_inf]; congr 1; ext k
    exact and_congr_left fun hk => by change P (f k) ↔ P (g k); rw [hB k hk]
  have := integral_element_structure.step_distance_bound_by_compl hγ X c c' (F.closure_compl_is_complement Bᶜ)
    (fun a => by simp only [(hc a).1, (hc a).2, (hc' a).1, (hc' a).2, closure_modular_pair, and_self])
    fun a => by
      rw [(hc a).1, (hc a).2, (hc' a).1, (hc' a).2]
      exact ⟨off fun n : ℤ => a ≤ (n : ℝ), off fun n : ℤ => a ≤ -(n : ℝ)⟩
  rwa [compl_compl] at this
theorem distance_bound_agreeing_functions (hB : ∀ k ∉ B, f k = g k) (Z : M.Sub Unit) :
    valued_lattice.D1_lt_d (F.to_onnf_abbrev f Z) (F.to_onnf_abbrev g Z) ≤ 4 * val (F.E B) := by
  obtain ⟨c, hc⟩ := F.integer_seq_has_cover f; obtain ⟨c', hc'⟩ := F.integer_seq_has_cover g
  have h1 : (1 : Matrix (Fin 2) (Fin 2) K).det ≠ 0 := by simp
  have := F.step_distance_bound_by_compl hc hc' hB (integral_element_structure.const Z) h1
  rwa [integral_element_structure.const_submodule h1, integral_element_structure.const_submodule h1, hc.chain_equals, hc'.chain_equals] at this
variable {F}
theorem membership_in_characterization {n : ℤ} {y : M.W} :
    y ∈ submodule_of_sub (F.color_indicator f Z n) ↔ ∃ z ∈ submodule_of_sub Z, z ∈ submodule_of_sub (F.E {k | n ≤ f k}) ∧ F.p {k | f k = n} z = y := by
  constructor
  · intro hy
    obtain ⟨u, hu, v, boolean_component_weight, rfl⟩ := carrier_sup_iff_sum_decomposition.1 (mem_inf_sub_unit_to_submodule_iff.1 hy).1
    refine ⟨u, (mem_inf_sub_unit_to_submodule_iff.1 hu).1, (mem_inf_sub_unit_to_submodule_iff.1 hu).2, ?_⟩
    rw [← add_zero (F.p {k | f k = n} u), ← projection_zero_on_disjoint boolean_component_weight (B := {k | f k = n}) (by tiles), ← map_add,
      p_agree_on_E_when_agree_on_A (mem_inf_sub_unit_to_submodule_iff.1 hy).2 (B' := {k | n ≤ f k}) (by tiles), map_add,
      F.mem_E_iff_fixed_point.1 (mem_inf_sub_unit_to_submodule_iff.1 hu).2,
      F.mem_E_iff_fixed_point.1 (sub_le_implies_sub_le (E_monotone (B := {k | n ≤ f k}) fun k (hk : n < f k) => hk.le) boolean_component_weight)]
  · rintro ⟨z, hz, hz', rfl⟩
    refine mem_inf_sub_unit_to_submodule_iff.2 ⟨carrier_sup_iff_sum_decomposition.2 ⟨z, mem_inf_sub_unit_to_submodule_iff.2 ⟨hz, hz'⟩,
      -F.p ({k | n ≤ f k} ∩ {k | f k = n}ᶜ) z,
      neg_mem (projection_range_preservation hz' (C := {k | n < f k}) (by tiles)), ?_⟩,
      projection_range_preservation hz' (C := {k | f k ≤ n}) (by tiles)⟩
    nth_rewrite 1 [← F.mem_E_iff_fixed_point.1 hz']
    rw [← F.p_split_complement _ {k | f k = n}, add_neg_cancel_right,
      p_agree_on_E_when_agree_on_A hz' (B' := {k | f k = n}) (by tiles)]
theorem mem_saturated_char {n : ℤ} {z : M.W} (hz : z ∈ submodule_of_sub Z) (hz' : z ∈ submodule_of_sub (F.E {k | n ≤ f k})) :
    F.p {k | f k = n} z ∈ submodule_of_sub (F.to_onnf_abbrev f Z) :=
  sub_le_implies_sub_le (le_iSup (F.color_indicator f Z) n) (membership_in_characterization.2 ⟨z, hz, hz', rfl⟩)
theorem as_sup_of_slices {s : Finset ℤ} (hs : ∀ k, f k ∈ s) : F.to_onnf_abbrev f Z = s.sup (F.color_indicator f Z) := by
  refine le_antisymm (iSup_le fun n => ?_) (Finset.sup_le fun n _ => le_iSup (F.color_indicator f Z) n)
  by_cases h : n ∈ s
  · exact Finset.le_sup h
  refine injective_order fun y hy => ?_
  obtain ⟨z, -, -, rfl⟩ := membership_in_characterization.1 hy
  rw [Set.eq_empty_of_forall_notMem (s := {k | f k = n})
    fun k (hk : f k = n) => h (hk ▸ hs k), central_proj_empty]; exact zero_mem _
theorem carrier_submodule_bound {T : Submodule K M.W}
    (H : ∀ n, ∀ z ∈ submodule_of_sub Z, z ∈ submodule_of_sub (F.E {k | n ≤ f k}) → F.p {k | f k = n} z ∈ T) :
    submodule_of_sub (F.to_onnf_abbrev f Z) ≤ T := by
  rw [as_sup_of_slices (s := Finset.univ.image f) (by simp)]
  exact carrier_finset_sup_le fun n _ y hy => by
    obtain ⟨z, hz, hz', rfl⟩ := membership_in_characterization.1 hy; exact H n z hz hz'
theorem sort_le_subunit_criterion {T : M.Sub Unit}
    (H : ∀ n, ∀ z ∈ submodule_of_sub Z, z ∈ submodule_of_sub (F.E {k | n ≤ f k}) → F.p {k | f k = n} z ∈ submodule_of_sub T) : F.to_onnf_abbrev f Z ≤ T :=
  injective_order fun _ hw => carrier_submodule_bound H hw
theorem argmin_upper_bound {T : M.Sub Unit} (one_point_weighted_sum_probabilistic_independence_bounds : F.weight_function_bounds h Z) (H : ∀ k₀, ∀ z ∈ submodule_of_sub Z,
    z ∈ submodule_of_sub (F.E {k | f k₀ ≤ f k ∧ h k = h k₀}) → F.p {k | f k = f k₀} z ∈ submodule_of_sub T) : F.to_onnf_abbrev f Z ≤ T := by
  refine sort_le_subunit_criterion fun n z hz hz' => ?_
  rw [← F.p_finite_partition_sum h]
  refine Submodule.sum_mem _ fun m _ => ?_
  by_cases e : ∃ k₀, f k₀ = n ∧ h k₀ = m
  · obtain ⟨k₀, rfl, rfl⟩ := e
    rw [← F.p_composition_eq_inter]
    exact H k₀ _ (one_point_weighted_sum_probabilistic_independence_bounds _ z hz) (projection_range_preservation hz' (by tiles))
  · rw [Set.eq_empty_of_forall_notMem (s := {k | f k = n} ∩ {k | h k = m}) fun k hk => e ⟨k, hk⟩,
      central_proj_empty]; exact zero_mem _
theorem argmin_negation (F : orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition M I) (f : I → ℤ) (Z : M.Sub Unit) : F.weight_function_bounds f (F.to_onnf_abbrev (-f) Z) :=
    fun m _ hw =>
  carrier_submodule_bound (T := (submodule_of_sub (F.to_onnf_abbrev (-f) Z)).comap (F.p {k | f k = m})) (fun n z hz hz' => by
    rw [Submodule.mem_comap, F.p_composition_eq_inter]
    by_cases e : m = -n
    · rw [p_agree_on_E_when_agree_on_A hz' (B' := {k | (-f) k = n}) (by tiles)]; exact mem_saturated_char hz hz'
    · rw [Set.eq_empty_of_forall_notMem (s := {k | f k = m} ∩ {k | (-f) k = n}) (by tiles), central_proj_empty]
      exact zero_mem _) hw
theorem sort_of_E_is_E (F : orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition M I) (f : I → ℤ) (A : Set I) : F.to_onnf_abbrev f (F.E A) = F.E A :=
  valued_lattice.antisymmetry_of_val (sort_le_subunit_criterion fun _ _ hz _ => projection_range_preservation hz fun _ hk _ => hk) (F.preserves_val_central_idempotent_projection f _).ge
theorem argmin_val_threshold (F : orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition M I) (f : I → ℤ) (Z : M.Sub Unit) (n : ℤ) :
    val (F.to_onnf_abbrev f Z ⊓ F.E {k | n ≤ f k}) = val (Z ⊓ F.E {k | n ≤ f k}) := by
  rw [← F.preserves_val_central_idempotent_projection f (Z ⊓ _)]
  refine congrArg val (le_antisymm (injective_order fun w hw => ?_)
    (le_inf (F.monotone_of_graded_component f inf_le_left) ((F.monotone_of_graded_component f inf_le_right).trans (F.sort_of_E_is_E f _).le)))
  have := carrier_submodule_bound (T := (submodule_of_sub (F.to_onnf_abbrev f (Z ⊓ F.E {k | n ≤ f k}))).comap (F.p {k | n ≤ f k}))
    (fun l z hz hz' => ?_) (mem_inf_sub_unit_to_submodule_iff.1 hw).1
  · rwa [Submodule.mem_comap, F.mem_E_iff_fixed_point.1 (mem_inf_sub_unit_to_submodule_iff.1 hw).2] at this
  rw [Submodule.mem_comap, F.p_composition_eq_inter]
  by_cases hl : n ≤ l
  · rw [p_agree_on_E_when_agree_on_A hz' (B' := {k | f k = l}) (by tiles)]
    exact mem_saturated_char (mem_inf_sub_unit_to_submodule_iff.2 ⟨hz, sub_le_implies_sub_le (E_monotone fun k (hk : l ≤ f k) => hl.trans hk) hz'⟩) hz'
  · rw [projection_zero_on_disjoint hz' (by tiles)]; exact zero_mem _
theorem argmin_congr (one_point_weighted_sum_probabilistic_independence_bounds : F.weight_function_bounds h Z) (H : ∀ k l, h k = h l → (f k ≤ f l ↔ g k ≤ g l)) :
    F.to_onnf_abbrev f Z = F.to_onnf_abbrev g Z := by
  have key : ∀ {f g : I → ℤ}, (∀ k l, h k = h l → (f k ≤ f l ↔ g k ≤ g l)) → F.to_onnf_abbrev f Z ≤ F.to_onnf_abbrev g Z :=
    fun {f g} H => argmin_upper_bound one_point_weighted_sum_probabilistic_independence_bounds fun k₀ z hz hz' => by
      rw [p_agree_on_E_when_agree_on_A hz' (B' := {k | g k = g k₀}) fun k (hk : f k₀ ≤ f k ∧ h k = h k₀) => by
        have := H k k₀ hk.2; have := H k₀ k hk.2.symm; change f k = f k₀ ↔ g k = g k₀; omega]
      exact mem_saturated_char hz (sub_le_implies_sub_le (E_monotone fun k (hk : f k₀ ≤ f k ∧ h k = h k₀) =>
        (H k₀ k hk.2.symm).1 hk.1) hz')
  exact le_antisymm (key H) (key fun k l e => (H k l e).symm)
theorem argmin_idempotent (hY : F.weight_function_bounds h Y) (H : ∀ k l, h k = h l → g k ≤ g l → f k ≤ f l) :
    F.to_onnf_abbrev g (F.to_onnf_abbrev f Y) = F.to_onnf_abbrev g Y := by
  refine (valued_lattice.antisymmetry_of_val (argmin_upper_bound hY fun k₀ z hz hz' => ?_)
    (le_of_eq (by rw [preserves_val_central_idempotent_projection, preserves_val_central_idempotent_projection, preserves_val_central_idempotent_projection]))).symm
  have hw := mem_saturated_char (f := f) hz
    (sub_le_implies_sub_le (E_monotone fun k (hk : g k₀ ≤ g k ∧ h k = h k₀) => H k₀ k hk.2.symm hk.1) hz')
  have := mem_saturated_char (f := g) hw (projection_range_preservation hz' fun k (hk : g k₀ ≤ g k ∧ h k = h k₀) _ => hk.1)
  rwa [F.p_composition_eq_inter, p_agree_on_E_when_agree_on_A hz' (B' := {k | g k = g k₀}) fun k (hk : g k₀ ≤ g k ∧ h k = h k₀) => by
    have := H k k₀ hk.2; have := H k₀ k hk.2.symm
    change g k = g k₀ ∧ f k = f k₀ ↔ g k = g k₀; omega] at this
theorem argmin_nest_distance_bound (hY : F.weight_function_bounds h Y) (H : ∀ k ∉ B, ∀ l, h l = h k → g l ≤ g k → f l ≤ f k) :
    valued_lattice.D1_lt_d (F.to_onnf_abbrev g (F.to_onnf_abbrev f Y)) (F.to_onnf_abbrev g Y) ≤ 4 * val (F.E B) := by
  let S : I → Finset I := fun k => Finset.univ.filter fun l => h l = h k ∧ g l ≤ g k
  have mem : ∀ {k l}, l ∈ S k ↔ h l = h k ∧ g l ≤ g k := by simp [S]
  let f' : I → ℤ := fun k => (S k).sup' ⟨k, mem.2 ⟨rfl, le_rfl⟩⟩ f
  have Z_satisfies_relation : ∀ k ∉ B, f k = f' k := fun k hk =>
    le_antisymm (Finset.le_sup' f (mem.2 ⟨rfl, le_rfl⟩))
    (Finset.sup'_le _ _ fun l hl => H k hk l (mem.1 hl).1 (mem.1 hl).2)
  rw [← argmin_idempotent (F := F) (f := f') hY fun k l e e' => Finset.sup'_le _ _ fun m hm =>
    Finset.le_sup' f (mem.2 ⟨(mem.1 hm).1.trans e, (mem.1 hm).2.trans e'⟩)]
  exact (F.dist_diam_le_dist g _ _).trans (F.distance_bound_agreeing_functions Z_satisfies_relation Y)
end orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition
def sum_val_inf (x : ℤ → M.Sub Unit) (s : Finset ℤ) (Z : M.Sub Unit) : ℝ := ∑ n ∈ s, val (Z ⊓ x n)
theorem sum_subunit_bound (x : ℤ → M.Sub Unit) (s : Finset ℤ) (Z : M.Sub Unit) :
    sum_val_inf x s Z ≤ s.card * M.top_val :=
  (Finset.sum_le_card_nsmul s _ _ fun n _ => valued_complete_lattice.val_le_diameter (Z ⊓ x n)).trans_eq
    (nsmul_eq_mul _ _)
theorem sum_subunit_lipschitz (x : ℤ → M.Sub Unit) (s : Finset ℤ) (Y Z : M.Sub Unit) :
    sum_val_inf x s Y - sum_val_inf x s Z ≤ s.card * valued_lattice.D1_lt_d Y Z := by
  rw [sum_val_inf, sum_val_inf, ← Finset.sum_sub_distrib]
  exact (Finset.sum_le_card_nsmul s _ _ fun n _ => (le_abs_self _).trans
    ((valued_lattice.abs_val_diff_le_dist_modular_lattice_metric_3 _ _).trans (valued_lattice.dist_inf_le Y Z (x n)))).trans_eq (nsmul_eq_mul _ _)
namespace orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition
variable (F : orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition M I) (f g : I → ℤ) (Z : M.Sub Unit) (s : Finset ℤ)
theorem lim_inf_le_lim_meet (A : Set I) : F.to_onnf_abbrev g (Z ⊓ F.E A) ≤ F.to_onnf_abbrev g Z ⊓ F.E A :=
  le_inf (F.monotone_of_graded_component g inf_le_left) ((F.monotone_of_graded_component g inf_le_right).trans (F.sort_of_E_is_E g A).le)
theorem sum_subunit_argmin_monotone (A : ℤ → Set I) :
    sum_val_inf (fun n => F.E (A n)) s Z ≤ sum_val_inf (fun n => F.E (A n)) s (F.to_onnf_abbrev g Z) :=
  Finset.sum_le_sum fun n _ =>
    (F.preserves_val_central_idempotent_projection g _).symm.le.trans (valued_lattice.val_monotone_orthogonal_pair_lattice_steps_3 (F.lim_inf_le_lim_meet g Z (A n)))
theorem sum_subunit_argmin_eq :
    sum_val_inf (fun n => F.E {k | n ≤ f k}) s (F.to_onnf_abbrev f Z) = sum_val_inf (fun n => F.E {k | n ≤ f k}) s Z :=
  Finset.sum_congr rfl fun n _ => F.argmin_val_threshold f Z n
theorem argmin_level_set_ineq (n : ℤ) :
    (F.to_onnf_abbrev g (Z ⊓ F.E {k | n ≤ f k}) ⊔ F.E {k | n < f k}) ⊓ F.E {k | f k ≤ n} ≤
    F.to_onnf_abbrev g (F.color_indicator f Z n) := by
  refine injective_order fun w hw => ?_
  obtain ⟨u, hu, v, boolean_component_weight, rfl⟩ := carrier_sup_iff_sum_decomposition.1 (mem_inf_sub_unit_to_submodule_iff.1 hw).1
  rw [← F.mem_E_iff_fixed_point.1 (mem_inf_sub_unit_to_submodule_iff.1 hw).2, map_add, projection_zero_on_disjoint boolean_component_weight (by tiles), add_zero]
  refine Submodule.mem_comap.1
    (carrier_submodule_bound (T := (submodule_of_sub (F.to_onnf_abbrev g (F.color_indicator f Z n))).comap (F.p {k | f k ≤ n}))
    (fun l z hz hz' => ?_) hu)
  rw [Submodule.mem_comap, F.p_composition_eq_inter, Set.inter_comm, ← F.p_composition_eq_inter]
  exact mem_saturated_char (membership_in_characterization.2 ⟨z, (mem_inf_sub_unit_to_submodule_iff.1 hz).1, (mem_inf_sub_unit_to_submodule_iff.1 hz).2,
    (p_agree_on_E_when_agree_on_A (mem_inf_sub_unit_to_submodule_iff.1 hz).2 (by tiles)).symm⟩) (projection_range_preservation hz' fun _ hk _ => hk)
theorem argmin_commute_bound (hs : ∀ k, f k ∈ s) : valued_lattice.D1_lt_d (F.to_onnf_abbrev f (F.to_onnf_abbrev g Z)) (F.to_onnf_abbrev g (F.to_onnf_abbrev f Z)) ≤
    2 * (sum_val_inf (fun n => F.E {k | n ≤ f k}) s (F.to_onnf_abbrev g Z) -
      sum_val_inf (fun n => F.E {k | n ≤ f k}) s Z) := by
  have sub : ∀ t : Finset ℤ, valued_lattice.rel (t.sup (F.color_indicator f (F.to_onnf_abbrev g Z))) (F.to_onnf_abbrev g (F.to_onnf_abbrev f Z)) ≤
      ∑ n ∈ t, (val (F.to_onnf_abbrev g Z ⊓ F.E {k | n ≤ f k}) - val (Z ⊓ F.E {k | n ≤ f k})) := fun t => by
    refine Finset.induction_on t
      (by rw [Finset.sup_empty, Finset.sum_empty]; exact (valued_lattice.rel_zero_of_le bot_le).le)
      fun n t hn ih => ?_
    rw [Finset.sup_insert, Finset.sum_insert hn]
    refine (valued_lattice.rel_join_left_subadditive_modular_lattice_metric_3 _ _ _).trans (add_le_add ?_ ih)
    have hX := (F.argmin_level_set_ineq f g Z n).trans (F.monotone_of_graded_component g (le_iSup (F.color_indicator f Z) n))
    refine (valued_lattice.rel_antitone_right_submodule_relation_properties _ hX).trans ((valued_lattice.rel_meet_contract _ _ _).trans
      ((valued_lattice.rel_join_contract _ _ _).trans_eq ?_))
    rw [valued_lattice.rel, inf_eq_right.2 (F.lim_inf_le_lim_meet g Z _), F.preserves_val_central_idempotent_projection]
  have h1 := sub s
  rw [← as_sup_of_slices (F := F) (Z := F.to_onnf_abbrev g Z) hs, Finset.sum_sub_distrib] at h1
  have h2 := valued_lattice.val_diff_eq_rel_sub (F.to_onnf_abbrev f (F.to_onnf_abbrev g Z)) (F.to_onnf_abbrev g (F.to_onnf_abbrev f Z))
  simp only [preserves_val_central_idempotent_projection, sub_self] at h2
  simp only [sum_val_inf, valued_lattice.dist_eq_rel_add]
  linarith
end orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition
end entropy_decomposition_determinant.probabilistic_independence_bounds.submodule_filtration_floor_decomposition
