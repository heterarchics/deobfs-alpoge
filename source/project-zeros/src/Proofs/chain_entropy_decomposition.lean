module

public import Proofs.path_support_pairing_algebra
public import Proofs.balanced_partition_entropy
import Proofs.agreement_on_index_sets

@[expose] public section

open Finset Filter Topology MeasureTheory
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.character_equivalence_chain
variable {I : Finset Nat_index_type}

theorem top_is_zero_character_equivalence_chain (I : Finset Nat_index_type) : main_entropy_bound_existence I (⊤ : tree_node_tree_pullback_submodule Nat_index_type) = 0 := by
  unfold main_entropy_bound_existence
  exact expect_eq_zero fun a _ => by simp [Setoid.top_def]

open Classical in
private theorem dens_positive_on_filter (Y : tree_node_tree_pullback_submodule Nat_index_type) (a : indexed_fin_tuple I) :
    (0 : ℝ) < dens (univ.filter fun b : indexed_fin_tuple I => Y (extend_fin_fun I a) (extend_fin_fun I b)) := by
  exact_mod_cast Nonempty.dens_pos ⟨a, mem_filter.2 ⟨mem_univ _, Y.iseqv.refl _⟩⟩

private theorem fin_enum_roundtrip (ω : coordinate_function_space Nat_index_type) : rescaled_eta I ω (extend_fin_fun I fun n => ω n) :=
  nonzero_eval_subtype.agree_on_finset.2 fun n hn => by simp [extend_fin_fun, hn]

theorem strictly_decreasing_character_equivalence_chain {Y Y' : tree_node_tree_pullback_submodule Nat_index_type} (hY : Y.is_pull_family I) (h : Y < Y') : main_entropy_bound_existence I Y' < main_entropy_bound_existence I Y := by
  classical
  obtain ⟨hle, hn⟩ := lt_iff_le_not_ge.1 h
  obtain ⟨ω, ω', h1, h2⟩ : ∃ ω ω', Y' ω ω' ∧ ¬ Y ω ω' := by
    by_contra! H
    exact hn fun a b hab => H a b hab
  have F : ∀ {ω}, Y' ω (extend_fin_fun I fun n => ω n) := (hY.trans hle) (fin_enum_roundtrip _)
  have sub (a : indexed_fin_tuple I) : (univ.filter fun b : indexed_fin_tuple I => Y (extend_fin_fun I a) (extend_fin_fun I b)) ⊆
      univ.filter fun b => Y' (extend_fin_fun I a) (extend_fin_fun I b) :=
    fun b hb => mem_filter.2 ⟨mem_univ _, hle (mem_filter.1 hb).2⟩
  have d_tau_bound_inequality := (ssubset_iff_of_subset (sub fun n => ω n)).2 ⟨fun n => ω' n,
    mem_filter.2 ⟨mem_univ _, Y'.iseqv.trans (Y'.iseqv.symm F) (Y'.iseqv.trans h1 F)⟩,
    fun hb => h2 <| Y.iseqv.trans (hY (fin_enum_roundtrip ω)) <|
      Y.iseqv.trans (mem_filter.1 hb).2 (Y.iseqv.symm (hY (fin_enum_roundtrip ω')))⟩
  unfold main_entropy_bound_existence
  exact expect_lt_expect (fun a _ => neg_le_neg (Real.log_le_log (dens_positive_on_filter Y a)
    (by exact_mod_cast dens_le_dens (sub a)))) ⟨fun n => ω n, mem_univ _, neg_lt_neg
    (Real.log_lt_log (dens_positive_on_filter Y _) (by exact_mod_cast dens_lt_dens d_tau_bound_inequality))⟩

private theorem nat_cast_shift {a b k : ℝ} {f : ℝ → ℝ} (hab : a ≤ b) (hf : ∀ h ∈ Set.Ioc a b, f h = k) :
    IntervalIntegrable f volume a b ∧ ∫ h in a..b, f h = k * (b - a) := by
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2
    ((integrableOn_const (C := k) measure_Ioc_lt_top.ne).congr_fun (fun h hh => (hf h hh).symm)
      measurableSet_Ioc), ?_⟩
  rw [intervalIntegral.integral_congr_ae (g := fun _ => k) (.of_forall fun h hh =>
    hf h (by rwa [Set.uIoc_of_le hab] at hh)), intervalIntegral.integral_const, smul_eq_mul,
    mul_comm]

theorem integral_step_function_antitone_partition {q : ℕ} (E : Fin (q + 1) → ℝ) (hE : Antitone E) (f : ℝ → ℝ)
    (c : Fin q → ℝ) (hf : ∀ i : Fin q, ∀ h ∈ Set.Ioc (E i.succ) (E i.castSucc), f h = c i) :
    ∫ h in E (Fin.last q)..E 0, f h = ∑ i, c i * (E i.castSucc - E i.succ) := by
  suffices ∀ q (E : Fin (q + 1) → ℝ), Antitone E → ∀ c : Fin q → ℝ,
      (∀ i : Fin q, ∀ h ∈ Set.Ioc (E i.succ) (E i.castSucc), f h = c i) →
      IntervalIntegrable f volume (E (Fin.last q)) (E 0) ∧
        ∫ h in E (Fin.last q)..E 0, f h = ∑ i, c i * (E i.castSucc - E i.succ) from
    (this q E hE c hf).2
  intro q
  induction q with
  | zero =>
    intro E _ c _
    exact ⟨.refl, by rw [Fin.sum_univ_zero]; exact intervalIntegral.integral_same⟩
  | succ q ih =>
    intro E hE c hf
    obtain ⟨i_two_ge_one, h1⟩ := ih (E ∘ Fin.succ) (hE.comp_monotone (Fin.strictMono_succ.monotone))
      (c ∘ Fin.succ) fun i h hh => hf i.succ h
        (by simpa only [Function.comp_apply, Fin.succ_castSucc] using hh)
    obtain ⟨i0, h0⟩ := nat_cast_shift (hE (Fin.castSucc_lt_succ (i := (0 : Fin (q + 1)))).le) (hf 0)
    simp only [Function.comp_apply, Fin.succ_last, Nat.succ_eq_add_one, Fin.castSucc_zero]
      at i_two_ge_one h1 i0 h0
    refine ⟨i_two_ge_one.trans i0, ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals i_two_ge_one i0, h1, h0, Fin.sum_univ_succ]
    simp only [Fin.castSucc_zero, Fin.succ_castSucc]
    ring

structure chain_data (I : Finset Nat_index_type) where
  q : ℕ
  Y : Fin (q + 1) → tree_node_tree_pullback_submodule Nat_index_type
  mono : StrictMono Y
  bot : Y 0 = rescaled_eta I
  top : Y (Fin.last q) = ⊤

theorem chain_finite_indexed_by_fin {S : Set (tree_node_tree_pullback_submodule Nat_index_type)} (hS : S.Finite) (hc : IsChain (· ≤ ·) S)
    (hI : ∀ Y ∈ S, tree_node_tree_pullback_submodule.is_pull_family Y I) : ∃ c : chain_data I, ∀ Y ∈ S, ∃ m, c.Y m = Y := by
  classical
  have hT := (hS.insert ⊤).insert (rescaled_eta I)
  have lo : ∀ Y ∈ insert (rescaled_eta I) (insert ⊤ S), rescaled_eta I ≤ Y := by
    rintro Y (rfl | rfl | hY)
    exacts [le_rfl, le_top, hI Y hY]
  have ch : IsChain (· ≤ ·) (insert (rescaled_eta I) (insert ⊤ S)) :=
    (hc.insert fun _ _ _ => .inr le_top).insert fun b hb _ => .inl (lo b (.inr hb))
  let F := hT.toFinset
  let _ : LinearOrder F := { (inferInstance : PartialOrder F) with
    le_total := fun a b => ch.total (hT.mem_toFinset.1 a.2) (hT.mem_toFinset.1 b.2)
    toDecidableLE := Classical.decRel _ }
  have mem {Y} (h : Y ∈ insert (rescaled_eta I) (insert ⊤ S)) : Y ∈ F := hT.mem_toFinset.2 h
  obtain ⟨q, hq⟩ : ∃ q, Fintype.card F = q + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos (Fintype.card_pos_iff.2 ⟨⟨_, mem (.inl rfl)⟩⟩)).symm⟩
  let e := monoEquivOfFin F hq
  refine ⟨⟨q, fun m => (e m).1, Subtype.strictMono_coe _ |>.comp e.strictMono, ?_, ?_⟩,
    fun Y hY => ⟨e.symm ⟨Y, mem (.inr (.inr hY))⟩, by simp⟩⟩
  · exact le_antisymm ((e.monotone (Fin.zero_le _)).trans_eq
      (e.apply_symm_apply ⟨_, mem (.inl rfl)⟩)) (lo _ (hT.mem_toFinset.1 (e 0).2))
  · exact le_antisymm le_top
      ((e.apply_symm_apply ⟨⊤, mem (.inr (.inl rfl))⟩).symm.trans_le (e.monotone (Fin.le_last _)))

namespace chain_data
variable (c : chain_data I)

theorem on (m : Fin (c.q + 1)) : (c.Y m).is_pull_family I := by
  rw [tree_node_tree_pullback_submodule.is_pull_family, ← c.bot]
  exact c.mono.monotone (Fin.zero_le m)

def e (i : Fin c.q) : ℝ := main_entropy_bound_existence I (c.Y i.castSucc) - main_entropy_bound_existence I (c.Y i.succ)

theorem chain_strictly_antitone : StrictAnti fun m => main_entropy_bound_existence I (c.Y m) :=
  fun _ _ h => strictly_decreasing_character_equivalence_chain (c.on _) (c.mono h)

theorem chain_edge_lengths_positive (i : Fin c.q) : 0 < c.e i :=
  sub_pos.2 (c.chain_strictly_antitone (Fin.castSucc_lt_succ (i := i)))

structure chain_threshold_structure (x : path_x Nat_index_type) (ξ : Fin c.q → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ ξ i
  eq : ∀ t, 0 < t → ∃ m, x t = c.Y m ∧ ∀ i : Fin c.q, m ≤ i.castSucc ↔ t ≤ ξ i

variable {c} {x x' : path_x Nat_index_type} {ξ index_map_x : Fin c.q → ℝ}

private theorem truncation_identity (hx : is_valid_indexed_element I x) {t : ℝ} (ht : 0 < t) : x.for_large_Z_power I t = x t :=
  sup_eq_left.2 (hx.2.pos t ht)

private theorem step_function_at_nonpositive_time (hx : is_valid_indexed_element I x) {t : ℝ} (ht : t ≤ 0) : x.for_large_Z_power I t = rescaled_eta I := by
  rw [path_x.for_large_Z_power, hx.1.2 t ht, bot_sup_eq]

theorem exists_chain_coefficient_vector (hx : is_valid_indexed_element I x) (h : ∀ t, ∃ m, c.Y m = x.for_large_Z_power I t) : ∃ ξ, c.chain_threshold_structure x ξ := by
  obtain ⟨t₀, ht₀⟩ := hx.2.high
  have zero (i : Fin c.q) : (0 : ℝ) ∈ {t | x t ≤ c.Y i.castSucc} :=
    (hx.1.2 0 le_rfl).trans_le bot_le
  have bdd (i : Fin c.q) : BddAbove {t | x t ≤ c.Y i.castSucc} := by
    refine ⟨t₀, fun t (ht : x t ≤ _) => le_of_not_gt fun hlt => ?_⟩
    have h1 := (hx.2.mono hlt.le).trans ht
    rw [ht₀, ← c.top] at h1
    exact (c.mono (Fin.castSucc_lt_last i)).not_ge h1
  refine ⟨fun i => sSup {t | x t ≤ c.Y i.castSucc}, fun i => le_csSup (bdd i) (zero i),
    fun t ht => ?_⟩
  obtain ⟨m, hm⟩ := h t
  rw [truncation_identity hx ht] at hm
  refine ⟨m, hm.symm, fun i => ⟨fun hmi => le_csSup (bdd i) ?_, fun hti => ?_⟩⟩
  · exact hm.symm.trans_le (c.mono.monotone hmi)
  by_contra hmi
  obtain ⟨ε, hε, hl⟩ := hx.2.left t
  obtain ⟨s, hs : x s ≤ _, height_one_spectrum_of_maximal⟩ :=
    exists_lt_of_lt_csSup ⟨0, zero i⟩ ((sub_lt_self t hε).trans_le hti)
  have : x t ≤ c.Y i.castSucc := by
    rcases le_or_gt t s with h1 | h1
    · exact (hx.2.mono h1).trans hs
    · exact (hl s ⟨height_one_spectrum_of_maximal, h1.le⟩).symm.trans_le hs
  exact (c.mono (not_le.1 hmi)).not_ge (hm.trans_le this)

theorem lp_to_step_zero : c.chain_threshold_structure path_x.zero_2 0 :=
  ⟨fun _ => le_rfl, fun t ht => ⟨Fin.last _, by simp [path_x.zero_2, path_x.F, ht.not_ge, c.top],
    fun i => by simp [(Fin.castSucc_lt_last i).not_ge, ht.not_ge]⟩⟩

theorem chain_threshold_structure.supported_smul (h : c.chain_threshold_structure x ξ) {y : ℝ} (hy : 0 ≤ y) : c.chain_threshold_structure (supported_smul x y) (y • ξ) := by
  rcases hy.eq_or_lt with rfl | hy
  · simpa [indexed_norm_entropy_fiber.supported_smul] using lp_to_step_zero
  refine ⟨fun i => mul_nonneg hy.le (h.nonneg i), fun t ht => ?_⟩
  obtain ⟨m, hm, hi⟩ := h.eq (t / y) (div_pos ht hy)
  exact ⟨m, by simp [indexed_norm_entropy_fiber.supported_smul, hy.not_ge, path_x.scaling, hm], fun i => by
    rw [hi, div_le_iff₀' hy]; rfl⟩

theorem chain_threshold_structure.threshold_time (h : c.chain_threshold_structure x ξ) (hx : is_valid_indexed_element I x) (i : Fin c.q) {s : ℝ}
    (hs : s ∈ Set.Ioc (main_entropy_bound_existence I (c.Y i.succ)) (main_entropy_bound_existence I (c.Y i.castSucc))) : x.threshold_time I s = ξ i := by
  have key (m) : s ≤ main_entropy_bound_existence I (c.Y m) ↔ m ≤ i.castSucc := by
    refine ⟨fun hm => not_lt.1 fun H => ?_, fun hm => hs.2.trans (c.chain_strictly_antitone.antitone hm)⟩
    exact (hs.1.trans_le hm).not_ge (c.chain_strictly_antitone.antitone (Fin.castSucc_lt_iff_succ_le.1 H))
  have : {t | s ≤ main_entropy_bound_existence I (x.for_large_Z_power I t)} = Set.Iic (ξ i) := by
    ext t
    rcases le_or_gt t 0 with ht | ht
    · simp [step_function_at_nonpositive_time hx ht, ← c.bot, key, ht.trans (h.nonneg i)]
    · obtain ⟨m, hm, hi⟩ := h.eq t ht
      simp [truncation_identity hx ht, hm, key, hi]
  rw [path_x.threshold_time, this, csSup_Iic]

theorem chain_threshold_structure.pairing_formula_via_coefficients (h : c.chain_threshold_structure x ξ) (h' : c.chain_threshold_structure x' index_map_x) (hx : is_valid_indexed_element I x) (hx' : is_valid_indexed_element I x') :
    path_x.pairing_formula_via_coefficients I x x' = ∑ i, ξ i * index_map_x i * c.e i := by
  have := integral_step_function_antitone_partition (fun m => main_entropy_bound_existence I (c.Y m)) c.chain_strictly_antitone.antitone
    (fun s => x.threshold_time I s * x'.threshold_time I s) (fun i => ξ i * index_map_x i)
    fun i s hs => by rw [h.threshold_time hx i hs, h'.threshold_time hx' i hs]
  simp only [c.top, c.bot, top_is_zero_character_equivalence_chain] at this
  exact this

private theorem fin_le_of_all_predecessors {n : ℕ} (a b : Fin (n + 1))
    (H : ∀ i : Fin n, b ≤ i.castSucc → a ≤ i.castSucc) : a ≤ b := by
  rcases Fin.eq_castSucc_or_eq_last b with ⟨j, rfl⟩ | rfl
  exacts [H j le_rfl, Fin.le_last a]

open Classical in
theorem chain_threshold_structure.positive_coefficients_form_support_set (h : c.chain_threshold_structure x ξ) : eventually_constant_on_set x ((univ.image ξ).filter (0 < ·)) := by
  refine ⟨fun e he => (mem_filter.1 he).2, fun s t hs hst hE => ?_⟩
  obtain ⟨m, hm, hi⟩ := h.eq s hs
  obtain ⟨m', hm', hi'⟩ := h.eq t (hs.trans_le hst)
  have iff (i : Fin c.q) : m ≤ i.castSucc ↔ m' ≤ i.castSucc := by
    rw [hi, hi']
    exact ⟨fun hsi => (hE _ (mem_filter.2 ⟨mem_image_of_mem _ (mem_univ i),
      hs.trans_le hsi⟩)).resolve_left hsi.not_gt, hst.trans⟩
  rw [hm, hm', le_antisymm (fin_le_of_all_predecessors _ _ fun i => (iff i).2)
    (fin_le_of_all_predecessors _ _ fun i => (iff i).1)]

theorem chain_threshold_structure.positive_coefficient_in_support_set (h : c.chain_threshold_structure x ξ) {E : Finset ℝ} (hE : eventually_constant_on_set x E) {i : Fin c.q}
    (hi : 0 < ξ i) : ξ i ∈ E := by
  by_contra hn
  have ev : ∀ᶠ t in 𝓝[>] ξ i, ξ i < t ∧ ∀ e ∈ E, e < ξ i ∨ t ≤ e := by
    refine (eventually_mem_nhdsWithin (a := ξ i) (s := Set.Ioi _)).and
      ((eventually_all_finset E).2 fun e he => ?_)
    rcases lt_or_gt_of_ne (ne_of_mem_of_not_mem he hn) with hl | hl
    · exact .of_forall fun _ => .inl hl
    · exact (eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds hl)).mono
        fun _ => .inr
  obtain ⟨t, ht, all_t_in_e⟩ := ev.exists
  obtain ⟨m, hm, hmi⟩ := h.eq _ hi
  obtain ⟨m', hm', model_delta_bound⟩ := h.eq t (hi.trans ht)
  have := hE.2 _ _ hi ht.le all_t_in_e
  rw [hm, hm'] at this
  exact ht.not_ge ((model_delta_bound i).1 (c.mono.injective this ▸ (hmi i).2 le_rfl))

end chain_data

theorem equal_pairing_implies_shared_chain_structure {x x' : path_x Nat_index_type} (hx : is_valid_indexed_element I x) (hx' : is_valid_indexed_element I x')
    (hc : path_x.comparable_admissible_path_inner_product I x x') :
    ∃ (c : chain_data I) (ξ index_map_x : Fin c.q → ℝ), c.chain_threshold_structure x ξ ∧ c.chain_threshold_structure x' index_map_x := by
  have mono {z : path_x Nat_index_type} (hz : is_valid_indexed_element I z) : Monotone (z.for_large_Z_power I) :=
    fun _ _ hst => sup_le_sup_right (hz.2.mono hst) _
  have fin {z : path_x Nat_index_type} (hz : is_valid_indexed_element I z) : (Set.range (z.for_large_Z_power I)).Finite :=
    (hz.2.finite.image (· ⊔ rescaled_eta I)).subset (Set.range_subset_iff.2 fun t => ⟨z t, ⟨t, rfl⟩, rfl⟩)
  obtain ⟨c, imag_lower_bound⟩ := chain_finite_indexed_by_fin (S := Set.range (x.for_large_Z_power I) ∪ Set.range (x'.for_large_Z_power I))
    ((fin hx).union (fin hx'))
    (by
      rintro _ (⟨s, rfl⟩ | ⟨s, rfl⟩) _ (⟨t, rfl⟩ | ⟨t, rfl⟩) -
      · exact (le_total s t).imp (fun h => mono hx h) (fun h => mono hx h)
      · exact hc.2.2 s t
      · exact (hc.2.2 t s).symm
      · exact (le_total s t).imp (fun h => mono hx' h) (fun h => mono hx' h))
    (by rintro _ (⟨t, rfl⟩ | ⟨t, rfl⟩) <;> exact le_sup_right)
  obtain ⟨ξ, h⟩ := chain_data.exists_chain_coefficient_vector hx fun t => imag_lower_bound _ (.inl ⟨t, rfl⟩)
  obtain ⟨index_map_x, h'⟩ := chain_data.exists_chain_coefficient_vector hx' fun t => imag_lower_bound _ (.inr ⟨t, rfl⟩)
  exact ⟨c, ξ, index_map_x, h, h'⟩

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.character_equivalence_chain
