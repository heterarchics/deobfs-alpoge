module
public import Proofs.lattice_shift_flow

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace entropy_decomposition_determinant.flow_shift_convergence
open ring_like_structure_on_relation
variable {T : ring_like_structure_on_relation} {ι : Type} [Fintype ι] {S U X Y : T.Sub ι} {A B : ℕ → T.Sub ι}

theorem le_of_rel_tendsto_zero (h : Tendsto (fun n => T.rel (A n) (B n)) atTop (𝓝 0))
    (hX : ∀ n, X ≤ A n) (hY : ∀ n, B n ≤ Y) : X ≤ Y :=
  T.strict <| nonpos_iff_eq_zero.1 <| ge_of_tendsto' h fun n =>
    (T.rel_mono_left_modular_lattice_metric_3 (hX n) Y).trans (T.rel_antitone_right_submodule_relation_properties _ (hY n))

theorem tendsto_rel_sup_preserved (h : Tendsto (fun n => T.rel (A n) (B n)) atTop (𝓝 0)) (X : T.Sub ι) :
    Tendsto (fun n => T.rel (A n ⊔ X) (B n ⊔ X)) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
    fun _ => T.rel_join_contract _ _ X

theorem antitone_seq_has_limit_flow_shift_convergence (hA : ∀ n, A n ∈ T.L ι) (anti : Antitone A) {c : ℝ≥0∞} (hc : c ≠ ∞)
    (bdd : ∀ n, T.rel (A 0) (A n) ≤ c) :
    ∃ B ∈ T.L ι, (∀ n, B ≤ A n) ∧ Tendsto (fun n => T.rel (A n) B) atTop (𝓝 0) := by
  obtain ⟨B, h0, hB⟩ := T.complete.down A anti (ne_top_of_le_ne_top hc (iSup_le bdd))
  exact ⟨B, T.closed A B hA (by simpa only [h0, add_zero] using hB), fun n => T.strict (h0 n), hB⟩

theorem monotone_seq_has_limit_flow_shift_convergence (hA : ∀ n, A n ∈ T.L ι) (mono : Monotone A) {c : ℝ≥0∞} (hc : c ≠ ∞)
    (bdd : ∀ n, T.rel (A n) (A 0) ≤ c) :
    ∃ B ∈ T.L ι, (∀ n, A n ≤ B) ∧ Tendsto (fun n => T.rel B (A n)) atTop (𝓝 0) := by
  obtain ⟨B, h0, hB⟩ := T.complete.up A mono (ne_top_of_le_ne_top hc (iSup_le bdd))
  exact ⟨B, T.closed A B hA (by simpa only [h0, zero_add] using hB), fun n => T.strict (h0 n), hB⟩

theorem scaled_rel_finite (φ : ℝ) (hS : S ∈ T.C ι) : T.rel (T.holds_for_small_eta φ S) (T.nat_poly_bound_growth_bound_predicates φ (T.o.pow ι)) ≠ ∞ :=
  T.rel_C_L_finite ⟨_, sub_one_mem_C φ hS⟩ ⟨_, shift_of_power_in_lattice φ⟩

theorem succ_sup_identity (n : ℕ) (S : T.Sub ι) : T.holds_for_small_eta (n + 1 : ℕ) S ⊔ T.nat_poly_bound_growth_bound_predicates n (T.o.pow ι) = T.holds_for_small_eta n S :=
  dilation_idempotent (by exact_mod_cast n.le_succ) S

theorem antitone_seq_in_C_has_limit (hA : ∀ k, A k ∈ T.C ι) (anti : Antitone A) : ∃ S ∈ T.C ι, ∀ n : ℕ,
    (∀ k, T.holds_for_small_eta n S ≤ T.holds_for_small_eta n (A k)) ∧
      Tendsto (fun k => T.rel (T.holds_for_small_eta n (A k)) (T.holds_for_small_eta n S)) atTop (𝓝 0) := by
  have lim (n : ℕ) := antitone_seq_has_limit_flow_shift_convergence (A := fun k => T.holds_for_small_eta n (A k)) (fun k => sub_one_mem_C _ (hA k))
    (fun k l h => shift_monotone_sub _ (anti h)) (scaled_rel_finite n (hA 0)) fun k =>
      T.rel_antitone_right_submodule_relation_properties _ (shift_le_shift_of_pow _ _)
  choose L hL hle hlim using lim
  have step (n : ℕ) : L n = L (n + 1) ⊔ T.nat_poly_bound_growth_bound_predicates n (T.o.pow ι) := by
    have hs := by simpa only [succ_sup_identity] using tendsto_rel_sup_preserved (hlim (n + 1)) (T.nat_poly_bound_growth_bound_predicates n (T.o.pow ι))
    have le k : L (n + 1) ⊔ T.nat_poly_bound_growth_bound_predicates n (T.o.pow ι) ≤ T.holds_for_small_eta n (A k) :=
      succ_sup_identity n (A k) ▸ sup_le_sup_right (hle _ k) _
    exact le_antisymm (le_of_rel_tendsto_zero (B := fun _ => _) hs (hle n) fun _ => le_rfl)
      (le_of_rel_tendsto_zero (B := fun _ => _) (hlim n) le fun _ => le_rfl)
  exact (T.limit L hL step).imp fun S ⟨hS, hw⟩ =>
    ⟨hS, fun n => (show T.holds_for_small_eta n S = L n from hw n) ▸ ⟨hle n, hlim n⟩⟩

theorem monotone_seq_in_C_has_sup (hA : ∀ k, A k ∈ T.C ι) (mono : Monotone A) (hU : U ∈ T.C ι)
    (hAU : ∀ k, A k ≤ U) :
    ∃ S ∈ T.C ι, ∀ n : ℕ,
      (∀ k, T.holds_for_small_eta n (A k) ≤ T.holds_for_small_eta n S) ∧
        Tendsto (fun k => T.rel (T.holds_for_small_eta n S) (T.holds_for_small_eta n (A k))) atTop (𝓝 0) := by
  have lim (n : ℕ) := monotone_seq_has_limit_flow_shift_convergence (A := fun k => T.holds_for_small_eta n (A k)) (fun k => sub_one_mem_C _ (hA k))
    (fun k l h => shift_monotone_sub _ (mono h)) (scaled_rel_finite n hU) fun k =>
      (T.rel_mono_left_modular_lattice_metric_3 (shift_monotone_sub _ (hAU k)) _).trans (T.rel_antitone_right_submodule_relation_properties _ (shift_le_shift_of_pow _ _))
  choose L hL hle hlim using lim
  have step (n : ℕ) : L n = L (n + 1) ⊔ T.nat_poly_bound_growth_bound_predicates n (T.o.pow ι) := by
    have hs := by simpa only [succ_sup_identity] using tendsto_rel_sup_preserved (hlim (n + 1)) (T.nat_poly_bound_growth_bound_predicates n (T.o.pow ι))
    have le k : T.holds_for_small_eta n (A k) ≤ L (n + 1) ⊔ T.nat_poly_bound_growth_bound_predicates n (T.o.pow ι) :=
      succ_sup_identity n (A k) ▸ sup_le_sup_right (hle _ k) _
    exact le_antisymm (le_of_rel_tendsto_zero (A := fun _ => _) (hlim n) (fun _ => le_rfl) le)
      (le_of_rel_tendsto_zero (A := fun _ => _) hs (fun _ => le_rfl) (hle n))
  exact (T.limit L hL step).imp fun S ⟨hS, hw⟩ =>
    ⟨hS, fun n => (show T.holds_for_small_eta n S = L n from hw n) ▸ ⟨hle n, hlim n⟩⟩

theorem implies_eq_flow_shift_convergence_4 {s : Set (T.Sub ι)} (h : T.is_supremum_in_C s S) : T.sup_of_set_or_bot s = S := by
  have e : ∃ S, T.is_supremum_in_C s S := ⟨S, h⟩
  simp only [ring_like_structure_on_relation.sup_of_set_or_bot, e, ↓reduceDIte]
  exact le_antisymm (h.2.2 _ e.choose_spec.1 e.choose_spec.2.1) (e.choose_spec.2.2 _ h.1 h.2.1)

theorem sup_of_is_sup_eq {s : Set (T.Sub ι)} (h : T.is_infimum_in_C s S) : T.choose_largest_satisfying_sub s = S := by
  have e : ∃ S, T.is_infimum_in_C s S := ⟨S, h⟩
  simp only [ring_like_structure_on_relation.choose_largest_satisfying_sub, e, ↓reduceDIte]
  exact le_antisymm (e.choose_spec.2.2 _ h.1 h.2.1) (h.2.2 _ e.choose_spec.1 e.choose_spec.2.1)

theorem antitone_range_has_limit {A : ℝ → T.Sub ι} (hA : ∀ t, A t ∈ T.C ι) (anti : Antitone A) :
    ∃ S, T.is_supremum_in_C (Set.range A) S ∧
      ∀ φ, Tendsto (fun t => T.rel (A t) (T.holds_for_small_eta φ S)) atTop (𝓝 0) := by
  obtain ⟨S, hS, hle⟩ := antitone_seq_in_C_has_limit (A := fun k : ℕ => A k) (fun k => hA k)
    fun k l h => anti (Nat.cast_le.2 h)
  refine ⟨S, ⟨hS, ?_, fun B hB hBA => le_of_shift_le hB hS fun n => ?_⟩, fun φ => ?_⟩
  · rintro _ ⟨t, rfl⟩
    exact le_of_shift_le hS (hA t) fun n =>
      ((shift_zero_le_id _ S).trans ((hle n).1 ⌈t⌉₊)).trans (shift_monotone_sub _ (anti (Nat.le_ceil t)))
  · exact le_of_rel_tendsto_zero (B := fun _ => _) (hle n).2
      (fun k => (hBA _ ⟨k, rfl⟩).trans (shift_zero_le_id _ _)) fun _ => le_rfl
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((hle ⌈φ⌉₊).2.comp tendsto_nat_floor_atTop) (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    exact (T.rel_mono_left_modular_lattice_metric_3 ((anti (Nat.floor_le ht)).trans (shift_zero_le_id _ _)) _).trans
      (T.rel_antitone_right_submodule_relation_properties _ (weight_antitone_in_threshold (Nat.le_ceil φ) S))

theorem monotone_range_has_limit {A : ℝ≥0 → T.Sub ι} (hA : ∀ t, A t ∈ T.C ι) (mono : Monotone A)
    (hU : U ∈ T.C ι) (hAU : ∀ t, A t ≤ U) :
    ∃ S, T.is_infimum_in_C (Set.range A) S ∧
      ∀ φ, Tendsto (fun t => T.rel S (T.holds_for_small_eta φ (A t))) atTop (𝓝 0) := by
  obtain ⟨S, hS, hle⟩ := monotone_seq_in_C_has_sup (A := fun k : ℕ => A k) (fun k => hA k)
    (fun k l h => mono (Nat.cast_le.2 h)) hU fun k => hAU k
  refine ⟨S, ⟨hS, ?_, fun B hB hAB => le_of_shift_le hS hB fun n => ?_⟩, fun φ => ?_⟩
  · rintro _ ⟨t, rfl⟩
    exact le_of_shift_le (hA t) hS fun n =>
      ((mono (Nat.le_ceil t)).trans (shift_zero_le_id _ _)).trans ((hle n).1 ⌈t⌉₊)
  · exact le_of_rel_tendsto_zero (A := fun _ => _) (hle n).2 (fun _ => shift_zero_le_id _ _)
      fun k => shift_monotone_sub _ (hAB _ ⟨k, rfl⟩)
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((hle ⌈φ⌉₊).2.comp tendsto_nat_floor_atTop) (fun _ => zero_le) fun t => ?_
    exact (T.rel_antitone_right_submodule_relation_properties _
      ((shift_monotone_sub _ (mono (Nat.floor_le t.2))).trans (weight_antitone_in_threshold (Nat.le_ceil φ) _))).trans
      (T.rel_mono_left_modular_lattice_metric_3 (shift_zero_le_id _ S) _)

theorem rel_ne_infinity_submodule_lattice_lift (hS : S ∈ T.C ι) : T.rel S (T.o.pow ι) ≠ ∞ :=
  ne_top_of_le_ne_top (T.fin _ (sub_one_mem_C 0 hS)).1 (T.rel_mono_left_modular_lattice_metric_3 (shift_zero_le_id 0 S) _)

theorem mem_L_of_rel_pow_ne_infinity (hS : S ∈ T.C ι) (h : T.rel (T.o.pow ι) S ≠ ∞) : S ∈ T.L ι := by
  obtain ⟨B, hB, hBS, hlim⟩ := antitone_seq_has_limit_flow_shift_convergence (A := fun n : ℕ => T.holds_for_small_eta n S) (fun n => sub_one_mem_C _ hS)
    (fun m n h => weight_antitone_in_threshold (Nat.cast_le.2 h) S) h fun n =>
      (T.rel_antitone_right_submodule_relation_properties _ (shift_zero_le_id _ S)).trans <| (T.rel_sup_left_eq _ S).le.trans <|
        T.rel_mono_left_modular_lattice_metric_3 (T.infl_bound_via _ (Nat.cast_nonneg 0) _ (T.pointwise_bound ι (T.o_in_C_unit ι))) S
  exact le_antisymm (le_of_shift_le (T.pointwise_bound ι hB) hS hBS)
    (le_of_rel_tendsto_zero (B := fun _ => B) hlim (fun _ => shift_zero_le_id _ S) fun _ => le_rfl) ▸ hB

end entropy_decomposition_determinant.flow_shift_convergence
