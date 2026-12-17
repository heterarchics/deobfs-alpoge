module

public import Proofs.flow_level_set_properties

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace entropy_decomposition_determinant.flow_shift_convergence
open ring_like_structure_on_relation
variable {T : ring_like_structure_on_relation} {ι : Type} [Fintype ι] {S U X Y : T.Sub ι} {A B : ℕ → T.Sub ι}

theorem rel_squeeze (h : Tendsto (fun n => T.rel (A n) (B n)) atTop (𝓝 0)) (hX : ∀ n, X ≤ A n)
    (hY : ∀ n, B n ≤ Y) : X ≤ Y :=
  T.strict <| le_zero_iff.1 <| ge_of_tendsto' h fun n =>
    (T.todistance_structure_entropy_decomposition_determinant.rel_mono_left_modular_lattice_metric_2 (hX n) Y).trans (T.todistance_structure_entropy_decomposition_determinant.rel_antimono_right _ (hY n))

theorem rel_sup_tendsto_zero (h : Tendsto (fun n => T.rel (A n) (B n)) atTop (𝓝 0)) (X : T.Sub ι) :
    Tendsto (fun n => T.rel (A n ⊔ X) (B n ⊔ X)) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
    fun _ => T.todistance_structure_entropy_decomposition_determinant.rel_join_le _ _ _

theorem antitone_seq_has_inf_flow_shift_convergence (hA : ∀ n, A n ∈ T.L ι) (anti : Antitone A) {c : ℝ≥0∞} (hc : c ≠ ∞)
    (bdd : ∀ n, T.rel (A 0) (A n) ≤ c) :
    ∃ B ∈ T.L ι, (∀ n, B ≤ A n) ∧ Tendsto (fun n => T.rel (A n) B) atTop (𝓝 0) := by
  obtain ⟨B, h₀, hB⟩ := T.complete.down A anti (ne_top_of_le_ne_top hc (iSup_le bdd))
  exact ⟨B, T.closed A B hA (by simpa only [h₀, add_zero] using hB), fun n => T.strict (h₀ n), hB⟩

theorem monotone_seq_has_sup_flow_shift_convergence (hA : ∀ n, A n ∈ T.L ι) (mono : Monotone A) {c : ℝ≥0∞} (hc : c ≠ ∞)
    (bdd : ∀ n, T.rel (A n) (A 0) ≤ c) :
    ∃ B ∈ T.L ι, (∀ n, A n ≤ B) ∧ Tendsto (fun n => T.rel B (A n)) atTop (𝓝 0) := by
  obtain ⟨B, h₀, hB⟩ := T.complete.up A mono (ne_top_of_le_ne_top hc (iSup_le bdd))
  exact ⟨B, T.closed A B hA (by simpa only [h₀, zero_add] using hB), fun n => T.strict (h₀ n), hB⟩

theorem rel_shift_finite (φ : ℝ) (hS : S ∈ T.C ι) : T.rel (T.shift_join φ S) (T.power_sum_product_bound φ (T.o.pow ι)) ≠ ∞ :=
  norm_structure_entropy_decomposition_determinant.rank_relation_finite (N := T.tonorm_structure_entropy_decomposition_determinant) ⟨_, sub_one_mem_C φ hS⟩ ⟨_, flow_of_power_in_level_set φ⟩

theorem scale_join_pow_eq_scale (n : ℕ) (S : T.Sub ι) : T.shift_join (n + 1 : ℕ) S ⊔ T.power_sum_product_bound n (T.o.pow ι) = T.shift_join n S :=
  shift_idempotent_monotone (Nat.cast_le.2 n.le_succ) S

theorem antitone_seq_c_has_inf (hA : ∀ k, A k ∈ T.C ι) (anti : Antitone A) : ∃ S ∈ T.C ι, ∀ n : ℕ,
    (∀ k, T.shift_join n S ≤ T.shift_join n (A k)) ∧ Tendsto (fun k => T.rel (T.shift_join n (A k)) (T.shift_join n S)) atTop (𝓝 0) := by
  choose B mem le lim using fun n : ℕ => antitone_seq_has_inf_flow_shift_convergence (A := fun k => T.shift_join n (A k))
    (fun k => sub_one_mem_C n (hA k)) (fun k k' h => shift_monotone_flow_shift_convergence_2 n (anti h)) (rel_shift_finite n (hA 0))
    fun k => T.todistance_structure_entropy_decomposition_determinant.rel_antimono_right _ (principal_le_shift n _)
  obtain ⟨S, hS, e⟩ := T.limit B mem fun n => le_antisymm
    (rel_squeeze (rel_sup_tendsto_zero (lim (n + 1)) _) (fun k => (le n k).trans (scale_join_pow_eq_scale n _).ge) fun _ => le_rfl)
    (rel_squeeze (lim n) (fun k => (sup_le_sup_right (le (n + 1) k) _).trans (scale_join_pow_eq_scale n _).le)
      fun _ => le_rfl)
  refine ⟨S, hS, fun n => ?_⟩
  rw [show T.shift_join n S = B n from e n]
  exact ⟨le n, lim n⟩

theorem monotone_seq_c_has_sup (hA : ∀ k, A k ∈ T.C ι) (mono : Monotone A) (hU : U ∈ T.C ι) (hAU : ∀ k, A k ≤ U) :
    ∃ S ∈ T.C ι, ∀ n : ℕ,
      (∀ k, T.shift_join n (A k) ≤ T.shift_join n S) ∧ Tendsto (fun k => T.rel (T.shift_join n S) (T.shift_join n (A k))) atTop (𝓝 0) := by
  choose B mem le lim using fun n : ℕ => monotone_seq_has_sup_flow_shift_convergence (A := fun k => T.shift_join n (A k))
    (fun k => sub_one_mem_C n (hA k)) (fun k k' h => shift_monotone_flow_shift_convergence_2 n (mono h)) (rel_shift_finite n hU)
    fun k => (T.todistance_structure_entropy_decomposition_determinant.rel_mono_left_modular_lattice_metric_2 (shift_monotone_flow_shift_convergence_2 n (hAU k)) _).trans
      (T.todistance_structure_entropy_decomposition_determinant.rel_antimono_right _ (principal_le_shift n _))
  obtain ⟨S, hS, e⟩ := T.limit B mem fun n => le_antisymm
    (rel_squeeze (lim n) (fun _ => le_rfl)
      fun k => (scale_join_pow_eq_scale n _).ge.trans (sup_le_sup_right (le (n + 1) k) _))
    (rel_squeeze (rel_sup_tendsto_zero (lim (n + 1)) _) (fun _ => le_rfl) fun k => (scale_join_pow_eq_scale n _).le.trans (le n k))
  refine ⟨S, hS, fun n => ?_⟩
  rw [show T.shift_join n S = B n from e n]
  exact ⟨le n, lim n⟩

theorem implies_eq_flow_shift_convergence_2 {s : Set (T.Sub ι)} (h : T.is_supremum_in_C s S) : T.sup_of_set_or_bot s = S := by
  have ex : ∃ S, T.is_supremum_in_C s S := ⟨S, h⟩
  have h' := ex.choose_spec
  rw [sup_of_set_or_bot, dite_eq_left ex]
  exact le_antisymm (h.2.2 _ h'.1 h'.2.1) (h'.2.2 _ h.1 h.2.1)

theorem implies_eq_flow_shift_convergence_3 {s : Set (T.Sub ι)} (h : T.is_infimum_in_C s S) : T.choose_largest_satisfying_sub s = S := by
  have ex : ∃ S, T.is_infimum_in_C s S := ⟨S, h⟩
  have h' := ex.choose_spec
  rw [choose_largest_satisfying_sub, dite_eq_left ex]
  exact le_antisymm (h'.2.2 _ h.1 h.2.1) (h.2.2 _ h'.1 h'.2.1)

theorem antitone_real_seq_has_inf {A : ℝ → T.Sub ι} (hA : ∀ t, A t ∈ T.C ι) (anti : Antitone A) :
    ∃ S, T.is_supremum_in_C (Set.range A) S ∧ ∀ φ, Tendsto (fun t => T.rel (A t) (T.shift_join φ S)) atTop (𝓝 0) := by
  obtain ⟨S, hS, h⟩ := antitone_seq_c_has_inf (A := fun k => A k) (fun k => hA k)
    fun k k' hk => anti (Nat.cast_le.2 hk)
  refine ⟨S, ⟨hS, Set.forall_mem_range.2 fun t => le_of_forall_shift_le hS (hA t) fun n => ?_,
    fun B hB le => le_of_forall_shift_le hB hS fun n => ?_⟩, fun φ => ?_⟩
  · exact (f_monotone_in_scaling n S).trans (((h n).1 ⌈t⌉₊).trans (shift_monotone_flow_shift_convergence_2 n (anti (Nat.le_ceil t))))
  · exact rel_squeeze (h n).2 (fun k => (le _ ⟨k, rfl⟩).trans (f_monotone_in_scaling n _)) fun _ => le_rfl
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((h ⌈φ⌉₊).2.comp tendsto_nat_floor_atTop) (.of_forall fun _ => zero_le) ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (T.todistance_structure_entropy_decomposition_determinant.rel_mono_left_modular_lattice_metric_2 ((anti (Nat.floor_le ht)).trans (f_monotone_in_scaling _ _)) _).trans
      (T.todistance_structure_entropy_decomposition_determinant.rel_antimono_right _ (shift_antitone_shifted_submodule_shift_2 (Nat.le_ceil φ) S))

theorem monotone_nnreal_seq_has_sup {A : ℝ≥0 → T.Sub ι} (hA : ∀ t, A t ∈ T.C ι) (mono : Monotone A) (hU : U ∈ T.C ι)
    (hAU : ∀ t, A t ≤ U) :
    ∃ S, T.is_infimum_in_C (Set.range A) S ∧ ∀ φ, Tendsto (fun t => T.rel S (T.shift_join φ (A t))) atTop (𝓝 0) := by
  obtain ⟨S, hS, h⟩ := monotone_seq_c_has_sup (A := fun k => A k) (fun k => hA k)
    (fun k k' hk => mono (Nat.cast_le.2 hk)) hU fun k => hAU k
  refine ⟨S, ⟨hS, Set.forall_mem_range.2 fun t => le_of_forall_shift_le (hA t) hS fun n => ?_,
    fun B hB le => le_of_forall_shift_le hS hB fun n => ?_⟩, fun φ => ?_⟩
  · exact ((mono (Nat.le_ceil t)).trans (f_monotone_in_scaling n _)).trans ((h n).1 ⌈t⌉₊)
  · exact rel_squeeze (h n).2 (fun _ => f_monotone_in_scaling n S) fun k => shift_monotone_flow_shift_convergence_2 n (le _ ⟨k, rfl⟩)
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((h ⌈φ⌉₊).2.comp tendsto_nat_floor_atTop) (fun _ => zero_le) fun t => ?_
    exact (T.todistance_structure_entropy_decomposition_determinant.rel_mono_left_modular_lattice_metric_2 (f_monotone_in_scaling _ S) _).trans (T.todistance_structure_entropy_decomposition_determinant.rel_antimono_right _
      ((shift_antitone_shifted_submodule_shift_2 (Nat.le_ceil φ) _).trans (shift_monotone_flow_shift_convergence_2 φ (mono (Nat.floor_le zero_le)))))

theorem rel_c_pow_finite (hS : S ∈ T.C ι) : T.rel S (T.o.pow ι) ≠ ∞ :=
  ne_top_of_le_ne_top (T.fin _ (sub_one_mem_C 0 hS)).1 (T.todistance_structure_entropy_decomposition_determinant.rel_mono_left_modular_lattice_metric_2 (f_monotone_in_scaling 0 S) _)

theorem rel_pow_c_finite_implies_lower (hS : S ∈ T.C ι) (h : T.rel (T.o.pow ι) S ≠ ∞) : S ∈ T.L ι := by
  obtain ⟨B, hB, le, lim⟩ := antitone_seq_has_inf_flow_shift_convergence (A := fun n => T.shift_join n S) (fun n => sub_one_mem_C n hS)
    (fun n n' hn => shift_antitone_shifted_submodule_shift_2 (Nat.cast_le.2 hn) S) (ENNReal.add_ne_top.2 ⟨(T.fin _ (sub_one_mem_C (0 : ℕ) hS)).1, h⟩)
    fun n => (T.rel_triangle_inequality_modular_lattice_metric_3 _ (T.o.pow ι) _).trans
      (add_le_add_right (T.todistance_structure_entropy_decomposition_determinant.rel_antimono_right _ (f_monotone_in_scaling n S)) _)
  rwa [le_antisymm (rel_squeeze lim (fun n => f_monotone_in_scaling n S) fun _ => le_rfl) (le_of_forall_shift_le (T.pointwise_bound ι hB) hS le)]

end entropy_decomposition_determinant.flow_shift_convergence
