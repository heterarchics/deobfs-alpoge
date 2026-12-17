module
public import Auxiliary.entropy_color_count
public import Mathlib.Analysis.SpecificLimits.Basic
public import Auxiliary.growth_data_gamma_bounds
public import Auxiliary.permutation_centralizer_bounds
public import Mathlib.Order.PiLex
public import Mathlib.Data.Prod.Lex
public import Auxiliary.sorting_network
public import Auxiliary.pseudo_random_cut_rank_bound
public import Auxiliary.character_sum_fourier
public import Auxiliary.gray_code_binary_enumeration
public import Mathlib.RingTheory.Localization.FractionRing

@[expose] public section


namespace cone_color_count
open Finset Filter Topology

lemma closed_set_extension_at_closure {A Z : Type} [TopologicalSpace A] {s : Set A} {t : Set (A × (Z → Z → ℝ))}
    (ht : IsClosed t) (norm_cone_card_bound : Z → Z → A → ℝ) (hb : ∀ z w, Continuous (norm_cone_card_bound z w))
    (H : ∀ a ∈ s, ∃ b, (a, b) ∈ t ∧ ∀ z w, 0 ≤ b z w ∧ b z w ≤ norm_cone_card_bound z w a) {a} (ha : a ∈ closure s) :
    ∃ b, (a, b) ∈ t := by
  choose! E hE using H
  obtain ⟨U, hU, h_all_in_k0⟩ := mem_closure_iff_ultrafilter.1 ha
  have : ∀ z w, ∃ c, Tendsto (fun x => E x z w) U (𝓝 c) := fun z w => by
    obtain ⟨c, -, hc⟩ := isCompact_Icc.ultrafilter_le_nhds (U.map fun x => E x z w)
      (tendsto_principal.2 (by
        filter_upwards [hU, ((hb z w).continuousAt.mono_left h_all_in_k0).eventually_lt_const
          (lt_add_one _)] with x hx hl
        exact ⟨((hE x hx).2 z w).1, ((hE x hx).2 z w).2.trans hl.le⟩))
    exact ⟨c, hc⟩
  choose b hb' using this
  refine ⟨b, ht.mem_of_tendsto ((tendsto_id.mono_left h_all_in_k0).prodMk_nhds
    (tendsto_pi_nhds.2 fun z => tendsto_pi_nhds.2 (hb' z))) ?_⟩
  filter_upwards [hU] with x hx using (hE x hx).1

variable {K : Type} [Field K] {Y : Type}

def Base (K Y : Type) [Field K] : Set (Y → Y → ℝ) := {D | ∃ (V : Type) (_ : Fintype V)
  (_ : DecidableEq V) (_ : Inhabited V) (φ : indexed_function K V → ℝ) (s : ℝ) (f : Y → V), multiplicative_submultiplicative φ ∧ 0 < s ∧
  D = fun x y => s * d φ (f x) (f y)}

lemma Base.norm_cone_card_bound {Z : Type} {D : Z → Z → ℝ} (h : D ∈ Base K Z) (and_of_pred : Z → Z) (z w : Z) :
    0 ≤ D z w ∧ D z w ≤ D (and_of_pred z) z + D (and_of_pred z) (and_of_pred w) + D (and_of_pred w) w := by
  obtain ⟨V, _, _, _, φ, s, f, hφ, s0, rfl⟩ := h
  have := hφ.partial_unit_update (f z) (f (and_of_pred z)) (f w)
  have := hφ.partial_unit_update (f (and_of_pred z)) (f (and_of_pred w)) (f w)
  exact ⟨mul_nonneg s0.le (hφ.d_is_nonneg ..), by nlinarith [distance_symmetric_cone_color_count (φ := φ) (f z) (f (and_of_pred z))]⟩

lemma Base.base_sum_embedding {D} (h : D ∈ Base K Y) {ε : ℝ} (ε0 : 0 < ε) : ∃ d' ∈ Base K (Y ⊕ Y × Y × ℝ),
    (∀ u v, d' (.inl u) (.inl v) = D u v) ∧ (∀ x y r, d' (.inl x) (.inr (x, y, r)) ≤ D x y) ∧
    ∀ r, 0 ≤ r → r ≤ 1 → ∀ x y, d' (.inl x) (.inr (x, y, r)) ≤ r * D x y ∧
      d' (.inr (x, y, r)) (.inl y) ≤ (1 - r) * D x y + ε ∧
      (∀ r', r ≤ r' → r' ≤ 1 → d' (.inr (x, y, r)) (.inr (x, y, r')) ≤ (r' - r) * D x y + ε) ∧
      ∀ x' y', d' (.inr (x, y, r)) (.inr (x', y', r)) ≤ (1 - r) * D x x' + r * D y y' + ε := by
  obtain ⟨V, _, _, _, φ, s, f, hφ, s0, rfl⟩ := h
  obtain ⟨n, hn⟩ := exists_nat_gt (s / ε)
  have n0 : (0:ℝ) < n := (div_pos s0 ε0).trans hn
  have snoc_extend : s < n * ε := (div_lt_iff₀ ε0).1 hn
  let W := V ⊕ V × V × Fin (n + 1)
  let σ : ℕ → W → V := fun ω => Sum.elim id fun t => if ω < (t.2.2 : ℕ) then t.2.1 else t.1
  obtain ⟨φ', h', -, e, H⟩ := hφ.matrix_patch (W := W) Sum.inl (Nat.cast_pos.1 n0) σ fun _ _ => rfl
  let k : ℝ → ℕ := fun r => min ⌊r * n⌋₊ n
  have mk_pair_from_group_elem : ∀ r, k r ≤ n := fun r => min_le_right _ _
  have of_product : ∀ r, 0 ≤ r → r ≤ 1 → (k r : ℝ) ≤ r * n ∧ r * n < k r + 1 := fun r poly_f r1 => by
    simp only [k, min_eq_left (Nat.floor_le_of_le (by nlinarith) : ⌊r * n⌋₊ ≤ n)]
    exact ⟨Nat.floor_le (by positivity), Nat.lt_floor_add_one _⟩
  let F : Y ⊕ Y × Y × ℝ → W := Sum.elim (fun x => .inl (f x))
    fun t => .inr (f t.1, f t.2.1, ⟨k t.2.2, Nat.lt_succ_of_le (mk_pair_from_group_elem _)⟩)
  have w_param : ∀ ω x, σ ω (F (.inl x)) = f x := fun _ _ => rfl
  have equiv_relabeling : ∀ ω t, σ ω (F (.inr t)) = if ω < k t.2.2 then f t.2.1 else f t.1 := fun _ _ => rfl
  have B : ∀ a b M, s * ∑ ω ∈ range n, d φ (σ ω a) (σ ω b) ≤ M * n → s * d φ' a b ≤ M :=
    fun a b M h => by nlinarith [H a b]
  have S : ∀ j ≤ n, ∀ a b c e, ∑ ω ∈ range n, d φ (if ω < j then a else b)
      (if ω < j then c else e) = j * d φ a c + (n - j : ℝ) * d φ b e := fun j hj a b c e => by
    simp only [apply_ite₂ (d φ)]
    rw [← sum_range_add_sum_Ico _ hj, sum_ite_of_true fun _ => mem_range.1,
      sum_ite_of_false fun ω h => (mem_Ico.1 h).1.not_gt]
    simp [Nat.cast_sub hj]
  refine ⟨fun p q => s * d φ' (F p) (F q), ⟨W, inferInstance, inferInstance, inferInstance, φ',
    s, F, h', s0, rfl⟩, fun u v => congrArg (s * ·) (e ..), fun x y r => ?_,
    fun r poly_f r1 x y => ?_⟩
  · refine B _ _ _ ?_
    have := S (k r) (mk_pair_from_group_elem r) (f x) (f x) (f y) (f x)
    have h_kr_le_n : (k r : ℝ) ≤ n := by exact_mod_cast mk_pair_from_group_elem r
    simp only [w_param, equiv_relabeling, ite_self, hφ.distance_self_zero_cone_color_count, mul_zero, add_zero] at this ⊢
    rw [this]
    nlinarith [mul_nonneg (mul_nonneg s0.le (hφ.d_is_nonneg (f x) (f y))) (sub_nonneg.2 h_kr_le_n)]
  obtain ⟨ceiling_quotient_formula, degree_formula_local_embedding_approximation⟩ := of_product r poly_f r1
  refine ⟨B _ _ _ ?_, B _ _ _ ?_, fun r' h1 h2 => B _ _ _ ?_, fun x' y' => B _ _ _ ?_⟩
  · have := S (k r) (mk_pair_from_group_elem r) (f x) (f x) (f y) (f x)
    simp only [w_param, equiv_relabeling, ite_self, hφ.distance_self_zero_cone_color_count, mul_zero, add_zero] at this ⊢
    rw [this]
    nlinarith [mul_le_mul_of_nonneg_left ceiling_quotient_formula (mul_nonneg s0.le (hφ.d_is_nonneg (f x) (f y)))]
  · have := S (k r) (mk_pair_from_group_elem r) (f y) (f x) (f y) (f y)
    simp only [w_param, equiv_relabeling, ite_self, hφ.distance_self_zero_cone_color_count, mul_zero, zero_add] at this ⊢
    rw [this]
    nlinarith [mul_le_mul_of_nonneg_left degree_formula_local_embedding_approximation.le (mul_nonneg s0.le (hφ.d_is_nonneg (f x) (f y))),
      mul_le_mul_of_nonneg_left (hφ.distance_bounded_by_one (f x) (f y)) s0.le]
  · obtain ⟨k1', action_intertwines_real⟩ := of_product r' (poly_f.trans h1) h2
    have km : k r ≤ k r' := min_le_min_right _ (Nat.floor_mono (by nlinarith))
    have := hφ.sum_split_if_inequality km (mk_pair_from_group_elem r') (f y) (f y) (f x)
    simp only [equiv_relabeling, hφ.distance_self_zero_cone_color_count, mul_zero, zero_add] at this ⊢
    rw [this]
    have : (k r' : ℝ) - k r ≤ (r' - r) * n + 1 := by linarith
    nlinarith [mul_le_mul_of_nonneg_left this (mul_nonneg s0.le (hφ.d_is_nonneg (f x) (f y))),
      mul_le_mul_of_nonneg_left (hφ.distance_bounded_by_one (f x) (f y)) s0.le]
  · have := S (k r) (mk_pair_from_group_elem r) (f y) (f x) (f y') (f x')
    simp only [equiv_relabeling] at this ⊢
    rw [this]
    have := mul_le_one₀ (by linarith : r * n - k r ≤ 1) (hφ.d_is_nonneg (f x) (f x'))
      (hφ.distance_bounded_by_one (f x) (f x'))
    nlinarith [mul_le_mul_of_nonneg_left this s0.le,
      mul_nonneg s0.le (mul_nonneg (sub_nonneg.2 ceiling_quotient_formula) (hφ.d_is_nonneg (f y) (f y')))]

lemma limit_height_le_a {F G : (Y → Y → ℝ) → ℝ} {D} (h : D ∈ closure (Base K Y)) (hF : Continuous F)
    (hG : Continuous G) (H : ∀ D ∈ Base K Y, F D ≤ G D) : F D ≤ G D :=
  closure_minimal H (isClosed_le hF hG) h

lemma closure_base_triangle_inequality {D} (h : D ∈ closure (Base K Y)) (x y z) : D x z ≤ D x y + D y z :=
  limit_height_le_a (F := fun D => D x z) (G := fun D => D x y + D y z) h (by fun_prop) (by fun_prop)
    fun D hD => by
      obtain ⟨V, _, _, _, φ, s, f, hφ, s0, rfl⟩ := hD
      simp only [← mul_add]
      exact mul_le_mul_of_nonneg_left (hφ.partial_unit_update ..) s0.le

end cone_color_count
