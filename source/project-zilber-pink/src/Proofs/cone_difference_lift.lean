module
public import Proofs.p_adic_cone_construction
public import Proofs.convex_finsum_properties
public import Proofs.weight_function_kernel
public import Proofs.weighted_digit_lift
public import Proofs.measurable_log_normalize_bounds
public import Proofs.shifted_distance_inner_product
public import Proofs.probabilistic_independence_bounds_5
public import Proofs.independent_rename_partition
public import Proofs.event_probability_bounds
public import Proofs.asymptotic_relation_properties
public import Proofs.normed_cone_structure
public import Proofs.inner_product_shift_invariance
public import Proofs.moment_recurrence_orthogonality

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.Cone.sub_5
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ}

def cone_difference_lift (p : ℕ) (a : ℕ → ℝ → ℝ≥0) (m : ℕ) : ℝ → ℝ≥0 := additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (a m - a (m + 1))

def low (p : ℕ) (a : ℕ → ℝ → ℝ≥0) (m i : ℕ) : ℝ → ℝ≥0 := if i < m + 1 then cone_difference_lift p a m else 0

theorem bounded_lift_in_cone {f : ℝ → ℝ≥0} (hf : Measurable f) {B : ℝ≥0} (hB : ∀ μ, f μ ≤ B) : polynomial_function_family p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p f) := by
  refine ⟨⟨hf.indicator (show MeasurableSet (support_interval p) from measurableSet_Ioo), ⟨B, ?_⟩⟩,
    fun μ hμ => Set.indicator_of_notMem hμ f⟩
  rintro _ ⟨μ, -, rfl⟩
  exact (Set.indicator_le_self _ f μ).trans (hB μ)

theorem summable_preserves_property_p (s : Finset ℕ) {f : ℕ → ℝ → ℝ≥0} (h : ∀ q, measurable_bdd_above_on_Ico p (f q)) :
    measurable_bdd_above_on_Ico p (∑ q ∈ s, f q) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact measurable_bdd_above_on_Ico.const (p := p) 0
  | insert q s hq ih => rw [Finset.sum_insert hq]; exact (h q).add ih

omit [Fact p.Prime] in
theorem cone_telescoping_decomposition {a : ℕ → ℝ → ℝ≥0} (hanti : ∀ m μ, a (m + 1) μ ≤ a m μ) (house_zero_eq_zero_house_function_and_theta_polynomials : ∀ m, n ≤ m → a m = 0)
    {i : ℕ} (hi : i < n) (μ : ℝ) : ∑ m ∈ Finset.range n, low p a m i μ = additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (a i) μ := by
  have h_exp_threshold : ∀ m, low p a m i μ = if i ≤ m then additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (a m - a (m + 1)) μ else 0 := by
    intro m
    unfold low cone_difference_lift
    by_cases h : i < m + 1
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega)]
      rfl
  simp only [h_exp_threshold]
  by_cases hμ : μ ∈ support_interval p
  · simp only [additive_combinatorics_sieve.predicate_monotone_in_radius_v2, Set.indicator_of_mem hμ, Pi.sub_apply]
    have hA : Antitone fun m => a m μ := antitone_nat_of_succ_le fun m => hanti m μ
    have step : ∀ N, i ≤ N →
        ∑ m ∈ Finset.range N, (if i ≤ m then a m μ - a (m + 1) μ else 0) = a i μ - a N μ := by
      intro N hN
      induction N, hN using Nat.le_induction with
      | base =>
        rw [tsub_self]
        exact Finset.sum_eq_zero fun m hm => if_neg (by simp at hm; omega)
      | succ N hN ih =>
        rw [Finset.sum_range_succ, ih, if_pos hN, tsub_add_tsub_cancel (hA hN) (hA (Nat.le_succ N))]
    rw [step n hi.le, house_zero_eq_zero_house_function_and_theta_polynomials n le_rfl]
    simp
  · simp only [additive_combinatorics_sieve.predicate_monotone_in_radius_v2, Set.indicator_of_notMem hμ, ite_self, Finset.sum_const_zero]

theorem cone_finite_sum_in_cone {𝒦 : Set W.M.F} (h : convex_hull_like_set 𝒦) {u : ℕ → W.M.F} {z : W.M.F} (hz : z ∈ 𝒦) :
    ∀ k, (∀ i < k, u i ∈ 𝒦) →
      span_of_finset_pairwise (Finset.range k) u ∈ 𝒦 ∧ fin_sum_inclusion z (span_of_finset_pairwise (Finset.range k) u) = ∑ m ∈ Finset.range k, fin_sum_inclusion z (u m)
  | 0, _ => by simp [convex_finset_sum_and_digit_independence.finsum_empty_is_zero, h.zero, fin_sum_inclusion, p_adic_norm_formula]
  | k + 1, hu => by
    obtain ⟨hm, hs⟩ := cone_finite_sum_in_cone h hz k fun i hi => hu i (by omega)
    rw [convex_finset_sum_and_digit_independence.finsum_range_succ h hu, Finset.sum_range_succ, h.add _ hm _ (hu k (by omega)) _ hz, hs]
    exact ⟨h.box _ hm _ (hu k (by omega)), rfl⟩

variable {W' : alg_closure_zmod_p_probabilistic_independence_bounds p}

theorem cone_box_operation_associative {𝒦 : Set W'.M.F} (h : convex_hull_like_set 𝒦) {x y z : W'.M.F} (hx : x ∈ 𝒦) (hy : y ∈ 𝒦)
    (hz : z ∈ 𝒦) : (x ⊞₂ y) ⊞₂ z = x ⊞₂ (y ⊞₂ z) := by
  have e := convex_finset_sum_and_digit_independence.shift_rearrangement h hy hz hx h.zero
  simp only [normed_smul_metric_space.op_zero_right] at e
  rw [normed_smul_metric_space.op_commutativity x (y ⊞₂ z), e, normed_smul_metric_space.op_commutativity y x]

theorem cone_box_operation_commutative {𝒦 : Set W'.M.F} (h : convex_hull_like_set 𝒦) {x y r : W'.M.F} (hx : x ∈ 𝒦) (hy : y ∈ 𝒦)
    (hr : r ∈ 𝒦) : x ⊞₂ (y ⊞₂ r) = y ⊞₂ (x ⊞₂ r) := by
  rw [← cone_box_operation_associative h hx hy hr, normed_smul_metric_space.op_commutativity x y, cone_box_operation_associative h hy hx hr]

theorem cone_list_foldr_in_cone {𝒦 : Set W'.M.F} (h : convex_hull_like_set 𝒦) :
    ∀ {l : List W'.M.F}, (∀ x ∈ l, x ∈ 𝒦) → l.foldr (· ⊞₂ ·) 0 ∈ 𝒦
  | [], _ => h.zero
  | x :: l, hl => h.box _ (hl x List.mem_cons_self) _ (cone_list_foldr_in_cone h fun y hy => hl y (List.mem_cons_of_mem _ hy))

theorem foldr_perm_invariant {𝒦 : Set W'.M.F} (h : convex_hull_like_set 𝒦) {l₁ l₂ : List W'.M.F} (hp : l₁.Perm l₂) :
    (∀ x ∈ l₁, x ∈ 𝒦) → l₁.foldr (· ⊞₂ ·) 0 = l₂.foldr (· ⊞₂ ·) 0 := by
  induction hp with
  | nil => intro _; rfl
  | cons x _ ih =>
    intro hl
    simp only [List.foldr_cons]
    rw [ih fun y hy => hl y (List.mem_cons_of_mem _ hy)]
  | swap x y l =>
    intro hl
    simp only [List.foldr_cons]
    exact cone_box_operation_commutative h (hl y (by simp)) (hl x (by simp)) (cone_list_foldr_in_cone h fun z hz => hl z (by simp [hz]))
  | trans p₁ _ ih₁ ih₂ =>
    intro hl
    exact (ih₁ hl).trans (ih₂ fun z hz => hl z (p₁.symm.subset hz))

theorem finsum_mem_cone {σ : Type} {𝒦 : Set W'.M.F} (h : convex_hull_like_set 𝒦) {s : Finset σ} {u : σ → W'.M.F}
    (hu : ∀ i ∈ s, u i ∈ 𝒦) : span_of_finset_pairwise s u ∈ 𝒦 := by
  unfold span_of_finset_pairwise
  refine cone_list_foldr_in_cone h fun x hx => ?_
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
  exact hu i (Finset.mem_toList.1 hi)

theorem cone_finset_sum_insert {σ : Type} [DecidableEq σ] {𝒦 : Set W'.M.F} (h : convex_hull_like_set 𝒦) {s : Finset σ} {a : σ}
    (ha : a ∉ s) {u : σ → W'.M.F} (hu : ∀ i ∈ insert a s, u i ∈ 𝒦) : span_of_finset_pairwise (insert a s) u = u a ⊞₂ span_of_finset_pairwise s u := by
  unfold span_of_finset_pairwise
  rw [foldr_perm_invariant h ((Finset.toList_insert ha).map u) fun x hx => ?_]
  · rfl
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    exact hu i (Finset.mem_toList.1 hi)

theorem cone_finset_sum_union {σ : Type} [DecidableEq σ] {𝒦 : Set W'.M.F} (h : convex_hull_like_set 𝒦) {s t : Finset σ}
    (hd : Disjoint s t) {u : σ → W'.M.F} (hu : ∀ i ∈ s ∪ t, u i ∈ 𝒦) : span_of_finset_pairwise (s ∪ t) u = span_of_finset_pairwise s u ⊞₂ span_of_finset_pairwise t u := by
  induction s using Finset.induction_on with
  | empty => simp [convex_finset_sum_and_digit_independence.finsum_empty_is_zero]
  | insert a s ha ih =>
    have hat : a ∉ t := Finset.disjoint_left.1 hd (Finset.mem_insert_self a s)
    have hd' : Disjoint s t := Finset.disjoint_of_subset_left (Finset.subset_insert a s) hd
    have hs : ∀ i ∈ s ∪ t, u i ∈ 𝒦 := fun i hi =>
      hu i (Finset.mem_union.2 ((Finset.mem_union.1 hi).imp_left (Finset.mem_insert_of_mem)))
    rw [Finset.insert_union, cone_finset_sum_insert h (by simp [ha, hat]) fun i hi => hu i (by rwa [Finset.insert_union]),
      ih hd' hs, cone_finset_sum_insert h ha fun i hi => hu i (Finset.mem_union_left _ hi)]
    exact (cone_box_operation_associative h (hu a (by simp)) (finsum_mem_cone h fun i hi => hs i (Finset.mem_union_left _ hi))
      (finsum_mem_cone h fun i hi => hs i (Finset.mem_union_right _ hi))).symm

theorem cone_finset_sum_product {σ τ : Type} [DecidableEq σ] [DecidableEq τ] {𝒦 : Set W'.M.F} (h : convex_hull_like_set 𝒦)
    (s : Finset σ) (t : Finset τ) {u : σ × τ → W'.M.F} (hu : ∀ q, u q ∈ 𝒦) :
    span_of_finset_pairwise (s ×ˢ t) u = span_of_finset_pairwise s fun α => span_of_finset_pairwise t fun β => u (α, β) := by
  induction s using Finset.induction_on with
  | empty => simp [convex_finset_sum_and_digit_independence.finsum_empty_is_zero]
  | insert a s ha ih =>
    let f : τ ↪ σ × τ := ⟨fun b => (a, b), fun b b' e => (Prod.mk.inj e).2⟩
    have hf : ∀ b, f b = (a, b) := fun _ => rfl
    have h_set_eq_singleton : insert a s ×ˢ t = t.map f ∪ s ×ˢ t := by
      ext ⟨x, y⟩
      simp only [Finset.mem_product, Finset.mem_insert, Finset.mem_union, Finset.mem_map, hf, Prod.mk.injEq]
      aesop
    have hd : Disjoint (t.map f) (s ×ˢ t) := by
      rw [Finset.disjoint_left]
      rintro q hq hq'
      obtain ⟨b, -, rfl⟩ := Finset.mem_map.1 hq
      exact ha (Finset.mem_product.1 hq').1
    rw [h_set_eq_singleton, cone_finset_sum_union h hd fun q _ => hu q, convex_finset_sum_and_digit_independence.sum_embedding_map h f fun i _ => hu (f i), ih,
      cone_finset_sum_insert h ha fun α _ => finsum_mem_cone h fun β _ => hu (α, β)]
    rfl

end additive_combinatorics_sieve.Cone.sub_5
