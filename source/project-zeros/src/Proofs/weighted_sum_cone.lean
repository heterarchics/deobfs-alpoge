module

public import Proofs.weighted_sum_construction

@[expose] public section

noncomputable section
open scoped BigOperators NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.asymptotic_growth_and_weighted_sums.cone_weighted_sum_algebra
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space

variable {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] {𝒦 : Set X}

theorem commutativity_partial (h : convex_hull_like_set 𝒦) {x y z : X} (hx : x ∈ 𝒦) (hy : y ∈ 𝒦) (hz : z ∈ 𝒦) :
    x ⊞₂ (y ⊞₂ z) = y ⊞₂ (x ⊞₂ z) := by
  rw [← h.associativity_x hx hy hz, op_commutativity x y, h.associativity_x hy hx hz]

theorem foldr_closure (h : convex_hull_like_set 𝒦) : ∀ {l : List X}, (∀ x ∈ l, x ∈ 𝒦) → l.foldr (· ⊞₂ ·) 0 ∈ 𝒦
  | [], _ => h.zero
  | x :: _, hl => h.box _ (hl x List.mem_cons_self) _ (foldr_closure h fun y hy => hl y (List.mem_cons_of_mem _ hy))

theorem foldr_perm_invariant (h : convex_hull_like_set 𝒦) {l₁ l₂ : List X} (hp : l₁.Perm l₂) :
    (∀ x ∈ l₁, x ∈ 𝒦) → l₁.foldr (· ⊞₂ ·) 0 = l₂.foldr (· ⊞₂ ·) 0 := by
  induction hp with
  | nil => intro _; rfl
  | cons x _ ih =>
    intro hl
    simp only [List.foldr_cons]
    rw [ih fun y hy => hl y (List.mem_cons_of_mem _ hy)]
  | swap x y _ =>
    intro hl
    simp only [List.foldr_cons]
    exact commutativity_partial h (hl y (by simp)) (hl x (by simp)) (foldr_closure h fun z hz => hl z (by simp [hz]))
  | trans p₁ _ ih₁ ih₂ =>
    intro hl
    exact (ih₁ hl).trans (ih₂ fun z hz => hl z (p₁.symm.subset hz))

theorem finsum_mem_cone {σ : Type} (h : convex_hull_like_set 𝒦) {s : Finset σ} {u : σ → X} (hu : ∀ i ∈ s, u i ∈ 𝒦) :
    span_of_finset_pairwise s u ∈ 𝒦 := by
  unfold span_of_finset_pairwise
  refine foldr_closure h fun x hx => ?_
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
  exact hu i (Finset.mem_toList.1 hi)

theorem independent_sum_insert {σ : Type} [DecidableEq σ] (h : convex_hull_like_set 𝒦) {s : Finset σ} {a : σ} (ha : a ∉ s)
    {u : σ → X} (hu : ∀ i ∈ insert a s, u i ∈ 𝒦) : span_of_finset_pairwise (insert a s) u = u a ⊞₂ span_of_finset_pairwise s u := by
  unfold span_of_finset_pairwise
  rw [foldr_perm_invariant h ((Finset.toList_insert ha).map u) fun x hx => ?_]
  · rfl
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    exact hu i (Finset.mem_toList.1 hi)

def integral_step_def {ι : Type} [Fintype ι] (b : ι → X) (c : ι → ℝ≥0) : X := span_of_finset_pairwise Finset.univ fun α => c α • b α

variable {ι : Type} [Fintype ι] {b : ι → X}

theorem weighted_sum_mem_cone (h : convex_hull_like_set 𝒦) (hb : ∀ α, b α ∈ 𝒦) (c : ι → ℝ≥0) : integral_step_def b c ∈ 𝒦 :=
  finsum_mem_cone h fun α _ => h.smul _ _ (hb α)

theorem additive_zeta_cone_embedding (h : convex_hull_like_set 𝒦) (hb : ∀ α, b α ∈ 𝒦) (c c' : ι → ℝ≥0) :
    integral_step_def b c ⊞₂ integral_step_def b c' = integral_step_def b (c + c') := by
  unfold integral_step_def
  rw [← convex_finset_sum_and_digit_independence.finset_sum_distributes h (fun α _ => h.smul _ _ (hb α)) (fun α _ => h.smul _ _ (hb α))]
  exact convex_finset_sum_and_digit_independence.finset_sum_congr_modular_pair_constructions fun α _ => by rw [op_smul_add]; rfl

theorem weighted_sum_smul_weights (a : ℝ≥0) (c : ι → ℝ≥0) : a • integral_step_def b c = integral_step_def b (a • c) := by
  unfold integral_step_def
  rw [convex_finset_sum_and_digit_independence.scalar_mul_sum_commutes]
  exact convex_finset_sum_and_digit_independence.finset_sum_congr_modular_pair_constructions fun α _ => by rw [smul_smul]; rfl

theorem base_zero_as (h : convex_hull_like_set 𝒦) : integral_step_def b (0 : ι → ℝ≥0) = 0 := by
  unfold integral_step_def
  rw [convex_finset_sum_and_digit_independence.finset_sum_congr_modular_pair_constructions (v := fun _ => (0 : X)) fun α _ => by simp,
    convex_finset_sum_and_digit_independence.finsum_const h h.zero, normed_smul_metric_space.smul_zero_eq_zero_normed_cone_structure_3]

theorem sum_of_weighted_sums {σ : Type} [DecidableEq σ] (h : convex_hull_like_set 𝒦) (hb : ∀ α, b α ∈ 𝒦) (s : Finset σ)
    (c : σ → ι → ℝ≥0) : span_of_finset_pairwise s (fun j => integral_step_def b (c j)) = integral_step_def b (∑ j ∈ s, c j) := by
  induction s using Finset.induction_on with
  | empty => rw [convex_finset_sum_and_digit_independence.finsum_empty_is_zero, Finset.sum_empty, base_zero_as h]
  | insert a s ha ih =>
    rw [independent_sum_insert h ha fun i _ => weighted_sum_mem_cone h hb _, ih, additive_zeta_cone_embedding h hb, Finset.sum_insert ha]

theorem single_is_coordinate [DecidableEq ι] (h : convex_hull_like_set 𝒦) (hb : ∀ α, b α ∈ 𝒦) (α : ι) : integral_step_def b (Pi.single α 1) = b α := by
  unfold integral_step_def
  rw [← Finset.insert_erase (Finset.mem_univ α),
    independent_sum_insert h (Finset.notMem_erase α _) fun i _ => h.smul _ _ (hb i),
    convex_finset_sum_and_digit_independence.finset_sum_congr_modular_pair_constructions (v := fun _ => (0 : X)) fun i hi => by
      rw [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hi), normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3],
    convex_finset_sum_and_digit_independence.finsum_const h h.zero, normed_smul_metric_space.smul_zero_eq_zero_normed_cone_structure_3, op_zero_right, Pi.single_eq_same, one_smul]

theorem step_rank_sum_pair_formula (σ : ℕ → ℝ) (hσ : Antitone σ) {r : ℕ} (h0 : ∀ j, r ≤ j → σ j = 0) {i : ℕ} (hi : i ≤ r) :
    ∑ j ∈ Finset.Ico i r, (σ j - σ (j + 1)).toNNReal = (σ i).toNNReal := by
  rw [← Real.toNNReal_sum_of_nonneg fun j _ => sub_nonneg.2 (hσ (Nat.le_succ j)),
    Finset.sum_Ico_eq_sum_range]
  have e := Finset.sum_range_sub' (fun k => σ (i + k)) (r - i)
  simp only [Nat.add_sub_cancel' hi, h0 r le_rfl, sub_zero, add_zero] at e
  rw [← e]
  rfl

theorem abel (h : convex_hull_like_set 𝒦) {d : ℕ → X} (hd : ∀ i, d i ∈ 𝒦) (a : ℕ → ℝ≥0) (n : ℕ) :
    span_of_finset_pairwise (Finset.range n) (fun j => a j • span_of_finset_pairwise (Finset.range (j + 1)) d) =
      span_of_finset_pairwise (Finset.range n) (fun i => (∑ j ∈ Finset.Ico i n, a j) • d i) := by
  have hD : ∀ m, span_of_finset_pairwise (Finset.range m) d ∈ 𝒦 := fun m => finsum_mem_cone h fun i _ => hd i
  induction n with
  | zero => simp
  | succ n ih =>
    rw [convex_finset_sum_and_digit_independence.finsum_range_succ h (fun i _ => h.smul _ _ (hD _)), ih,
      convex_finset_sum_and_digit_independence.finsum_range_succ h (fun i _ => h.smul _ _ (hd i))]
    have e1 : span_of_finset_pairwise (Finset.range n) (fun i => (∑ j ∈ Finset.Ico i (n + 1), a j) • d i) =
        span_of_finset_pairwise (Finset.range n) (fun i => (∑ j ∈ Finset.Ico i n, a j) • d i) ⊞₂
          span_of_finset_pairwise (Finset.range n) (fun i => a n • d i) := by
      rw [← convex_finset_sum_and_digit_independence.finset_sum_distributes h (fun i _ => h.smul _ _ (hd i)) (fun i _ => h.smul _ _ (hd i))]
      refine convex_finset_sum_and_digit_independence.finset_sum_congr_modular_pair_constructions fun i hi => ?_
      rw [op_smul_add, Finset.sum_Ico_succ_top (Nat.le_of_lt (Finset.mem_range.1 hi))]
    have e2 : a n • span_of_finset_pairwise (Finset.range (n + 1)) d = span_of_finset_pairwise (Finset.range n) (fun i => a n • d i) ⊞₂ a n • d n := by
      rw [convex_finset_sum_and_digit_independence.finsum_range_succ h (fun i _ => hd i), smul_dist_add, convex_finset_sum_and_digit_independence.scalar_mul_sum_commutes]
    rw [e1, e2, Finset.sum_Ico_succ_top le_rfl, Finset.Ico_self, Finset.sum_empty, zero_add]
    exact (h.associativity_x (finsum_mem_cone h fun i _ => h.smul _ _ (hd i)) (finsum_mem_cone h fun i _ => h.smul _ _ (hd i))
      (h.smul _ _ (hd n))).symm

theorem sum_const_smul {σ : Type} [DecidableEq σ] (h : convex_hull_like_set 𝒦) {y : X} (hy : y ∈ 𝒦) (a : σ → ℝ≥0)
    (s : Finset σ) : span_of_finset_pairwise s (fun j => a j • y) = (∑ j ∈ s, a j) • y := by
  induction s using Finset.induction_on with
  | empty => rw [convex_finset_sum_and_digit_independence.finsum_empty_is_zero, Finset.sum_empty, normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3]
  | insert b s hb ih =>
    rw [independent_sum_insert h hb fun i _ => h.smul _ _ hy, ih, op_smul_add, Finset.sum_insert hb]

theorem abel_cone_identity (h : convex_hull_like_set 𝒦) {d e : ℕ → X} (hd : ∀ i, d i ∈ 𝒦) (he : ∀ i, e i ∈ 𝒦) {c : X} (hc : c ∈ 𝒦)
    (σ : ℕ → ℝ) (hσ : Antitone σ) {r : ℕ} (h0 : ∀ j, r ≤ j → σ j = 0) :
    (span_of_finset_pairwise (Finset.range r) fun j => (σ j).toNNReal • (d j ⊞₂ e j)) ⊞₂
        ((span_of_finset_pairwise (Finset.range r) fun j => (σ 0 - σ j).toNNReal • e j) ⊞₂ (σ 0).toNNReal • c) =
      span_of_finset_pairwise (Finset.range r) fun j =>
        (σ j - σ (j + 1)).toNNReal • (span_of_finset_pairwise (Finset.range (j + 1)) d ⊞₂ (span_of_finset_pairwise (Finset.range r) e ⊞₂ c)) := by
  have hE : span_of_finset_pairwise (Finset.range r) e ∈ 𝒦 := finsum_mem_cone h fun i _ => he i
  have hY : span_of_finset_pairwise (Finset.range r) e ⊞₂ c ∈ 𝒦 := h.box _ hE _ hc
  have hD : ∀ m, span_of_finset_pairwise (Finset.range m) d ∈ 𝒦 := fun m => finsum_mem_cone h fun i _ => hd i
  have hpos : ∀ j, 0 ≤ σ j := fun j => by
    rcases le_total r j with hj | hj
    · rw [h0 j hj]
    · exact (h0 r le_rfl).symm.le.trans (hσ hj)
  have inverse_complexity_factor : (span_of_finset_pairwise (Finset.range r) fun j =>
        (σ j - σ (j + 1)).toNNReal • (span_of_finset_pairwise (Finset.range (j + 1)) d ⊞₂ (span_of_finset_pairwise (Finset.range r) e ⊞₂ c))) =
      (span_of_finset_pairwise (Finset.range r) fun i => (σ i).toNNReal • d i) ⊞₂
        (σ 0).toNNReal • (span_of_finset_pairwise (Finset.range r) e ⊞₂ c) := by
    rw [convex_finset_sum_and_digit_independence.finset_sum_congr_modular_pair_constructions (v := fun j => (σ j - σ (j + 1)).toNNReal • span_of_finset_pairwise (Finset.range (j + 1)) d ⊞₂
        (σ j - σ (j + 1)).toNNReal • (span_of_finset_pairwise (Finset.range r) e ⊞₂ c)) fun j _ => smul_dist_add _ _ _,
      convex_finset_sum_and_digit_independence.finset_sum_distributes h (fun j _ => h.smul _ _ (hD _)) (fun j _ => h.smul _ _ hY), abel h hd,
      sum_const_smul h hY, Finset.range_eq_Ico, step_rank_sum_pair_formula σ hσ h0 (Nat.zero_le r), ← Finset.range_eq_Ico]
    congr 1
    exact convex_finset_sum_and_digit_independence.finset_sum_congr_modular_pair_constructions fun i hi =>
      by rw [step_rank_sum_pair_formula σ hσ h0 (Nat.le_of_lt (Finset.mem_range.1 hi))]
  rw [inverse_complexity_factor, smul_dist_add, convex_finset_sum_and_digit_independence.scalar_mul_sum_commutes]
  rw [convex_finset_sum_and_digit_independence.finset_sum_congr_modular_pair_constructions (v := fun j => (σ j).toNNReal • d j ⊞₂ (σ j).toNNReal • e j) fun j _ => smul_dist_add _ _ _,
    convex_finset_sum_and_digit_independence.finset_sum_distributes h (fun j _ => h.smul _ _ (hd j)) (fun j _ => h.smul _ _ (he j))]
  have d_n_times_sum_squared_plus_one : (span_of_finset_pairwise (Finset.range r) fun j => (σ j).toNNReal • e j) ⊞₂
      (span_of_finset_pairwise (Finset.range r) fun j => (σ 0 - σ j).toNNReal • e j) =
      span_of_finset_pairwise (Finset.range r) fun j => (σ 0).toNNReal • e j := by
    rw [← convex_finset_sum_and_digit_independence.finset_sum_distributes h (fun j _ => h.smul _ _ (he j)) (fun j _ => h.smul _ _ (he j))]
    refine convex_finset_sum_and_digit_independence.finset_sum_congr_modular_pair_constructions fun j _ => ?_
    rw [op_smul_add, ← Real.toNNReal_add (hpos j) (sub_nonneg.2 (hσ (Nat.zero_le j))), add_sub_cancel]
  have hA : (span_of_finset_pairwise (Finset.range r) fun j => (σ j).toNNReal • d j) ∈ 𝒦 := finsum_mem_cone h fun j _ => h.smul _ _ (hd j)
  have hB : (span_of_finset_pairwise (Finset.range r) fun j => (σ j).toNNReal • e j) ∈ 𝒦 := finsum_mem_cone h fun j _ => h.smul _ _ (he j)
  have hC : (span_of_finset_pairwise (Finset.range r) fun j => (σ 0 - σ j).toNNReal • e j) ∈ 𝒦 :=
    finsum_mem_cone h fun j _ => h.smul _ _ (he j)
  rw [h.associativity_x hA hB (h.box _ hC _ (h.smul _ _ hc)), ← h.associativity_x hB hC (h.smul _ _ hc), d_n_times_sum_squared_plus_one]

end spectral_character_approximation.main_structure_spectral_character_approximation.asymptotic_growth_and_weighted_sums.cone_weighted_sum_algebra

end
