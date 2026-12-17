module
public import Proofs.sieve_parameter_context
public import Proofs.rational_approximation
public import Proofs.cone_mollifier_construction

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.normed_smul_metric_space

variable (w : main_construction_data_additive_combinatorics_sieve)

theorem disagreement_bound {m : ℕ} (E : saturation_set → ZMod m) (V V' : saturation_set → ℤ) :
    probability_x (fun ω => E ω ≠ real_span_lie m V' ω) ≤ probability_x (fun ω => E ω ≠ real_span_lie m V ω) + probability_x (fun ω => V ω ≠ V' ω) := by
  unfold probability_x
  calc e7_structure.real {ω | E ω ≠ real_span_lie m V' ω} ≤ e7_structure.real ({ω | E ω ≠ real_span_lie m V ω} ∪ {ω | V ω ≠ V' ω}) := by
        refine measureReal_mono ?_ (measure_ne_top _ _)
        intro ω hω
        by_contra hc
        simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at hc hω
        apply hω
        rw [hc.1]
        simp [real_span_lie, hc.2]
    _ ≤ e7_structure.real {ω | E ω ≠ real_span_lie m V ω} + e7_structure.real {ω | V ω ≠ V' ω} := measureReal_union_le _ _

theorem fiberwise_independent {σ : Type} [Fintype σ] [DecidableEq σ] {m : ℕ} [NeZero m] {E : σ → saturation_set → ZMod m}
    (hE : proper_analytic_action_data fun ω α => E α ω) (α : σ) : proper_analytic_action_data (E α) := by
  have hb : uniform_fiber_cardinality fun t : σ → ZMod m => t α := by
    intro c
    have key : ∀ c' : ZMod m, Nat.card {t : σ → ZMod m // t α = c'} = Nat.card {t : σ → ZMod m // t α = c} := by
      intro c'
      apply Nat.card_congr
      exact { toFun := fun t => ⟨t.1 + Pi.single α (c - c'), by simp [t.2]⟩
              invFun := fun t => ⟨t.1 - Pi.single α (c - c'), by simp [t.2]⟩
              left_inv := fun t => by ext; simp
              right_inv := fun t => by ext; simp }
    have hsum : ∑ c' : ZMod m, Nat.card {t : σ → ZMod m // t α = c'} = Fintype.card (σ → ZMod m) := by
      simp only [Nat.card_eq_fintype_card]
      rw [← Fintype.card_sigma]
      exact Fintype.card_congr (Equiv.sigmaFiberEquiv fun t : σ → ZMod m => t α)
    rw [Finset.sum_congr rfl fun c' _ => key c', Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
    rw [← hsum, mul_comm]
  simpa [Function.comp_def] using hE.comp hb

theorem main_construction_data_additive_combinatorics_sieve.sum_vanishes (w : main_construction_data_additive_combinatorics_sieve) {ι : Type} (s : Finset ι) (u : ι → w.A.M.F)
    (h : ∀ i ∈ s, (u i).step_mean = 0) : (span_of_finset_pairwise s u).step_mean = 0 := by
  unfold span_of_finset_pairwise
  have h' : ∀ i ∈ s.toList, (u i).step_mean = 0 := fun i hi => h i (Finset.mem_toList.mp hi)
  generalize s.toList = l at h'
  induction l with
  | nil => exact step_function_structure_entropy_decomposition_determinant.F_map_mean_zero
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons]
    rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, h' i (by simp), ih fun j hj => h' j (by simp [hj]), add_zero]

theorem sum_of_zero_is_zero_additive_combinatorics_sieve {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] {ι : Type} (s : Finset ι) :
    span_of_finset_pairwise s (fun _ => (0 : X)) = 0 := by
  unfold span_of_finset_pairwise
  generalize s.toList = l
  induction l with
  | nil => rfl
  | cons i l ih => simp only [List.map_cons, List.foldr_cons, ih, op_zero_right]

theorem Core.core_linear_map {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} (c : Core W) {ι : Type} (s : Finset ι)
    (u : ι → c.W'.M.F) : c.core_morphism_map (span_of_finset_pairwise s u) = span_of_finset_pairwise s fun i => c.core_morphism_map (u i) := by
  unfold span_of_finset_pairwise
  generalize s.toList = l
  induction l with
  | nil => exact c.zero_probabilistic_independence_bounds
  | cons i l ih => simp only [List.map_cons, List.foldr_cons, c.additive_probabilistic_independence_bounds, ih]

theorem independent_family_probabilistic_independence_bounds {σ : Type} [Fintype σ] [DecidableEq σ] {m : ℕ} [NeZero m] {E : σ → saturation_set → ZMod m}
    (hE : proper_analytic_action_data fun ω α => E α ω) : mutually_independent E := by
  refine ⟨fun α => (fiberwise_independent hE α).1, fun c => ?_⟩
  have h1 : probability_x (fun ω => ∀ α, E α ω = c α) = 1 / Fintype.card (σ → ZMod m) := by
    rw [← hE.2 c]
    congr 1
    funext ω
    exact propext funext_iff.symm
  rw [h1, Finset.prod_congr rfl fun α _ => (fiberwise_independent hE α).2 (c α), Finset.prod_const, Finset.card_univ,
    Fintype.card_fun, one_div_pow]
  push_cast
  rfl

theorem injective_reindex_sum {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] {σ ι : Type} [DecidableEq σ]
    [DecidableEq ι] {K : Set X} (hK : convex_hull_like_set K) (u : σ → X) (hu : ∀ α, u α ∈ K) (e : ι → σ) :
    ∀ s : Finset ι, (∀ i ∈ s, ∀ j ∈ s, e i = e j → i = j) → span_of_finset_pairwise s (fun i => u (e i)) = span_of_finset_pairwise (s.image e) u := by
  have hF : ∀ t : Finset σ, conditional_lift_independence.independent_family_independent_family_triangular_decomposition t u := fun t => ⟨K, hK, fun i _ => hu i⟩
  have hF' : ∀ t : Finset ι, conditional_lift_independence.independent_family_independent_family_triangular_decomposition t (fun i => u (e i)) := fun t => ⟨K, hK, fun i _ => hu _⟩
  intro s
  induction s using Finset.induction_on with
  | empty => intro _; simp [conditional_lift_independence.finsum_empty_is_zero]
  | insert a s ha ih =>
    intro he
    have coroot_commutes_with_other_e : ∀ i ∈ s, ∀ j ∈ s, e i = e j → i = j := fun i hi j hj => he i (by simp [hi]) j (by simp [hj])
    have h_remainder_9 : e a ∉ s.image e := by
      simp only [Finset.mem_image, not_exists, not_and]
      intro j hj h_val_lt_one_2
      exact ha ((he j (by simp [hj]) a (by simp) h_val_lt_one_2) ▸ hj)
    rw [(hF' _).finprod_insert ha, Finset.image_insert, (hF _).finprod_insert h_remainder_9, ih coroot_commutes_with_other_e]

theorem finset_sum_invariant_on_zero_complement {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] {σ : Type} [DecidableEq σ]
    {K : Set X} (hK : convex_hull_like_set K) (u : σ → X) (hu : ∀ α, u α ∈ K) :
    ∀ (n : ℕ) (t t' : Finset σ), (t \ t').card = n → t' ⊆ t → (∀ i ∈ t, i ∉ t' → u i = 0) →
      span_of_finset_pairwise t u = span_of_finset_pairwise t' u := by
  have hF : ∀ t : Finset σ, conditional_lift_independence.independent_family_independent_family_triangular_decomposition t u := fun t => ⟨K, hK, fun i _ => hu i⟩
  intro n
  induction n with
  | zero =>
    intro t t' hc hs _
    have h0 : t \ t' = ∅ := Finset.card_eq_zero.mp hc
    have : t = t' := by
      apply le_antisymm _ hs
      intro i hi
      by_contra h
      have : i ∈ t \ t' := Finset.mem_sdiff.mpr ⟨hi, h⟩
      simp [h0] at this
    rw [this]
  | succ n ih =>
    intro t t' hc hs h0
    obtain ⟨a, ha⟩ : (t \ t').Nonempty := Finset.card_pos.mp (by omega)
    rw [Finset.mem_sdiff] at ha
    rw [(hF t).erase ha.1, h0 a ha.1 ha.2, midpoint_zero_left]
    apply ih
    · rw [Finset.erase_sdiff_comm, Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ha)]
      omega
    · intro i hi
      exact Finset.mem_erase.mpr ⟨fun h => ha.2 (h ▸ hi), hs hi⟩
    · intro i hi hi'
      exact h0 i (Finset.mem_of_mem_erase hi) hi'

theorem main_construction_data_additive_combinatorics_sieve.sum_extension_by_zero_padding {σ : Type} [Fintype σ] [DecidableEq σ] {ι : Type} [DecidableEq ι]
    (P : Nat.Primes) (n : ℕ) (a : σ → ℕ → ℝ → ℝ≥0) (ha : ∀ α, decreasing_truncated_sequence_prop n (a α))
    (E : σ → saturation_set → ZMod ((P : ℕ) ^ n)) (hE : proper_analytic_action_data fun ω α => E α ω) (s : Finset ι) (e : ι → σ)
    (he : ∀ i ∈ s, ∀ j ∈ s, e i = e j → i = j) (ha0 : ∀ α, (∀ i ∈ s, e i ≠ α) → a α = 0) :
    span_of_finset_pairwise s (fun i => w.span_membership_set P n (a (e i)) (E (e i))) = span_of_finset_pairwise Finset.univ fun α => w.span_membership_set P n (a α) (E α) := by
  by_cases h7 : 7 ≤ (P : ℕ)
  · simp only [main_construction_data_additive_combinatorics_sieve.span_membership_set, dif_pos h7]
    rw [← Core.core_linear_map, ← Core.core_linear_map]
    congr 1
    have fiberwise_indep := fiberwise_independent hE
    obtain ⟨K, hK, hmem, -⟩ := exists_normed_set_containing_family (independent_family_probabilistic_independence_bounds hE) (x := fun α => mollifier_function_construction (w.sys P h7) n (a α) (E α))
      fun α => ⟨(additive_combinatorics_sieve.Cone.cone_construction_is_cone (w.sys P h7) (ha α)).valid_implies_well_formed _ (fiberwise_indep α),
        (additive_combinatorics_sieve.Cone.cone_construction_is_cone (w.sys P h7) (ha α)).eqv.span_implies (fiberwise_indep α)⟩
    rw [injective_reindex_sum hK _ hmem e s he]
    symm
    apply finset_sum_invariant_on_zero_complement hK _ hmem _ _ _ rfl (Finset.subset_univ _)
    intro α _ hα
    have hα' : ∀ i ∈ s, e i ≠ α := fun i hi h => hα (Finset.mem_image.mpr ⟨i, hi, h⟩)
    show mollifier_function_construction (w.sys P h7) n (a α) (E α) = 0
    rw [ha0 α hα']
    exact additive_combinatorics_sieve.Cone.cone_at_zero_is_zero (w.sys P h7) (fiberwise_indep α)
  · simp only [main_construction_data_additive_combinatorics_sieve.span_membership_set, dif_neg h7]
    rw [sum_of_zero_is_zero_additive_combinatorics_sieve, sum_of_zero_is_zero_additive_combinatorics_sieve]

theorem sc_ratio_lt_four_fifths (sc : sieve_parameter_context) :
    (sc.G + sc.G + 2000 * (sc.G + sc.e / 2) * (2 * (sc.G + sc.e / 2) / (sc.e / 4))) /
        (18 * sc.e ^ 2 / (sc.G + sc.e / 2) * sc.ω.Λ) < 4 / 5 := by
  have hT := sc.sc_T_lower_bound
  have h_ideal_gen_prop := sc.t_upper_bound
  have he := sc.chain_edge_lengths_positive
  have he1 : sc.e ≤ 1 / 100 := sc.degree_bound_under_map_over_morphism.trans (by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)
  have hΛ := sc.scale_bound
  set G := sc.G
  set e := sc.e
  set Λ := sc.ω.Λ
  have hG : 100 ≤ G := hT.trans h_ideal_gen_prop
  have hS : 0 < G + e / 2 := by linarith
  have hS2 : G + e / 2 ≤ 2 * G := by linarith
  have group_power_bound : G ^ 20 ≤ e ^ 3 * Λ := by
    have h1 : G ^ 20 = e ^ 20 * (G / e) ^ 20 := by field_simp
    have h2 : e ^ 20 ≤ e ^ 3 := pow_le_pow_of_le_one he.le (by linarith) (by norm_num)
    have h_norm_nonzero : 0 ≤ Λ := le_trans (by positivity) hΛ
    calc G ^ 20 = e ^ 20 * (G / e) ^ 20 := h1
      _ ≤ e ^ 3 * Λ := mul_le_mul h2 hΛ (by positivity) (by positivity)
  have pow_lower_bound_2 : (10 : ℝ) ^ 34 ≤ G ^ 17 := by
    calc (10 : ℝ) ^ 34 = 100 ^ 17 := by norm_num
      _ ≤ G ^ 17 := pow_le_pow_left₀ (by norm_num) hG 17
  have hden : 0 < 18 * e ^ 2 / (G + e / 2) * Λ := by
    have : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
    positivity
  rw [div_lt_iff₀ hden]
  have hnum : (G + G + 2000 * (G + e / 2) * (2 * (G + e / 2) / (e / 4))) * (G + e / 2) ≤ 128004 * G ^ 3 / e := by
    have z_sub_x_ne_zero : 2 * (G + e / 2) / (e / 4) = 8 * (G + e / 2) / e := by field_simp; ring
    rw [z_sub_x_ne_zero]
    have const_fn_bound : 2 * G ≤ 2 * G ^ 2 / e := by
      rw [le_div_iff₀ he]; nlinarith
    have : 2000 * (G + e / 2) * (8 * (G + e / 2) / e) ≤ 64000 * G ^ 2 / e := by
      rw [show 2000 * (G + e / 2) * (8 * (G + e / 2) / e) = 16000 * (G + e / 2) ^ 2 / e by ring]
      apply div_le_div_of_nonneg_right _ he.le
      nlinarith
    calc (G + G + 2000 * (G + e / 2) * (8 * (G + e / 2) / e)) * (G + e / 2)
        ≤ (2 * G ^ 2 / e + 64000 * G ^ 2 / e) * (2 * G) := by
          apply mul_le_mul _ hS2 hS.le (by positivity); linarith
      _ = 128004 * G ^ 3 / e := by ring
  have hrhs : 128004 * G ^ 3 / e < 4 / 5 * (18 * e ^ 2 / (G + e / 2) * Λ) * (G + e / 2) := by
    rw [show 4 / 5 * (18 * e ^ 2 / (G + e / 2) * Λ) * (G + e / 2) = 72 / 5 * e ^ 2 * Λ by field_simp; ring]
    rw [div_lt_iff₀ he]
    have : 128004 * G ^ 3 < 72 / 5 * G ^ 20 := by
      have h3 : 0 < G ^ 3 := by positivity
      have : G ^ 20 = G ^ 3 * G ^ 17 := by ring
      rw [this]; nlinarith
    nlinarith
  have h_u_pos := hS
  calc (G + G + 2000 * (G + e / 2) * (2 * (G + e / 2) / (e / 4)))
      = (G + G + 2000 * (G + e / 2) * (2 * (G + e / 2) / (e / 4))) * (G + e / 2) / (G + e / 2) := by
        field_simp
    _ < 4 / 5 * (18 * e ^ 2 / (G + e / 2) * Λ) := by
        rw [div_lt_iff₀ h_u_pos]; linarith

end additive_combinatorics_sieve
