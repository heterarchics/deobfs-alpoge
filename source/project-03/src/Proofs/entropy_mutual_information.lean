module
public import Proofs.uniform_approximation_chain
public import Proofs.entropy_mutual_information_2

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.entropy_axioms_and_sumset_bounds
open Finset Real NumberField IsDedekindDomain
open scoped Classical

namespace finitely_supported_weighted_measure
variable {Ω Ω' α β β' γ : Type}

private lemma entropy_formula_pushforward_entropy_formulas (μ : finitely_supported_weighted_measure Ω) (X : Ω → α) :
    μ.entropy_of_map X = ∑ ω ∈ μ.supp, -(μ.w ω * Real.log (μ.measure_of_event fun ω' => X ω' = X ω)) := by
  unfold entropy_of_map
  rw [← sum_fiberwise_of_maps_to (g := X) (t := μ.supp.image X) fun ω hω => mem_image_of_mem X hω]
  refine sum_congr rfl fun x _ => ?_
  calc negMulLog (μ.measure_of_event fun ω => X ω = x)
      = ∑ ω ∈ μ.supp with X ω = x, -(μ.w ω * Real.log (μ.measure_of_event fun ω' => X ω' = x)) := by
        simp only [negMulLog, neg_mul, sum_neg_distrib, ← sum_mul]; rfl
    _ = _ := sum_congr rfl fun ω hω => by rw [(mem_filter.1 hω).2]

private lemma entropy_level_set_invariance (μ : finitely_supported_weighted_measure Ω) (X : Ω → α) (Y : Ω → β) (h₁ : μ.y_determines_x X Y)
    (h₂ : μ.y_determines_x Y X) : μ.entropy_of_map X = μ.entropy_of_map Y := by
  rw [entropy_formula_pushforward_entropy_formulas, entropy_formula_pushforward_entropy_formulas]
  refine sum_congr rfl fun ω hω => ?_
  have : (μ.measure_of_event fun ω' => X ω' = X ω) = μ.measure_of_event fun ω' => Y ω' = Y ω := by
    unfold measure_of_event
    rw [filter_congr fun ω' h_omega_ge_half => ⟨h₁ ω' h_omega_ge_half ω hω, h₂ ω' h_omega_ge_half ω hω⟩]
  rw [this]

private lemma conditional_entropy_chain_rule (μ : finitely_supported_weighted_measure Ω) (X : Ω → α) (W : Ω → β) (W' : Ω → β') (Z : Ω → γ)
    (h₁ : μ.y_determines_x (fun ω => (X ω, W ω)) Z) (h₂ : μ.y_determines_x W' fun ω => (W ω, Z ω))
    (h₃ : μ.y_determines_x (fun ω => (W ω, Z ω)) W') : μ.conditional_entropy_entropy_mutual_information_fundamentals X W - μ.conditional_entropy_entropy_mutual_information_fundamentals X W' = μ.conditional_entropy_entropy_mutual_information_fundamentals Z W := by
  unfold conditional_entropy_entropy_mutual_information_fundamentals
  have e₁ : μ.entropy_of_map (fun ω => (X ω, W ω)) = μ.entropy_of_map fun ω => (X ω, W ω, Z ω) :=
    entropy_level_set_invariance _ _ _ (fun ω hω ω' h_omega_ge_half h => by
        simp only [Prod.mk.injEq] at h ⊢
        exact ⟨h.1, h.2, h₁ ω hω ω' h_omega_ge_half (by simp only [Prod.mk.injEq]; exact ⟨h.1, h.2⟩)⟩)
      fun ω _ ω' _ h => by simp only [Prod.mk.injEq] at h ⊢; exact ⟨h.1, h.2.1⟩
  have e₂ : μ.entropy_of_map (fun ω => (X ω, W' ω)) = μ.entropy_of_map fun ω => (X ω, W ω, Z ω) :=
    entropy_level_set_invariance _ _ _ (fun ω hω ω' h_omega_ge_half h => by
        simp only [Prod.mk.injEq] at h ⊢
        have h' := h₂ ω hω ω' h_omega_ge_half h.2
        simp only [Prod.mk.injEq] at h'
        exact ⟨h.1, h'⟩)
      fun ω hω ω' h_omega_ge_half h => by
        simp only [Prod.mk.injEq] at h ⊢
        exact ⟨h.1, h₃ ω hω ω' h_omega_ge_half (by simp only [Prod.mk.injEq]; exact ⟨h.2.1, h.2.2⟩)⟩
  have e₃ : μ.entropy_of_map W' = μ.entropy_of_map fun ω => (Z ω, W ω) :=
    entropy_level_set_invariance _ _ _ (fun ω hω ω' h_omega_ge_half h => by
        have h' := h₂ ω hω ω' h_omega_ge_half h
        simp only [Prod.mk.injEq] at h' ⊢
        exact ⟨h'.2, h'.1⟩)
      fun ω hω ω' h_omega_ge_half h => by
        simp only [Prod.mk.injEq] at h
        exact h₃ ω hω ω' h_omega_ge_half (by simp only [Prod.mk.injEq]; exact ⟨h.2, h.1⟩)
  rw [e₁, e₂, e₃]
  ring

private lemma probability_support_equivalence (μ : finitely_supported_weighted_measure Ω) {E F : Ω → Prop} (h : ∀ ω ∈ μ.supp, E ω ↔ F ω) :
    μ.measure_of_event E = μ.measure_of_event F := by
  unfold measure_of_event
  rw [filter_congr h]

private lemma scaled_sum_over_finite_set {s : Finset Ω} {v : Ω → ℝ} (boolean_component_weight : ∑ x ∈ s, v x = 1) (g : Ω → ℝ) (c : ℝ)
    (h : ∀ x, g x = v x * c) : ∑ x ∈ s, g x = c := by
  simp only [h, ← sum_mul, boolean_component_weight, one_mul]

private lemma marginal_probability_preservation (μ : finitely_supported_weighted_measure Ω) (ν : finitely_supported_weighted_measure Ω') (hμ : ∑ ω ∈ μ.supp, μ.w ω = 1) (E : Ω' → Prop) :
    (μ.finset_prod_x ν).measure_of_event (fun ω => E ω.2) = ν.measure_of_event E := by
  simp only [measure_of_event, finitely_supported_weighted_measure.finset_prod_x, sum_filter, sum_product_right]
  refine sum_congr rfl fun y _ => ?_
  by_cases hy : E y
  · simp only [hy, ite_true]
    exact scaled_sum_over_finite_set hμ _ _ fun x => by ring
  · simp [hy]

private lemma fst_expectation_of_product_measure (μ : finitely_supported_weighted_measure Ω) (ν : finitely_supported_weighted_measure Ω') (hν : ∑ ω ∈ ν.supp, ν.w ω = 1) (X : Ω → α) :
    (μ.finset_prod_x ν).entropy_of_map (fun ω => X ω.1) = μ.entropy_of_map X := by
  rw [entropy_formula_pushforward_entropy_formulas, entropy_formula_pushforward_entropy_formulas]
  have hp : ∀ ω : Ω × Ω', ((μ.finset_prod_x ν).measure_of_event fun ω' => X ω'.1 = X ω.1) = μ.measure_of_event fun ω' => X ω' = X ω.1 := by
    intro ω
    simp only [measure_of_event, finitely_supported_weighted_measure.finset_prod_x, sum_filter, sum_product]
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : X x = X ω.1
    · simp only [hx, ite_true]
      exact scaled_sum_over_finite_set hν _ _ fun y => by ring
    · simp [hx]
  simp only [hp]
  simp only [finitely_supported_weighted_measure.finset_prod_x, sum_product]
  exact sum_congr rfl fun x _ => scaled_sum_over_finite_set hν _ _ fun y => by ring

private lemma snd_expectation_of_product_measure (μ : finitely_supported_weighted_measure Ω) (ν : finitely_supported_weighted_measure Ω') (hμ : ∑ ω ∈ μ.supp, μ.w ω = 1) (Y : Ω' → α) :
    (μ.finset_prod_x ν).entropy_of_map (fun ω => Y ω.2) = ν.entropy_of_map Y := by
  rw [entropy_formula_pushforward_entropy_formulas, entropy_formula_pushforward_entropy_formulas]
  have hp : ∀ ω : Ω × Ω', ((μ.finset_prod_x ν).measure_of_event fun ω' => Y ω'.2 = Y ω.2) = ν.measure_of_event fun ω' => Y ω' = Y ω.2 :=
    fun ω => marginal_probability_preservation μ ν hμ fun ω' => Y ω' = Y ω.2
  simp only [hp]
  simp only [finitely_supported_weighted_measure.finset_prod_x, sum_product_right]
  exact sum_congr rfl fun y _ => scaled_sum_over_finite_set hμ _ _ fun x => by ring

private lemma fst_covariance_of_product_measure (μ : finitely_supported_weighted_measure Ω) (ν : finitely_supported_weighted_measure Ω') (hν : ∑ ω ∈ ν.supp, ν.w ω = 1) (X : Ω → α) (Y : Ω → β) :
    (μ.finset_prod_x ν).conditional_entropy_entropy_mutual_information_fundamentals (fun ω => X ω.1) (fun ω => Y ω.1) = μ.conditional_entropy_entropy_mutual_information_fundamentals X Y :=
  congrArg₂ (· - ·) (fst_expectation_of_product_measure μ ν hν fun ω => (X ω, Y ω)) (fst_expectation_of_product_measure μ ν hν Y)

private lemma mutual_info_product_collapse (μ : finitely_supported_weighted_measure Ω) (ν : finitely_supported_weighted_measure Ω') (hμ : ∑ ω ∈ μ.supp, μ.w ω = 1) (X : Ω' → α) (Y : Ω' → β) :
    (μ.finset_prod_x ν).conditional_entropy_entropy_mutual_information_fundamentals (fun ω => X ω.2) (fun ω => Y ω.2) = ν.conditional_entropy_entropy_mutual_information_fundamentals X Y :=
  congrArg₂ (· - ·) (snd_expectation_of_product_measure μ ν hμ fun ω => (X ω, Y ω)) (snd_expectation_of_product_measure μ ν hμ Y)

private lemma snd_variance_of_product_measure (μ : finitely_supported_weighted_measure Ω) (ν : finitely_supported_weighted_measure Ω') (hμ : ∑ ω ∈ μ.supp, μ.w ω = 1) (g : Ω' → ℝ) :
    (μ.finset_prod_x ν).expected_value (fun ω => g ω.2) = ν.expected_value g := by
  simp only [expected_value, finitely_supported_weighted_measure.finset_prod_x, sum_product_right]
  exact sum_congr rfl fun y _ => scaled_sum_over_finite_set hμ _ _ fun x => by ring

private lemma expectation_nonneg_of_nonneg {μ : finitely_supported_weighted_measure Ω} (hμ : μ.is_probability_measure_entropy_mutual_information_fundamentals) {g : Ω → ℝ} (hg : ∀ ω, 0 ≤ g ω) : 0 ≤ μ.expected_value g :=
  sum_nonneg fun ω _ => mul_nonneg (hμ.1 ω) (hg ω)

private lemma finite_measure_probability {s : Finset Ω} (hs : s.Nonempty) : (uniformly_bounded_finite_collection s).is_probability_measure_entropy_mutual_information_fundamentals := by
  refine ⟨fun _ => by simp only [uniformly_bounded_finite_collection]; positivity, ?_⟩
  simp only [uniformly_bounded_finite_collection, sum_const, nsmul_eq_mul]
  exact mul_one_div_cancel (by exact_mod_cast hs.card_pos.ne')

private lemma prod_measure_is_probability {μ : finitely_supported_weighted_measure Ω} {ν : finitely_supported_weighted_measure Ω'} (hμ : μ.is_probability_measure_entropy_mutual_information_fundamentals) (hν : ν.is_probability_measure_entropy_mutual_information_fundamentals) : (μ.finset_prod_x ν).is_probability_measure_entropy_mutual_information_fundamentals := by
  refine ⟨fun p => mul_nonneg (hμ.1 _) (hν.1 _), ?_⟩
  simp only [finitely_supported_weighted_measure.finset_prod_x, sum_product, ← mul_sum, hν.2, mul_one, hμ.2]

private lemma uniform_measure_of_set (s : Finset Ω) (E : Ω → Prop) : (uniformly_bounded_finite_collection s).measure_of_event E = #(s.filter E) / #s := by
  simp only [measure_of_event, uniformly_bounded_finite_collection, sum_const, nsmul_eq_mul, mul_one_div]

private lemma prob_one_implies_ae {μ : finitely_supported_weighted_measure Ω} (hμ : μ.is_probability_measure_entropy_mutual_information_fundamentals) (hpos : ∀ ω ∈ μ.supp, 0 < μ.w ω)
    {E : Ω → Prop} (h : μ.measure_of_event E = 1) : ∀ ω ∈ μ.supp, E ω := by
  intro ω hω
  by_contra hE
  have hsplit := sum_filter_add_sum_filter_not μ.supp E μ.w
  have hnot : 0 < ∑ x ∈ μ.supp with ¬ E x, μ.w x :=
    sum_pos' (fun x hx => (hpos x (mem_filter.1 hx).1).le) ⟨ω, mem_filter.2 ⟨hω, hE⟩, hpos ω hω⟩
  unfold measure_of_event at h
  linarith [hμ.2]

end finitely_supported_weighted_measure

private lemma exists_integer_median_split {ι : Type} (s : Finset ι) (f : ι → ℤ) :
    ∃ m : ℤ, 2 * #(s.filter (m < f ·)) ≤ #s ∧ 2 * #(s.filter (f · < m)) ≤ #s := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · exact ⟨0, by simp, by simp⟩
  let T := (s.image f).filter fun t => #s ≤ 2 * #(s.filter (f · ≤ t))
  have hT : T.Nonempty := by
    refine ⟨(s.image f).max' (hs.image f), mem_filter.2 ⟨max'_mem _ _, ?_⟩⟩
    rw [filter_true_of_mem fun x hx => le_max' _ _ (mem_image_of_mem f hx)]
    omega
  have h_applied_8 := mem_filter.1 (T.min'_mem hT)
  refine ⟨T.min' hT, ?_, ?_⟩
  · have h := card_filter_add_card_filter_not (s := s) fun x => f x ≤ T.min' hT
    simp only [not_le] at h
    omega
  · by_cases hex : ∃ x ∈ s, f x < T.min' hT
    · let U := (s.filter (f · < T.min' hT)).image f
      have hU : U.Nonempty := by
        obtain ⟨x, hx, hlt⟩ := hex
        exact ⟨f x, mem_image_of_mem f (mem_filter.2 ⟨hx, hlt⟩)⟩
      obtain ⟨x, hx, hxt⟩ := mem_image.1 (U.max'_mem hU)
      have htm : U.max' hU < T.min' hT := hxt ▸ (mem_filter.1 hx).2
      have heq : s.filter (f · < T.min' hT) = s.filter (f · ≤ U.max' hU) :=
        filter_congr fun y hy => ⟨fun h => le_max' _ _ (mem_image_of_mem f (mem_filter.2 ⟨hy, h⟩)),
          fun h => lt_of_le_of_lt h htm⟩
      have hnot : ¬ #s ≤ 2 * #(s.filter (f · ≤ U.max' hU)) := fun h =>
        (not_le.2 htm) (T.min'_le _ (mem_filter.2 ⟨hxt ▸ mem_image_of_mem f (mem_filter.1 hx).1, h⟩))
      rw [heq]
      omega
    · push Not at hex
      rw [filter_false_of_mem fun x hx => not_lt.2 (hex x hx)]
      simp

private def integer_median {ι : Type} (s : Finset ι) (f : ι → ℤ) : ℤ := (exists_integer_median_split s f).choose

private lemma integer_median_respects_setoid {ι : Type} (s : Finset ι) (r : Setoid ι) (f : ι → ℤ) {x y : ι}
    (h : r.r x y) : integer_median (s.filter (r.r x ·)) f = integer_median (s.filter (r.r y ·)) f := by
  congr 1
  exact filter_congr fun z _ => ⟨fun hz => r.iseqv.trans (r.iseqv.symm h) hz, fun hz => r.iseqv.trans h hz⟩

private lemma median_split_bound_on_equivalence_class {ι : Type} (s : Finset ι) (r : Setoid ι) (f : ι → ℤ) (l : Quotient r) (t : ℤ)
    (ht : t = 1 ∨ t = -1) :
    2 * (finitely_supported_weighted_measure.uniformly_bounded_finite_collection s).measure_of_event (fun x => Quotient.mk r x = l ∧ 0 < t * (f x - integer_median (s.filter (r.r x ·)) f)) ≤
      (finitely_supported_weighted_measure.uniformly_bounded_finite_collection s).measure_of_event fun x => Quotient.mk r x = l := by
  obtain ⟨a, rfl⟩ := Quotient.mk_surjective l
  have aeval_gen_zero : s.filter (fun x => Quotient.mk r x = Quotient.mk r a) = s.filter (r.r a ·) :=
    filter_congr fun x _ => Quotient.eq.trans ⟨r.iseqv.symm, r.iseqv.symm⟩
  have h_filter_eq : s.filter (fun x => Quotient.mk r x = Quotient.mk r a ∧
      0 < t * (f x - integer_median (s.filter (r.r x ·)) f)) =
      (s.filter (r.r a ·)).filter fun x => 0 < t * (f x - integer_median (s.filter (r.r a ·)) f) := by
    ext x
    simp only [mem_filter]
    constructor
    · rintro ⟨hx, he, hp⟩
      have hr : r.r x a := Quotient.eq.1 he
      exact ⟨⟨hx, r.iseqv.symm hr⟩, by rwa [integer_median_respects_setoid s r f hr] at hp⟩
    · rintro ⟨⟨hx, hr⟩, hp⟩
      exact ⟨hx, Quotient.sound (r.iseqv.symm hr), by rwa [integer_median_respects_setoid s r f (r.iseqv.symm hr)]⟩
  have hm : 2 * #((s.filter (r.r a ·)).filter (integer_median (s.filter (r.r a ·)) f < f ·)) ≤ #(s.filter (r.r a ·)) ∧
      2 * #((s.filter (r.r a ·)).filter (f · < integer_median (s.filter (r.r a ·)) f)) ≤ #(s.filter (r.r a ·)) :=
    (exists_integer_median_split _ f).choose_spec
  have : 2 * #((s.filter (r.r a ·)).filter fun x => 0 < t * (f x - integer_median (s.filter (r.r a ·)) f)) ≤
      #(s.filter (r.r a ·)) := by
    rcases ht with rfl | rfl
    · simpa only [one_mul, sub_pos] using hm.1
    · simpa only [neg_one_mul, neg_pos, sub_neg] using hm.2
  rw [← h_filter_eq, ← aeval_gen_zero] at this
  have key := (Nat.cast_le (α := ℝ)).2 this
  push_cast at key
  rw [finitely_supported_weighted_measure.uniform_measure_of_set, finitely_supported_weighted_measure.uniform_measure_of_set, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  convert key

private lemma valuation_mul_brunn_minkowski_lattice {K : Type} [Field K] [NumberField K] (q : HeightOneSpectrum (𝓞 K)) {a c : K} (ha : a ≠ 0)
    (hc : c ≠ 0) : valuation_log_val q (a * c) = valuation_log_val q a + valuation_log_val q c := by
  unfold valuation_log_val
  rw [map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 ha) ((Valuation.ne_zero_iff _).2 hc)]
  ring

private lemma quotient_meet_ker_iff {ι δ : Type} (r : Setoid ι) (f : ι → δ) (x y : ι) :
    Quotient.mk (r ⊓ Setoid.ker f) x = Quotient.mk (r ⊓ Setoid.ker f) y ↔
      Quotient.mk r x = Quotient.mk r y ∧ f x = f y :=
  Quotient.eq.trans (Setoid.inf_iff_and.trans (and_congr Quotient.eq.symm Setoid.ker_def))

namespace galois_descent_data_galois_descent_heights
variable {K : Type} [Field K] [NumberField K] {P : Finset (HeightOneSpectrum (𝓞 K))} {A B C : Finset K}
  {σ : galois_descent_data_galois_descent_heights K}

private lemma sigma_op_support_component_membership {ω : K × K × K} (h : ω ∈ (σ.C_measure_equals B C).supp) : ω.1 ∈ σ.A' ∧ ω.2.1 ∈ B ∧ ω.2.2 ∈ C := by
  simpa [galois_descent_data_galois_descent_heights.C_measure_equals, finitely_supported_weighted_measure.uniformly_bounded_finite_collection, mem_product] using h

private lemma sigma_op_decomposition : σ.C_measure_equals B C = (finitely_supported_weighted_measure.uniformly_bounded_finite_collection σ.A').finset_prod_x ((finitely_supported_weighted_measure.uniformly_bounded_finite_collection B).finset_prod_x (finitely_supported_weighted_measure.uniformly_bounded_finite_collection C)) := by
  simp only [galois_descent_data_galois_descent_heights.C_measure_equals, finitely_supported_weighted_measure.uniformly_bounded_finite_collection, finitely_supported_weighted_measure.finset_prod_x, card_product, Nat.cast_mul, one_div, mul_inv]

private lemma sigma_op_nonempty_support (hA : σ.A'.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty) : (σ.C_measure_equals B C).is_probability_measure_entropy_mutual_information_fundamentals :=
  finitely_supported_weighted_measure.finite_measure_probability (hA.product (hB.product hC))

private lemma F_image_has_zero_mean (τ : galois_descent_data_galois_descent_heights K) (f : galois_descent_data_galois_descent_heights K → ℝ) (h : τ.A' = σ.A') (kernel_nonzero : σ.A'.Nonempty) :
    galois_descent_data_galois_descent_heights.step_mean σ τ {σ with A' := ∅} f = f τ := by
  simp only [galois_descent_data_galois_descent_heights.step_mean, h, card_empty, Nat.cast_zero, zero_div, zero_mul, add_zero]
  rw [div_self (by exact_mod_cast kernel_nonzero.card_pos.ne'), one_mul]

private lemma sigma_op_first_component_trichotomy (hL : entropy_axioms) {ε κ : ℝ} {R₀ : ℕ} (hst : σ.bad_partition_condition P A B C ε κ R₀)
    (h_log_nonneg_15 : (0 : K) ∉ C) (hB : B.Nonempty) (hC : C.Nonempty) (bit : K → Prop) :
    (σ.C_measure_equals B C).conditional_entropy_entropy_mutual_information_fundamentals (fun ω => bit ω.1) (fun ω => Quotient.mk σ.lam ω.1) = 0 ∨
      ε * (σ.C_measure_equals B C).conditional_entropy_entropy_mutual_information_fundamentals (fun ω => bit ω.1) (fun ω => Quotient.mk σ.lam ω.1) <
        (σ.C_measure_equals B C).conditional_entropy_entropy_mutual_information_fundamentals (fun ω => bit ω.1) σ.sigma_triple_map := by
  obtain ⟨boolean_component_weight, -, -, hnc⟩ := hst
  have h_norm_sq_bound := sigma_op_nonempty_support boolean_component_weight.2.1 hB hC
  have hG := (hL (σ.C_measure_equals B C) (fun ω => bit ω.1) (fun ω => Quotient.mk σ.lam ω.1) (fun ω => bit ω.1) h_norm_sq_bound).1
  by_contra hcon
  push Not at hcon
  obtain ⟨h_min_spec, hle⟩ := hcon
  have h_sq_bound_3 : σ.ev_join_meet_defect P B C - galois_descent_data_galois_descent_heights.ev_join_meet_defect P B C {σ with lam := σ.lam ⊓ Setoid.ker bit} =
      (σ.C_measure_equals B C).conditional_entropy_entropy_mutual_information_fundamentals (fun ω => bit ω.1) σ.sigma_triple_map := by
    have h := finitely_supported_weighted_measure.conditional_entropy_chain_rule (σ.C_measure_equals B C) (fun ω => ω.2.2) σ.sigma_triple_map
      (fun ω => (ω.1 * ω.2.2, Quotient.mk (σ.lam ⊓ Setoid.ker bit) ω.1, Quotient.mk σ.mu ω.2.2))
      (fun ω => bit ω.1)
      (fun ω hω ω' _ h => by
        simp only [galois_descent_data_galois_descent_heights.sigma_triple_map, Prod.mk.injEq] at h
        obtain ⟨hc, hz, -, -⟩ := h
        have hc0 : ω.2.2 ≠ 0 := fun h0 => h_log_nonneg_15 (by rw [← h0]; exact (sigma_op_support_component_membership hω).2.2)
        rw [← hc] at hz
        exact congrArg bit (mul_right_cancel₀ hc0 hz))
      (fun ω _ ω' _ h => by
        simp only [Prod.mk.injEq, quotient_meet_ker_iff] at h
        obtain ⟨hz, ⟨hl, hb⟩, hm⟩ := h
        simp only [galois_descent_data_galois_descent_heights.sigma_triple_map, Prod.mk.injEq]
        exact ⟨⟨hz, hl, hm⟩, hb⟩)
      (fun ω _ ω' _ h => by
        simp only [galois_descent_data_galois_descent_heights.sigma_triple_map, Prod.mk.injEq] at h
        obtain ⟨⟨hz, hl, hm⟩, hb⟩ := h
        simp only [Prod.mk.injEq, quotient_meet_ker_iff]
        exact ⟨hz, ⟨hl, hb⟩, hm⟩)
    rw [← h]
    show (σ.C_measure_equals B C).conditional_entropy_entropy_mutual_information_fundamentals (fun ω => ω.1) (fun ω => (ω.1 + ω.2.1, reduce_element P σ.n ω.1)) +
        (σ.C_measure_equals B C).conditional_entropy_entropy_mutual_information_fundamentals (fun ω => ω.2.2) σ.sigma_triple_map -
      ((σ.C_measure_equals B C).conditional_entropy_entropy_mutual_information_fundamentals (fun ω => ω.1) (fun ω => (ω.1 + ω.2.1, reduce_element P σ.n ω.1)) +
        (σ.C_measure_equals B C).conditional_entropy_entropy_mutual_information_fundamentals (fun ω => ω.2.2)
          (fun ω => (ω.1 * ω.2.2, Quotient.mk (σ.lam ⊓ Setoid.ker bit) ω.1, Quotient.mk σ.mu ω.2.2))) = _
    ring
  have h_energy_eq : σ.energy_functional P B C - galois_descent_data_galois_descent_heights.energy_functional P B C {σ with lam := σ.lam ⊓ Setoid.ker bit} =
      (σ.C_measure_equals B C).conditional_entropy_entropy_mutual_information_fundamentals (fun ω => bit ω.1) (fun ω => Quotient.mk σ.lam ω.1) := by
    have h := finitely_supported_weighted_measure.conditional_entropy_chain_rule (σ.C_measure_equals B C) (fun ω => ω.1) (fun ω => Quotient.mk σ.lam ω.1)
      (fun ω => Quotient.mk (σ.lam ⊓ Setoid.ker bit) ω.1) (fun ω => bit ω.1)
      (fun ω _ ω' _ h => by simp only [Prod.mk.injEq] at h; exact congrArg bit h.1)
      (fun ω _ ω' _ h => by simp only [quotient_meet_ker_iff] at h; simp only [Prod.mk.injEq]; exact h)
      (fun ω _ ω' _ h => by simp only [Prod.mk.injEq] at h; simp only [quotient_meet_ker_iff]; exact h)
    rw [← h]
    show (σ.C_measure_equals B C).conditional_entropy_entropy_mutual_information_fundamentals (fun ω => ω.1) (fun ω => reduce_element P σ.n ω.1) +
        (σ.C_measure_equals B C).conditional_entropy_entropy_mutual_information_fundamentals (fun ω => ω.2.1) (fun ω => reduce_element P σ.n ω.2.1) +
        (σ.C_measure_equals B C).conditional_entropy_entropy_mutual_information_fundamentals (fun ω => ω.1) (fun ω => Quotient.mk σ.lam ω.1) +
        (σ.C_measure_equals B C).conditional_entropy_entropy_mutual_information_fundamentals (fun ω => ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2) +
        (σ.C_measure_equals B C).conditional_entropy_entropy_mutual_information_fundamentals (fun ω => ω.1 * ω.2.2) (fun ω => Quotient.mk σ.F (ω.1, ω.2.2)) -
      ((σ.C_measure_equals B C).conditional_entropy_entropy_mutual_information_fundamentals (fun ω => ω.1) (fun ω => reduce_element P σ.n ω.1) +
        (σ.C_measure_equals B C).conditional_entropy_entropy_mutual_information_fundamentals (fun ω => ω.2.1) (fun ω => reduce_element P σ.n ω.2.1) +
        (σ.C_measure_equals B C).conditional_entropy_entropy_mutual_information_fundamentals (fun ω => ω.1) (fun ω => Quotient.mk (σ.lam ⊓ Setoid.ker bit) ω.1) +
        (σ.C_measure_equals B C).conditional_entropy_entropy_mutual_information_fundamentals (fun ω => ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2) +
        (σ.C_measure_equals B C).conditional_entropy_entropy_mutual_information_fundamentals (fun ω => ω.1 * ω.2.2) (fun ω => Quotient.mk σ.F (ω.1, ω.2.2))) = _
    ring
  apply hnc {σ with lam := σ.lam ⊓ Setoid.ker bit} {σ with A' := ∅}
  refine ⟨⟨boolean_component_weight, Or.inl rfl, disjoint_empty_right _, union_empty _, ?_⟩, ?_, Or.inl ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨⟨le_rfl, inf_le_left, le_rfl, le_rfl⟩, le_rfl, le_rfl, le_rfl, le_rfl⟩
  · rw [F_image_has_zero_mean (σ := σ) {σ with lam := σ.lam ⊓ Setoid.ker bit} _ rfl boolean_component_weight.2.1,
      F_image_has_zero_mean (σ := σ) {σ with lam := σ.lam ⊓ Setoid.ker bit} _ rfl boolean_component_weight.2.1, h_sq_bound_3, h_energy_eq]
    exact hle
  · rw [F_image_has_zero_mean (σ := σ) {σ with lam := σ.lam ⊓ Setoid.ker bit} _ rfl boolean_component_weight.2.1]
    linarith [lt_of_le_of_ne hG (Ne.symm h_min_spec)]

private lemma sigma_op_third_component_trichotomy (hL : entropy_axioms) {ε κ : ℝ} {R₀ : ℕ} (hε : 0 < ε) (hst : σ.bad_partition_condition P A B C ε κ R₀)
    (hB : B.Nonempty) (hC : C.Nonempty) (bit : K → Prop) :
    (σ.C_measure_equals B C).conditional_entropy_entropy_mutual_information_fundamentals (fun ω => bit ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2) = 0 ∨
      ε * (σ.C_measure_equals B C).conditional_entropy_entropy_mutual_information_fundamentals (fun ω => bit ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2) <
        (σ.C_measure_equals B C).conditional_entropy_entropy_mutual_information_fundamentals (fun ω => bit ω.2.2) σ.sigma_triple_map := by
  obtain ⟨boolean_component_weight, -, -, hnc⟩ := hst
  have h_norm_sq_bound := sigma_op_nonempty_support boolean_component_weight.2.1 hB hC
  have hG := (hL (σ.C_measure_equals B C) (fun ω => bit ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2) (fun ω => bit ω.2.2)
    h_norm_sq_bound).1
  by_contra hcon
  push Not at hcon
  obtain ⟨h_min_spec, hle⟩ := hcon
  have h_v_tau_zero : galois_descent_data_galois_descent_heights.valid_basis_conditions P A C
      {σ with mu := σ.mu ⊓ Setoid.ker bit, F := σ.F ⊓ Setoid.comap Prod.snd (Setoid.ker bit)} := by
    refine ⟨boolean_component_weight.1, boolean_component_weight.2.1, fun a ha a' ha' c hc c' hc' h => ?_, fun a ha a' ha' c hc c' hc' hz hm => ?_,
      fun a ha a' ha' c hc hres => ?_⟩
    · have h' := Setoid.inf_iff_and.1 h
      exact Setoid.inf_iff_and.2 ⟨boolean_component_weight.2.2.1 a ha a' ha' c hc c' hc' h'.1, h'.2⟩
    · have hm' := Setoid.inf_iff_and.1 hm
      exact Setoid.inf_iff_and.2 ⟨boolean_component_weight.2.2.2.1 a ha a' ha' c hc c' hc' hz hm'.1, hm'.2⟩
    · exact Setoid.inf_iff_and.2 ⟨boolean_component_weight.2.2.2.2 a ha a' ha' c hc hres, (Setoid.ker_def.2 rfl : (Setoid.ker bit).r c c)⟩
  have h_sq_bound_3 : σ.ev_join_meet_defect P B C - galois_descent_data_galois_descent_heights.ev_join_meet_defect P B C
      {σ with mu := σ.mu ⊓ Setoid.ker bit, F := σ.F ⊓ Setoid.comap Prod.snd (Setoid.ker bit)} =
      (σ.C_measure_equals B C).conditional_entropy_entropy_mutual_information_fundamentals (fun ω => bit ω.2.2) σ.sigma_triple_map := by
    have h := finitely_supported_weighted_measure.conditional_entropy_chain_rule (σ.C_measure_equals B C) (fun ω => ω.2.2) σ.sigma_triple_map
      (fun ω => (ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk (σ.mu ⊓ Setoid.ker bit) ω.2.2))
      (fun ω => bit ω.2.2)
      (fun ω _ ω' _ h => by simp only [Prod.mk.injEq] at h; exact congrArg bit h.1)
      (fun ω _ ω' _ h => by
        simp only [Prod.mk.injEq, quotient_meet_ker_iff] at h
        obtain ⟨hz, hl, hm, hb⟩ := h
        simp only [galois_descent_data_galois_descent_heights.sigma_triple_map, Prod.mk.injEq]
        exact ⟨⟨hz, hl, hm⟩, hb⟩)
      (fun ω _ ω' _ h => by
        simp only [galois_descent_data_galois_descent_heights.sigma_triple_map, Prod.mk.injEq] at h
        obtain ⟨⟨hz, hl, hm⟩, hb⟩ := h
        simp only [Prod.mk.injEq, quotient_meet_ker_iff]
        exact ⟨hz, hl, hm, hb⟩)
    rw [← h]
    show (σ.C_measure_equals B C).conditional_entropy_entropy_mutual_information_fundamentals (fun ω => ω.1) (fun ω => (ω.1 + ω.2.1, reduce_element P σ.n ω.1)) +
        (σ.C_measure_equals B C).conditional_entropy_entropy_mutual_information_fundamentals (fun ω => ω.2.2) σ.sigma_triple_map -
      ((σ.C_measure_equals B C).conditional_entropy_entropy_mutual_information_fundamentals (fun ω => ω.1) (fun ω => (ω.1 + ω.2.1, reduce_element P σ.n ω.1)) +
        (σ.C_measure_equals B C).conditional_entropy_entropy_mutual_information_fundamentals (fun ω => ω.2.2)
          (fun ω => (ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk (σ.mu ⊓ Setoid.ker bit) ω.2.2))) = _
    ring
  have h_energy_eq : (σ.C_measure_equals B C).conditional_entropy_entropy_mutual_information_fundamentals (fun ω => bit ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2) ≤
      σ.energy_functional P B C - galois_descent_data_galois_descent_heights.energy_functional P B C
        {σ with mu := σ.mu ⊓ Setoid.ker bit, F := σ.F ⊓ Setoid.comap Prod.snd (Setoid.ker bit)} := by
    have h := finitely_supported_weighted_measure.conditional_entropy_chain_rule (σ.C_measure_equals B C) (fun ω => ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2)
      (fun ω => Quotient.mk (σ.mu ⊓ Setoid.ker bit) ω.2.2) (fun ω => bit ω.2.2)
      (fun ω _ ω' _ h => by simp only [Prod.mk.injEq] at h; exact congrArg bit h.1)
      (fun ω _ ω' _ h => by simp only [quotient_meet_ker_iff] at h; simp only [Prod.mk.injEq]; exact h)
      (fun ω _ ω' _ h => by simp only [Prod.mk.injEq] at h; simp only [quotient_meet_ker_iff]; exact h)
    have hF := (hL (σ.C_measure_equals B C) (fun ω => ω.1 * ω.2.2) (fun ω => Quotient.mk σ.F (ω.1, ω.2.2))
      (fun ω => Quotient.mk (σ.F ⊓ Setoid.comap Prod.snd (Setoid.ker bit)) (ω.1, ω.2.2)) h_norm_sq_bound).2.2.2.1
      (fun ω _ ω' _ h => Quotient.sound (Setoid.inf_iff_and.1 (Quotient.exact h)).1)
    show _ ≤ (σ.C_measure_equals B C).conditional_entropy_entropy_mutual_information_fundamentals (fun ω => ω.1) (fun ω => reduce_element P σ.n ω.1) +
        (σ.C_measure_equals B C).conditional_entropy_entropy_mutual_information_fundamentals (fun ω => ω.2.1) (fun ω => reduce_element P σ.n ω.2.1) +
        (σ.C_measure_equals B C).conditional_entropy_entropy_mutual_information_fundamentals (fun ω => ω.1) (fun ω => Quotient.mk σ.lam ω.1) +
        (σ.C_measure_equals B C).conditional_entropy_entropy_mutual_information_fundamentals (fun ω => ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2) +
        (σ.C_measure_equals B C).conditional_entropy_entropy_mutual_information_fundamentals (fun ω => ω.1 * ω.2.2) (fun ω => Quotient.mk σ.F (ω.1, ω.2.2)) -
      ((σ.C_measure_equals B C).conditional_entropy_entropy_mutual_information_fundamentals (fun ω => ω.1) (fun ω => reduce_element P σ.n ω.1) +
        (σ.C_measure_equals B C).conditional_entropy_entropy_mutual_information_fundamentals (fun ω => ω.2.1) (fun ω => reduce_element P σ.n ω.2.1) +
        (σ.C_measure_equals B C).conditional_entropy_entropy_mutual_information_fundamentals (fun ω => ω.1) (fun ω => Quotient.mk σ.lam ω.1) +
        (σ.C_measure_equals B C).conditional_entropy_entropy_mutual_information_fundamentals (fun ω => ω.2.2) (fun ω => Quotient.mk (σ.mu ⊓ Setoid.ker bit) ω.2.2) +
        (σ.C_measure_equals B C).conditional_entropy_entropy_mutual_information_fundamentals (fun ω => ω.1 * ω.2.2)
          (fun ω => Quotient.mk (σ.F ⊓ Setoid.comap Prod.snd (Setoid.ker bit)) (ω.1, ω.2.2)))
    linarith
  set τ : galois_descent_data_galois_descent_heights K :=
    {σ with mu := σ.mu ⊓ Setoid.ker bit, F := σ.F ⊓ Setoid.comap Prod.snd (Setoid.ker bit)} with hτ
  apply hnc τ {σ with A' := ∅}
  refine ⟨⟨h_v_tau_zero, Or.inl rfl, disjoint_empty_right _, union_empty _, ?_⟩, ?_, Or.inl ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨⟨le_rfl, le_rfl, inf_le_left, inf_le_left⟩, le_rfl, le_rfl, le_rfl, le_rfl⟩
  · rw [F_image_has_zero_mean (σ := σ) τ _ rfl boolean_component_weight.2.1, F_image_has_zero_mean (σ := σ) τ _ rfl boolean_component_weight.2.1, h_sq_bound_3]
    exact hle.trans (mul_le_mul_of_nonneg_left h_energy_eq hε.le)
  · rw [F_image_has_zero_mean (σ := σ) τ _ rfl boolean_component_weight.2.1]
    linarith [lt_of_le_of_ne hG (Ne.symm h_min_spec)]

end galois_descent_data_galois_descent_heights

end valuation_height_bounds_3.entropy_axioms_and_sumset_bounds

namespace valuation_height_bounds_3.entropy_axioms_and_sumset_bounds.growth_bound_monotonicity
open Finset Real NumberField IsDedekindDomain
open scoped Classical

theorem height_spectrum_decomposition_main : height_spectrum_decomposition_entropy_density_shifted_bounds := by
  intro ε κ κ₁ K₁ hε epsilon_minus_one_mem hκ₁ hK₁ hB R₀ K _ _ P A B C σ h_b_stable c_ne_top h_bound_37 h_log_nonneg_15 hst q hq
  have hL : entropy_axioms := main_entropy_theorem
  have hA := hst.1.2.1
  have hsA : ∑ a ∈ σ.A', (finitely_supported_weighted_measure.uniformly_bounded_finite_collection σ.A').w a = 1 := (finitely_supported_weighted_measure.finite_measure_probability hA).2
  have hsB : ∑ b ∈ B, (finitely_supported_weighted_measure.uniformly_bounded_finite_collection B).w b = 1 := (finitely_supported_weighted_measure.finite_measure_probability h_b_stable).2
  have analyticity_hyp_2 := galois_descent_data_galois_descent_heights.sigma_op_decomposition (σ := σ) (B := B) (C := C)
  set μ₂ := (finitely_supported_weighted_measure.uniformly_bounded_finite_collection B).finset_prod_x (finitely_supported_weighted_measure.uniformly_bounded_finite_collection C) with hμ₂
  have h_prod_measure_probability : μ₂.is_probability_measure_entropy_mutual_information_fundamentals := finitely_supported_weighted_measure.prod_measure_is_probability (finitely_supported_weighted_measure.finite_measure_probability h_b_stable) (finitely_supported_weighted_measure.finite_measure_probability c_ne_top)
  set median_map_x : K → ℤ := fun a => integer_median (σ.A'.filter (σ.lam.r a ·)) (valuation_log_val q) with set_def_eq
  set integer_median_map : K → ℤ := fun c => integer_median (C.filter (σ.mu.r c ·)) (valuation_log_val q) with def_integer_median
  have h_quotient_lam_unit : ∀ (l : Quotient σ.lam) (s : ℤ), s = 1 ∨ s = -1 →
      2 * (finitely_supported_weighted_measure.uniformly_bounded_finite_collection σ.A').measure_of_event (fun a => Quotient.mk σ.lam a = l ∧ 0 < s * (valuation_log_val q a - median_map_x a)) ≤
        (finitely_supported_weighted_measure.uniformly_bounded_finite_collection σ.A').measure_of_event fun a => Quotient.mk σ.lam a = l :=
    fun l s hs => median_split_bound_on_equivalence_class σ.A' σ.lam (valuation_log_val q) l s hs
  have h_unit_constraint : ∀ (l : Quotient σ.mu) (s : ℤ), s = 1 ∨ s = -1 →
      2 * μ₂.measure_of_event (fun p => Quotient.mk σ.mu p.2 = l ∧ 0 < s * (valuation_log_val q p.2 - integer_median_map p.2)) ≤
        μ₂.measure_of_event fun p => Quotient.mk σ.mu p.2 = l := by
    intro l s hs
    have e₁ : μ₂.measure_of_event (fun p => Quotient.mk σ.mu p.2 = l ∧ 0 < s * (valuation_log_val q p.2 - integer_median_map p.2)) =
        (finitely_supported_weighted_measure.uniformly_bounded_finite_collection C).measure_of_event fun c => Quotient.mk σ.mu c = l ∧ 0 < s * (valuation_log_val q c - integer_median_map c) :=
      finitely_supported_weighted_measure.marginal_probability_preservation _ _ hsB fun c => Quotient.mk σ.mu c = l ∧ 0 < s * (valuation_log_val q c - integer_median_map c)
    have e₂ : μ₂.measure_of_event (fun p => Quotient.mk σ.mu p.2 = l) = (finitely_supported_weighted_measure.uniformly_bounded_finite_collection C).measure_of_event fun c => Quotient.mk σ.mu c = l :=
      finitely_supported_weighted_measure.marginal_probability_preservation _ _ hsB fun c => Quotient.mk σ.mu c = l
    rw [e₁, e₂]
    exact median_split_bound_on_equivalence_class C σ.mu (valuation_log_val q) l s hs
  have kernel_nonzero : ∀ x ∈ σ.A', x ≠ 0 := fun x hx h0 => h_bound_37 (by rw [← h0]; exact hst.1.1 hx)
  have h_exists_derivation : ∀ x ∈ C, x ≠ 0 := fun x hx h0 => h_log_nonneg_15 (by rw [← h0]; exact hx)
  have det_bound_divisibility : ((finitely_supported_weighted_measure.uniformly_bounded_finite_collection σ.A').finset_prod_x μ₂).y_determines_x σ.sigma_triple_map
      (fun ω => (Quotient.mk σ.lam ω.1, Quotient.mk σ.mu ω.2.2, valuation_log_val q ω.1 - median_map_x ω.1 +
          (valuation_log_val q ω.2.2 - integer_median_map ω.2.2))) := by
    rw [← analyticity_hyp_2]
    intro ω hω ω' h_omega_ge_half h
    obtain ⟨ha, -, hc⟩ := galois_descent_data_galois_descent_heights.sigma_op_support_component_membership hω
    obtain ⟨ha', -, hc'⟩ := galois_descent_data_galois_descent_heights.sigma_op_support_component_membership h_omega_ge_half
    simp only [galois_descent_data_galois_descent_heights.sigma_triple_map, Prod.mk.injEq] at h
    obtain ⟨hz, hl, hm⟩ := h
    have add_order_eq_n : valuation_log_val q ω.1 + valuation_log_val q ω.2.2 = valuation_log_val q ω'.1 + valuation_log_val q ω'.2.2 := by
      rw [← valuation_mul_brunn_minkowski_lattice q (kernel_nonzero _ ha) (h_exists_derivation _ hc), ← valuation_mul_brunn_minkowski_lattice q (kernel_nonzero _ ha') (h_exists_derivation _ hc'), hz]
    have integrality_from_condition : median_map_x ω.1 = median_map_x ω'.1 := integer_median_respects_setoid σ.A' σ.lam (valuation_log_val q) (Quotient.exact hl)
    have unitary_inverse_product : integer_median_map ω.2.2 = integer_median_map ω'.2.2 := integer_median_respects_setoid C σ.mu (valuation_log_val q) (Quotient.exact hm)
    simp only [Prod.mk.injEq]
    refine ⟨hl, hm, ?_⟩
    rw [integrality_from_condition, unitary_inverse_product]
    linarith
  have h_sign_rho_bound : ∀ (s : ℤ) (ρ : ℝ), s = 1 ∨ s = -1 → 0 < ρ →
      (finitely_supported_weighted_measure.uniformly_bounded_finite_collection σ.A').conditional_entropy_entropy_mutual_information_fundamentals (fun a => ρ < ((s * (valuation_log_val q a - median_map_x a) : ℤ) : ℝ))
          (fun a => Quotient.mk σ.lam a) = 0 ∨
        ε * (finitely_supported_weighted_measure.uniformly_bounded_finite_collection σ.A').conditional_entropy_entropy_mutual_information_fundamentals (fun a => ρ < ((s * (valuation_log_val q a - median_map_x a) : ℤ) : ℝ))
          (fun a => Quotient.mk σ.lam a) <
          ((finitely_supported_weighted_measure.uniformly_bounded_finite_collection σ.A').finset_prod_x μ₂).conditional_entropy_entropy_mutual_information_fundamentals (fun ω => ρ < ((s * (valuation_log_val q ω.1 - median_map_x ω.1) : ℤ) : ℝ)) σ.sigma_triple_map := by
    intro s ρ _ _
    have h := galois_descent_data_galois_descent_heights.sigma_op_first_component_trichotomy hL hst h_log_nonneg_15 h_b_stable c_ne_top fun a => ρ < ((s * (valuation_log_val q a - median_map_x a) : ℤ) : ℝ)
    have e₁ : (σ.C_measure_equals B C).conditional_entropy_entropy_mutual_information_fundamentals (fun ω => ρ < ((s * (valuation_log_val q ω.1 - median_map_x ω.1) : ℤ) : ℝ))
        (fun ω => Quotient.mk σ.lam ω.1) = (finitely_supported_weighted_measure.uniformly_bounded_finite_collection σ.A').conditional_entropy_entropy_mutual_information_fundamentals
          (fun a => ρ < ((s * (valuation_log_val q a - median_map_x a) : ℤ) : ℝ)) (fun a => Quotient.mk σ.lam a) := by
      rw [analyticity_hyp_2]
      exact finitely_supported_weighted_measure.fst_covariance_of_product_measure (finitely_supported_weighted_measure.uniformly_bounded_finite_collection σ.A') μ₂ h_prod_measure_probability.2 (fun a => ρ < ((s * (valuation_log_val q a - median_map_x a) : ℤ) : ℝ))
        (fun a => Quotient.mk σ.lam a)
    rw [e₁, analyticity_hyp_2] at h
    exact h
  have h_sign_rho_bound_2 : ∀ (s : ℤ) (ρ : ℝ), s = 1 ∨ s = -1 → 0 < ρ →
      μ₂.conditional_entropy_entropy_mutual_information_fundamentals (fun p => ρ < ((s * (valuation_log_val q p.2 - integer_median_map p.2) : ℤ) : ℝ)) (fun p => Quotient.mk σ.mu p.2) = 0 ∨
        ε * μ₂.conditional_entropy_entropy_mutual_information_fundamentals (fun p => ρ < ((s * (valuation_log_val q p.2 - integer_median_map p.2) : ℤ) : ℝ)) (fun p => Quotient.mk σ.mu p.2) <
          ((finitely_supported_weighted_measure.uniformly_bounded_finite_collection σ.A').finset_prod_x μ₂).conditional_entropy_entropy_mutual_information_fundamentals
            (fun ω => ρ < ((s * (valuation_log_val q ω.2.2 - integer_median_map ω.2.2) : ℤ) : ℝ)) σ.sigma_triple_map := by
    intro s ρ _ _
    have h := galois_descent_data_galois_descent_heights.sigma_op_third_component_trichotomy hL hε hst h_b_stable c_ne_top fun c => ρ < ((s * (valuation_log_val q c - integer_median_map c) : ℤ) : ℝ)
    have e₁ : (σ.C_measure_equals B C).conditional_entropy_entropy_mutual_information_fundamentals (fun ω => ρ < ((s * (valuation_log_val q ω.2.2 - integer_median_map ω.2.2) : ℤ) : ℝ))
        (fun ω => Quotient.mk σ.mu ω.2.2) = μ₂.conditional_entropy_entropy_mutual_information_fundamentals
          (fun p => ρ < ((s * (valuation_log_val q p.2 - integer_median_map p.2) : ℤ) : ℝ)) (fun p => Quotient.mk σ.mu p.2) := by
      rw [analyticity_hyp_2]
      exact finitely_supported_weighted_measure.mutual_info_product_collapse (finitely_supported_weighted_measure.uniformly_bounded_finite_collection σ.A') μ₂ hsA (fun p => ρ < ((s * (valuation_log_val q p.2 - integer_median_map p.2) : ℤ) : ℝ))
        (fun p => Quotient.mk σ.mu p.2)
    rw [e₁, analyticity_hyp_2] at h
    exact h
  rcases hB (finitely_supported_weighted_measure.uniformly_bounded_finite_collection σ.A') μ₂ (fun a => valuation_log_val q a - median_map_x a) (fun a => Quotient.mk σ.lam a)
      (fun p => valuation_log_val q p.2 - integer_median_map p.2) (fun p => Quotient.mk σ.mu p.2) σ.sigma_triple_map (finitely_supported_weighted_measure.finite_measure_probability hA) h_prod_measure_probability
      h_quotient_lam_unit h_unit_constraint det_bound_divisibility h_sign_rho_bound h_sign_rho_bound_2 with house_zero_eq_zero_house_function_and_theta_polynomials | ⟨Δ, hΔ, h_indicator_eval, exp_nilpotent_intertiner⟩
  · exfalso
    have hpos : ∀ ω ∈ ((finitely_supported_weighted_measure.uniformly_bounded_finite_collection σ.A').finset_prod_x μ₂).supp, 0 < ((finitely_supported_weighted_measure.uniformly_bounded_finite_collection σ.A').finset_prod_x μ₂).w ω := fun ω _ =>
      mul_pos (one_div_pos.2 (by exact_mod_cast hA.card_pos))
        (mul_pos (one_div_pos.2 (by exact_mod_cast h_b_stable.card_pos)) (one_div_pos.2 (by exact_mod_cast c_ne_top.card_pos)))
    have cubic_diophantine_bound_for_helper_fn := finitely_supported_weighted_measure.prob_one_implies_ae (finitely_supported_weighted_measure.prod_measure_is_probability (finitely_supported_weighted_measure.finite_measure_probability hA) h_prod_measure_probability) hpos house_zero_eq_zero_house_function_and_theta_polynomials
    obtain ⟨b, hb⟩ := h_b_stable
    obtain ⟨c₀, hc₀⟩ := c_ne_top
    obtain ⟨a₀, ha₀⟩ := hA
    have h_analytic_at : ∀ a ∈ σ.A', valuation_log_val q a = median_map_x a := fun a ha => by
      have h : valuation_log_val q a - median_map_x a = 0 :=
        (cubic_diophantine_bound_for_helper_fn (a, b, c₀) (show (a, b, c₀) ∈ σ.A' ×ˢ (B ×ˢ C) from mem_product.2 ⟨ha, mem_product.2 ⟨hb, hc₀⟩⟩)).1
      omega
    have h_continuous_ext : ∀ c ∈ C, valuation_log_val q c = integer_median_map c := fun c hc => by
      have h : valuation_log_val q c - integer_median_map c = 0 :=
        (cubic_diophantine_bound_for_helper_fn (a₀, b, c) (show (a₀, b, c) ∈ σ.A' ×ˢ (B ×ˢ C) from mem_product.2 ⟨ha₀, mem_product.2 ⟨hb, hc⟩⟩)).2
      omega
    simp only [galois_descent_data_galois_descent_heights.sigma_bad_spectrum_filter, mem_filter] at hq
    rcases hq.2 with h | h
    · exact h fun a ha a' ha' hr => by
        rw [h_analytic_at a ha, h_analytic_at a' ha']
        exact integer_median_respects_setoid σ.A' σ.lam (valuation_log_val q) hr
    · exact h fun c hc c' hc' hr => by
        rw [h_continuous_ext c hc, h_continuous_ext c' hc']
        exact integer_median_respects_setoid C σ.mu (valuation_log_val q) hr
  · refine ⟨Δ, integer_median_map, hΔ, fun c _ c' _ h => integer_median_respects_setoid C σ.mu (valuation_log_val q) h, ?_, ?_⟩
    · have e : (σ.C_measure_equals B C).expected_value (fun ω => |(valuation_log_val q ω.2.2 : ℝ) - (integer_median_map ω.2.2 : ℝ)|) =
          μ₂.expected_value fun p => |((valuation_log_val q p.2 - integer_median_map p.2 : ℤ) : ℝ)| := by
        rw [analyticity_hyp_2]
        refine (finitely_supported_weighted_measure.snd_variance_of_product_measure (finitely_supported_weighted_measure.uniformly_bounded_finite_collection σ.A') μ₂ hsA fun p => |(valuation_log_val q p.2 : ℝ) - (integer_median_map p.2 : ℝ)|).trans ?_
        push_cast
        rfl
      have h_log_height_nonneg_4 : 0 ≤ (finitely_supported_weighted_measure.uniformly_bounded_finite_collection σ.A').expected_value fun a => |((valuation_log_val q a - median_map_x a : ℤ) : ℝ)| :=
        finitely_supported_weighted_measure.expectation_nonneg_of_nonneg (finitely_supported_weighted_measure.finite_measure_probability hA) fun _ => abs_nonneg _
      have h_psi_bound_2 : (finitely_supported_weighted_measure.uniformly_bounded_finite_collection σ.A').expected_value (fun a => |((valuation_log_val q a - median_map_x a : ℤ) : ℝ)|) +
          μ₂.expected_value (fun p => |((valuation_log_val q p.2 - integer_median_map p.2 : ℤ) : ℝ)|) ≤ K₁ * Δ := exp_nilpotent_intertiner
      rw [e]
      linarith
    · rw [analyticity_hyp_2]
      refine h_indicator_eval.trans (le_of_eq (finitely_supported_weighted_measure.probability_support_equivalence _ fun p hp => ?_))
      have hw : σ.sigma_triple_map p.1 = σ.sigma_triple_map p.2 := by simp only [finitely_supported_weighted_measure.indicator_embed, mem_filter] at hp; exact hp.2
      have hm : integer_median_map p.1.2.2 = integer_median_map p.2.2.2 :=
        integer_median_respects_setoid C σ.mu (valuation_log_val q) (Quotient.exact (congrArg (fun w => w.2.2) hw))
      show (Δ : ℤ) ≤ |valuation_log_val q p.1.2.2 - integer_median_map p.1.2.2 - (valuation_log_val q p.2.2.2 - integer_median_map p.2.2.2)| ↔ _
      rw [hm, sub_sub_sub_cancel_right]

end valuation_height_bounds_3.entropy_axioms_and_sumset_bounds.growth_bound_monotonicity
