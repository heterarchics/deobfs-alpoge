module
public import Proofs.product_entropy_bounds

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.entropy_axioms_and_sumset_bounds.neg_mul_log_and_mutual_info_bounds
open Finset Real
open scoped Classical

theorem neg_mul_log_sum_inequality {ι : Type} (s : Finset ι) (q : ι → ℝ) (k : ℕ) (hq : ∀ i ∈ s, 0 ≤ q i)
    (hk : #s ≤ k) :
    ∑ i ∈ s, negMulLog (q i) ≤ negMulLog (∑ i ∈ s, q i) + (∑ i ∈ s, q i) * Real.log k := by
  set Q := ∑ i ∈ s, q i with hQ
  have h_log_height_nonneg_2 : 0 ≤ Q := Finset.sum_nonneg hq
  rcases h_log_height_nonneg_2.eq_or_lt with h0 | hpos
  · have hz : ∀ i ∈ s, q i = 0 := (Finset.sum_eq_zero_iff_of_nonneg hq).1 h0.symm
    rw [Finset.sum_congr rfl fun i hi => by rw [hz i hi], ← h0]
    simp
  have kernel_nonzero : s.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    simp [hQ, h] at hpos
  have hcard : (0 : ℝ) < #s := by exact_mod_cast kernel_nonzero.card_pos
  have left_kernel_of_one_minus_eps : ∑ i ∈ s, (1 / (#s : ℝ)) • negMulLog (q i / Q) ≤
      negMulLog (∑ i ∈ s, (1 / (#s : ℝ)) • (q i / Q)) :=
    Real.concaveOn_negMulLog.le_map_sum (fun _ _ => by positivity)
      (by rw [Finset.sum_const, nsmul_eq_mul]; field_simp)
      (fun i hi => Set.mem_Ici.2 (div_nonneg (hq i hi) hpos.le))
  have h_sum_bound_19 : ∑ i ∈ s, (1 / (#s : ℝ)) • (q i / Q) = 1 / #s := by
    simp only [smul_eq_mul, ← Finset.mul_sum, ← Finset.sum_div, ← hQ, div_self hpos.ne', mul_one]
  rw [h_sum_bound_19] at left_kernel_of_one_minus_eps
  simp only [smul_eq_mul, ← Finset.mul_sum] at left_kernel_of_one_minus_eps
  have nonvanishing_log_representation : ∑ i ∈ s, negMulLog (q i / Q) ≤ Real.log #s := by
    have h1 : negMulLog (1 / (#s : ℝ)) = 1 / #s * Real.log #s := by
      simp [negMulLog, Real.log_inv]
    rw [h1] at left_kernel_of_one_minus_eps
    exact le_of_mul_le_mul_left left_kernel_of_one_minus_eps (by positivity)
  have exp_nilpotent_intertiner : ∀ i ∈ s, negMulLog (q i) = q i / Q * negMulLog Q + Q * negMulLog (q i / Q) := by
    intro i _
    rw [← negMulLog_mul]
    congr 1
    field_simp
  rw [Finset.sum_congr rfl exp_nilpotent_intertiner, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_div,
    ← hQ, div_self hpos.ne', one_mul]
  have hk' : Real.log #s ≤ Real.log k :=
    Real.log_le_log hcard (by exact_mod_cast hk)
  nlinarith

theorem neg_mul_log_superadditivity {g h : ℝ} (hg : 0 ≤ g) (hh : 0 ≤ h) :
    negMulLog (g + h) ≤ negMulLog g + negMulLog h := by
  simp only [negMulLog]
  have h1 : g * Real.log g ≤ g * Real.log (g + h) := by
    rcases hg.eq_or_lt with h0 | h0
    · simp [← h0]
    · exact mul_le_mul_of_nonneg_left (Real.log_le_log h0 (by linarith)) hg
  have h2 : h * Real.log h ≤ h * Real.log (g + h) := by
    rcases hh.eq_or_lt with h0 | h0
    · simp [← h0]
    · exact mul_le_mul_of_nonneg_left (Real.log_le_log h0 (by linarith)) hh
  nlinarith

namespace finitely_supported_weighted_measure
variable {Ω α β : Type}

theorem measure_split_by_event_measure_decomposition_and_pushforward (μ : valuation_height_bounds_3.entropy_axioms_and_sumset_bounds.finitely_supported_weighted_measure Ω) (P E : Ω → Prop) :
    μ.measure_of_event P = μ.measure_of_event (fun ω => P ω ∧ E ω) + μ.measure_of_event (fun ω => P ω ∧ ¬ E ω) := by
  simp only [valuation_height_bounds_3.entropy_axioms_and_sumset_bounds.finitely_supported_weighted_measure.measure_of_event]
  rw [← Finset.sum_filter_add_sum_filter_not (μ.supp.filter P) E, Finset.filter_filter, Finset.filter_filter]

theorem measure_fiber_decomposition_measure_decomposition_and_pushforward (μ : valuation_height_bounds_3.entropy_axioms_and_sumset_bounds.finitely_supported_weighted_measure Ω) (E : Ω → Prop) (Y : Ω → β) :
    ∑ y ∈ μ.supp.image Y, μ.measure_of_event (fun ω => E ω ∧ Y ω = y) = μ.measure_of_event E := by
  simp only [valuation_height_bounds_3.entropy_axioms_and_sumset_bounds.finitely_supported_weighted_measure.measure_of_event]
  rw [← Finset.sum_fiberwise_of_maps_to (s := μ.supp.filter E) (t := μ.supp.image Y) (g := Y)
    (fun ω hω => Finset.mem_image_of_mem Y (Finset.mem_filter.1 hω).1)]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.filter_filter]

theorem measure_of_universe (μ : valuation_height_bounds_3.entropy_axioms_and_sumset_bounds.finitely_supported_weighted_measure Ω) (hμ : μ.is_probability_measure_entropy_mutual_information_fundamentals) : μ.measure_of_event (fun _ => True) = 1 := by
  simp only [valuation_height_bounds_3.entropy_axioms_and_sumset_bounds.finitely_supported_weighted_measure.measure_of_event]
  rw [Finset.filter_true_of_mem fun _ _ => trivial]
  exact hμ.2

theorem pushforward_injective_invariance_fiber_counting_and_pushforward {γ : Type} (μ : valuation_height_bounds_3.entropy_axioms_and_sumset_bounds.finitely_supported_weighted_measure Ω) (X : Ω → α) (e : α → γ)
    (he : Function.Injective e) : μ.entropy_of_map (fun ω => e (X ω)) = μ.entropy_of_map X := by
  simp only [valuation_height_bounds_3.entropy_axioms_and_sumset_bounds.finitely_supported_weighted_measure.entropy_of_map]
  have h_zero_locus_prop : μ.supp.image (fun ω => e (X ω)) = (μ.supp.image X).image e := by
    rw [Finset.image_image]; rfl
  rw [h_zero_locus_prop, Finset.sum_image fun x _ y _ h => he h]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [he.eq_iff]

theorem conditional_neg_mul_log_bound (μ : valuation_height_bounds_3.entropy_axioms_and_sumset_bounds.finitely_supported_weighted_measure Ω) (hμ : μ.is_probability_measure_entropy_mutual_information_fundamentals) (X : Ω → α) (Y : Ω → β)
    (E : Ω → Prop) (y : β) (k : ℕ) (hk : #((μ.supp.filter fun ω => E ω ∧ Y ω = y).image X) ≤ k) :
    ∑ v ∈ (μ.supp.image fun ω => (X ω, Y ω)).filter (fun v => v.2 = y),
        negMulLog (μ.measure_of_event fun ω => (X ω, Y ω) = v ∧ E ω) ≤
      negMulLog (μ.measure_of_event fun ω => E ω ∧ Y ω = y) + μ.measure_of_event (fun ω => E ω ∧ Y ω = y) * Real.log k := by
  set F := (μ.supp.image fun ω => (X ω, Y ω)).filter (fun v => v.2 = y) with hF
  set V := (μ.supp.filter fun ω => E ω ∧ Y ω = y).image X with hV
  set s := F.filter fun v => v.1 ∈ V with hs
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ v ∈ F, v ∉ s → (μ.measure_of_event fun ω => (X ω, Y ω) = v ∧ E ω) = 0 := by
    intro v h_boolean_weight hvs
    simp only [valuation_height_bounds_3.entropy_axioms_and_sumset_bounds.finitely_supported_weighted_measure.measure_of_event]
    refine Finset.sum_eq_zero fun ω hω => ?_
    exfalso
    obtain ⟨hω, boolean_component_weight, hE⟩ := by simpa using hω
    apply hvs
    rw [hs, Finset.mem_filter]
    refine ⟨h_boolean_weight, ?_⟩
    have hy : v.2 = y := (Finset.mem_filter.1 h_boolean_weight).2
    rw [hV, Finset.mem_image]
    refine ⟨ω, Finset.mem_filter.2 ⟨hω, hE, ?_⟩, ?_⟩
    · rw [← hy, ← boolean_component_weight]
    · rw [← boolean_component_weight]
  have hsub : s ⊆ F := Finset.filter_subset _ _
  have h1 : ∑ v ∈ F, negMulLog (μ.measure_of_event fun ω => (X ω, Y ω) = v ∧ E ω) =
      ∑ v ∈ s, negMulLog (μ.measure_of_event fun ω => (X ω, Y ω) = v ∧ E ω) :=
    (Finset.sum_subset hsub fun v h_boolean_weight hvs => by rw [house_zero_eq_zero_house_function_and_theta_polynomials v h_boolean_weight hvs, negMulLog_zero]).symm
  have h2 : ∑ v ∈ F, (μ.measure_of_event fun ω => (X ω, Y ω) = v ∧ E ω) =
      ∑ v ∈ s, (μ.measure_of_event fun ω => (X ω, Y ω) = v ∧ E ω) :=
    (Finset.sum_subset hsub fun v h_boolean_weight hvs => house_zero_eq_zero_house_function_and_theta_polynomials v h_boolean_weight hvs).symm
  have h3 : ∑ v ∈ F, (μ.measure_of_event fun ω => (X ω, Y ω) = v ∧ E ω) = μ.measure_of_event fun ω => E ω ∧ Y ω = y := by
    simp only [valuation_height_bounds_3.entropy_axioms_and_sumset_bounds.finitely_supported_weighted_measure.measure_of_event]
    rw [← Finset.sum_fiberwise_of_maps_to (s := μ.supp.filter fun ω => E ω ∧ Y ω = y) (t := F)
      (g := fun ω => (X ω, Y ω)) ?_]
    · refine Finset.sum_congr rfl fun v boolean_component_weight => ?_
      rw [Finset.filter_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext ω
      have hy : v.2 = y := (Finset.mem_filter.1 boolean_component_weight).2
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨h, hv', hE⟩
        exact ⟨h, ⟨hE, by rw [← hy, ← hv']⟩, hv'⟩
      · rintro ⟨h, ⟨hE, _⟩, hv'⟩
        exact ⟨h, hv', hE⟩
    · intro ω hω
      obtain ⟨hω, _, hy⟩ := Finset.mem_filter.1 hω
      exact Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ hω, hy⟩
  have hcard : #s ≤ k := by
    refine le_trans (Finset.card_le_card_of_injOn Prod.fst (fun v boolean_component_weight => ?_) ?_) hk
    · exact (Finset.mem_filter.1 boolean_component_weight).2
    · intro v boolean_component_weight v' hv' h
      have hy : v.2 = y := (Finset.mem_filter.1 (hsub boolean_component_weight)).2
      have hy' : v'.2 = y := (Finset.mem_filter.1 (hsub hv')).2
      exact Prod.ext h (hy.trans hy'.symm)
  have hnn : ∀ v ∈ s, 0 ≤ μ.measure_of_event fun ω => (X ω, Y ω) = v ∧ E ω :=
    fun v _ => Finset.sum_nonneg fun ω _ => hμ.1 ω
  rw [h1, ← h3, h2]
  exact neg_mul_log_sum_inequality s _ k hnn hcard

end finitely_supported_weighted_measure

variable {Ω α β : Type}

theorem mutual_information_bound (μ : finitely_supported_weighted_measure Ω) (hμ : μ.is_probability_measure_entropy_mutual_information_fundamentals) (X : Ω → α) (Y : Ω → β) (G : Ω → Prop)
    (M n : ℕ) (hM : 1 ≤ M) (cone_satisfaction_2 : ∀ y, #((μ.supp.filter fun ω => G ω ∧ Y ω = y).image X) ≤ M)
    (cubic_diophantine_bound_for_helper_fn : #(μ.supp.image X) ≤ n) :
    μ.conditional_entropy_entropy_mutual_information_fundamentals X Y ≤ Real.log 2 + Real.log M + μ.measure_of_event (fun ω => ¬ G ω) * Real.log n := by
  have ht_result : ∀ y, #((μ.supp.filter fun ω => ¬ G ω ∧ Y ω = y).image X) ≤ n := fun y =>
    le_trans (Finset.card_le_card (Finset.image_subset_image (Finset.filter_subset _ _))) cubic_diophantine_bound_for_helper_fn
  have hnn : ∀ P : Ω → Prop, 0 ≤ μ.measure_of_event P := fun P => Finset.sum_nonneg fun ω _ => hμ.1 ω
  set g : β → ℝ := fun y => μ.measure_of_event fun ω => G ω ∧ Y ω = y with hg
  set h : β → ℝ := fun y => μ.measure_of_event fun ω => ¬ G ω ∧ Y ω = y with hh
  have last_component_2 : ∀ y ∈ μ.supp.image Y,
      ∑ v ∈ (μ.supp.image fun ω => (X ω, Y ω)).filter (fun v => v.2 = y),
          negMulLog (μ.measure_of_event fun ω => (X ω, Y ω) = v) - negMulLog (μ.measure_of_event fun ω => Y ω = y) ≤
        (g y + h y) * Real.log 2 + g y * Real.log M + h y * Real.log n := by
    intro y _
    have hsplit : ∀ v, negMulLog (μ.measure_of_event fun ω => (X ω, Y ω) = v) ≤
        negMulLog (μ.measure_of_event fun ω => (X ω, Y ω) = v ∧ G ω) +
          negMulLog (μ.measure_of_event fun ω => (X ω, Y ω) = v ∧ ¬ G ω) := by
      intro v
      rw [finitely_supported_weighted_measure.measure_split_by_event_measure_decomposition_and_pushforward μ _ G]
      exact neg_mul_log_superadditivity (hnn _) (hnn _)
    have hY : μ.measure_of_event (fun ω => Y ω = y) = g y + h y := by
      rw [finitely_supported_weighted_measure.measure_split_by_event_measure_decomposition_and_pushforward μ _ G]
      simp only [hg, hh, valuation_height_bounds_3.entropy_axioms_and_sumset_bounds.finitely_supported_weighted_measure.measure_of_event]
      congr 1 <;> exact Finset.sum_congr (Finset.filter_congr fun ω _ => and_comm) fun _ _ => rfl
    have h2 := neg_mul_log_sum_inequality (Finset.univ : Finset Bool) (fun b => if b then g y else h y) 2
      (fun b _ => by cases b <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> exact hnn _)
      (by simp)
    simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false, Nat.cast_ofNat] at h2
    have hG := finitely_supported_weighted_measure.conditional_neg_mul_log_bound μ hμ X Y G y M (cone_satisfaction_2 y)
    have hB := finitely_supported_weighted_measure.conditional_neg_mul_log_bound μ hμ X Y (fun ω => ¬ G ω) y n (by convert ht_result y)
    have hS := Finset.sum_le_sum fun v (_ : v ∈ (μ.supp.image fun ω => (X ω, Y ω)).filter (fun v => v.2 = y)) =>
      hsplit v
    rw [Finset.sum_add_distrib] at hS
    rw [hY]
    simp only [hg, hh] at hG hB h2 ⊢
    linarith
  have hfw := Finset.sum_fiberwise_of_maps_to (s := μ.supp.image fun ω => (X ω, Y ω)) (t := μ.supp.image Y)
    (g := Prod.snd) (f := fun v => negMulLog (μ.measure_of_event fun ω => (X ω, Y ω) = v)) (by
      intro v boolean_component_weight
      obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.1 boolean_component_weight
      exact Finset.mem_image_of_mem Y hω)
  have key := Finset.sum_le_sum last_component_2
  rw [Finset.sum_sub_distrib] at key
  simp only [valuation_height_bounds_3.entropy_axioms_and_sumset_bounds.finitely_supported_weighted_measure.conditional_entropy_entropy_mutual_information_fundamentals, valuation_height_bounds_3.entropy_axioms_and_sumset_bounds.finitely_supported_weighted_measure.entropy_of_map]
  refine le_trans (le_of_eq ?_) (key.trans ?_)
  · congr 1
    convert hfw.symm
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul,
    Finset.sum_add_distrib]
  have hsG : ∑ y ∈ μ.supp.image Y, g y = μ.measure_of_event G := finitely_supported_weighted_measure.measure_fiber_decomposition_measure_decomposition_and_pushforward μ G Y
  have hsB : ∑ y ∈ μ.supp.image Y, h y = μ.measure_of_event fun ω => ¬ G ω := finitely_supported_weighted_measure.measure_fiber_decomposition_measure_decomposition_and_pushforward μ _ Y
  have h_sum_bound_11 := finitely_supported_weighted_measure.measure_split_by_event_measure_decomposition_and_pushforward μ (fun _ => True) G
  simp only [true_and] at h_sum_bound_11
  rw [finitely_supported_weighted_measure.measure_of_universe μ hμ] at h_sum_bound_11
  have h_log_nonneg_3 : 0 ≤ Real.log M := Real.log_nonneg (by exact_mod_cast hM)
  have h_log_two_nonneg : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  rw [hsG, hsB]
  have := hnn (fun ω => ¬ G ω)
  have h_dim_bound_7 : μ.measure_of_event G ≤ 1 := by linarith
  nlinarith

theorem neg_mul_log_scaling {p n : ℝ} (hn : 0 < n) : n * negMulLog (p / n) = negMulLog p + p * Real.log n := by
  rw [div_eq_mul_inv, negMulLog_mul]
  have h : negMulLog n⁻¹ = n⁻¹ * Real.log n := by simp only [negMulLog, Real.log_inv]; ring
  rw [h]
  have hn' : n * n⁻¹ = 1 := mul_inv_cancel₀ hn.ne'
  linear_combination (negMulLog p + p * Real.log n) * hn'

section Uniform
variable {γ δ ζ : Type}

attribute [local instance 2000] Classical.propDecidable

theorem uniform_measure_of_set (s : Finset Ω) (E : Ω → Prop) :
    (finitely_supported_weighted_measure.uniformly_bounded_finite_collection s).measure_of_event E = #(s.filter E) / #s := by
  simp only [valuation_height_bounds_3.entropy_axioms_and_sumset_bounds.finitely_supported_weighted_measure.measure_of_event, valuation_height_bounds_3.entropy_axioms_and_sumset_bounds.finitely_supported_weighted_measure.uniformly_bounded_finite_collection, Finset.sum_const, nsmul_eq_mul]
  ring

theorem finite_measure_probability (s : Finset Ω) (hs : s.Nonempty) : (finitely_supported_weighted_measure.uniformly_bounded_finite_collection s).is_probability_measure_entropy_mutual_information_fundamentals := by
  refine ⟨fun _ => div_nonneg zero_le_one (Nat.cast_nonneg _), ?_⟩
  simp only [valuation_height_bounds_3.entropy_axioms_and_sumset_bounds.finitely_supported_weighted_measure.uniformly_bounded_finite_collection, Finset.sum_const, nsmul_eq_mul]
  have : (0 : ℝ) < #s := by exact_mod_cast hs.card_pos
  exact mul_one_div_cancel this.ne'

theorem product_filter_cardinality (A : Finset α) (B : Finset β) (C : Finset γ) (P : α × γ → Prop) :
    #((A ×ˢ B ×ˢ C).filter fun ω => P (ω.1, ω.2.2)) = #((A ×ˢ C).filter P) * #B := by
  rw [← Finset.card_product]
  refine Finset.card_nbij' (fun ω => ((ω.1, ω.2.2), ω.2.1)) (fun x => (x.1.1, x.2, x.1.2)) ?_ ?_ ?_ ?_
  · intro ω hω
    simp only [Finset.coe_filter, Finset.mem_product, Set.mem_ofPred_eq, Finset.coe_product, Set.mem_prod,
      Finset.mem_coe] at hω ⊢
    tauto
  · intro x hx
    simp only [Finset.coe_filter, Finset.mem_product, Set.mem_ofPred_eq, Finset.coe_product, Set.mem_prod,
      Finset.mem_coe] at hx ⊢
    tauto
  · intro ω _
    rfl
  · intro x _
    rfl

theorem filter_card_product_fibers (A : Finset α) (B : Finset β) (C : Finset γ) (P : α × γ → Prop) {b : β}
    (hb : b ∈ B) :
    #((A ×ˢ B ×ˢ C).filter fun ω => P (ω.1, ω.2.2) ∧ ω.2.1 = b) = #((A ×ˢ C).filter P) := by
  refine Finset.card_nbij' (fun ω => (ω.1, ω.2.2)) (fun x => (x.1, b, x.2)) ?_ ?_ ?_ ?_
  · intro ω hω
    simp only [Finset.coe_filter, Finset.mem_product, Set.mem_ofPred_eq] at hω ⊢
    tauto
  · intro x hx
    simp only [Finset.coe_filter, Finset.mem_product, Set.mem_ofPred_eq] at hx ⊢
    tauto
  · intro ω hω
    simp only [Finset.coe_filter, Finset.mem_product, Set.mem_ofPred_eq] at hω
    ext <;> simp [hω.2.2]
  · intro x _
    rfl

theorem entropy_product_split (A : Finset α) (B : Finset β) (C : Finset γ) (hA : A.Nonempty)
    (hB : B.Nonempty) (hC : C.Nonempty) (F : α × γ → δ) :
    (finitely_supported_weighted_measure.uniformly_bounded_finite_collection (A ×ˢ B ×ˢ C)).entropy_of_map (fun ω => (F (ω.1, ω.2.2), ω.2.1)) =
      (finitely_supported_weighted_measure.uniformly_bounded_finite_collection (A ×ˢ B ×ˢ C)).entropy_of_map (fun ω => F (ω.1, ω.2.2)) + Real.log #B := by
  set S := A ×ˢ B ×ˢ C with hS
  have nonempty_set : S.Nonempty := hA.product (hB.product hC)
  have b_pos_x : (0 : ℝ) < #B := by exact_mod_cast hB.card_pos
  have h_zero_locus_prop : S.image (fun ω => (F (ω.1, ω.2.2), ω.2.1)) = S.image (fun ω => F (ω.1, ω.2.2)) ×ˢ B := by
    ext ⟨v, b⟩
    simp only [Finset.mem_image, Finset.mem_product, hS, Prod.mk.injEq, Prod.exists]
    constructor
    · rintro ⟨a, b', c, ⟨ha, hb', hc⟩, boolean_component_weight, rfl⟩
      exact ⟨⟨a, b', c, ⟨ha, hb', hc⟩, boolean_component_weight⟩, hb'⟩
    · rintro ⟨⟨a, b', c, ⟨ha, _, hc⟩, boolean_component_weight⟩, hb⟩
      exact ⟨a, b, c, ⟨ha, hb, hc⟩, boolean_component_weight, rfl⟩
  have h_norm_sq_bound : ∀ v, ∀ b ∈ B, (finitely_supported_weighted_measure.uniformly_bounded_finite_collection S).measure_of_event (fun ω => (F (ω.1, ω.2.2), ω.2.1) = (v, b)) =
      (finitely_supported_weighted_measure.uniformly_bounded_finite_collection S).measure_of_event (fun ω => F (ω.1, ω.2.2) = v) / #B := by
    intro v b hb
    rw [uniform_measure_of_set, uniform_measure_of_set]
    have e1 := filter_card_product_fibers A B C (fun p => F p = v) hb
    have e2 := product_filter_cardinality A B C (fun p => F p = v)
    rw [← hS] at e1 e2
    have c1 : #(S.filter fun ω => (F (ω.1, ω.2.2), ω.2.1) = (v, b)) = #((A ×ˢ C).filter fun p => F p = v) := by
      rw [← e1]
      apply congrArg
      ext ω
      simp only [Finset.mem_filter, Prod.mk.injEq]
    have c2 : #(S.filter fun ω => F (ω.1, ω.2.2) = v) = #((A ×ˢ C).filter fun p => F p = v) * #B := by
      rw [← e2]
    rw [c1, c2]
    push_cast
    rw [mul_div_right_comm, mul_div_assoc, div_self b_pos_x.ne', mul_one]
  simp only [valuation_height_bounds_3.entropy_axioms_and_sumset_bounds.finitely_supported_weighted_measure.entropy_of_map]
  have hsupp : (finitely_supported_weighted_measure.uniformly_bounded_finite_collection S).supp = S := rfl
  rw [hsupp, h_zero_locus_prop, Finset.sum_product]
  have log_height_bound_2 : ∀ v, ∑ b ∈ B, negMulLog ((finitely_supported_weighted_measure.uniformly_bounded_finite_collection S).measure_of_event fun ω => (F (ω.1, ω.2.2), ω.2.1) = (v, b)) =
      negMulLog ((finitely_supported_weighted_measure.uniformly_bounded_finite_collection S).measure_of_event fun ω => F (ω.1, ω.2.2) = v) +
        (finitely_supported_weighted_measure.uniformly_bounded_finite_collection S).measure_of_event (fun ω => F (ω.1, ω.2.2) = v) * Real.log #B := by
    intro v
    rw [Finset.sum_congr rfl fun b hb => by rw [h_norm_sq_bound v b hb], Finset.sum_const, nsmul_eq_mul,
      neg_mul_log_scaling b_pos_x]
  rw [Finset.sum_congr rfl fun v _ => log_height_bound_2 v, Finset.sum_add_distrib, ← Finset.sum_mul]
  have hsum := finitely_supported_weighted_measure.measure_fiber_decomposition_measure_decomposition_and_pushforward (finitely_supported_weighted_measure.uniformly_bounded_finite_collection S) (fun _ => True) (fun ω => F (ω.1, ω.2.2))
  simp only [true_and] at hsum
  rw [hsupp] at hsum
  rw [hsum, finitely_supported_weighted_measure.measure_of_universe _ (finite_measure_probability S nonempty_set), one_mul]

end Uniform

theorem mutual_info_product_fiber {α β γ δ ζ : Type} (A : Finset α) (B : Finset β) (C : Finset γ)
    (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty) (X : α × γ → δ) (Y : α × γ → ζ) :
    (finitely_supported_weighted_measure.uniformly_bounded_finite_collection (A ×ˢ B ×ˢ C)).conditional_entropy_entropy_mutual_information_fundamentals (fun ω => X (ω.1, ω.2.2)) (fun ω => (Y (ω.1, ω.2.2), ω.2.1)) =
      (finitely_supported_weighted_measure.uniformly_bounded_finite_collection (A ×ˢ B ×ˢ C)).conditional_entropy_entropy_mutual_information_fundamentals (fun ω => X (ω.1, ω.2.2)) (fun ω => Y (ω.1, ω.2.2)) := by
  simp only [valuation_height_bounds_3.entropy_axioms_and_sumset_bounds.finitely_supported_weighted_measure.conditional_entropy_entropy_mutual_information_fundamentals]
  have hrel := finitely_supported_weighted_measure.pushforward_injective_invariance_fiber_counting_and_pushforward (finitely_supported_weighted_measure.uniformly_bounded_finite_collection (A ×ˢ B ×ˢ C))
    (fun ω => ((X (ω.1, ω.2.2), Y (ω.1, ω.2.2)), ω.2.1)) (Equiv.prodAssoc δ ζ β) (Equiv.injective _)
  have h1 : (finitely_supported_weighted_measure.uniformly_bounded_finite_collection (A ×ˢ B ×ˢ C)).entropy_of_map (fun ω => (X (ω.1, ω.2.2), (Y (ω.1, ω.2.2), ω.2.1))) =
      (finitely_supported_weighted_measure.uniformly_bounded_finite_collection (A ×ˢ B ×ˢ C)).entropy_of_map (fun ω => ((X (ω.1, ω.2.2), Y (ω.1, ω.2.2)), ω.2.1)) := hrel
  rw [h1, entropy_product_split A B C hA hB hC (fun p => (X p, Y p)),
    entropy_product_split A B C hA hB hC Y]
  ring

end valuation_height_bounds_3.entropy_axioms_and_sumset_bounds.neg_mul_log_and_mutual_info_bounds
