module
public import Proofs.product_entropy_bounds
public import Proofs.valuation_algebraic_laws
public import Proofs.entropy_pushforward_measure

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.entropy_axioms_and_sumset_bounds.entropy_quotient.entropy_congruence_quotient
open Finset Real NumberField IsDedekindDomain
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

section Laws
variable {Ω Ω₁ Ω₂ α β : Type}

private lemma entropy_formula_via_fiber_mass (μ : finitely_supported_weighted_measure Ω) (X : Ω → α) :
    μ.entropy_of_map X = ∑ ω ∈ μ.supp, μ.w ω * -Real.log (μ.measure_of_event fun ω' => X ω' = X ω) := by
  unfold finitely_supported_weighted_measure.entropy_of_map
  rw [← sum_fiberwise_of_maps_to (g := X) (t := μ.supp.image X) fun ω hω => mem_image_of_mem X hω]
  refine sum_congr rfl fun x _ => ?_
  have h : ∀ ω ∈ μ.supp.filter (fun ω => X ω = x),
      μ.w ω * -Real.log (μ.measure_of_event fun ω' => X ω' = X ω) = μ.w ω * -Real.log (μ.measure_of_event fun ω' => X ω' = x) := by
    intro ω hω
    rw [(mem_filter.1 hω).2]
  rw [sum_congr rfl h, ← sum_mul]
  simp only [Real.negMulLog, finitely_supported_weighted_measure.measure_of_event]
  ring

private lemma entropy_level_set_invariance (μ : finitely_supported_weighted_measure Ω) (X : Ω → α) (Y : Ω → β)
    (h : ∀ ω ω', X ω' = X ω ↔ Y ω' = Y ω) : μ.entropy_of_map X = μ.entropy_of_map Y := by
  rw [entropy_formula_via_fiber_mass, entropy_formula_via_fiber_mass]
  refine sum_congr rfl fun ω _ => ?_
  have hp : (μ.measure_of_event fun ω' => X ω' = X ω) = μ.measure_of_event fun ω' => Y ω' = Y ω := by
    unfold finitely_supported_weighted_measure.measure_of_event
    exact sum_congr (filter_congr fun ω' _ => h ω ω') fun _ _ => rfl
  rw [hp]

private lemma product_measure_first_projection (μ₁ : finitely_supported_weighted_measure Ω₁) (μ₂ : finitely_supported_weighted_measure Ω₂) (h₂ : μ₂.is_probability_measure_entropy_mutual_information_fundamentals) (E : Ω₁ → Prop) :
    (μ₁.finset_prod_x μ₂).measure_of_event (fun ω => E ω.1) = μ₁.measure_of_event E := by
  unfold finitely_supported_weighted_measure.measure_of_event finitely_supported_weighted_measure.finset_prod_x
  rw [sum_filter, sum_filter, sum_product]
  refine sum_congr rfl fun a _ => ?_
  by_cases hE : E a <;> simp [hE, ← mul_sum, h₂.2]

private lemma product_measure_fiber_measure (μ₁ : finitely_supported_weighted_measure Ω₁) (μ₂ : finitely_supported_weighted_measure Ω₂) (h₁ : μ₁.is_probability_measure_entropy_mutual_information_fundamentals) (E : Ω₂ → Prop) :
    (μ₁.finset_prod_x μ₂).measure_of_event (fun ω => E ω.2) = μ₂.measure_of_event E := by
  unfold finitely_supported_weighted_measure.measure_of_event finitely_supported_weighted_measure.finset_prod_x
  rw [sum_filter, sum_filter, sum_product_right]
  refine sum_congr rfl fun b _ => ?_
  by_cases hE : E b <;> simp [hE, ← sum_mul, h₁.2]

private lemma uniform_measure_full_support {s : Finset Ω} (hs : s.Nonempty) : (finitely_supported_weighted_measure.uniformly_bounded_finite_collection s).is_probability_measure_entropy_mutual_information_fundamentals := by
  have hc : (#s : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  refine ⟨fun _ => by simp [finitely_supported_weighted_measure.uniformly_bounded_finite_collection], ?_⟩
  simp only [finitely_supported_weighted_measure.uniformly_bounded_finite_collection, sum_const, nsmul_eq_mul]
  field_simp

end Laws

private lemma residue_eq_iff {P : Finset (HeightOneSpectrum (𝓞 K))} (n : HeightOneSpectrum (𝓞 K) → ℤ) (x y : K) :
    reduce_element P n x = reduce_element P n y ↔ ∀ q ∈ P, x - y ∈ valuation_algebraic_properties_2.valuation_add_subgroup_valuation_algebraic_properties_2 q (n q) := by
  constructor
  · intro h q hq
    exact (valuation_algebraic_properties_2.neighborhood_eq_iff q n x y hq).1 (congrFun h q)
  · intro h
    funext q
    by_cases hq : q ∈ P
    · exact (valuation_algebraic_properties_2.neighborhood_eq_iff q n x y hq).2 (h q hq)
    · simp [reduce_element, hq]

private lemma congruence_after_level_increment {P : Finset (HeightOneSpectrum (𝓞 K))} (n : HeightOneSpectrum (𝓞 K) → ℤ)
    {q : HeightOneSpectrum (𝓞 K)} (hq : q ∈ P) (x y : K) :
    reduce_element P (Function.update n q (n q + 1)) x = reduce_element P (Function.update n q (n q + 1)) y ↔
      reduce_element P n x = reduce_element P n y ∧ x - y ∈ valuation_algebraic_properties_2.valuation_add_subgroup_valuation_algebraic_properties_2 q (n q + 1) := by
  simp only [residue_eq_iff]
  constructor
  · intro h
    refine ⟨fun q' hq' => ?_, by simpa using h q hq⟩
    have h1 := h q' hq'
    by_cases h_eq_q : q' = q
    · rw [h_eq_q] at h1 ⊢
      simp only [Function.update_self] at h1
      exact valuation_algebraic_properties_2.valuation_subgroup_antitone q (by omega : n q ≤ n q + 1) h1
    · simpa [Function.update_of_ne h_eq_q] using h1
  · rintro ⟨h, h'⟩ q' hq'
    by_cases h_eq_q : q' = q
    · rw [h_eq_q]
      simpa using h'
    · simpa [Function.update_of_ne h_eq_q] using h q' hq'

omit [NumberField K] in
private lemma quotient_eq_iff_subgroup_membership (S : AddSubgroup K) (a a' : K) : (a : K ⧸ S) = a' ↔ a - a' ∈ S := by
  rw [QuotientAddGroup.eq, ← neg_mem_iff, neg_add, neg_neg, ← sub_eq_add_neg]

private lemma entropy_difference_via_quotient {Ω : Type} (μ : finitely_supported_weighted_measure Ω) {P : Finset (HeightOneSpectrum (𝓞 K))}
    (n : HeightOneSpectrum (𝓞 K) → ℤ) {q : HeightOneSpectrum (𝓞 K)} (hq : q ∈ P) (Z : Ω → K) {γ : Type}
    (S : Ω → γ) :
    μ.conditional_entropy_entropy_mutual_information_fundamentals Z (fun ω => (S ω, reduce_element P n (Z ω))) -
        μ.conditional_entropy_entropy_mutual_information_fundamentals Z (fun ω => (S ω, reduce_element P (Function.update n q (n q + 1)) (Z ω))) =
      μ.conditional_entropy_entropy_mutual_information_fundamentals (fun ω => (Z ω : K ⧸ valuation_algebraic_properties_2.valuation_add_subgroup_valuation_algebraic_properties_2 q (n q + 1))) (fun ω => (S ω, reduce_element P n (Z ω))) := by
  have e1 : μ.entropy_of_map (fun ω => (Z ω, (S ω, reduce_element P n (Z ω)))) =
      μ.entropy_of_map (fun ω => (Z ω, (S ω, reduce_element P (Function.update n q (n q + 1)) (Z ω)))) := by
    refine entropy_level_set_invariance μ _ _ fun ω ω' => ?_
    simp only [Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2, -⟩
      exact ⟨h1, h2, by rw [h1]⟩
    · rintro ⟨h1, h2, -⟩
      exact ⟨h1, h2, by rw [h1]⟩
  have e2 : μ.entropy_of_map (fun ω => (S ω, reduce_element P (Function.update n q (n q + 1)) (Z ω))) =
      μ.entropy_of_map (fun ω => ((Z ω : K ⧸ valuation_algebraic_properties_2.valuation_add_subgroup_valuation_algebraic_properties_2 q (n q + 1)), (S ω, reduce_element P n (Z ω)))) := by
    refine entropy_level_set_invariance μ _ _ fun ω ω' => ?_
    simp only [Prod.mk.injEq, congruence_after_level_increment n hq, quotient_eq_iff_subgroup_membership]
    tauto
  unfold finitely_supported_weighted_measure.conditional_entropy_entropy_mutual_information_fundamentals
  rw [e1, e2]
  ring

private lemma measure_diff_equals_quotient_measure {Ω : Type} (μ : finitely_supported_weighted_measure Ω) {P : Finset (HeightOneSpectrum (𝓞 K))}
    (n : HeightOneSpectrum (𝓞 K) → ℤ) {q : HeightOneSpectrum (𝓞 K)} (hq : q ∈ P) (Z : Ω → K) :
    μ.conditional_entropy_entropy_mutual_information_fundamentals Z (fun ω => reduce_element P n (Z ω)) -
        μ.conditional_entropy_entropy_mutual_information_fundamentals Z (fun ω => reduce_element P (Function.update n q (n q + 1)) (Z ω)) =
      μ.conditional_entropy_entropy_mutual_information_fundamentals (fun ω => (Z ω : K ⧸ valuation_algebraic_properties_2.valuation_add_subgroup_valuation_algebraic_properties_2 q (n q + 1))) (fun ω => reduce_element P n (Z ω)) := by
  have e1 : μ.entropy_of_map (fun ω => (Z ω, reduce_element P n (Z ω))) =
      μ.entropy_of_map (fun ω => (Z ω, reduce_element P (Function.update n q (n q + 1)) (Z ω))) := by
    refine entropy_level_set_invariance μ _ _ fun ω ω' => ?_
    simp only [Prod.mk.injEq]
    constructor
    · rintro ⟨h1, -⟩
      exact ⟨h1, by rw [h1]⟩
    · rintro ⟨h1, -⟩
      exact ⟨h1, by rw [h1]⟩
  have e2 : μ.entropy_of_map (fun ω => reduce_element P (Function.update n q (n q + 1)) (Z ω)) =
      μ.entropy_of_map (fun ω => ((Z ω : K ⧸ valuation_algebraic_properties_2.valuation_add_subgroup_valuation_algebraic_properties_2 q (n q + 1)), reduce_element P n (Z ω))) := by
    refine entropy_level_set_invariance μ _ _ fun ω ω' => ?_
    simp only [Prod.mk.injEq, congruence_after_level_increment n hq, quotient_eq_iff_subgroup_membership]
    tauto
  unfold finitely_supported_weighted_measure.conditional_entropy_entropy_mutual_information_fundamentals
  rw [e1, e2]
  ring

private lemma sigma_op_decomposition (σ : galois_descent_data_galois_descent_heights K) (B C : Finset K) :
    σ.C_measure_equals B C = (finitely_supported_weighted_measure.uniformly_bounded_finite_collection σ.A').finset_prod_x (finitely_supported_weighted_measure.uniformly_bounded_finite_collection (B ×ˢ C)) := by
  simp only [galois_descent_data_galois_descent_heights.C_measure_equals, finitely_supported_weighted_measure.uniformly_bounded_finite_collection, finitely_supported_weighted_measure.finset_prod_x]
  congr 1
  funext p
  rw [card_product, card_product, Nat.cast_mul, Nat.cast_mul]
  field_simp

theorem sigma_pair_set_density_bound {ε κ : ℝ} (hA : product_entropy_bound_with_collision ε κ) {R₀ : ℕ}
    {P : Finset (HeightOneSpectrum (𝓞 K))} {A B C : Finset K} {σ : galois_descent_data_galois_descent_heights K} (hB : B.Nonempty) (hC : C.Nonempty)
    (hst : σ.bad_partition_condition P A B C ε κ R₀) {q : HeightOneSpectrum (𝓞 K)} (hq : q ∈ P) :
    κ < ((σ.C_measure_equals B C).indicator_embed fun ω => (ω.1 + ω.2.1, reduce_element P σ.n ω.1)).measure_of_event
      fun p => p.1.1 - p.2.1 ∉ valuation_algebraic_properties_2.valuation_add_subgroup_valuation_algebraic_properties_2 q (σ.n q + 1) := by
  by_contra hlt
  have hle := not_lt.1 hlt
  have hV := hst.1
  have kernel_nonzero : σ.A'.Nonempty := hV.2.1
  set S := valuation_algebraic_properties_2.valuation_add_subgroup_valuation_algebraic_properties_2 q (σ.n q + 1) with hS
  set n' := Function.update σ.n q (σ.n q + 1) with hn'
  have hP₁ : (finitely_supported_weighted_measure.uniformly_bounded_finite_collection σ.A').is_probability_measure_entropy_mutual_information_fundamentals := uniform_measure_full_support kernel_nonzero
  have hP₂ : (finitely_supported_weighted_measure.uniformly_bounded_finite_collection (B ×ˢ C)).is_probability_measure_entropy_mutual_information_fundamentals := uniform_measure_full_support (hB.product hC)
  have analyticity_hyp_2 := sigma_op_decomposition σ B C
  have det_bound_divisibility : ((finitely_supported_weighted_measure.uniformly_bounded_finite_collection σ.A').finset_prod_x (finitely_supported_weighted_measure.uniformly_bounded_finite_collection (B ×ˢ C))).y_determines_x
      (fun ω : K × K × K => (ω.1 + ω.2.1, reduce_element P σ.n ω.1))
      (fun ω => (reduce_element P σ.n ω.1, reduce_element P σ.n ω.2.1, (ω.1 : K ⧸ S) + (ω.2.1 : K ⧸ S))) := by
    intro ω _ ω' _ h
    simp only [Prod.mk.injEq] at h ⊢
    obtain ⟨hs, hr⟩ := h
    refine ⟨hr, ?_, by rw [← QuotientAddGroup.mk_add, ← QuotientAddGroup.mk_add, hs]⟩
    rw [residue_eq_iff] at hr ⊢
    intro q' hq'
    have hb : ω.2.1 - ω'.2.1 = -(ω.1 - ω'.1) := by linear_combination hs
    rw [hb]
    exact neg_mem (hr q' hq')
  have h_indicator_eval : (((finitely_supported_weighted_measure.uniformly_bounded_finite_collection σ.A').finset_prod_x (finitely_supported_weighted_measure.uniformly_bounded_finite_collection (B ×ˢ C))).indicator_embed
      (fun ω : K × K × K => (ω.1 + ω.2.1, reduce_element P σ.n ω.1))).measure_of_event
        (fun p => (p.1.1 : K ⧸ S) ≠ (p.2.1 : K ⧸ S)) ≤ κ := by
    have homogeneous_form_eval_diophantine_approximation_main_2 : (fun p : (K × K × K) × (K × K × K) => (p.1.1 : K ⧸ S) ≠ (p.2.1 : K ⧸ S)) =
        fun p => p.1.1 - p.2.1 ∉ S := by
      funext p
      simp only [ne_eq, quotient_eq_iff_subgroup_membership]
    rw [homogeneous_form_eval_diophantine_approximation_main_2, ← analyticity_hyp_2]
    exact hle
  have h_witness_54 := hA (finitely_supported_weighted_measure.uniformly_bounded_finite_collection σ.A') (finitely_supported_weighted_measure.uniformly_bounded_finite_collection (B ×ˢ C)) (fun a => (a : K ⧸ S)) (fun a => reduce_element P σ.n a)
    (fun p : K × K => (p.1 : K ⧸ S)) (fun p => reduce_element P σ.n p.1)
    (fun ω : K × K × K => (ω.1 + ω.2.1, reduce_element P σ.n ω.1)) hP₁ hP₂ det_bound_divisibility h_indicator_eval
  have t1 : (finitely_supported_weighted_measure.uniformly_bounded_finite_collection σ.A').conditional_entropy_entropy_mutual_information_fundamentals (fun a => (a : K ⧸ S)) (fun a => reduce_element P σ.n a) =
      (σ.C_measure_equals B C).conditional_entropy_entropy_mutual_information_fundamentals (fun ω => (ω.1 : K ⧸ S)) (fun ω => reduce_element P σ.n ω.1) := by
    rw [analyticity_hyp_2]
    exact (entropy_and_uniform_measure.joint_entropy_congruence_of_pushforward _ _ _ _ _ _
      fun E => product_measure_first_projection _ _ hP₂ fun a : K => E ((a : K ⧸ S), reduce_element P σ.n a)).symm
  have t2 : (finitely_supported_weighted_measure.uniformly_bounded_finite_collection (B ×ˢ C)).conditional_entropy_entropy_mutual_information_fundamentals (fun p : K × K => (p.1 : K ⧸ S)) (fun p => reduce_element P σ.n p.1) =
      (σ.C_measure_equals B C).conditional_entropy_entropy_mutual_information_fundamentals (fun ω => (ω.2.1 : K ⧸ S)) (fun ω => reduce_element P σ.n ω.2.1) := by
    rw [analyticity_hyp_2]
    exact (entropy_and_uniform_measure.joint_entropy_congruence_of_pushforward _ _ _ _ _ _
      fun E => product_measure_fiber_measure _ _ hP₁ fun p : K × K => E ((p.1 : K ⧸ S), reduce_element P σ.n p.1)).symm
  rw [t1, t2, ← analyticity_hyp_2] at h_witness_54
  refine hst.2.2.2 ⟨σ.A', n', σ.lam, σ.mu, σ.F⟩ ⟨∅, σ.n, σ.lam, σ.mu, σ.F⟩ ⟨⟨?_, Or.inl rfl, ?_, ?_, ?_⟩, ?_,
    Or.inr ⟨rfl, rfl, rfl, rfl, rfl, q, hq, rfl⟩⟩
  · exact ⟨hV.1, hV.2.1, hV.2.2.1, hV.2.2.2.1,
      fun a ha a' ha' c hc h => hV.2.2.2.2 a ha a' ha' c hc ((congruence_after_level_increment σ.n hq a a').1 h).1⟩
  · exact disjoint_empty_right _
  · exact union_empty _
  · intro τ hτ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ
    rcases hτ with rfl | rfl
    · refine ⟨fun q' => ?_, le_rfl, le_rfl, le_rfl⟩
      show σ.n q' ≤ Function.update σ.n q (σ.n q + 1) q'
      rw [Function.update_apply]
      split_ifs with h
      · rw [h]; omega
      · exact le_rfl
    · exact ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩
  · have hc : (#σ.A' : ℝ) ≠ 0 := by exact_mod_cast kernel_nonzero.card_pos.ne'
    have h_sieve_weight : ∀ f : galois_descent_data_galois_descent_heights K → ℝ, galois_descent_data_galois_descent_heights.step_mean σ ⟨σ.A', n', σ.lam, σ.mu, σ.F⟩ ⟨∅, σ.n, σ.lam, σ.mu, σ.F⟩ f =
        f ⟨σ.A', n', σ.lam, σ.mu, σ.F⟩ := by
      intro f
      simp [galois_descent_data_galois_descent_heights.step_mean, hc]
    rw [h_sieve_weight, h_sieve_weight]
    have e1 := entropy_difference_via_quotient (σ.C_measure_equals B C) σ.n hq (fun ω : K × K × K => ω.1) (fun ω => ω.1 + ω.2.1)
    have e2 := measure_diff_equals_quotient_measure (σ.C_measure_equals B C) σ.n hq (fun ω : K × K × K => ω.1)
    have eval_rename_sum_inr_eq_aeval_map := measure_diff_equals_quotient_measure (σ.C_measure_equals B C) σ.n hq (fun ω : K × K × K => ω.2.1)
    have hl : galois_descent_data_galois_descent_heights.C_measure_equals B C ⟨σ.A', n', σ.lam, σ.mu, σ.F⟩ = σ.C_measure_equals B C := rfl
    rw [← hn', ← hS] at e1 e2 eval_rename_sum_inr_eq_aeval_map
    have finrank_dual_sum := congrArg (fun t => ε * t) e2
    have final_cond := congrArg (fun t => ε * t) eval_rename_sum_inr_eq_aeval_map
    simp only [galois_descent_data_galois_descent_heights.ev_join_meet_defect, galois_descent_data_galois_descent_heights.energy_functional, hl]
    linarith

end valuation_height_bounds_3.entropy_axioms_and_sumset_bounds.entropy_quotient.entropy_congruence_quotient
