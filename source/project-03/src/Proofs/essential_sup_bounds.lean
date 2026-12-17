module
public import Proofs.product_entropy_bounds
public import Proofs.valuation_algebraic_laws
public import Proofs.entropy_pushforward_measure
public import Proofs.valuation_round_down
public import Proofs.sigma_measure_bounds
public import Proofs.pair_swap_involution
public import Proofs.conditional_independence
public import Proofs.valuation_quotient_measure

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.entropy_axioms_and_sumset_bounds.essential_supremum_bounds
open Finset Real NumberField IsDedekindDomain valuation_rounding_grid
open scoped Classical

variable {Ω α β γ δ : Type}

private lemma essential_sup_add_le_right (hE : entropy_axioms) {μ : finitely_supported_weighted_measure Ω} (hμ : μ.is_probability_measure_entropy_mutual_information_fundamentals) (X : Ω → α) (Z : Ω → γ)
    (Y : Ω → β) : μ.conditional_entropy_entropy_mutual_information_fundamentals (fun ω => (X ω, Z ω)) Y ≤ μ.conditional_entropy_entropy_mutual_information_fundamentals X Y + μ.conditional_entropy_entropy_mutual_information_fundamentals Z Y := by
  have h1 := (hE μ X Y Z hμ).2.2.2.2.2
  have h2 := (hE μ X Y (fun ω => (Y ω, Z ω)) hμ).2.2.2.1 fun ω _ ω' _ h => congrArg Prod.fst h
  linarith

private lemma conditional_expectation_monotonicity (hE : entropy_axioms) {μ : finitely_supported_weighted_measure Ω} (hμ : μ.is_probability_measure_entropy_mutual_information_fundamentals) (X : Ω → α) (Y : Ω → γ)
    (W : Ω → β) (h : μ.y_determines_x (fun ω => (W ω, Y ω)) X) : μ.conditional_entropy_entropy_mutual_information_fundamentals X W ≤ μ.conditional_entropy_entropy_mutual_information_fundamentals Y W := by
  have h1 := (hE μ Y W X hμ).2.2.2.2.2
  have h2 := (hE μ X W Y hμ).2.2.2.2.2
  have h3 := (hE μ X (fun ω => (W ω, Y ω)) X hμ).2.2.2.2.1 h
  have h4 := (hE μ Y (fun ω => (W ω, X ω)) X hμ).1
  have h5 := conditional_independence_equality_2.pushforward_pair_swap μ X Y W
  linarith

private lemma essential_sup_ae_le_left (hE : entropy_axioms) {μ : finitely_supported_weighted_measure Ω} (hμ : μ.is_probability_measure_entropy_mutual_information_fundamentals) (X : Ω → α) (Y : Ω → β)
    (Z : Ω → γ) (h : μ.y_determines_x Z Y) : μ.conditional_entropy_entropy_mutual_information_fundamentals X Z ≤ μ.conditional_entropy_entropy_mutual_information_fundamentals X Y :=
  (hE μ X Y Z hμ).2.2.2.1 h

private lemma essSup_measure_isFinite (μ : finitely_supported_weighted_measure Ω) (hμ : μ.is_probability_measure_entropy_mutual_information_fundamentals) (W : Ω → γ) : (μ.indicator_embed W).is_probability_measure_entropy_mutual_information_fundamentals := by
  refine ⟨sigma_measure_properties.measure_nonneg_on_pair μ hμ W, ?_⟩
  have h := entropy_and_uniform_measure.map_measure_fst_probability μ W hμ fun _ => True
  simp only [finitely_supported_weighted_measure.measure_of_event, filter_true] at h
  rw [h]
  exact hμ.2

variable {K : Type} [Field K] [NumberField K]

theorem essential_sup_product_bound (hE : entropy_axioms) {ε κ field_data h_divisibility_lift : ℝ} {R₀ : ℕ} {P : Finset (HeightOneSpectrum (𝓞 K))}
    {A B C : Finset K} {σ : galois_descent_data_galois_descent_heights K} (hB : B.Nonempty) (hC : C.Nonempty) (hst : σ.bad_partition_condition P A B C ε κ R₀)
    {q : HeightOneSpectrum (𝓞 K)} {Δ : ℕ} (m : K → ℤ)
    (hy : (σ.C_measure_equals B C).conditional_entropy_entropy_mutual_information_fundamentals (fun ω => translate_set_by_valuation q (σ.n q + lift Δ) ω.2.1) (fun ω => reduce_element P σ.n ω.2.1) ≤ field_data)
    (hξ : (σ.C_measure_equals B C).conditional_entropy_entropy_mutual_information_fundamentals
      (fun ω => (step_three q m Δ ω.2.2, translate_set_by_valuation q (σ.n q + lift Δ + step_three q m Δ ω.2.2) (ω.1 * ω.2.2)))
      (fun ω => Quotient.mk σ.F (ω.1, ω.2.2)) ≤ h_divisibility_lift) :
    ((σ.C_measure_equals B C).indicator_embed fun ω => (ω.1 + ω.2.1, reduce_element P σ.n ω.1)).conditional_entropy_entropy_mutual_information_fundamentals
      (fun x => (step_three q m Δ x.1.2.2, translate_set_by_valuation q (σ.n q + lift Δ + step_three q m Δ x.1.2.2) (x.1.1 * x.1.2.2),
        translate_set_by_valuation q (σ.n q + lift Δ + step_three q m Δ x.1.2.2) (x.2.1 * x.1.2.2),
        translate_set_by_valuation q (σ.n q + lift Δ) x.1.2.1, translate_set_by_valuation q (σ.n q + lift Δ) x.2.2.1))
      (fun x => (Quotient.mk σ.F (x.1.1, x.1.2.2), reduce_element P σ.n x.1.2.1)) ≤ 2 * field_data + 2 * h_divisibility_lift := by
  have boolean_component_weight := hst.1
  set μ := σ.C_measure_equals B C with h_mu_def
  have hμ : μ.is_probability_measure_entropy_mutual_information_fundamentals := sigma_measure_properties.sigma_pair_has_property boolean_component_weight.2.1 hB hC
  set ν := μ.indicator_embed fun ω => (ω.1 + ω.2.1, reduce_element P σ.n ω.1) with delta_ratio_def
  have hν : ν.is_probability_measure_entropy_mutual_information_fundamentals := essSup_measure_isFinite μ hμ _
  have hsupp : ∀ x ∈ ν.supp, (x.1.1 ∈ σ.A' ∧ x.1.2.1 ∈ B ∧ x.1.2.2 ∈ C) ∧ (x.2.1 ∈ σ.A' ∧ x.2.2.1 ∈ B ∧ x.2.2.2 ∈ C) ∧
      x.1.1 + x.1.2.1 = x.2.1 + x.2.2.1 ∧ reduce_element P σ.n x.1.1 = reduce_element P σ.n x.2.1 := by
    intro x hx
    simp only [delta_ratio_def, h_mu_def, finitely_supported_weighted_measure.indicator_embed, galois_descent_data_galois_descent_heights.C_measure_equals, finitely_supported_weighted_measure.uniformly_bounded_finite_collection, mem_filter, mem_product, Prod.mk.injEq] at hx
    exact ⟨hx.1.1, hx.1.2, hx.2.1, hx.2.2⟩
  set e : K → ℤ := step_three q m Δ
  set k : ℤ := σ.n q + lift Δ
  set type_d : K × K × K → Quotient σ.F := fun ω => Quotient.mk σ.F (ω.1, ω.2.2)
  set V : (K × K × K) × (K × K × K) → Quotient σ.F × (HeightOneSpectrum (𝓞 K) → Set K) :=
    fun x => (type_d x.1, reduce_element P σ.n x.1.2.1)
  set X₁ : (K × K × K) × (K × K × K) → ℤ × Set K := fun x => (e x.1.2.2, translate_set_by_valuation q (k + e x.1.2.2) (x.1.1 * x.1.2.2))
  set X₂ : (K × K × K) × (K × K × K) → Set K := fun x => translate_set_by_valuation q (k + e x.1.2.2) (x.2.1 * x.1.2.2)
  set X₃ : (K × K × K) × (K × K × K) → Set K := fun x => translate_set_by_valuation q k x.1.2.1
  set X₄ : (K × K × K) × (K × K × K) → Set K := fun x => translate_set_by_valuation q k x.2.2.1
  have weighted_sum_eq_2 : ν.conditional_entropy_entropy_mutual_information_fundamentals (fun x => (e x.1.2.2, translate_set_by_valuation q (k + e x.1.2.2) (x.1.1 * x.1.2.2), X₂ x, X₃ x, X₄ x)) V ≤
      ν.conditional_entropy_entropy_mutual_information_fundamentals (fun x => (X₁ x, X₂ x, X₃ x, X₄ x)) V :=
    conditional_expectation_monotonicity hE hν _ _ V fun x _ x' _ h => by
      simp only [Prod.mk.injEq, X₁] at h ⊢
      exact ⟨h.2.1.1, h.2.1.2, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
  have hsplit : ν.conditional_entropy_entropy_mutual_information_fundamentals (fun x => (X₁ x, X₂ x, X₃ x, X₄ x)) V ≤
      ν.conditional_entropy_entropy_mutual_information_fundamentals X₁ V + ν.conditional_entropy_entropy_mutual_information_fundamentals X₂ V + ν.conditional_entropy_entropy_mutual_information_fundamentals X₃ V + ν.conditional_entropy_entropy_mutual_information_fundamentals X₄ V := by
    have a1 := essential_sup_add_le_right hE hν X₁ (fun x => (X₂ x, X₃ x, X₄ x)) V
    have a2 := essential_sup_add_le_right hE hν X₂ (fun x => (X₃ x, X₄ x)) V
    have a3 := essential_sup_add_le_right hE hν X₃ X₄ V
    linarith
  have h₁ : ν.conditional_entropy_entropy_mutual_information_fundamentals X₁ V ≤ h_divisibility_lift := by
    have s1 := essential_sup_ae_le_left hE hν X₁ (fun x => type_d x.1) V fun x _ x' _ h => congrArg Prod.fst h
    have s2 : ν.conditional_entropy_entropy_mutual_information_fundamentals X₁ (fun x => type_d x.1) = μ.conditional_entropy_entropy_mutual_information_fundamentals
        (fun ω => (e ω.2.2, translate_set_by_valuation q (k + e ω.2.2) (ω.1 * ω.2.2))) type_d :=
      entropy_and_uniform_measure.joint_entropy_congruence_of_pushforward ν μ _ _ _ _ fun E =>
        entropy_and_uniform_measure.map_measure_fst_probability μ _ hμ fun ω => E ((e ω.2.2, translate_set_by_valuation q (k + e ω.2.2) (ω.1 * ω.2.2)), type_d ω)
    linarith
  have h₂ : ν.conditional_entropy_entropy_mutual_information_fundamentals X₂ V ≤ h_divisibility_lift := by
    have s0 := conditional_expectation_monotonicity hE hν X₂
      (fun x => (e x.1.2.2, translate_set_by_valuation q (k + e x.1.2.2) (x.2.1 * x.1.2.2))) V fun x _ x' _ h => by
        simp only [Prod.mk.injEq] at h
        exact h.2.2
    have det_bound_divisibility : ν.y_determines_x V (fun x => Quotient.mk σ.F (x.2.1, x.1.2.2)) := by
      intro x hx x' hx' h
      simp only [V, type_d, Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3, h4⟩ := hsupp x hx
      obtain ⟨h_coeff_eq_9, h2', h_g3_fixed, h_a4_ne_zero⟩ := hsupp x' hx'
      have e1 : Quotient.mk σ.F (x.2.1, x.1.2.2) = Quotient.mk σ.F (x.1.1, x.1.2.2) :=
        Quotient.sound (σ.F.iseqv.symm (boolean_component_weight.2.2.2.2 _ h1.1 _ h2.1 _ h1.2.2 h4))
      have e2 : Quotient.mk σ.F (x'.2.1, x'.1.2.2) = Quotient.mk σ.F (x'.1.1, x'.1.2.2) :=
        Quotient.sound (σ.F.iseqv.symm (boolean_component_weight.2.2.2.2 _ h_coeff_eq_9.1 _ h2'.1 _ h_coeff_eq_9.2.2 h_a4_ne_zero))
      dsimp only
      rw [e1, e2]
      exact h.1
    have s1 := essential_sup_ae_le_left hE hν
      (fun x => (e x.1.2.2, translate_set_by_valuation q (k + e x.1.2.2) (x.2.1 * x.1.2.2))) _ V det_bound_divisibility
    have s2 : ν.conditional_entropy_entropy_mutual_information_fundamentals (fun x => (e x.1.2.2, translate_set_by_valuation q (k + e x.1.2.2) (x.2.1 * x.1.2.2)))
        (fun x => Quotient.mk σ.F (x.2.1, x.1.2.2)) =
        μ.conditional_entropy_entropy_mutual_information_fundamentals (fun ω => (e ω.2.2, translate_set_by_valuation q (k + e ω.2.2) (ω.1 * ω.2.2))) type_d := by
      refine entropy_and_uniform_measure.joint_entropy_congruence_of_pushforward ν μ _ _ _ _ fun E => ?_
      have hx := pair_swap_involution.measure_invariant_under_swap σ.A' B C (fun p => (p.1 + p.2, reduce_element P σ.n p.1))
        fun x => E ((e x.1.2.2, translate_set_by_valuation q (k + e x.1.2.2) (x.1.1 * x.1.2.2)), type_d x.1)
      rw [← entropy_and_uniform_measure.map_measure_fst_probability μ _ hμ fun ω => E ((e ω.2.2, translate_set_by_valuation q (k + e ω.2.2) (ω.1 * ω.2.2)), type_d ω)]
      exact hx
    linarith
  have h₃ : ν.conditional_entropy_entropy_mutual_information_fundamentals X₃ V ≤ field_data := by
    have s1 := essential_sup_ae_le_left hE hν X₃ (fun x => reduce_element P σ.n x.1.2.1) V
      fun x _ x' _ h => congrArg Prod.snd h
    have s2 : ν.conditional_entropy_entropy_mutual_information_fundamentals X₃ (fun x => reduce_element P σ.n x.1.2.1) =
        μ.conditional_entropy_entropy_mutual_information_fundamentals (fun ω => translate_set_by_valuation q k ω.2.1) (fun ω => reduce_element P σ.n ω.2.1) :=
      entropy_and_uniform_measure.joint_entropy_congruence_of_pushforward ν μ _ _ _ _ fun E =>
        entropy_and_uniform_measure.map_measure_fst_probability μ _ hμ fun ω => E (translate_set_by_valuation q k ω.2.1, reduce_element P σ.n ω.2.1)
    linarith
  have h₄ : ν.conditional_entropy_entropy_mutual_information_fundamentals X₄ V ≤ field_data := by
    have s1 := essential_sup_ae_le_left hE hν X₄ (fun x => reduce_element P σ.n x.1.2.1) V
      fun x _ x' _ h => congrArg Prod.snd h
    have hb : ∀ x ∈ ν.supp, reduce_element P σ.n x.1.2.1 = reduce_element P σ.n x.2.2.1 := by
      intro x hx
      obtain ⟨-, -, h3, h4⟩ := hsupp x hx
      have matrix_dim : x.1.2.1 = (x.1.1 + x.1.2.1) - x.1.1 := by ring
      have eb' : x.2.2.1 = (x.1.1 + x.1.2.1) - x.2.1 := by rw [h3]; ring
      rw [matrix_dim, eb']
      exact valuation_quotient_product_measure.valuation_subtraction_invariant P σ.n _ h4
    have s2 : ν.conditional_entropy_entropy_mutual_information_fundamentals X₄ (fun x => reduce_element P σ.n x.1.2.1) = ν.conditional_entropy_entropy_mutual_information_fundamentals X₄ (fun x => reduce_element P σ.n x.2.2.1) :=
      conditional_independence_equality_2.conditional_independence_equality hE hν _ _ _
        (fun x hx x' hx' h => by rw [← hb x hx, ← hb x' hx']; exact h)
        (fun x hx x' hx' h => by rw [hb x hx, hb x' hx']; exact h)
    have main_theorem_chain_2_main_implication_chains : ν.conditional_entropy_entropy_mutual_information_fundamentals X₄ (fun x => reduce_element P σ.n x.2.2.1) =
        μ.conditional_entropy_entropy_mutual_information_fundamentals (fun ω => translate_set_by_valuation q k ω.2.1) (fun ω => reduce_element P σ.n ω.2.1) :=
      entropy_and_uniform_measure.joint_entropy_congruence_of_pushforward ν μ _ _ _ _ fun E =>
        entropy_and_uniform_measure.map_fst_preserves_measure μ _ hμ fun ω => E (translate_set_by_valuation q k ω.2.1, reduce_element P σ.n ω.2.1)
    linarith
  have := weighted_sum_eq_2.trans hsplit
  linarith

end valuation_height_bounds_3.entropy_axioms_and_sumset_bounds.essential_supremum_bounds
