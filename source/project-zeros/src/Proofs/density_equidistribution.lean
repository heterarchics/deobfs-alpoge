module

public import Proofs.zeta_approximation_sieve
public import Proofs.rational_approximation_bound
public import Proofs.fiberwise_sum_injectivity

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.canonical_submodule_pair.approximation_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

theorem outer_measure_monotone_crt_zmod_function_equivalences {A B : product_finite_type → Prop} (h : ∀ o, A o → B o) : probability_x A ≤ probability_x B := by
  unfold probability_x
  exact measureReal_mono fun o ho => h o ho

theorem outer_measure_subadditive_outer_measure_and_shift_bounds (A B : product_finite_type → Prop) : probability_x (fun o => A o ∨ B o) ≤ probability_x A + probability_x B := by
  unfold probability_x
  exact measureReal_union_le (μ := well_typed_assignment) {o | A o} {o | B o}

theorem pair_independent_snd {M N : ℕ} [NeZero M] [NeZero N] {E₁ : product_finite_type → ZMod M} {E₂ : product_finite_type → ZMod N}
    (hE : uniform_random_variable (shifted_pair E₁ E₂)) : uniform_random_variable E₂ :=
  entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure.pair_independent_snd hE

theorem unit_matrix_preserves_relation {M : ℕ} [NeZero M] {E₁ E₂ : product_finite_type → ZMod M} (hE : uniform_random_variable (shifted_pair E₁ E₂)) {c₁ : ZMod M} (c₂ : ZMod M)
    (hc : IsUnit c₁) : uniform_random_variable fun o => c₁ * E₁ o + c₂ * E₂ o := by
  let f : ZMod M × ZMod M →+ ZMod M :=
    { toFun := fun p => c₁ * p.1 + c₂ * p.2
      map_zero' := by simp
      map_add' := by intro x y; simp only [Prod.fst_add, Prod.snd_add]; ring }
  have hf : Function.Surjective f := by
    intro y
    obtain ⟨u, hu⟩ := hc
    refine ⟨(↑u⁻¹ * y, 0), ?_⟩
    show c₁ * (↑u⁻¹ * y) + c₂ * 0 = y
    rw [mul_zero, add_zero, ← hu, Units.mul_inv_cancel_left]
  exact hE.comp (surjective_add_hom_is_measurable f hf)

theorem density_linear_combination_triangle {M : ℕ} [NeZero M] {E₁ E₂ : product_finite_type → ZMod M} {V₁ V₂ W : product_finite_type → ℤ} (c₁ c₂ : ℤ) :
    probability_x (fun o => (c₁ : ZMod M) * E₁ o + (c₂ : ZMod M) * E₂ o ≠ slice_by_fixed_q M W o) ≤
      probability_x (fun o => E₁ o ≠ slice_by_fixed_q M V₁ o) + probability_x (fun o => E₂ o ≠ slice_by_fixed_q M V₂ o) +
        probability_x (fun o => W o ≠ c₁ * V₁ o + c₂ * V₂ o) := by
  have h1 : ∀ o, (c₁ : ZMod M) * E₁ o + (c₂ : ZMod M) * E₂ o ≠ slice_by_fixed_q M W o →
      (E₁ o ≠ slice_by_fixed_q M V₁ o ∨ E₂ o ≠ slice_by_fixed_q M V₂ o) ∨ W o ≠ c₁ * V₁ o + c₂ * V₂ o := by
    intro o h
    by_contra hc
    push_neg at hc
    obtain ⟨⟨h₁, h₂⟩, h₃⟩ := hc
    apply h
    rw [h₁, h₂]
    simp only [slice_by_fixed_q, h₃]
    push_cast
    ring
  calc _ ≤ probability_x (fun o => (E₁ o ≠ slice_by_fixed_q M V₁ o ∨ E₂ o ≠ slice_by_fixed_q M V₂ o) ∨ W o ≠ c₁ * V₁ o + c₂ * V₂ o) :=
        outer_measure_monotone_crt_zmod_function_equivalences h1
    _ ≤ probability_x (fun o => E₁ o ≠ slice_by_fixed_q M V₁ o ∨ E₂ o ≠ slice_by_fixed_q M V₂ o) + probability_x (fun o => W o ≠ c₁ * V₁ o + c₂ * V₂ o) :=
        outer_measure_subadditive_outer_measure_and_shift_bounds _ _
    _ ≤ _ := by linarith [outer_measure_subadditive_outer_measure_and_shift_bounds (fun o => E₁ o ≠ slice_by_fixed_q M V₁ o) (fun o => E₂ o ≠ slice_by_fixed_q M V₂ o)]

theorem injective_modular_construction (ω : prime_weight_structure) {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν) {Hn : ℝ} (one_le_h : 1 ≤ Hn)
    (diff_helper : ∀ v, 1 ≤ ν v ∧ (ν v : ℝ) ≤ Hn) {a : ℕ} (imaginary_part_inequality : 1 ≤ a) (main_implication_one_holds_number_theoretic_transfer : a ≤ 2) {wi : ℤ} (hw0 : 0 ≤ wi)
    (hwH : (wi : ℝ) ≤ Hn) (hoff : ∀ v, (a : ℤ) * (wi - ν v) + 1 ≠ 0) :
    ω.weight_exception_sum_bound (((k : ℝ) + 1) ^ 2 * Real.log (6 * Hn) / ω.Λ) fun P =>
      (Function.Injective fun v => ((ν v : ℤ) : algebraic_closure_zmod P)) ∧ ((a : ℕ) : algebraic_closure_zmod P) ≠ 0 ∧
        ∀ v, (((a : ℤ) * (wi - ν v) + 1 : ℤ) : algebraic_closure_zmod P) ≠ 0 := by
  classical
  set N : Finset ℤ := Finset.univ.image fun v => (a : ℤ) * ν v with hN
  have ha0 : (0 : ℤ) < a := by exact_mod_cast imaginary_part_inequality
  have hinj : Function.Injective fun v => (a : ℤ) * ν v := fun v v' h => hν (mul_left_cancel₀ ha0.ne' h)
  have hcard : N.card = k := by
    rw [hN, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have h_ceil_bound_11 : (a : ℝ) ≤ 2 := by exact_mod_cast main_implication_one_holds_number_theoretic_transfer
  have h_one_le_a : (1 : ℝ) ≤ a := by exact_mod_cast imaginary_part_inequality
  have wi_nonneg_2 : (0 : ℝ) ≤ wi := by exact_mod_cast hw0
  have h_sc_reaches : ∀ x ∈ N, |(x : ℝ)| ≤ 3 * Hn := by
    intro x hx
    rw [hN, Finset.mem_image] at hx
    obtain ⟨v, -, rfl⟩ := hx
    have h1 : (1 : ℝ) ≤ ν v := by exact_mod_cast (diff_helper v).1
    have h2 := (diff_helper v).2
    push_cast
    rw [abs_of_nonneg (by positivity)]
    nlinarith
  have hsN : (a : ℤ) * wi + 1 ∉ N := by
    intro hs
    rw [hN, Finset.mem_image] at hs
    obtain ⟨v, -, boolean_component_weight⟩ := hs
    apply hoff v
    linear_combination -boolean_component_weight
  have quadratic_form_bound_by_rank : |(((a : ℤ) * wi + 1 : ℤ) : ℝ)| ≤ 3 * Hn := by
    push_cast
    rw [abs_of_nonneg (by positivity)]
    nlinarith
  have hM := inj_on_zmod_modulus_bound ω (N := N) (s := (a : ℤ) * wi + 1) (Hn := 3 * Hn) (by linarith) h_sc_reaches hsN quadratic_form_bound_by_rank
  rw [hcard] at hM
  refine prime_weight_structure.weight_exception_sum_bound.mono ω hM (by rw [show (2 : ℝ) * (3 * Hn) = 6 * Hn by ring]) ?_
  intro P hP hI
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  have h7 := ω.prime_lower_bound_2 P hP
  have hc : ∀ x y : ℤ, ((x : algebraic_closure_zmod P) = (y : algebraic_closure_zmod P)) ↔ ((x : ZMod (P : ℕ)) = (y : ZMod (P : ℕ))) := by
    intro x y
    rw [← map_intCast (algebraMap (ZMod (P : ℕ)) (algebraic_closure_zmod P)) x,
      ← map_intCast (algebraMap (ZMod (P : ℕ)) (algebraic_closure_zmod P)) y]
    exact (algebraMap (ZMod (P : ℕ)) (algebraic_closure_zmod P)).injective.eq_iff
  have hmem : ∀ v, (a : ℤ) * ν v ∈ ((insert ((a : ℤ) * wi + 1) N : Finset ℤ) : Set ℤ) := by
    intro v
    rw [Finset.coe_insert]
    exact Set.mem_insert_of_mem _ (Finset.mem_coe.2 (Finset.mem_image_of_mem (fun v => (a : ℤ) * ν v) (Finset.mem_univ v)))
  have aeval_membership : (a : ℤ) * wi + 1 ∈ ((insert ((a : ℤ) * wi + 1) N : Finset ℤ) : Set ℤ) := by
    rw [Finset.coe_insert]
    exact Set.mem_insert _ _
  refine ⟨fun v v' h => ?_, fun h0 => ?_, fun v h0 => ?_⟩
  · have h1 := (hc _ _).1 h
    apply hinj
    apply hI (hmem v) (hmem v')
    show (((a : ℤ) * ν v : ℤ) : ZMod (P : ℕ)) = (((a : ℤ) * ν v' : ℤ) : ZMod (P : ℕ))
    push_cast
    rw [h1]
  · have h1 : ((a : ℕ) : ZMod (P : ℕ)) = 0 := by
      apply (algebraMap (ZMod (P : ℕ)) (algebraic_closure_zmod P)).injective
      rw [map_natCast, h0, map_zero]
    have h2 := (CharP.cast_eq_zero_iff (ZMod (P : ℕ)) (P : ℕ) a).1 h1
    have := Nat.le_of_dvd (by omega) h2
    omega
  · have h1 := (hc _ 0).1 (by rw [h0]; simp)
    apply hsN
    have h2 := hI aeval_membership (hmem v) (by
      show (((a : ℤ) * wi + 1 : ℤ) : ZMod (P : ℕ)) = (((a : ℤ) * ν v : ℤ) : ZMod (P : ℕ))
      push_cast at h1 ⊢
      linear_combination h1)
    rw [h2]
    exact Finset.mem_image_of_mem (fun v => (a : ℤ) * ν v) (Finset.mem_univ v)

end spectral_character_approximation.canonical_submodule_pair.approximation_bounds
