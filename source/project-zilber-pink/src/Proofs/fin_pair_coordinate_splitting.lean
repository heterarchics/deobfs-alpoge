module
public import Proofs.truncated_sequence_regularity
public import Proofs.truncation_preservation
public import Proofs.field_galois_approximation_transfer
public import Proofs.approximation_truncation
public import Proofs.projection_module_properties

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private def fin_pair_split_equiv (A : ℕ) (a : Fin A) : Fin A ⊕ {x : Fin A × Fin A // x.2 ≠ a} ≃ Fin A × Fin A where
  toFun := Sum.elim (fun α => (α, a)) Subtype.val
  invFun x := if h : x.2 = a then Sum.inl x.1 else Sum.inr ⟨x, h⟩
  left_inv y := by
    rcases y with α | ⟨x, hx⟩
    · simp
    · simp [hx]
  right_inv x := by
    by_cases h : x.2 = a
    · obtain ⟨α, b⟩ := x
      simp only at h
      subst h
      simp
    · simp [h]

private theorem fixing_one_coordinate_preserves_validity {A : ℕ} {D : Type} [Fintype D] [DecidableEq D] {Q : Fin A × Fin A → ℕ}
    [∀ x, NeZero (Q x)] {X : (x : Fin A × Fin A) → saturation_set → uniform_ball D (Q x)} (hX : proper_analytic_action_data fun o x => X x o)
    (a : Fin A) : proper_analytic_action_data fun o (α : Fin A) => X (α, a) o := by
  let f : ((x : Fin A × Fin A) → uniform_ball D (Q x)) →+ ((α : Fin A) → uniform_ball D (Q (α, a))) :=
    { toFun := fun g α => g (α, a), map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hf : Function.Surjective f := by
    intro c
    refine ⟨fun x => if h : x.2 = a then cast (congrArg (fun b => uniform_ball D (Q (x.1, b))) h.symm) (c x.1) else 0, ?_⟩
    funext α
    simp [f]
  exact proper_analytic_action_data.comp hX (surjective_add_hom_is_measurable f hf)

theorem main_construction_data_additive_combinatorics_sieve.compatibility_condition_extension_data_boundedness.height_prod_le {w : main_construction_data_additive_combinatorics_sieve L} {ω : prime_weight_structure} {S G : ℝ} (hreg : w.ultrafilter_growth_data ω S G) {n A : ℕ}
    (hA : (A : ℝ) ^ 2 ≤ S) {β : L ≃ₐ[ℚ] L} {s : Fin A → Nat.Primes → Fin A → ℕ → ℝ → ℝ≥0}
    {q : Fin A → Fin A → ℕ} [∀ a α, NeZero (q a α)] {B e : Fin A → ℝ} (hB : ∀ a, B a ≤ G)
    (hBs : ∑ a, B a ≤ G) (he : ∀ a, e a ≤ 1) (hst : ∀ a, ∀ P ∈ ω.S, ∀ α, decreasing_truncated_sequence_prop n (s a P α))
    (hle : ∀ a P α m μ, (s a P α m μ : ℝ) ≤ 1) (h_good_regime : w.parameter_size_constraints_complexity_degree_bounds ω S n fun x : Fin A × Fin A => q x.2 x.1)
    (h : ∀ a, w.compatibility_condition_extension_data_boundedness ω S n (s a) β (q a) (B a) (e a)) :
    w.compatibility_condition_extension_data_boundedness ω S n (fun P (x : Fin A × Fin A) => s x.2 P x.1) β (fun x : Fin A × Fin A => q x.2 x.1)
      (∑ a, B a + S ^ 31) (∑ a, e a + 1 / S) := by
  have hS1 : (1 : ℝ) ≤ S := by linarith [hreg.1.1]
  have hS0 : (0 : ℝ) ≤ S := by linarith
  have house_pow_le_pow_house : S ^ 30 ≤ S ^ 31 := pow_le_pow_right₀ hS1 (by norm_num)
  have house_zero_eq_zero_house_function_and_theta_polynomials : decreasing_truncated_sequence_prop n (0 : ℕ → ℝ → ℝ≥0) :=
    ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩
  rcases Nat.eq_zero_or_pos A with rfl | h_num_ne_zero
  · intro X _
    have h0 : (fun P (x : Fin 0 × Fin 0) => s x.2 P x.1) = 0 := by
      funext P x
      exact x.1.elim0
    rw [h0]
    refine (w.trivial_field_galois_approximation ω hS0 n _).mono ?_ ?_
    · simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add]
      positivity
    · simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add]
      positivity
  have h_remaining_assumption : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S := by
    intro P hP
    obtain ⟨nonvanishing_log_representation, hq⟩ := h_good_regime (⟨0, h_num_ne_zero⟩, ⟨0, h_num_ne_zero⟩)
    have h4 := hq P hP
    have hP1 : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast P.2.one_lt.le
    have hpos : (0 : ℝ) < (P : ℝ) ^ n := by positivity
    have h_pow_le_pow_30 : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ hS1
    have hle' : (P : ℝ) ^ n ≤ (q ⟨0, h_num_ne_zero⟩ ⟨0, h_num_ne_zero⟩ : ℝ) := by nlinarith
    have integral_valued_implies_bounded_denominator : (1 : ℝ) ≤ (q ⟨0, h_num_ne_zero⟩ ⟨0, h_num_ne_zero⟩ : ℝ) := by
      have := NeZero.pos (q ⟨0, h_num_ne_zero⟩ ⟨0, h_num_ne_zero⟩)
      exact_mod_cast this
    have hlq : 0 ≤ Real.log (q ⟨0, h_num_ne_zero⟩ ⟨0, h_num_ne_zero⟩ : ℝ) := Real.log_nonneg integral_valued_implies_bounded_denominator
    have hd : (1 : ℝ) ≤ (Fintype.card w.D : ℝ) := by exact_mod_cast w.card_D_ge_one
    calc (n : ℝ) * Real.log P = Real.log ((P : ℝ) ^ n) := by rw [Real.log_pow]
      _ ≤ Real.log (q ⟨0, h_num_ne_zero⟩ ⟨0, h_num_ne_zero⟩ : ℝ) := Real.log_le_log hpos hle'
      _ ≤ (Fintype.card w.D : ℝ) * Real.log (q ⟨0, h_num_ne_zero⟩ ⟨0, h_num_ne_zero⟩ : ℝ) := by nlinarith
      _ ≤ S := nonvanishing_log_representation
  have analytic_bound : (A : ℝ) ≤ S := by
    have h1 : (1 : ℝ) ≤ A := by exact_mod_cast h_num_ne_zero
    nlinarith
  have hcard : ((Fintype.card (Fin A × Fin A) : ℕ) : ℝ) ≤ S := by
    rw [Fintype.card_prod, Fintype.card_fin]
    push_cast
    nlinarith
  set t : Fin A → Nat.Primes → Fin A × Fin A → ℕ → ℝ → ℝ≥0 :=
    fun a P x => if x.2 = a then s a P x.1 else 0 with ht
  have h_coefficient_condition_2 : ∀ a, bounded_coefficient_condition_additive_combinatorics_sieve ω S n (t a) := by
    intro a
    refine ⟨fun P hP => ⟨fun x => ?_, fun x m μ => ?_⟩, hcard, h_remaining_assumption⟩
    · by_cases hx : x.2 = a
      · simp only [ht, hx, if_true]
        exact hst a P hP x.1
      · simp only [ht, hx, if_false]
        exact house_zero_eq_zero_house_function_and_theta_polynomials
    · by_cases hx : x.2 = a
      · simp only [ht, hx, if_true]
        exact (hle a P x.1 m μ).trans hS1
      · simp only [ht, hx, if_false, Pi.zero_apply, NNReal.coe_zero]
        exact hS0
  have hsum : ∑ a, t a = fun P (x : Fin A × Fin A) => s x.2 P x.1 := by
    funext P x
    simp [ht, Finset.sum_apply]
  have ideal_sheaf_prop : bounded_coefficient_condition_additive_combinatorics_sieve ω S n (fun P (x : Fin A × Fin A) => s x.2 P x.1) :=
    ⟨fun P hP => ⟨fun x => hst x.2 P hP x.1, fun x m μ => (hle x.2 P x.1 m μ).trans hS1⟩, hcard, h_remaining_assumption⟩
  have h_pos_zero_two : ∀ a, w.compatibility_condition_extension_data_boundedness ω S n (t a) β (fun x : Fin A × Fin A => q x.2 x.1) (B a) (e a) := by
    intro a X hX
    have h1 := h a (fun α => X (α, a)) (fixing_one_coordinate_preserves_validity hX a)
    have hsa : bounded_coefficient_condition_additive_combinatorics_sieve ω S n (s a) :=
      ⟨fun P hP => ⟨hst a P hP, fun α m μ => (hle a P α m μ).trans hS1⟩, by simpa using analytic_bound, h_remaining_assumption⟩
    have h2 := h1.approx_sum_elim hsa
      (fun (y : {x : Fin A × Fin A // x.2 ≠ a}) o => inv_apply_2 (w.ext_galois_basis β) (X y.1 o))
    have orthogonal_bracket_yields_scalar : bounded_coefficient_condition_additive_combinatorics_sieve ω S n (fun P => Sum.elim (s a P) (0 : {x : Fin A × Fin A // x.2 ≠ a} → ℕ → ℝ → ℝ≥0)) := by
      refine ⟨fun P hP => ⟨?_, ?_⟩, ?_, h_remaining_assumption⟩
      · rintro (α | y)
        · exact hst a P hP α
        · exact house_zero_eq_zero_house_function_and_theta_polynomials
      · rintro (α | y) m μ
        · exact (hle a P α m μ).trans hS1
        · simpa using hS0
      · rw [Fintype.card_congr (fin_pair_split_equiv A a)]
        exact hcard
    have h3 := h2.indep_family_reindex orthogonal_bracket_yields_scalar (fin_pair_split_equiv A a)
    have e1 : t a = fun P => Sum.elim (s a P) (0 : {x : Fin A × Fin A // x.2 ≠ a} → ℕ → ℝ → ℝ≥0) ∘
        (fin_pair_split_equiv A a).symm := by
      funext P x
      by_cases hx : x.2 = a
      · obtain ⟨α, b⟩ := x
        simp only at hx
        subst hx
        simp [ht, fin_pair_split_equiv]
      · simp [ht, fin_pair_split_equiv, hx]
    have e2 : (fun (x : Fin A × Fin A) o => inv_apply_2 (w.ext_galois_basis β) (X x o)) =
        Sum.elim (fun (α : Fin A) o => inv_apply_2 (w.ext_galois_basis β) (X (α, a) o))
          (fun (y : {x : Fin A × Fin A // x.2 ≠ a}) o => inv_apply_2 (w.ext_galois_basis β) (X y.1 o)) ∘
          (fin_pair_split_equiv A a).symm := by
      funext x
      by_cases hx : x.2 = a
      · obtain ⟨α, b⟩ := x
        simp only at hx
        subst hx
        simp [fin_pair_split_equiv]
      · simp [fin_pair_split_equiv, hx]
    show w.approximation_with_fixed_radius ω S n (t a) (fun (x : Fin A × Fin A) o => inv_apply_2 (w.ext_galois_basis β) (X x o)) (B a) (e a)
    rw [e1, e2]
    exact h3
  have hS := main_construction_data_additive_combinatorics_sieve.compatibility_condition_extension_data_boundedness.height_sum_le_bounded_arithmetic_instances_3 hreg Finset.univ (by simpa using analytic_bound) (fun a _ => h_coefficient_condition_2 a) (by rw [hsum]; exact ideal_sheaf_prop)
    h_good_regime (fun a _ => hB a) hBs (fun a _ => he a) (fun a _ => h_pos_zero_two a)
  rw [hsum] at hS
  intro X hX
  exact (hS X hX).mono (by linarith) le_rfl

end additive_combinatorics_sieve.Field.field_galois_approximation
