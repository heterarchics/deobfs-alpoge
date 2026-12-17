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

private def split_off_element_equiv {σ : Type} [DecidableEq σ] (α : σ) : Unit ⊕ {γ : σ // γ ≠ α} ≃ σ where
  toFun := Sum.elim (fun _ => α) Subtype.val
  invFun γ := if h : γ = α then Sum.inl () else Sum.inr ⟨γ, h⟩
  left_inv y := by
    rcases y with u | ⟨γ, hγ⟩
    · simp
    · simp [hγ]
  right_inv γ := by
    by_cases h : γ = α
    · subst h
      simp
    · simp [h]

private theorem independent_family_single_index {D : Type} [Fintype D] [DecidableEq D] {σ : Type} [Fintype σ] [DecidableEq σ]
    {Q : σ → ℕ} [∀ γ, NeZero (Q γ)] {X : (γ : σ) → saturation_set → uniform_ball D (Q γ)} (hX : proper_analytic_action_data fun o γ => X γ o) (α : σ) :
    proper_analytic_action_data fun o (_ : Unit) => X α o := by
  let f : ((γ : σ) → uniform_ball D (Q γ)) →+ (Unit → uniform_ball D (Q α)) :=
    { toFun := fun g _ => g α, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hf : Function.Surjective f := by
    intro c
    refine ⟨Function.update (0 : (γ : σ) → uniform_ball D (Q γ)) α (c ()), ?_⟩
    funext u
    simp [f]
  exact proper_analytic_action_data.comp hX (surjective_add_hom_is_measurable f hf)

theorem main_construction_data_additive_combinatorics_sieve.compatibility_condition_extension_data_boundedness.multi_index_bound {w : main_construction_data_additive_combinatorics_sieve L} {ω : prime_weight_structure} {S G : ℝ} (hreg : w.ultrafilter_growth_data ω S G) {n : ℕ} {σ : Type}
    [Fintype σ] [DecidableEq σ] (hσ : (Fintype.card σ : ℝ) ≤ S) {s : σ → Nat.Primes → ℕ → ℝ → ℝ≥0}
    {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} [∀ α, NeZero (q α)] {B e : σ → ℝ} (hB : ∀ α, B α ≤ G) (hBs : ∑ α, B α ≤ G)
    (he : ∀ α, e α ≤ 1) (hst : ∀ α, ∀ P ∈ ω.S, decreasing_truncated_sequence_prop n (s α P)) (hle : ∀ α P m μ, (s α P m μ : ℝ) ≤ 1)
    (h_good_regime : w.parameter_size_constraints_complexity_degree_bounds ω S n q) (h : ∀ α, w.compatibility_condition_extension_data_boundedness ω S n (fun P (_ : Unit) => s α P) β (fun _ => q α) (B α) (e α)) :
    w.compatibility_condition_extension_data_boundedness ω S n (fun P α => s α P) β q (∑ α, B α + S ^ 31) (∑ α, e α + 1 / S) := by
  have hS1 : (1 : ℝ) ≤ S := by linarith [hreg.1.1]
  have hS0 : (0 : ℝ) ≤ S := by linarith
  have house_zero_eq_zero_house_function_and_theta_polynomials : decreasing_truncated_sequence_prop n (0 : ℕ → ℝ → ℝ≥0) :=
    ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩
  rcases isEmpty_or_nonempty σ with h_sigma_9 | ⟨⟨α₀⟩⟩
  · intro X _
    have h0 : (fun P (α : σ) => s α P) = 0 := by
      funext P α
      exact (IsEmpty.false α).elim
    rw [h0]
    refine (w.trivial_field_galois_approximation ω hS0 n _).mono ?_ ?_
    · simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add]
      positivity
    · simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add]
      positivity
  have h_remaining_assumption : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S := by
    intro P hP
    obtain ⟨nonvanishing_log_representation, hq⟩ := main_construction_data_additive_combinatorics_sieve.parameter_size_constraints_complexity_degree_bounds.omega_is_good w h_good_regime α₀
    have h4 := hq P hP
    have hpos : (0 : ℝ) < (P : ℝ) ^ n := by
      have : (0 : ℝ) < (P : ℝ) := by exact_mod_cast P.2.pos
      positivity
    have h_pow_le_pow_30 : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ hS1
    have hle' : (P : ℝ) ^ n ≤ (q α₀ : ℝ) := by nlinarith
    calc (n : ℝ) * Real.log P = Real.log ((P : ℝ) ^ n) := by rw [Real.log_pow]
      _ ≤ Real.log (q α₀ : ℝ) := Real.log_le_log hpos hle'
      _ ≤ S := nonvanishing_log_representation
  set t : σ → Nat.Primes → σ → ℕ → ℝ → ℝ≥0 :=
    fun α P γ => if γ = α then s α P else 0 with ht
  have h_coefficient_condition_2 : ∀ α, bounded_coefficient_condition_additive_combinatorics_sieve ω S n (t α) := by
    intro α
    refine ⟨fun P hP => ⟨fun γ => ?_, fun γ m μ => ?_⟩, hσ, h_remaining_assumption⟩
    · by_cases hγ : γ = α
      · simp only [ht, hγ, if_true]
        exact hst α P hP
      · simp only [ht, hγ, if_false]
        exact house_zero_eq_zero_house_function_and_theta_polynomials
    · by_cases hγ : γ = α
      · simp only [ht, hγ, if_true]
        exact (hle α P m μ).trans hS1
      · simp only [ht, hγ, if_false, Pi.zero_apply, NNReal.coe_zero]
        exact hS0
  have hsum : ∑ α, t α = fun P (γ : σ) => s γ P := by
    funext P γ
    simp [ht, Finset.sum_apply]
  have ideal_sheaf_prop : bounded_coefficient_condition_additive_combinatorics_sieve ω S n (fun P (α : σ) => s α P) :=
    ⟨fun P hP => ⟨fun α => hst α P hP, fun α m μ => (hle α P m μ).trans hS1⟩, hσ, h_remaining_assumption⟩
  have h_pos_zero_two : ∀ α, w.compatibility_condition_extension_data_boundedness ω S n (t α) β q (B α) (e α) := by
    intro α X hX
    have h1 := h α (fun _ => X α) (independent_family_single_index hX α)
    have hsa : bounded_coefficient_condition_additive_combinatorics_sieve ω S n (fun P (_ : Unit) => s α P) :=
      ⟨fun P hP => ⟨fun _ => hst α P hP, fun _ m μ => (hle α P m μ).trans hS1⟩, by simpa using hS1, h_remaining_assumption⟩
    have h2 := h1.approx_sum_elim hsa (fun (y : {γ : σ // γ ≠ α}) o => inv_apply_2 (w.ext_galois_basis β) (X y.1 o))
    have orthogonal_bracket_yields_scalar : bounded_coefficient_condition_additive_combinatorics_sieve ω S n
        (fun P => Sum.elim (fun _ : Unit => s α P) (0 : {γ : σ // γ ≠ α} → ℕ → ℝ → ℝ≥0)) := by
      refine ⟨fun P hP => ⟨?_, ?_⟩, ?_, h_remaining_assumption⟩
      · rintro (u | y)
        · exact hst α P hP
        · exact house_zero_eq_zero_house_function_and_theta_polynomials
      · rintro (u | y) m μ
        · exact (hle α P m μ).trans hS1
        · simpa using hS0
      · rw [Fintype.card_congr (split_off_element_equiv α)]
        exact hσ
    have h3 := h2.indep_family_reindex orthogonal_bracket_yields_scalar (split_off_element_equiv α)
    have e1 : t α = fun P => Sum.elim (fun _ : Unit => s α P) (0 : {γ : σ // γ ≠ α} → ℕ → ℝ → ℝ≥0) ∘
        (split_off_element_equiv α).symm := by
      funext P γ
      by_cases hγ : γ = α
      · subst hγ
        simp [ht, split_off_element_equiv]
      · simp [ht, split_off_element_equiv, hγ]
    have e2 : (fun (γ : σ) o => inv_apply_2 (w.ext_galois_basis β) (X γ o)) = Sum.elim (fun (_ : Unit) o => inv_apply_2 (w.ext_galois_basis β) (X α o))
        (fun (y : {γ : σ // γ ≠ α}) o => inv_apply_2 (w.ext_galois_basis β) (X y.1 o)) ∘ (split_off_element_equiv α).symm := by
      funext γ
      by_cases hγ : γ = α
      · subst hγ
        simp [split_off_element_equiv]
      · simp [split_off_element_equiv, hγ]
    rw [e1, e2]
    exact h3
  have hS := main_construction_data_additive_combinatorics_sieve.compatibility_condition_extension_data_boundedness.height_sum_le_bounded_arithmetic_instances_3 hreg Finset.univ (by simpa using hσ) (fun α _ => h_coefficient_condition_2 α) (by rw [hsum]; exact ideal_sheaf_prop)
    h_good_regime (fun α _ => hB α) hBs (fun α _ => he α) (fun α _ => h_pos_zero_two α)
  rw [hsum] at hS
  intro X hX
  exact (hS X hX).mono (by linarith [pow_le_pow_right₀ hS1 (show 30 ≤ 31 by norm_num)]) le_rfl

end additive_combinatorics_sieve.Field.field_galois_approximation
