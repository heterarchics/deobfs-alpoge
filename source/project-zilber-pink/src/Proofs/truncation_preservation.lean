module
public import Proofs.translation_split_regular
public import Proofs.rational_approx_existence
public import Proofs.truncated_sequence_regularity
public import Proofs.field_galois_approximation_transfer
public import Proofs.field_ext_decoding_bound

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {σ : Type} [Fintype σ] [DecidableEq σ]


private theorem bijection_preservation {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {E : saturation_set → Γ} (hE : proper_analytic_action_data E) (e : Γ ≃ Δ) :
    proper_analytic_action_data fun o => e (E o) := by
  obtain ⟨⟨I, hI⟩, hp⟩ := hE
  refine ⟨⟨I, fun x y hxy => by simp only [hI hxy]⟩, fun c => ?_⟩
  have h1 : (fun o => e (E o) = c) = fun o => E o = e.symm c := by
    funext o; exact propext (e.eq_symm_apply).symm
  rw [h1, hp, Fintype.card_congr e]

private theorem min_truncation_preserves_property_field_galois_approximation {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a) (θ : ℝ≥0) :
    decreasing_truncated_sequence_prop n fun i μ => min (a i μ) θ := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun m => (hm m).min measurable_const, ⟨B, fun m μ => (min_le_left _ _).trans (hB m μ)⟩,
    fun m μ => min_le_min_right _ (hd m μ), fun m hm' => ?_⟩
  funext μ; simp [hz m hm']

private theorem subtraction_preserves_property {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a) (θ : ℝ≥0) :
    decreasing_truncated_sequence_prop n fun i μ => a i μ - θ := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun m => (hm m).sub measurable_const, ⟨B, fun m μ => tsub_le_self.trans (hB m μ)⟩,
    fun m μ => tsub_le_tsub_right (hd m μ) _, fun m hm' => ?_⟩
  funext μ; simp [hz m hm']

omit [DecidableEq σ] in
private theorem sum_elim_additive_combinatorics_sieve_3 {ω : prime_weight_structure} {S : ℝ} {n : ℕ} {σ' : Type} [Fintype σ']
    {x : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {y : Nat.Primes → σ' → ℕ → ℝ → ℝ≥0} (hx : bounded_coefficient_condition_additive_combinatorics_sieve ω S n x)
    (hy : bounded_coefficient_condition_additive_combinatorics_sieve ω S n y) (hc : (Fintype.card σ : ℝ) + Fintype.card σ' ≤ S) :
    bounded_coefficient_condition_additive_combinatorics_sieve ω S n fun P => Sum.elim (x P) (y P) := by
  refine ⟨fun P hP => ⟨fun γ => ?_, fun γ m μ => ?_⟩, ?_, hx.2.2⟩
  · cases γ with
    | inl α => exact (hx.1 P hP).1 α
    | inr α => exact (hy.1 P hP).1 α
  · cases γ with
    | inl α => exact (hx.1 P hP).2 α m μ
    | inr α => exact (hy.1 P hP).2 α m μ
  · rw [Fintype.card_sum]; push_cast; exact hc

omit [DecidableEq σ] in
private theorem min_truncation_preserves {ω : prime_weight_structure} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    (ha : bounded_coefficient_condition_additive_combinatorics_sieve ω S n a) (θ : ℝ≥0) : bounded_coefficient_condition_additive_combinatorics_sieve ω S n fun P α i μ => min (a P α i μ) θ :=
  ⟨fun P hP => ⟨fun α => min_truncation_preserves_property_field_galois_approximation ((ha.1 P hP).1 α) θ,
    fun α m μ => (NNReal.coe_le_coe.mpr (min_le_left _ _)).trans ((ha.1 P hP).2 α m μ)⟩, ha.2.1, ha.2.2⟩

omit [DecidableEq σ] in
private theorem subtraction_preserves {ω : prime_weight_structure} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    (ha : bounded_coefficient_condition_additive_combinatorics_sieve ω S n a) (θ : ℝ≥0) : bounded_coefficient_condition_additive_combinatorics_sieve ω S n fun P α i μ => a P α i μ - θ :=
  ⟨fun P hP => ⟨fun α => subtraction_preserves_property ((ha.1 P hP).1 α) θ,
    fun α m μ => (NNReal.coe_le_coe.mpr tsub_le_self).trans ((ha.1 P hP).2 α m μ)⟩, ha.2.1, ha.2.2⟩

omit [Fintype σ] [DecidableEq σ] in
private theorem sum_elim_zmod_density_equidistribution {w : main_construction_data_additive_combinatorics_sieve L} {ω : prime_weight_structure} {S : ℝ} {n : ℕ} {σ' : Type} {q : σ → ℕ} {q' : σ' → ℕ}
    (hq : w.parameter_size_constraints_complexity_degree_bounds ω S n q) (hq' : w.parameter_size_constraints_complexity_degree_bounds ω S n q') : w.parameter_size_constraints_complexity_degree_bounds ω S n (Sum.elim q q') := fun γ => by
  cases γ with
  | inl α => exact hq α
  | inr α => exact hq' α

private theorem swap_sum_elim {w : main_construction_data_additive_combinatorics_sieve L} {ω : prime_weight_structure} {S : ℝ} {n : ℕ} {σ' : Type} [Fintype σ'] [DecidableEq σ']
    {x : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {y : Nat.Primes → σ' → ℕ → ℝ → ℝ≥0}
    (hst : bounded_coefficient_condition_additive_combinatorics_sieve ω S n fun P => Sum.elim (x P) (y P)) {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} {q' : σ' → ℕ}
    [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] {B e : ℝ}
    (h : w.compatibility_condition_extension_data_boundedness ω S n (fun P => Sum.elim (x P) (y P)) β (Sum.elim q q') B e) :
    w.compatibility_condition_extension_data_boundedness ω S n (fun P => Sum.elim (y P) (x P)) β (Sum.elim q' q) B e := by
  intro X hX
  let swap_flag : ((γ : σ' ⊕ σ) → uniform_ball w.D (Sum.elim q' q γ)) ≃ ((γ : σ ⊕ σ') → uniform_ball w.D (Sum.elim q q' γ)) :=
    { toFun := fun c γ => match γ with
        | .inl α => c (.inr α)
        | .inr α => c (.inl α)
      invFun := fun c γ => match γ with
        | .inl α => c (.inr α)
        | .inr α => c (.inl α)
      left_inv := fun c => by funext γ; cases γ <;> rfl
      right_inv := fun c => by funext γ; cases γ <;> rfl }
  let Y : (γ : σ ⊕ σ') → saturation_set → uniform_ball w.D (Sum.elim q q' γ) := fun γ o => swap_flag (fun δ => X δ o) γ
  have hY : proper_analytic_action_data fun o γ => Y γ o := bijection_preservation hX swap_flag
  have h1 := (h Y hY).indep_family_reindex hst (Equiv.sumComm σ σ')
  have e1 : (fun P => Sum.elim (y P) (x P)) = fun P => Sum.elim (x P) (y P) ∘ (Equiv.sumComm σ σ').symm := by
    funext P γ; cases γ <;> rfl
  have e2 : (fun γ o => inv_apply_2 (w.ext_galois_basis β) (X γ o)) =
      (fun γ o => inv_apply_2 (w.ext_galois_basis β) (Y γ o)) ∘ (Equiv.sumComm σ σ').symm := by
    funext γ; cases γ <;> rfl
  rw [e1, e2]; exact h1

private theorem additivity_bound_private {w : main_construction_data_additive_combinatorics_sieve L} {ω : prime_weight_structure} {S G : ℝ} (hreg : w.ultrafilter_growth_data ω S G) {n : ℕ}
    {a b : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} (ha : bounded_coefficient_condition_additive_combinatorics_sieve ω S n a) (hb : bounded_coefficient_condition_additive_combinatorics_sieve ω S n b) (hab : bounded_coefficient_condition_additive_combinatorics_sieve ω S n (a + b))
    {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} [∀ α, NeZero (q α)] (hq : w.parameter_size_constraints_complexity_degree_bounds ω S n q) {B B' e e' : ℝ} (hB : B ≤ G)
    (hB' : B' ≤ G) (he : e ≤ 1) (coroot_commutes_with_other_e : e' ≤ 1) (h : w.compatibility_condition_extension_data_boundedness ω S n a β q B e) (h' : w.compatibility_condition_extension_data_boundedness ω S n b β q B' e') :
    w.compatibility_condition_extension_data_boundedness ω S n (a + b) β q (B + B' + S ^ 30) (e + e' + 1 / S) := by
  have hS : (1 : ℝ) ≤ S := by linarith [hreg.1.1]
  intro X hX
  exact main_construction_data_additive_combinatorics_sieve.approximation_with_fixed_radius.add hreg (field_ext_transfer_bound w hS hreg.2.1 ha hq hX) (field_ext_transfer_bound w hS hreg.2.1 hb hq hX)
    (field_ext_transfer_bound w hS hreg.2.1 hab hq hX) hB hB' he coroot_commutes_with_other_e (h X hX) (h' X hX)

private theorem regularity_bounds {w : main_construction_data_additive_combinatorics_sieve L} {ω : prime_weight_structure} {S G : ℝ} (hreg : w.ultrafilter_growth_data ω S G) :
    1 ≤ S ∧ S ^ 30 ≤ G ∧ 1 / S ≤ 1 ∧ 0 ≤ G := by
  have hS : (1 : ℝ) ≤ S := by linarith [hreg.1.1]
  have t_pow_bound_2 : S ^ 30 ≤ S ^ 50 := pow_le_pow_right₀ hS (by norm_num)
  have hG := hreg.1.2.1
  refine ⟨hS, t_pow_bound_2.trans hG, by rw [div_le_one (by linarith)]; exact hS, ?_⟩
  have : (0 : ℝ) ≤ S ^ 50 := by positivity
  linarith

theorem main_construction_data_additive_combinatorics_sieve.compatibility_condition_extension_data_boundedness.meet_ladder {w : main_construction_data_additive_combinatorics_sieve L} {ω : prime_weight_structure} {S G : ℝ} (hreg : w.ultrafilter_growth_data ω S G) {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} (ha : bounded_coefficient_condition_additive_combinatorics_sieve ω S n a) (hσ : 2 * (Fintype.card σ : ℝ) ≤ S)
    {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} [∀ α, NeZero (q α)] (hq : w.parameter_size_constraints_complexity_degree_bounds ω S n q)
    (h_pow_ineq_5 : ∀ α, ∀ P ∈ ω.S, 8 * (P : ℝ) ^ n * S ^ 40 ≤ q α) {θ : ℝ≥0} (hθ : (θ : ℝ) ≤ S) {B e : ℝ} (hB : B ≤ G)
    (he : e ≤ 1) (h : w.compatibility_condition_extension_data_boundedness ω S n a β q B e) :
    w.compatibility_condition_extension_data_boundedness ω S n (fun P α i μ => min (a P α i μ) θ) β q (B + 2 * S ^ 30) (e + 2 / S) := by
  obtain ⟨hS1, t_pow_bound_2, hS', h_min_spec⟩ := regularity_bounds hreg
  have hS0 : (0 : ℝ) < S := by linarith
  obtain ⟨P₀, hP₀⟩ : ω.S.Nonempty := by
    by_contra kernel_nonzero
    rw [Finset.not_nonempty_iff_eq_empty] at kernel_nonzero
    have := ω.gaussian_sum_one_dim_bound
    simp [kernel_nonzero] at this
  have s_pow_20_pos : (0 : ℝ) < S ^ 20 := by positivity
  let q' : σ → ℕ := fun α => ⌊(q α : ℝ) / S ^ 20⌋₊
  have le_ceil_2 : ∀ α, ∀ P ∈ ω.S, 4 * (P : ℝ) ^ n * S ^ 20 ≤ q' α := by
    intro α P hP
    have z_sub_x_ne_zero := h_pow_ineq_5 α P hP
    have hP1 : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast P.prop.one_lt.le
    have h_find_spec_3 : (1 : ℝ) ≤ (P : ℝ) ^ n := one_le_pow₀ hP1
    have h_one_le_pow_9 : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ hS1
    have hlt := Nat.lt_floor_add_one ((q α : ℝ) / S ^ 20)
    have h_bound_78 : S ^ 40 = S ^ 20 * S ^ 20 := by ring
    have eval_homogeneous_division_equivalence : 8 * (P : ℝ) ^ n * S ^ 20 ≤ (q α : ℝ) / S ^ 20 := by
      rw [le_div_iff₀ s_pow_20_pos]; nlinarith
    have h1 : 1 ≤ (P : ℝ) ^ n * S ^ 20 := by nlinarith
    have : (q' α : ℝ) = (⌊(q α : ℝ) / S ^ 20⌋₊ : ℝ) := rfl
    linarith
  have h_q_prime_pos : ∀ α, (0 : ℝ) < q' α := fun α => by
    have h := le_ceil_2 α P₀ hP₀
    have : (0 : ℝ) < (P₀ : ℝ) := by exact_mod_cast P₀.prop.pos
    have : 0 < 4 * (P₀ : ℝ) ^ n * S ^ 20 := by positivity
    linarith
  have : ∀ α, NeZero (q' α) := fun α => ⟨fun h0 => by have := h_q_prime_pos α; rw [h0, Nat.cast_zero] at this; linarith⟩
  have h_eq_q : ∀ α, (q' α : ℝ) * S ^ 20 ≤ q α := fun α => by
    have := Nat.floor_le (a := (q α : ℝ) / S ^ 20) (by positivity)
    exact (le_div_iff₀ s_pow_20_pos).mp this
  have hq' : w.parameter_size_constraints_complexity_degree_bounds ω S n q' := fun α => by
    refine ⟨?_, le_ceil_2 α⟩
    have hle : (q' α : ℝ) ≤ q α := by
      have := h_eq_q α
      have : (q' α : ℝ) ≤ (q' α : ℝ) * S ^ 20 := le_mul_of_one_le_right (h_q_prime_pos α).le (one_le_pow₀ hS1)
      linarith
    have hd : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
    exact (mul_le_mul_of_nonneg_left (Real.log_le_log (h_q_prime_pos α) hle) hd).trans (hq α).1
  have exists_integer_valued_element_sharing_kernel := main_construction_data_additive_combinatorics_sieve.compatibility_condition_extension_data_boundedness.split hreg ha hσ hq hq' h_eq_q hθ (by linarith) (by linarith) h
  have hst := sum_elim_additive_combinatorics_sieve_3 (min_truncation_preserves ha θ) (subtraction_preserves ha θ) (by linarith)
  have hd := main_construction_data_additive_combinatorics_sieve.compatibility_condition_extension_data_boundedness.drop hreg (a := fun P α i μ => min (a P α i μ) θ) (a' := fun P α i μ => a P α i μ - θ) hst
    (sum_elim_zmod_density_equidistribution hq hq') (by linarith) (by linarith) exists_integer_valued_element_sharing_kernel
  have e1 : B + 2 * S ^ 30 = B + S ^ 30 + S ^ 30 := by ring
  have e2 : e + 2 / S = e + 1 / S + 1 / S := by ring
  rw [e1, e2]; exact hd

theorem main_construction_data_additive_combinatorics_sieve.compatibility_condition_extension_data_boundedness.predicate_monotone_in_radius_v2 {w : main_construction_data_additive_combinatorics_sieve L} {ω : prime_weight_structure} {S G : ℝ} (hreg : w.ultrafilter_growth_data ω S G) {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} (ha : bounded_coefficient_condition_additive_combinatorics_sieve ω S n a) (hσ : 2 * (Fintype.card σ : ℝ) ≤ S)
    {β : L ≃ₐ[ℚ] L} {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]
    (hq : w.parameter_size_constraints_complexity_degree_bounds ω S n q) (hq' : w.parameter_size_constraints_complexity_degree_bounds ω S n q') (h_eq_q : ∀ α, (q' α : ℝ) * S ^ 20 ≤ q α) {θ : ℝ≥0} (hθ : (θ : ℝ) ≤ S)
    {B e : ℝ} (hB : B ≤ G) (he : e ≤ 1) (h : w.compatibility_condition_extension_data_boundedness ω S n a β q B e) :
    w.compatibility_condition_extension_data_boundedness ω S n (fun P α i μ => a P α i μ - θ) β q' (B + 2 * S ^ 30) (e + 2 / S) := by
  obtain ⟨hS1, t_pow_bound_2, hS', h_min_spec⟩ := regularity_bounds hreg
  have exists_integer_valued_element_sharing_kernel := main_construction_data_additive_combinatorics_sieve.compatibility_condition_extension_data_boundedness.split hreg ha hσ hq hq' h_eq_q hθ (by linarith) (by linarith) h
  have theta_series_eq := swap_sum_elim (sum_elim_additive_combinatorics_sieve_3 (min_truncation_preserves ha θ) (subtraction_preserves ha θ) (by linarith)) exists_integer_valued_element_sharing_kernel
  have hst := sum_elim_additive_combinatorics_sieve_3 (subtraction_preserves ha θ) (min_truncation_preserves ha θ) (by linarith)
  have hd := main_construction_data_additive_combinatorics_sieve.compatibility_condition_extension_data_boundedness.drop hreg (a := fun P α i μ => a P α i μ - θ) (a' := fun P α i μ => min (a P α i μ) θ) hst
    (sum_elim_zmod_density_equidistribution hq' hq) (by linarith) (by linarith) theta_series_eq
  have e1 : B + 2 * S ^ 30 = B + S ^ 30 + S ^ 30 := by ring
  have e2 : e + 2 / S = e + 1 / S + 1 / S := by ring
  rw [e1, e2]; exact hd

theorem main_construction_data_additive_combinatorics_sieve.compatibility_condition_extension_data_boundedness.special_vector_sum_or_zero {w : main_construction_data_additive_combinatorics_sieve L} {ω : prime_weight_structure} {S G : ℝ} (hreg : w.ultrafilter_growth_data ω S G) {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} (ha : bounded_coefficient_condition_additive_combinatorics_sieve ω S n a) (hσ : 2 * (Fintype.card σ : ℝ) ≤ S)
    {β : L ≃ₐ[ℚ] L} {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]
    (hq : w.parameter_size_constraints_complexity_degree_bounds ω S n q) (hq' : w.parameter_size_constraints_complexity_degree_bounds ω S n q') (h_eq_q : ∀ α, (q' α : ℝ) * S ^ 20 ≤ q α) {B e : ℝ} (hB : B ≤ G)
    (he : e ≤ 1) (h : w.compatibility_condition_extension_data_boundedness ω S n a β q B e) : w.compatibility_condition_extension_data_boundedness ω S n a β q' (B + 2 * S ^ 30) (e + 2 / S) := by
  have hc := main_construction_data_additive_combinatorics_sieve.compatibility_condition_extension_data_boundedness.predicate_monotone_in_radius_v2 hreg ha hσ hq hq' h_eq_q (θ := 0) (by rw [NNReal.coe_zero]; linarith [hreg.1.1]) hB he h
  simpa only [tsub_zero] using hc

theorem main_construction_data_additive_combinatorics_sieve.compatibility_condition_extension_data_boundedness.min_add_x {w : main_construction_data_additive_combinatorics_sieve L} {ω : prime_weight_structure} {S G : ℝ} (hreg : w.ultrafilter_growth_data ω S G) {n : ℕ}
    {a b : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} (ha : bounded_coefficient_condition_additive_combinatorics_sieve ω S n a)
    (hb : bounded_coefficient_condition_additive_combinatorics_sieve ω S n b) (hab : bounded_coefficient_condition_additive_combinatorics_sieve ω S n (a + b)) (hσ : 2 * (Fintype.card σ : ℝ) ≤ S) {β : L ≃ₐ[ℚ] L}
    {q : σ → ℕ} [∀ α, NeZero (q α)] (hq : w.parameter_size_constraints_complexity_degree_bounds ω S n q) (h_pow_ineq_5 : ∀ α, ∀ P ∈ ω.S, 8 * (P : ℝ) ^ n * S ^ 40 ≤ q α)
    {B B' e e' : ℝ} (hB : B ≤ G) (hB' : B' ≤ G) (h_lin_form_bound : B + B' + S ^ 30 ≤ G) (he : e ≤ 1) (coroot_commutes_with_other_e : e' ≤ 1)
    (hee : e + e' + 1 / S ≤ 1) (h : w.compatibility_condition_extension_data_boundedness ω S n a β q B e) (h' : w.compatibility_condition_extension_data_boundedness ω S n b β q B' e') :
    w.compatibility_condition_extension_data_boundedness ω S n (fun P α i μ => min (a P α i μ + b P α i μ) 1) β q (B + B' + 3 * S ^ 30) (e + e' + 3 / S) := by
  obtain ⟨hS1, t_pow_bound_2, hS', h_min_spec⟩ := regularity_bounds hreg
  have hs := additivity_bound_private hreg ha hb hab hq hB hB' he coroot_commutes_with_other_e h h'
  have hm := main_construction_data_additive_combinatorics_sieve.compatibility_condition_extension_data_boundedness.meet_ladder hreg hab hσ hq h_pow_ineq_5 (θ := 1) (by rw [NNReal.coe_one]; exact hS1) h_lin_form_bound hee hs
  have e1 : B + B' + 3 * S ^ 30 = B + B' + S ^ 30 + 2 * S ^ 30 := by ring
  have e2 : e + e' + 3 / S = e + e' + 1 / S + 2 / S := by ring
  rw [e1, e2]; exact hm

theorem main_construction_data_additive_combinatorics_sieve.compatibility_condition_extension_data_boundedness.add {w : main_construction_data_additive_combinatorics_sieve L} {ω : prime_weight_structure} {S G : ℝ} (hreg : w.ultrafilter_growth_data ω S G) {n : ℕ}
    {a b : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} (ha : bounded_coefficient_condition_additive_combinatorics_sieve ω S n a)
    (hb : bounded_coefficient_condition_additive_combinatorics_sieve ω S n b) (hab : bounded_coefficient_condition_additive_combinatorics_sieve ω S n (a + b)) {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} [∀ α, NeZero (q α)]
    (hq : w.parameter_size_constraints_complexity_degree_bounds ω S n q) {B B' e e' : ℝ} (hB : B ≤ G) (hB' : B' ≤ G) (he : e ≤ 1) (coroot_commutes_with_other_e : e' ≤ 1)
    (h : w.compatibility_condition_extension_data_boundedness ω S n a β q B e) (h' : w.compatibility_condition_extension_data_boundedness ω S n b β q B' e') :
    w.compatibility_condition_extension_data_boundedness ω S n (a + b) β q (B + B' + S ^ 30) (e + e' + 1 / S) := by
  exact additivity_bound_private hreg ha hb hab hq hB hB' he coroot_commutes_with_other_e h h'

theorem main_construction_data_additive_combinatorics_sieve.compatibility_condition_extension_data_boundedness.smul {w : main_construction_data_additive_combinatorics_sieve L} {ω : prime_weight_structure} {S G : ℝ} (hreg : w.ultrafilter_growth_data ω S G) {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} (ha : bounded_coefficient_condition_additive_combinatorics_sieve ω S n a) {c : ℝ≥0}
    (hc : (c : ℝ) ≤ S) (hca : bounded_coefficient_condition_additive_combinatorics_sieve ω S n (c • a)) {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} [∀ α, NeZero (q α)]
    (hq : w.parameter_size_constraints_complexity_degree_bounds ω S n q) {B e : ℝ} (hB : B ≤ G) (he : e ≤ 1) (hce : c * e ≤ 1) (h : w.compatibility_condition_extension_data_boundedness ω S n a β q B e) :
    w.compatibility_condition_extension_data_boundedness ω S n (c • a) β q (c * B) (c * e + 1 / S) := by
  have hS : (1 : ℝ) ≤ S := by linarith [hreg.1.1]
  intro X hX
  exact main_construction_data_additive_combinatorics_sieve.approximation_with_fixed_radius.smul hreg (field_ext_transfer_bound w hS hreg.2.1 ha hq hX) hc (field_ext_transfer_bound w hS hreg.2.1 hca hq hX) hB he hce
    (h X hX)

theorem main_construction_data_additive_combinatorics_sieve.compatibility_condition_extension_data_boundedness.height_sum_le_bounded_arithmetic_instances_3 {w : main_construction_data_additive_combinatorics_sieve L} {ω : prime_weight_structure} {S G : ℝ} (hreg : w.ultrafilter_growth_data ω S G) {n : ℕ} {ι : Type}
    (s : Finset ι) (hs : (s.card : ℝ) ≤ S) {a : ι → Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    (ha : ∀ i ∈ s, bounded_coefficient_condition_additive_combinatorics_sieve ω S n (a i)) (hsum : bounded_coefficient_condition_additive_combinatorics_sieve ω S n (∑ i ∈ s, a i)) {β : L ≃ₐ[ℚ] L}
    {q : σ → ℕ} [∀ α, NeZero (q α)] (hq : w.parameter_size_constraints_complexity_degree_bounds ω S n q) {B e : ι → ℝ} (hB : ∀ i ∈ s, B i ≤ G)
    (hBs : ∑ i ∈ s, B i ≤ G) (he : ∀ i ∈ s, e i ≤ 1) (h : ∀ i ∈ s, w.compatibility_condition_extension_data_boundedness ω S n (a i) β q (B i) (e i)) :
    w.compatibility_condition_extension_data_boundedness ω S n (∑ i ∈ s, a i) β q (∑ i ∈ s, B i + S ^ 30) (∑ i ∈ s, e i + 1 / S) := by
  have hS : (1 : ℝ) ≤ S := by linarith [hreg.1.1]
  intro X hX
  exact main_construction_data_additive_combinatorics_sieve.approximation_with_fixed_radius.height_sum_le_bounded_arithmetic_instances_3 hreg s hs (fun i hi => field_ext_transfer_bound w hS hreg.2.1 (ha i hi) hq hX)
    (field_ext_transfer_bound w hS hreg.2.1 hsum hq hX) hB hBs he (fun i hi => h i hi X hX)

end additive_combinatorics_sieve.Field.field_galois_approximation
