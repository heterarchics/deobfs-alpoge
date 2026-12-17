module
public import Proofs.diophantine_approximation_majorant
public import Proofs.modular_approximation_independence
public import Proofs.modular_assignment_setup
public import Proofs.bounded_coefficient_cond
public import Proofs.uniform_random_preservation
public import Proofs.bounded_sum_collapse
public import Proofs.good_regime_bounds

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

namespace mod_p_independence_counting

theorem loc_preserved_under_map_shear_matrix_equidistribution {Γ Δ : Type} {Z : saturation_set → Γ} {Y : saturation_set → Δ} (h : Loc Z) (hY : measurable_wrt Y Z) : Loc Y := by
  obtain ⟨I, hI⟩ := h
  exact ⟨I, fun x y hxy => hY x y (hI hxy)⟩

theorem exists_pair_loc_and_nondeg (q₁ dehydrate_polynomial : ℕ) [NeZero q₁] [NeZero dehydrate_polynomial] :
    ∃ (X : saturation_set → ZMod q₁) (Y : saturation_set → ZMod dehydrate_polynomial), proper_analytic_action_data (pair_height_add X Y) ∧ Loc (pair_height_add X Y) := by
  obtain ⟨E, J, -, hE, -⟩ := setup_instance_with_nezero_nat (ZMod q₁ × ZMod dehydrate_polynomial) ∅
  exact ⟨fun ω => (E ω).1, fun ω => (E ω).2, hE, hE.1⟩

theorem single_update_comb_eq {q₁ dehydrate_polynomial : ℕ} [NeZero q₁] [NeZero dehydrate_polynomial] {X : saturation_set → ZMod q₁} {Y : saturation_set → ZMod dehydrate_polynomial}
    (h : proper_analytic_action_data (pair_height_add X Y)) (k : ℤ) : proper_analytic_action_data (coprimality_of_Z_up X fun ω => k * inv_apply_2 Y ω) := by
  obtain ⟨hX, -, hXY⟩ := indep_pair_iff_probabilistic_independence_bounds_3.mp h
  refine entropy_decomposition_determinant.probabilistic_independence_bounds.chain_of_boxes.independent_shift_preserves_property hX (hXY.mono (independent_family_measure.Z_independent_of_itself X) ?_)
  intro ω ω' he
  simp only [inv_apply_2, he]

theorem loc_of_scaled_pair {q₁ dehydrate_polynomial : ℕ} {X : saturation_set → ZMod q₁} {Y : saturation_set → ZMod dehydrate_polynomial} (h : Loc (pair_height_add X Y)) (k : ℤ) :
    Loc (inv_apply_2 (coprimality_of_Z_up X fun ω => k * inv_apply_2 Y ω)) := by
  refine loc_preserved_under_map_shear_matrix_equidistribution h ?_
  intro ω ω' he
  simp only [pair_height_add, Prod.mk.injEq] at he
  simp only [inv_apply_2, coprimality_of_Z_up, he.1, he.2]

theorem equidistributed_constant_extension {Γ : Type} [Fintype Γ] {Z : saturation_set → Γ} (h : proper_analytic_action_data Z) : proper_analytic_action_data fun o (_ : Unit) => Z o := by
  let e : Γ ≃ (Unit → Γ) :=
    { toFun := fun x _ => x, invFun := fun f => f (), left_inv := fun _ => rfl,
      right_inv := fun f => funext fun u => by cases u; rfl }
  exact independent_family_measure.equiv_preserves_valid_config h e

def affine_equiv {R : Type} [CommRing R] (u : Rˣ) (c : R) : R ≃ R :=
  (Units.mulLeft u).trans (Equiv.subLeft c)

theorem affine_equiv_apply {R : Type} [CommRing R] (u : Rˣ) (c b : R) :
    affine_equiv u c b = c - (u : R) * b := rfl

def four_R_le_A1R (P : Nat.Primes) (hP : 7 ≤ (P : ℕ)) : (ZMod ((P : ℕ) ^ 1))ˣ :=
  ZMod.unitOfCoprime 4 (by
    have h2 : Nat.Coprime 2 (P : ℕ) := (Nat.coprime_primes Nat.prime_two P.2).mpr (by omega)
    have h4 : Nat.Coprime (2 ^ 2) ((P : ℕ) ^ 1) := Nat.Coprime.pow 2 1 h2
    simpa using h4)

theorem unit_four_mod_prime_coeq (P : Nat.Primes) (hP : 7 ≤ (P : ℕ)) : ((four_R_le_A1R P hP : (ZMod ((P : ℕ) ^ 1))ˣ) : ZMod ((P : ℕ) ^ 1)) = 4 := by
  unfold four_R_le_A1R
  rw [ZMod.coe_unitOfCoprime]
  norm_num

theorem filter_measure_nonneg (A : saturation_set → Prop) : 0 ≤ probability_x A := by
  unfold probability_x
  exact measureReal_nonneg

theorem mod_p_counting_bound {q₁ dehydrate_polynomial : ℕ} [NeZero q₁] [NeZero dehydrate_polynomial] {X : saturation_set → ZMod q₁} {Y : saturation_set → ZMod dehydrate_polynomial}
    (hXY : proper_analytic_action_data (pair_height_add X Y)) {m : ℕ} [NeZero m] {E₆ E' : saturation_set → ZMod m} (hE : proper_analytic_action_data (pair_height_add E₆ E')) {τ : ℝ}
    (hτ : probability_x (fun ω => E₆ ω ≠ real_span_lie m (inv_apply_2 (coprimality_of_Z_up X fun ω => 6 * inv_apply_2 Y ω)) ω) + probability_x (fun ω => E' ω ≠ real_span_lie m (inv_apply_2 Y) ω) +
      12 * (dehydrate_polynomial : ℝ) / q₁ ≤ τ) (v : ℕ) (boolean_component_weight : v ≤ 6) :
    valid_modular_assignment τ (fun (_ : Unit) ω => E₆ ω - ((6 - v : ℕ) : ZMod m) * E' ω)
      (fun _ => inv_apply_2 (coprimality_of_Z_up X fun ω => (v : ℤ) * inv_apply_2 Y ω)) := by
  obtain ⟨reduction_coordinate_height_dichotomy, -, a6_ne_zero⟩ := indep_pair_iff_probabilistic_independence_bounds_3.mp hE
  have hu := (Indep.apply_equiv_x reduction_coordinate_height_dichotomy a6_ne_zero.symm.symm (fun b => Equiv.subRight (((6 - v : ℕ) : ZMod m) * b))).1
  refine ⟨equidistributed_constant_extension hu, fun _ => ?_⟩
  exact (disagreement_rate_inequality hXY v boolean_component_weight).trans hτ

theorem mod_p_counting_and_independence {q₁ dehydrate_polynomial : ℕ} [NeZero q₁] [NeZero dehydrate_polynomial] {X : saturation_set → ZMod q₁} {Y : saturation_set → ZMod dehydrate_polynomial}
    (hXY : proper_analytic_action_data (pair_height_add X Y)) {P : Nat.Primes} (hP : 7 ≤ (P : ℕ)) {E₆ E' : saturation_set → ZMod ((P : ℕ) ^ 1)}
    (hE : proper_analytic_action_data (pair_height_add E₆ E')) (hind : Indep E' (pair_height_add (inv_apply_2 (coprimality_of_Z_up X fun ω => 6 * inv_apply_2 Y ω)) E₆)) {τ : ℝ}
    (hτ : probability_x (fun ω => E₆ ω ≠ real_span_lie ((P : ℕ) ^ 1) (inv_apply_2 (coprimality_of_Z_up X fun ω => 6 * inv_apply_2 Y ω)) ω) +
      probability_x (fun ω => E' ω ≠ real_span_lie ((P : ℕ) ^ 1) (inv_apply_2 Y) ω) + 12 * (dehydrate_polynomial : ℝ) / q₁ ≤ τ) :
    valid_modular_assignment τ (Sum.elim (fun (_ : Unit) => E₆) (fun (_ : Unit) ω => E₆ ω - 4 * E' ω))
        (Sum.elim (fun (_ : Unit) => inv_apply_2 (coprimality_of_Z_up X fun ω => 6 * inv_apply_2 Y ω))
          (fun (_ : Unit) => inv_apply_2 (coprimality_of_Z_up X fun ω => ((2 : ℕ) : ℤ) * inv_apply_2 Y ω))) ∧
      Indep (fun o (_ : Unit) => E₆ o - 4 * E' o)
        (pair_height_add (fun o (_ : Unit) => inv_apply_2 (coprimality_of_Z_up X fun ω => 6 * inv_apply_2 Y ω) o) (fun o (_ : Unit) => E₆ o)) := by
  set u := four_R_le_A1R P hP with hu
  have eta_in_interval : (u : ZMod ((P : ℕ) ^ 1)) = 4 := unit_four_mod_prime_coeq P hP
  let e : ZMod ((P : ℕ) ^ 1) × ZMod ((P : ℕ) ^ 1) ≃ (Unit ⊕ Unit → ZMod ((P : ℕ) ^ 1)) :=
    { toFun := fun x α => Sum.elim (fun _ => x.1) (fun _ => x.1 - 4 * x.2) α
      invFun := fun f => (f (Sum.inl ()), (u⁻¹ : (ZMod ((P : ℕ) ^ 1))ˣ) * (f (Sum.inl ()) - f (Sum.inr ())))
      left_inv := fun x => by
        obtain ⟨a, b⟩ := x
        simp only [Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq, true_and]
        rw [← eta_in_interval, sub_sub_cancel, ← mul_assoc, Units.inv_mul, one_mul]
      right_inv := fun f => by
        funext α
        rcases α with ⟨⟩ | ⟨⟩
        · rfl
        · simp only [Sum.elim_inr]
          rw [← eta_in_interval, ← mul_assoc, Units.mul_inv, one_mul, sub_sub_cancel] }
  have h_map_eq_2 : (fun o α => Sum.elim (fun (_ : Unit) => E₆) (fun (_ : Unit) ω => E₆ ω - 4 * E' ω) α o) =
      fun ω => e (pair_height_add E₆ E' ω) := by
    funext o α
    rcases α with ⟨⟩ | ⟨⟩ <;> rfl
  refine ⟨⟨?_, fun α => ?_⟩, ?_⟩
  · rw [h_map_eq_2]
    exact independent_family_measure.equiv_preserves_valid_config hE e
  · rcases α with ⟨⟩ | ⟨⟩
    · have h1 := filter_measure_nonneg (fun ω => E' ω ≠ real_span_lie ((P : ℕ) ^ 1) (inv_apply_2 Y) ω)
      have h2 : (0 : ℝ) ≤ 12 * (dehydrate_polynomial : ℝ) / q₁ := by positivity
      simp only [Sum.elim_inl]
      linarith
    · have h := (disagreement_rate_inequality (m := (P : ℕ) ^ 1) (E₆ := E₆) (E' := E') hXY 2 (by norm_num)).trans hτ
      simp only [Sum.elim_inr]
      convert h using 4
  ·
    obtain ⟨-, h', -⟩ := indep_pair_iff_probabilistic_independence_bounds_3.mp hE
    have h_approx_cond_3 := (Indep.apply_equiv_x h' hind fun w => affine_equiv u w.2).2
    refine h_approx_cond_3.mono ?_ ?_
    · intro ω ω' h
      funext _
      simp only [affine_equiv_apply, eta_in_interval] at h
      exact h
    · intro ω ω' h
      simp only [pair_height_add, Prod.mk.injEq] at h ⊢
      exact ⟨funext fun _ => h.1, funext fun _ => h.2⟩

theorem global_from_local_counting {σ : Type} [Fintype σ] [DecidableEq σ] {ω : prime_weight_structure} {S : ℝ} {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} (hst : bounded_coefficient_condition_additive_combinatorics_sieve ω S n a) {V : σ → saturation_set → ℤ} (hV : ∀ α, Loc (V α))
    (hE : ∀ P ∈ ω.S, ∃ E : σ → saturation_set → ZMod ((P : ℕ) ^ n), valid_modular_assignment (delta_i S) E V) : chain_and_tails_property ω S n a V :=
  ⟨hV, hst.2.1, fun P hP => ⟨(hst.1 P hP).1, (hst.1 P hP).2, hst.2.2 P hP, hE P hP⟩⟩

theorem bounded_log_product_bound {ω : prime_weight_structure} {S r : ℝ} (hS : 1 ≤ S) (hrS : r ≤ S)
    (nonvanishing_log_representation : ∀ P ∈ ω.S, Real.log P ≤ S) {γ : Nat.Primes → ℝ → ℝ≥0}
    (hγ : ∀ P ∈ ω.S, Measurable (γ P) ∧ ∀ μ, (γ P μ : ℝ) ≤ r) :
    bounded_coefficient_condition_additive_combinatorics_sieve ω S 1 fun P (_ : Unit) => zero_or_gamma_selector (γ P) := by
  refine ⟨fun P hP => ⟨fun _ => ?_, fun _ m μ => ?_⟩, by simpa using hS, fun P hP => by simpa using nonvanishing_log_representation P hP⟩
  · have hr : 0 ≤ r := le_trans (γ P 0).2 ((hγ P hP).2 0)
    exact bounded_measurable_integrable_additive_combinatorics_sieve (hγ P hP).1 ⟨r.toNNReal, fun μ => by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hr]; exact (hγ P hP).2 μ⟩
  · by_cases hm : m = 0
    · simp only [zero_or_gamma_selector, hm, if_true]
      exact ((hγ P hP).2 μ).trans hrS
    · simp only [zero_or_gamma_selector, hm, if_false, Pi.zero_apply, NNReal.coe_zero]
      linarith [(hγ P hP).2 0, (γ P 0).2]

end mod_p_independence_counting

end additive_combinatorics_sieve
