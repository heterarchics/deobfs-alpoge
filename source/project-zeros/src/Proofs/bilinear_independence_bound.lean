module

public import Proofs.modular_gauss_sum_operations
public import Proofs.index_reconstruction_distance
public import Proofs.crt_independence_lift
public import Proofs.operator_norm_and_concentration
public import Proofs.repr_coefficient_house_bound
public import Proofs.uniform_random_var_equiv

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace modular_reduction_counting_independence

theorem card_ratio_bound_modular_reduction_counting_independence (E : main_structure_spectral_character_approximation L) (hc : 1 ≤ E.nat_matrix_to_real) (hZT : E.Z ≤ E.sc.T) :
    (Fintype.card E.w.D : ℝ) / (E.Υ : ℝ) ≤ E.sc.τ / 8 := by
  have hT : (100 : ℝ) ≤ E.sc.T := E.sc.sc_T_lower_bound
  have term_dkpmwk : E.g.β⁻¹ ≤ E.sc.τ := E.beta_T_bounds.1.1.2
  have h_bound_122 : E.sc.T ^ E.nat_matrix_to_real ≤ E.g.β := E.beta_T_bounds.1.2.2.2.1
  have term_rcuemq : (E.g.β * E.sc.T) ^ E.nat_matrix_to_real ≤ E.sc.lo := E.beta_T_bounds.1.2.2.2.2.1
  have one_le_exp_beta : 1 ≤ E.g.β := le_trans (one_le_pow₀ (by linarith)) h_bound_122
  have beta_in_t : E.g.β * E.sc.T ≤ E.sc.lo :=
    le_trans (le_self_pow₀ (by nlinarith) (by omega)) term_rcuemq
  have lo_sq_bound : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by
    have := E.sc_lo_sq_bound
    unfold main_structure_spectral_character_approximation.Υ
    push_cast
    exact this
  have one_point_weighted_sum_probabilistic_independence_bounds : (100 : ℝ) ≤ E.Z := E.lower_bound_z
  have hd : (Fintype.card E.w.D : ℝ) ≤ E.Z := by
    have h1 : Fintype.card E.w.D < 5 ^ Fintype.card E.w.D := Nat.lt_pow_self (by norm_num)
    have h2 : (5 : ℝ) ^ Fintype.card E.w.D ≤ ((E.p.1.P : ℕ) : ℝ) ^ Fintype.card E.w.D :=
      pow_le_pow_left₀ (by norm_num) (by exact_mod_cast E.lower_bound_on_M) _
    have h3 : (Fintype.card E.w.D : ℝ) < 5 ^ Fintype.card E.w.D := by exact_mod_cast h1
    linarith [E.pow_le]
  have beta_ne_zero : 0 < E.g.β := by linarith
  have g_nonzero_tau : 0 ≤ E.sc.τ := le_trans (inv_pos.2 beta_ne_zero).le term_dkpmwk
  have hlo : 0 < E.sc.lo := by nlinarith
  have h_upsilon_pos : (0 : ℝ) < (E.Υ : ℝ) := lt_of_lt_of_le (by positivity) lo_sq_bound
  have h1 : E.g.β⁻¹ * (E.g.β * E.sc.T) ^ 2 ≤ E.sc.τ * (E.Υ : ℝ) :=
    mul_le_mul term_dkpmwk (le_trans (pow_le_pow_left₀ (by positivity) beta_in_t 2) lo_sq_bound) (by positivity) g_nonzero_tau
  have h2 : E.g.β⁻¹ * (E.g.β * E.sc.T) ^ 2 = (E.g.β⁻¹ * E.g.β) * E.g.β * E.sc.T ^ 2 := by ring
  rw [inv_mul_cancel₀ beta_ne_zero.ne', one_mul] at h2
  have h3 : E.sc.T ^ 2 ≤ E.g.β * E.sc.T ^ 2 := le_mul_of_one_le_left (by positivity) one_le_exp_beta
  rw [div_le_div_iff₀ h_upsilon_pos (by norm_num)]
  nlinarith

theorem bilinear_form_identity_modular_reduction_counting_independence (E : main_structure_spectral_character_approximation L) {q q' : ℕ} (X : product_finite_type → vec_mod_q E.w.D q) (Y : product_finite_type → vec_mod_q E.w.D q') :
    modular_subtraction X Y = E.w.elementary_row_map 1 X ((fun y => -lift_vec_to_O (E.w.basis_poly_term 1) y) ∘ Y) := by
  funext o j
  show X o j - (((Y o j).val : ℕ) : ZMod q) =
    X o j + (((E.w.basis_poly_term 1).repr (-lift_vec_to_O (E.w.basis_poly_term 1) (Y o)) j : ℤ) : ZMod q)
  rw [map_neg, Finsupp.neg_apply, E.w.repr_coefficient_eq_val 1]
  push_cast
  ring

theorem dual_neg_bound (E : main_structure_spectral_character_approximation L) {q : ℕ} [NeZero q] (y : vec_mod_q E.w.D q) :
    basis_repr_max_nat_abs (E.w.basis_poly_term 1) (-lift_vec_to_O (E.w.basis_poly_term 1) y) ≤ q := by
  unfold basis_repr_max_nat_abs
  refine Finset.sup_le fun j _ => ?_
  rw [map_neg, Finsupp.neg_apply, E.w.repr_coefficient_eq_val 1, Int.natAbs_neg, Int.natAbs_natCast]
  exact (ZMod.val_lt _).le

theorem pairwise_independence_component {ι D : Type} [Fintype ι] [DecidableEq ι] [Fintype D] [DecidableEq D] {q q' : ι → ℕ}
    [∀ i, NeZero (q i)] [∀ i, NeZero (q' i)] {X : ∀ i, product_finite_type → vec_mod_q D (q i)} {Y : ∀ i, product_finite_type → vec_mod_q D (q' i)}
    (h : uniform_random_variable (fun ω => ((fun i => X i ω), (fun i => Y i ω)))) (i : ι) : uniform_random_variable (shifted_pair (X i) (Y i)) := by
  obtain ⟨hX, hY, hXY⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 (show uniform_random_variable (shifted_pair (fun ω i => X i ω) (fun ω i => Y i ω)) from h)
  exact indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨(indep_pi_iff.1 hX).1 i, (indep_pi_iff.1 hY).1 i,
    hXY.mono (fun ω ω' e => congrFun e i) (fun ω ω' e => congrFun e i)⟩

theorem pairwise_independence_bilinear {ι D : Type} [Fintype ι] [DecidableEq ι] [Fintype D] [DecidableEq D] {q q' : ι → ℕ}
    [∀ i, NeZero (q i)] [∀ i, NeZero (q' i)] {X : ∀ i, product_finite_type → vec_mod_q D (q i)} {Y : ∀ i, product_finite_type → vec_mod_q D (q' i)}
    (h : uniform_random_variable (fun ω => ((fun i => X i ω), (fun i => Y i ω)))) :
    uniform_random_variable (shifted_pair (fun ω i => modular_subtraction (X i) (Y i) ω) (fun ω i => Y i ω)) := by
  have h' := uniform_random_variable.add_shift (show uniform_random_variable (shifted_pair (fun ω i => X i ω) (fun ω i => Y i ω)) from h)
    (fun y i j => -(((y i j).val : ℕ) : ZMod (q i)))
  have e : (fun ω i => modular_subtraction (X i) (Y i) ω) =
      fun ω => (fun i => X i ω) + (fun y i j => -(((y i j).val : ℕ) : ZMod (q i))) (fun i => Y i ω) := by
    funext ω i j
    simp only [modular_subtraction, Pi.add_apply, sub_eq_add_neg]
  rw [e]
  exact h'

end modular_reduction_counting_independence

end spectral_character_approximation.main_structure_spectral_character_approximation

end
