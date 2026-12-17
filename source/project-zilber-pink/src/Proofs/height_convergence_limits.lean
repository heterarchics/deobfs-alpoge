import Proofs.log_height_diophantine_bounds
import Proofs.ratio_growth_bound
import Proofs.preimage_height_convergence

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.Z.spectral_gap_data
open Matrix MvPolynomial Filter Topology almost_complex_lattice_automorphic.H
open matrix_quadratic_form_bounds.F (algebraic_closure_Q_in_C proportional_entries_from)
open theta_series_lie_algebra (limit_point_condition)
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation (minimal_height_height_bounds_and_theta_series_approximation normalized_log_discriminant_height_bounds_and_theta_series_approximation)
open Module (finrank)

theorem rho_definability_implies_components : secondary_main_theorem_zariski_closure_and_analytic_foundations := fun lim h0 dq l_fixes_vector_c analytic_function_constant_on_lifts plus tag_of div_p_in_V S D => by
  classical
  generalize S.C D = C
  refine by_contra fun h => ?_
  have h' : ∀ m : ℕ, ∃ (y : vec_2 D.n ℝ) (k : vector_field_and_frame_conditions) (_ : NumberField k) (R : ℝ), C.monotone_predicate_le k y ∧ p_condition C k y R ∧
      ¬ C.bounded_growth_embeddings k y ((finrank ℚ k + 2) ^ m * (R + 1)) :=
    fun m => by_contra fun n => h ⟨m, fun y k product_sum_eval R a b => by_contra fun c => n ⟨y, k, product_sum_eval, R, a, b, c⟩⟩
  choose y k product_sum_eval R hi hr hh using h'
  have pair_relation_def : ∀ m, 0 ≤ R m := fun m => by simpa using hr m ∅ (by simp)
  have ne : ∀ᶠ m in (hyperfilter ℕ : Filter ℕ), ∃ c, C.θ 3 (y m) c ≠ 0 := .of_forall fun m =>
    Function.ne_iff.1 ((C.base 3 three_pos dvd_rfl).1.model.ne _ (hi m).1)
  obtain ⟨c₁, n⟩ := Ultrafilter.eventually_exists_iff.1 ne
  obtain ⟨ξ, l⟩ := (lim _ algebraic_closure_Q_in_C (hyperfilter ℕ) (fun m => proportional_entries_from (C.θ 3) c₁ (y m)) algebraic_closure_is_countable).1
  obtain ⟨p, hp, p1, rfl⟩ := exists_preimage_with_prescribed_value_height_bounds_and_convergence_limits C dq (fun m => (hi m).1) n l
  obtain ⟨M, a, s, 𝒜, c₀, I, mem_A_zero_iff, lv, p0, bas, nonvanishing_series_implies_property⟩ := plus D C p hp c₁ p1
  obtain ⟨x, choice_q_H_pi_bound, hx⟩ := lift C lim tag_of n hp p1 l mem_A_zero_iff lv p0
  obtain ⟨c, hc⟩ := div_p_in_V D C M _ 𝒜 lv
  have e1 : ∀ᶠ m in (hyperfilter ℕ : Filter ℕ), ∃ k' : {k' : vector_field_and_frame_conditions // NumberField k'}, (∀ j, inv_sq C M 𝒜 c₀ (x m) j ∈ k'.1) ∧
      @normalized_log_discriminant_height_bounds_and_theta_series_approximation k'.1 k'.2 + finrank ℚ k'.1 ≤ (finrank ℚ (k m) + 2) ^ c * (R m + 1) := hx.mono fun m b =>
    let ⟨k', term_tdqzcp, u⟩ := hc (y m) (k m) (R m) (hi m) (hr m) (x m) b.1 b.2.2 c₀
    ⟨⟨k', term_tdqzcp⟩, u⟩
  obtain ⟨k', hk⟩ := e1.choice
  have e2 : ∀ᶠ m in (hyperfilter ℕ : Filter ℕ), 1 ≤ minimal_height_height_bounds_and_theta_series_approximation (proportional_entries_from (C.θ 3) c₁ (y m)) ∧
      (@normalized_log_discriminant_height_bounds_and_theta_series_approximation (k' m).1 (k' m).2 + finrank ℚ (k' m).1) / minimal_height_height_bounds_and_theta_series_approximation (proportional_entries_from (C.θ 3) c₁ (y m)) ≤ (1 / 2) ^ (m - (c + 1)) := by
    filter_upwards [hk, n, Nat.hyperfilter_le_atTop (eventually_ge_atTop (c + 1))] with m bound_iterated k_leq_R_bound card_le_two_pow_T
    have := pair_relation_def m
    exact rational_num_bound (pair_relation_def m) (not_le.1 fun b => hh m (nonzero_element_existence h0 l_fixes_vector_c (hi m) k_leq_R_bound (by positivity) b)) card_le_two_pow_T bound_iterated.2
  have pos : ∀ m, 0 < max 1 (minimal_height_height_bounds_and_theta_series_approximation (proportional_entries_from (C.θ 3) c₁ (y m))) := fun m => lt_max_of_lt_left one_pos
  let T : theta_series_lie_algebra.height_bounds_and_theta_series_approximation.number_field_growth_data := ⟨hyperfilter ℕ, fun m => (k' m).1, fun m => (k' m).2, fun m => max 1 (minimal_height_height_bounds_and_theta_series_approximation (proportional_entries_from (C.θ 3) c₁ (y m))), pos,
    squeeze_zero' (.of_forall fun m => div_nonneg (add_nonneg (@log_height_nonneg_height_bounds_and_convergence_limits _ (k' m).2) (Nat.cast_nonneg _)) (pos m).le)
      (e2.mono fun m b => by rw [max_eq_right b.1]; exact b.2)
      (((tendsto_pow_atTop_nhds_zero_of_lt_one one_half_pos.le one_half_lt_one).comp (tendsto_sub_atTop_nat (c + 1))).mono_left
        Nat.hyperfilter_le_atTop)⟩
  obtain ⟨w, hw⟩ : ∃ w : _ → ∀ m, (k' m).1, ∀ᶠ m in (hyperfilter ℕ : Filter ℕ), inv_sq C M 𝒜 c₀ (x m) = fun j => (w j m : ℂ) :=
    ⟨fun j m => if b : inv_sq C M 𝒜 c₀ (x m) j ∈ (k' m).1 then ⟨_, b⟩ else 0, hk.mono fun m b => funext fun j => by
      simp only [dif_pos (b.1 j)]⟩
  have g_inverse_lipschitz : ∀ᶠ m in (hyperfilter ℕ : Filter ℕ), (fun i => (w (.inr (0, c₁, i)) m : ℂ)) = proportional_entries_from (C.θ 3) c₁ (y m) := by
    filter_upwards [hw, hx] with m bound_iterated k_leq_R_bound
    exact funext fun i => (congrFun bound_iterated _).symm.trans ((entropy_sqrt_bound C mem_A_zero_iff c₀ (x m) i).trans (congrFun k_leq_R_bound.2.1 i))
  have key := analytic_function_constant_on_lifts T s _ _ w _ _ _ (fun b => ⟨_, 1, rfl, ?_⟩) (convergence_eventually_eq choice_q_H_pi_bound hw) bas ⟨c₁, (entropy_sqrt_bound C mem_A_zero_iff c₀ p c₁).trans (div_self p1)⟩ nonvanishing_series_implies_property
    (1 / 2) one_half_pos
  · obtain ⟨m, bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ := (Eventually.and (f := (hyperfilter ℕ : Filter ℕ)) key (g_inverse_lipschitz.and e2)).exists
    replace bound_iterated : minimal_height_height_bounds_and_theta_series_approximation (fun i => (w (.inr (0, c₁, i)) m : ℂ)) ≤ 1 / 2 * max 1 (minimal_height_height_bounds_and_theta_series_approximation (proportional_entries_from (C.θ 3) c₁ (y m))) := bound_iterated
    rw [k_leq_R_bound, max_eq_right card_le_two_pow_T.1] at bound_iterated
    linarith [card_le_two_pow_T.1]
  refine (g_inverse_lipschitz.and n).mono fun m u => (div_le_one (pos m)).2 (le_max_of_le_right ?_)
  haveI := (k' m).2
  rw [← u.1]
  exact weight_entry_bound h0 (w := fun i => w (.inr (0, c₁, i)) m) (Subtype.ext ((congrFun u.1 c₁).trans (div_self u.2))) (I b)

end almost_complex_lattice_automorphic.Z.spectral_gap_data
