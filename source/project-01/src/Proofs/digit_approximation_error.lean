import Proofs.tower_equidistribution_conjectures
import Proofs.cell_measure_stabilizer
import Proofs.algebra_extension_graded
import Proofs.idempotent_support_lattice
import Proofs.indicator_matrix_submodule

open Filter MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework_2.power_of_two_bounds_2
open entropy_decomposition_determinant entropy_decomposition_determinant.finite_strict_complete_distance entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_2 entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup

variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ}
  {Ω : finite_strict_complete_distance.{0} (peirce_condition p)} {κ : ℝ}

private theorem cell_monotone_in_set (X : main_structure_unitary_approximation_setup p Ω j κ) {E F : Set (growth_parameters B)} (hE : MeasurableSet E)
    (hF : MeasurableSet F) (h : E ⊆ F) : X.C.cell E ≤ X.C.cell F :=
  X.C.cell_monotone_ae hE hF h.eventuallyLE

private theorem conditional_cell_monotone (X : main_structure_unitary_approximation_setup p Ω j κ) (P : sieve_parameter_conditions) {E F : Set (growth_parameters B)} (hE : MeasurableSet E)
    (hF : MeasurableSet F) (h : E ∩ P.good_ring ⊆ F) : X.sqrt_eight_lambda_eta P (X.C.cell E) ≤ X.sqrt_eight_lambda_eta P (X.C.cell F) := by
  have hM : MeasurableSet (P.lower_bound_set : Set (growth_parameters B)) := P.measurableSet_P_band_measure_sets_2
  have hK := hM.diff P.measurableSet_P_band_measure_sets_5
  rw [algebra_extension_graded.map_le_iff_le_sup, main_structure_unitary_approximation_setup.M, main_structure_unitary_approximation_setup.kernel_sub, ← X.C.cell_inter_inf _ _ hE hM,
    ← X.C.cell_inter_inf _ _ hF hM, ← X.C.cell_additive _ _ (hF.inter hM) hK]
  refine cell_monotone_in_set X (hE.inter hM) ((hF.inter hM).union hK) fun ω hω => ?_
  by_cases hR : ω ∈ P.good_ring
  exacts [Or.inl ⟨h ⟨hω.1, hR⟩, hω.2⟩, Or.inr ⟨hω.2, hR⟩]

omit [Fintype B] [DecidableEq B] [Fact p.Prime] in
private theorem digit_pattern_measurable [Finite B] (P : sieve_parameter_conditions) (D : ℕ) (H : Set (B → ℕ)) :
    MeasurableSet {ω : growth_parameters B | ∃ h ∈ H, ∀ β, main_structure_unitary_approximation_setup.eval_zero_implies_coefficient_zero (p := p) P D ω β = h β} := by
  have m : Measurable (main_structure_unitary_approximation_setup.eval_zero_implies_coefficient_zero (p := p) P D : growth_parameters B → B → ℤ) :=
    Measurable.of_eval fun β => (((measurable_pi_apply β).fst).mul_const _).floor.const_sub _
  exact m (MeasurableSet.of_discrete (s := {k | ∃ h ∈ H, ∀ β, k β = (h β : ℤ)}))

omit [Fintype B] [DecidableEq B] [Fact p.Prime] in
private theorem digit_function_exists (P : sieve_parameter_conditions) (D : ℕ) {ω : growth_parameters B} (hω : ω ∈ P.good_ring) :
    ∃ h : B → ℕ, ∀ β, main_structure_unitary_approximation_setup.eval_zero_implies_coefficient_zero (p := p) P D ω β = h β := by
  have hq : (0 : ℝ) ≤ (p : ℝ) ^ D := by positivity
  refine ⟨fun β => (main_structure_unitary_approximation_setup.eval_zero_implies_coefficient_zero (p := p) P D ω β).toNat, fun β => ?_⟩
  have ratio_le_sum_cross := hω.1 β
  have hx := hω.2 β
  simp only [second_projection_is_family] at ratio_le_sum_cross
  have : ⌊(ω β).1 * (p : ℝ) ^ D⌋ ≤ ⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ :=
    Int.floor_mono (mul_le_mul_of_nonneg_right (by linarith [ratio_le_sum_cross.2, hx.1]) hq)
  simp only [main_structure_unitary_approximation_setup.eval_zero_implies_coefficient_zero]
  omega

omit [Fintype B] [DecidableEq B] [Fact p.Prime] in
private theorem digit_rounding_error_bound (P : sieve_parameter_conditions) (D : ℕ) {ω : growth_parameters B} {β : B} {h : ℕ}
    (e : main_structure_unitary_approximation_setup.eval_zero_implies_coefficient_zero (p := p) P D ω β = h) : |P.y ω β * (p : ℝ) ^ D - h| < 1 := by
  have e' : ((⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ : ℝ) - ⌊(ω β).1 * (p : ℝ) ^ D⌋) = h := by
    simpa only [main_structure_unitary_approximation_setup.eval_zero_implies_coefficient_zero, Int.cast_sub, Int.cast_natCast] using congrArg ((↑) : ℤ → ℝ) e
  rw [← e', sieve_parameter_conditions.y, sub_mul, abs_lt]
  constructor <;> linarith [Int.floor_le ((P.A + P.Δ) * (p : ℝ) ^ D),
    Int.lt_floor_add_one ((P.A + P.Δ) * (p : ℝ) ^ D), Int.floor_le ((ω β).1 * (p : ℝ) ^ D),
    Int.lt_floor_add_one ((ω β).1 * (p : ℝ) ^ D)]

omit [Fintype B] [DecidableEq B] in
private theorem digit_lower_bound_estimate (D : ℕ) {d : B → ℕ} {β : B} {h c : ℕ}
    (l : h * p ^ j β ≤ d β + c * p ^ j β) :
    (h : ℝ) ≤ module_map_teichmuller.unitary_approximation_setup.height_data_distance p j D d β * (p : ℝ) ^ D + c := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have e : (module_map_teichmuller.unitary_approximation_setup.height_data_distance p j D d β * (p : ℝ) ^ D + c) * (p : ℝ) ^ j β =
      d β + c * (p : ℝ) ^ j β := by
    rw [module_map_teichmuller.unitary_approximation_setup.height_data_distance, pow_add]
    field_simp
  refine le_of_mul_le_mul_right ?_ (pow_pos hp (j β))
  rw [e]
  exact_mod_cast l

omit [Fintype B] [DecidableEq B] in
private theorem digit_approximation_error_at_most_two (P : sieve_parameter_conditions) {D s : ℕ} (hs : s ≤ p ^ D) {ω : growth_parameters B} {β : B} {h : ℕ}
    {d : B → ℕ} (e : main_structure_unitary_approximation_setup.eval_zero_implies_coefficient_zero (p := p) P D ω β = h)
    (l : h * p ^ j β ≤ d β + s ∧ d β ≤ h * p ^ j β + s) :
    |P.y ω β - module_map_teichmuller.unitary_approximation_setup.height_data_distance p j D d β| ≤ 2 := by
  have hp : (1 : ℝ) ≤ p := Nat.one_le_cast.2 (Fact.out : p.Prime).pos
  have hq : (1 : ℝ) ≤ (p : ℝ) ^ D := one_le_pow₀ hp
  have hj : (0 : ℝ) < (p : ℝ) ^ j β := by positivity
  have hs' : (s : ℝ) ≤ (p : ℝ) ^ D := by exact_mod_cast hs
  have low : (h : ℝ) ≤ module_map_teichmuller.unitary_approximation_setup.height_data_distance p j D d β * (p : ℝ) ^ D + s :=
    digit_lower_bound_estimate D (l.1.trans (Nat.add_le_add_left
      (Nat.le_mul_of_pos_right _ (pow_pos (Fact.out : p.Prime).pos _)) _))
  have high : module_map_teichmuller.unitary_approximation_setup.height_data_distance p j D d β * (p : ℝ) ^ D ≤ h + (p : ℝ) ^ D := by
    have e : module_map_teichmuller.unitary_approximation_setup.height_data_distance p j D d β * (p : ℝ) ^ D * (p : ℝ) ^ j β = d β := by
      rw [module_map_teichmuller.unitary_approximation_setup.height_data_distance, pow_add]
      field_simp
    refine le_of_mul_le_mul_right ?_ hj
    rw [e]
    have : d β ≤ (h + p ^ D) * p ^ j β :=
      l.2.trans (add_mul h _ _ ▸ Nat.add_le_add_left
        (hs.trans (Nat.le_mul_of_pos_right _ (pow_pos (Fact.out : p.Prime).pos _))) _)
    exact_mod_cast this
  have := abs_lt.1 (digit_rounding_error_bound P D e)
  rw [abs_le]
  constructor <;> refine le_of_mul_le_mul_right ?_ (zero_lt_one.trans_le hq) <;>
    nlinarith [this.1, this.2]

namespace approximate_lifting_structure
variable {M : finite_strict_complete_distance.{0} (peirce_condition p)} {c s : ℕ} {w : algebraic_cocycle_data M j c} {η : ℝ} (g : approximate_lifting_structure w s η)

omit [Fintype B] in
private theorem g_lift_monotone : Monotone g.lift := fun S S' h => by
  rw [← inf_eq_left, ← g.lift_inf, inf_eq_left.2 h]

omit [Fintype B] in
private theorem g_lift_bottom_is_bottom : g.lift ⊥ = ⊥ :=
  valued_complete_lattice.val_nonpos_eq_bot (L := g.N.Sub Unit) (((g.length ⊥).2).trans_eq (by rw [val_bot_eq_zero_matroid_filtration_valuation, mul_zero]))
end approximate_lifting_structure

private theorem conditional_cell_bounded_by_one (X : main_structure_unitary_approximation_setup p Ω j κ) (P : sieve_parameter_conditions) (S : Ω.Sub Unit) : r_log_bound (X.sqrt_eight_lambda_eta P S) ≤ 1 := by
  have top : r_log_bound (⊤ : Ω.Sub Unit) = 1 := by
    rw [← X.C.cell_univ_eq_top, ← val_unfold, X.C.cell_measure_eq _ .univ, X.law, probReal_univ]
  have h₁ : r_log_bound (S ⊓ X.M P) ≤ r_log_bound (⊤ : Ω.Sub Unit) := val_strictMono_2.monotone le_top
  have h₂ : 0 ≤ r_log_bound (S ⊓ X.kernel_sub P) := ENNReal.toReal_nonneg
  rw [algebra_extension_graded.measure_of_step_eq_measure_inf_diff]
  linarith

private theorem weight_function_as_sum (T : Finset B) (ω : growth_parameters B) : linear_map_preserves_reduction (chi_extended T) 0 ω = ∑ β ∈ T, (ω β).1 := by
  simp [linear_map_preserves_reduction, chi_extended, apply_ite ((↑) : ℝ≥0 → ℝ), ite_mul]

section Module
variable {X : main_structure_unitary_approximation_setup p Ω j κ} {P : sieve_parameter_conditions} {D c s : ℕ} {η : ℝ} {w : algebraic_cocycle_data (X.sq_matrix P) j (c + 1)}
  (g : approximate_lifting_structure w s η)
  (hw : ∀ H : Set (B → ℕ),
    w.G.sub_2 H = X.sqrt_eight_lambda_eta P (X.C.cell {ω | ∃ h ∈ H, ∀ β, main_structure_unitary_approximation_setup.eval_zero_implies_coefficient_zero (p := p) P D ω β = h β}))

omit [Fintype B] [DecidableEq B] [Fact p.Prime] in
private theorem measurable_set_approximation_ball [Finite B] (d : B → ℕ) :
    MeasurableSet (P.good_ring ∩ {ω : growth_parameters B | ∀ β, |P.y ω β - module_map_teichmuller.unitary_approximation_setup.height_data_distance p j D d β| ≤ 2}) := by
  have := Fintype.ofFinite B
  refine P.measurableSet_P_band_measure_sets_5.inter ?_
  rw [Set.ofPred_forall]
  exact .iInter fun β =>
    measurableSet_le (((measurable_pi_apply β).comp P.measurable_P_y).sub_const _).abs
      measurable_const

include hw

private theorem entropy_lower_bound_by_cell {H : Set (B → ℕ)} {F : Set (growth_parameters B)} (hF : MeasurableSet F)
    (h : {ω | ∃ h ∈ H, ∀ β, main_structure_unitary_approximation_setup.eval_zero_implies_coefficient_zero (p := p) P D ω β = h β} ∩ P.good_ring ⊆ F) :
    w.G.sub_2 H ≤ X.sqrt_eight_lambda_eta P (X.C.cell F) :=
  (hw H).trans_le (conditional_cell_monotone X P (digit_pattern_measurable P D H) hF h)

private theorem singleton_measure_bound (hs : s ≤ p ^ D) (d : B → ℕ) :
    g.a.G.sub_2 {d} ≤
      g.lift (X.sqrt_eight_lambda_eta P (X.C.cell
        (P.good_ring ∩ {ω | ∀ β, |P.y ω β - module_map_teichmuller.unitary_approximation_setup.height_data_distance p j D d β| ≤ 2}))) := by
  refine (g.le_lift d).trans (g.g_lift_monotone (entropy_lower_bound_by_cell hw (measurable_set_approximation_ball d) ?_))
  rintro ω ⟨⟨h, hh, e⟩, hω⟩
  exact ⟨hω, fun β => digit_approximation_error_at_most_two P hs (e β) (hh β)⟩

private theorem cell_measure_bound (hs : s ≤ p ^ D) (E : Set (growth_parameters B)) (hE : MeasurableSet E) :
    g.lift (X.sqrt_eight_lambda_eta P (X.C.cell E)) ≤
      g.a.G.sub_2 {d | ∃ ω ∈ E ∩ P.good_ring, ∀ β, |P.y ω β - module_map_teichmuller.unitary_approximation_setup.height_data_distance p j D d β| ≤ 2} := by
  have cover : X.sqrt_eight_lambda_eta P (X.C.cell E) ≤
      w.G.sub_2 {h | ∃ ω ∈ E ∩ P.good_ring, ∀ β, main_structure_unitary_approximation_setup.eval_zero_implies_coefficient_zero (p := p) P D ω β = h β} := by
    rw [hw]
    refine conditional_cell_monotone X P hE (digit_pattern_measurable P D _) fun ω hω => ?_
    obtain ⟨h, e⟩ := digit_function_exists (p := p) P D hω.2
    exact ⟨h, ⟨ω, hω, e⟩, e⟩
  refine (g.g_lift_monotone cover).trans ((g.lift_le _).trans (g.a.G.fixed_points_monotone ?_))
  rintro d ⟨h, ⟨ω, hω, e⟩, hd⟩ -
  exact ⟨ω, hω, fun β => digit_approximation_error_at_most_two P hs (e β) (hd β)⟩

private theorem approximation_error_bound_power_of_two_bounds (hs : s ≤ p ^ D) (d : B → ℕ) (hd : g.a.G.π d ≠ 0) (β : B) :
    module_map_teichmuller.unitary_approximation_setup.height_data_distance p j D d β ≤ P.R + P.Δ + 2 := by
  by_contra! hβ
  have empty : P.good_ring ∩ {ω : growth_parameters B | ∀ β, |P.y ω β - module_map_teichmuller.unitary_approximation_setup.height_data_distance p j D d β| ≤ 2} = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun ω ⟨hω, of_target⟩ => ?_
    have h₁ := (abs_le.1 (of_target β)).1
    have h₂ := (hω.1 β).1
    simp only [sieve_parameter_conditions.y, second_projection_is_family] at h₁ h₂
    linarith [(hω.2 β).2]
  have := singleton_measure_bound g hw hs d
  rw [empty, X.C.cell_empty_eq_bot, main_structure_unitary_approximation_setup.sqrt_eight_lambda_eta, map_preserves_bot_matroid_filtration_valuation, approximate_lifting_structure.g_lift_bottom_is_bottom, le_bot_iff, lie_algebra_compatibility.sub_2,
    lie_algebra_compatibility.indicator_singleton_x, submodule_rank_support.sub_map_top_iff_eq_zero] at this
  exact hd this

private theorem measure_lift_inequality (u : transfer_cocycle_data X D c) (hs : s + 1 ≤ p ^ D) (hc : c ≤ p ^ D)
    (hU : ∀ ξ S, S ≤ X.M P → (X.sqrt_eight_lambda_eta P S).map_algEndo (w.U ξ).1 = X.sqrt_eight_lambda_eta P (S.map_algEndo (u.U ξ).1))
    (z : B → ℤ) (T : Finset B) (d : B → ℕ) (a : ℝ)
    (ha : a ≤ ∑ β ∈ T, (P.A + P.Δ - 3 - module_map_teichmuller.unitary_approximation_setup.height_data_distance p j D d β)) :
    (g.a.G.sub_2 {d}).map_algEndo (option_elim_selector g.a.T (module_map_teichmuller.graded_ideal_witt_constructions.int_to_witt_vector p (peirce_condition p) z)) ≤
      g.lift (X.sqrt_eight_lambda_eta P (X.Y z (chi_extended T) 0 a)) := by
  have hq : (0 : ℝ) < (p : ℝ) ^ D := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) D
  have hs' : (s : ℝ) + 1 ≤ (p : ℝ) ^ D := by exact_mod_cast hs
  have hc' : (c : ℝ) ≤ (p : ℝ) ^ D := by exact_mod_cast hc
  rcases T.eq_empty_or_nonempty with rfl | hT
  · have : X.Y z (chi_extended ∅) 0 a = ⊤ := by
      rw [X.fix z _ _ a fun β => by simp [chi_extended], X.transition_matrix_zero_u, ← X.C.cell_univ_eq_top]
      exact congrArg _ (Set.eq_univ_of_forall fun ω => by simpa [weight_function_as_sum] using ha)
    rw [this, main_structure_unitary_approximation_setup.sqrt_eight_lambda_eta, map_preserves_top_matroid_filtration_valuation, g.lift_top]
    exact le_top
  have hM : MeasurableSet (P.lower_bound_set : Set (growth_parameters B)) := P.measurableSet_P_band_measure_sets_2
  have hL : MeasurableSet {ω : growth_parameters B | a + c / (p : ℝ) ^ D ≤ linear_map_preserves_reduction (chi_extended T) 0 ω} :=
    measurableSet_le measurable_const (measurable_pair_of_nnreal_functions _ _)
  have cover : w.G.sub_2 {h | ∀ β, h β * p ^ j β ≤ d β + s} ≤
      X.sqrt_eight_lambda_eta P (X.M P ⊓ X.Y 0 (chi_extended T) 0 (a + c / (p : ℝ) ^ D)) := by
    have cut : X.M P ⊓ X.Y 0 (chi_extended T) 0 (a + c / (p : ℝ) ^ D) =
        X.C.cell (P.lower_bound_set ∩ {ω | a + c / (p : ℝ) ^ D ≤ linear_map_preserves_reduction (chi_extended T) 0 ω}) := by
      rw [X.transition_matrix_zero_u]
      exact (X.C.cell_inter_inf _ _ hM hL).symm
    rw [cut]
    refine entropy_lower_bound_by_cell hw (hM.inter hL) ?_
    rintro ω ⟨⟨h, hh, e⟩, hω⟩
    refine ⟨fun β => ⟨(hω.1 β).1, (hω.2 β).1⟩, ?_⟩
    have hz : ∀ β, P.A + P.Δ - 3 - module_map_teichmuller.unitary_approximation_setup.height_data_distance p j D d β + 1 ≤ (ω β).1 := fun β => by
      have h₁ := (abs_lt.1 (digit_rounding_error_bound P D (e β))).2
      have h₂ : (h β : ℝ) ≤ module_map_teichmuller.unitary_approximation_setup.height_data_distance p j D d β * (p : ℝ) ^ D + s :=
        digit_lower_bound_estimate D ((hh β).trans (Nat.add_le_add_left
          (Nat.le_mul_of_pos_right _ (pow_pos (Fact.out : p.Prime).pos _)) _))
      have h₃ : P.y ω β ≤ module_map_teichmuller.unitary_approximation_setup.height_data_distance p j D d β + 1 :=
        le_of_mul_le_mul_right (by nlinarith) hq
      simp only [sieve_parameter_conditions.y] at h₃
      linarith
    have sum := Finset.sum_le_sum fun β (_ : β ∈ T) => hz β
    have card : (1 : ℝ) ≤ T.card := Nat.one_le_cast.2 hT.card_pos
    have small : (c : ℝ) / (p : ℝ) ^ D ≤ 1 := (div_le_one hq).2 hc'
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at sum
    rw [Set.mem_ofPred_eq, weight_function_as_sum]
    linarith
  refine (g.move _ d).trans (g.g_lift_monotone ((submodule_rank_support.sub_map_le_of_le _ cover).trans ?_))
  rw [hU _ _ inf_le_left]
  refine (quotient_subspace_map _ Unit).mono
    ((submodule_rank_support.sub_map_le_of_le _ inf_le_right).trans ((u.pt z T _).trans_eq ?_))
  rw [add_sub_cancel_right]
end Module

theorem main_implication_chain_holds_power_of_two_bounds : main_implication_chain_power_of_two_bounds := by
  intro shift_join trace p _ B _ _ j Ω κ X P c η hη
  obtain ⟨s, hs⟩ := shift_join p B j (c + 1) η hη
  filter_upwards [eventually_ge_atTop (s + c + 1)] with D hD u
  have pow : D ≤ p ^ D := (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le
  have hs1 : s + 1 ≤ p ^ D := by omega
  have hs0 : s ≤ p ^ D := by omega
  have hc : c ≤ p ^ D := by omega
  obtain ⟨w, hw, hU⟩ := exists_sup_shift u P
  obtain ⟨g⟩ := hs _ w
  have adjusted_value := trace p B j Ω κ X P D w.G hw
  exact ⟨{
    N := g.N
    a := g.a
    L := {
      lift S := g.lift (X.sqrt_eight_lambda_eta P S)
      mono := g.g_lift_monotone.comp (quotient_subspace_map (X.le_M P) Unit).mono
      lift_inf S S' h := by
        rw [← g.lift_inf, main_structure_unitary_approximation_setup.sqrt_eight_lambda_eta, lift_inf_of_le_a_pow _ ((Sub.sub_pow_unit_eq_id _).trans_le h)]
      lift_meet_join_eq S := congrArg g.lift (algebra_extension_graded.map_meet_join_eq _ S)
      length S := by
        rw [← algebra_extension_graded.measure_of_step_eq_measure_inf_diff (X.le_M P)]
        have h₁ := g.length (X.sqrt_eight_lambda_eta P S)
        have h₂ := conditional_cell_bounded_by_one X P S
        have h₃ : 0 ≤ r_log_bound (X.sqrt_eight_lambda_eta P S) := ENNReal.toReal_nonneg
        constructor <;> nlinarith
      adjusted_value S hS := g.adjusted_value _ (adjusted_value S hS)
      top := approximation_error_bound_power_of_two_bounds g hw hs0
      le_lift := singleton_measure_bound g hw hs0
      lift_le := cell_measure_bound g hw hs0 }
    move := measure_lift_inequality g hw u hs1 hc hU }⟩

end bounded_height_framework_2.power_of_two_bounds_2
