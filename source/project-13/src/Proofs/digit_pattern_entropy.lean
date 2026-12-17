import Proofs.lifting_approximation_conditions

open Filter MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup finite_strict_complete_distance matroid_structure_entropy_decomposition_determinant_2

namespace bounded_lift_existence
variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ} {Ω : finite_strict_complete_distance.{0} (alg_closure_zmod_p_unitary_approximation_setup p)} {κ : ℝ}

omit [Fintype B] [DecidableEq B] in
private theorem measurable_fst_projection (β : B) : Measurable fun ω : growth_parameters B => (ω β).1 := (measurable_pi_apply β).fst

private theorem cell_measure_monotone_cell_measure_stabilizer_2 (X : main_structure_unitary_approximation_setup p Ω j κ) (P : sieve_parameter_conditions) {E F : Set (growth_parameters B)} (hE : MeasurableSet E)
    (hF : MeasurableSet F) (h : E ∩ P.band_bounded_set ⊆ F) : X.sqrt_eight_lambda_eta P (X.C.cell E) ≤ X.sqrt_eight_lambda_eta P (X.C.cell F) := by
  have hM : MeasurableSet (P.lower_bound_set : Set (growth_parameters B)) := P.measurableSet_P_band_measure_sets_2
  have hK := hM.diff P.measurableSet_P_band_measure_sets_5
  rw [algebra_extension_graded.map_le_iff_le_sup, main_structure_unitary_approximation_setup.M, main_structure_unitary_approximation_setup.kernel_sub, ← X.C.cell_inter_inf _ _ hE hM, ← X.C.cell_inter_inf _ _ hF hM,
    ← X.C.cell_additive _ _ (hF.inter hM) hK]
  refine X.C.cell_monotone_ae (hE.inter hM) ((hF.inter hM).union hK) (Filter.Eventually.of_forall fun ω hω => ?_)
  by_cases hR : ω ∈ P.band_bounded_set
  exacts [Or.inl ⟨h ⟨hω.1, hR⟩, hω.2⟩, Or.inr ⟨hω.2, hR⟩]

variable (p) in
private def digit_pattern_set (P : sieve_parameter_conditions) (D : ℕ) (H : Set (B → ℕ)) : Set (growth_parameters B) :=
  {ω | ∃ h ∈ H, ∀ β, main_structure_unitary_approximation_setup.floor_difference (p := p) P D ω β = h β}

omit [DecidableEq B] [Fact p.Prime] in
private theorem digit_pattern_set_measurable (P : sieve_parameter_conditions) (D : ℕ) (H : Set (B → ℕ)) : MeasurableSet (digit_pattern_set p P D H) := by
  have m : Measurable (main_structure_unitary_approximation_setup.floor_difference (p := p) P D : growth_parameters B → B → ℤ) :=
    Measurable.of_eval fun β => ((measurable_fst_projection β).mul_const _).floor.const_sub _
  exact m (MeasurableSet.of_discrete (s := {k | ∃ h ∈ H, ∀ β, k β = (h β : ℤ)}))

variable (p B) in
private def bounded_digit_finset (P : sieve_parameter_conditions) (D : ℕ) : Finset (B → ℕ) := Fintype.piFinset fun _ =>
  Finset.range ((⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ - ⌊(P.A - P.R) * (p : ℝ) ^ D⌋).toNat + 1)

omit [Fact p.Prime] in
private theorem omega_in_bounded_digit_set (P : sieve_parameter_conditions) (D : ℕ) {ω : growth_parameters B} (hω : ω ∈ P.band_bounded_set) :
    ω ∈ digit_pattern_set p P D (bounded_digit_finset B p P D) := by
  have hq : (0 : ℝ) ≤ (p : ℝ) ^ D := by positivity
  have main_bound_valuation : ∀ β, ⌊(P.A - P.R) * (p : ℝ) ^ D⌋ ≤ ⌊(ω β).1 * (p : ℝ) ^ D⌋ ∧
      ⌊(ω β).1 * (p : ℝ) ^ D⌋ ≤ ⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ := fun β => by
    have boolean_component_weight := hω.1 β
    have hx := hω.2 β
    simp only [psi_beta] at boolean_component_weight
    exact ⟨Int.floor_mono (mul_le_mul_of_nonneg_right (by linarith [boolean_component_weight.1, hx.2]) hq),
      Int.floor_mono (mul_le_mul_of_nonneg_right (by linarith [boolean_component_weight.2, hx.1]) hq)⟩
  refine ⟨fun β => (main_structure_unitary_approximation_setup.floor_difference (p := p) P D ω β).toNat, Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun β => ?_),
    fun β => ?_⟩
  · have := main_bound_valuation β
    rw [Finset.mem_range, main_structure_unitary_approximation_setup.floor_difference]
    omega
  · have := main_bound_valuation β
    simp only [main_structure_unitary_approximation_setup.floor_difference]
    omega

omit [Fintype B] [DecidableEq B] [Fact p.Prime] in
private theorem digit_approximation_error (P : sieve_parameter_conditions) (D : ℕ) {ω : growth_parameters B} {β : B} {h : ℕ} (e : main_structure_unitary_approximation_setup.floor_difference (p := p) P D ω β = h) :
    |P.y ω β * (p : ℝ) ^ D - h| < 1 := by
  have e' : ((⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ : ℝ) - ⌊(ω β).1 * (p : ℝ) ^ D⌋) = h := by
    simpa only [main_structure_unitary_approximation_setup.floor_difference, Int.cast_sub, Int.cast_natCast] using congrArg ((↑) : ℤ → ℝ) e
  rw [← e', sieve_parameter_conditions.y, sub_mul, abs_lt]
  constructor <;> linarith [Int.floor_le ((P.A + P.Δ) * (p : ℝ) ^ D), Int.lt_floor_add_one ((P.A + P.Δ) * (p : ℝ) ^ D),
    Int.floor_le ((ω β).1 * (p : ℝ) ^ D), Int.lt_floor_add_one ((ω β).1 * (p : ℝ) ^ D)]

omit [Fintype B] [DecidableEq B] in
private theorem lifted_value_lower_bound (D : ℕ) {d : B → ℕ} {β : B} {h c : ℕ} (l : h * p ^ j β ≤ d β + c * p ^ j β) :
    (h : ℝ) ≤ unitary_approximation_setup.height_data_distance p j D d β * (p : ℝ) ^ D + c := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have e : (unitary_approximation_setup.height_data_distance p j D d β * (p : ℝ) ^ D + c) * (p : ℝ) ^ j β = d β + c * (p : ℝ) ^ j β := by
    rw [unitary_approximation_setup.height_data_distance, pow_add]
    field_simp
  refine le_of_mul_le_mul_right ?_ (pow_pos hp (j β))
  rw [e]
  exact_mod_cast l

omit [Fintype B] [DecidableEq B] in
private theorem lifted_value_approximation (P : sieve_parameter_conditions) {D s : ℕ} (hs : s ≤ p ^ D) {ω : growth_parameters B} {β : B} {h : ℕ} {d : B → ℕ}
    (e : main_structure_unitary_approximation_setup.floor_difference (p := p) P D ω β = h) (l : h * p ^ j β ≤ d β ∧ d β ≤ h * p ^ j β + s) :
    |P.y ω β - unitary_approximation_setup.height_data_distance p j D d β| ≤ 2 := by
  have hp : (1 : ℝ) ≤ p := Nat.one_le_cast.2 (Fact.out : p.Prime).pos
  have hq : (1 : ℝ) ≤ (p : ℝ) ^ D := one_le_pow₀ hp
  have hj : (0 : ℝ) < (p : ℝ) ^ j β := by positivity
  have low : (h : ℝ) ≤ unitary_approximation_setup.height_data_distance p j D d β * (p : ℝ) ^ D := by
    simpa using lifted_value_lower_bound (j := j) (c := 0) D (l.1.trans (Nat.le_add_right _ _))
  have high : unitary_approximation_setup.height_data_distance p j D d β * (p : ℝ) ^ D ≤ h + (p : ℝ) ^ D := by
    have e : unitary_approximation_setup.height_data_distance p j D d β * (p : ℝ) ^ D * (p : ℝ) ^ j β = d β := by
      rw [unitary_approximation_setup.height_data_distance, pow_add]
      field_simp
    refine le_of_mul_le_mul_right ?_ hj
    rw [e]
    have : d β ≤ (h + p ^ D) * p ^ j β :=
      l.2.trans (add_mul h _ _ ▸ Nat.add_le_add_left
        (hs.trans (Nat.le_mul_of_pos_right _ (pow_pos (Fact.out : p.Prime).pos _))) _)
    exact_mod_cast this
  have := abs_lt.1 (digit_approximation_error P D e)
  rw [abs_le]
  constructor <;> refine le_of_mul_le_mul_right ?_ (zero_lt_one.trans_le hq) <;> nlinarith [this.1, this.2]

section Lift
variable {M : finite_strict_complete_distance.{0} (alg_closure_zmod_p_unitary_approximation_setup p)} {c s : ℕ} {w : algebraic_cocycle_data M j c} {η : ℝ} (g : lifting_data_unitary_approximation_setup w s η)
omit [Fintype B] in
private theorem g_lift_monotone : Monotone g.lift := fun S S' h => by
  rw [← inf_eq_left, ← g.lift_inf, inf_eq_left.2 h]

omit [Fintype B] in
private theorem g_lift_bottom_is_bottom : g.lift ⊥ = ⊥ :=
  valued_complete_lattice.val_nonpos_eq_bot (L := g.N.Sub Unit) ((g.valuation_linear_upper_bound ⊥).trans_eq (by rw [val_bot_eq_zero_matroid_filtration_valuation, mul_zero]))
end Lift

private theorem cell_measure_at_most_one (X : main_structure_unitary_approximation_setup p Ω j κ) (P : sieve_parameter_conditions) (S : Ω.Sub Unit) : log_cubed_bound (X.sqrt_eight_lambda_eta P S) ≤ 1 := by
  have top : log_cubed_bound (⊤ : Ω.Sub Unit) = 1 := by
    rw [← X.C.cell_univ_eq_top, ← val_unfold, X.C.cell_measure_eq _ .univ, X.law, probReal_univ]
  have h₁ : log_cubed_bound (S ⊓ X.M P) ≤ log_cubed_bound (⊤ : Ω.Sub Unit) := val_strictMono_x.monotone le_top
  have h₂ : 0 ≤ log_cubed_bound (S ⊓ X.kernel_sub P) := ENNReal.toReal_nonneg
  rw [algebra_extension_graded.measure_of_step_eq_measure_inf_diff]
  linarith

private theorem sum_of_first_components (T : Finset B) (ω : growth_parameters B) : linear_2 (finset_sum_zf T) 0 ω = ∑ β ∈ T, (ω β).1 := by
  simp [unitary_approximation_setup.linear_2, unitary_approximation_setup.finset_sum_zf, apply_ite ((↑) : ℝ≥0 → ℝ), ite_mul]

section Window
variable {X : main_structure_unitary_approximation_setup p Ω j κ} {P : sieve_parameter_conditions} {D c s : ℕ} {η : ℝ} {w : algebraic_cocycle_data (X.omega_construction P) j (c + 1)} (g : lifting_data_unitary_approximation_setup w s η)
  (hw : ∀ H : Set (B → ℕ),
    w.G.sub_2 H = X.sqrt_eight_lambda_eta P (X.C.cell {ω | ∃ h ∈ H, ∀ β, main_structure_unitary_approximation_setup.floor_difference (p := p) P D ω β = h β}))

omit [DecidableEq B] [Fact p.Prime] in
private theorem measurable_set_approximation_ball (d : B → ℕ) :
    MeasurableSet (P.band_bounded_set ∩ {ω : growth_parameters B | ∀ β, |P.y ω β - unitary_approximation_setup.height_data_distance p j D d β| ≤ 2}) := by
  refine P.measurableSet_P_band_measure_sets_5.inter ?_
  rw [Set.ofPred_forall]
  exact .iInter fun β =>
    measurableSet_le (((measurable_pi_apply β).comp P.measurable_P_y).sub_const _).abs measurable_const

include hw
private theorem measure_bound_via_subset {H : Set (B → ℕ)} {F : Set (growth_parameters B)} (hF : MeasurableSet F)
    (h : digit_pattern_set p P D H ∩ P.band_bounded_set ⊆ F) : w.G.sub_2 H ≤ X.sqrt_eight_lambda_eta P (X.C.cell F) :=
  (hw H).trans_le (cell_measure_monotone_cell_measure_stabilizer_2 X P (digit_pattern_set_measurable P D H) hF h)

private theorem singleton_entropy_lift_bound (hs : s ≤ p ^ D) (d : B → ℕ) :
    g.a.G.sub_2 {d} ≤ g.lift (X.sqrt_eight_lambda_eta P (X.C.cell (P.band_bounded_set ∩ {ω | ∀ β, |P.y ω β - unitary_approximation_setup.height_data_distance p j D d β| ≤ 2}))) := by
  refine (g.singleton_lift_bound d).trans (g_lift_monotone g (measure_bound_via_subset hw (measurable_set_approximation_ball d) ?_))
  rintro ω ⟨⟨h, hh, e⟩, hω⟩
  exact ⟨hω, fun β => lifted_value_approximation P hs (e β) (hh β)⟩

private theorem lift_cell_measure_entropy_bound (hs : s ≤ p ^ D) (E : Set (growth_parameters B)) (hE : MeasurableSet E) : g.lift (X.sqrt_eight_lambda_eta P (X.C.cell E)) ≤
    g.a.G.sub_2 {d | ∃ ω ∈ E ∩ P.band_bounded_set, ∀ β, |P.y ω β - unitary_approximation_setup.height_data_distance p j D d β| ≤ 2} := by
  have cover : X.sqrt_eight_lambda_eta P (X.C.cell E) ≤ w.G.sub_2 {h | ∃ ω ∈ E ∩ P.band_bounded_set, ∀ β, main_structure_unitary_approximation_setup.floor_difference (p := p) P D ω β = h β} := by
    rw [hw]
    refine cell_measure_monotone_cell_measure_stabilizer_2 X P hE (digit_pattern_set_measurable (B := B) P D _) fun ω hω => ?_
    obtain ⟨h, -, e⟩ := omega_in_bounded_digit_set (p := p) P D hω.2
    exact ⟨h, ⟨ω, hω, e⟩, e⟩
  refine (g_lift_monotone g cover).trans ((g.lift_of_set_bound _).trans (g.a.G.fixed_points_monotone ?_))
  rintro d ⟨h, ⟨ω, hω, e⟩, hd⟩ -
  exact ⟨ω, hω, fun β => lifted_value_approximation P hs (e β) (hd β)⟩

private theorem coordinate_value_upper_bound (hs : s ≤ p ^ D) (d : B → ℕ) (hd : g.a.G.π d ≠ 0) (β : B) :
    unitary_approximation_setup.height_data_distance p j D d β ≤ P.R + P.Δ + 2 := by
  by_contra! hβ
  have empty : P.band_bounded_set ∩ {ω : growth_parameters B | ∀ β, |P.y ω β - unitary_approximation_setup.height_data_distance p j D d β| ≤ 2} = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun ω ⟨hω, of_target⟩ => ?_
    have h₁ := (abs_le.1 (of_target β)).1
    have h₂ := (hω.1 β).1
    simp only [sieve_parameter_conditions.y, psi_beta] at h₁ h₂
    linarith [(hω.2 β).2]
  have := singleton_entropy_lift_bound g hw hs d
  rw [empty, X.C.cell_empty_eq_bot, main_structure_unitary_approximation_setup.sqrt_eight_lambda_eta, map_preserves_bot_matroid_filtration_valuation, g_lift_bottom_is_bottom g, le_bot_iff, unitary_approximation_setup.orthogonal_idempotent_decomposition_unitary_approximation_setup.sub_2, unitary_approximation_setup.orthogonal_idempotent_decomposition_unitary_approximation_setup.indicator_singleton_x,
    submodule_rank_support.sub_map_top_iff_eq_zero] at this
  exact hd this

private theorem entropy_shifted_measure_bound (u : transfer_cocycle_data X D c) (hc : c + 2 ≤ p ^ D)
    (hU : ∀ ξ S, S ≤ X.M P → (X.sqrt_eight_lambda_eta P S).map_algEndo (w.U ξ).1 = X.sqrt_eight_lambda_eta P (S.map_algEndo (u.U ξ).1))
    (x : graded_ideal_witt_constructions.tree_lift_data p B (alg_closure_zmod_p_unitary_approximation_setup p)) {T : Finset B} (hT : T.Nonempty) {Y : ℝ → Ω.Sub Unit}
    (hY : ∀ a, (X.Y 0 (finset_sum_zf T) 0 a).map_algEndo (u.U x).1 ≤ Y (a - c / (p : ℝ) ^ D))
    (d : B → ℕ) (a : ℝ) (ha : a ≤ ∑ β ∈ T, (P.A + P.Δ - 3 - unitary_approximation_setup.height_data_distance p j D d β)) :
    (g.a.G.sub_2 {d}).map_algEndo (option_elim_selector g.a.T x) ≤ g.lift (X.sqrt_eight_lambda_eta P (Y a)) := by
  have hq : (0 : ℝ) < (p : ℝ) ^ D := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) D
  have hc' : (c : ℝ) + 2 ≤ (p : ℝ) ^ D := by exact_mod_cast hc
  have hM : MeasurableSet (P.lower_bound_set : Set (growth_parameters B)) := P.measurableSet_P_band_measure_sets_2
  have hL : MeasurableSet {ω : growth_parameters B | a + c / (p : ℝ) ^ D ≤ linear_2 (finset_sum_zf T) 0 ω} :=
    measurableSet_le measurable_const (measurable_pair_of_nnreal_functions _ _)
  have cover : w.G.sub_2 {h | ∀ β, h β * p ^ j β ≤ d β + (c + 1) * p ^ j β} ≤
      X.sqrt_eight_lambda_eta P (X.M P ⊓ X.Y 0 (finset_sum_zf T) 0 (a + c / (p : ℝ) ^ D)) := by
    have cut : X.M P ⊓ X.Y 0 (finset_sum_zf T) 0 (a + c / (p : ℝ) ^ D) =
        X.C.cell (P.lower_bound_set ∩ {ω | a + c / (p : ℝ) ^ D ≤ linear_2 (finset_sum_zf T) 0 ω}) := by
      rw [X.transition_matrix_zero_u]
      exact (X.C.cell_inter_inf _ _ hM hL).symm
    rw [cut]
    refine measure_bound_via_subset hw (hM.inter hL) ?_
    rintro ω ⟨⟨h, hh, e⟩, hω⟩
    refine ⟨fun β => ⟨(hω.1 β).1, (hω.2 β).1⟩, ?_⟩
    have hz : ∀ β, P.A + P.Δ - 3 - unitary_approximation_setup.height_data_distance p j D d β + 1 ≤ (ω β).1 := fun β => by
      have h₁ := (abs_lt.1 (digit_approximation_error P D (e β))).2
      have h₂ := lifted_value_lower_bound (j := j) D (hh β)
      have h₃ : P.y ω β ≤ unitary_approximation_setup.height_data_distance p j D d β + 1 := le_of_mul_le_mul_right (by push_cast at h₂; nlinarith) hq
      simp only [sieve_parameter_conditions.y] at h₃
      linarith
    have sum := Finset.sum_le_sum fun β (_ : β ∈ T) => hz β
    have card : (1 : ℝ) ≤ T.card := Nat.one_le_cast.2 hT.card_pos
    have small : (c : ℝ) / (p : ℝ) ^ D ≤ 1 := (div_le_one hq).2 (by linarith)
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at sum
    rw [Set.mem_ofPred_eq, sum_of_first_components]
    linarith
  refine (g.move _ d).trans (g_lift_monotone g ((submodule_rank_support.sub_map_le_of_le _ cover).trans ?_))
  rw [hU _ _ inf_le_left]
  refine (quotient_subspace_map _ Unit).mono ((submodule_rank_support.sub_map_le_of_le _ inf_le_right).trans ((hY _).trans_eq ?_))
  rw [add_sub_cancel_right]

private theorem entropy_integer_shift_bound (u : transfer_cocycle_data X D c) (hc : c + 2 ≤ p ^ D)
    (hU : ∀ ξ S, S ≤ X.M P → (X.sqrt_eight_lambda_eta P S).map_algEndo (w.U ξ).1 = X.sqrt_eight_lambda_eta P (S.map_algEndo (u.U ξ).1))
    (z : B → ℤ) (T : Finset B) (d : B → ℕ) (a : ℝ) (ha : a ≤ ∑ β ∈ T, (P.A + P.Δ - 3 - unitary_approximation_setup.height_data_distance p j D d β)) :
    (g.a.G.sub_2 {d}).map_algEndo (option_elim_selector g.a.T (graded_ideal_witt_constructions.int_to_witt_vector p (alg_closure_zmod_p_unitary_approximation_setup p) z)) ≤ g.lift (X.sqrt_eight_lambda_eta P (X.Y z (finset_sum_zf T) 0 a)) := by
  rcases T.eq_empty_or_nonempty with rfl | hT
  · have : X.Y z (finset_sum_zf ∅) 0 a = ⊤ := by
      rw [X.fix z _ _ a fun β => by simp [finset_sum_zf], X.transition_matrix_zero_u, ← X.C.cell_univ_eq_top]
      exact congrArg _ (Set.eq_univ_of_forall fun ω => by simpa [sum_of_first_components] using ha)
    rw [this, main_structure_unitary_approximation_setup.sqrt_eight_lambda_eta, map_preserves_top_matroid_filtration_valuation, g.lift_top]
    exact le_top
  exact entropy_shifted_measure_bound g hw u hc hU _ hT (u.pt z T) d a ha
end Window

end bounded_lift_existence

open bounded_lift_existence in
theorem bounded_lift_existence_main : bounded_lift_existence := by
  intro p _ B _ _ j Ω κ X P hP c
  have hΔ : 0 < P.Δ := (mul_pos_iff_of_pos_left hP.ε_pos).1 (by linarith [hP.lam_ge_100])
  have hη : 0 < P.ε ^ 2 * (P.r * P.Δ ^ Fintype.card B) := by
    have := hP.ε_pos
    have := hP.r_pos
    positivity
  obtain ⟨s, hs⟩ := exists_s_nonempty (p := p) j (c + 1) hη
  filter_upwards [eventually_ge_atTop s, eventually_ge_atTop (c + 2)] with D h_pow h_entropy_bound_4 u
  have pow : D ≤ p ^ D := (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le
  obtain ⟨w, hw, hU⟩ := exists_sup_shift u P
  obtain ⟨g⟩ := hs _ w
  refine ⟨{
    N := g.N
    a := g.a
    lift S := g.lift (X.sqrt_eight_lambda_eta P S)
    mono := (g_lift_monotone g).comp (quotient_subspace_map (X.le_M P) Unit).mono
    lift_inf S S' h := by rw [← g.lift_inf, main_structure_unitary_approximation_setup.sqrt_eight_lambda_eta, lift_inf_of_le_a_pow _ ((Sub.sub_pow_unit_eq_id _).trans_le h)]
    lift_meet_join_eq S := congrArg g.lift (algebra_extension_graded.map_meet_join_eq _ S)
    lift_top := by rw [main_structure_unitary_approximation_setup.sqrt_eight_lambda_eta, map_preserves_top_matroid_filtration_valuation, g.lift_top]
    lift_bound_3 S := (algebra_extension_graded.measure_of_step_eq_measure_inf_diff _ S).ge.trans (g.lift_bound_3 _)
    valuation_linear_upper_bound S := by
      rw [← algebra_extension_graded.measure_of_step_eq_measure_inf_diff (X.le_M P)]
      refine (g.valuation_linear_upper_bound _).trans ?_
      nlinarith [cell_measure_at_most_one X P S]
    top := coordinate_value_upper_bound g hw (h_pow.trans pow)
    singleton_measure_lower_bound := singleton_entropy_lift_bound g hw (h_pow.trans pow)
    cell_measure_upper_bound_unitary_approximation_setup := lift_cell_measure_entropy_bound g hw (h_pow.trans pow)
    move := entropy_integer_shift_bound g hw u (h_entropy_bound_4.trans pow) hU }, ?_⟩
  intro x T Y hT hY d a ha
  exact entropy_shifted_measure_bound g hw u (h_entropy_bound_4.trans pow) hU x hT hY d a ha

end bounded_height_framework.algebraic_number_theory_minkowski
