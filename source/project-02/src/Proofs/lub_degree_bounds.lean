module

public import Proofs.tree_measure_limits
import Proofs.midpoint_convexity_integral

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace entropy_decomposition_determinant.scaled_increment_density
open ring_like_structure_on_relation
variable {T : ring_like_structure_on_relation} {ι : Type} [Fintype ι] {A : ℝ → T.Sub ι}

def eval_sum_or_single (A : ℝ → T.Sub ι) (a c : ℝ) : Set (T.Sub ι) :=
  insert (T.power_2 (-a) (T.o.pow ι)) ((fun b => T.power_2 (-b) (A b)) '' Set.Iic c)

theorem mem_upper_bounds_iff {a c : ℝ} {U : T.Sub ι} :
    U ∈ upperBounds (eval_sum_or_single A a c) ↔ T.power_2 (-a) (T.o.pow ι) ≤ U ∧ ∀ b ≤ c, T.power_2 (-b) (A b) ≤ U := by
  simp only [eval_sum_or_single, mem_upperBounds, Set.forall_mem_insert, Set.forall_mem_image, Set.mem_Iic]

theorem upper_bound_at_d (hA : ∀ b, T.approximation_data_structure_dual_basis_and_approximation (A b)) {a c d : ℝ} (ha : a ≤ d) (hc : c ≤ d) :
    T.power_2 (-d) (T.o.pow ι) ∈ upperBounds (eval_sum_or_single A a c) :=
  mem_upper_bounds_iff.2 ⟨shift_antitone_in_t (neg_le_neg ha) pow_in_class, fun b hb =>
    ((shift_le_iff _ (hA b).1 pow_in_class).2 (hA b).2.1).trans (shift_antitone_in_t (neg_le_neg (hb.trans hc)) pow_in_class)⟩

theorem exists_lub_of_family (hA : ∀ b, T.approximation_data_structure_dual_basis_and_approximation (A b)) (a c : ℝ) : ∃ N ∈ T.L ι, IsLUB (eval_sum_or_single A a c) N := by
  refine exists_lub_of_set ?_ (Set.mem_insert _ _) (eval_of_le_member_in_le _ (T.T_o_in_C_unit ι))
    (upper_bound_at_d hA (le_max_left a c) (le_max_right a c))
  rintro _ (rfl | ⟨b, -, rfl⟩)
  exacts [scaled_power_in_carrier _, T.power_in_span_2 _ _ (hA b).1]

section Window
variable {a : ℝ} {N : ℝ → T.Sub ι}

theorem lub_is_monotone_scaled_increment_density_2 (hN : ∀ c, IsLUB (eval_sum_or_single A a c) (N c)) : Monotone N := fun _ y h =>
  (hN _).mono (hN y) (Set.insert_subset_insert (Set.image_mono (Set.Iic_subset_Iic.2 h)))

theorem lub_lower_bound_ineq (hA : ∀ b, T.approximation_data_structure_dual_basis_and_approximation (A b)) (hN : ∀ c, IsLUB (eval_sum_or_single A a c) (N c)) {x y : ℝ} (hx : a ≤ x)
    (h : x ≤ y) : ENNReal.ofReal ((y - x) * T.rank_in_subset (A y)) ≤ T.rel (N y) (N x) := by
  rw [← rel_scaling_formula (hA y) (sub_nonneg.2 h), ← rel_invariance_under_scaling_scaled_increment_density_2 (hA y) (sub_nonneg.2 h),
    ← rel_scaled_by_t (-y) (hA y).1 (scaled_power_in_carrier _), scaled_power_additivity, show -y + (y - x) = -x by ring]
  exact (T.rel_mono_left_modular_lattice_metric_2 ((mem_upper_bounds_iff.1 (hN y).1).2 y le_rfl) _).trans
    (T.rel_antimono_right _ ((hN x).2 (upper_bound_at_d hA hx le_rfl)))

theorem lub_upper_bound_ineq (hA : ∀ b, T.approximation_data_structure_dual_basis_and_approximation (A b)) (anti : Antitone A) (hN : ∀ c, IsLUB (eval_sum_or_single A a c) (N c)) {x y : ℝ}
    (h : x ≤ y) : T.rel (N y) (N x) ≤ ENNReal.ofReal ((y - x) * T.rank_in_subset (A x)) := by
  obtain ⟨h₁, h₂⟩ := mem_upper_bounds_iff.1 (hN x).1
  have le : N y ≤ N x ⊔ T.power_2 (-y) (A x) := by
    refine (hN y).2 (mem_upper_bounds_iff.2 ⟨le_sup_of_le_left h₁, fun b hb => ?_⟩)
    rcases le_total b x with hbx | hbx
    · exact le_sup_of_le_left (h₂ b hbx)
    · exact le_sup_of_le_right
        (((shift_le_iff _ (hA b).1 (hA x).1).2 (anti hbx)).trans (shift_antitone_in_t (neg_le_neg hb) (hA x).1))
  rw [← rel_scaling_formula (hA x) (sub_nonneg.2 h), ← rel_scaled_by_t (-y) (hA x).1 (T.power_in_span_2 _ _ (hA x).1),
    ← power_additive_equiv _ _ (hA x).1, show -y + (y - x) = -x by ring]
  exact (T.rel_mono_left_modular_lattice_metric_2 le _).trans ((T.rel_join_left _ _).trans_le (T.rel_antimono_right _ (h₂ x le_rfl)))

theorem antitone_of_antitone (hA : ∀ b, T.approximation_data_structure_dual_basis_and_approximation (A b)) (anti : Antitone A) : Antitone fun b => T.rank_in_subset (A b) :=
  fun x _ h => monotone_in_subset (hA x).2.1 (anti h) zero_le_one

theorem lub_integral_formula_scaled_increment_density_2 (hA : ∀ b, T.approximation_data_structure_dual_basis_and_approximation (A b)) (anti : Antitone A) (hL : ∀ c, N c ∈ T.L ι)
    (hN : ∀ c, IsLUB (eval_sum_or_single A a c) (N c)) {c : ℝ} (hc : a ≤ c) :
    T.tonorm_structure_entropy_decomposition_determinant.atom_2 (N c) = a * Fintype.card ι + ∫ b in a..c, T.rank_in_subset (A b) := by
  have start : N a = T.power_2 (-a) (T.o.pow ι) :=
    le_antisymm ((hN a).2 (upper_bound_at_d hA le_rfl le_rfl)) ((hN a).1 (Set.mem_insert _ _))
  have main := fundamental_thm_calculus_from_bounds (V := fun c => T.tonorm_structure_entropy_decomposition_determinant.atom_2 (N c)) (antitone_of_antitone hA anti) hc
    fun x y hx h => by
      have h₁ := lub_lower_bound_ineq hA hN hx h
      have h₂ := lub_upper_bound_ineq hA anti hN h
      rw [relation_as_measure_difference (hL y) (hL x) (lub_is_monotone_scaled_increment_density_2 hN h)] at h₁ h₂
      exact ⟨(ENNReal.ofReal_le_ofReal_iff (sub_nonneg.2 (measure_monotone_on_subtrees (hL y) (hL x) (lub_is_monotone_scaled_increment_density_2 hN h)))).1 h₁,
        (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (sub_nonneg.2 h) ENNReal.toReal_nonneg)).1 h₂⟩
  rw [start, eval_shifts_degree_by_card _ (T.T_o_in_C_unit ι), norm_structure_entropy_decomposition_determinant.rank_of_zero_is_zero] at main
  linarith
end Window

theorem integral_discretization {a c m : ℝ} (ha : a ≤ 0) (hc : 0 ≤ c) (anti : Antitone fun b : ℝ => if b < 0 then m else 0) :
    ∫ b in a..c, (if b < 0 then m else 0) = -a * m := by
  have h₁ : ∫ b in a..0, (if b < 0 then m else 0) = ∫ _ in a..0, m :=
    intervalIntegral.integral_congr_ae ((Measure.ae_ne volume (0 : ℝ)).mono fun b hb hb' => by
      rw [Set.uIoc_of_le ha] at hb'
      exact ite_eq_left (lt_of_le_of_ne hb'.2 hb))
  have h₂ : ∫ b in (0 : ℝ)..c, (if b < 0 then m else 0) = ∫ _ in (0 : ℝ)..c, (0 : ℝ) :=
    intervalIntegral.integral_congr fun b hb => by
      rw [Set.uIcc_of_le hc] at hb
      exact ite_eq_right hb.1.not_gt
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0) anti.intervalIntegrable anti.intervalIntegrable,
    h₁, h₂]
  simp

theorem exists_lub_integral_formula_a_le_zero (hA : ∀ b, T.approximation_data_structure_dual_basis_and_approximation (A b)) (anti : Antitone A)
    (int : Integrable fun b => T.rank_in_subset (A b) - if b < 0 then (Fintype.card ι : ℝ) else 0) {a : ℝ} (ha : a ≤ 0) :
    ∃ M ∈ T.L ι, IsLUB (insert (T.power_2 (-a) (T.o.pow ι)) (Set.range fun b => T.power_2 (-b) (A b))) M ∧
      T.tonorm_structure_entropy_decomposition_determinant.atom_2 M = ∫ b in Set.Ioi a, (T.rank_in_subset (A b) - if b < 0 then (Fintype.card ι : ℝ) else 0) := by
  choose N hL hN using exists_lub_of_family hA a
  have step : Antitone fun b : ℝ => if b < 0 then (Fintype.card ι : ℝ) else 0 := fun x y h => by
    by_cases hy : y < 0
    · simp [hy, h.trans_lt hy]
    · simp only [hy, ite_false]
      positivity
  have lim := intervalIntegral_tendsto_integral_Ioi a int.integrableOn tendsto_natCast_atTop_atTop
  obtain ⟨M, hM, lub, atom_2⟩ := monotone_sequence_has_limit_in_tree (a := fun j : ℕ => N j) (fun j => hL j)
    ((lub_is_monotone_scaled_increment_density_2 hN).comp Nat.mono_cast) (lim.congr fun j => by
      rw [lub_integral_formula_scaled_increment_density_2 hA anti hL hN (ha.trans j.cast_nonneg), intervalIntegral.integral_sub
        (antitone_of_antitone hA anti).intervalIntegrable step.intervalIntegrable, integral_discretization ha j.cast_nonneg step]
      ring)
  refine ⟨M, hM, ⟨?_, fun U hU => lub.2 (Set.forall_mem_range.2 fun j => (hN j).2
    (upperBounds_mono_set (Set.insert_subset_insert (Set.image_subset_range _ _)) hU))⟩, atom_2⟩
  rintro _ (rfl | ⟨b, rfl⟩)
  · exact ((hN (0 : ℕ)).1 (Set.mem_insert _ _)).trans (lub.1 ⟨0, rfl⟩)
  · exact ((mem_upper_bounds_iff.1 (hN ⌈b⌉₊).1).2 b (Nat.le_ceil b)).trans (lub.1 ⟨_, rfl⟩)

theorem exists_lub_full_integral (hA : ∀ b, T.approximation_data_structure_dual_basis_and_approximation (A b)) (anti : Antitone A)
    (int : Integrable fun b => T.rank_in_subset (A b) - if b < 0 then (Fintype.card ι : ℝ) else 0) :
    ∃ n ∈ T.L ι, T.is_infimum_in_C (Set.range fun b => T.power_2 (-b) (A b)) n ∧
      T.tonorm_structure_entropy_decomposition_determinant.atom_2 n = ∫ b, (T.rank_in_subset (A b) - if b < 0 then (Fintype.card ι : ℝ) else 0) := by
  choose M hL hM atom_2 using fun k : ℕ => exists_lub_integral_formula_a_le_zero hA anti int (neg_nonpos.2 k.cast_nonneg)
  simp only [neg_neg] at hM
  have up : ∀ k b, T.power_2 (-b) (A b) ≤ M k := fun k b => (hM k).1 (Set.mem_insert_of_mem _ ⟨b, rfl⟩)
  have h_degree_bound_35 : Antitone M := fun k k' h => (hM k').2 <| by
    rintro _ (rfl | ⟨b, rfl⟩)
    exacts [(shift_antitone_in_t (Nat.cast_le.2 h) pow_in_class).trans ((hM k).1 (Set.mem_insert _ _)), up k b]
  have lim := (aecover_Ioi (μ := volume) (tendsto_neg_atTop_atBot.comp
    (tendsto_natCast_atTop_atTop (R := ℝ)))).integral_tendsto_of_countably_generated int
  obtain ⟨n, hn, neighborhood_property_conclusion, h_zero_tangent⟩ := antitone_sequence_has_limit_in_tree hL h_degree_bound_35 (lim.congr fun k => (atom_2 k).symm)
  refine ⟨n, hn, ⟨T.pointwise_bound ι hn, Set.forall_mem_range.2 fun b => neighborhood_property_conclusion.2 (Set.forall_mem_range.2 fun k => up k b),
    fun B hB le => le_of_forall_shift_le (T.pointwise_bound ι hn) hB fun k => (neighborhood_property_conclusion.1 ⟨k, rfl⟩).trans ((hM k).2 ?_)⟩, h_zero_tangent⟩
  rintro _ (rfl | hb)
  exacts [le_sup_right, le_sup_of_le_left (le _ hb)]

end entropy_decomposition_determinant.scaled_increment_density
