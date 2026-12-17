module
public import Proofs.potential_chain_lub
import Proofs.midpoint_convexity_integral

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace entropy_decomposition_determinant.scaled_increment_density
open ring_like_structure_on_relation
variable {T : ring_like_structure_on_relation} {ι : Type} [Fintype ι] {A : ℝ → T.Sub ι}

def sum_finite_index (A : ℝ → T.Sub ι) (a c : ℝ) : Set (T.Sub ι) :=
  insert (T.nat_poly_bound_growth_bound_predicates (-a) (T.o.pow ι)) ((fun b => T.nat_poly_bound_growth_bound_predicates (-b) (A b)) '' Set.Iic c)

theorem upperBounds_char {a c : ℝ} {U : T.Sub ι} :
    U ∈ upperBounds (sum_finite_index A a c) ↔ T.nat_poly_bound_growth_bound_predicates (-a) (T.o.pow ι) ≤ U ∧ ∀ b ≤ c, T.nat_poly_bound_growth_bound_predicates (-b) (A b) ≤ U := by
  simp [sum_finite_index, upperBounds_insert, mem_upperBounds]

theorem upper_bound_at_d (hA : ∀ b, T.is_admissible_sub (A b)) {a c d : ℝ} (ha : a ≤ d) (hc : c ≤ d) :
    T.nat_poly_bound_growth_bound_predicates (-d) (T.o.pow ι) ∈ upperBounds (sum_finite_index A a c) :=
  upperBounds_char.2 ⟨antitone_in_time (neg_le_neg ha) pow_in_class, fun b hb =>
    ((strict_mono_iff _ (hA b).1 pow_in_class).2 (hA b).2.1).trans (antitone_in_time (neg_le_neg (hb.trans hc)) pow_in_class)⟩

theorem exists_lub (hA : ∀ b, T.is_admissible_sub (A b)) (a c : ℝ) : ∃ N ∈ T.L ι, IsLUB (sum_finite_index A a c) N := by
  refine submodule_set_has_lub (φ := -a) ?_ (Set.mem_insert _ _) (eval_of_le_member_in_le _ (T.o_in_C_unit ι))
    (upper_bound_at_d hA (le_max_left a c) (le_max_right a c))
  rintro _ (rfl | ⟨b, -, rfl⟩)
  exacts [scaled_power_in_carrier _, T.power_in_span _ _ (hA b).1]

section Window
variable {a : ℝ} {N : ℝ → T.Sub ι}

theorem lub_is_monotone_scaled_increment_density_3 (hN : ∀ c, IsLUB (sum_finite_index A a c) (N c)) : Monotone N := fun _ _ h =>
  (hN _).mono (hN _) (Set.insert_subset_insert (Set.image_mono (Set.Iic_subset_Iic.2 h)))

theorem lub_lower_bound (hA : ∀ b, T.is_admissible_sub (A b)) (hN : ∀ c, IsLUB (sum_finite_index A a c) (N c)) {x y : ℝ} (hx : a ≤ x)
    (h : x ≤ y) : ENNReal.ofReal ((y - x) * T.rank_in_subset (A y)) ≤ T.rel (N y) (N x) := by
  have e : T.nat_poly_bound_growth_bound_predicates (-x) (T.o.pow ι) = T.nat_poly_bound_growth_bound_predicates (-y) (T.nat_poly_bound_growth_bound_predicates (y - x) (T.o.pow ι)) := by rw [additive_composition]; ring_nf
  calc ENNReal.ofReal ((y - x) * T.rank_in_subset (A y)) = T.rel (T.nat_poly_bound_growth_bound_predicates (-y) (A y)) (T.nat_poly_bound_growth_bound_predicates (-x) (T.o.pow ι)) := by
        rw [e, rel_scaled_by_t _ (hA y).1 (scaled_power_in_carrier _), rel_invariance_under_scaling_scaled_increment_density_3 (hA y) (sub_nonneg.2 h),
          rel_scaling_formula (hA y) (sub_nonneg.2 h)]
    _ ≤ T.rel (N y) (N x) := (T.rel_mono_left_modular_lattice_metric_3 ((hN y).1 (Set.mem_insert_of_mem _ ⟨y, le_rfl, rfl⟩)) _).trans
        (T.rel_antitone_right_submodule_relation_properties _ ((hN x).2 (upper_bound_at_d hA hx le_rfl)))

theorem lub_upper_bound (hA : ∀ b, T.is_admissible_sub (A b)) (anti : Antitone A) (hN : ∀ c, IsLUB (sum_finite_index A a c) (N c)) {x y : ℝ}
    (h : x ≤ y) : T.rel (N y) (N x) ≤ ENNReal.ofReal ((y - x) * T.rank_in_subset (A x)) := by
  have term : ∀ b ≤ x, T.nat_poly_bound_growth_bound_predicates (-b) (A b) ≤ N x := fun b hb => (hN x).1 (Set.mem_insert_of_mem _ ⟨b, hb, rfl⟩)
  have up : N y ≤ N x ⊔ T.nat_poly_bound_growth_bound_predicates (-y) (A x) := (hN y).2 <| upperBounds_char.2
    ⟨((hN x).1 (Set.mem_insert _ _)).trans le_sup_left, fun b hb => (le_or_gt b x).elim
      (fun hbx => (term b hbx).trans le_sup_left) fun hxb => le_sup_of_le_right <|
        ((strict_mono_iff _ (hA b).1 (hA x).1).2 (anti hxb.le)).trans (antitone_in_time (neg_le_neg hb) (hA x).1)⟩
  have e : T.nat_poly_bound_growth_bound_predicates (-x) (A x) = T.nat_poly_bound_growth_bound_predicates (-y) (T.nat_poly_bound_growth_bound_predicates (y - x) (A x)) := by rw [← add_apply_2 _ _ (hA x).1]; ring_nf
  calc T.rel (N y) (N x) ≤ T.rel (N x ⊔ T.nat_poly_bound_growth_bound_predicates (-y) (A x)) (N x) := T.rel_mono_left_modular_lattice_metric_3 up _
    _ = T.rel (T.nat_poly_bound_growth_bound_predicates (-y) (A x)) (N x) := T.rel_sup_left_eq _ _
    _ ≤ T.rel (T.nat_poly_bound_growth_bound_predicates (-y) (A x)) (T.nat_poly_bound_growth_bound_predicates (-x) (A x)) := T.rel_antitone_right_submodule_relation_properties _ (term x le_rfl)
    _ = _ := by rw [e, rel_scaled_by_t _ (hA x).1 (T.power_in_span _ _ (hA x).1), rel_scaling_formula (hA x) (sub_nonneg.2 h)]

theorem antitone_scaled_increment_density (hA : ∀ b, T.is_admissible_sub (A b)) (anti : Antitone A) : Antitone fun b => T.rank_in_subset (A b) := fun b _ h =>
  ENNReal.toReal_mono (rel_finite_for_pow_element (hA b).2.1 zero_le_one) (T.rel_mono_left_modular_lattice_metric_3 (anti h) _)

theorem lub_integral_formula_scaled_increment_density_3 (hA : ∀ b, T.is_admissible_sub (A b)) (anti : Antitone A) (hL : ∀ c, N c ∈ T.L ι)
    (hN : ∀ c, IsLUB (sum_finite_index A a c) (N c)) {c : ℝ} (hc : a ≤ c) :
    T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.atom_2 (N c) = a * Fintype.card ι + ∫ b in a..c, T.rank_in_subset (A b) := by
  have norm_eq_a : N a = T.nat_poly_bound_growth_bound_predicates (-a) (T.o.pow ι) :=
    (hN a).unique (IsGreatest.isLUB ⟨Set.mem_insert _ _, upper_bound_at_d hA le_rfl le_rfl⟩)
  have key : T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.atom_2 (N c) - T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.atom_2 (N a) = _ :=
    fundamental_theorem_from_bounds (antitone_scaled_increment_density hA anti) hc fun x y hx h => by
      have l₁ := lub_lower_bound hA hN hx h
      have l₂ := lub_upper_bound hA anti hN h
      rw [rel_equals_potential_difference (hL y) (hL x) (lub_is_monotone_scaled_increment_density_3 hN h)] at l₁ l₂
      exact ⟨(ENNReal.ofReal_le_ofReal_iff (sub_nonneg.2 (potential_monotone_on_chain (hL y) (hL x) (lub_is_monotone_scaled_increment_density_3 hN h)))).1 l₁,
        (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (sub_nonneg.2 h) ENNReal.toReal_nonneg)).1 l₂⟩
  rw [norm_eq_a, translate_degree_shift _ (T.o_in_C_unit ι), admissible_lattice_structure_entropy_decomposition_determinant_3.rank_zero_eq_zero] at key
  linarith
end Window

theorem integral_equals_finite_sum {a c m : ℝ} (ha : a ≤ 0) (hc : 0 ≤ c) (anti : Antitone fun b : ℝ => if b < 0 then m else 0) :
    ∫ b in a..c, (if b < 0 then m else 0) = -a * m := by
  have h₁ : ∫ b in (0 : ℝ)..c, (if b < 0 then m else 0) = ∫ b in (0 : ℝ)..c, 0 :=
    intervalIntegral.integral_congr fun x hx => by simp [(Set.uIcc_of_le hc ▸ hx).1]
  rw [← intervalIntegral.integral_add_adjacent_intervals anti.intervalIntegrable anti.intervalIntegrable, h₁,
    intervalIntegral.integral_of_le ha, integral_Ioc_eq_integral_Ioo,
    setIntegral_congr_fun (g := fun _ => m) measurableSet_Ioo fun x hx => by simp [hx.2]]
  simp [ha]

theorem exists_lub_integral_Ioi (hA : ∀ b, T.is_admissible_sub (A b)) (anti : Antitone A)
    (int : Integrable fun b => T.rank_in_subset (A b) - if b < 0 then (Fintype.card ι : ℝ) else 0) {a : ℝ} (ha : a ≤ 0) :
    ∃ M ∈ T.L ι, IsLUB (insert (T.nat_poly_bound_growth_bound_predicates (-a) (T.o.pow ι)) (Set.range fun b => T.nat_poly_bound_growth_bound_predicates (-b) (A b))) M ∧
      T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.atom_2 M = ∫ b in Set.Ioi a, (T.rank_in_subset (A b) - if b < 0 then (Fintype.card ι : ℝ) else 0) := by
  choose N hL hN using exists_lub hA a
  have step : Antitone fun b : ℝ => if b < 0 then (Fintype.card ι : ℝ) else 0 := fun b b' h => by
    dsimp only; split_ifs <;> first | exact le_rfl | positivity | linarith
  obtain ⟨M, hM, lub, atom_2⟩ := lub_of_monotone_sequence_converges (fun n : ℕ => hL n) (fun _ _ h => lub_is_monotone_scaled_increment_density_3 hN (Nat.cast_le.2 h))
    ((intervalIntegral_tendsto_integral_Ioi a int.integrableOn tendsto_natCast_atTop_atTop).congr fun n => by
      rw [intervalIntegral.integral_sub (antitone_scaled_increment_density hA anti).intervalIntegrable step.intervalIntegrable,
        integral_equals_finite_sum ha n.cast_nonneg step, lub_integral_formula_scaled_increment_density_3 hA anti hL hN (ha.trans n.cast_nonneg)]
      ring)
  have ub : upperBounds (Set.range fun n : ℕ => N n) =
      upperBounds (insert (T.nat_poly_bound_growth_bound_predicates (-a) (T.o.pow ι)) (Set.range fun b => T.nat_poly_bound_growth_bound_predicates (-b) (A b))) := by
    ext U; refine ⟨fun hU => ?_, fun hU => ?_⟩
    · rintro _ (rfl | ⟨b, rfl⟩)
      exacts [((hN 0).1 (Set.mem_insert _ _)).trans (by simpa using hU (Set.mem_range_self 0)),
        ((hN _).1 (Set.mem_insert_of_mem _ ⟨b, Nat.le_ceil b, rfl⟩)).trans (hU (Set.mem_range_self _))]
    · rintro _ ⟨n, rfl⟩
      exact (hN n).2 fun x hx => hU (Set.insert_subset_insert (Set.image_subset_range _ _) hx)
  exact ⟨M, hM, by unfold IsLUB; rw [← ub]; exact lub, atom_2⟩

theorem exists_minimal_integral (hA : ∀ b, T.is_admissible_sub (A b)) (anti : Antitone A)
    (int : Integrable fun b => T.rank_in_subset (A b) - if b < 0 then (Fintype.card ι : ℝ) else 0) :
    ∃ n ∈ T.L ι, T.is_infimum_in_C (Set.range fun b => T.nat_poly_bound_growth_bound_predicates (-b) (A b)) n ∧
      T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.atom_2 n = ∫ b, (T.rank_in_subset (A b) - if b < 0 then (Fintype.card ι : ℝ) else 0) := by
  choose M hM lub atom_2 using fun k : ℕ => exists_lub_integral_Ioi hA anti int (neg_nonpos.2 k.cast_nonneg)
  have h_antitone : Antitone M := fun k k' h => (lub k').2 <| by
    rintro _ (rfl | hx)
    exacts [(antitone_in_time (by simpa using h) pow_in_class).trans ((lub k).1 (Set.mem_insert _ _)),
      (lub k).1 (Set.mem_insert_of_mem _ hx)]
  have U : (⋃ k : ℕ, Set.Ioi (-(k : ℝ))) = Set.univ :=
    Set.iUnion_eq_univ_iff.2 fun x => (exists_nat_gt (-x)).imp fun n hn => by simp; linarith
  have lim := tendsto_setIntegral_of_monotone (s := fun k : ℕ => Set.Ioi (-(k : ℝ))) (fun _ => measurableSet_Ioi)
    (fun _ _ h => Set.Ioi_subset_Ioi (by simpa using h)) int.integrableOn
  rw [U, setIntegral_univ] at lim
  obtain ⟨n, hn, neighborhood_property_conclusion, h_limit_bound⟩ := glb_of_antitone_sequence_converges hM h_antitone (lim.congr fun k => (atom_2 k).symm)
  refine ⟨n, hn, ⟨T.pointwise_bound ι hn, ?_, fun B hB ub => le_of_shift_le (T.pointwise_bound ι hn) hB fun k => ?_⟩, h_limit_bound⟩
  · rintro _ ⟨b, rfl⟩
    exact neighborhood_property_conclusion.2 (by rintro _ ⟨k, rfl⟩; exact (lub k).1 (Set.mem_insert_of_mem _ ⟨b, rfl⟩))
  refine (neighborhood_property_conclusion.1 ⟨k, rfl⟩).trans ((lub k).2 ?_)
  rintro _ (rfl | hx)
  exacts [by rw [neg_neg]; exact le_sup_right, (ub _ hx).trans le_sup_left]

end entropy_decomposition_determinant.scaled_increment_density
