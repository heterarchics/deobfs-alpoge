import Proofs.residue_derivation_valuation

noncomputable section
namespace bounded_height_framework.filter_structure_shift_lift_convexity.derivation_valuation_approximation
open valuation_derivation_degree.V IsLocalRing Polynomial IntermediateField Module valuation_approximation_integral_closure
open scoped Classical Polynomial.Bivariate
set_option linter.unusedSectionVars false

variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [transcendence_cone_data K L]
  {W : ValuationSubring K} [H : valuation_system_axioms W] {f x y z : L} {U U' : ValuationSubring L} {b b' : tower_solution L W} {V : lifted_valuation L W}
  {m : ℕ} {Q : Fin m → place_type_measure_minkowski_constructions K L} (ν : counting_bound_axioms W f Q)

theorem valuation_div_subtracts {k F : Type} [Field k] [Field F] [Algebra k F] (P : place_type_measure_minkowski_constructions k F) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    P.to_fin_conversion (x / y) = P.to_fin_conversion x - P.to_fin_conversion y := by
  rw [eq_sub_iff_add_eq, ← P.height_one_valuation_mul (div_ne_zero hx hy) hy, div_mul_cancel₀ _ hy]

theorem valuation_congruence_derivation_valuation_approximation {k F : Type} [Field k] [Field F] [Algebra k F] {P : place_type_measure_minkowski_constructions k F} {x y : F} (h : P.1 x = P.1 y) :
    P.to_fin_conversion x = P.to_fin_conversion y := by rw [place_type_measure_minkowski_constructions.to_fin_conversion, h, place_type_measure_minkowski_constructions.to_fin_conversion]

def local_deriv_bound (z : L) (b : tower_solution L W) (G h : K[X][Y]) : reduction_problem_data K L m :=
  ⟨f, z, G, h, if e : ∃ j, ν.log_val_sum_bound j = b then some e.choose else none⟩

theorem indexed_family_index_iff {G h : K[X][Y]} {j} : (local_deriv_bound ν z b G h).log_val_sum_bound = some j ↔ ν.log_val_sum_bound j = b := by
  simp only [local_deriv_bound]
  split_ifs with e
  · rw [Option.some_inj]
    exact ⟨fun i => i ▸ e.choose_spec, fun i => ν.inj (e.choose_spec.trans i.symm)⟩
  · exact iff_of_false (by simp) fun i => e ⟨j, i⟩

theorem valuation_determines_element_derivation_valuation_approximation (hb : b.1 ∈ relevant_valuations_set W f) {j} (e : b.center_subring f = (ν.log_val_sum_bound j).center_subring f) : ν.log_val_sum_bound j = b :=
  (only ν (ν.log_sum_in_factorization j) (ν.off j) hb e).symm

theorem valuation_unit_shift_derivation_valuation_approximation (T : ν.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation) (s : b ∈ ν.N ∨ b ∈ Set.range ν.log_val_sum_bound) (hb : b.1 ∈ relevant_valuations_set W f) {a : W}
    (h : b.ring.valuation (f - algebraMap K L a) < 1) : b.2.to_fin_conversion (b.1.subgroup_map (f - algebraMap K L a)) = 1 := by
  obtain ⟨a', h1, h2⟩ := T.1 b s
  rwa [approximation_uniqueness_valuation_approximation_integral_closure hb.1 (a' := ⟨a', (W.valuation_le_one_iff _).1 h1.le⟩) (valuation_lt_one_iff_mem_and_residue_lt_one.1 h).2 (unit_valuation_properties_valuation_approximation_integral_closure h2).2.2]

theorem approximation_properties_2 (T : ν.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation) (hr : f ∈ b.ring) {j} (e : ν.log_val_sum_bound j = b) :
    center_subring W f (core_K_indexed W (Q j)) = b.center_subring f ∧ f - algebraMap K L ((Q j).ev f) ∈ b.center_subring f ∧
      (Q j).1 (f - algebraMap K L ((Q j).ev f)) < 1 ∧ b.2.to_fin_conversion (b.1.subgroup_map (f - algebraMap K L ((Q j).ev f))) = 1 := by
  subst e
  have m := integral_closure_le_valuation_approximation_integral_closure ν.tr (valuation_subring_from_ball _) hr mem_adic_subring
  obtain ⟨h1, h2, h3⟩ := remainder_in_ball_with_small_degree ν.tr hr (ν.centre j).symm m
  exact ⟨(ν.centre j).symm, h1, h2,
    valuation_unit_shift_derivation_valuation_approximation ν T (.inr ⟨j, rfl⟩) (ν.log_sum_in_factorization j) (a := ⟨_, (polynomial_degree_bound_and_eval_in_ring ν.tr (ν.centre j).symm m).2⟩) h3⟩

theorem main_summation_identity (T : ν.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation) (hb : b.1 ∈ relevant_valuations_set W f) (hr : f ∈ b.ring) (G h : K[X][Y]) :
    (∀ P, center_subring W f (core_K_indexed W P) = b.center_subring f → P.to_fin_conversion ((local_deriv_bound ν z b G h).denominator_2 Q) = (∑ j, scaled_y0 (Q j)) P) ∧
    ∀ b' : tower_solution L W, b'.1 ∈ relevant_valuations_set W f → b'.center_subring f = b.center_subring f → b'.1.subgroup_map ((local_deriv_bound ν z b G h).denominator_2 Q) ≠ 0 ∧
      b'.2.to_fin_conversion (b'.1.subgroup_map ((local_deriv_bound ν z b G h).denominator_2 Q)) = ∑ j, if ν.log_val_sum_bound j = b' then 1 else 0 := by
  have ceiling_quotient_formula {P j} (e : center_subring W f (core_K_indexed W P) = b.center_subring f) (i : Q j = P) : ν.log_val_sum_bound j = b :=
    valuation_determines_element_derivation_valuation_approximation ν hb (by rw [ν.centre, i, e])
  simp only [Finsupp.finsetSum_apply, Finsupp.single_apply]
  cases hm : (local_deriv_bound ν z b G h).log_val_sum_bound with
  | none =>
    have n (j) : ν.log_val_sum_bound j ≠ b := fun i => by simp [(indexed_family_index_iff ν).2 i] at hm
    simp only [reduction_problem_data.denominator_2, hm, Option.elim, lifted_valuation.red_one_eq_one]
    refine ⟨fun P e => ?_, fun b' _ e => ⟨one_ne_zero, ?_⟩⟩
    · rw [Finset.sum_eq_zero fun j _ => if_neg fun i => n j (ceiling_quotient_formula e i)]; simp [place_type_measure_minkowski_constructions.to_fin_conversion]
    · rw [Finset.sum_eq_zero fun j _ => if_neg fun i => n j (valuation_determines_element_derivation_valuation_approximation ν hb (by rw [i, e]))]; simp [place_type_measure_minkowski_constructions.to_fin_conversion]
  | some j =>
    have i := (indexed_family_index_iff ν).1 hm
    obtain ⟨h1, h2, h3, h4⟩ := approximation_properties_2 ν T hr i
    obtain ⟨h5, reduction_coordinate_height_dichotomy⟩ := ((H.h.surjective_cover K L W H.rat f m Q ν).2 b hb (i ▸ ν.off j) _ h1).2 _ h2 h4 h3
    rw [show (local_deriv_bound ν z b G h).denominator_2 Q = f - algebraMap K L ((Q j).ev f) by rw [reduction_problem_data.denominator_2, hm]; rfl]
    refine ⟨fun P e => ?_, fun b' hb' e => ?_⟩
    · rw [Finset.sum_eq_single j (fun j' _ n => if_neg fun i' => n (ν.inj ((ceiling_quotient_formula e i').trans i.symm))) (by simp)]
      split_ifs with s
      · exact s ▸ h5
      · rw [place_type_measure_minkowski_constructions.to_fin_conversion, (polynomial_degree_bound_and_eval_in_ring ν.tr e h2).1.antisymm (not_lt.1 fun l => s (reduction_coordinate_height_dichotomy P e l).symm)]; simp
    · obtain rfl := only ν hb (i ▸ ν.off j) hb' e
      rw [Finset.sum_eq_single j (fun j' _ n => if_neg fun i' => n (ν.inj (i'.trans i.symm))) (by simp), if_pos i]
      exact ⟨(unit_valuation_properties_valuation_approximation_integral_closure h4).1, h4⟩

structure good_element_structure_derivation_valuation_approximation (d : Derivation K L L) (C : valuation_finsupp_type K L) (O : Subring L) (l : L) : Prop where
  ne : l ≠ 0
  lifted_polynomial : ∀ P, center_subring W f (core_K_indexed W P) = O → P.to_fin_conversion l = -(C + ∑ j, scaled_y0 (Q j) : valuation_finsupp_type K L) P
  closed : ∀ b : tower_solution L W, b.1 ∈ relevant_valuations_set W f → b.center_subring f = O → ∀ x δ, derivation_full_space_bound d x b.1 δ → b.1.subgroup_map (l / d x) ≠ 0 ∧
    b.2.to_fin_conversion (b.1.subgroup_map (l / d x)) = b.2.to_fin_conversion (δ b.2.u) - (if b ∈ ν.N then 1 else 0) - ∑ j, if ν.log_val_sum_bound j = b then 1 else 0

variable {a : W} {G h p : K[X][Y]} (c : extended_kernel_data_structure f z b a G h) {d : Derivation K L L}
include c ν

theorem derivative_evaluation_identity_derivation_valuation_approximation {P : place_type_measure_minkowski_constructions K L} (e : center_subring W f (core_K_indexed W P) = b.center_subring f) :
    P.1 (d f / aevalAeval f z (derivative G)) = P.1 (d P.u) := by
  have l := integral_closure_le_valuation_approximation_integral_closure ν.tr (valuation_subring_from_ball b) c.step_update
  have f1 := (polynomial_degree_bound_and_eval_in_ring ν.tr e (l mem_adic_subring)).1
  have u : P.1 (aevalAeval f z h) = 1 := (polynomial_degree_bound_and_eval_in_ring ν.tr e (c.ideal_elements_in_valuation_ring ν.tr c.hmem)).1.antisymm (not_lt.1 fun i =>
    (valuation_transfer_valuation_approximation_integral_closure ν.tr (valuation_le_one_implies_le_w W P) (valuation_subring_from_ball b) e (e ▸ c.ideal_elements_in_valuation_ring ν.tr c.hmem) (valuation_lt_one_implies_lt_one i)).ne c.hunit)
  have key (y) (hy : ∀ P : place_type_measure_minkowski_constructions K L, P.1 f ≤ 1 → P.1 y ≤ 1) : aevalAeval f z h * y ∈ gen (⊤ : Subring K) {f, z} := by
    rcases eq_or_ne y 0 with rfl | residual_vector
    · simp
    obtain ⟨μ, mu_is_nonzero, -, m⟩ := loc_scale (W := W) ν.tr residual_vector hy
    have := mul_mem (gen_mono_x le_top le_rfl (c.denom _ m)) (algebra_map_mem_gen (Subring.mem_top μ))
    rwa [mul_assoc, div_mul_cancel₀ _ (by simpa)] at this
  refine lifted_polynomial c.eqn ν.tr d P f1 (polynomial_degree_bound_and_eval_in_ring ν.tr e (l c.mem)).1 fun x hx => ?_
  have := transcendental_finite_dimensional_valuation_derivation_degree ν.tr
  obtain ⟨s, hs⟩ := finite_generation_of_valuation_ideals ν.tr inferInstance
  have reg (q : L → K[X]) (P : place_type_measure_minkowski_constructions K L) (i : P.1 f ≤ 1) : P.1 (∑ g ∈ s, aeval f (q g) * g) ≤ 1 :=
    P.1.map_sum_le fun g hg => (map_mul _ _ _).trans_le (mul_le_one' (valuation_polynomial_eval_bound_valuation_derivation_degree P i _) ((hs P i).1 g hg))
  obtain ⟨q, q', ceiling_quotient_formula, degree_formula_local_embedding_approximation⟩ := (hs P f1).2 x hx
  exact ⟨_, key _ (reg q'), by rw [map_mul, u, ceiling_quotient_formula, one_mul], by rw [mul_assoc, mul_comm _ x, degree_formula_local_embedding_approximation]; exact key _ (reg q)⟩

theorem derivation_valuation_formula (hd : d ≠ 0) (hb : b'.1 ∈ relevant_valuations_set W f) (e : b'.center_subring f = b.center_subring f) {δ} (D : derivation_full_space_bound d x b'.1 δ) :
    b'.1.subgroup_map (aevalAeval f z (derivative G)) ≠ 0 ∧
      b'.2.to_fin_conversion (δ (b'.1.subgroup_map f) / b'.1.subgroup_map (aevalAeval f z (derivative G))) =
      b'.2.to_fin_conversion (δ b'.2.u) - if b' ∈ ν.N then 1 else 0 := by
  have pair_zero_eq_encode_decode_state := nonzero_derivation_nonzero_on_transcendental_valuation_derivation_degree D.1 (transcendental_residue_image_of_quasi_translation hb)
  by_cases n : b ∈ ν.N
  · obtain ⟨h1, h2, h3⟩ := (pair_index_to_nat ν c hd n).2 b' hb e.symm
    have := valuation_congruence_derivation_valuation_approximation (derivation_of_unit_nonzero_val D.1 _ h2).2
    rw [valuation_sub_algebra_map_valuation_approximation_integral_closure hb.1, map_sub, δ.map_algebraMap, sub_zero] at this
    exact ⟨(unit_valuation_properties_valuation_approximation_integral_closure h1).1, by rw [valuation_div_subtracts _ pair_zero_eq_encode_decode_state (unit_valuation_properties_valuation_approximation_integral_closure h1).1, this, h1, if_pos h3]⟩
  · obtain rfl := only ν c.on n hb e
    have u := (valuation_eq_one_iff_mem_and_residue_eq_one.1 (valuation_of_aeval_G_eq_one ν c n)).2
    have k := congrArg b'.2.1 (eq_neg_of_add_eq_zero_left (derivation_aeval_G_relation ν c hb D))
    rw [Valuation.map_neg, map_mul, map_mul, u, one_mul, (derivation_of_unit_nonzero_val D.1 _ c.one).2] at k
    have residual_vector : b'.1.subgroup_map (aevalAeval f z (derivative G)) ≠ 0 := fun i => pair_zero_eq_encode_decode_state (by rw [i] at k; simpa using k)
    refine ⟨residual_vector, ?_⟩
    rw [if_neg n, sub_zero]
    exact valuation_congruence_derivation_valuation_approximation (by rw [map_div₀, k, mul_div_cancel_left₀ _ (by simpa)])

theorem good_element_exists (T : ν.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation) (hd : d ≠ 0) {C : valuation_finsupp_type K L} (hC : derivation_valuation_condition_valuation_derivation_degree d C) :
    good_element_structure_derivation_valuation_approximation ν d C (b.center_subring f) ((local_deriv_bound ν z b G h).log_of_bounded Q d) := by
  obtain ⟨ceiling_quotient_formula, degree_formula_local_embedding_approximation⟩ := main_summation_identity (z := z) ν T c.on c.step_update G h
  have el : (local_deriv_bound ν z b G h).log_of_bounded Q d = d f / aevalAeval f z (derivative G) / (local_deriv_bound ν z b G h).denominator_2 Q :=
    (div_div _ _ _).symm
  rw [el]
  generalize (local_deriv_bound ν z b G h).denominator_2 Q = ε at ceiling_quotient_formula degree_formula_local_embedding_approximation
  have ε0 : ε ≠ 0 := fun i => (degree_formula_local_embedding_approximation b c.on rfl).1 (i ▸ b.1.extend_valuation_zero)
  have theta_nonvanishing_teichmuller_lift_congruence := div_ne_zero (nonzero_derivation_nonzero_on_transcendental_valuation_derivation_degree hd ν.tr) (derivative_G_nonzero_derivation_valuation_approximation c.eqn ν.tr)
  refine ⟨div_ne_zero theta_nonvanishing_teichmuller_lift_congruence ε0, fun P e => ?_, fun b' hb e x δ D => ?_⟩
  · rw [valuation_div_subtracts _ theta_nonvanishing_teichmuller_lift_congruence ε0, ceiling_quotient_formula P e, valuation_congruence_derivation_valuation_approximation (derivative_evaluation_identity_derivation_valuation_approximation ν c e), Finsupp.add_apply, hC P]; ring
  · obtain ⟨residual_vector, h1⟩ := derivation_valuation_formula ν c hd hb e D
    obtain ⟨e0, h2⟩ := degree_formula_local_embedding_approximation b' hb e
    obtain ⟨f1, f2⟩ := D.2 f hb.1
    have parameter_y_at_least_one := b'.1.valuation_eq_one_iff_unit_map_nonzero.1 residual_vector
    have n := div_ne_zero (nonzero_derivation_nonzero_on_transcendental_valuation_derivation_degree D.1 (transcendental_residue_image_of_quasi_translation hb)) residual_vector
    rw [div_right_comm _ ε, div_right_comm _ _ (d x), b'.1.red_div (by rwa [← instance_size_le_iff, map_div₀, parameter_y_at_least_one, div_one, instance_size_le_iff])
      (b'.1.valuation_eq_one_iff_unit_map_nonzero.1 e0), b'.1.red_div f1 parameter_y_at_least_one, f2, valuation_div_subtracts _ n e0, h1, h2]
    exact ⟨div_ne_zero n e0, rfl⟩

end bounded_height_framework.filter_structure_shift_lift_convexity.derivation_valuation_approximation
