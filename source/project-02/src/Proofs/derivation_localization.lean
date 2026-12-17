import Proofs.valuation_approximation_3

noncomputable section
namespace bounded_height_framework.filter_structure_shift_lift_convexity.derivation_valuation_approximation
open valuation_derivation_degree.V IsLocalRing Polynomial IntermediateField Module valuation_approximation_integral_closure
open scoped Classical Polynomial.Bivariate
set_option linter.unusedSectionVars false

variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [transcendence_cone_data K L]
  {W : ValuationSubring K} [H : valuation_system_axioms W] {f x y z : L} {U U' : ValuationSubring L} {b b' : tower_solution L W} {V : lifted_valuation L W}
  {m : ℕ} {Q : Fin m → place_type_measure_minkowski_constructions K L} (ν : counting_bound_axioms W f Q)

theorem good_element_structure_derivation_valuation_approximation.stdBasis_x {d : Derivation K L L} {C : valuation_finsupp_type K L} {O : Subring L} {l : L} (g : good_element_structure_derivation_valuation_approximation ν d C O l) (hd : d ≠ 0)
    (hb : b.1 ∈ relevant_valuations_set W f) (e : b.center_subring f = O) : b.1.V.valuation (l / d f) = 1 := by
  obtain ⟨δ, -, D⟩ := existence_of_compatible_residue_derivation hd hb
  exact b.1.valuation_eq_one_iff_unit_map_nonzero.1 (g.closed b hb e f δ D).1

theorem good_element_structure_derivation_valuation_approximation.ratio_def {d : Derivation K L L} {C : valuation_finsupp_type K L} {l η : L} {k : ℕ} (g : good_element_structure_derivation_valuation_approximation ν d C (b.center_subring f) l) (hd : d ≠ 0)
    (hb : b.1 ∈ relevant_valuations_set W f) (hr : f ∈ b.ring) (hη : monic_root_nondeg_deriv W d k (C + ∑ j, scaled_y0 (Q j)) f η) :
    is_unit_in_subring_valuation_ring_axioms (b.center_subring f) (η / l ^ k) := by
  have eta_pos : η ≠ 0 := fun i => by simpa [i] using hη.1 _ hb
  have n := div_ne_zero eta_pos (pow_ne_zero k g.ne)
  have ceiling_quotient_formula (b' : tower_solution L W) (h1 : b'.1 ∈ relevant_valuations_set W f) (h2 : b'.center_subring f = b.center_subring f) : b'.1.V.valuation (η / l ^ k) = 1 := by
    rw [← div_div_div_cancel_right₀ (pow_ne_zero k (nonzero_derivation_nonzero_on_transcendental_valuation_derivation_degree hd ν.tr)), ← div_pow, map_div₀, map_pow, hη.1 _ h1,
      g.stdBasis_x ν hd h1 h2, one_pow, div_one]
  have degree_formula_local_embedding_approximation (P : place_type_measure_minkowski_constructions K L) (e : center_subring W f (core_K_indexed W P) = b.center_subring f) : P.1 (η / l ^ k) = 1 := by
    rw [P.v_factors_through_W n, valuation_div_subtracts _ eta_pos (pow_ne_zero k g.ne), ← zpow_natCast, P.valuation_int_pow_scales, g.lifted_polynomial P e,
      hη.2 P (polynomial_degree_bound_and_eval_in_ring ν.tr e (integral_closure_le_valuation_approximation_integral_closure ν.tr (valuation_subring_from_ball b) hr mem_adic_subring)).1, Finsupp.smul_apply, nsmul_eq_mul,
      mul_neg, sub_self, neg_zero, WithZero.exp_zero]
  have loc := H.h.locality K L W H.rat f ν.tr b.ring (valuation_subring_from_ball b) (not_transcendental_in_ball b f)
  exact ⟨n, loc _ (fun b' h1 h2 => instance_size_le_iff.1 (ceiling_quotient_formula b' h1 h2).le) fun P e => (degree_formula_local_embedding_approximation P e).le,
    loc _ (fun b' h1 h2 => instance_size_le_iff.1 (by rw [map_inv₀, ceiling_quotient_formula b' h1 h2, inv_one])) fun P e => by
      rw [map_inv₀, degree_formula_local_embedding_approximation P e, inv_one]⟩

variable {a : W} {G h p : K[X][Y]} (c : extended_kernel_data_structure f z b a G h) {d : Derivation K L L}
include c ν

theorem scaled_star_projection {S : Set L} (hS : S.Finite) : ∃ h', extended_kernel_data_structure f z b a G h' ∧
    ∀ x ∈ S, x ∈ b.center_subring f → x ∈ gen W.toSubring {f, z, (aevalAeval f z h')⁻¹} := by
  have : ∃ s ∈ gen W.toSubring {f, z}, b.ring.valuation s = 1 ∧
      ∀ x ∈ S, x ∈ b.center_subring f → s * x ∈ gen W.toSubring {f, z} := by
    induction S, hS using Set.Finite.induction_on with
    | empty => exact ⟨1, one_mem _, map_one _, by simp⟩
    | @insert y S _ _ ih =>
      obtain ⟨s, h1, h2, h3⟩ := ih
      by_cases i : y ∈ b.center_subring f
      · obtain ⟨t, ceiling_quotient_formula, degree_formula_local_embedding_approximation, unit_shift_lemma⟩ := clear ν c i
        refine ⟨s * t, mul_mem h1 ceiling_quotient_formula, by rw [map_mul, h2, degree_formula_local_embedding_approximation, one_mul], ?_⟩
        rintro x (rfl | hx) j
        · exact mul_assoc s t x ▸ mul_mem h1 unit_shift_lemma
        · exact mul_right_comm s x t ▸ mul_mem (h3 x hx j) ceiling_quotient_formula
      · refine ⟨s, h1, h2, ?_⟩
        rintro x (rfl | hx) j
        exacts [(i j).elim, h3 x hx j]
  obtain ⟨s, h1, h2, h3⟩ := this
  obtain ⟨p, hp, rfl⟩ := exists_scalar_in_valuation_submodule h1
  have c' : extended_kernel_data_structure f z b a G (p * h) := ⟨c.toflat_data_structure, c.eqn, mul_mem hp c.hmem,
    by rw [map_mul, map_mul, h2, c.hunit, one_mul], fun x hx => by
      rw [map_mul, mul_assoc]; exact mul_mem h1 (c.denom x hx)⟩
  refine ⟨_, c', fun x i j => ?_⟩
  have := mul_mem (mem_gen_of_mem_set (s := {f, z, (aevalAeval f z (p * h))⁻¹}) (x := (aevalAeval f z (p * h))⁻¹) (by simp))
    (gen_mono_x le_rfl (by simp [Set.insert_subset_iff]) (mul_mem (h3 x i j) (val_poly_in_subring c.hmem)))
  rwa [mul_right_comm _ x, ← map_mul, inv_mul_cancel_left₀ c'.map_ne_x] at this

theorem exists_good_tuple (T : ν.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation) (hd : d ≠ 0) {w : L} (hw : is_unit_in_subring_valuation_ring_axioms (b.center_subring f) w) : ∃ h', extended_kernel_data_structure f z b a G h' ∧
    (local_deriv_bound ν z b G h').good_function_structure_probabilistic_independence_bounds W.toSubring Q ∧ is_unit_in_subring_valuation_ring_axioms ((local_deriv_bound ν z b G h').ring W.toSubring) w := by
  have (j : Fin m) : ∃ x, ν.log_val_sum_bound j ≠ b → x ∈ b.center_subring f ∧ 1 < (Q j).1 x := by
    by_contra! i
    exact (i 0).1 (valuation_determines_element_derivation_valuation_approximation ν c.on (((H.h.efficient_chart_covering K L W H.rat f ν.tr b.ring (valuation_subring_from_ball b) (not_transcendental_in_ball b f)).2.2.2 (Q j)
      fun x hx => (i x).2 hx).symm.trans (ν.centre j).symm))
  choose pole hp using this
  obtain ⟨h', c', k⟩ := scaled_star_projection ν c (S := ({w, w⁻¹} ∪ (fun p => (aevalAeval f z p)⁻¹) '' {derivative_monomial_map G, derivative G, h_and_x4_coprime G}) ∪
    (Set.range pole ∪ Set.range fun j => (z - algebraMap K L ((Q j).ev z)) / (f - algebraMap K L ((Q j).ev f))))
    (Set.toFinite _)
  have unit {p} (hp : p ∈ subring_polynomial_lift W.toSubring) (i : p ∈ ({derivative_monomial_map G, derivative G, h_and_x4_coprime G} : Set K[X][Y]))
      (u : b.ring.valuation (aevalAeval f z p) = 1) :
      is_unit_in_subring_valuation_ring_axioms (gen W.toSubring {f, z, (aevalAeval f z h')⁻¹}) (aevalAeval f z p) :=
    ⟨fun e => by simp [e] at u, c'.integral_closure_in_localization (adjoin_subset_of_integral_closure c.mem (val_poly_in_subring hp)),
      k _ (.inl (.inr ⟨p, i, rfl⟩)) (valuation_ring_unit_inverse ν.tr (valuation_subring_from_ball b) (c.ideal_elements_in_valuation_ring ν.tr hp) u)⟩
  refine ⟨h', c', ⟨ν.tr, c.eqn.monic, c.eqn.degree, punctured_nhdb_image_power c.eqn, c.eqn.top,
    fun i j => ⟨mem_subring_polynomial_lift_iff.1 c.eqn.mem i j, mem_subring_polynomial_lift_iff.1 c'.hmem i j⟩, c'.map_ne_x, ?_, fun j n => ?_, fun j e => ?_⟩,
    hw.1, k _ (by simp) hw.2.1, k _ (by simp) hw.2.2⟩
  · by_cases n : b ∈ ν.N
    · exact ⟨_, .inr (.inr rfl), unit (mu_in_valuation_subring c.eqn.mem) (.inr (.inr rfl)) (pair_index_to_nat ν c hd n).1⟩
    · exact ⟨_, .inl rfl, unit (partial_derivative_preserves_lifted_subring c.eqn.mem) (.inl rfl) (valuation_of_aeval_G_eq_one ν c n)⟩
  · obtain ⟨h1, h2⟩ := hp j fun e => n ((indexed_family_index_iff ν).2 e)
    by_contra! i
    refine h2.not_ge ((gen_le_iff (C := (Q j).1.valuationSubring.toSubring)).2 ⟨fun a _ => valuation_unit_bound_valuation_derivation_degree _ a, ?_⟩
      (k _ (.inr (.inl ⟨j, rfl⟩)) h1))
    rintro _ (rfl | rfl | rfl)
    exacts [i.1, ((linear_combination_div_in_ball ν.tr).1 c.mem).1 _ i.1, (map_inv₀ _ _).trans_le (inv_le_one_of_one_le₀ i.2)]
  · have i := (indexed_family_index_iff ν).1 e
    have n : b ∉ ν.N := i ▸ ν.off j
    obtain ⟨h1, h2, h3, h4⟩ := approximation_properties_2 ν T c.step_update i
    obtain ⟨derivation_pair_in_closure, total_scale, -⟩ := remainder_in_ball_with_small_degree ν.tr c.step_update h1 (integral_closure_le_valuation_approximation_integral_closure ν.tr (valuation_subring_from_ball b) c.step_update c.mem)
    refine ⟨unit (derivative_preserves_lifted_subring c.eqn.mem) (.inr (.inl rfl)) (valuation_of_derivative_G_eq_one ν c hd n (valuation_unit_shift_derivation_valuation_approximation ν T (.inr ⟨j, i⟩) c.on c.lt)),
      fun y hy => polynomial_degree_bound_and_eval_in_ring ν.tr h1 (c'.ring_b_le_R ν.tr (mem_gen_of_mem_set hy)), ?_⟩
    rw [reduction_problem_data.denominator_2, e]
    exact k _ (.inr (.inr ⟨j, rfl⟩)) (quotient_in_ball ν c.on n h1 h2 h4 h3 derivation_pair_in_closure total_scale)

omit c

theorem basis_change_preserves_F (T : ν.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation) (hU : weighted_homogeneous_support_condition W U) (s : ¬ row_op_closed_property K U f) (hr : f ∈ U) :
    ∃ (b : tower_solution L W) (z : L) (a : W) (G h : K[X][Y]), extended_kernel_data_structure f z b a G h ∧ b.center_subring f = center_subring W f U := by
  obtain ⟨b, hb, e⟩ := (H.h.efficient_chart_covering K L W H.rat f ν.tr U hU s).1
  obtain ⟨z, a, G, h, c⟩ := exists_extended_kernel_data ν hb (membership_preserved_under_equal_residue_field ν.tr hU (valuation_subring_from_ball b) e.symm hr) fun b' n _ =>
    (T.1 b' (.inl n)).imp fun a i => ⟨(W.valuation_le_one_iff _).1 i.1.le, i.2⟩
  exact ⟨b, z, a, G, h, c, e⟩

theorem derivation_quotient_in_ring_derivation_valuation_approximation (T : ν.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation) (hd : d ≠ 0) {C : valuation_finsupp_type K L} (hC : derivation_valuation_condition_valuation_derivation_degree d C) {k : ℕ} {η : L}
    (hη : monic_root_nondeg_deriv W d k (C + ∑ j, scaled_y0 (Q j)) f η) (hU : weighted_homogeneous_support_condition W U) (s : ¬ row_op_closed_property K U f) (hr : f ∈ U) :
    ∃ c : reduction_problem_data K L m, c.φ = f ∧ c.hahn_series_embedding_condition W U ∧ c.good_function_structure_probabilistic_independence_bounds W.toSubring Q ∧
      is_unit_in_subring_valuation_ring_axioms (c.ring W.toSubring) (η / c.log_of_bounded Q d ^ k) := by
  obtain ⟨b, z, a, G, h, c, e⟩ := basis_change_preserves_F ν T hU s hr
  obtain ⟨h', c', ceiling_quotient_formula, degree_formula_local_embedding_approximation⟩ := exists_good_tuple ν c T hd ((good_element_exists ν c T hd hC).ratio_def ν hd c.on c.step_update hη)
  exact ⟨local_deriv_bound ν z b G h', rfl, ⟨c.mem, c'.integral_closure_in_localization, fun _ i => subset_U ν.tr hU (e ▸ c'.ring_b_le_R ν.tr i)⟩, ceiling_quotient_formula, degree_formula_local_embedding_approximation⟩

end bounded_height_framework.filter_structure_shift_lift_convexity.derivation_valuation_approximation
