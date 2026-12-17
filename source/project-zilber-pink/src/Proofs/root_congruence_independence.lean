module
public import Proofs.triple_limit_lipschitz
public import Proofs.zeta_eval_triple
public import Proofs.tail_sum_minkowski
import Proofs.entropy_tower_bounds

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace entropy_decomposition_determinant.measure_minkowski_constructions

open normed_smul_metric_space
namespace mirror_pair_structure
variable {R : ultrafilter_growth_data} (S : mirror_pair_structure R)
private theorem pointwise_relation_preserved_under_column_map {w w' : Fin 3 → S.bounded_lattice_approximation} (h : ∀ v, S.witt_congruence_pair (w v) (w' v)) :
    S.witt_congruence_pair (fun p => reduction_mod_p_construction S.A p.2 (w · p)) fun p => reduction_mod_p_construction S.A p.2 (w' · p) := by
  refine IsBigO.trans_isLittleO (g := fun p => ∑ v, dist (w v p) (w' v p)) (.of_bound' (.of_forall fun p => ?_))
    (IsLittleO.sum (s := Finset.univ) fun v _ => h v)
  rw [Real.norm_of_nonneg dist_nonneg, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => dist_nonneg)]
  exact (lipschitz_and_norm_bound_measure_minkowski_constructions_3 (S.A.res p.2).mass p.2 injective_of_embedding (w · p) (w' · p) _).1

theorem polynomial_root_congruence_mod_p {y : Fin 3 → ℕ → S.A.M.F} (h : ∀ v, S.good_sequence_properties (y v)) :
    S.witt_congruence_pair (fun p => S.A.field_map p.2 (S.three_way_shifted_sum (y 0 p.1) (y 1 p.1) (y 2 p.1))) fun p =>
      mackey_prime_characteristic (K := AlgebraicClosure (ZMod p.2)) p.2 (projective_three_points _) (fun v => S.A.field_map p.2 (y v p.1))
        (0 : AlgebraicClosure (ZMod p.2)) := by
  refine equivalence_of_close_sections (((almost_everywhere_approximation_and_distance_bound (k := 1) (by norm_num) fun v => implies_one (h v)).2).mono fun p hp => ?_)
  convert hp using 3
  exact equals_indicator fun v => y v p.1

theorem independence_and_root_existence {Z : Fin 2 → indexed_integer_family_abbrev} {z} (one_point_weighted_sum_probabilistic_independence_bounds : R.indexed_family_independence Z z)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z 1 i + 2 * Real.log (R.J i) ≤ z 0 i) :
    ∃ (q l₁ l₂ : ℕ → ℕ) (E : _), R.zmod_equidistribution_main Z E ∧
      (∀ᶠ i in (R.U : Filter ℕ), l₁ i ≠ l₂ i ∧ R.J i * (2 * R.P₀ i) ^ R.n ≤ q i ∧
        (q i : ℝ) ≤ R.J i * (2 * R.P₀ i) ^ R.n + 3) ∧
      (∀ᶠ p in R.density_zero_filter_primes, Indep (fun ω α => E p α ω) (probabilistic_independence_bounds.pair_height_add (index_map_apply (q p.1) (l₁ p.1)) (index_map_apply (q p.1) (l₂ p.1)))) ∧
      S.witt_congruence_pair (fun p => mackey_prime_characteristic (K := AlgebraicClosure (ZMod p.2)) p.2 (projective_three_points _)
          (fun v => zeta_eval_triple (S.ζ p) (E p) v ⊞₂ shifted_value (S.A.res p.2) (S.lam p.1) (q p.1) (l₁ p.1) (l₂ p.1) v)
          (0 : AlgebraicClosure (ZMod p.2)))
        (fun p => mackey_prime_characteristic (K := AlgebraicClosure (ZMod p.2)) p.2 (projective_three_points _) (zeta_eval_triple (S.ζ p) (E p))
          (0 : AlgebraicClosure (ZMod p.2)) ⊞₂ combined_index_element (S.A.res p.2) (S.lam p.1) (q p.1) (l₁ p.1) (l₂ p.1)) := by
  obtain ⟨E, hE⟩ := ultrafilter_growth_data.v_mod_p_reduction one_point_weighted_sum_probabilistic_independence_bounds.1 one_point_weighted_sum_probabilistic_independence_bounds.rel_implies_rel
  obtain ⟨weierstrass_period_bounds, hIE⟩ := hE.exists_disjoint_pair
  choose q odd hq using fun i => exists_odd_nat_bound (R.J i * (2 * R.P₀ i) ^ R.n)
  choose Iy h_eq_integral_divisor using fun v i => ((S.rep_satisfies_relation (S.integer_cast_bound_at_level Z v)).1.fin i).exists_index_set
  let I i := weierstrass_period_bounds i ∪ Finset.univ.biUnion fun v => Iy v i
  choose l₁ l₂ kernel_nonzero hd using fun i => exists_disjoint_pair (q i) (I i)
  have pos : ∀ᶠ i in (R.U : Filter ℕ), 0 < R.J i * (2 * R.P₀ i) ^ R.n :=
    (R.tendsto_R_J_atTop.eventually_gt_atTop 0).mono fun i h =>
      mul_pos h (pow_pos (mul_pos two_pos (Nat.cast_pos.2 (Nat.ceil_pos.2 (pow_pos h 10)))) _)
  have hq' := pos.mono fun i h => hq i h
  have mod : S.cell_lifting_data q l₁ l₂ (11 * R.n + 2) := ⟨by positivity, by
    filter_upwards [hq', ultrafilter_growth_data.log_bound_from_growth (hq'.mono fun i h => h.2.2), S.eventually_log_J_sandwich] with i h hl is_homogeneous_2
    exact ⟨h.1, odd i, kernel_nonzero i, hl.trans (mul_le_mul_of_nonneg_left is_homogeneous_2.1 (by positivity))⟩⟩
  refine ⟨q, l₁, l₂, E, hE, hq'.mono fun i h => ⟨kernel_nonzero i, h.2⟩, ?_, ?_⟩
  · filter_upwards [hIE] with p hp
    exact probabilistic_independence_bounds.indep_of_disjoint_index_sets hp span_depends_on
      ((hd p.1).mono_left Finset.subset_union_left)
  · exact mod.scaled_cardinality (y := fun v => S.rep (S.integer_cast_bound_at_level Z v)) (fun v => (S.rep_satisfies_relation _).1) hd
      (fun i v => h_eq_integral_divisor v i (I i) ((Finset.subset_biUnion_of_mem (fun v => Iy v i) (Finset.mem_univ v)).trans
        Finset.subset_union_right))
      fun v => S.s_evaluation one_point_weighted_sum_probabilistic_independence_bounds hz hE v

theorem tendsto_normalized_root_count {Z : Fin 2 → indexed_integer_family_abbrev} {z} (one_point_weighted_sum_probabilistic_independence_bounds : R.indexed_family_independence Z z)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z 1 i + 2 * Real.log (R.J i) ≤ z 0 i) {E} (hE : R.zmod_equidistribution_main Z E) :
    Tendsto (fun p : ℕ × Nat.Primes => normed_smul_metric_space.p_adic_norm_formula (mackey_prime_characteristic (K := AlgebraicClosure (ZMod p.2)) p.2 (projective_three_points _)
        (zeta_eval_triple (S.ζ p) (E p)) (0 : AlgebraicClosure (ZMod p.2))) / S.lam p.1) R.density_zero_filter_primes
      (𝓝 (S.separable_element (S.choose_bounded_ideal_data.ζ 1 (Z 0)) (S.choose_bounded_ideal_data.ζ 1 (Z 0 + Z 1)) (S.choose_bounded_ideal_data.ζ 1 (Z 1)))) := by
  have rep := fun v => S.rep_satisfies_relation (S.integer_cast_bound_at_level Z v)
  have lim : Tendsto (fun p : ℕ × Nat.Primes => normed_smul_metric_space.p_adic_norm_formula (S.A.field_map p.2 (S.three_way_shifted_sum (S.rep (S.integer_cast_bound_at_level Z 0) p.1)
      (S.rep (S.integer_cast_bound_at_level Z 1) p.1) (S.rep (S.integer_cast_bound_at_level Z 2) p.1))) / S.lam p.1) R.density_zero_filter_primes
      (𝓝 (S.separable_element (S.integer_cast_bound_at_level Z 0) (S.integer_cast_bound_at_level Z 1) (S.integer_cast_bound_at_level Z 2))) :=
    ((S.triple_limit_convergence (rep 0) (rep 1) (rep 2)).comp R.fst_tendsto_ultrafilter_limit_independence_3).congr fun p => by
      simp only [Function.comp_apply, matroid_structure_entropy_decomposition_determinant_3.map_preserves_lattice_configuration_box_element_4]
  exact ((S.polynomial_root_congruence_mod_p (y := fun v => S.rep (S.integer_cast_bound_at_level Z v)) fun v => (rep v).1).trans
    (S.pointwise_relation_preserved_under_column_map fun v => S.s_evaluation one_point_weighted_sum_probabilistic_independence_bounds hz hE v)).tendsto_norm_smul_seq lim

theorem main_inequality_bound_witness_weighted_valuation (hn : 0 < R.n) : ∀ (Z : Fin 2 → indexed_integer_family_abbrev) z, R.indexed_family_independence Z z → (∀ α, 0 < R.weight_function_sieve_bilinear_intersection_axioms (z α)) →
    (∀ᶠ i in (R.U : Filter ℕ), z 1 i + 2 * Real.log (R.J i) ≤ z 0 i) →
    (2 * S.κ - 3 / 2 * S.κ₁) * R.n ≤ √(R.n * S.κ) * (2 * √(Real.log 2) + 2 * √(5 * (R.n * S.κ) -
      S.separable_element (S.choose_bounded_ideal_data.ζ 1 (Z 0)) (S.choose_bounded_ideal_data.ζ 1 (Z 0 + Z 1)) (S.choose_bounded_ideal_data.ζ 1 (Z 1)) ^ 2)) := by
  intro Z z one_point_weighted_sum_probabilistic_independence_bounds _ hz
  obtain ⟨q, l₁, l₂, E, hE, hq, hi, Z_satisfies_relation⟩ := S.independence_and_root_existence one_point_weighted_sum_probabilistic_independence_bounds hz
  set h0 : S.bounded_lattice_approximation := fun p => mackey_prime_characteristic (K := AlgebraicClosure (ZMod p.2)) p.2 (projective_three_points _) (zeta_eval_triple (S.ζ p) (E p))
    (0 : AlgebraicClosure (ZMod p.2))
  set fs : S.bounded_lattice_approximation := fun p => combined_index_element (S.A.res p.2) (S.lam p.1) (q p.1) (l₁ p.1) (l₂ p.1)
  set e : ℕ × Nat.Primes → ℝ := fun p => dist (mackey_prime_characteristic (K := AlgebraicClosure (ZMod p.2)) p.2 (projective_three_points _)
    (fun v => zeta_eval_triple (S.ζ p) (E p) v ⊞₂ shifted_value (S.A.res p.2) (S.lam p.1) (q p.1) (l₁ p.1) (l₂ p.1) v)
    (0 : AlgebraicClosure (ZMod p.2))) (h0 p ⊞₂ fs p)
  set N : ℕ × Nat.Primes → ℝ := fun p => normed_smul_metric_space.p_adic_norm_formula (h0 p)
  set g : ℕ × Nat.Primes → ℝ := fun p => √(1 / R.trace_norm_weight p.1)
  set k : ℕ × Nat.Primes → ℝ := fun p => S.iterate_f_bound p.1 / (S.lam p.1 : ℝ) ^ 2
  have tower_one_lower_bound := R.fst_tendsto_ultrafilter_limit_independence_3.eventually ((hq.and (R.tendsto_R_J_atTop.eventually_ge_atTop 2)).and
    ((S.bound_on_exponential_sum (by positivity) (ultrafilter_growth_data.log_bound_from_growth (hq.mono fun i h => h.2.2))).and
      (S.tendsto_lam_atTop.eventually_gt_atTop 0)))
  have ev : ∀ᶠ p in R.density_zero_filter_primes, (2 * k p - 3 / 2 * (S.mirror_seq p.1 / S.lam p.1)) * R.n ≤ √(R.n * k p) *
      (2 * √(Real.log 2) + 2 * (e p / S.lam p.1 + √(5 * (R.n * k p) - (N p / S.lam p.1) ^ 2))) +
      30 * (g p * √(R.n * k p) + g p) := by
    filter_upwards [S.property_row_ops_weighted_comb, hE.1, hi, tower_one_lower_bound, tendsto_comap.eventually R.second_component_in_ultrafilter_limit_independence]
      with p hζ hu hind ⟨⟨⟨kernel_nonzero, kernel_nonzero_2, _⟩, delta_eq_difference⟩, ⟨triple_y_one_one_y_inv, fL⟩, lp⟩ holds_for_small_eta
    have nat_poly_bound_growth_bound_predicates := (R.shifted_submodule_membership holds_for_small_eta (by linarith)).2.2.2
    have pow : ((p.2 : ℕ) : ℝ) ^ R.n ≤ (2 * R.P₀ p.1) ^ R.n := by gcongr; exact_mod_cast nat_poly_bound_growth_bound_predicates
    have one : (1 : ℝ) ≤ (2 * R.P₀ p.1) ^ R.n :=
      one_le_pow₀ (by exact_mod_cast (p.2.2.two_le.trans nat_poly_bound_growth_bound_predicates).trans' (by norm_num))
    have norm_inv_two_rat_le_one : 2 ≤ q p.1 := by exact_mod_cast delta_eq_difference.trans ((le_mul_of_one_le_right (by linarith) one).trans kernel_nonzero_2)
    have hε : ((p.2 : ℕ) : ℝ) ^ R.n ≤ 1 / R.J p.1 * q p.1 := by
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by linarith)]
      nlinarith
    have key := main_lower_bound_on_zeta_gap hζ hu norm_inv_two_rat_le_one kernel_nonzero hind hε (one_div_le_one_div_of_le (by norm_num) delta_eq_difference) le_rfl
    have hP := main_lemma_truncated hζ hu
    dsimp only at hP
    have submodule_map_sum_elim_zero := scaled_inequality_transfer (l := ((S.lam p.1 : ℝ≥0) : ℝ)) (e := e p) (N := N p) (by exact_mod_cast lp) triple_y_one_one_y_inv fL
      (key.trans (by
        gcongr
        calc _ ≤ e p + dist (h0 p ⊞₂ fs p) (zeta_eval_pair (S.ζ p) (E p) ⊞₂ fs p) := dist_triangle _ _ _
          _ ≤ e p + dist (h0 p) (zeta_eval_pair (S.ζ p) (E p)) := by
            gcongr
            exact (shift_preserves_distance_orthogonal_shift_algebra _ _ _ _).trans_eq (by rw [dist_self, add_zero])
          _ ≤ _ := by gcongr; exact (le_abs_self _).trans (Real.abs_le_sqrt hP)))
    simpa only [NNReal.coe_natCast] using submodule_map_sum_elim_zero
  have kl : Tendsto k R.density_zero_filter_primes (𝓝 S.κ) := S.deriv_val_tendsto.comp R.fst_tendsto_ultrafilter_limit_independence_3
  have shifted_finsupp_construction : Tendsto g R.density_zero_filter_primes (𝓝 0) := R.sqrt_inv_tendsto_zero_witness_weighted_valuation_3.comp R.fst_tendsto_ultrafilter_limit_independence_3
  have sq := (kl.const_mul (R.n : ℝ)).sqrt
  have lhs := ((kl.const_mul 2).sub ((S.ratio_tendsto.comp R.fst_tendsto_ultrafilter_limit_independence_3).const_mul (3 / 2))).mul_const (R.n : ℝ)
  have rhs := (sq.mul ((tendsto_const_nhds (x := 2 * √(Real.log 2))).add ((Z_satisfies_relation.tendsto_div_nhds_zero.add
    ((((kl.const_mul (R.n : ℝ)).const_mul 5).sub ((S.tendsto_normalized_root_count one_point_weighted_sum_probabilistic_independence_bounds hz hE).pow 2)).sqrt)).const_mul 2))).add
    (((shifted_finsupp_construction.mul sq).add shifted_finsupp_construction).const_mul 30)
  simpa only [zero_add, zero_mul, add_zero, mul_zero] using le_of_tendsto_of_tendsto lhs rhs ev
end mirror_pair_structure

end entropy_decomposition_determinant.measure_minkowski_constructions
