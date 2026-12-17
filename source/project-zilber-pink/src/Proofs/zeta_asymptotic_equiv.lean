module
public import Proofs.asymptotic_low_rank_witness
public import Proofs.prime_filter_tendsto
public import Proofs.zeta_projection_bounds
import Proofs.asymptotic_big_o_bounds
import Proofs.sub_unit_predicate_lattice

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace entropy_decomposition_determinant.measure_minkowski_constructions.zeta_function_truncation
open normed_smul_metric_space
variable {R : ultrafilter_growth_data} {S : mirror_pair_structure R} {σ : Type} [Fintype σ] [DecidableEq σ]

private theorem approx_eq_implies {w w' : S.bounded_lattice_approximation} {e : ℕ × Nat.Primes →
    ℝ} (he : e =o[R.density_zero_filter_primes] fun p => (S.lam p.1 : ℝ))
    (h : ∀ᶠ p in R.density_zero_filter_primes, dist (w p) (w' p) ≤ e p) : S.witt_congruence_pair w w' := by
  refine isLittleO_iff.2 fun c hc => ?_
  filter_upwards [h, isLittleO_iff.1 he hc] with p hp hp'
  rw [Real.norm_of_nonneg dist_nonneg]
  exact hp.trans ((Real.le_norm_self _).trans hp')

theorem lift_additive_approximation {w₁ w₂ v₁ v₂ : S.bounded_lattice_approximation} (h : S.witt_congruence_pair w₁ w₂) (h' : S.witt_congruence_pair v₁ v₂) :
    S.witt_congruence_pair (fun p => w₁ p ⊞₂ v₁ p) fun p => w₂ p ⊞₂ v₂ p :=
  approx_eq_implies (IsLittleO.add h h') (.of_forall fun _ => shift_preserves_distance_orthogonal_shift_algebra _ _ _ _)

theorem equiv_zeta_same_param {Z : Unit → indexed_integer_family_abbrev} {E E'} (h : R.zmod_equidistribution_main Z E) (h' : R.zmod_equidistribution_main Z E') (a) :
    S.witt_congruence_pair (fun p => S.ζ p (E p) a) fun p => S.ζ p (E' p) a := by
  have lim := ((difference_of_solutions_tendsto_zero h h').sqrt.const_mul (4 * ∑ j, (a ((), j) : ℝ)))
  rw [Real.sqrt_zero, mul_zero] at lim
  refine approx_eq_implies (((isLittleO_one_iff ℝ).2 lim).mul_isBigO (isBigO_refl (fun p => (S.lam p.1 :
      ℝ)) _)
    |>.congr_right fun _ => one_mul _) ?_
  filter_upwards [S.property_row_ops_weighted_comb, h.1, h'.1] with p hz u u'
  refine (hz.mod (E p ()) (E' p ()) a (equidistributed_constant_extension u) (equidistributed_constant_extension u')).trans_eq ?_
  push_cast
  ring

variable {E : ∀ p : ℕ × Nat.Primes, σ → saturation_set → ZMod ((p.2 : ℕ) ^ R.n)}

theorem zeta_covariance_limit (hE : ∀ᶠ p in R.density_zero_filter_primes, proper_analytic_action_data fun ω α => E p α ω) (a b) :
    Tendsto (fun p => normed_smul_metric_space.fin_sum_inclusion (S.ζ p (E p) a) (S.ζ p (E p) b) / (S.lam p.1 : ℝ) ^ 2) R.density_zero_filter_primes
      (𝓝 (∑ x, ∑ y, (a x : ℝ) * inner_product_of_Z_up σ R.n S.κ x y * b y)) := by
  have sum (κ : ℝ) : ∑ x, ∑ y, (a x : ℝ) * inner_product_of_Z_up σ R.n κ x y * b y =
      (∑ x, ∑ y, (a x : ℝ) * inner_product_of_Z_up σ R.n 1 x y * b y) * κ := by
    simp_rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [iterated_sum_expansion σ R.n κ x y]
    ring
  rw [sum S.κ]
  refine ((S.deriv_val_tendsto.comp R.fst_tendsto_ultrafilter_limit_independence_3).const_mul _).congr' ?_
  filter_upwards [S.property_row_ops_weighted_comb, hE] with p hz u
  rw [Function.comp_apply, hz.gram _ a b u, sum (S.iterate_f_bound p.1), mul_div_assoc]

theorem lam_pos_parameter_bounds_inequalities : ∀ᶠ p in R.density_zero_filter_primes, (0 : ℝ) < S.lam p.1 :=
  ((asymptotic_bounds_and_scaling.lam_tendsto_atTop_asymptotic_bounds_and_scaling S).comp R.fst_tendsto_ultrafilter_limit_independence_3).eventually_gt_atTop 0

theorem zeta_norm_big_o_lam (hE : ∀ᶠ p in R.density_zero_filter_primes, proper_analytic_action_data fun ω α => E p α ω) (a) :
    ∃ c : ℝ, ∀ᶠ p in R.density_zero_filter_primes, normed_smul_metric_space.p_adic_norm_formula (S.ζ p (E p) a) ≤ c * S.lam p.1 := by
  set L := ∑ x, ∑ y, (a x : ℝ) * inner_product_of_Z_up σ R.n S.κ x y * a y
  refine ⟨√(L + 1), ?_⟩
  filter_upwards [(zeta_covariance_limit hE a a).eventually (gt_mem_nhds (lt_add_one L)), lam_pos_parameter_bounds_inequalities (S :=
      S)]
    with p hp pos
  rw [div_lt_iff₀ (pow_pos pos 2), normed_smul_metric_space.fin_sum_inclusion, dist_self] at hp
  have one : 0 ≤ L + 1 := by nlinarith [sq_nonneg (normed_smul_metric_space.p_adic_norm_formula (S.ζ p (E p) a)), pow_pos pos 2]
  refine (pow_le_pow_iff_left₀ (normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 _) (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, Real.sq_sqrt one]
  linarith

theorem endo_factors_through_coeff {y : ℕ → S.A.M.F} (adm : S.good_sequence_properties y) (hE : ∀ᶠ p in R.density_zero_filter_primes,
    proper_analytic_action_data fun ω α => E p α ω) {a}
    (Z_satisfies_relation : S.witt_congruence_pair (fun p => S.A.field_map p.2 (y p.1)) fun p => S.ζ p (E p) a) : ∃ x : S.X,
        S.structure_lt_m y x.1 := by
  obtain ⟨c, hc⟩ := zeta_norm_big_o_lam (S := S) hE a
  have close (ε : ℝ) (hε : 0 < ε) := exists_prime_factor_with_small_place (hc.and ((isLittleO_iff.1 Z_satisfies_relation hε).and
    ((lam_pos_parameter_bounds_inequalities (S := S)).and (S.property_row_ops_weighted_comb.and hE))))
  obtain ⟨x, rep⟩ := adm.tov_nonempty ⟨c + 1, (close 1 one_pos).mono fun i ⟨P, hn, hd, _⟩ => by
    rw [← matroid_structure_entropy_decomposition_determinant_3.map_preserves_lattice_configuration_box_element_4 P, add_mul, one_mul]
    rw [Real.norm_of_nonneg dist_nonneg, Real.norm_of_nonneg (Nat.cast_nonneg _), one_mul] at hd
    exact (dist_triangle _ (S.ζ (i, P) (E (i, P)) a) 0).trans (by unfold normed_smul_metric_space.p_adic_norm_formula at hn; linarith)⟩
  refine ⟨⟨x, rep.to_witness fun ε hε => ?_⟩, rep⟩
  set A : ℝ≥0 := (4 * c ^ 2 / ε).toNNReal + 1
  have hA : (0 : ℝ) < A := by positivity
  have tower_one_lower_bound : 2 * c ^ 2 / A ≤ ε / 2 := by
    have : 4 * c ^ 2 / ε ≤ A := by
      simp only [A, NNReal.coe_add, NNReal.coe_one, Real.coe_toNNReal']
      linarith [le_max_left (4 * c ^ 2 / ε) 0]
    rw [div_le_iff₀ hε] at this
    rw [div_le_iff₀ hA]
    linarith
  refine ⟨A, (close (ε / 4) (by positivity)).mono fun i ⟨P, hn, hd, pos, hz, u⟩ => ?_⟩
  rw [Real.norm_of_nonneg dist_nonneg, Real.norm_of_nonneg pos.le] at hd
  rw [step_function_structure_entropy_decomposition_determinant.dist_truncation_invariant_orthogonal_pair_lattice_steps (matroid_structure_entropy_decomposition_determinant_3.map_preserves_lattice_configuration_box_element_2 P (y i)).symm]
  have tail := dist_bound_via_scaled_average hz u a (A := A) (t :=
      S.lam i) (by exact_mod_cast hA) (by exact_mod_cast pos)
    (by rw [NNReal.coe_natCast]; exact hn)
  rw [NNReal.coe_natCast] at tail
  have := mul_le_mul_of_nonneg_right tower_one_lower_bound pos.le
  linarith [projection_triangle_inequality_zeta_function_truncation (S.A.field_map P (y i)) (S.ζ (i, P) (E (i, P)) a) (A * S.lam i)]

end entropy_decomposition_determinant.measure_minkowski_constructions.zeta_function_truncation
