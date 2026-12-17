module

public import Proofs.asymptotic_closeness_valuation
public import Proofs.zeta_function_truncation
public import Proofs.zeta_truncation_bound
import Proofs.ultrafilter_asymptotic_scaling
import Proofs.orthogonal_pair_congruence

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace entropy_decomposition_determinant.measure_minkowski_constructions.zeta_function_truncation
open normed_smul_metric_space
variable {R : ultrafilter_growth_data} {S : mirror_pair_structure R} {σ : Type} [Fintype σ] [DecidableEq σ]

theorem lift_box_private_bound {w₁ w₂ v₁ v₂ : S.bounded_lattice_approximation} (h : S.witt_congruence_pair w₁ w₂) (h' : S.witt_congruence_pair v₁ v₂) :
    S.witt_congruence_pair (fun p => w₁ p ⊞₂ v₁ p) fun p => w₂ p ⊞₂ v₂ p :=
  IsBigO.trans_isLittleO (.of_bound' (.of_forall fun _ =>
    (Real.norm_of_nonneg dist_nonneg).trans_le ((normed_smul_metric_space.shift_isometry _ _ _ _).trans (le_abs_self _)))) (h.add h')

theorem zeta_function_relation {Z : Unit → indexed_integer_family_abbrev} {E E'} (h : R.zmod_equidistribution_main Z E) (h' : R.zmod_equidistribution_main Z E') (a) :
    S.witt_congruence_pair (fun p => S.ζ p (E p) a) fun p => S.ζ p (E' p) a := by
  have root : (fun p => √(probabilistic_independence_bounds.H fun ω => E p () ω - E' p () ω)) =o[R.density_zero_filter_primes] fun _ => (1 : ℝ) :=
    (isLittleO_one_iff ℝ).2 (by simpa using (difference_of_two_solutions_tends_zero h h').sqrt)
  have bound := ((isBigO_refl (fun p : ℕ × Nat.Primes => (S.lam p.1 : ℝ)) R.density_zero_filter_primes).const_mul_left
    (4 * ∑ j, a ((), j) : ℝ≥0)).mul_isLittleO root
  refine IsBigO.trans_isLittleO (.of_bound' ?_) (by simpa only [mul_one] using bound)
  filter_upwards [S.weighted_sum_is_homomorphism, h.1, h'.1] with p hζ hE h_k_exists
  refine (Real.norm_of_nonneg dist_nonneg).trans_le (le_trans ?_ (le_abs_self _))
  refine (hζ.mod _ _ a (indep_fun_unit hE) (indep_fun_unit h_k_exists)).trans_eq ?_
  push_cast
  ring

variable {E : ∀ p : ℕ × Nat.Primes, σ → product_finite_type → ZMod ((p.2 : ℕ) ^ R.n)}

theorem zeta_ratio_tendsto (hE : ∀ᶠ p in R.density_zero_filter_primes, uniform_random_variable fun ω α => E p α ω) (a b) :
    Tendsto (fun p => normed_smul_metric_space.inner_product_form (S.ζ p (E p) a) (S.ζ p (E p) b) / (S.lam p.1 : ℝ) ^ 2) R.density_zero_filter_primes
      (𝓝 (∑ x, ∑ y, (a x : ℝ) * inner_product_of_up_maps_formula σ R.n S.κ x y * b y)) := by
  have factor : ∀ κ : ℝ, ∑ x, ∑ y, (a x : ℝ) * inner_product_of_up_maps_formula σ R.n κ x y * b y =
      (∑ x, ∑ y, (a x : ℝ) * inner_product_of_up_maps_formula σ R.n 1 x y * b y) * κ := fun κ => by
    simp only [Finset.sum_mul, scaling_zeta_function_truncation σ R.n κ]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  rw [factor]
  refine ((S.deriv_val_tendsto.comp R.fst_tendsto_ultrafilter_nat).const_mul _).congr' ?_
  filter_upwards [S.weighted_sum_is_homomorphism, hE] with p hζ hp
  rw [hζ.gram _ a b hp, factor (S.derivation_value_valuation_bound p.1), mul_div_assoc, Function.comp_apply]

theorem sieve_lambda_positive : ∀ᶠ p in R.density_zero_filter_primes, (0 : ℝ) < S.lam p.1 :=
  (R.fst_tendsto_ultrafilter_nat.eventually (asymptotic_bounds_and_scaling.lam_eventually_at_least_one_witness_weighted_valuation S)).mono fun _ h => one_pos.trans_le h

theorem zeta_bounded_by_lambda (hE : ∀ᶠ p in R.density_zero_filter_primes, uniform_random_variable fun ω α => E p α ω) (a) :
    ∃ c : ℝ, ∀ᶠ p in R.density_zero_filter_primes, normed_smul_metric_space.norm_from_origin (S.ζ p (E p) a) ≤ c * S.lam p.1 := by
  refine ⟨√(∑ x, ∑ y, (a x : ℝ) * inner_product_of_up_maps_formula σ R.n S.κ x y * a y + 1), ?_⟩
  filter_upwards [(zeta_ratio_tendsto hE a a).eventually_le_const (lt_add_one _), sieve_lambda_positive (S := S)] with p hp pos
  rw [normed_smul_metric_space.inner_self_eq_norm_sq_normed_cone_structure_2, ← div_pow] at hp
  exact (div_le_iff₀ pos).1 (Real.le_sqrt_of_sq_le hp)

theorem admissible_sequence_has_limit {y : ℕ → S.A.M.F} (adm : S.good_sequence_properties y) (hE : ∀ᶠ p in R.density_zero_filter_primes, uniform_random_variable fun ω α => E p α ω) {a}
    (of_target : S.witt_congruence_pair (fun p => S.A.res_functorial_map p.2 (y p.1)) fun p => S.ζ p (E p) a) : ∃ x : S.X, S.homogeneous_eval_membership_relation y x.1 := by
  obtain ⟨c, hc⟩ := zeta_bounded_by_lambda (S := S) hE a
  obtain ⟨x, rep⟩ := adm.Lp_has_measurable_rep ⟨1 + c, by
    filter_upwards [filter_lift_exists_prime_zeta_function_truncation_2 (hc.and (of_target.def one_pos))] with i ⟨P, h₁, h₂⟩
    rw [Real.norm_of_nonneg dist_nonneg, Real.norm_natCast] at h₂
    rw [← adelic_structure.map_preserves_lattice_configuration_box_element_4 P, add_mul]
    exact (dist_triangle _ _ _).trans (add_le_add h₂ h₁)⟩
  refine ⟨⟨x, rep.chain_from_atTop_convergence fun ε hε => ?_⟩, rep⟩
  obtain ⟨A, hA⟩ := exists_nat_gt (2 * c ^ 2 / (ε / 3))
  have pos : (0 : ℝ) < A := lt_of_le_of_lt (by positivity) hA
  have small : 2 * c ^ 2 / A ≤ ε / 3 := by
    rw [div_lt_iff₀ (by positivity)] at hA
    rw [div_le_iff₀ pos]
    linarith
  refine ⟨A, ?_⟩
  filter_upwards [filter_lift_exists_prime_zeta_function_truncation_2 ((S.weighted_sum_is_homomorphism.and hE).and
    ((hc.and (of_target.def (show 0 < ε / 3 by positivity))).and (sieve_lambda_positive (S := S))))] with i ⟨P, ⟨hζ, hu⟩, ⟨h₁, h₂⟩, h₃⟩
  rw [Real.norm_of_nonneg dist_nonneg, Real.norm_natCast] at h₂
  have tail := zeta_truncation_bound hζ hu a (A := A) (t := S.lam i) (by exact_mod_cast pos) (by exact_mod_cast h₃) h₁
  have move := dist_truncation_bound_zeta_function_truncation (S.A.res_functorial_map P (y i)) (S.ζ (i, P) (E (i, P)) a) (A * S.lam i)
  rw [step_function_structure_entropy_decomposition_determinant.dist_truncation_invariant_orthogonal_pair_lattice_steps (adelic_structure.map_preserves_lattice_configuration_box_element_2 P (y i))] at move
  have := mul_le_mul_of_nonneg_right small h₃.le
  push_cast at tail
  linarith

end entropy_decomposition_determinant.measure_minkowski_constructions.zeta_function_truncation
