module

public import Proofs.busemann_bilinear_form
import Proofs.lattice_step_functions

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace entropy_decomposition_determinant.measure_minkowski_constructions.busemann_bundle_construction
open mirror_pair_structure (support_function_set)

def log_base_ratio (m : ℕ) (ℓ : Nat.Primes) : ℝ := Real.log ℓ / Real.log m

theorem weight_nonnegativity_busemann_bundle_construction (m : ℕ) (ℓ : Nat.Primes) : 0 ≤ log_base_ratio m ℓ := by
  unfold log_base_ratio; positivity
theorem factorization_pos_of_mem {m : ℕ} (ℓ : support_function_set m) : (0 : ℝ) < m.factorization ℓ.1 := 
  Nat.cast_pos.2 (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1
    ((Nat.support_factorization m).symm ▸ Finset.mem_subtype.1 ℓ.2)))
theorem weight_positive_for_prime_divisor {m : ℕ} (ℓ : support_function_set m) : 0 < log_base_ratio m ℓ.1 := 
  div_pos (Real.log_pos (Nat.one_lt_cast.2 ℓ.1.2.one_lt)) (Real.log_pos (Nat.one_lt_cast.2
    (ℓ.1.2.one_lt.trans_le (Nat.le_of_mem_primeFactors (Finset.mem_subtype.1 ℓ.2)))))
theorem weight_factorization_sum_equals_one {m : ℕ} (hm : 2 ≤ m) :
    ∑ ℓ : support_function_set m, log_base_ratio m ℓ.1 * m.factorization ℓ.1 = 1 := by
  simp only [log_base_ratio, div_mul_eq_mul_div, mul_comm (Real.log _), ← Finset.sum_div,
    div_eq_one_iff_eq (Real.log_pos (Nat.one_lt_cast.2 hm)).ne']
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization,
    Finset.sum_coe_sort (support_function_set m) fun ℓ : Nat.Primes => (m.factorization ℓ : ℝ) * Real.log ℓ,
    mirror_pair_structure.support_function_set]
  exact (Finset.sum_subtype_eq_sum_filter fun p => (m.factorization p : ℝ) * Real.log p).trans
    (by rw [Finset.filter_true_of_mem fun p => Nat.prime_of_mem_primeFactors])
def scaling {m : ℕ} (ℓ : support_function_set m) : {c : ℝ // 0 < c} :=
  ⟨√(log_base_ratio m ℓ.1 / m.factorization ℓ.1), Real.sqrt_pos.2 (div_pos (weight_positive_for_prime_divisor ℓ) (factorization_pos_of_mem ℓ))⟩

variable (A : matroid_structure_entropy_decomposition_determinant_3)
abbrev zero_subtype (ℓ : Nat.Primes) : Type := {n ∈ (A.pl ℓ).B | (A.pl ℓ).atom_2 n = 0}
instance (ℓ : Nat.Primes) : katet_metric_space (zero_subtype A ℓ) := (A.pl ℓ).level_set_zero_is_nonempty.L_is_katet_metric_space
def weighted_l2_product_space (m : ℕ) : Type := PiLp 2 fun ℓ : support_function_set m => scaled_metric_space (scaling ℓ) (zero_subtype A ℓ.1)
instance (m : ℕ) : MetricSpace (weighted_l2_product_space A m) :=
  inferInstanceAs (MetricSpace (PiLp 2 fun ℓ : support_function_set m => scaled_metric_space (scaling ℓ) (zero_subtype A ℓ.1)))
instance (m : ℕ) : katet_metric_space (weighted_l2_product_space A m) :=
  inferInstanceAs (katet_metric_space (PiLp 2 fun ℓ : support_function_set m => scaled_metric_space (scaling ℓ) (zero_subtype A ℓ.1)))

namespace weighted_l2_product_space
variable {A} {m : ℕ}
def submodule_finite_support_basis (p : weighted_l2_product_space A m) (ℓ : support_function_set m) : A.X ℓ.1 := (show zero_subtype A ℓ.1 from WithLp.ofLp p ℓ).1
theorem polynomial_evaluation_vanishes (p : weighted_l2_product_space A m) (ℓ : support_function_set m) : (A.pl ℓ.1).atom_2 (p.submodule_finite_support_basis ℓ) = 0 := 
  (show zero_subtype A ℓ.1 from WithLp.ofLp p ℓ).2.2
theorem zero_set_membership {ℓ : Nat.Primes} {n : A.X ℓ} (h : (A.pl ℓ).atom_2 n = 0) :
    n ∈ {n ∈ (A.pl ℓ).B | (A.pl ℓ).atom_2 n = 0} := 
  ⟨A.ball_univ ℓ ▸ Set.mem_univ n, h⟩
def mk (n : ∀ ℓ : support_function_set m, A.X ℓ.1) (h : ∀ ℓ, (A.pl ℓ.1).atom_2 (n ℓ) = 0) : weighted_l2_product_space A m :=
  WithLp.toLp 2 fun ℓ => (⟨n ℓ, zero_set_membership (h ℓ)⟩ : zero_subtype A ℓ.1)
@[simp] theorem mk_coord_apply_x (n : ∀ ℓ : support_function_set m, A.X ℓ.1) (h) (ℓ : support_function_set m) :
    (mk n h).submodule_finite_support_basis ℓ = n ℓ := rfl
theorem ext {p q : weighted_l2_product_space A m} (h : ∀ ℓ, p.submodule_finite_support_basis ℓ = q.submodule_finite_support_basis ℓ) : p = q := 
  WithLp.ofLp_injective 2 (funext fun ℓ => Subtype.ext (h ℓ))
theorem integral_distance_squared_formula (p q : weighted_l2_product_space A m) :
    dist p q ^ 2 =
      ∑ ℓ : support_function_set m, log_base_ratio m ℓ.1 / m.factorization ℓ.1 * dist (p.submodule_finite_support_basis ℓ) (q.submodule_finite_support_basis ℓ) ^ 2 := by
  refine (congrArg (· ^ 2) (PiLp.dist_eq_sum (by norm_num) p q)).trans ?_
  simp only [ENNReal.toReal_ofNat, ← Real.sqrt_eq_rpow, Real.rpow_two]
  rw [Real.sq_sqrt (by positivity)]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  change (√(log_base_ratio m ℓ.1 / m.factorization ℓ.1) * dist (p.submodule_finite_support_basis ℓ) (q.submodule_finite_support_basis ℓ)) ^ 2 = _
  rw [mul_pow, Real.sq_sqrt (div_nonneg (weight_nonnegativity_busemann_bundle_construction _ _) (factorization_pos_of_mem ℓ).le)]
theorem segment_coord (p q : weighted_l2_product_space A m) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (ℓ : support_function_set m) :
    (katet_metric_space.to_transfer_data p q t).submodule_finite_support_basis ℓ = katet_metric_space.to_transfer_data (p.submodule_finite_support_basis ℓ) (q.submodule_finite_support_basis ℓ) t := 
  (congrArg Subtype.val (katet_metric_space.midpoint_piLp2_componentwise_convex_geometry_busemann_3 p q ht ℓ)).trans
    ((congrArg Subtype.val (katet_metric_space.midpoint_scaled_metric_unchanged (scaling ℓ)
      (show zero_subtype A ℓ.1 from WithLp.ofLp p ℓ) (WithLp.ofLp q ℓ) ht)).trans
      ((A.pl ℓ.1).level_set_zero_is_nonempty.geodesic_in_subtype_eq_geodesic _ _ ht))
theorem box_distance_bound (hm : 2 ≤ m) (p q : weighted_l2_product_space A m) :
    ∑ ℓ : support_function_set m, log_base_ratio m ℓ.1 * dist (p.submodule_finite_support_basis ℓ) (q.submodule_finite_support_basis ℓ) ≤ dist p q := by
  refine le_of_pow_le_pow_left₀ two_ne_zero dist_nonneg ?_
  have := Finset.sq_sum_div_le_sum_sq_div Finset.univ (fun ℓ : support_function_set m =>
    log_base_ratio m ℓ.1 * dist (p.submodule_finite_support_basis ℓ) (q.submodule_finite_support_basis ℓ)) fun ℓ _ => mul_pos (weight_positive_for_prime_divisor ℓ) (factorization_pos_of_mem ℓ)
  rw [weight_factorization_sum_equals_one hm, div_one] at this
  refine this.trans_eq ((Finset.sum_congr rfl fun ℓ _ => ?_).trans (integral_distance_squared_formula p q).symm)
  field_simp [(weight_positive_for_prime_divisor ℓ).ne', (factorization_pos_of_mem ℓ).ne'] <;> ring
def map_submodule_by_linear (g : exists_renaming_subgroup) (p : weighted_l2_product_space A m) : weighted_l2_product_space A m :=
  mk (fun ℓ => g • p.submodule_finite_support_basis ℓ) fun ℓ => (A.degree_scalar_mul_add_log ℓ.1 g _).1.trans (p.polynomial_evaluation_vanishes ℓ)
theorem one_one_id (p : weighted_l2_product_space A m) : map_submodule_by_linear 1 p = p := 
  weighted_l2_product_space.ext fun ℓ => one_smul exists_renaming_subgroup (p.submodule_finite_support_basis ℓ)
theorem transitivity_of (g h : exists_renaming_subgroup) (p : weighted_l2_product_space A m) : map_submodule_by_linear (g * h) p = map_submodule_by_linear g (map_submodule_by_linear h p) := 
  weighted_l2_product_space.ext fun ℓ => mul_smul g h (p.submodule_finite_support_basis ℓ)
instance : MulAction exists_renaming_subgroup (weighted_l2_product_space A m) where
  smul := map_submodule_by_linear
  one_smul := one_one_id
  mul_smul := transitivity_of
@[simp] theorem smul_coord (g : exists_renaming_subgroup) (p : weighted_l2_product_space A m) (ℓ : support_function_set m) :
    (g • p).submodule_finite_support_basis ℓ = g • p.submodule_finite_support_basis ℓ := rfl
theorem smul_isometry_restricted_product_l2_action_3 (g : exists_renaming_subgroup) : Isometry fun p : weighted_l2_product_space A m => g • p := 
  Isometry.of_dist_eq fun p q => (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1
    (by simp only [weighted_l2_product_space.integral_distance_squared_formula, smul_coord, _root_.dist_smul])
instance : IsIsometricSMul exists_renaming_subgroup (weighted_l2_product_space A m) := ⟨smul_isometry_restricted_product_l2_action_3⟩
def lift_to_extended_index : weighted_l2_product_space A m := mk (fun _ => chain_of_boxes.o) fun ℓ => (A.pl ℓ.1).rank_zero_eq_zero
theorem smul_zero_restricted_product_l2_action (g : exists_renaming_subgroup) : g • (lift_to_extended_index : weighted_l2_product_space A m) = lift_to_extended_index := 
  weighted_l2_product_space.ext fun ℓ => (A.degree_scalar_mul_add_log ℓ.1 g chain_of_boxes.o).2
def nonunit_iff_valuation_lt_one (y : A.M.F) : weighted_l2_product_space A m :=
  mk (fun ℓ => (A.pl ℓ.1).nonunit_iff_valuation_lt_one ((m.factorization ℓ.1 : ℝ≥0) • y))
    fun ℓ => ((A.pl ℓ.1).g_lipschitz_and_bilinear_bound _ 0).2.1
def b (y : A.M.F) (p : weighted_l2_product_space A m) : ℝ := ∑ ℓ : support_function_set m, log_base_ratio m ℓ.1 * (A.pl ℓ.1).b y (p.submodule_finite_support_basis ℓ)

variable (hm : 2 ≤ m)

private theorem b_smul (ℓ : Nat.Primes) (t : ℝ≥0) (y : A.M.F) (n : A.X ℓ) :
    (A.pl ℓ).b (t • y) n = t * (A.pl ℓ).b y n := by
  rw [← (A.pl ℓ).b_scales_linearly t 0, step_function_structure_entropy_decomposition_determinant.step_zero_eq_self]
include hm in
private theorem weighted_sum_identity_restricted_product_l2_action (a : ℝ) :
    ∑ ℓ : support_function_set m, log_base_ratio m ℓ.1 / m.factorization ℓ.1 * (m.factorization ℓ.1 * a) ^ 2 = a ^ 2 := by
  rw [← one_mul (a ^ 2), ← weight_factorization_sum_equals_one hm, Finset.sum_mul]
  exact Finset.sum_congr rfl fun ℓ _ => by field_simp [(factorization_pos_of_mem ℓ).ne'] <;> ring
include hm in
private theorem is_lipschitz_continuous_lub_embedding (y y' : A.M.F) : dist (nonunit_iff_valuation_lt_one y : weighted_l2_product_space A m) (nonunit_iff_valuation_lt_one y') ≤ dist y y' := by
  refine le_of_pow_le_pow_left₀ two_ne_zero dist_nonneg ?_
  rw [weighted_l2_product_space.integral_distance_squared_formula, ← weighted_sum_identity_restricted_product_l2_action hm]
  refine Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg
    (((A.pl ℓ.1).g_lipschitz_and_bilinear_bound _ _).1.trans ?_) 2) (div_nonneg (weight_nonnegativity_busemann_bundle_construction _ _) (factorization_pos_of_mem ℓ).le)
  rw [step_function_structure_entropy_decomposition_determinant.norm_smul_orthogonal_pair_lattice_steps, step_function_structure_entropy_decomposition_determinant.norm_smul_orthogonal_pair_lattice_steps, normed_smul_metric_space.dist_smul_nnreal, NNReal.coe_natCast]
  exact mul_le_mul_of_nonneg_left (step_function_structure_entropy_decomposition_determinant.proj_dist_le_dist (A.pl ℓ.1).sub_unit_trivial y y') (factorization_pos_of_mem ℓ).le
include hm in
private theorem embed_dist_to_zero (y : A.M.F) : dist (nonunit_iff_valuation_lt_one y : weighted_l2_product_space A m) lift_to_extended_index = normed_smul_metric_space.p_adic_norm_formula y.is_rat_of := by
  refine (pow_left_inj₀ dist_nonneg (normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 _) two_ne_zero).1 ?_
  rw [weighted_l2_product_space.integral_distance_squared_formula, ← weighted_sum_identity_restricted_product_l2_action hm]
  refine Finset.sum_congr rfl fun ℓ _ => congrArg (_ * · ^ 2) (((A.pl ℓ.1).dist_projection_to_origin_eq_norm _).trans ?_)
  rw [step_function_structure_entropy_decomposition_determinant.norm_smul_orthogonal_pair_lattice_steps, normed_smul_metric_space.norm_smul_nnreal, NNReal.coe_natCast]
include hm in
private theorem bilinear_lipschitz_bound (y y' : A.M.F) (p q : weighted_l2_product_space A m) :
    (b y p - b y' p) - (b y q - b y' q) ≤ dist y y' * dist p q := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (box_distance_bound hm p q) dist_nonneg)
  simp only [b, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun ℓ _ => ?_
  nlinarith [(le_abs_self _).trans ((((A.pl ℓ.1).g_lipschitz_and_bilinear_bound y y').2.2.2.2 _ _ (p.polynomial_evaluation_vanishes ℓ)
    (q.polynomial_evaluation_vanishes ℓ)).trans (mul_le_mul_of_nonneg_right (step_function_structure_entropy_decomposition_determinant.proj_dist_le_dist (A.pl ℓ.1).sub_unit_trivial y y')
    dist_nonneg)), weight_nonnegativity_busemann_bundle_construction m ℓ.1]
include hm in
private theorem inner_product_inequality_bound (y z : A.M.F) : normed_smul_metric_space.fin_sum_inclusion y.is_rat_of z.is_rat_of ≤ b y (nonunit_iff_valuation_lt_one z : weighted_l2_product_space A m) := by
  rw [← one_mul (normed_smul_metric_space.fin_sum_inclusion y.is_rat_of z.is_rat_of), ← weight_factorization_sum_equals_one hm, Finset.sum_mul]
  refine Finset.sum_le_sum fun ℓ _ => (mul_assoc _ _ _).trans_le
    (mul_le_mul_of_nonneg_left ?_ (weight_nonnegativity_busemann_bundle_construction _ _))
  rw [← NNReal.coe_natCast, ← normed_smul_metric_space.inner_smul_right_normed_cone_structure, ← step_function_structure_entropy_decomposition_determinant.norm_smul_orthogonal_pair_lattice_steps]
  exact ((A.pl ℓ.1).inner_product_and_distance_inequality y _).1
include hm in
private theorem squared_distance_inequality (y : A.M.F) (p : weighted_l2_product_space A m) :
    dist p (nonunit_iff_valuation_lt_one y) ^ 2 ≤ dist p lift_to_extended_index ^ 2 + normed_smul_metric_space.p_adic_norm_formula y ^ 2 - 2 * b y p := by
  have := step_function_structure_entropy_decomposition_determinant.le_R (A.pl default).sub_unit_trivial y
  refine le_trans ?_
    (by nlinarith [normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 y.is_rat_of] : dist p lift_to_extended_index ^ 2 + normed_smul_metric_space.p_adic_norm_formula y.is_rat_of ^ 2 - 2 * b y p ≤ _)
  rw [weighted_l2_product_space.integral_distance_squared_formula, weighted_l2_product_space.integral_distance_squared_formula, ← weighted_sum_identity_restricted_product_l2_action hm, b, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun ℓ _ => ?_
  have := ((A.pl ℓ.1).inner_product_and_distance_inequality ((m.factorization ℓ.1 : ℝ≥0) • y) y).2 _ (p.polynomial_evaluation_vanishes ℓ)
  rw [step_function_structure_entropy_decomposition_determinant.norm_smul_orthogonal_pair_lattice_steps, normed_smul_metric_space.norm_smul_nnreal, b_smul, NNReal.coe_natCast] at this
  simp only [nonunit_iff_valuation_lt_one, lift_to_extended_index, mk_coord_apply_x]
  linear_combination mul_le_mul_of_nonneg_left this (div_nonneg (weight_nonnegativity_busemann_bundle_construction _ _) (factorization_pos_of_mem ℓ).le) -
    2 * (A.pl ℓ.1).b y (p.submodule_finite_support_basis ℓ) * div_mul_cancel₀ (log_base_ratio m ℓ.1) (factorization_pos_of_mem ℓ).ne'
private theorem and_b_equivariance (g : exists_renaming_subgroup) (y : A.M.F) : (nonunit_iff_valuation_lt_one (g • y) : weighted_l2_product_space A m) = g • nonunit_iff_valuation_lt_one y := 
  weighted_l2_product_space.ext fun ℓ => (congrArg (A.pl ℓ.1).nonunit_iff_valuation_lt_one (A.toadmissible_structure_entropy_decomposition_determinant.action_commutes_with_smul g _ y).symm).trans
    (A.and_b_equivariance ℓ.1 g _ 0 chain_of_boxes.o).1
private theorem bilinear_form_is_continuous (y : A.M.F) : katet_metric_space.midpoint_convex_function (b y : weighted_l2_product_space A m → ℝ) := by
  intro p q t ht
  simp only [b, Finset.mul_sum, ← Finset.sum_add_distrib, segment_coord p q ht]
  refine Finset.sum_le_sum fun ℓ _ => ?_
  nlinarith [(A.pl ℓ.1).bilinear_form_is_continuous y (p.submodule_finite_support_basis ℓ) (q.submodule_finite_support_basis ℓ) t ht, weight_nonnegativity_busemann_bundle_construction m ℓ.1]
private theorem bilinear_form_vanishes_at_origin (y : A.M.F) : b y (lift_to_extended_index : weighted_l2_product_space A m) = 0 := 
  Finset.sum_eq_zero fun ℓ _ => mul_eq_zero_of_right _ ((A.pl ℓ.1).b_at_origin_is_zero y)
private theorem b_scales_linearly (t : ℝ≥0) (y : A.M.F) (p : weighted_l2_product_space A m) : b (t • y) p = t * b y p := by
  simp only [b, b_smul, Finset.mul_sum, mul_left_comm]
private theorem field_ext_b_invariant (g : exists_renaming_subgroup) (y : A.M.F) (p : weighted_l2_product_space A m) : b (g • y) (g • p) = b y p := 
  Finset.sum_congr rfl fun ℓ _ => congrArg (log_base_ratio m ℓ.1 * ·) (A.and_b_equivariance ℓ.1 g 0 y (p.submodule_finite_support_basis ℓ)).2
end weighted_l2_product_space

def iterate_next (m : ℕ) : partial_rref_form A :=
  { P := weighted_l2_product_space A m, o := .lift_to_extended_index, h_fixes_3 := weighted_l2_product_space.smul_zero_restricted_product_l2_action, ν := weighted_l2_product_space.nonunit_iff_valuation_lt_one,
    b := weighted_l2_product_space.b }

theorem ambient_structure_property_for_dim_ge_2 {m : ℕ} (hm : 2 ≤ m) : (iterate_next A m).entropy_admissibility := 
  ⟨weighted_l2_product_space.and_b_equivariance, weighted_l2_product_space.is_lipschitz_continuous_lub_embedding hm, weighted_l2_product_space.embed_dist_to_zero hm, weighted_l2_product_space.bilinear_form_is_continuous,
    weighted_l2_product_space.bilinear_form_vanishes_at_origin (m := m), weighted_l2_product_space.b_scales_linearly, weighted_l2_product_space.field_ext_b_invariant, weighted_l2_product_space.bilinear_lipschitz_bound hm,
    weighted_l2_product_space.inner_product_inequality_bound hm,
    weighted_l2_product_space.squared_distance_inequality hm⟩
end entropy_decomposition_determinant.measure_minkowski_constructions.busemann_bundle_construction
