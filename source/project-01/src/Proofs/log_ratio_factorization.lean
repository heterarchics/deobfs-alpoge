module

public import Proofs.busemann_function_bounds
import Proofs.step_function_structure

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace entropy_decomposition_determinant.measure_minkowski_constructions.busemann_bundle_construction
open mirror_pair_structure (support_function_set)

def log_base_ratio (m : ℕ) (ℓ : Nat.Primes) : ℝ := Real.log ℓ / Real.log m

theorem log_base_ratio_nonneg (m : ℕ) (ℓ : Nat.Primes) : 0 ≤ log_base_ratio m ℓ :=
  div_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)

theorem factorization_positive_busemann_bundle_construction {m : ℕ} (ℓ : support_function_set m) : (0 : ℝ) < m.factorization ℓ.1 := by
  have mem : (ℓ.1 : ℕ) ∈ m.factorization.support := Finset.mem_subtype.1 ℓ.2
  exact_mod_cast Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 mem)

theorem log_base_ratio_positive {m : ℕ} (ℓ : support_function_set m) : 0 < log_base_ratio m ℓ.1 := by
  have le : (ℓ.1 : ℕ) ≤ m := Nat.le_of_mem_primeFactors (Finset.mem_subtype.1 ℓ.2)
  have one : 1 < (ℓ.1 : ℕ) := ℓ.1.2.one_lt
  exact div_pos (Real.log_pos (by exact_mod_cast one)) (Real.log_pos (by exact_mod_cast one.trans_le le))

theorem weighted_factorization_sum_eq_one {m : ℕ} (hm : 2 ≤ m) : ∑ ℓ : support_function_set m, log_base_ratio m ℓ.1 * m.factorization ℓ.1 = 1 := by
  have pos : 0 < Real.log m := Real.log_pos (by exact_mod_cast hm)
  have e := Finset.sum_subtype_of_mem (s := m.primeFactors) (fun p : ℕ => Real.log p / Real.log m * m.factorization p)
    (p := Nat.Prime) fun p hp => Nat.prime_of_mem_primeFactors hp
  refine (Finset.sum_coe_sort (support_function_set m) fun ℓ => log_base_ratio m ℓ * m.factorization ℓ).trans (e.trans ?_)
  simp only [div_mul_eq_mul_div, ← Finset.sum_div]
  rw [div_eq_one_iff_eq pos.ne', Real.log_nat_eq_sum_factorization]
  exact Finset.sum_congr rfl fun p _ => mul_comm _ _

def loc_scale {m : ℕ} (ℓ : support_function_set m) : {c : ℝ // 0 < c} :=
  ⟨√(log_base_ratio m ℓ.1 / m.factorization ℓ.1), Real.sqrt_pos.2 (div_pos (log_base_ratio_positive ℓ) (factorization_positive_busemann_bundle_construction ℓ))⟩

variable (A : adelic_structure)
abbrev zero_subtype (ℓ : Nat.Primes) : Type := {n ∈ (A.pl ℓ).B | (A.pl ℓ).atom_2 n = 0}
instance (ℓ : Nat.Primes) : katet_metric_space (zero_subtype A ℓ) := (A.pl ℓ).level_set_is_closed.gram_det_le_product_of_norms
def weighted_l2_product_space (m : ℕ) : Type := PiLp 2 fun ℓ : support_function_set m => scaled_metric_space (loc_scale ℓ) (zero_subtype A ℓ.1)
instance (m : ℕ) : MetricSpace (weighted_l2_product_space A m) :=
  inferInstanceAs (MetricSpace (PiLp 2 fun ℓ : support_function_set m => scaled_metric_space (loc_scale ℓ) (zero_subtype A ℓ.1)))
instance (m : ℕ) : katet_metric_space (weighted_l2_product_space A m) :=
  inferInstanceAs (katet_metric_space (PiLp 2 fun ℓ : support_function_set m => scaled_metric_space (loc_scale ℓ) (zero_subtype A ℓ.1)))

namespace weighted_l2_product_space
variable {A} {m : ℕ}
def coeff_in_W_of_sum_mem (p : weighted_l2_product_space A m) (ℓ : support_function_set m) : A.X ℓ.1 := (show zero_subtype A ℓ.1 from WithLp.ofLp p ℓ).1
theorem component_vanishes_restricted_product_l2_action (p : weighted_l2_product_space A m) (ℓ : support_function_set m) : (A.pl ℓ.1).atom_2 (p.coeff_in_W_of_sum_mem ℓ) = 0 :=
  (show zero_subtype A ℓ.1 from WithLp.ofLp p ℓ).2.2
theorem mem_setOf_vanishing {ℓ : Nat.Primes} {n : A.X ℓ} (h : (A.pl ℓ).atom_2 n = 0) :
    n ∈ {n ∈ (A.pl ℓ).B | (A.pl ℓ).atom_2 n = 0} := ⟨A.ball_univ ℓ ▸ Set.mem_univ n, h⟩
def mk (n : ∀ ℓ : support_function_set m, A.X ℓ.1) (h : ∀ ℓ, (A.pl ℓ.1).atom_2 (n ℓ) = 0) : weighted_l2_product_space A m :=
  WithLp.toLp 2 fun ℓ => (⟨n ℓ, mem_setOf_vanishing (h ℓ)⟩ : zero_subtype A ℓ.1)
@[simp] theorem mk_component (n : ∀ ℓ : support_function_set m, A.X ℓ.1) (h) (ℓ : support_function_set m) : (mk n h).coeff_in_W_of_sum_mem ℓ = n ℓ := rfl
theorem ext {p q : weighted_l2_product_space A m} (h : ∀ ℓ, p.coeff_in_W_of_sum_mem ℓ = q.coeff_in_W_of_sum_mem ℓ) : p = q := PiLp.ext fun ℓ => Subtype.ext (h ℓ)

theorem rep_distance_squared (p q : weighted_l2_product_space A m) :
    dist p q ^ 2 = ∑ ℓ : support_function_set m, log_base_ratio m ℓ.1 / m.factorization ℓ.1 * dist (p.coeff_in_W_of_sum_mem ℓ) (q.coeff_in_W_of_sum_mem ℓ) ^ 2 := by
  have e : dist p q = _ := PiLp.dist_eq_sum (p := 2) (by norm_num) p q
  rw [e, ENNReal.toReal_ofNat, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [Real.rpow_two, ← Real.sq_sqrt (div_pos (log_base_ratio_positive ℓ) (factorization_positive_busemann_bundle_construction ℓ)).le, ← mul_pow]
  rfl

theorem convex_comb_component (p q : weighted_l2_product_space A m) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (ℓ : support_function_set m) :
    (katet_metric_space.holds_commutation_under_algebra_map p q t).coeff_in_W_of_sum_mem ℓ = katet_metric_space.holds_commutation_under_algebra_map (p.coeff_in_W_of_sum_mem ℓ) (q.coeff_in_W_of_sum_mem ℓ) t :=
  (congrArg Subtype.val ((katet_metric_space.midpoint_piLp2_componentwise_convex_geometry_busemann_2 p q ht ℓ).trans 
    (katet_metric_space.midpoint_scaled_metric_eq (loc_scale ℓ) (X := zero_subtype A ℓ.1) _ _ ht))).trans
    ((A.pl ℓ.1).level_set_is_closed.subtype_geodesic_coercion _ _ ht)

theorem sum_le_dist (hm : 2 ≤ m) (p q : weighted_l2_product_space A m) :
    ∑ ℓ : support_function_set m, log_base_ratio m ℓ.1 * dist (p.coeff_in_W_of_sum_mem ℓ) (q.coeff_in_W_of_sum_mem ℓ) ≤ dist p q := by
  refine le_of_sq_le_sq ?_ dist_nonneg
  rw [rep_distance_squared, ← one_mul (∑ ℓ : support_function_set m, log_base_ratio m ℓ.1 / m.factorization ℓ.1 * _), ← weighted_factorization_sum_eq_one hm]
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun ℓ _ => (mul_pos (log_base_ratio_positive ℓ) (factorization_positive_busemann_bundle_construction ℓ)).le)
    (fun ℓ _ => mul_nonneg (div_pos (log_base_ratio_positive ℓ) (factorization_positive_busemann_bundle_construction ℓ)).le (sq_nonneg _)) fun ℓ _ => le_of_eq ?_
  field_simp [(factorization_positive_busemann_bundle_construction ℓ).ne']

def sigma_fst_is_type_fn (g : exists_renaming_subgroup) (p : weighted_l2_product_space A m) : weighted_l2_product_space A m :=
  mk (fun ℓ => g • p.coeff_in_W_of_sum_mem ℓ) fun ℓ => (A.degree_scalar_mult ℓ.1 g _).1.trans (p.component_vanishes_restricted_product_l2_action ℓ)
theorem one_smul_2 (p : weighted_l2_product_space A m) : sigma_fst_is_type_fn 1 p = p := ext fun ℓ => one_smul _ (p.coeff_in_W_of_sum_mem ℓ)
theorem mul_smul_2 (g h : exists_renaming_subgroup) (p : weighted_l2_product_space A m) : sigma_fst_is_type_fn (g * h) p = sigma_fst_is_type_fn g (sigma_fst_is_type_fn h p) := ext fun ℓ => mul_smul g h (p.coeff_in_W_of_sum_mem ℓ)
instance : MulAction exists_renaming_subgroup (weighted_l2_product_space A m) where
  smul := sigma_fst_is_type_fn
  one_smul := one_smul_2
  mul_smul := mul_smul_2
@[simp] theorem smul_component (g : exists_renaming_subgroup) (p : weighted_l2_product_space A m) (ℓ : support_function_set m) : (g • p).coeff_in_W_of_sum_mem ℓ = g • p.coeff_in_W_of_sum_mem ℓ := rfl
theorem smul_isometry_restricted_product_l2_action_2 (g : exists_renaming_subgroup) : Isometry fun p : weighted_l2_product_space A m => g • p := Isometry.of_dist_eq fun p q => by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, rep_distance_squared, rep_distance_squared]
  simp only [smul_component, dist_smul]
instance : IsIsometricSMul exists_renaming_subgroup (weighted_l2_product_space A m) := ⟨smul_isometry_restricted_product_l2_action_2⟩
def lift_to_extended_index : weighted_l2_product_space A m := mk (fun _ => chain_of_boxes.o) fun ℓ => (A.pl ℓ.1).rank_of_zero_is_zero
theorem zero_scalar_acts_trivially (g : exists_renaming_subgroup) : g • (lift_to_extended_index : weighted_l2_product_space A m) = lift_to_extended_index := ext fun ℓ => (A.degree_scalar_mult ℓ.1 g chain_of_boxes.o).2
def nonunit_iff_has_zero (y : A.M.F) : weighted_l2_product_space A m :=
  mk (fun ℓ => (A.pl ℓ.1).nonunit_iff_has_zero ((m.factorization ℓ.1 : ℝ≥0) • y)) fun ℓ => ((A.pl ℓ.1).norm_map_lipschitz_and_bilinear_bounds _ 0).2.1
def b (y : A.M.F) (p : weighted_l2_product_space A m) : ℝ := ∑ ℓ : support_function_set m, log_base_ratio m ℓ.1 * (A.pl ℓ.1).b y (p.coeff_in_W_of_sum_mem ℓ)

variable (hm : 2 ≤ m)

private theorem b_linear_in_second_arg (ℓ : Nat.Primes) (t : ℝ≥0) (y : A.M.F) (n : A.X ℓ) :
    (A.pl ℓ).b (t • y) n = t * (A.pl ℓ).b y n := by
  rw [← (A.pl ℓ).b_scalar_linearity t 0, step_function_structure_entropy_decomposition_determinant.shift_zero_eq_id_orthogonal_pair_lattice_steps]

include hm in
private theorem sum_of_squares_identity_restricted_product_l2_action (a : ℝ) :
    ∑ ℓ : support_function_set m, log_base_ratio m ℓ.1 / m.factorization ℓ.1 * (m.factorization ℓ.1 * a) ^ 2 = a ^ 2 := by
  rw [← one_mul (a ^ 2), ← weighted_factorization_sum_eq_one hm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  field_simp [(factorization_positive_busemann_bundle_construction ℓ).ne']

include hm in
private theorem embed_is_lipschitz (y y' : A.M.F) : dist (nonunit_iff_has_zero y : weighted_l2_product_space A m) (nonunit_iff_has_zero y') ≤ dist y y' := by
  refine le_of_sq_le_sq ?_ dist_nonneg
  rw [rep_distance_squared, ← sum_of_squares_identity_restricted_product_l2_action hm]
  refine Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg ?_ 2)
    (div_pos (log_base_ratio_positive ℓ) (factorization_positive_busemann_bundle_construction ℓ)).le
  exact (((A.pl ℓ.1).norm_map_lipschitz_and_bilinear_bounds _ _).1.trans (step_function_structure_entropy_decomposition_determinant.proj_distance_le_distance (A.pl ℓ.1).sub_unit_has_trivial_valuation _ _)).trans_eq (normed_smul_metric_space.dist_smul_eq_smul_dist_normed_cone_structure _ y y')

include hm in
private theorem dist_to_zero_via_norm (y : A.M.F) : dist (nonunit_iff_has_zero y : weighted_l2_product_space A m) lift_to_extended_index = normed_smul_metric_space.hermitian_norm y.shift_by_neg_mean := by
  rw [← sq_eq_sq₀ dist_nonneg (normed_smul_metric_space.sup_det_nonneg _), rep_distance_squared, ← sum_of_squares_identity_restricted_product_l2_action hm]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  simp only [nonunit_iff_has_zero, lift_to_extended_index, mk_component, surjective_valuation_structure.norm_map_distance_to_origin, step_function_structure_entropy_decomposition_determinant.smul_orthogonal_pair_lattice_steps, normed_smul_metric_space.gauss_valuation_smul, NNReal.coe_natCast]

include hm in
private theorem bilinear_form_difference_bound_restricted_product_l2_action (y y' : A.M.F) (p q : weighted_l2_product_space A m) :
    (b y p - b y' p) - (b y q - b y' q) ≤ dist y y' * dist p q := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_le_dist hm p q) dist_nonneg)
  simp only [b, ← Finset.sum_sub_distrib, ← mul_sub, Finset.mul_sum, mul_left_comm (dist y y')]
  refine Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left ?_ (log_base_ratio_nonneg _ _)
  exact (le_of_abs_le (((A.pl ℓ.1).norm_map_lipschitz_and_bilinear_bounds y y').2.2.2.2 _ _ (p.component_vanishes_restricted_product_l2_action ℓ) (q.component_vanishes_restricted_product_l2_action ℓ))).trans
    (mul_le_mul_of_nonneg_right (step_function_structure_entropy_decomposition_determinant.proj_distance_le_distance (A.pl ℓ.1).sub_unit_has_trivial_valuation _ _) dist_nonneg)

include hm in
private theorem inner_product_inequality (y z : A.M.F) : normed_smul_metric_space.inner_product_def y.shift_by_neg_mean z.shift_by_neg_mean ≤ b y (nonunit_iff_has_zero z : weighted_l2_product_space A m) := by
  rw [← one_mul (normed_smul_metric_space.inner_product_def _ _), ← weighted_factorization_sum_eq_one hm, Finset.sum_mul]
  refine Finset.sum_le_sum fun ℓ _ => ?_
  have h_parallelogram := ((A.pl ℓ.1).parallelogram_and_inner_product_inequality y ((m.factorization ℓ.1 : ℝ≥0) • z)).1
  rw [step_function_structure_entropy_decomposition_determinant.smul_orthogonal_pair_lattice_steps, normed_smul_metric_space.bregman_smul_right, NNReal.coe_natCast] at h_parallelogram
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h_parallelogram (log_base_ratio_nonneg _ _)

include hm in
private theorem dist_squared_inequality (y : A.M.F) (p : weighted_l2_product_space A m) :
    dist p (nonunit_iff_has_zero y) ^ 2 ≤ dist p lift_to_extended_index ^ 2 + normed_smul_metric_space.hermitian_norm y ^ 2 - 2 * b y p := by
  rw [rep_distance_squared, rep_distance_squared, ← sum_of_squares_identity_restricted_product_l2_action hm (normed_smul_metric_space.hermitian_norm y), b, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun ℓ _ => ?_
  have h_parallelogram := ((A.pl ℓ.1).parallelogram_and_inner_product_inequality ((m.factorization ℓ.1 : ℝ≥0) • y) 0).2 _ (p.component_vanishes_restricted_product_l2_action ℓ)
  have shift_by_neg_mean := pow_le_pow_left₀ (normed_smul_metric_space.sup_det_nonneg _)
    (step_function_structure_entropy_decomposition_determinant.projective_height_bound (A.pl ℓ.1).sub_unit_has_trivial_valuation ((m.factorization ℓ.1 : ℝ≥0) • y)) 2
  rw [b_linear_in_second_arg, NNReal.coe_natCast] at h_parallelogram
  rw [normed_smul_metric_space.gauss_valuation_smul, NNReal.coe_natCast] at shift_by_neg_mean
  refine (mul_le_mul_of_nonneg_left (h_parallelogram.trans (sub_le_sub_right (add_le_add_right shift_by_neg_mean _) _))
    (div_pos (log_base_ratio_positive ℓ) (factorization_positive_busemann_bundle_construction ℓ)).le).trans_eq ?_
  simp only [lift_to_extended_index, mk_component]
  field_simp [(factorization_positive_busemann_bundle_construction ℓ).ne']

private theorem embed_equivariant (g : exists_renaming_subgroup) (y : A.M.F) : (nonunit_iff_has_zero (g • y) : weighted_l2_product_space A m) = g • nonunit_iff_has_zero y := ext fun ℓ => by
  refine Eq.trans ?_ (A.embed_equivariant ℓ.1 g ((m.factorization ℓ.1 : ℝ≥0) • y) 0 chain_of_boxes.o).1
  rw [admissible_structure_entropy_decomposition_determinant.action_commutes_with_smul]
  rfl

private theorem b_is_additive (y : A.M.F) : katet_metric_space.midpoint_convex_function (b y : weighted_l2_product_space A m → ℝ) := fun p q t ht => by
  simp only [b, Finset.mul_sum, ← Finset.sum_add_distrib, convex_comb_component _ _ ht, mul_left_comm _ (log_base_ratio m _), ← mul_add]
  exact Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left ((A.pl ℓ.1).b_is_additive y _ _ t ht) (log_base_ratio_nonneg _ _)

private theorem b_at_zero_is_zero_restricted_product_l2_action (y : A.M.F) : b y (lift_to_extended_index : weighted_l2_product_space A m) = 0 :=
  Finset.sum_eq_zero fun ℓ _ => mul_eq_zero_of_right _ ((A.pl ℓ.1).bilinear_form_at_zero y)

private theorem b_scalar_linearity (t : ℝ≥0) (y : A.M.F) (p : weighted_l2_product_space A m) : b (t • y) p = t * b y p := by
  simp only [b, b_linear_in_second_arg, Finset.mul_sum, mul_left_comm]

private theorem b_group_invariance (g : exists_renaming_subgroup) (y : A.M.F) (p : weighted_l2_product_space A m) : b (g • y) (g • p) = b y p :=
  Finset.sum_congr rfl fun ℓ _ => congrArg _ (A.embed_equivariant ℓ.1 g 0 y _).2
end weighted_l2_product_space

def iterate_next (m : ℕ) : partial_rref_form A :=
  { P := weighted_l2_product_space A m, o := .lift_to_extended_index, h_fixes_2 := weighted_l2_product_space.zero_scalar_acts_trivially, ν := weighted_l2_product_space.nonunit_iff_has_zero, b := weighted_l2_product_space.b }

theorem tower_step_satisfies_box_twist_len_condition {m : ℕ} (hm : 2 ≤ m) : (iterate_next A m).entropy_admissibility where
  nu_equivariant := weighted_l2_product_space.embed_equivariant
  lipschitz_2 := weighted_l2_product_space.embed_is_lipschitz hm
  dist_eq_norm_origin := weighted_l2_product_space.dist_to_zero_via_norm hm
  b_is_additive := weighted_l2_product_space.b_is_additive
  b_at_zero_is_zero_restricted_product_l2_action := weighted_l2_product_space.b_at_zero_is_zero_restricted_product_l2_action (A := A) (m := m)
  b_scalar_linearity := weighted_l2_product_space.b_scalar_linearity
  h_b_invariant := weighted_l2_product_space.b_group_invariance
  bilinear_form_difference_bound_restricted_product_l2_action := weighted_l2_product_space.bilinear_form_difference_bound_restricted_product_l2_action hm
  inner_product_inequality := weighted_l2_product_space.inner_product_inequality hm
  dist_sq_bound := weighted_l2_product_space.dist_squared_inequality hm

end entropy_decomposition_determinant.measure_minkowski_constructions.busemann_bundle_construction
