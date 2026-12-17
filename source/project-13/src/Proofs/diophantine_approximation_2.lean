import Proofs.sieve_bilinear_implication
import Proofs.bilinear_convexity_bound
import Proofs.evaluation_lipschitz_scaling
import Proofs.shear_matrix_discriminant
import Proofs.q_power_monotonicity

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space katet_metric_space
open bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.lattice_weighted_bounds NumberField height_bound_monomial_system

namespace lattice_step_insertion
section Pair
variable {A : masking_structure} {P : A.pair_type_of_A_F} {K : ℕ} {N : Fin (K + 2) → ℤ} {t : witt_vector_over_Zp P.1}
  {u y z : Fin (K + 2) → (A.project_x P).M.F}
  {x z' : (A.project_x P).M.F} {e : ℝ} (hd : ∀ v, dist (y v) (z v) ≤ e)
  (hu : ∀ v, dist (u v) (weight_nnratio v • y v) ≤ 2)
  (hx : dist x (mackey_prime_characteristic P.1 (fun v => embed_zmod_to_algebraic_closure (N v : ZMod P.1)) u (constant_term_to_one_point t)) ≤ 1)
include hd hu hx

theorem dist_bound_via_injective_map {b : ℝ} (inj : Function.Injective fun v => (N v : ZMod P.1))
    (exact : dist (mackey_prime_characteristic P.1 (fun v => embed_zmod_to_algebraic_closure (N v : ZMod P.1)) (fun v => weight_nnratio v • z v) (constant_term_to_one_point t))
      ((∑ v : Fin (K + 2), weight_nnratio v) • z') ≤ b) :
    dist x ((∑ v : Fin (K + 2), weight_nnratio v) • z') ≤ (2 + K / 2) * e + (1 + 2 * (K + 2) + b) := by
  have realized_L_lipschitz := (dist_and_weight_bound (A.project_x P).mass P.1 (N := fun v => embed_zmod_to_algebraic_closure (N v : ZMod P.1))
      (shear_update_and_product_bounds.zmod_to_algebraic_closure_injective.comp inj) u
    (fun v => weight_nnratio v • z v) (constant_term_to_one_point t)).1
  have sum : ∑ v, dist (u v) (weight_nnratio v • z v) ≤ (2 + K / 2) * e + 2 * (K + 2) := by
    refine (Finset.sum_le_sum (g := fun v : Fin (K + 2) => (weight_nnratio v : ℝ) * e + 2) fun v _ =>
        ?_).trans_eq ?_
    · have triangular_map := dist_triangle (u v) (weight_nnratio v • y v) (weight_nnratio v • z v)
      rw [normed_smul_metric_space.dist_smul_eq_smul_dist_normed_cone_structure] at triangular_map
      linarith [hu v, mul_le_mul_of_nonneg_left (hd v) (weight_nnratio v).coe_nonneg]
    · rw [Finset.sum_add_distrib, ← Finset.sum_mul, weight_nnratio_sum]
      simp
      ring
  exact (dist_triangle4 _ _ _ _).trans ((add_le_add (add_le_add hx (realized_L_lipschitz.trans sum)) exact).trans_eq
      (by ring))

theorem energy_inequality_diophantine_approximation_parameters (sup_icIci_family : katet_midpoint_distance_bound) {r ρ μ : ℝ} (poly_f : 0 < r) (he : 2 * e ≤ r)
    (hy : ∀ v, norm_from_origin (y v) = ρ)
    (hz : ∀ v, norm_from_origin (z v) = r) (hr : norm_from_origin z' = r) (mean : z'.step_mean = 0)
    (def_X : ∑ v, r * (r - dist (u v) (z v)) - μ ≤
        inner_product_form (mackey_prime_characteristic P.1 (fun v => embed_zmod_to_algebraic_closure (N v : ZMod P.1)) u (constant_term_to_one_point t)) z') :
    r * ((2 + K / 2) * ρ - 2 * (K + 2) - 4 * e - 1) - K * e ^ 2 - μ ≤ norm_from_origin x.shift_by_neg_mean * r := by
  have hm : entropy_decomposition_determinant.top_val ((A.project_x P).M.Sub Unit) = 1 := (A.project_x P).mass
  have pair_from_finset := metric_sum_lower_bound_lattice_weighted_bounds_3 sup_icIci_family poly_f he hz hy hd hu
  have of_target := bregman_one_sided_lipschitz z' (mackey_prime_characteristic P.1 (fun v => embed_zmod_to_algebraic_closure (N v : ZMod P.1)) u (constant_term_to_one_point t)) x
  have cs := (abs_le.1 (inner_le_norm_mul_norm_normed_cone_structure_2 x.shift_by_neg_mean z'.shift_by_neg_mean)).2
  have c₂ := mul_le_mul_of_nonneg_left ((step_function_structure_entropy_decomposition_determinant.projective_height_bound hm _).trans_eq hr) (norm_nonneg_normed_cone_structure_2 x.shift_by_neg_mean)
  rw [step_function_structure_entropy_decomposition_determinant.proj_bilinear_subtraction hm, mean, mul_zero, sub_zero, dist_symm_normed_cone_structure] at cs
  rw [hr, dist_comm, dist_symm_normed_cone_structure] at of_target
  linarith [mul_le_mul_of_nonneg_left hx poly_f.le]
end Pair

variable {A : masking_structure}
theorem commutes_with_map_lift_construction_approximation_2 (P : A.pair_type_of_A_F) (y : A.M.F) : A.fiber_map_x P y.shift_by_neg_mean = (A.fiber_map_x P y).shift_by_neg_mean := by
  rw [step_function_structure_entropy_decomposition_determinant.shift_by_neg_mean, step_function_structure_entropy_decomposition_determinant.shift_by_neg_mean, masking_structure.map_preserves_lattice_configuration_box_element_3, masking_structure.proj_translation]

theorem triangle_inequality_distance_diophantine_approximation_parameters (P : A.pair_type_of_A_F) {y y' : A.M.F} {z z' : (A.project_x P).M.F} {e : ℝ}
    (h : dist (A.fiber_map_x P y) z ≤ e)
    (h' : dist (A.fiber_map_x P y') z' ≤ e) (mean : z.step_mean = 0) : inner_product_form y.shift_by_neg_mean y'.shift_by_neg_mean ≤
        inner_product_form z' z + (norm_from_origin y.shift_by_neg_mean + norm_from_origin z') * e := by
  have hm : entropy_decomposition_determinant.top_val ((A.project_x P).M.Sub Unit) = 1 := (A.project_x P).mass
  have red := masking_structure.integral_monotone_in_distance P y.shift_by_neg_mean y'.shift_by_neg_mean
  have a := bregman_one_sided_lipschitz (A.fiber_map_x P y.shift_by_neg_mean) (A.fiber_map_x P y'.shift_by_neg_mean) z'.shift_by_neg_mean
  have b := bregman_one_sided_lipschitz z'.shift_by_neg_mean (A.fiber_map_x P y.shift_by_neg_mean) z.shift_by_neg_mean
  rw [masking_structure.map_preserves_lattice_configuration_box_element_4, dist_symm_normed_cone_structure _ z'.shift_by_neg_mean] at a
  rw [step_function_structure_entropy_decomposition_determinant.proj_bilinear_subtraction hm z' z, mean, mul_zero, sub_zero] at b
  have a' := mul_le_mul_of_nonneg_left ((step_function_structure_entropy_decomposition_determinant.proj_distance_le_distance hm _ _).trans h') (norm_nonneg_normed_cone_structure_2 y.shift_by_neg_mean)
  have b' := mul_le_mul (step_function_structure_entropy_decomposition_determinant.projective_height_bound hm z') ((step_function_structure_entropy_decomposition_determinant.proj_distance_le_distance hm _ _).trans h) dist_nonneg
      (norm_nonneg_normed_cone_structure_2 z')
  rw [← commutes_with_map_lift_construction_approximation_2] at a' b'
  linarith

theorem scalar_multiple_approximation_diophantine_approximation_parameters {y : A.M.F} {ρ : ℕ} (fin : A.finite_step_range_condition y) (approximation_step_frobenius_approximation_convergence : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y ρ) (hρ : 4 ≤ ρ)
    {K : ℕ} (v : Fin (K + 2)) :
    ∃ y', A.equivariant_module ρ (weight_nnratio v * A.D y) y' ∧ dist y' (weight_nnratio v • y) ≤ 2 := by
  unfold weight_nnratio
  split_ifs
  · exact ⟨y, ⟨fin, approximation_step_frobenius_approximation_convergence, by simp⟩, by simp⟩
  · obtain ⟨y', f, l, d, of_target⟩ := A.approximation_by_bounded_element fin approximation_step_frobenius_approximation_convergence.exists_bounded 2⁻¹
    refine ⟨y', ⟨f, l.mono (Nat.succ_le_of_lt
        (Nat.lt_of_le_of_lt (Nat.ceil_le.2 ?_) (Nat.sub_one_lt (n := ρ) (by omega)))),
      d⟩, of_target⟩
    have : (4 : ℝ) ≤ ρ := by exact_mod_cast hρ
    rw [Nat.cast_sub (by omega)]
    push_cast
    linarith

theorem exists_power_in_interval {q a b : ℝ} (hq : 1 < q) (hab : a ≤ b) (hb : 1 ≤ b) :
    ∃ m : ℕ, 0 < m ∧ 2 * a ≤ q ^ m ∧ q ^ m ≤ 2 * (q * b) := by
  obtain ⟨m, lo, hi⟩ := exists_nat_pow_near (show 1 ≤ 2 * b by linarith) hq
  refine ⟨m + 1, m.succ_pos, by linarith, ?_⟩
  rw [pow_succ]
  linarith [mul_le_mul_of_nonneg_right lo (zero_le_one.trans hq.le)]

theorem neg_succ_injective_zmod {k p : ℕ} (h : k < p) : Function.Injective fun v : Fin k =>
    ((-(((v : ℕ) : ℤ) + 1) : ℤ) : ZMod p) :=
  fun v v' e => by
  have dvd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 e
  have h₁ := v.2
  have h₂ := v'.2
  have := Int.eq_zero_of_abs_lt_dvd dvd (abs_lt.2 ⟨by omega, by omega⟩)
  exact Fin.ext (by omega)

theorem house_not_multiple {s : A.computable_with_exp_bound} {Q : ℕ} {N : ℤ} (hQ : 0 < Q) (hN : N ≠ 0) (h : 2 * house (s : A.F) ≤ Q) :
    s ≠ N * Q := by
  rintro rfl
  have e : (((N : A.computable_with_exp_bound) * (Q : A.computable_with_exp_bound) : A.computable_with_exp_bound) : A.F) = ((N * Q : ℤ) : A.F) := by push_cast; rfl
  rw [e, house_intCast] at h
  have h' : 2 * |N * Q| ≤ Q := by exact_mod_cast h
  rw [abs_mul, Nat.abs_cast] at h'
  nlinarith [Int.one_le_abs hN]
end lattice_step_insertion

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent

end

end

namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent

variable {A : masking_structure} {n : ℕ} (L : auxiliary_structure_sieve_bilinear_intersection_axioms A n)

private theorem x_nonneg (hU : L.large_parameters_hypotheses) : 0 ≤ L.x :=
  le_trans (Nat.cast_nonneg _) hU.size.2.2.2

private theorem J_nonneg_main_estimates_and_descent_3 (hU : L.large_parameters_hypotheses) : 0 ≤ L.J := by
  have hx := x_nonneg L hU
  have hH := hU.size.2.2.1
  have hpos : (0 : ℝ) ≤ (L.U : ℝ) ^ 36 := by positivity
  have := mul_nonneg hpos (by linarith : (0 : ℝ) ≤ L.H + L.x)
  linarith [hU.size.1]

private theorem three_x_le_J (hU : L.large_parameters_hypotheses) : 3 * L.x ≤ L.J := by
  have hx := x_nonneg L hU
  have hH := hU.size.2.2.1
  have lam_ge_hundred : (100 : ℝ) ≤ L.U := by exact_mod_cast hU.U_at_least_100.1
  have h3 : (3 : ℝ) ≤ (L.U : ℝ) ^ 36 :=
    le_trans (by linarith) (le_self_pow₀ (by linarith) (by norm_num))
  have := mul_le_mul_of_nonneg_right h3 (by linarith : (0 : ℝ) ≤ L.H + L.x)
  linarith [hU.size.1]

private theorem kappa1_nonneg (hU : L.large_parameters_hypotheses) : 0 ≤ L.κ₁ := by
  have h := hU.lam.2.1
  have h3 : 0 ≤ (L.S.lam : ℝ) ^ 2 / 3 := by positivity
  have : 0 ≤ (L.S.lam : ℝ) ^ 2 / L.U := by positivity
  unfold auxiliary_structure_sieve_bilinear_intersection_axioms.κ₁
  linarith

private theorem ev_join_meet_defect_nonneg (hU : L.large_parameters_hypotheses) : 0 ≤ L.lift_scale_factor := by
  have := J_nonneg_main_estimates_and_descent_3 L hU
  unfold auxiliary_structure_sieve_bilinear_intersection_axioms.lift_scale_factor
  positivity

private theorem g_lift_monotone (hB : lift_basic_properties) (hU : L.large_parameters_hypotheses) {z : ℝ} {a : Unit × Fin n → NNReal}
    {D D' : ℝ} {c c' : ℕ} (hD : D ≤ D') (hc : c ≤ c')
    (h : L.Lift (fun _ : Unit => z) (fun _ _ : Unit => (1 : A.computable_with_exp_bound)) a D c) :
    L.Lift (fun _ : Unit => z) (fun _ _ : Unit => (1 : A.computable_with_exp_bound)) a D' c' := by
  have hh : 0 ≤ L.h := by
    have := J_nonneg_main_estimates_and_descent_3 L hU
    unfold auxiliary_structure_sieve_bilinear_intersection_axioms.h
    positivity
  have hcast : (c : ℝ) * L.h ≤ (c' : ℝ) * L.h :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hh
  exact (((hB L hU).2 _ _).2 _ _ _ h).1 D' c' (by linarith) hc

private theorem lift_trivially_holds (P : A.pair_type_of_A_F) : polynomial_vanishes_on_weight_matrix P fun _ _ : Unit => (1 : A.computable_with_exp_bound) := by
  unfold polynomial_vanishes_on_weight_matrix matrix_submodule_retraction
  rw [linearIndependent_unique_iff]
  intro h
  have := congrFun h ()
  simp at this

private theorem nat_sub_mul_inequality (K a b a' : ℕ) (hK : 5 ≤ K) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h : a + b ≤ a') :
    K * a - 5 + (K * b - 5) + 5 ≤ K * a' - 5 := by
  have h1 : K * a + K * b ≤ K * a' := by rw [← mul_add]; exact Nat.mul_le_mul_left _ h
  have h2 : 5 ≤ K * b := le_trans hK (Nat.le_mul_of_pos_right _ hb)
  have h3 : 5 ≤ K * a := le_trans hK (Nat.le_mul_of_pos_right _ ha)
  omega

private theorem power_sum_bound_sieve_approximation_bounds_2_2 (p j : ℕ) :
    (p + 1) ^ (j + 1) + (p + 1) ^ j ≤ (p + 1 + 1) ^ (j + 1) := by
  have : (p + 1) ^ j ≤ (p + 1 + 1) ^ j := Nat.pow_le_pow_left (by omega) _
  calc (p + 1) ^ (j + 1) + (p + 1) ^ j = (p + 1 + 1) * (p + 1) ^ j := by ring
    _ ≤ (p + 1 + 1) * (p + 1 + 1) ^ j := Nat.mul_le_mul_left _ this
    _ = (p + 1 + 1) ^ (j + 1) := by ring

private theorem count_scaled (p : ℕ) (j : Fin n) :
    6 * (p + 1) ^ ((j : ℕ) + 1) - 5 ≤ 6 * n * (p + 1) ^ n := by
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) j.isLt
  have hj : (p + 1) ^ ((j : ℕ) + 1) ≤ (p + 1) ^ n := Nat.pow_le_pow_right (by omega) j.isLt
  calc 6 * (p + 1) ^ ((j : ℕ) + 1) - 5 ≤ 6 * (p + 1) ^ ((j : ℕ) + 1) := Nat.sub_le _ _
    _ ≤ 6 * (p + 1) ^ n := Nat.mul_le_mul_left _ hj
    _ ≤ 6 * (n * (p + 1) ^ n) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hn)
    _ = 6 * n * (p + 1) ^ n := by ring

private theorem lift_main_construction (hB : lift_basic_properties) (hD : lift_single_coordinate_bound) (hU : L.large_parameters_hypotheses) (hN : 2 ≤ L.N)
    (p : ℕ) : 6 * n * (p + 1) ^ n ≤ L.U → ∀ (z : ℝ) (j : Fin n), 2 ^ p * (10 * L.x) ≤ z →
    z ≤ 2 * L.J → (∀ z' ∈ auxiliary_structure_sieve_bilinear_intersection_axioms.recursive_finset L.x p z, L.Base z') →
    L.Lift (fun _ : Unit => z) (fun _ _ : Unit => (1 : A.computable_with_exp_bound)) (Pi.single ((), j) 1)
      (((j : ℕ) + 1) * L.κ₁ * z) (6 * (p + 1) ^ ((j : ℕ) + 1) - 5) := by
  have hx := x_nonneg L hU
  have hκ := kappa1_nonneg L hU
  induction p with
  | zero =>
    intro _ z j hz _ h_extra_12
    have hz' : 10 * L.x ≤ z := by simpa using hz
    have hmem : z ∈ auxiliary_structure_sieve_bilinear_intersection_axioms.recursive_finset L.x 0 z := by simp [auxiliary_structure_sieve_bilinear_intersection_axioms.recursive_finset]
    have hb := (hB L hU).1 z (by linarith) (h_extra_12 z hmem) j
    rw [show 6 * (0 + 1) ^ ((j : ℕ) + 1) - 5 = 1 by simp]
    exact g_lift_monotone L hB hU (mul_nonneg (mul_nonneg (by positivity) hκ) (by linarith)) le_rfl hb
  | succ p ih =>
    intro hp z j hz hzJ h_extra_12
    have hp' : 6 * n * (p + 1) ^ n ≤ L.U :=
      le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)) hp
    have three_x_le_j := three_x_le_J L hU
    have house_pow_le_pow_house : (1 : ℝ) ≤ 2 ^ p := one_le_pow₀ (by norm_num)
    have hq : 10 * L.x ≤ 2 ^ p * (10 * L.x) := le_mul_of_one_le_left (by linarith) house_pow_le_pow_house
    have hz2 : 2 ^ p * (10 * L.x) ≤ z / 2 := by rw [pow_succ] at hz; linarith
    have hm : ((auxiliary_structure_sieve_bilinear_intersection_axioms.summand_weight z : ℕ) : ℝ) ≤ Real.exp (z / 2) :=
      Nat.floor_le (Real.exp_pos _).le
    have nonvanishing_log_representation : Real.log (auxiliary_structure_sieve_bilinear_intersection_axioms.summand_weight z) ≤ z / 2 := by
      rcases Nat.eq_zero_or_pos (auxiliary_structure_sieve_bilinear_intersection_axioms.summand_weight z) with h | h
      · rw [h, Nat.cast_zero, Real.log_zero]; linarith
      · calc Real.log (auxiliary_structure_sieve_bilinear_intersection_axioms.summand_weight z) ≤ Real.log (Real.exp (z / 2)) :=
            Real.log_le_log (by exact_mod_cast h) hm
          _ = z / 2 := Real.log_exp _
    have h_log_nonneg_6 : 0 ≤ Real.log (auxiliary_structure_sieve_bilinear_intersection_axioms.summand_weight z) := Real.log_natCast_nonneg _
    have ih₁ := ih hp' (z / 2 + 3 * L.x) j (by linarith) (by linarith) fun z' hz' =>
      h_extra_12 z' (by simp only [auxiliary_structure_sieve_bilinear_intersection_axioms.recursive_finset, Finset.mem_union]; exact Or.inl hz')
    have ih₂ : ∀ i : Fin n, (i : ℕ) + 1 = j →
        L.Lift (fun _ : Unit => z - Real.log (auxiliary_structure_sieve_bilinear_intersection_axioms.summand_weight z)) (fun _ _ : Unit => (1 : A.computable_with_exp_bound))
          (Pi.single ((), i) 1) (((i : ℕ) + 1) * L.κ₁ * (z - Real.log (auxiliary_structure_sieve_bilinear_intersection_axioms.summand_weight z)))
          (6 * (p + 1) ^ (j : ℕ) - 5) := by
      intro i hi
      have := ih hp' (z - Real.log (auxiliary_structure_sieve_bilinear_intersection_axioms.summand_weight z)) i (by linarith) (by linarith)
        fun z' hz' =>
          h_extra_12 z' (by simp only [auxiliary_structure_sieve_bilinear_intersection_axioms.recursive_finset, Finset.mem_union]; exact Or.inr hz')
      rwa [hi] at this
    have reduce_polynomial_identity_to_S := nat_sub_mul_inequality 6 _ _ _ (by omega)
      (Nat.one_le_pow _ _ (by omega)) (Nat.one_le_pow _ _ (by omega)) (power_sum_bound_sieve_approximation_bounds_2_2 p j)
    have hUc := le_trans (count_scaled (p + 1) j) hp
    have hd := hD L hU z j _ _ hN (by linarith) hzJ (le_trans reduce_polynomial_identity_to_S hUc) ih₁ ih₂
    exact g_lift_monotone L hB hU le_rfl reduce_polynomial_identity_to_S hd

private theorem equiv_composition_constant_zero_is_zero : equiv_from_composition (n := n) (fun _ : Unit => (0 : ℕ)) = 0 := by
  funext q
  simp [equiv_from_composition]

private theorem shifted_unit_function_is_pi_single (k : ℕ) (hk : k < n) :
    equiv_from_composition (n := n) (fun _ : Unit => k + 1) = Pi.single ((), (⟨k, hk⟩ : Fin n)) 1 := by
  funext q
  rcases q with ⟨u, i⟩
  simp [equiv_from_composition, Pi.single_apply, Fin.ext_iff]

theorem main_result_proof : condition_e_main_estimates_and_descent := by
  intro hB hD A n L hU p z hN hp hz hzJ h_extra_12 j hj
  have hx := x_nonneg L hU
  have left_kernel_of_one_minus_eps := J_nonneg_main_estimates_and_descent_3 L hU
  have norm_nonneg_z : 0 ≤ z := le_trans (by positivity) hz
  have h_sq_bound_2 := ev_join_meet_defect_nonneg L hU
  unfold auxiliary_structure_sieve_bilinear_intersection_axioms.adelic_transcendence_setup
  rcases Nat.eq_zero_or_pos j with rfl | j_pos
  · rw [equiv_composition_constant_zero_is_zero]
    have h0 := ((hB L hU).2 (fun _ : Unit => z) (fun _ _ : Unit => (1 : A.computable_with_exp_bound))).1
      fun P => lift_trivially_holds P
    refine g_lift_monotone L hB hU ?_ (Nat.zero_le _) h0
    push_cast
    have : (0 : ℝ) ≤ ((6 * n * (p + 1) ^ n : ℕ) : ℝ) * L.lift_scale_factor := by positivity
    push_cast at this
    linarith
  · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    have hk : k < n := by omega
    rw [shifted_unit_function_is_pi_single k hk]
    have h := lift_main_construction L hB hD hU hN p hp z ⟨k, hk⟩ hz hzJ h_extra_12
    refine g_lift_monotone L hB hU ?_ (count_scaled p ⟨k, hk⟩) h
    have main_result_q_submodule_and_formal_series : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
    have hc_le_n : 2 * n ≤ 6 * n * (p + 1) ^ n :=
      calc 2 * n ≤ 6 * n * 1 := by omega
        _ ≤ 6 * n * (p + 1) ^ n := Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ (by omega))
    have hC : (2 * n : ℝ) ≤ ((6 * n * (p + 1) ^ n : ℕ) : ℝ) := by exact_mod_cast hc_le_n
    have key : ((k : ℝ) + 1) * z ≤ ((6 * n * (p + 1) ^ n : ℕ) : ℝ) * L.J :=
      calc ((k : ℝ) + 1) * z ≤ n * (2 * L.J) := mul_le_mul main_result_q_submodule_and_formal_series hzJ norm_nonneg_z (Nat.cast_nonneg _)
        _ = (2 * n) * L.J := by ring
        _ ≤ ((6 * n * (p + 1) ^ n : ℕ) : ℝ) * L.J := mul_le_mul_of_nonneg_right hC left_kernel_of_one_minus_eps
    have hl : 0 ≤ (L.S.lam : ℝ) ^ 2 / L.U := by positivity
    have F_a_relation := mul_le_mul_of_nonneg_right key hl
    have e1 : (((⟨k, hk⟩ : Fin n) : ℕ) + 1 : ℝ) * L.κ₁ * z =
        L.S.κ * (((k + 1 : ℕ) : ℝ) * z) + ((k : ℝ) + 1) * z * ((L.S.lam : ℝ) ^ 2 / L.U) := by
      unfold auxiliary_structure_sieve_bilinear_intersection_axioms.κ₁
      push_cast
      ring
    have e2 : ((6 * n * (p + 1) ^ n : ℕ) : ℝ) * L.lift_scale_factor =
        ((6 * n * (p + 1) ^ n : ℕ) : ℝ) * L.J * ((L.S.lam : ℝ) ^ 2 / L.U) := by
      unfold auxiliary_structure_sieve_bilinear_intersection_axioms.lift_scale_factor
      ring
    rw [e1, e2]
    linarith

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space

namespace all_kernels_are_good

variable {A : masking_structure} {n : ℕ}

theorem unit_sub_singleton_bound (U : A.M.Sub Unit) : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (step_function_structure_entropy_decomposition_determinant.ite_one_zero U : A.M.F) 1 := by
  refine ⟨fun a => ?_, step_function_structure_entropy_decomposition_determinant.scaling_step_eq_top_nonpos U (by norm_num),
    step_function_structure_entropy_decomposition_determinant.scaling_step_eq_bot_gt_one U (by norm_num)⟩
  have h₀ : ((⌈a⌉ : ℤ) : ℝ) ≤ 0 ↔ a ≤ 0 := by rw [← Int.ceil_nonpos (a := a)]; norm_cast
  have h₁ : ((⌈a⌉ : ℤ) : ℝ) ≤ 1 ↔ a ≤ 1 := by rw [← Int.cast_one, Int.cast_le, Int.ceil_le]
  simp only [step_function_structure_entropy_decomposition_determinant.indicator_step_eq_ite, h₀, h₁]

theorem degree_smul_nat (N : ℕ) (y : A.M.F) : A.D ((N : ℝ≥0) • y) = N * A.D y := by
  have e := A.D_smul_scaling (N : ℝ≥0) 0 y
  rw [step_function_structure_entropy_decomposition_determinant.shift_zero_eq_id_orthogonal_pair_lattice_steps] at e
  rw [e, NNReal.coe_natCast]

theorem approx_map_preserves_norm (g : exists_renaming_subgroup) (y : A.M.F) : norm_from_origin (A.toadmissible_structure_entropy_decomposition_determinant.map_scalar_mult g y).shift_by_neg_mean = norm_from_origin y.shift_by_neg_mean := by
  have e : (A.toadmissible_structure_entropy_decomposition_determinant.map_scalar_mult g y).shift_by_neg_mean = A.toadmissible_structure_entropy_decomposition_determinant.map_scalar_mult g y.shift_by_neg_mean := by
    rw [step_function_structure_entropy_decomposition_determinant.shift_by_neg_mean, A.toadmissible_structure_entropy_decomposition_determinant.action_preserves_admissible_group_action]; rfl
  rw [e, normed_smul_metric_space.norm_from_origin, normed_smul_metric_space.norm_from_origin, ← (A.toadmissible_structure_entropy_decomposition_determinant.action_isometry_admissible_group_action g).dist_eq y.shift_by_neg_mean 0,
    A.toadmissible_structure_entropy_decomposition_determinant.action_fixes_zero]

end all_kernels_are_good

namespace growth_data_sorting_network_permutation_bounds.parameter_bounds_structure
variable {A : masking_structure} {n : ℕ} {K : growth_data_sorting_network_permutation_bounds A n} (h : K.parameter_bounds_structure)
include h

private theorem s_le_d_zero : K.S.entropy_bound_m ≤ K.D₀ :=
  h.entropy_bound_m.trans ((div_le_self h.j_positive.le (h.q_pow_ge_one 60)).trans h.low.2.2.1)

private theorem bounded_height_implies_s_bound {c : ℕ} {y : A.M.F} (hy : K.good_sequence_condition_witness_weighted_valuation c y) (hc : c ≤ K.Q ^ 200) :
    K.S.main_arithmetic_geometry_results y := by
  obtain ⟨successor_x, hI, hD⟩ := hy
  have hc' : (c : ℝ) ≤ (K.Q : ℝ) ^ 200 := by exact_mod_cast hc
  have product_triple_le : (1 : ℝ) ≤ K.ρ := by exact_mod_cast h.rho_ge_one
  refine ⟨successor_x, hI.mono ((Nat.mul_le_mul_right _ hc).trans h.low.1), hD.trans ?_⟩
  calc (c : ℝ) * K.D₀ ≤ (K.Q : ℝ) ^ 200 * K.D₀ := mul_le_mul_of_nonneg_right hc' h.D0_pos.le
    _ ≤ (K.Q : ℝ) ^ 200 * K.ρ * K.D₀ :=
        mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (h.q_pow_pos 200).le product_triple_le) h.D0_pos.le
    _ ≤ K.S.hensel_lift_main := h.low.2.1

private theorem implies_s_bound {y : A.M.F} (hy : K.approx_condition_D y) : K.S.main_arithmetic_geometry_results y := by
  obtain ⟨successor_x, hI, hD⟩ := hy
  have product_triple_homomorphism : (0 : ℝ) ≤ K.ρ := Nat.cast_nonneg _
  have q : K.Q ^ 10 ≤ K.Q ^ 200 := Nat.pow_le_pow_right (by have := h.q_lower_bound; omega) (by norm_num)
  refine ⟨successor_x, hI.mono ((Nat.mul_le_mul_right _ q).trans h.low.1), hD.trans ?_⟩
  calc (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ ≤ (K.Q : ℝ) ^ 200 * K.ρ * K.D₀ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h.pow_Q_monotone (by norm_num)) product_triple_homomorphism)
          h.D0_pos.le
    _ ≤ K.S.hensel_lift_main := h.low.2.1

private theorem transfer_implies_main_bound (transfer : transcendence_height_bounds) : kernel_properties_structure K := by
  have norm_quotient_bound := h.D0_pos
  have product_triple_homomorphism : (0 : ℝ) ≤ K.ρ := Nat.cast_nonneg _
  have product_triple_le : (1 : ℝ) ≤ K.ρ := by exact_mod_cast h.rho_ge_one
  have entropy_bound_m := h.s_le_d_zero
  refine ⟨fun c y hy hc => h.bounded_height_implies_s_bound hy hc, ?mid, fun y hy => h.implies_s_bound hy, ?mono, ?mv, ?box,
    ?smul, ?card_is_finite, ?step, ?ind, ?zero⟩
  case mid =>
    intro c y hy hc
    obtain ⟨successor_x, hI, hD⟩ := hy
    have hc' : (c : ℝ) ≤ (K.Q : ℝ) ^ 10 := by exact_mod_cast hc
    refine ⟨successor_x, hI.mono (Nat.mul_le_mul_right _ hc), hD.trans ?_⟩
    calc (c : ℝ) * K.D₀ ≤ (K.Q : ℝ) ^ 10 * K.D₀ := mul_le_mul_of_nonneg_right hc' norm_quotient_bound.le
      _ ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ :=
          mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (h.q_pow_pos 10).le product_triple_le) norm_quotient_bound.le
  case mono =>
    intro c c' y hy hcc
    obtain ⟨successor_x, hI, hD⟩ := hy
    exact ⟨successor_x, hI.mono (Nat.mul_le_mul_right _ hcc),
      hD.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hcc) norm_quotient_bound.le)⟩
  case mv =>
    intro g y successor_x
    have hD : A.D (g • y) = A.D y := A.degree_invariant_under_torsor g successor_x
    refine ⟨hD, all_kernels_are_good.approx_map_preserves_norm g y, fun c hy => ?_, fun hy => ?_, fun hy => ?_⟩
    · obtain ⟨-, hI, h_d_eq_eval⟩ := hy
      exact ⟨successor_x.map_scalar_mult g, asymptotic_bounds_and_scaling.group_action_preserves_predicate hI g, hD ▸ h_d_eq_eval⟩
    · obtain ⟨-, hI, h_d_eq_eval⟩ := hy
      exact ⟨successor_x.map_scalar_mult g, asymptotic_bounds_and_scaling.group_action_preserves_predicate hI g, hD ▸ h_d_eq_eval⟩
    · obtain ⟨-, hI, h_d_eq_eval⟩ := hy
      exact ⟨successor_x.map_scalar_mult g, asymptotic_bounds_and_scaling.group_action_preserves_predicate hI g, hD ▸ h_d_eq_eval⟩
  case box =>
    intro c c' y y' hy hy' hcc
    have q : K.Q ^ 60 ≤ K.Q ^ 200 := Nat.pow_le_pow_right (by have := h.q_lower_bound; omega) (by norm_num)
    have hc : c ≤ K.Q ^ 200 := by omega
    have hc' : c' ≤ K.Q ^ 200 := by omega
    have hB := (transfer K.S y y' (h.bounded_height_implies_s_bound hy hc) (h.bounded_height_implies_s_bound hy' hc')).1
    obtain ⟨successor_x, hI, hD⟩ := hy
    obtain ⟨h_exists_2, hI', hD'⟩ := hy'
    refine ⟨successor_x.box h_exists_2, (hI.box hI').mono ?_, ?_⟩
    · rw [← add_mul]
      exact Nat.mul_le_mul_right _ (Nat.le_succ _)
    push_cast
    linarith
  case smul =>
    intro N c y hy
    obtain ⟨successor_x, hI, hD⟩ := hy
    refine ⟨successor_x.smul _, by rw [mul_assoc]; exact hI.smul N, ?_⟩
    rw [all_kernels_are_good.degree_smul_nat, Nat.cast_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg N)
  case card_is_finite =>
    intro y hy
    obtain ⟨successor_x, hI, hD⟩ := hy
    refine ⟨successor_x.smul _, (hI.smul K.k).mono (by rw [one_mul]; exact h.nodes.2.1), ?_⟩
    rw [Nat.cast_one, one_mul, all_kernels_are_good.degree_smul_nat]
    exact (mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg _)).trans h.nodes.2.2.1
  case step =>
    intro c y l hy
    obtain ⟨successor_x, hI, hD⟩ := hy
    exact ⟨successor_x.2 l, (K.S.f_is_additive.box.step y _ l successor_x hI).trans hD⟩
  case ind =>
    intro N T x hT total_coeff_degree hN hx
    have l_x_prime_eq := h.bounded_height_implies_s_bound hx (h.q_pow_ge_one_nat 200)
    obtain ⟨fx, h_fx, rep_zero_witness⟩ := hx
    have triple_y_one_one_y_inv : A.finite_step_range_condition ((N : ℝ≥0) • step_function_structure_entropy_decomposition_determinant.ite_one_zero T) := (masking_structure.finite_step_range_condition.ite_one_zero hT).smul _
    have smul_is_unit_submodule : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations ((N : ℝ≥0) • step_function_structure_entropy_decomposition_determinant.ite_one_zero T : A.M.F) (N * 1) :=
      (all_kernels_are_good.unit_sub_singleton_bound T).smul N
    have hN' : (N : ℝ) ≤ K.ρ := by exact_mod_cast hN
    have h_nonneg_product_2 : (0 : ℝ) ≤ (K.Q : ℝ) ^ 9 * K.D₀ := mul_nonneg (h.q_pow_pos 9).le norm_quotient_bound.le
    have h_dual_deriv : A.D ((N : ℝ≥0) • step_function_structure_entropy_decomposition_determinant.ite_one_zero T) ≤ (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ := by
      rw [all_kernels_are_good.degree_smul_nat, A.D_of_lifted_sub]
      calc (N : ℝ) * -A.degree_2 T ≤ N * ((K.Q : ℝ) ^ 9 * K.D₀) :=
            mul_le_mul_of_nonneg_left total_coeff_degree (Nat.cast_nonneg _)
        _ ≤ K.ρ * ((K.Q : ℝ) ^ 9 * K.D₀) := mul_le_mul_of_nonneg_right hN' h_nonneg_product_2
        _ = (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ := by ring
    have h_recurrence_step : (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h.pow_Q_monotone (by norm_num)) product_triple_homomorphism) norm_quotient_bound.le
    have aeval_ne_zero : 2 ≤ K.Q ^ 10 :=
      le_trans (by norm_num) (h.hundred_times_pow_Q_le_pow_Q_nat (i := 0) (j := 10) (by norm_num))
    have rho_le_mul_bound : K.ρ ≤ K.Q ^ 10 * K.ρ := Nat.le_mul_of_pos_left _ (by omega)
    have h_mul_vec_zero : K.approx_condition_D ((N : ℝ≥0) • step_function_structure_entropy_decomposition_determinant.ite_one_zero T) :=
      ⟨triple_y_one_one_y_inv, smul_is_unit_submodule.mono (by rw [mul_one]; exact hN.trans rho_le_mul_bound), h_dual_deriv.trans h_recurrence_step⟩
    refine ⟨h_mul_vec_zero, ?_⟩
    have hB := (transfer K.S x _ l_x_prime_eq (h.implies_s_bound h_mul_vec_zero)).1
    have two : 2 * K.ρ ≤ K.Q ^ 10 * K.ρ := Nat.mul_le_mul_right _ aeval_ne_zero
    refine ⟨fx.box triple_y_one_one_y_inv, (h_fx.box smul_is_unit_submodule).mono (by omega), ?_⟩
    have valuation_subring_matrix_transfer : K.D₀ ≤ (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ :=
      le_mul_of_one_le_left norm_quotient_bound.le (one_le_mul_of_one_le_of_one_le (h.q_pow_ge_one 9) product_triple_le)
    have h_100_le_pow10 : 100 * ((K.Q : ℝ) ^ 9 * K.ρ * K.D₀) ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ := by
      have e := h.hundred_times_pow_Q_le_pow_Q (i := 9) (j := 10) (by norm_num)
      calc 100 * ((K.Q : ℝ) ^ 9 * K.ρ * K.D₀) = 100 * (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ := by ring
        _ ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right e product_triple_homomorphism) norm_quotient_bound.le
    rw [Nat.cast_one, one_mul] at rep_zero_witness
    linarith
  case zero =>
    refine ⟨masking_structure.finite_step_range_condition.zero_2, by rw [zero_mul]; exact matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations.zero_2, ?_⟩
    rw [A.diameter_zero, Nat.cast_zero, zero_mul]

end growth_data_sorting_network_permutation_bounds.parameter_bounds_structure

theorem main_theorem_main_estimates_and_descent_2 : transcendence_to_key_structure_implication := fun transfer _ _ _ h => h.transfer_implies_main_bound transfer

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent

end

end
