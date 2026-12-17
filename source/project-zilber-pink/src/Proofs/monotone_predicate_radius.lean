import Proofs.parametrized_independent_family
import Proofs.polydisc_topology_properties
import Proofs.ackermann_growth_bounds
import Proofs.bounded_predicate_tower
import Proofs.adjoint_trace_form

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.analytic_diophantine_approximation.divisibility_modular_approximation
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic Matrix MvPolynomial Complex Filter Topology
open scoped Real
variable {D : data_bundle_almost_complex_lattice_automorphic} {a b r q m M R R' : ℕ}

theorem twisted_form_nonneg {y : vec_2 D.n ℝ} (h : y ∈ D.X) (x : vec_2 D.n ℝ) : 0 ≤ x ⬝ᵥ D.real_quadratic_operator y *ᵥ x :=
  (connectedComponentIn_subset _ _ h).2.posSemidef.dotProduct_mulVec_nonneg x
theorem sesquilinear_form_nonneg {y : vec_2 D.n ℝ} (h : y ∈ D.X) (e : vec_2 D.n ℂ) : 0 ≤ prime_power_vanishing D y e :=
  (add_nonneg (twisted_form_nonneg h fun i => (e i).re) (twisted_form_nonneg h fun i => (e i).im)).trans_eq (by
    simp [prime_power_vanishing, dotProduct, mulVec, Finset.mul_sum, ← Finset.sum_add_distrib])
theorem predicate_D_monotone_in_radius (h : main_structure_unitary_approximation_setup D b) (l : b ≤ R) : main_structure_unitary_approximation_setup D R where
  submatrix_2 := ⟨le_trans h.submatrix_2.1 l, h.submatrix_2.2.1.trans l, fun i j k => (h.submatrix_2.2.2 i j k).trans (Nat.cast_le.2 l)⟩
  scalar_form_under_central_commutation β z ρ u n t v x := by
    have p : ‖t - z‖ < ρ := mem_ball_iff_norm.1 v
    have k : (ρ / (ρ - ‖t - z‖)) ^ b ≤ (ρ / (ρ - ‖t - z‖)) ^ R :=
      pow_le_pow_right₀ ((one_le_div (sub_pos.2 p)).2 (sub_le_self _ (norm_nonneg _))) l
    exact (h.scalar_form_under_central_commutation β z ρ u n t v x).imp
      (·.trans (mul_le_mul_of_nonneg_right k (twisted_form_nonneg (u (Metric.mem_ball_self ((norm_nonneg _).trans_lt p))) x)))
      (·.trans (mul_le_mul_of_nonneg_right k (twisted_form_nonneg (u v) x)))
  hensel_lemma_holds y u y₁ v e := (h.hensel_lemma_holds y u y₁ v e).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 l) (sesquilinear_form_nonneg u _))
theorem predicate_N_monotone_in_radius {N : Fin a → vec_2 D.n ℚ} (h : nilpotent_triple_condition R N) (l : R ≤ R') : nilpotent_triple_condition R' N :=
  ⟨h.1.trans l, fun i j => tower_exp_and_integral_bounds.denominator_monotone (h.2.1 i j) l, h.2.2⟩
theorem integer_poly_predicate_monotone {n : ℕ} {γ : gl_int n} (h : pure_shimura_bounds_composite_structure R γ) (l : R ≤ R') : pure_shimura_bounds_composite_structure R' γ := fun i j =>
  (h i j).imp (·.trans (Nat.cast_le.2 l)) (·.trans (Nat.cast_le.2 l))
theorem predicate_P_antitone_in_constant {P : gl_int D.n} {c c' : ℝ} {y : vec_2 D.n ℝ} (h : D.approximable_by_witness P c y) (l : c' ≤ c) : D.approximable_by_witness P c' y :=
  ⟨h.1, h.2.imp fun _ w => ⟨w.1, w.2.1, fun i j => (mul_le_mul_of_nonneg_right l (abs_nonneg _)).trans (w.2.2.1 i j), fun v =>
    (mul_le_mul_of_nonneg_right l (Finset.sum_nonneg fun i _ => mul_nonneg (w.2.1 i).le (sq_nonneg _))).trans (w.2.2.2 v)⟩⟩
theorem cube_zero_implies_e2_minus_one_cube_zero {N : vec_2 D.n ℚ} (h : ad D.L ℚ N * ad D.L ℚ N * ad D.L ℚ N = 0) : (D.e2 (unit_conjugate (int_to_rat_coe N)) - 1) ^ 3 = 0 := by
  have e : ad D.L ℂ (unit_conjugate (int_to_rat_coe N)) = (Rat.castHom ℂ).mapMatrix (ad D.L ℚ N) := by
    ext i j; simp [ad, unit_conjugate, int_to_rat_coe, Matrix.sum_apply]
  have z : ad D.L ℂ (unit_conjugate (int_to_rat_coe N)) ^ 3 = 0 := by rw [e, ← map_pow, pow_three', h, map_zero]
  rw [data_bundle_almost_complex_lattice_automorphic.e2]
  generalize ad D.L ℂ (unit_conjugate (int_to_rat_coe N)) = U at z
  rw [show 1 + U + (2 : ℂ)⁻¹ • U ^ 2 - 1 = U * (1 + (2 : ℂ)⁻¹ • U) by rw [mul_add, mul_one, mul_smul_comm, sq]; abel,
    ((Commute.one_right U).add_right ((Commute.refl U).smul_right _)).mul_pow, z, zero_mul]

section
variable {κ : Type} {θ : vec_2 D.n ℝ → κ → ℂ} {c c' : ℕ → ℕ → ℕ}
theorem covering_antitone_in_bound {𝔉 h_set_3 : vec_2 D.n ℝ → Prop} (h : fast_growing_bounds_algebraic.F.dense_point_existence D θ 𝔉 c) (u : ∀ y, h_set_3 y → 𝔉 y) (l : ∀ δ e, c δ e ≤ c' δ e) :
    fast_growing_bounds_algebraic.F.dense_point_existence D θ h_set_3 c' := fun δ e W e0 w T S v t s k =>
  h δ e W e0 w T S v t (fun p x => ⟨(s p x).1, u _ (s p x).2.1, (s p x).2.2⟩)
    ((mul_le_mul_of_nonneg_right (Nat.cast_le.2 (l δ e)) (Real.rpow_nonneg (zero_le_one.trans t) _)).trans_lt k)
theorem finite_union_covering_bound {ι : Type} [Fintype ι] {𝔉 : ι → vec_2 D.n ℝ → Prop} (h : ∀ i, fast_growing_bounds_algebraic.F.dense_point_existence D θ (𝔉 i) c) (k : Fintype.card ι ≤ R) :
    fast_growing_bounds_algebraic.F.dense_point_existence D θ (fun y => ∃ i, 𝔉 i y) fun δ e => R * c δ e := by
  classical
  intro δ e W e0 w T S v t s lt
  obtain ⟨i, hi⟩ : ∃ i, c δ e * T ^ (1 / (e : ℝ)) < (S.filter (𝔉 i)).card := by
    by_contra! n
    have h1 : S.card ≤ ∑ i, (S.filter (𝔉 i)).card := (Finset.card_le_card fun p x => (s p x).2.1.elim fun i z =>
      Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_filter.2 ⟨x, z⟩⟩).trans Finset.card_biUnion_le
    have h2 : (S.card : ℝ) ≤ ∑ _i : ι, c δ e * T ^ (1 / (e : ℝ)) :=
      (Nat.cast_le.2 h1).trans ((Nat.cast_sum _ _).trans_le (Finset.sum_le_sum fun i _ => n i))
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at h2
    refine lt.not_ge (h2.trans ?_)
    rw [Nat.cast_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 k) (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (zero_le_one.trans t) _))
  obtain ⟨p, x, p', x', z⟩ := h i δ e W e0 w T _ v t
    (fun p x => let ⟨x, z⟩ := Finset.mem_filter.1 x; ⟨(s p x).1, z, (s p x).2.2⟩) hi
  exact ⟨p, (Finset.mem_filter.1 x).1, p', (Finset.mem_filter.1 x').1, z⟩
theorem empty_set_covered : fast_growing_bounds_algebraic.F.dense_point_existence D θ (fun _ => False) c :=
  covering_antitone_in_bound (finite_union_covering_bound (R := 1) (c := c) (ι := Empty) (𝔉 := fun _ _ => False) (·.elim) (by simp)) (fun _ => False.elim) fun _ _ => (one_mul _).le
end

theorem monotone_in_second_arg_approximation_data_main (k : ℕ) (l : a ≤ b) : iterated_power_tower_bounded_height_finiteness k a ≤ iterated_power_tower_bounded_height_finiteness k b := k.rec l fun _ => Nat.pow_le_pow_right two_pos
theorem monotone_in_index_exponential_map_and_monotone_predicates {j k : ℕ} (l : j ≤ k) : iterated_power_tower_bounded_height_finiteness j a ≤ iterated_power_tower_bounded_height_finiteness k a := monotone_nat_of_le_succ (f := (iterated_power_tower_bounded_height_finiteness · a)) (fun _ => Nat.lt_two_pow_self.le) l
theorem verschiebung_mul {k : ℕ} (u : a ≤ iterated_power_tower_bounded_height_finiteness k R) (v : b ≤ iterated_power_tower_bounded_height_finiteness k R) : a * b ≤ iterated_power_tower_bounded_height_finiteness (k + 2) R :=
  (Nat.mul_le_mul (u.trans Nat.lt_two_pow_self.le) (v.trans Nat.lt_two_pow_self.le)).trans ((pow_add _ _ _).ge.trans
    (Nat.pow_le_pow_right two_pos ((two_mul _).ge.trans (Nat.mul_le_pow (by decide) _))))
theorem exponential_sum_bound_exponential_map_and_monotone_predicates {B C : ℕ} {u v σ : ℝ} (u0 : 0 ≤ u) (v0 : 0 ≤ v) (s0 : 0 ≤ σ) (germ_valuation_axioms : 1 ≤ B) (hu : u ≤ B * Real.exp (B * σ))
    (boolean_component_weight : v ≤ B * Real.exp (B * σ)) (h : (b * (3 * B)) ^ b ≤ C) (h' : b * B ≤ C) : nat_poly_bound_growth_bound_predicates b (u + v) ≤ C * Real.exp (C * σ) := by
  have o : 1 ≤ B * Real.exp (B * σ) := one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 germ_valuation_axioms) (Real.one_le_exp (by positivity))
  calc nat_poly_bound_growth_bound_predicates b (u + v) ≤ (b * (3 * (B * Real.exp (B * σ)))) ^ b :=
        pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (by linarith) b.cast_nonneg) b
    _ = ((b * (3 * B)) ^ b : ℕ) * Real.exp ((b * B : ℕ) * σ) := by
        push_cast; rw [mul_assoc (b : ℝ) B σ, Real.exp_nat_mul (B * σ) b, ← mul_pow]; congr 1; ring
    _ ≤ _ := mul_le_mul (Nat.cast_le.2 h) (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (Nat.cast_le.2 h') s0)) (Real.exp_pos _).le
        C.cast_nonneg

theorem sum_deriv_f_eval : full_partition_conditions (3 / 4) a ⊆ full_partition_conditions 1 a := fun _ h j => lt_trans (by norm_num) (h j)
theorem pair_set_bounded_dependence_structure : bounded_strip_region a ⊆ full_partition_conditions (3 / 4) a := fun _ h j => lt_trans (by norm_num) (h j).2
theorem norm_exp_2pi_i_w (z : V a) (j : Fin a) : ‖exp_decay_factor z j‖ = Real.exp (-(2 * π) * (z j).im) := by rw [exp_decay_factor, norm_exp]; simp
theorem maps_into_900 {z : V a} (h : z ∈ full_partition_conditions (3 / 4) a) : exp_decay_factor z ∈ subspace_data_structure 900 a := fun j => ⟨exp_ne_zero _, by
  rw [norm_exp_2pi_i_w]
  have reduction_coordinate_height_dichotomy : Real.exp 6 = Real.exp 1 ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
  have : Real.exp 1 ^ 6 ≤ 3 ^ 6 := pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) 6
  refine (Real.exp_le_exp.2 (show _ ≤ (6 : ℝ) by nlinarith [h j, Real.pi_le_four, Real.pi_pos])).trans_lt ?_
  linarith⟩
theorem maps_into_1000 : Set.MapsTo exp_decay_factor (full_partition_conditions (3 / 4) a) (subspace_data_structure 1000 a) := fun _ h => monotone_in_radius_analytic_diophantine_approximation (by norm_num) (maps_into_900 h)
theorem exists_preimage_in_upper_half_plane {x : V a} (h : x ∈ monotone_predicate_le a) : ∃ z : V a, (∀ j, |(z j).re| < 1 ∧ 0 ≤ (z j).im) ∧ exp_decay_factor z = x := by
  have p := Real.pi_pos
  refine ⟨fun j => ⟨arg (x j) / (2 * π), -Real.log ‖x j‖ / (2 * π)⟩, fun j => ⟨?_, ?_⟩, funext fun j => ?_⟩
  · show |arg (x j) / (2 * π)| < 1
    rw [abs_div, abs_of_pos Real.two_pi_pos, div_lt_one Real.two_pi_pos]
    linarith [abs_arg_le_pi (x j)]
  · exact div_nonneg (neg_nonneg.2 (Real.log_nonpos (norm_nonneg _) (h j).2)) Real.two_pi_pos.le
  · refine Eq.trans (congrArg exp (Complex.ext ?_ ?_)) (exp_log (h j).1)
    · simp [log_re]; field_simp
    · simp [log_im]; field_simp
def derivation_as_end (z : V a) : V a →L[ℂ] V a := .pi fun j => exp_decay_factor z j • (2 * π * I : ℂ) • .proj j
theorem exponential_map_has_fderiv (z : V a) : HasFDerivAt exp_decay_factor (derivation_as_end z) z := hasFDerivAt_pi.2 fun j => ((hasFDerivAt_apply j z).const_mul (2 * π * I : ℂ)).cexp
theorem torus_param_analytic (z : V a) : AnalyticAt ℂ exp_decay_factor z := analyticAt_pi_iff.2 fun j =>
  (analyticAt_const.mul ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) j).analyticAt z)).cexp'
theorem exponential_map_fderiv_single (z : V a) (j : Fin a) : derivation_as_end z (Pi.single j 1) = (2 * π * I * exp_decay_factor z j) • Pi.single j 1 := funext fun i => by
  rcases eq_or_ne i j with rfl | h
  · simp [derivation_as_end, mul_comm]
  · simp [derivation_as_end, h]
theorem exponential_map_fderiv_injective (z : V a) : Function.Injective (derivation_as_end z) := fun _ _ h => funext fun j =>
  mul_left_cancel₀ two_pi_I_ne_zero (mul_left_cancel₀ (exp_ne_zero _) (congrFun h j))
theorem unit_eigenvalue_nonzero {φ : V a → V r} {z : V a} (d : DifferentiableAt ℂ φ (exp_decay_factor z)) (i : Function.Injective (fderiv ℂ φ (exp_decay_factor z))) (v : V r) :
    ∀ᶠ w in 𝓝[≠] z, φ (exp_decay_factor w) ≠ v :=
  (d.hasFDerivAt.comp z (exponential_map_has_fderiv z)).eventually_ne
    ((((fderiv ℂ φ (exp_decay_factor z)).comp (derivation_as_end z)).toLinearMap.exists_antilipschitzWith (LinearMap.ker_eq_bot.2 (i.comp (exponential_map_fderiv_injective z)))).imp fun _ h => h.2)
theorem imaginary_part_shift_nonneg {z : V a} (u : z ∈ full_partition_conditions (3 / 4) a) (j : Fin a) : 0 ≤ (z j).im + 1 := by linarith [u j]
theorem norm_eq_add_of_nonzero {z : V a} (u : z ∈ full_partition_conditions (3 / 4) a) {x : ℝ} (h : x * ∏ j, ‖exp_decay_factor z j‖ ^ R ≤ R') (l : R' ≤ b) (l' : 8 * R ≤ b) :
    x ≤ b * Real.exp (b * ∑ j, ((z j).im + 1)) := by
  simp only [norm_exp_2pi_i_w, ← Real.exp_nat_mul, ← Real.exp_sum] at h
  rw [← le_mul_inv_iff₀ (Real.exp_pos _), ← Real.exp_neg] at h
  refine h.trans (mul_le_mul (Nat.cast_le.2 l) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le b.cast_nonneg)
  rw [← Finset.sum_neg_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.2 l') (imaginary_part_shift_nonneg u j))
  have : 2 * π * (z j).im ≤ 8 * ((z j).im + 1) := by nlinarith [imaginary_part_shift_nonneg u j, Real.pi_le_four, Real.pi_pos]
  have := mul_le_mul_of_nonneg_left this (R.cast_nonneg (α := ℝ))
  push_cast; linarith
theorem norm_power_exp_bound_exponential_map_and_monotone_predicates {z : V a} (u : z ∈ full_partition_conditions (3 / 4) a) (v : ∀ j, |(z j).re| ≤ 1) (l : R * 3 ^ R ≤ b) (l' : R ≤ b) :
    R * (1 + ‖z‖) ^ R ≤ b * Real.exp (b * ∑ j, ((z j).im + 1)) := by
  have s0 : 0 ≤ ∑ j, ((z j).im + 1) := Finset.sum_nonneg fun j _ => imaginary_part_shift_nonneg u j
  have n : ‖z‖ ≤ 2 + ∑ j, ((z j).im + 1) := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => by
    have := Finset.single_le_sum (f := fun j => (z j).im + 1) (fun j _ => imaginary_part_shift_nonneg u j) (Finset.mem_univ j)
    have : |(z j).im| ≤ (z j).im + 2 := abs_le.2 ⟨by linarith [u j], by linarith⟩
    linarith [norm_le_abs_re_add_abs_im (z j), v j]
  generalize ∑ j, ((z j).im + 1) = σ at s0 n
  calc R * (1 + ‖z‖) ^ R ≤ R * (3 * Real.exp σ) ^ R :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp σ]) R) R.cast_nonneg
    _ = (R * 3 ^ R : ℕ) * Real.exp (R * σ) := by push_cast; rw [Real.exp_nat_mul, mul_pow, mul_assoc]
    _ ≤ _ := mul_le_mul (Nat.cast_le.2 l) (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (Nat.cast_le.2 l') s0)) (Real.exp_pos _).le
        b.cast_nonneg

theorem analytic_on_nhd_composition {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (c : group_action_analytic_solution.chart_data_structure D) {y : E → vec_2 D.n ℝ} {z : E} {f : vec_2 D.n ℝ → ℂ}
    (u : ∀ᶠ w in 𝓝 z, y w ∈ D.X) (n : AnalyticAt ℂ (fun w => D.co D.y₀ (y w)) z) (h : galois_descent_framework.analytic_at_point_galois_descent_framework D f (y z)) :
    AnalyticAt ℂ (fun w => f (y w)) z := by
  obtain ⟨φ, p, k⟩ := h
  obtain ⟨L, hL⟩ := c.B.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 c.op.2.2.2.1)
  have e : ∀ x ∈ D.X, L (D.co D.y₀ x) = c.cd x := fun x v => (congrArg L (c.bij.2 x v).2.2).symm.trans (LinearMap.congr_fun hL (c.cd x))
  have t : ContinuousAt y z := by
    refine ContinuousAt.congr (f := fun w => c.pt (L (D.co D.y₀ (y w)))) ?_ (u.mono fun w v => (congrArg c.pt (e _ v)).trans (c.bij.2 _ v).2.1)
    refine ContinuousAt.comp' (g := c.pt) (f := fun w => L (D.co D.y₀ (y w))) ?_
      (ContinuousAt.comp' (g := L) L.continuous_of_finiteDimensional.continuousAt n.continuousAt)
    exact (c.analytic.1 _ ((e _ u.self_of_nhds).symm ▸ (c.bij.2 _ u.self_of_nhds).1)).continuousAt
  exact (AnalyticAt.comp (f := fun w => D.co D.y₀ (y w)) p n).congr (((tendsto_nhdsWithin_iff.2 ⟨t, u⟩).eventually k).mono fun w v => v.symm)

end fast_growing_bounds_algebraic.analytic_diophantine_approximation.divisibility_modular_approximation
