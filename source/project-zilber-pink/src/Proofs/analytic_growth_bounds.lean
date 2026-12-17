import Proofs.matrix_adjoint_smoothness
import Proofs.parametrized_independent_family
import Proofs.bordered_matrix_killing_form

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.analytic_diophantine_approximation.symplectic_change_of_basis
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L Matrix Complex Filter Topology Metric
open almost_complex_lattice_automorphic.group_action_analytic_solution (twisted_discriminant)
open almost_complex_lattice_automorphic.group_action_analytic_solution.bordered_matrix_and_killing_form (membership_preserved_on_X)
variable {D : data_bundle_almost_complex_lattice_automorphic} (K : galois_descent_framework.matrix_inverse_data D) {M b r : ℕ} (k : ℕ) (θ : vec_2 D.n ℝ → V r) (J : Fin (K.N + 1) → Fin r)

def unit_congruence_pair : vec_2 D.n ℝ → ℂ := transfer_structure_congruence.taylor_determinant K.tochart_data_structure fun i x => θ x (J i)
def embed_to_r_vector (y : vec_2 D.n ℝ) : V (r + 1) := Fin.cons (θ y (J 0) ^ (k * (K.N + 1) + 1) / unit_congruence_pair K θ J y ^ k) fun i => θ y i / θ y (J 0)
def unit_factor_of_two (y : vec_2 D.n ℝ) : ℂ := θ y (J 0) * unit_congruence_pair K θ J y ^ k
def trace_norm_weight (i : Fin K.N) (v : Fin K.N → ℂ) : ℂ := θ (K.pt v) (J i.succ) / θ (K.pt v) (J 0)
def off_diag_param (b : ℕ) (y : vec_2 D.n ℝ) : ℝ := b * (1 + (‖y‖ + ‖embed_to_r_vector K k θ J y‖))
theorem compatible_subring_structure.pow {N m e : ℕ} {s : good_tuple_structure_polynomial_representation_and_determinant_solvers N} {F : (Fin N → ℂ) → ℂ} (a : compatible_subring_structure s m e F) (j : ℕ) : compatible_subring_structure s m (e + j) fun v => F v ^ j := by
  simpa using compatible_subring_structure.height_prod_le (Finset.range j) a.1 fun _ => a
theorem evaluation_norm_bound {k N b : ℕ} (h : 1 ≤ b) (bound_composed : k ≤ b) (n : N ≤ b) : k * (N + 1) + 3 ≤ 2 ^ (3 * b) ∧ N + N + N * N + b ≤ 2 ^ (3 * b) ∧
    (b + 2) * b ≤ 2 ^ (3 * b) := by
  have a : (b + 1) ^ 3 ≤ 2 ^ (3 * b) := by rw [mul_comm, pow_mul]; exact Nat.pow_le_pow_left Nat.lt_two_pow_self 3
  have c := Nat.mul_le_mul bound_composed (Nat.add_le_add_right n 1)
  have d := Nat.mul_le_mul n n
  have e : (b + 1) ^ 3 = b * b * b + 3 * (b * b) + 3 * b + 1 := by ring
  rw [mul_add b] at c
  rw [add_mul]
  omega
theorem cell_dimension_bound : K.N ≤ D.n := by
  have := rank_mul_le_left K.A K.B
  rw [K.ad_orthogonality.1, rank_one, Fintype.card_fin] at this
  exact this.trans (rank_le_width _)
variable {k θ}
theorem existence_of_G0_under_T (product_height : group_action_analytic_solution.m_property) (hb : 16 ≤ b) (n : D.n ≤ b) (rho_commutes_with_smul : bounded_chart_structure D K b) (bound_composed : k + 1 ≤ b) (theta_specialization : ∀ i, (θ · i) ∈ D.tempered_analytic_functions)
    (equiv_gamma_in_lie_algebra : unit_congruence_pair K θ J ∈ D.tempered_analytic_functions) (nu : ∀ y ∈ D.X, ‖θ y‖ ≤ nat_poly_bound_growth_bound_predicates b ‖y‖ ∧ 1 ≤ nat_poly_bound_growth_bound_predicates b ‖y‖ * ‖θ y‖) : ∃ s : good_tuple_structure_polynomial_representation_and_determinant_solvers K.N, s.b = b + 1 ∧
      (∀ F, F ∈ s.𝓗 ↔ (fun y => F (K.cd y)) ∈ D.tempered_analytic_functions) ∧ s.U = {v ∈ K.Ω | unit_factor_of_two K (k + 1) θ J (K.pt v) ≠ 0} ∧ s.Z = s.U ∧
      (∀ v, s.h v = unit_factor_of_two K (k + 1) θ J (K.pt v) ∧ s.X v = (off_diag_param K (k + 1) θ J b (K.pt v) ^ (b + 1)) ^ 2 ^ (3 * b + 3)) ∧
      (∀ p, compatible_subring_structure s 3 0 (· p)) ∧ (∀ i, compatible_subring_structure s 3 2 (trace_norm_weight K θ J i)) ∧ (∀ v ∈ s.U, (twisted_discriminant (trace_norm_weight K θ J) v).det ≠ 0) ∧
        compatible_subring_structure s 3 (4 * s.b) fun v => (twisted_discriminant (trace_norm_weight K θ J) v).det⁻¹ := by
  obtain ⟨𝓗, h1, h2, h3, h4⟩ := product_height D K.tochart_data_structure
  have N := (cell_dimension_bound K).trans n
  have mem : ∀ f ∈ D.tempered_analytic_functions, (fun v => f (K.pt v)) ∈ 𝓗 := fun f m => (h1 _).2 (membership_preserved_on_X m fun y hy => by rw [(K.bij.2 y hy).2.1])
  have analytic : ∀ F ∈ 𝓗, AnalyticOnNhd ℂ F K.Ω := fun F m => ((h4 _).1 ((h1 F).1 m).1).congr K.op.1 fun v boolean_component_weight => by
    show F _ = F _; rw [(K.bij.1 v boolean_component_weight).2]
  have iterated_growth : (16 : ℝ) ≤ b := by exact_mod_cast hb
  have x1 : ∀ y, (b : ℝ) ≤ off_diag_param K (k + 1) θ J b y ∧ b * (1 + ‖y‖) ≤ off_diag_param K (k + 1) θ J b y ∧ ‖embed_to_r_vector K (k + 1) θ J y‖ ≤ off_diag_param K (k + 1) θ J b y :=
    fun y => by
      have := norm_nonneg y; have := norm_nonneg (embed_to_r_vector K (k + 1) θ J y)
      exact ⟨by rw [off_diag_param]; nlinarith, by rw [off_diag_param]; nlinarith, by rw [off_diag_param]; nlinarith⟩
  have c0_prime_bound : ∀ y, nat_poly_bound_growth_bound_predicates b ‖y‖ * off_diag_param K (k + 1) θ J b y ≤ off_diag_param K (k + 1) θ J b y ^ (b + 1) ∧ (b : ℝ) ≤ nat_poly_bound_growth_bound_predicates b ‖y‖ := fun y => by
    have := norm_nonneg y
    exact ⟨by rw [pow_succ]; exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (x1 y).2.1 _) (by linarith [(x1 y).1]),
      le_trans (by nlinarith) (le_self_pow₀ (by nlinarith) (by omega))⟩
  have n0_times_c0_cubed_bound : ∀ y, 3 * nat_poly_bound_growth_bound_predicates b ‖y‖ ≤ off_diag_param K (k + 1) θ J b y ^ (b + 1) := fun y => by nlinarith [(x1 y).1, (c0_prime_bound y).1, (c0_prime_bound y).2]
  have reindex_family_via_equiv_structure_transfer_via_reindexing : ∀ p ∈ K.Ω, ∀ v ∈ closedBall p (3 / off_diag_param K (k + 1) θ J b (K.pt p) ^ (b + 1)),
      v ∈ K.Ω ∧ ‖K.pt v - K.pt p‖ ≤ 1 ∧ ‖v‖ ≤ b + 1 := fun p z v boolean_component_weight => by
    obtain ⟨g1, g2⟩ := rho_commutes_with_smul.reindex_family_via_equiv_structure_transfer_via_reindexing _ (K.bij.1 p z).1
    rw [(K.bij.1 p z).2] at g1 g2
    have := (c0_prime_bound (K.pt p)).2
    have d : dist v p ≤ (nat_poly_bound_growth_bound_predicates b ‖K.pt p‖)⁻¹ := le_trans boolean_component_weight (by
      rw [inv_eq_one_div, div_le_div_iff₀ (by linarith [n0_times_c0_cubed_bound (K.pt p)]) (by linarith), one_mul]; exact n0_times_c0_cubed_bound _)
    exact ⟨(g2 v d).1, (g2 v d).2, norm_le_of_mem_closedBall (d.trans (inv_le_one_of_one_le₀ (by linarith))) |>.trans (by linarith)⟩
  let s : good_tuple_structure_polynomial_representation_and_determinant_solvers K.N := ⟨𝓗, K.Ω, {v ∈ K.Ω | unit_factor_of_two K (k + 1) θ J (K.pt v) ≠ 0}, 1, fun v => off_diag_param K (k + 1) θ J b (K.pt v) ^ (b + 1), b + 1,
    K.op.1, analytic, h2, ⟨one_mem _, fun _ _ => one_ne_zero⟩, by omega, fun p z => ⟨by
      push_cast; linarith [n0_times_c0_cubed_bound (K.pt p), (c0_prime_bound (K.pt p)).2], fun v boolean_component_weight => (reindex_family_via_equiv_structure_transfer_via_reindexing p z.1 v boolean_component_weight).1⟩⟩
  have T : ∀ i, compatible_subring_structure s 3 1 fun v => θ (K.pt v) i := fun i => .of_exists_and_bound (mem _ (theta_specialization i)) fun p z v boolean_component_weight => by
    obtain ⟨a1, a2, -⟩ := reindex_family_via_equiv_structure_transfer_via_reindexing p z.1 v boolean_component_weight
    obtain ⟨c1, c2, -⟩ := x1 (K.pt p)
    have := norm_le_insert' (K.pt v) (K.pt p)
    refine (norm_le_pi_norm _ i).trans ((nu _ (K.bij.1 v a1).1).1.trans ((pow_le_pow_left₀ (by positivity)
      (show _ ≤ off_diag_param K (k + 1) θ J b (K.pt p) ^ 2 by nlinarith) b).trans ?_))
    rw [← pow_mul]
    exact (pow_le_pow_right₀ (by linarith) (by omega)).trans_eq (pow_mul _ (b + 1) 2)
  have co : ∀ q, compatible_subring_structure s 3 0 (· q) := fun q => .of_exists_and_bound (h3 q) fun p z v boolean_component_weight => by
    rw [pow_zero, pow_one]
    exact (norm_le_pi_norm _ q).trans ((reindex_family_via_equiv_structure_transfer_via_reindexing p z.1 v boolean_component_weight).2.2.trans (by exact_mod_cast (s.reindex_family_via_equiv_structure_transfer_via_reindexing p z).1))
  have holds_quadratic_form_packing_bounds : ∀ v ∈ K.Ω, unit_congruence_pair K θ J (K.pt v) = (of fun i => Fin.cons (θ (K.pt v) (J i)) fun p =>
      fderiv ℂ (fun w => θ (K.pt w) (J i)) v (Pi.single p 1) : Matrix (Fin (K.N + 1)) (Fin (K.N + 1)) ℂ).det := fun v boolean_component_weight => by
    rw [unit_congruence_pair, transfer_structure_congruence.taylor_determinant, (K.bij.1 v boolean_component_weight).2]
  have W : compatible_subring_structure s 1 (b + 5) fun v => unit_congruence_pair K θ J (K.pt v) := ((matrix_entrywise_bounded_analytic.det (m := 2) (e := 2) (fun i => Fin.cases ((T (J i)).mono (by omega)
    one_le_two) fun p => (T (J i)).shift_deriv p) (by omega) ((Fintype.card_fin _).trans_le (Nat.succ_le_succ N))).congr holds_quadratic_form_packing_bounds).mono one_le_two
      (by show 2 + (b + 1) + 2 ≤ _; omega)
  have T1 := fun i => (T i).mono (m' := 1) (e' := 3 * b) (by omega) (by omega)
  have a : compatible_subring_structure s 1 (3 * b) fun v => unit_factor_of_two K (k + 1) θ J (K.pt v) :=
    (((T (J 0)).mono (by omega) le_rfl).mul (W.pow (k + 1))).mono le_rfl (by omega)
  have hF : (fun v => unit_factor_of_two K (k + 1) θ J (K.pt v)) ∈ 𝓗 := mul_mem (mem _ (theta_specialization (J 0))) (pow_mem (mem _ equiv_gamma_in_lie_algebra) (k + 1))
  have lo : ∀ p ∈ s.Z, 1 ≤ s.X p ^ 2 ^ (3 * b) * ‖unit_factor_of_two K (k + 1) θ J (K.pt p)‖ := fun p z => by
    have X := span_of_pair z
    have n0 := left_ne_zero_of_mul z.2
    have n1 := right_ne_zero_of_mul z.2
    obtain ⟨c1, -, abs_le_one_cases⟩ := x1 (K.pt p)
    obtain ⟨d1, d2⟩ := c0_prime_bound (K.pt p)
    have t : ‖θ (K.pt p)‖ ≤ off_diag_param K (k + 1) θ J b (K.pt p) * ‖θ (K.pt p) (J 0)‖ := (pi_norm_le_iff_of_nonneg (mul_nonneg (by linarith)
      (norm_nonneg _))).2 fun i => by
        rw [← div_le_iff₀ (norm_pos_iff.2 n0), ← norm_div]; exact (norm_le_pi_norm (embed_to_r_vector K (k + 1) θ J (K.pt p)) i.succ).trans abs_le_one_cases
    have t1 : 1 ≤ s.X p * ‖θ (K.pt p) (J 0)‖ := (nu _ (K.bij.1 p z.1).1).2.trans ((mul_le_mul_of_nonneg_left t (by linarith)).trans
      ((mul_assoc _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right d1 (norm_nonneg _))))
    have w : ‖embed_to_r_vector K (k + 1) θ J (K.pt p) 0‖ ≤ s.X p := (norm_le_pi_norm _ 0).trans (abs_le_one_cases.trans (le_trans (by nlinarith) d1))
    have e : θ (K.pt p) (J 0) ^ ((k + 1) * (K.N + 1) + 1 + 1) = embed_to_r_vector K (k + 1) θ J (K.pt p) 0 * unit_factor_of_two K (k + 1) θ J (K.pt p) := by
      rw [embed_to_r_vector, Fin.cons_zero, unit_factor_of_two, mul_left_comm, div_mul_cancel₀ _ n1, pow_succ']
    have u := one_le_pow₀ (n := (k + 1) * (K.N + 1) + 1 + 1) t1
    rw [mul_pow, ← norm_pow, e, norm_mul, ← mul_assoc] at u
    refine u.trans (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left w (by positivity)).trans ?_) (norm_nonneg _))
    rw [← pow_succ]
    exact pow_le_pow_right₀ (by linarith) (evaluation_norm_bound (by omega) bound_composed N).1
  have iterated_tower_bounds := fun i => transfer_growth_bound hF a lo (mem _ (theta_specialization i)) (T1 i)
  have matrix_determinant_diophantine_approximation := transfer_growth_bound hF a lo (mem _ equiv_gamma_in_lie_algebra) (W.mono le_rfl (by omega))
  have descent_approximation_framework := transfer_growth_bound hF a lo (pow_mem (mem _ equiv_gamma_in_lie_algebra) (k + 1)) ((W.pow (k + 1)).mono le_rfl (by omega))
  have hi := inverse_satisfies_growth hF a lo
  have disjoint_complement_and_subgroup : ∀ v ∈ (unit_avoidance_subset hF a lo).U, unit_congruence_pair K θ J (K.pt v) = θ (K.pt v) (J 0) ^ (K.N + 1) * (twisted_discriminant (trace_norm_weight K θ J) v).det := fun v boolean_component_weight =>
    (holds_quadratic_form_packing_bounds v boolean_component_weight.1).trans (group_action_analytic_solution.jacobian_determinant_formula_approximation_data_main (analytic _ (mem _ (theta_specialization (J 0))) v boolean_component_weight.1) (fun i => analytic _ (mem _ (theta_specialization (J i.succ))) v boolean_component_weight.1)
      (left_ne_zero_of_mul boolean_component_weight.2) rfl fun _ => rfl)
  have nz : ∀ v ∈ (unit_avoidance_subset hF a lo).U, θ (K.pt v) (J 0) ≠ 0 ∧ unit_congruence_pair K θ J (K.pt v) ≠ 0 := fun v boolean_component_weight =>
    ⟨left_ne_zero_of_mul boolean_component_weight.2, ne_zero_pow k.succ_ne_zero (right_ne_zero_of_mul boolean_component_weight.2)⟩
  refine ⟨unit_avoidance_subset hF a lo, rfl, h1, rfl, rfl, fun _ => ⟨rfl, rfl⟩, fun q => transfer_growth_bound hF a lo (h3 q) ((co q).mono (by omega) (by omega)),
    fun i => (((iterated_tower_bounds (J i.succ)).mul descent_approximation_framework).mul hi).congr fun v boolean_component_weight => ?_, fun v boolean_component_weight => right_ne_zero_of_mul (disjoint_complement_and_subgroup v boolean_component_weight ▸ (nz v boolean_component_weight).2),
    (((((iterated_tower_bounds (J 0)).pow (K.N + 2)).mul (matrix_determinant_diophantine_approximation.pow k)).mul hi).mono le_rfl (by show _ ≤ 4 * (b + 1); omega)).congr fun v boolean_component_weight => ?_⟩
  · obtain ⟨n0, n1⟩ := nz v boolean_component_weight
    simp only [trace_norm_weight, unit_factor_of_two, Pi.pow_apply]; field_simp
  · obtain ⟨n0, n1⟩ := nz v boolean_component_weight
    have := disjoint_complement_and_subgroup v boolean_component_weight
    refine inv_eq_of_mul_eq_one_right ?_
    simp only [unit_factor_of_two]; field_simp
    rw [pow_succ (unit_congruence_pair K θ J _), this]; ring

end fast_growing_bounds_algebraic.analytic_diophantine_approximation.symplectic_change_of_basis
