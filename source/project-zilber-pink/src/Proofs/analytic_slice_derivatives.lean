import Proofs.polydisc_topology_properties

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
namespace fast_growing_bounds_algebraic.analytic_diophantine_approximation.abs_val_le_pow
open Finset Filter Topology Function Complex
open scoped Classical Real
variable {a n q m N K d R : ℕ} {p : ℕ → Polynomial ℂ} {ι : Type} {e : V a → ℂ} {z : V a} {j l : Fin a} {S : Finset (Fin a)} {C κ : ℝ} {ξ : ℂ}

abbrev U (a : ℕ) := full_partition_conditions (3 / 4) a
def fiber_set_bounded_dependence_structure (e : V a → ℂ) (z : V a) (j : Fin a) (ξ : ℂ) : ℂ := e (update z j ξ)
def degree_bound_with_growth (j : Fin a) (e : V a → ℂ) (z : V a) : ℂ := fderiv ℂ e z (Pi.single j 1)
def truncated_polynomial_derivative_eval (N : ℕ) (p : ℕ → Polynomial ℂ) (j : Fin a) (e : V a → ℂ) (z : V a) : ℂ := polynomial_derivative_sum N p (fiber_set_bounded_dependence_structure e z j) (z j)
theorem update_preserves_domain (h : z ∈ U a) (j : Fin a) (x : -(3 / 4) < ξ.im) : update z j ξ ∈ U a := fun l => by
  by_cases c : l = j
  exacts [by subst c; simpa using x, by simpa [c] using h l]
theorem Z_satisfies_relation (x : -(3 / 4) < ξ.im) : ∀ᶠ η in 𝓝 ξ, -(3 / 4) < η.im := (isOpen_lt continuous_const continuous_im).mem_nhds x
theorem slice_analytic_at (o : AnalyticOnNhd ℂ e (U a)) (h : z ∈ U a) (j : Fin a) (x : -(3 / 4) < ξ.im) : AnalyticAt ℂ (fiber_set_bounded_dependence_structure e z j) ξ :=
  (o _ (update_preserves_domain h j x)).comp (update_is_analytic z j ξ)
theorem slice_has_deriv_at (o : AnalyticOnNhd ℂ e (U a)) (h : z ∈ U a) (j : Fin a) (x : -(3 / 4) < ξ.im) : HasDerivAt (fiber_set_bounded_dependence_structure e z j) (fiber_set_bounded_dependence_structure (degree_bound_with_growth j e) z j ξ) ξ :=
  (o _ (update_preserves_domain h j x)).differentiableAt.hasFDerivAt.comp_hasDerivAt ξ (hasDerivAt_update z j ξ)
theorem derivative_slice_analytic_on (o : AnalyticOnNhd ℂ e (U a)) : AnalyticOnNhd ℂ (degree_bound_with_growth j e) (U a) := fun z h =>
  ((ContinuousLinearMap.apply ℂ ℂ (Pi.single j 1 : V a)).analyticAt _).comp (o z h).fderiv
theorem iterated_deriv_exp_sum (i : ℕ) (o : AnalyticOnNhd ℂ e (U a)) :
    AnalyticOnNhd ℂ ((degree_bound_with_growth j)^[i] e) (U a) ∧ ∀ z ∈ U a, iteratedDeriv i (fiber_set_bounded_dependence_structure e z j) (z j) = (degree_bound_with_growth j)^[i] e z := by
  induction i generalizing e with
  | zero => exact ⟨o, fun z _ => by simp [fiber_set_bounded_dependence_structure]⟩
  | succ i h =>
    refine ⟨(h (derivative_slice_analytic_on o)).1, fun z c => ?_⟩
    rw [iteratedDeriv_succ', iterate_succ_apply, ← (h (derivative_slice_analytic_on o)).2 z c]
    exact EventuallyEq.iteratedDeriv_eq i ((Z_satisfies_relation (c j)).mono fun η x => (slice_has_deriv_at o c j x).deriv)
theorem polynomial_slice_expansion (o : AnalyticOnNhd ℂ e (U a)) (h : z ∈ U a) : truncated_polynomial_derivative_eval N p j e z = ∑ i ∈ range N, (p i).eval (z j) * (degree_bound_with_growth j)^[i] e z := by
  unfold truncated_polynomial_derivative_eval polynomial_derivative_sum; exact sum_congr rfl fun i _ => by rw [(iterated_deriv_exp_sum i o).2 z h]
theorem polynomial_slice_analytic_on (o : AnalyticOnNhd ℂ e (U a)) : AnalyticOnNhd ℂ (truncated_polynomial_derivative_eval N p j e) (U a) :=
  AnalyticOnNhd.congr set_is_open_analytic_quotient_lift (fun z h => Finset.analyticAt_fun_sum _ fun i _ =>
    (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) j).analyticAt z).aeval_polynomial (p i)).mul ((iterated_deriv_exp_sum i o).1 z h)) fun z h => (polynomial_slice_expansion o h).symm
theorem finite_sum_linearity_bounded_analytic_matrix_approximation (s : Finset ι) (c : ι → ℂ) {g : ℂ → ℂ} {h : ι → ℂ → ℂ} (o : ∀ t ∈ s, AnalyticAt ℂ (h t) ξ)
    (u : ∀ᶠ η in 𝓝 ξ, g η = ∑ t ∈ s, c t * h t η) : polynomial_derivative_sum N p g ξ = ∑ t ∈ s, c t * polynomial_derivative_sum N p (h t) ξ := by
  simp only [polynomial_derivative_sum, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [EventuallyEq.iteratedDeriv_eq i u, iteratedDeriv_fun_sum fun t x => (analyticAt_const.fun_mul (o t x)).contDiffAt, mul_sum]
  exact sum_congr rfl fun t _ => by rw [iteratedDeriv_const_mul_field]; ring
theorem subtraction_linearity_bounded_analytic_matrix_approximation {g h : ℂ → ℂ} (o : AnalyticAt ℂ g ξ) (o' : AnalyticAt ℂ h ξ) : polynomial_derivative_sum N p (g - h) ξ = polynomial_derivative_sum N p g ξ - polynomial_derivative_sum N p h ξ := by
  simp only [polynomial_derivative_sum, ← sum_sub_distrib, ← mul_sub, iteratedDeriv_sub o.contDiffAt o'.contDiffAt]
theorem slice_of_polynomial_slice : fiber_set_bounded_dependence_structure (truncated_polynomial_derivative_eval N p j e) z j = polynomial_derivative_sum N p (fiber_set_bounded_dependence_structure e z j) := funext fun ξ => by
  unfold fiber_set_bounded_dependence_structure truncated_polynomial_derivative_eval fiber_set_bounded_dependence_structure; simp only [update_idem, update_self]
theorem off_diagonal_polynomial_slice (c : l ≠ j) : truncated_polynomial_derivative_eval N p l e (update z j ξ) = polynomial_derivative_sum N p (fiber_set_bounded_dependence_structure e (update z j ξ) l) (z l) := by rw [truncated_polynomial_derivative_eval, update_of_ne c]

theorem third_iterated_fwd_diff_expansion (g : ℂ → ℂ) (ξ : ℂ) : (fwdDiff 1)^[3] g ξ = ∑ k : Fin 4, (![-1, 3, -3, 1] : Fin 4 → ℂ) k * g (ξ + (k : ℕ)) := by
  simp [fwdDiff, Fin.sum_univ_four, add_assoc]; ring_nf
def data_structure_height_bounds_and_theta_series_approximation (S : Finset (Fin a)) : Set (V a) :=
  {z | ∀ l, (-(1 / 2) < (z l).im ∧ |(z l).re| ≤ 5) ∧ (l ∈ S → -(1 / 4) < (z l).im ∧ |(z l).re| < 1)}
def wt (K : ℕ) (S : Finset (Fin a)) (z : V a) : ℝ := Real.exp (2 * π * K * ∑ l ∈ Sᶜ, (z l).im)
theorem restricted_strip_subset_U (h : z ∈ data_structure_height_bounds_and_theta_series_approximation S) : z ∈ U a := fun l => lt_trans (by norm_num) (h l).1.1
theorem update_preserves_weighted_set {S' : Finset (Fin a)} (h : z ∈ data_structure_height_bounds_and_theta_series_approximation S) (u : S' ⊆ S) (x : -(1 / 2) < ξ.im) (y : |ξ.re| ≤ 5) (w : j ∈ S' → -(1 / 4) < ξ.im ∧ |ξ.re| < 1) :
    update z j ξ ∈ data_structure_height_bounds_and_theta_series_approximation S' := fun l => by
  by_cases c : l = j
  · subst c; rw [update_self]; exact ⟨⟨x, y⟩, w⟩
  · rw [update_of_ne c]; exact ⟨(h l).1, fun t => (h l).2 (u t)⟩
theorem weight_insert_factorization (c : l ∉ S) : wt K S (update z l ξ) = wt K (insert l S) z * Real.exp (2 * π * K * ξ.im) := by
  rw [wt, wt, ← Real.exp_add, ← mul_add, compl_insert, ← sum_erase_add _ _ (mem_compl.2 c), update_self]
  congr 3
  exact sum_congr rfl fun t x => by rw [update_of_ne (ne_of_mem_erase x)]
structure structure_involution_properties (K : ℕ) (S : Finset (Fin a)) (C : ℝ) (e : V a → ℂ) : Prop where
  analytic : AnalyticOnNhd ℂ e (U a)
  tau_difference_formula : ∀ j ∉ S, ∀ z ∈ U a, ∀ ξ : ℂ, -(3 / 4) < ξ.im → (fwdDiff 1)^[3] (fiber_set_bounded_dependence_structure e z j) ξ = 0
  extract_witness_from_existential_bounded_field_degree_framework : ∀ z ∈ data_structure_height_bounds_and_theta_series_approximation S, ‖e z‖ ≤ C * wt K S z
  minimizer_stability : ∀ j ∈ S, ∀ z ∈ data_structure_height_bounds_and_theta_series_approximation S, ∀ ξ : ℂ, (z j).im ≤ ξ.im → |ξ.re| < 1 →
    ‖e (update z j ξ) - e z‖ ≤ C * wt K S z * Real.exp (-π * (z j).im) * ‖ξ - z j‖
theorem structure_involution_properties.congr (h : structure_involution_properties K S C e) {e' : V a → ℂ} (u : ∀ z ∈ U a, e z = e' z) : structure_involution_properties K S C e' where
  analytic := h.analytic.congr set_is_open_analytic_quotient_lift u
  tau_difference_formula j x z c ξ y := by
    rw [← h.tau_difference_formula j x z c ξ y, third_iterated_fwd_diff_expansion, third_iterated_fwd_diff_expansion]
    exact sum_congr rfl fun k _ => by rw [fiber_set_bounded_dependence_structure, fiber_set_bounded_dependence_structure, u _ (update_preserves_domain c j (by simpa using y))]
  extract_witness_from_existential_bounded_field_degree_framework z c := u z (restricted_strip_subset_U c) ▸ h.extract_witness_from_existential_bounded_field_degree_framework z c
  minimizer_stability j x z c ξ y w := by rw [← u z (restricted_strip_subset_U c), ← u _ (update_preserves_domain (restricted_strip_subset_U c) j ((restricted_strip_subset_U c j).trans_le y))]; exact h.minimizer_stability j x z c ξ y w
def One (K N : ℕ) (p : ℕ → Polynomial ℂ) (κ : ℝ) : Prop := ∀ (g : ℂ → ℂ) (B : ℝ), AnalyticOnNhd ℂ g {z | -(1 / 2) < z.im} →
  (∀ z : ℂ, -(1 / 2) < z.im → (fwdDiff 1)^[3] g z = 0) →
  (∀ z : ℂ, -(1 / 2) < z.im → |z.re| ≤ 5 → ‖g z‖ ≤ B * Real.exp (2 * π * K * z.im)) →
  ∀ z : ℂ, -(1 / 4) < z.im → |z.re| < 1 → ‖polynomial_derivative_sum N p g z‖ ≤ κ * B ∧ ‖deriv (polynomial_derivative_sum N p g) z‖ ≤ κ * B * Real.exp (-π * z.im)
theorem im_lower_bound_relaxation (x : -(1 / 2) < ξ.im) : -(3 / 4) < ξ.im := lt_trans (by norm_num) x
theorem structure_involution_properties.approximate_function (o : One K N p κ) (h : structure_involution_properties K S C e) (c : l ∉ S) : structure_involution_properties K (insert l S) (κ * C) (truncated_polynomial_derivative_eval N p l e) := by
  have key : ∀ z ∈ data_structure_height_bounds_and_theta_series_approximation (insert l S), _ := fun z x => o (fiber_set_bounded_dependence_structure e z l) (C * wt K (insert l S) z) (fun _ y => slice_analytic_at h.analytic (restricted_strip_subset_U x) l (im_lower_bound_relaxation y))
    (fun _ y => h.tau_difference_formula l c z (restricted_strip_subset_U x) _ (im_lower_bound_relaxation y)) fun ξ y w => by
      rw [mul_assoc, ← weight_insert_factorization c]; exact h.extract_witness_from_existential_bounded_field_degree_framework _ (update_preserves_weighted_set x (subset_insert _ _) y w fun t => (c t).elim)
  have data_bounds_insert : ∀ z ∈ data_structure_height_bounds_and_theta_series_approximation (insert l S), _ := fun z x => (x l).2 (mem_insert_self l S)
  refine ⟨polynomial_slice_analytic_on h.analytic, fun j x z u ξ y => ?_, fun z x => by rw [mul_assoc]; exact (key z x _ (data_bounds_insert z x).1 (data_bounds_insert z x).2).1, fun j x z u ξ y w => ?_⟩
  · have n : l ≠ j := fun t => x (t ▸ mem_insert_self _ _)
    rw [third_iterated_fwd_diff_expansion]
    simp only [fiber_set_bounded_dependence_structure, off_diagonal_polynomial_slice n]
    rw [← finite_sum_linearity_bounded_analytic_matrix_approximation (g := fun _ => 0) univ _ (fun k _ => slice_analytic_at h.analytic (update_preserves_domain u j (by simpa using y)) l (u l)) ((Z_satisfies_relation (u l)).mono fun η t => by
      rw [← h.tau_difference_formula j (fun t => x (mem_insert_of_mem t)) _ (update_preserves_domain u l t) ξ y, third_iterated_fwd_diff_expansion]
      exact sum_congr rfl fun k _ => by rw [fiber_set_bounded_dependence_structure, fiber_set_bounded_dependence_structure, update_comm n])]
    simpa using finite_sum_linearity_bounded_analytic_matrix_approximation (N := N) (p := p) (g := fun _ => 0) (ξ := z l) (∅ : Finset Unit) 0 (h := 0) (by simp) (by simp)
  by_cases n : l = j
  · subst n
    have := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ) (f := fiber_set_bounded_dependence_structure (truncated_polynomial_derivative_eval N p l e) z l) (C := κ * (C * wt K (insert l S) z) * Real.exp (-π * (z l).im))
      (s := {η : ℂ | (z l).im ≤ η.im} ∩ ({η : ℂ | -1 < η.re} ∩ {η : ℂ | η.re < 1})) (x := z l) (y := ξ)
      (fun η t => (slice_analytic_at (polynomial_slice_analytic_on h.analytic) (restricted_strip_subset_U u) l ((restricted_strip_subset_U u l).trans_le t.1)).differentiableAt) (fun η t => by
        obtain ⟨matrix_right_inverse, matrix_left_inverse⟩ := key z u η ((data_bounds_insert z u).1.trans_le t.1) (abs_lt.2 t.2)
        rw [slice_of_polynomial_slice]
        exact matrix_left_inverse.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith [Real.pi_pos, show (z l).im ≤ η.im from t.1]))
          ((norm_nonneg _).trans matrix_right_inverse)))
      ((convex_halfSpace_im_ge _).inter ((convex_halfSpace_re_gt _).inter (convex_halfSpace_re_lt _))) ⟨le_refl (z l).im, abs_lt.1 (data_bounds_insert z u).2⟩ ⟨y, abs_lt.1 w⟩
    simpa only [fiber_set_bounded_dependence_structure, update_eq_self, mul_assoc] using this
  have case_bound : j ∈ S := (mem_insert.1 x).resolve_left (Ne.symm n)
  have v := update_preserves_domain (restricted_strip_subset_U u) j ((restricted_strip_subset_U u j).trans_le y)
  rw [off_diagonal_polynomial_slice n, truncated_polynomial_derivative_eval, ← subtraction_linearity_bounded_analytic_matrix_approximation (slice_analytic_at h.analytic v l (restricted_strip_subset_U u l)) (slice_analytic_at h.analytic (restricted_strip_subset_U u) l (restricted_strip_subset_U u l))]
  refine (o _ (C * wt K (insert l S) z * Real.exp (-π * (z j).im) * ‖ξ - z j‖) (fun _ t => (slice_analytic_at h.analytic v l (im_lower_bound_relaxation t)).sub (slice_analytic_at h.analytic (restricted_strip_subset_U u) l (im_lower_bound_relaxation t)))
    (fun η t => ?_) (fun η t r => ?_) _ (data_bounds_insert z u).1 (data_bounds_insert z u).2).1.trans_eq (by ring)
  · have a1 := h.tau_difference_formula l c _ v η (im_lower_bound_relaxation t)
    have a2 := h.tau_difference_formula l c _ (restricted_strip_subset_U u) η (im_lower_bound_relaxation t)
    rw [third_iterated_fwd_diff_expansion] at a1 a2 ⊢
    simp only [Pi.sub_apply, mul_sub, sum_sub_distrib, a1, a2, sub_zero]
  · have := h.minimizer_stability j case_bound _ (update_preserves_weighted_set u (subset_insert _ _) t r (j := l) fun t => (c t).elim) ξ (by rwa [update_of_ne (Ne.symm n)]) w
    rw [update_of_ne (Ne.symm n), weight_insert_factorization c, update_comm n] at this
    exact this.trans_eq (by ring)
theorem structure_involution_properties.fin (h : structure_involution_properties K univ C e) (x : z ∈ bounded_strip_region a) : ‖e z‖ ≤ C ∧ ∀ j, ‖degree_bound_with_growth j e z‖ ≤ C * Real.exp (-π * (z j).im) := by
  have u : z ∈ data_structure_height_bounds_and_theta_series_approximation univ := fun l => ⟨⟨lt_trans (by norm_num) (x l).2, (x l).1.le.trans (by norm_num)⟩, fun _ => (x l).symm⟩
  have w : wt K univ z = 1 := by simp [wt]
  have b : ‖e z‖ ≤ C := by simpa [w] using h.extract_witness_from_existential_bounded_field_degree_framework z u
  refine ⟨b, fun j => ?_⟩
  have d : HasDerivAt (fun ξ => fiber_set_bounded_dependence_structure e z j (z j + ξ)) (degree_bound_with_growth j e z) ((0 : ℝ) : ℂ) := by
    have := slice_has_deriv_at h.analytic (restricted_strip_subset_U u) j (restricted_strip_subset_U u j)
    rw [fiber_set_bounded_dependence_structure, update_eq_self] at this
    exact HasDerivAt.comp_const_add _ _ (by rwa [ofReal_zero, add_zero])
  refine d.comp_ofReal.le_of_lip' (mul_nonneg ((norm_nonneg _).trans b) (Real.exp_pos _).le) ?_
  have : ∀ᶠ t : ℝ in 𝓝 0, |(z j).re + t| < 1 := (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simpa using (x j).1)
  filter_upwards [this] with t r
  simpa [fiber_set_bounded_dependence_structure, w] using h.minimizer_stability j (mem_univ j) z u (z j + t) (by simp) (by simpa using r)

variable {f : V a → V m} {G : V a → complex_matrix_analytic_diophantine_approximation n q} {v : Fin n → V a → ℂ}
def field_data (f : V a → V m) (G : V a → complex_matrix_analytic_diophantine_approximation n q) (d : ℕ) (v : Fin n → V a → ℂ) : Prop :=
  ∃ A : Fin q → V a → ℂ, (∀ t, transcendental_witness d (U a) f (A t)) ∧ ∀ i, ∀ z ∈ U a, v i z = ∑ t, G z i t * A t z
variable (g : ∀ i k, AnalyticOnNhd ℂ (G · i k) (U a)) (twisted_coeval_term : analytic_with_poly_derivatives R (U a) f) (witt_trunc_lift : zeta_measure_structure R f G)
include g twisted_coeval_term
theorem field_data.analytic (h : field_data f G d v) (i : Fin n) : AnalyticOnNhd ℂ (v i) (U a) := h.elim fun _ h =>
  AnalyticOnNhd.congr set_is_open_analytic_quotient_lift (fun z c => Finset.analyticAt_fun_sum _ fun t _ => (g i t z c).mul ((h.1 t).analytic set_is_open_analytic_quotient_lift twisted_coeval_term.1 z c)) fun z c => (h.2 i z c).symm
include witt_trunc_lift
theorem field_data.disjoint_complement_and_subgroup (h : field_data f G d v) : field_data f G (d + R) fun i => degree_bound_with_growth j (v i) := by
  obtain ⟨A, s, u⟩ := h
  obtain ⟨Ω, o, w⟩ := witt_trunc_lift j
  refine ⟨_, fun t => (transcendental_witness.height_sum_le_bounded_arithmetic_instances_3 univ fun k _ => (s k).mul (o t k)).add ((s t).shift_deriv set_is_open_analytic_quotient_lift twisted_coeval_term j), fun i z c => ?_⟩
  show fderiv ℂ (v i) z (Pi.single j 1) = _
  rw [EventuallyEq.fderiv_eq (eventually_of_mem (set_is_open_analytic_quotient_lift.mem_nhds c) (u i)), (HasFDerivAt.fun_sum fun t _ =>
    (g i t z c).differentiableAt.hasFDerivAt.fun_mul ((s t).analytic set_is_open_analytic_quotient_lift twisted_coeval_term.1 z c).differentiableAt.hasFDerivAt).fderiv]
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, w z c, Matrix.mul_apply,
    mul_add, sum_add_distrib, mul_sum]
  rw [add_comm, sum_comm]
  congr 1
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
theorem field_data.decomposition_preserved_under_polynomial_op (h : field_data f G d v) (dp : ∀ i, (p i).natDegree ≤ 3) (z_mul_J_mem_adjoin : transcendental_witness R (U a) f (· j)) : field_data f G (d + (N + 3) * R) fun i => truncated_polynomial_derivative_eval N p j (v i) := by
  have : ∀ k, field_data f G (d + k * R) fun i => (degree_bound_with_growth j)^[k] (v i) := fun k => by
    induction k with
    | zero => simpa using h
    | succ k u => simpa only [iterate_succ_apply', add_mul, one_mul, add_assoc] using u.disjoint_complement_and_subgroup g twisted_coeval_term witt_trunc_lift (j := j)
  choose A s u using this
  refine ⟨_, fun t => transcendental_witness.height_sum_le_bounded_arithmetic_instances_3 (range N) fun k x => ((z_mul_J_mem_adjoin.poly_eval_comp (dp k)).mul (s k t)).mono (by nlinarith [mem_range.1 x]), fun i z c => ?_⟩
  simp only [polynomial_slice_expansion (h.analytic g twisted_coeval_term i) c, u _ i z c, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
theorem subpolynomial_counting_bound (o : One K N p κ) (dp : ∀ i, (p i).natDegree ≤ 3) (proj_omega_action : ∀ u : Polynomial ℂ, u.natDegree < 3 → ∀ ξ, polynomial_derivative_sum N p u.eval ξ = u.eval 0)
    (z_mul_J_mem_adjoin : ∀ j, transcendental_witness R (U a) f (· j)) (h : field_data f G d v) {θ : Fin n → V a → ℂ} (t : ∀ i z j, ∃ u : Polynomial ℂ, u.natDegree < 3 ∧ fiber_set_bounded_dependence_structure (θ i) z j = u.eval)
    (b : ∀ i, structure_involution_properties K ∅ C fun z => v i z - θ i z) (S : Finset (Fin a)) :
    ∃ v, field_data f G (d + S.card * ((N + 3) * R)) v ∧ ∀ i, structure_involution_properties K S (κ ^ S.card * C) fun z => v i z - θ i (S.piecewise 0 z) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨v, by simpa using h, by simpa using b⟩
  | insert l S c u =>
    obtain ⟨v, h, b⟩ := u
    rw [card_insert_of_notMem c, add_mul, one_mul, ← add_assoc, pow_succ', mul_assoc]
    refine ⟨_, h.decomposition_preserved_under_polynomial_op g twisted_coeval_term witt_trunc_lift dp (z_mul_J_mem_adjoin l), fun i => ((b i).approximate_function o c).congr fun z x => ?_⟩
    obtain ⟨u, u1, double_submodule_via_product⟩ := t i (S.piecewise 0 z) l
    have : fiber_set_bounded_dependence_structure (fun z => v i z - θ i (S.piecewise 0 z)) z l = fiber_set_bounded_dependence_structure (v i) z l - u.eval := funext fun ξ => by
      rw [← double_submodule_via_product]; simp only [fiber_set_bounded_dependence_structure, Pi.sub_apply, update_piecewise_of_notMem _ _ _ c]
    rw [truncated_polynomial_derivative_eval, this, subtraction_linearity_bounded_analytic_matrix_approximation (h := u.eval) (slice_analytic_at (h.analytic g twisted_coeval_term i) x l (x l)) (analyticAt_id.aeval_polynomial u), proj_omega_action u u1, piecewise_insert, ← congrFun double_submodule_via_product 0]
    rfl

end fast_growing_bounds_algebraic.analytic_diophantine_approximation.abs_val_le_pow
