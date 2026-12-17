import Proofs.smoothness_elimination_density
import Proofs.weighted_homogeneous_evaluation
import Proofs.bounded_function_subalgebra
import Proofs.operator_eigen_decomposition

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.smoothness_elimination_density.K
open Matrix MvPolynomial W Filter Topology

section
variable {e : ℕ} {R : Type} [CommRing R]
def log_ratio_expr (x : Fin (e + 1) → R) (l : Fin (e + 1) → Fin e → R) : R := (of fun j => (Fin.cons (x j) (l j) : Fin (e + 1) → R)).det
theorem generator_in_submodule_one (x : Fin (e + 1) → R) (l : Fin (e + 1) → Fin e → R) (h : ∀ a, l 0 a = 0) :
    log_ratio_expr x l = x 0 * (of fun j => l j.succ).det := by
  rw [log_ratio_expr, det_succ_row_zero, Fin.sum_univ_succ, Finset.sum_eq_zero fun a _ => by simp [h], add_zero, Fin.val_zero, pow_zero, one_mul]
  rfl
theorem submodule_mul_closed (g : R) (μ : Fin e → R) (x : Fin (e + 1) → R) (l : Fin (e + 1) → Fin e → R) :
    log_ratio_expr (fun j => g * x j) (fun j a => g * l j a + x j * μ a) = g ^ (e + 1) * log_ratio_expr x l := by
  have h : log_ratio_expr (Fin.cons g μ) (Fin.cons 0 (g • (1 : Matrix (Fin e) (Fin e) R))) = g * (g • (1 : Matrix (Fin e) (Fin e) R)).det :=
    generator_in_submodule_one _ _ fun _ => rfl
  rw [det_smul, det_one, mul_one, Fintype.card_fin, ← pow_succ'] at h
  rw [← h, mul_comm]
  refine Eq.trans (congrArg det (Matrix.ext fun j a => ?_)) ((det_mul _ _).trans (congrArg _ (det_transpose _)))
  rw [mul_apply, Fin.sum_univ_succ]
  cases a using Fin.cases with
  | zero => exact ((add_eq_left.2 (Finset.sum_eq_zero fun i _ => mul_zero _)).trans (mul_comm _ _)).symm
  | succ a =>
    show g * l j a + x j * μ a = x j * μ a + ∑ i, l j i * (g * (1 : Matrix (Fin e) (Fin e) R) a i)
    simp only [one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    ring
theorem bordered_det_linear_combination {κ : Type} [Fintype κ] (A : Fin (e + 1) → κ → R) (x : κ → R) (l : κ → Fin e → R) :
    log_ratio_expr (fun j => ∑ i, A j i * x i) (fun j a => ∑ i, A j i * l i a) = ∑ J : Fin (e + 1) → κ, (∏ j, A j (J j)) * log_ratio_expr (x ∘ J) (l ∘ J) := by
  classical
  have h := (detRowAlternating (n := Fin (e + 1)) (R := R)).toMultilinearMap.map_sum
    fun j i => A j i • (Fin.cons (x i) (l i) : Fin (e + 1) → R)
  simp only [MultilinearMap.map_smul_univ, smul_eq_mul] at h
  refine Eq.trans (congrArg det (Matrix.ext fun j a => ?_)) h
  cases a using Fin.cases <;> simp
theorem chain_rule_mv_polynomial {σ : Type} [Fintype σ] {z : ℂ → σ → ℂ} {s : ℂ} {z' : σ → ℂ} (h : ∀ o, HasDerivAt (z · o) (z' o) s)
    (F : MvPolynomial σ ℂ) : HasDerivAt (fun s => eval (z s) F) (∑ o, eval (z s) (pderiv o F) * z' o) s := by
  classical
  induction F using MvPolynomial.induction_on with
  | C r => simpa using hasDerivAt_const s r
  | add p q hp hq => simpa only [map_add, add_mul, Finset.sum_add_distrib] using hp.fun_add hq
  | mul_X p o hp =>
    simp only [map_mul, eval_X]
    refine (hp.fun_mul (h o)).congr_deriv ?_
    simp only [pderiv_mul, map_add, map_mul, eval_X, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
    refine congrArg₂ _ (Finset.sum_congr rfl fun _ _ => by ring) ?_
    rw [Finset.sum_eq_single o (fun i _ h => by rw [pderiv_X_of_ne h.symm]; simp) (by simp)]
    simp
end

variable {D : data_bundle_almost_complex_lattice_automorphic} {M M' k k' : ℕ} {f g : vec_2 D.n ℝ → ℂ} {y : vec_2 D.n ℝ}
theorem bounded_fn_congr (h : D.symplectic_change_of_basis M k f) (e : ∀ y ∈ D.X, g y = f y) : D.symplectic_change_of_basis M k g := by
  refine ⟨matrix_entrywise_analytic_complex_structure_analytic_matrices.P.membership_preserved_on_X h.1 e, fun γ hγ y hy => ?_⟩
  rw [e y hy, e _ (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.group_action_preserves_subset (group_action_analytic_solution.polynomial_data_structure.membership_implies_condition hγ) hy), h.2 γ hγ y hy]
theorem bounded_fn_constant (c : ℂ) : D.symplectic_change_of_basis M 0 fun _ => c := by
  exact ⟨(matrix_entrywise_analytic_complex_structure_analytic_matrices.P.symplectic_family_condition D).algebraMap_mem c, fun _ _ _ _ => by simp⟩
theorem bounded_fn_mul (h : D.symplectic_change_of_basis M k f) (h' : D.symplectic_change_of_basis M k' g) : D.symplectic_change_of_basis M (k + k') fun y => f y * g y := by
  exact ⟨(matrix_entrywise_analytic_complex_structure_analytic_matrices.P.symplectic_family_condition D).mul_mem h.1 h'.1, fun γ hγ y hy => by simp only [h.2 γ hγ y hy, h'.2 γ hγ y hy]; ring⟩
theorem bounded_fn_smul (c : ℂ) (h : D.symplectic_change_of_basis M k f) : D.symplectic_change_of_basis M k fun y => c * f y := by
  simpa using bounded_fn_mul (bounded_fn_constant c) h
theorem bounded_fn_sum {ι : Type} (s : Finset ι) {F : ι → vec_2 D.n ℝ → ℂ} (h : ∀ i ∈ s, D.symplectic_change_of_basis M k (F i)) : D.symplectic_change_of_basis M k fun y => ∑ i ∈ s, F i y := by
  refine ⟨Finset.sum_fn s F ▸ (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.symplectic_family_condition D).sum_mem fun i hi => (h i hi).1, fun γ hγ y hy => ?_⟩
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i hi => (h i hi).2 γ hγ y hy
theorem bounded_fn_prod {ι : Type} (s : Finset ι) {F : ι → vec_2 D.n ℝ → ℂ} {a : ι → ℕ} (h : ∀ i ∈ s, D.symplectic_change_of_basis M (a i) (F i)) :
    D.symplectic_change_of_basis M (∑ i ∈ s, a i) fun y => ∏ i ∈ s, F i y := by
  refine ⟨Finset.prod_fn s F ▸ (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.symplectic_family_condition D).prod_mem fun i hi => (h i hi).1, fun γ hγ y hy => ?_⟩
  simp only [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i hi => (h i hi).2 γ hγ y hy
theorem power_of_bounded_function_q_submodule_and_formal_series (h : D.symplectic_change_of_basis M k f) (n : ℕ) : D.symplectic_change_of_basis M (n * k) fun y => f y ^ n := by
  simpa using bounded_fn_prod (Finset.range n) fun _ _ => h
theorem bounded_fn_weighted_homogeneous_eval {σ : Type} {wt : σ → ℕ} {u : vec_2 D.n ℝ → σ → ℂ} (h : ∀ o, D.symplectic_change_of_basis M (k * wt o) (u · o)) {P : MvPolynomial σ ℂ} {j : ℕ}
    (hP : IsWeightedHomogeneous wt P j) : D.symplectic_change_of_basis M (k * j) fun y => eval (u y) P := by
  simp only [eval_eq]
  refine bounded_fn_sum _ fun μ hμ => bounded_fn_smul _ ?_
  rw [← hP (mem_support_iff.1 hμ), Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum]
  exact bounded_fn_prod _ fun o _ => by rw [smul_eq_mul, mul_left_comm]; exact power_of_bounded_function_q_submodule_and_formal_series (h o) _
theorem bound_monotone_in_modulus (h : D.symplectic_change_of_basis M k f) (d : M ∣ M') : D.symplectic_change_of_basis M' k f := by
  refine ⟨h.1, fun γ hγ => h.2 γ (Subgroup.closure_mono ?_ hγ)⟩
  rintro _ ⟨a, b⟩
  exact ⟨a, fun i j => (Int.natCast_dvd_natCast.2 d).trans (b i j)⟩

variable (D) in
def theta_submodule : Subalgebra ℂ (vec_2 D.n ℝ → ℂ) where
  carrier := {f | D.smooth_decay_condition f}
  mul_mem' := fun ⟨φ, a, b⟩ ⟨φ', a', b'⟩ => ⟨φ * φ', a.mul a', fun y hy => congrArg₂ (· * ·) (b y hy) (b' y hy)⟩
  add_mem' := fun ⟨φ, a, b⟩ ⟨φ', a', b'⟩ => ⟨φ + φ', a.add a', fun y hy => congrArg₂ (· + ·) (b y hy) (b' y hy)⟩
  algebraMap_mem' := fun r => ⟨fun _ => r, differentiableOn_const r, fun _ _ => rfl⟩
theorem mvPoly_eval_analytic {σ K : Type} [CommRing K] (φ : K →+* ℂ) {u : vec_2 D.n ℝ → σ → ℂ} (h : ∀ o, D.smooth_decay_condition (u · o)) (P : MvPolynomial σ K) :
    D.smooth_decay_condition fun y => eval₂ φ (u y) P := by
  induction P using MvPolynomial.induction_on with
  | C r => simpa using (show D.smooth_decay_condition fun _ => φ r from (theta_submodule D).algebraMap_mem _)
  | add p q hp hq => simp only [eval₂_add]; exact (theta_submodule D).add_mem hp hq
  | mul_X p o hp => simp only [eval₂_mul, eval₂_X]; exact (theta_submodule D).mul_mem hp (h o)

variable (D) in
structure local_chart_structure_nonvanishing_interpolation (β : Fin (derivation_as_end D) → vec_2 D.n ℂ) (cd : vec_2 D.n ℝ → Fin (derivation_as_end D) → ℂ) : Prop where
  bs : cartan_matrix_condition D β
  op : IsOpen (saturation_set D β)
  matrix_map_subtype : Convex ℝ (saturation_set D β)
  cp : ContinuousOn (scaled_y0 D β) (saturation_set D β)
  cc : ContinuousOn cd D.X
  co : ∀ y ∈ D.X, ∑ i, cd y i • β i = D.co D.y₀ y
  mem : ∀ v ∈ saturation_set D β, scaled_y0 D β v ∈ D.X ∧ cd (scaled_y0 D β v) = v
  inv : ∀ y ∈ D.X, cd y ∈ saturation_set D β ∧ scaled_y0 D β (cd y) = y
variable {β : Fin (derivation_as_end D) → vec_2 D.n ℂ} {cd : vec_2 D.n ℝ → Fin (derivation_as_end D) → ℂ}
theorem ex (h : m_def_5) (hβ : cartan_matrix_condition D β) : ∃ cd, local_chart_structure_nonvanishing_interpolation D β cd := by
  obtain ⟨-, inj, h1⟩ := h D
  obtain ⟨a, b, -, c, cd, d, e⟩ := h1 β hβ
  refine ⟨cd, hβ, a, b, c, d, e, fun v boolean_component_weight => ?_, fun y hy => ⟨⟨y, hy, (e y hy).symm⟩, ?_⟩⟩
  · obtain ⟨h2, h3⟩ := Function.invFunOn_pos (f := D.co D.y₀) (s := D.X) boolean_component_weight
    exact ⟨h2, hβ.1.fintypeLinearCombination_injective ((e _ h2).trans h3)⟩
  · rw [scaled_y0, e y hy]
    exact inj.leftInvOn_invFunOn hy
variable (c : local_chart_structure_nonvanishing_interpolation D β cd)
include c
theorem local_chart_structure_nonvanishing_interpolation.jet_implies : D.smooth_decay_condition f ↔ DifferentiableOn ℂ (fun v => f (scaled_y0 D β v)) (saturation_set D β) := by
  refine ⟨fun ⟨φ, a, b⟩ => ?_, fun h => ?_⟩
  · refine (a.comp (f := fun v : Fin (derivation_as_end D) → ℂ => ∑ i, v i • β i) (by fun_prop) fun v boolean_component_weight => boolean_component_weight).congr fun v boolean_component_weight => ?_
    rw [b _ (c.mem v boolean_component_weight).1, ← c.co _ (c.mem v boolean_component_weight).1, (c.mem v boolean_component_weight).2]
    rfl
  · obtain ⟨l, e⟩ := (Fintype.linearCombination ℂ β).exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.2 c.bs.1.fintypeLinearCombination_injective)
    have e' : ∀ y ∈ D.X, l (D.co D.y₀ y) = cd y := fun y hy => by
      rw [← c.co y hy]; exact LinearMap.congr_fun e _
    exact ⟨fun ξ => f (scaled_y0 D β (l ξ)), h.comp l.toContinuousLinearMap.differentiableOn (by
      rintro _ ⟨y, hy, rfl⟩; exact (e' y hy).symm ▸ (c.inv y hy).1), fun y hy => by simp only [e' y hy, (c.inv y hy).2]⟩
theorem local_chart_structure_nonvanishing_interpolation.analytic (h : D.smooth_decay_condition f) : AnalyticOnNhd ℂ (fun v => f (scaled_y0 D β v)) (saturation_set D β) := by
  exact fun v boolean_component_weight => automorphic_forms_lie_algebra.analyticity_from_differentiability.analytic (c.jet_implies.1 h) (c.op.mem_nhds boolean_component_weight)
theorem local_chart_structure_nonvanishing_interpolation.matrix_content (h : D.smooth_decay_condition f) : ContinuousOn f D.X := by
  exact ((c.jet_implies.1 h).continuousOn.comp c.cc fun y hy => (c.inv y hy).1).congr fun y hy => congrArg f (c.inv y hy).2.symm
theorem local_chart_structure_nonvanishing_interpolation.directional_derivative_as_complex_deriv (hy : y ∈ D.X) (i : Fin (derivation_as_end D)) (f : vec_2 D.n ℝ → ℂ) :
    prime_span_is_prime D (β i) f y = deriv (fun s : ℂ => f (scaled_y0 D β (cd y + s • Pi.single i 1))) 0 := by
  simp [prime_span_is_prime, scaled_y0, add_smul, Finset.sum_add_distrib, c.co y hy, Pi.single_apply, ite_smul]
theorem local_chart_structure_nonvanishing_interpolation.has_deriv_at_from_fderiv_nonvanishing_interpolation (hy : y ∈ D.X) (i : Fin (derivation_as_end D)) (h : DifferentiableAt ℂ (fun v => f (scaled_y0 D β v)) (cd y)) :
    HasDerivAt (fun s : ℂ => f (scaled_y0 D β (cd y + s • Pi.single i 1)))
      (fderiv ℂ (fun v => f (scaled_y0 D β v)) (cd y) (Pi.single i 1)) 0 := by
  exact h.hasFDerivAt.hasLineDerivAt (Pi.single i 1)
theorem local_chart_structure_nonvanishing_interpolation.finite_dimensional_join (h : D.smooth_decay_condition f) (hy : y ∈ D.X) (i : Fin (derivation_as_end D)) :
    prime_span_is_prime D (β i) f y = fderiv ℂ (fun v => f (scaled_y0 D β v)) (cd y) (Pi.single i 1) := by
  rw [c.directional_derivative_as_complex_deriv hy, (c.has_deriv_at_from_fderiv_nonvanishing_interpolation hy i (c.analytic h _ (c.inv y hy).1).differentiableAt).deriv]
theorem local_chart_structure_nonvanishing_interpolation.over_preserves_membership (h : D.smooth_decay_condition f) (hy : y ∈ D.X) (i : Fin (derivation_as_end D)) :
    HasDerivAt (fun s : ℂ => f (scaled_y0 D β (cd y + s • Pi.single i 1))) (prime_span_is_prime D (β i) f y) 0 := by
  exact c.finite_dimensional_join h hy i ▸ c.has_deriv_at_from_fderiv_nonvanishing_interpolation hy i (c.analytic h _ (c.inv y hy).1).differentiableAt
theorem local_chart_structure_nonvanishing_interpolation.directional_deriv_congr (e : ∀ y ∈ D.X, f y = g y) (hy : y ∈ D.X) (i : Fin (derivation_as_end D)) : prime_span_is_prime D (β i) f y = prime_span_is_prime D (β i) g y := by
  rw [c.directional_derivative_as_complex_deriv hy, c.directional_derivative_as_complex_deriv hy]
  refine EventuallyEq.deriv_eq ?_
  have : Tendsto (fun s : ℂ => cd y + s • (Pi.single i 1 : Fin (derivation_as_end D) → ℂ)) (𝓝 0) (𝓝 (cd y)) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  filter_upwards [this.eventually (c.op.mem_nhds (c.inv y hy).1)] with s hs
  exact e _ (c.mem _ hs).1
theorem local_chart_structure_nonvanishing_interpolation.directional_deriv_polynomial_chain_rule {σ : Type} [Fintype σ] {u : vec_2 D.n ℝ → σ → ℂ} (h : ∀ o, D.smooth_decay_condition (u · o)) (P : MvPolynomial σ ℂ) (hy : y ∈ D.X)
    (i : Fin (derivation_as_end D)) : prime_span_is_prime D (β i) (fun x => eval (u x) P) y = ∑ o, eval (u y) (pderiv o P) * prime_span_is_prime D (β i) (u · o) y := by
  rw [c.directional_derivative_as_complex_deriv hy, (chain_rule_mv_polynomial (z := fun s => u (scaled_y0 D β (cd y + s • Pi.single i 1))) (fun o => c.over_preserves_membership (h o) hy i) P).deriv,
    zero_smul, add_zero, (c.inv y hy).2]
theorem local_chart_structure_nonvanishing_interpolation.det_pgpg_one_minus_p_mul (h : D.smooth_decay_condition f) (h' : D.smooth_decay_condition g) (hy : y ∈ D.X) (i : Fin (derivation_as_end D)) :
    prime_span_is_prime D (β i) (fun x => f x * g x) y = f y * prime_span_is_prime D (β i) g y + g y * prime_span_is_prime D (β i) f y := by
  rw [c.directional_derivative_as_complex_deriv hy, ((c.over_preserves_membership h hy i).fun_mul (c.over_preserves_membership h' hy i)).deriv, zero_smul, add_zero, (c.inv y hy).2]
  ring
theorem local_chart_structure_nonvanishing_interpolation.directional_deriv_linear_combination {σ : Type} [Fintype σ] {u : vec_2 D.n ℝ → σ → ℂ} (h : ∀ o, D.smooth_decay_condition (u · o)) (a : σ → ℂ) (hy : y ∈ D.X)
    (i : Fin (derivation_as_end D)) : prime_span_is_prime D (β i) (fun x => ∑ o, a o * u x o) y = ∑ o, a o * prime_span_is_prime D (β i) (u · o) y := by
  rw [c.directional_derivative_as_complex_deriv hy, (HasDerivAt.fun_sum fun o _ => (c.over_preserves_membership (h o) hy i).const_mul (a o)).deriv]
theorem local_chart_structure_nonvanishing_interpolation.analytic_shift_preserves_analyticity (h : D.smooth_decay_condition f) (i : Fin (derivation_as_end D)) : D.smooth_decay_condition (prime_span_is_prime D (β i) f) := by
  refine c.jet_implies.2 ((((c.analytic h).fderiv.differentiableOn).clm_apply (differentiableOn_const (Pi.single i 1))).congr fun v boolean_component_weight => ?_)
  rw [c.finite_dimensional_join h (c.mem v boolean_component_weight).1, (c.mem v boolean_component_weight).2]
theorem local_chart_structure_nonvanishing_interpolation.determinant_expansion_of_linear_combination {κ : Type} [Fintype κ] {z : vec_2 D.n ℝ → κ → ℂ} (h : ∀ i, D.smooth_decay_condition (z · i)) (A : Fin (derivation_as_end D + 1) → κ → ℂ)
    (hy : y ∈ D.X) : taylor_determinant D β (fun x j => ∑ i, A j i * z x i) y =
      ∑ J : Fin (derivation_as_end D + 1) → κ, (∏ j, A j (J j)) * taylor_determinant D β (fun x => z x ∘ J) y := by
  refine Eq.trans ?_ (bordered_det_linear_combination A (z y) fun i a => prime_span_is_prime D (β a) (z · i) y)
  simp only [taylor_determinant, log_ratio_expr, c.directional_deriv_linear_combination h _ hy]
theorem local_chart_structure_nonvanishing_interpolation.scalar_factor_pulls_from_vandermonde {s : vec_2 D.n ℝ → Fin (derivation_as_end D + 1) → ℂ} (h : ∀ j, D.smooth_decay_condition (s · j)) (hg : D.smooth_decay_condition g) (hy : y ∈ D.X) :
    taylor_determinant D β (fun x j => g x * s x j) y = g y ^ (derivation_as_end D + 1) * taylor_determinant D β s y := by
  refine Eq.trans ?_ (submodule_mul_closed (g y) (fun a => prime_span_is_prime D (β a) g y) (s y) fun j a => prime_span_is_prime D (β a) (s · j) y)
  simp only [taylor_determinant, log_ratio_expr, c.det_pgpg_one_minus_p_mul hg (h _) hy]
theorem local_chart_structure_nonvanishing_interpolation.common_zero_exists_for_analytic_family {ι : Type} [Countable ι] (F : ι → vec_2 D.n ℝ → ℂ) (h : ∀ i, D.smooth_decay_condition (F i)) :
    ∃ y ∈ D.X, ∀ i, F i y = 0 → ∀ x ∈ D.X, F i x = 0 := by
  have := c.op.locallyCompactSpace
  have : Nonempty (saturation_set D β) := ⟨⟨_, (c.inv _ matrix_entrywise_analytic_complex_structure_analytic_matrices.P.zero_mem_V).1⟩⟩
  obtain ⟨v, boolean_component_weight⟩ := (dense_iInter_of_isOpen (f := fun i : {i // ¬∀ x ∈ D.X, F i x = 0} => {v : saturation_set D β | F i (scaled_y0 D β v) ≠ 0})
    (fun i => isOpen_ne_fun (c.jet_implies.1 (h i)).continuousOn.restrict continuous_const) fun i v => by_contra fun hn => i.2 fun x hx => by
      rw [mem_closure_iff_frequently, not_frequently] at hn
      have h1 : ∀ᶠ w in 𝓝 v.1, F i (scaled_y0 D β w) = 0 := by
        rw [← c.op.isOpenEmbedding_subtypeVal.map_nhds_eq]
        exact hn.mono fun w hw => not_not.1 hw
      rw [← (c.inv x hx).2]
      exact (c.analytic (h i)).eqOn_zero_of_preconnected_of_eventuallyEq_zero c.matrix_map_subtype.isPreconnected v.2 h1 (c.inv x hx).1).nonempty
  exact ⟨_, (c.mem _ v.2).1, fun i h0 => by_contra fun hn => Set.mem_iInter.1 boolean_component_weight ⟨i, hn⟩ h0⟩
theorem local_chart_structure_nonvanishing_interpolation.minimal_primes_degree_bound (h : D.smooth_decay_condition f) (h' : D.smooth_decay_condition g) (e : ∀ y ∈ D.X, f y * g y = 0) : (∀ y ∈ D.X, f y = 0) ∨ ∀ y ∈ D.X, g y = 0 := by
  obtain ⟨y, hy, h1⟩ := c.common_zero_exists_for_analytic_family (fun b : Bool => cond b f g) fun b => by cases b <;> assumption
  exact (mul_eq_zero.1 (e y hy)).imp (h1 true) (h1 false)
theorem local_chart_structure_nonvanishing_interpolation.submatrix_2 {r w Δ : ℕ} {z : vec_2 D.n ℝ → Fin r → ℂ} (E : embedding_data_automorphic_transfer_framework D M w z Δ) (M0 : 0 < M') (kappa_injective : 0 < k) {σ : Type} {wt : σ → ℕ}
    {u : vec_2 D.n ℝ → σ → ℂ} (h : ∀ o, D.symplectic_change_of_basis M' (k * wt o) (u · o)) {Q Q' : ℕ} {S : Set _} (hS : is_zariski_dense_subset D M' Q' S) (hQ : k * Q ≤ Q')
    {B : ℝ} (hB : ∀ y ∈ S, ∃ l : ℂ, l ≠ 0 ∧ ∀ i, bounded_integral_element_conjecture_hypothesis_coercions B (l ^ wt i * u y i)) {Δ' : ℕ} (hΔ : Δ * M' ^ D.n ^ 2 * k ^ derivation_as_end D ≤ Δ') :
    theta_function_properties_trace_identities_and_valuation_bounds D.X wt u (derivation_as_end D) Δ' Q B := by
  refine ⟨fun j j' P P' a b e => c.minimal_primes_degree_bound (bounded_fn_weighted_homogeneous_eval h a).1.1 (bounded_fn_weighted_homogeneous_eval h b).1.1 fun y hy => (map_mul _ _ _).symm.trans (e y hy),
    fun j n P a b => (E.dim M' _ n _ M0 (fun i => bounded_fn_weighted_homogeneous_eval h (a i)) b).trans (le_trans ?_ (Nat.mul_le_mul_right _ hΔ)),
    S, hS.1, hB, fun j hj P a => hS.2 _ ((Nat.mul_le_mul_left k hj).trans hQ) _ (bounded_fn_weighted_homogeneous_eval h a)⟩
  rw [mul_assoc _ (k ^ _), ← mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by rw [mul_add]; omega) _)

end almost_complex_lattice_automorphic.smoothness_elimination_density.K
