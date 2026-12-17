import Mathlib
import Proofs.multivariate_system_framework

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ideal_geometry_conjectures.multivariate_system_framework.bounded_families_cusp_forms

noncomputable section

open Filter Topology ideal_geometry_conjectures.F ideal_geometry_conjectures.multivariate_system_framework

theorem eventually_one_le_m : ∀ᶠ m in good_element_structure_graded_factorization_step, 1 ≤ m :=
  Filter.Eventually.filter_mono (hyperfilter_le_cofinite.trans_eq Nat.cofinite_eq_atTop)
    (eventually_ge_atTop 1)

theorem nonempty_configuration_exists {α : Type} {T : ℕ → ℝ} (hT : ideal_geometry_conjectures.GL.spectral_decomposition_core T) {S : finite_set_sequence α} (hB : growth_param_conditions T S)
    {P : ℕ → α → Prop} (hP : is_pull_family S P) : ∃ m x, x ∈ S m ∧ P m x := by
  obtain ⟨η, -, hb⟩ := hB
  obtain ⟨m, hm1, exponential_inverse_for_level_two⟩ := (hb.and hP).exists
  have h0 : 0 < T m ^ η := Real.rpow_pos_of_pos (lt_of_lt_of_le one_pos (hT.2 m)) _
  have hc : 0 < (S m).card := by exact_mod_cast h0.trans_le hm1
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hc
  exact ⟨m, x, hx, exponential_inverse_for_level_two x hx⟩

theorem mv_poly_X_times_C_total_degree {σ : Type} (v : σ) (z : ℂ) :
    (MvPolynomial.X v * MvPolynomial.C z : MvPolynomial σ ℂ).totalDegree ≤ 1 := by
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_C]

theorem mv_poly_X_total_degree_bounded_families_cusp_forms {σ : Type} (v : σ) :
    (MvPolynomial.X v : MvPolynomial σ ℂ).totalDegree ≤ 1 := by
  rw [MvPolynomial.totalDegree_X]

theorem is_proposition_alias_equivalences_2 : ideal_geometry_conjectures.multivariate_system_framework.all_constraints_degree_one := by
  intro n k c c' pr a ζ l
  rcases l with e | l
  · simp only [separation_structure_from_polynomial_data, Sum.elim_inl]
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
    · exact (MvPolynomial.totalDegree_add _ _).trans (max_le (mv_poly_X_times_C_total_degree _ _) (mv_poly_X_total_degree_bounded_families_cusp_forms _))
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      exact (MvPolynomial.totalDegree_add _ _).trans (max_le (mv_poly_X_times_C_total_degree _ _) (mv_poly_X_total_degree_bounded_families_cusp_forms _))
  · simp only [separation_structure_from_polynomial_data, Sum.elim_inr]
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ (mv_poly_X_total_degree_bounded_families_cusp_forms _))
    rw [MvPolynomial.totalDegree_C]
    exact zero_le_one

theorem is_proposition_alias_equivalences_3 : ideal_geometry_conjectures.multivariate_system_framework.constraints_satisfied_at_solution := by
  intro n k c c' pr quadratic_form_bound_span a d ζ h l
  obtain ⟨-, -, h_lift_preserves_pair, h_linear_map⟩ := h
  rcases l with e | l
  · obtain ⟨-, hm, -⟩ := h_lift_preserves_pair e
    simp only [mem_pow_mul_E] at hm
    simp only [separation_structure_from_polynomial_data, Sum.elim_inl, map_sub, map_add, map_mul, MvPolynomial.eval_X,
      MvPolynomial.eval_C]
    linear_combination hm
  · simp only [separation_structure_from_polynomial_data, Sum.elim_inr, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C]
    linear_combination h_linear_map l

theorem is_proposition_alias_equivalences_4 : ideal_geometry_conjectures.multivariate_system_framework.constraint_transfer := by
  intro n k c c' pr quadratic_form_bound_span T a d d' ζ ζ' h h' hr
  obtain ⟨⟨hG, hIm, -, -⟩, -, hn, hasFDeriv_re_of_hasDerivAt, hasFDeriv_im_of_hasDerivAt⟩ := h
  obtain ⟨⟨-, -, hp', -⟩, hd', -, -, -⟩ := h'
  refine ⟨⟨hG, hIm, fun e => ⟨(hp' e).1, ?_, (hp' e).2.2⟩, fun l => ?_⟩, hd', hn, hasFDeriv_re_of_hasDerivAt, hasFDeriv_im_of_hasDerivAt⟩
  · have h1 := hr (Sum.inl e)
    simp only [separation_structure_from_polynomial_data, Sum.elim_inl, map_sub, map_add, map_mul, MvPolynomial.eval_X,
      MvPolynomial.eval_C] at h1
    simp only [mem_pow_mul_E]
    linear_combination h1
  · have h1 := hr (Sum.inr l)
    simp only [separation_structure_from_polynomial_data, Sum.elim_inr, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C] at h1
    linear_combination h1

theorem condition_monotone_in_T {n k c c' : ℕ} {pr : Fin c → Fin n × Fin n}
    {quadratic_form_bound_span : Finset (MvPolynomial (sum_index_type n k) ℂ)} {T T' : ℝ} (hT : T ≤ T') {a : Fin c' → Fin k → ℤ}
    {d : matrix_linear_index_type c c' → ℤ} {ζ : sum_index_type n k → ℂ} (h : bounded_mixture_condition pr quadratic_form_bound_span T a d ζ) : bounded_mixture_condition pr quadratic_form_bound_span T' a d ζ :=
  ⟨h.1, fun e => (h.2.1 e).trans hT, fun v => (h.2.2.1 v).trans hT, h.2.2.2.1, h.2.2.2.2⟩

def flatten_fin_sum_index {n k : ℕ} (z : sum_index_type n k → ℂ) : Fin (n + k) → ℂ := fun i => z (finSumFinEquiv.symm i)

theorem flatten_fin_sum_inverse {n k : ℕ} (z : sum_index_type n k → ℂ) : shifted_complex_vec (flatten_fin_sum_index z) = z := by
  funext v
  simp [shifted_complex_vec, flatten_fin_sum_index]

theorem eval_injective_bounded_families_cusp_forms {n k : ℕ} {x y : Fin (n + k) → ℂ} (h : shifted_complex_vec x = shifted_complex_vec y) : x = y := by
  funext i
  have h1 := congrFun h (finSumFinEquiv.symm i)
  simpa [shifted_complex_vec] using h1

theorem preserves_relation_under_eval {n k c c' : ℕ} {pr : Fin c → Fin n × Fin n}
    {quadratic_form_bound_span : Finset (MvPolynomial (sum_index_type n k) ℂ)} {T : ℕ → ℝ} {a : ℕ → Fin c' → Fin k → ℤ} {m : ℕ}
    {p : Fin (n + k) → ℂ} (h : is_degenerate_point (make_system pr quadratic_form_bound_span T a) m p) : analytic_degeneration_multivariate_system_framework pr quadratic_form_bound_span (a m) (shifted_complex_vec p) := by
  obtain ⟨d, ζ, hd, hζ, h0, kernel_nonzero, hR, hH⟩ := h
  refine ⟨d, fun s => shifted_complex_vec (ζ s), hd, ?_, ?_, ?_, hR, hH⟩
  · rw [analyticAt_pi_iff]
    intro v
    have hp : AnalyticAt ℂ (fun x : Fin (n + k) → ℂ => x (finSumFinEquiv v)) (ζ 0) :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + k) => ℂ)
        (finSumFinEquiv v)).analyticAt _
    exact hp.comp hζ
  · show shifted_complex_vec (ζ 0) = shifted_complex_vec p
    rw [h0]
  · intro homogeneous_form_eval_diophantine_approximation_main_2
    apply kernel_nonzero
    filter_upwards [homogeneous_form_eval_diophantine_approximation_main_2] with s hs
    exact eval_injective_bounded_families_cusp_forms hs

theorem is_proposition_alias_equivalences_5 : ideal_geometry_conjectures.multivariate_system_framework.no_good_solution_implies_main := by
  intro H n k c c' pr quadratic_form_bound_span ε hε
  classical
  by_contra kernel_nonzero
  have key : ∀ c0 : ℝ, ∃ T : ℝ, 1 ≤ T ∧ ∃ (a : Fin c' → Fin k → ℤ) (pure_shimura_bounds_composite_structure : Finset (sum_index_type n k → ℂ)),
      (∀ ζ ∈ pure_shimura_bounds_composite_structure, ∃ d : matrix_linear_index_type c c' → ℤ, bounded_mixture_condition pr quadratic_form_bound_span T a d ζ) ∧ c0 * T ^ ε < (pure_shimura_bounds_composite_structure.card : ℝ) ∧
      ∀ p ∈ pure_shimura_bounds_composite_structure, ¬ analytic_degeneration_multivariate_system_framework pr quadratic_form_bound_span a p := by
    intro c0
    by_contra h'
    apply kernel_nonzero
    refine ⟨c0, fun T hT a pure_shimura_bounds_composite_structure pure_shimura_hypothesis hc => ?_⟩
    by_contra h''
    exact h' ⟨T, hT, a, pure_shimura_bounds_composite_structure, pure_shimura_hypothesis, hc, fun p hp hA => h'' ⟨p, hp, hA⟩⟩
  choose T analytic_approx_3 a pure_shimura_bounds_composite_structure pure_shimura_hypothesis hc hA using fun m : ℕ => key (m : ℝ)
  choose G hG using pure_shimura_hypothesis
  let T' : ℕ → ℝ := fun m => max (T m) m
  let S : finite_set_sequence_pair (n + k) 0 := fun m => (pure_shimura_bounds_composite_structure m).image (fun z => (flatten_fin_sum_index z, (0 : Fin 0 → ℂ)))
  let g : ℕ → X (n + k) 0 → matrix_linear_index_type c c' → ℤ :=
    fun m x => if h : shifted_complex_vec x.1 ∈ pure_shimura_bounds_composite_structure m then G m (shifted_complex_vec x.1) h else 0
  refine H n k c c' pr quadratic_form_bound_span T' a S g ?_ ?_ ?_
  · refine ⟨?_, fun m => le_trans (analytic_approx_3 m) (le_max_left _ _)⟩
    have h1 : Tendsto (fun m : ℕ => (m : ℝ)) good_element_structure_graded_factorization_step atTop :=
      tendsto_natCast_atTop_atTop.mono_left
        (hyperfilter_le_cofinite.trans_eq Nat.cofinite_eq_atTop)
    exact tendsto_atTop_mono (fun m => le_max_right _ _) h1
  · refine Filter.Eventually.of_forall fun m x hx => ?_
    obtain ⟨z, hz, hzx⟩ := Finset.mem_image.mp hx
    have hx1 : shifted_complex_vec x.1 ∈ pure_shimura_bounds_composite_structure m := by
      rw [← hzx, flatten_fin_sum_inverse]
      exact hz
    have hg : g m x = G m (shifted_complex_vec x.1) hx1 := dif_pos hx1
    refine ⟨?_, ?_⟩
    · show bounded_mixture_condition pr quadratic_form_bound_span (T' m) (a m) (g m x) (shifted_complex_vec x.1)
      rw [hg]
      exact condition_monotone_in_T (le_max_left _ _) (hG m _ hx1)
    · intro h_min_bound_2
      exact hA m _ hx1 (preserves_relation_under_eval h_min_bound_2)
  · refine ⟨min ε 1, lt_min hε one_pos, ?_⟩
    filter_upwards [eventually_one_le_m] with m hm
    have hcard : (S m).card = (pure_shimura_bounds_composite_structure m).card := by
      refine Finset.card_image_of_injective _ (fun z w hzw => ?_)
      have h1 := congrArg (fun x : X (n + k) 0 => shifted_complex_vec x.1) hzw
      simpa [flatten_fin_sum_inverse] using h1
    rw [hcard]
    have hc' := hc m
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have h_one_le_t_pow_2 : 1 ≤ T m ^ ε := Real.one_le_rpow (analytic_approx_3 m) hε.le
    rcases le_total (T m) (m : ℝ) with h | h
    · have e : T' m = m := max_eq_right h
      rw [e]
      calc (m : ℝ) ^ min ε 1 ≤ (m : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hm1 (min_le_right _ _)
        _ = m := Real.rpow_one _
        _ ≤ m * T m ^ ε := le_mul_of_one_le_right (by linarith) h_one_le_t_pow_2
        _ ≤ _ := hc'.le
    · have e : T' m = T m := max_eq_left h
      rw [e]
      calc T m ^ min ε 1 ≤ T m ^ ε :=
            Real.rpow_le_rpow_of_exponent_le (analytic_approx_3 m) (min_le_left _ _)
        _ ≤ m * T m ^ ε := le_mul_of_one_le_left (by linarith) hm1
        _ ≤ _ := hc'.le

theorem log_sq_le_pow (η : ℝ) (hη : 0 < η) (x : ℝ) (hx : 1 ≤ x) :
    Real.log x ^ 2 ≤ (4 / η ^ 2) * x ^ η := by
  have h0 : 0 ≤ Real.log x := Real.log_nonneg hx
  have h1 : Real.log x ≤ x ^ (η / 2) / (η / 2) :=
    Real.log_le_rpow_div (by linarith) (by linarith)
  have h2 : (x ^ (η / 2)) ^ 2 = x ^ η := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    congr 1
    push_cast
    ring
  have eta_bound : η ≠ 0 := hη.ne'
  calc Real.log x ^ 2 ≤ (x ^ (η / 2) / (η / 2)) ^ 2 := pow_le_pow_left₀ h0 h1 2
    _ = (4 / η ^ 2) * (x ^ (η / 2)) ^ 2 := by
      field_simp
      ring
    _ = _ := by rw [h2]

def strip_index {N : ℕ} (T : ℕ → ℝ) (m : ℕ) (x : X N 0) (j : Fin N) : Fin 3 :=
  if auxiliary_structure_hypotheses_transcendence_flatness_framework T m < (x.1 j).im then 0 else if (x.1 j).im < -auxiliary_structure_hypotheses_transcendence_flatness_framework T m then 1 else 2

theorem threshold_nonneg (T : ℕ → ℝ) (m : ℕ) : 0 ≤ auxiliary_structure_hypotheses_transcendence_flatness_framework T m := by
  unfold auxiliary_structure_hypotheses_transcendence_flatness_framework
  positivity

theorem sign_vector_existence_main_result : ideal_geometry_conjectures.multivariate_system_framework.sign_vector_existence := by
  intro hP n k c c' pr quadratic_form_bound_span T a S g hT h_extra_50 h_growth_conditions_2 hMax
  classical
  let F : (Fin (n + k) → Fin 3) → finite_set_sequence_pair (n + k) 0 :=
    fun P m => (S m).filter (fun x => strip_index T m x = P)
  obtain ⟨P, S', hs, hb, hsF⟩ := hP (X (n + k) 0) T hT.1 S (Fin (n + k) → Fin 3) F h_growth_conditions_2
    (Filter.Eventually.of_forall fun m x hx => ⟨_, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩)
  have hpat : ∀ m, ∀ x ∈ S' m, strip_index T m x = P := fun m x hx =>
    (Finset.mem_filter.mp (hsF m hx)).2
  let σ : Fin (n + k) → ℝ := fun j => if P j = 1 then -1 else 1
  refine ⟨S', σ, hs, hb, ?_, ?_, ?_⟩
  · intro j
    by_cases h : P j = 1
    · right
      simp [σ, h]
    · left
      simp [σ, h]
  · intro i
    show (if P (Fin.castAdd k i) = 1 then (-1 : ℝ) else 1) = 1
    rw [if_neg]
    intro hPi
    obtain ⟨m, x, hx, h_config_exists⟩ := nonempty_configuration_exists hT hb (holds_respects_refinement h_extra_50 hs)
    have hIm : 1 / 2 ≤ (x.1 (Fin.castAdd k i)).im := by
      have h1 := h_config_exists.1.2.2.2.2 i
      simpa [shifted_complex_vec] using h1
    have hp1 : strip_index T m x (Fin.castAdd k i) = 1 := by rw [hpat m x hx]; exact hPi
    unfold strip_index at hp1
    have hL := threshold_nonneg T m
    split_ifs at hp1 with h1 h2
    · exact absurd hp1 (by decide)
    · linarith
    · exact absurd hp1 (by decide)
  · intro j hj
    have p_j_eq_two_false : P j = 2 → False := by
      intro h2
      apply hj
      rw [← hMax S' hs hb]
      show _ ∈ ideal_geometry_conjectures.GL.loc_approximating_set T S'
      intro η hη
      refine ⟨4 / η ^ 2, Filter.Eventually.of_forall fun m' => ⟨0, fun y hy => ?_⟩⟩
      have hsum : ∑ i, (((Pi.single j (1 : ℚ) : Fin (n + k) → ℚ) i : ℚ) : ℝ) * (y.1 i).im =
          (y.1 j).im := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro b _ hb'
          simp [Pi.single_eq_of_ne hb']
        · intro hj'
          exact absurd (Finset.mem_univ j) hj'
      have hy2 : strip_index T m' y j = 2 := by rw [hpat m' y hy]; exact h2
      unfold strip_index at hy2
      have hb2 : |(y.1 j).im| ≤ auxiliary_structure_hypotheses_transcendence_flatness_framework T m' := by
        split_ifs at hy2 with h1 h2'
        · exact absurd hy2 (by decide)
        · exact absurd hy2 (by decide)
        · rw [abs_le]
          constructor <;> linarith
      rw [hsum, sub_zero]
      exact hb2.trans (log_sq_le_pow η hη (T m') (hT.2 m'))
    refine Filter.Eventually.of_forall fun m x hx => ?_
    have hpj : strip_index T m x j = P j := congrFun (hpat m x hx) j
    unfold strip_index at hpj
    split_ifs at hpj with h1 h2
    · have hσ : σ j = 1 := by simp [σ, ← hpj]
      show auxiliary_structure_hypotheses_transcendence_flatness_framework T m < σ j * (x.1 j).im
      rw [hσ, one_mul]
      exact h1
    · have hσ : σ j = -1 := by simp [σ, ← hpj]
      show auxiliary_structure_hypotheses_transcendence_flatness_framework T m < σ j * (x.1 j).im
      rw [hσ]
      linarith
    · exact (p_j_eq_two_false hpj.symm).elim

section delta_nu_condition

variable {N ℓ : ℕ} {T : ℕ → ℝ} {S : finite_set_sequence_pair N ℓ}

theorem bounded_family_eq_subst {f g : ℕ → X N ℓ → ℂ} (h : has_analytic_factorization T S f) (e : f = g) : has_analytic_factorization T S g := e ▸ h

theorem bounded_const_one (h_aeval_invariance : constants_and_coordinates_in_class_analytic_properties_cover_refinement) (hT : Tendsto T good_element_structure_graded_factorization_step atTop) : has_analytic_factorization T S (fun _ _ => (1 : ℂ)) :=
  (h_aeval_invariance N ℓ T hT S).1

theorem bounded_projection (h_aeval_invariance : constants_and_coordinates_in_class_analytic_properties_cover_refinement) (hT : Tendsto T good_element_structure_graded_factorization_step atTop) (i : Fin N) :
    has_analytic_factorization T S (fun _ x => x.1 i) :=
  (h_aeval_invariance N ℓ T hT S).2 i

theorem bounded_scalar_mult_bounded_families_cusp_forms (cover_refinement : closure_under_scalar_mult_analytic_properties_cover_refinement) (hT : Tendsto T good_element_structure_graded_factorization_step atTop) (a : ℕ → ℂ) {f : ℕ → X N ℓ → ℂ}
    (hf : has_analytic_factorization T S f) : has_analytic_factorization T S (fun m x => a m * f m x) := cover_refinement N ℓ T hT S a f hf

theorem bounded_constant_sequence (cover_refinement : closure_under_scalar_mult_analytic_properties_cover_refinement) (h_aeval_invariance : constants_and_coordinates_in_class_analytic_properties_cover_refinement) (hT : Tendsto T good_element_structure_graded_factorization_step atTop) (a : ℕ → ℂ) :
    has_analytic_factorization T S (fun m _ => a m) :=
  bounded_family_eq_subst (bounded_scalar_mult_bounded_families_cusp_forms cover_refinement hT a (bounded_const_one h_aeval_invariance hT)) (by funext m x; simp)

theorem bounded_add_bounded_families_cusp_forms (witness_exists_4 : sum_closure_property_analytic_properties_cover_refinement) (hT : Tendsto T good_element_structure_graded_factorization_step atTop) {f g : ℕ → X N ℓ → ℂ} (hf : has_analytic_factorization T S f)
    (hg : has_analytic_factorization T S g) : has_analytic_factorization T S (fun m x => f m x + g m x) := witness_exists_4 N ℓ T hT S f g hf hg

theorem bounded_mul_bounded_families_cusp_forms (h1b : main_theorem_chain_1_elliptic_curve_torsion_height_bounds) (hT : Tendsto T good_element_structure_graded_factorization_step atTop) {f g : ℕ → X N ℓ → ℂ} (hf : has_analytic_factorization T S f)
    (hg : has_analytic_factorization T S g) : has_analytic_factorization T S (fun m x => f m x * g m x) := h1b N ℓ T hT S f g hf hg

theorem bounded_sub_bounded_families_cusp_forms (witness_exists_4 : sum_closure_property_analytic_properties_cover_refinement) (cover_refinement : closure_under_scalar_mult_analytic_properties_cover_refinement) (hT : Tendsto T good_element_structure_graded_factorization_step atTop) {f g : ℕ → X N ℓ → ℂ}
    (hf : has_analytic_factorization T S f) (hg : has_analytic_factorization T S g) : has_analytic_factorization T S (fun m x => f m x - g m x) :=
  bounded_family_eq_subst (bounded_add_bounded_families_cusp_forms witness_exists_4 hT hf (bounded_scalar_mult_bounded_families_cusp_forms cover_refinement hT (fun _ => -1) hg)) (by funext m x; ring)

theorem bounded_finset_sum_bounded_families_cusp_forms (witness_exists_4 : sum_closure_property_analytic_properties_cover_refinement) (cover_refinement : closure_under_scalar_mult_analytic_properties_cover_refinement) (h_aeval_invariance : constants_and_coordinates_in_class_analytic_properties_cover_refinement) (hT : Tendsto T good_element_structure_graded_factorization_step atTop) {ι : Type}
    (s : Finset ι) (f : ι → ℕ → X N ℓ → ℂ) (hf : ∀ i ∈ s, has_analytic_factorization T S (f i)) :
    has_analytic_factorization T S (fun m x => ∑ i ∈ s, f i m x) := by
  classical
  revert hf
  refine Finset.induction_on s ?_ ?_
  · intro _
    exact bounded_family_eq_subst (bounded_constant_sequence cover_refinement h_aeval_invariance hT (fun _ => 0)) (by funext m x; simp)
  · intro a s ha ih hf
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    exact bounded_family_eq_subst (bounded_add_bounded_families_cusp_forms witness_exists_4 hT h1 h2) (by funext m x; rw [Finset.sum_insert ha])

theorem tendsto_finset_prod_2 (h1b : main_theorem_chain_1_elliptic_curve_torsion_height_bounds) (h_aeval_invariance : constants_and_coordinates_in_class_analytic_properties_cover_refinement) (hT : Tendsto T good_element_structure_graded_factorization_step atTop) {ι : Type}
    (s : Finset ι) (f : ι → ℕ → X N ℓ → ℂ) (hf : ∀ i ∈ s, has_analytic_factorization T S (f i)) :
    has_analytic_factorization T S (fun m x => ∏ i ∈ s, f i m x) := by
  classical
  revert hf
  refine Finset.induction_on s ?_ ?_
  · intro _
    exact bounded_family_eq_subst (bounded_const_one h_aeval_invariance hT) (by funext m x; simp)
  · intro a s ha ih hf
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    exact bounded_family_eq_subst (bounded_mul_bounded_families_cusp_forms h1b hT h1 h2) (by funext m x; rw [Finset.prod_insert ha])

theorem tendsto_pow (h1b : main_theorem_chain_1_elliptic_curve_torsion_height_bounds) (h_aeval_invariance : constants_and_coordinates_in_class_analytic_properties_cover_refinement) (hT : Tendsto T good_element_structure_graded_factorization_step atTop) {f : ℕ → X N ℓ → ℂ}
    (hf : has_analytic_factorization T S f) (k : ℕ) : has_analytic_factorization T S (fun m x => f m x ^ k) := by
  induction k with
  | zero => exact bounded_family_eq_subst (bounded_const_one h_aeval_invariance hT) (by funext m x; simp)
  | succ k ih => exact bounded_family_eq_subst (bounded_mul_bounded_families_cusp_forms h1b hT ih hf) (by funext m x; ring)

theorem tendsto_mvpolynomial_eval (witness_exists_4 : sum_closure_property_analytic_properties_cover_refinement) (h1b : main_theorem_chain_1_elliptic_curve_torsion_height_bounds) (cover_refinement : closure_under_scalar_mult_analytic_properties_cover_refinement) (h_aeval_invariance : constants_and_coordinates_in_class_analytic_properties_cover_refinement)
    (hT : Tendsto T good_element_structure_graded_factorization_step atTop) {K : Type} [Fintype K] (a : K → ℕ → X N ℓ → ℂ)
    (ha : ∀ k, has_analytic_factorization T S (a k)) (Q : ℕ → MvPolynomial K ℂ) (δ : ℕ)
    (hQ : ∀ m, (Q m).totalDegree ≤ δ) :
    has_analytic_factorization T S (fun m x => MvPolynomial.eval (fun k => a k m x) (Q m)) := by
  classical
  let A : Finset (K →₀ ℕ) := Finset.univ.image
    (fun α : K → Fin (δ + 1) => Finsupp.equivFunOnFinite.symm (fun k => (α k : ℕ)))
  have hsub : ∀ m, (Q m).support ⊆ A := by
    intro m d hd
    have h1 := MvPolynomial.le_totalDegree hd
    have hk : ∀ k, d k ≤ δ := by
      intro k
      by_cases hk : k ∈ d.support
      · calc d k ≤ ∑ i ∈ d.support, d i := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hk
          _ = d.sum (fun _ e => e) := rfl
          _ ≤ δ := h1.trans (hQ m)
      · rw [Finsupp.notMem_support_iff.mp hk]
        exact Nat.zero_le _
    refine Finset.mem_image.mpr ⟨fun k => ⟨d k, Nat.lt_succ_of_le (hk k)⟩, Finset.mem_univ _, ?_⟩
    ext k
    simp
  have e : (fun m x => MvPolynomial.eval (fun k => a k m x) (Q m)) =
      fun m x => ∑ d ∈ A, (Q m).coeff d * ∏ k, a k m x ^ d k := by
    funext m x
    rw [MvPolynomial.eval_eq']
    refine Finset.sum_subset (hsub m) ?_
    intro d _ hd
    rw [MvPolynomial.notMem_support_iff.mp hd, zero_mul]
  rw [e]
  refine bounded_finset_sum_bounded_families_cusp_forms witness_exists_4 cover_refinement h_aeval_invariance hT A _ fun d _ => ?_
  exact bounded_scalar_mult_bounded_families_cusp_forms cover_refinement hT (fun m => (Q m).coeff d)
    (tendsto_finset_prod_2 h1b h_aeval_invariance hT Finset.univ _ fun k _ => tendsto_pow h1b h_aeval_invariance hT (ha k) (d k))

theorem tendsto_scaled_linear_form (hT : ∀ m, 0 < T m) (A : ℕ → ℂ) (hA : ∀ m, A m ≠ 0)
    (L : (Fin N → ℂ) →ₗ[ℂ] ℂ) : has_analytic_factorization T S (fun m x => A m * exp_decay_factor (L x.1)) := by
  let π : valid_params_probabilistic_independence_bounds ℓ := {
    r := 0
    p := 0
    lam := fun _ => 0
    c := fun _ => 0
    κ := fun j => Fin.elim0 j
    c_is_nonzero := fun _ j => Fin.elim0 j
    tendsto_lambda_real_valued := tendsto_const_nhds }
  refine ⟨π, fun w => exp_decay_factor (L w.2.2), ?_, ?_⟩
  · intro C
    refine Filter.Eventually.of_forall fun m x _ => ?_
    have h0 : ‖π.nonunit_iff_valuation_lt_one m x.2‖ = 0 := by
      rw [norm_eq_zero]
      funext j
      exact Fin.elim0 j
    show ‖π.nonunit_iff_valuation_lt_one m x.2‖ ≤ T m ^ (-C)
    rw [h0]
    exact Real.rpow_nonneg (hT m).le _
  · have han : AnalyticAt ℂ (fun w : π.W N => exp_decay_factor (L w.2.2)) 0 := by
      show AnalyticAt ℂ (fun w : (Fin 0 → ℂ) × (Fin 0 → ℂ) × (Fin N → ℂ) =>
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * L w.2.2)) 0
      have hL : AnalyticAt ℂ (fun w : (Fin 0 → ℂ) × (Fin 0 → ℂ) × (Fin N → ℂ) => L w.2.2) 0 :=
        ((LinearMap.toContinuousLinearMap L).comp
          ((ContinuousLinearMap.snd ℂ (Fin 0 → ℂ) (Fin N → ℂ)).comp
            (ContinuousLinearMap.snd ℂ (Fin 0 → ℂ) ((Fin 0 → ℂ) × (Fin N → ℂ))))).analyticAt 0
      exact (analyticAt_const.mul hL).cexp'
    refine ⟨han, A, hA, Filter.Eventually.of_forall fun m x _ => ?_⟩
    exact Filter.Eventually.of_forall fun y => rfl

end delta_nu_condition

def e4_cusp_function : ℂ → ℂ := UpperHalfPlane.cuspFunction 1 (ModularForm.E₄ : UpperHalfPlane → ℂ)

def discriminant_cusp_function : ℂ → ℂ := UpperHalfPlane.cuspFunction 1 (CuspForm.discriminant : UpperHalfPlane → ℂ)

theorem e4_cusp_analytic : AnalyticOnNhd ℂ e4_cusp_function (Metric.ball 0 1) := by
  apply DifferentiableOn.analyticOnNhd _ Metric.isOpen_ball
  intro q hq
  exact (ModularFormClass.differentiableAt_cuspFunction ModularForm.E₄ one_pos
    one_mem_strictPeriods_SL (by simpa using hq)).differentiableWithinAt

theorem discriminant_cusp_analytic : AnalyticOnNhd ℂ discriminant_cusp_function (Metric.ball 0 1) := by
  apply DifferentiableOn.analyticOnNhd _ Metric.isOpen_ball
  intro q hq
  exact (ModularFormClass.differentiableAt_cuspFunction CuspForm.discriminant one_pos
    one_mem_strictPeriods_SL (by simpa using hq)).differentiableWithinAt

theorem q_param_periodic_one (w : ℂ) : Function.Periodic.qParam 1 w = exp_decay_factor w := by
  simp [Function.Periodic.qParam, exp_decay_factor]

theorem e4_cusp_eq_E4 (τ : UpperHalfPlane) : e4_cusp_function (exp_decay_factor τ) = ModularForm.E₄ τ := by
  rw [← q_param_periodic_one]
  exact SlashInvariantFormClass.eq_cuspFunction ModularForm.E₄ τ one_mem_strictPeriods_SL
    one_ne_zero

theorem discriminant_cusp_eq_discriminant (τ : UpperHalfPlane) : discriminant_cusp_function (exp_decay_factor τ) = ModularForm.discriminant τ := by
  rw [← q_param_periodic_one]
  exact SlashInvariantFormClass.eq_cuspFunction CuspForm.discriminant τ one_mem_strictPeriods_SL
    one_ne_zero

theorem q_param_norm (w : ℂ) : ‖exp_decay_factor w‖ = Real.exp (-(2 * Real.pi * w.im)) := by
  rw [exp_decay_factor, Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]

theorem q_param_norm_bound_bounded_families_cusp_forms (w : ℂ) (hw : 1 / 2 ≤ w.im) : ‖exp_decay_factor w‖ ≤ 1 / 2 := by
  rw [q_param_norm]
  have hp := Real.pi_gt_three
  have h1 : -(2 * Real.pi * w.im) ≤ -1 := by nlinarith
  have h2 : Real.exp (-(2 * Real.pi * w.im)) ≤ Real.exp (-1) := Real.exp_le_exp.mpr h1
  have h3 : (1 : ℝ) + 1 ≤ Real.exp 1 := Real.add_one_le_exp 1
  have h4 : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; simp
  have h5 : 0 < Real.exp (-1) := Real.exp_pos _
  nlinarith

theorem q_param_add_mul (a b : ℂ) : exp_decay_factor (a + b) = exp_decay_factor a * exp_decay_factor b := by
  unfold exp_decay_factor
  rw [mul_add, Complex.exp_add]

theorem q_param_never_zero (w : ℂ) : exp_decay_factor w ≠ 0 := Complex.exp_ne_zero _

section h_section_63

variable {n s' ℓ : ℕ} (μ : Fin s' → Fin n → ℚ) (μ' : Fin ℓ → Fin n → ℚ) (κ : Fin n → Fin s' → ℚ)
  (κ' : Fin n → Fin ℓ → ℚ)

theorem dual_basis_identity
    (h_frobenius_defect_eq : ∀ j, (Pi.single j (1 : ℚ) : Fin n → ℚ) = ∑ i, κ j i • μ i + ∑ i, κ' j i • μ' i)
    (j l : Fin n) :
    ∑ i, κ j i * μ i l + ∑ i, κ' j i * μ' i l = if l = j then 1 else 0 := by
  have := congrFun (h_frobenius_defect_eq j) l
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
  rw [← this, Pi.single_apply]

theorem standard_basis_decomposition_complex
    (h_frobenius_defect_eq : ∀ j, (Pi.single j (1 : ℚ) : Fin n → ℚ) = ∑ i, κ j i • μ i + ∑ i, κ' j i • μ' i)
    (z : Fin n → ℂ) (j : Fin n) :
    ∑ i, (κ j i : ℂ) * ∑ l, (μ i l : ℂ) * z l + ∑ i, (κ' j i : ℂ) * ∑ l, (μ' i l : ℂ) * z l =
      z j := by
  have h1 : ∀ l, ((∑ i, κ j i * μ i l + ∑ i, κ' j i * μ' i l : ℚ) : ℂ) =
      if l = j then 1 else 0 := by
    intro l
    rw [dual_basis_identity μ μ' κ κ' h_frobenius_defect_eq j l]
    split_ifs <;> simp
  have h2 : z j = ∑ l, ((∑ i, κ j i * μ i l + ∑ i, κ' j i * μ' i l : ℚ) : ℂ) * z l := by
    simp_rw [h1]
    simp
  rw [h2]
  simp only [Rat.cast_add, Rat.cast_sum, Rat.cast_mul, add_mul, Finset.sum_add_distrib,
    Finset.sum_mul, Finset.mul_sum]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
    ring

theorem vector_expansion_via_dual_basis
    (h_frobenius_defect_eq : ∀ j, (Pi.single j (1 : ℚ) : Fin n → ℚ) = ∑ i, κ j i • μ i + ∑ i, κ' j i • μ' i)
    (v : Fin n → ℚ) :
    v = ∑ k, (∑ j, v j * κ j k) • μ k + ∑ k, (∑ j, v j * κ' j k) • μ' k := by
  funext l
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  have h : v l = ∑ j, v j * (∑ i, κ j i * μ i l + ∑ i, κ' j i * μ' i l) := by
    simp_rw [dual_basis_identity μ μ' κ κ' h_frobenius_defect_eq]
    simp
  rw [h]
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
    ring

theorem dual_orthogonality_relations (Λ : Submodule ℚ (Fin n → ℚ))
    (hli : LinearIndependent ℚ μ) (exists_integer_valued_element_sharing_kernel : Submodule.span ℚ (Set.range μ) = Λ)
    (h_frobenius_defect_eq : ∀ j, (Pi.single j (1 : ℚ) : Fin n → ℚ) = ∑ i, κ j i • μ i + ∑ i, κ' j i • μ' i)
    (hcomp : ∀ x : Fin ℓ → ℚ, (∑ i, x i • μ' i) ∈ Λ → x = 0) (i : Fin ℓ) :
    (∀ k, ∑ j, μ' i j * κ j k = 0) ∧ (∀ k, ∑ j, μ' i j * κ' j k = if k = i then 1 else 0) := by
  classical
  have boolean_component_weight := vector_expansion_via_dual_basis μ μ' κ κ' h_frobenius_defect_eq (μ' i)
  set A : Fin s' → ℚ := fun k => ∑ j, μ' i j * κ j k with hA
  set B : Fin ℓ → ℚ := fun k => ∑ j, μ' i j * κ' j k with hB
  have hmem : (∑ k, (B k - if k = i then 1 else 0) • μ' k) ∈ Λ := by
    have hv' : μ' i = ∑ k, A k • μ k + ∑ k, B k • μ' k := boolean_component_weight
    have e : (∑ k, (B k - if k = i then 1 else 0) • μ' k) = -(∑ k, A k • μ k) := by
      have e2 : (∑ k, (if k = i then (1 : ℚ) else 0) • μ' k) = μ' i := by
        simp [ite_smul]
      simp only [sub_smul, Finset.sum_sub_distrib, e2]
      rw [hv']
      abel
    rw [e, ← exists_integer_valued_element_sharing_kernel]
    exact Submodule.neg_mem _ (Submodule.sum_mem _ fun k _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩))
  have hB0 := hcomp _ hmem
  have hb_cast_k : ∀ k, B k = if k = i then 1 else 0 := by
    intro k
    have := congrFun hB0 k
    simp only [Pi.zero_apply] at this
    linarith
  refine ⟨?_, hb_cast_k⟩
  have h_poly_coeff_nonneg : ∑ k, A k • μ k = 0 := by
    have e2 : (∑ k, B k • μ' k) = μ' i := by
      simp_rw [hb_cast_k]
      simp [ite_smul]
    have hv' : μ' i = ∑ k, A k • μ k + ∑ k, B k • μ' k := boolean_component_weight
    rw [e2] at hv'
    have h3 : ∑ k, A k • μ k + μ' i = 0 + μ' i := by
      rw [zero_add]
      exact hv'.symm
    exact add_right_cancel h3
  exact fun k => (Fintype.linearIndependent_iff.mp hli) A h_poly_coeff_nonneg k

end h_section_63

theorem support_degree_bound_bounded_families_cusp_forms {K : Type} {F : MvPolynomial K ℂ} {d : K →₀ ℕ} (hd : d ∈ F.support)
    (k : K) : d k ≤ F.totalDegree := by
  have h1 := MvPolynomial.le_totalDegree hd
  by_cases hk : k ∈ d.support
  · calc d k ≤ ∑ i ∈ d.support, d i := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hk
      _ = d.sum (fun _ e => e) := rfl
      _ ≤ F.totalDegree := h1
  · rw [Finsupp.notMem_support_iff.mp hk]
    exact Nat.zero_le _

theorem double_sum_reorder_complex {n r : ℕ} (a : Fin n → ℚ) (b : Fin n → Fin r → ℚ) (v : Fin r → ℂ) :
    ∑ j, ((a j : ℚ) : ℂ) * ∑ k, ((b j k : ℚ) : ℂ) * v k =
      ∑ k, ((∑ j, a j * b j k : ℚ) : ℂ) * v k := by
  simp only [Finset.mul_sum, Rat.cast_sum, Rat.cast_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring

theorem norm_rational_complex_coeq (q : ℚ) : ‖((q : ℚ) : ℂ)‖ = |(q : ℝ)| := by
  rw [← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs]

theorem norm_sum_rational_bound {r : ℕ} (a : Fin r → ℚ) (v : Fin r → ℂ) :
    ‖∑ i, ((a i : ℚ) : ℂ) * v i‖ ≤ (∑ i, |((a i : ℚ) : ℝ)|) * ‖v‖ := by
  calc ‖∑ i, ((a i : ℚ) : ℂ) * v i‖ ≤ ∑ i, ‖((a i : ℚ) : ℂ) * v i‖ := norm_sum_le _ _
    _ = ∑ i, |((a i : ℚ) : ℝ)| * ‖v i‖ := by simp only [norm_mul, norm_rational_complex_coeq]
    _ ≤ ∑ i, |((a i : ℚ) : ℝ)| * ‖v‖ := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (norm_le_pi_norm v i) (abs_nonneg _)
    _ = (∑ i, |((a i : ℚ) : ℝ)|) * ‖v‖ := by rw [Finset.sum_mul]

theorem row_sum_le_total_sum {n r : ℕ} (a : Fin n → Fin r → ℚ) (j : Fin n) :
    ∑ l, |((a j l : ℚ) : ℝ)| ≤ ∑ j', ∑ l', |((a j' l' : ℚ) : ℝ)| :=
  Finset.single_le_sum (f := fun j' => ∑ l', |((a j' l' : ℚ) : ℝ)|)
    (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ j)

abbrev index_type_bounded_families_cusp_forms (c c' s' ℓ : ℕ) : Type := matrix_linear_index_type c c' ⊕ Fin s' ⊕ Fin ℓ

def evaluation_function {n k c c' s' ℓ : ℕ} (T : ℕ → ℝ) (g : ℕ → X (n + k) 0 → matrix_linear_index_type c c' → ℤ)
    (μ : Fin s' → Fin (n + k) → ℚ) (μ' : Fin ℓ → Fin (n + k) → ℚ) :
    index_type_bounded_families_cusp_forms c c' s' ℓ → ℕ → X (n + k) 0 → ℂ
  | Sum.inl e, m, x => ((g m x e : ℤ) : ℂ) / ((T m : ℝ) : ℂ)
  | Sum.inr (Sum.inl i), _, x => ∑ j, ((μ i j : ℚ) : ℂ) * x.1 j
  | Sum.inr (Sum.inr l), m, x => (∑ j, ((μ' l j : ℚ) : ℂ) * x.1 j) / ((T m : ℝ) : ℂ)

abbrev extended_index_type_bounded_families_cusp_forms {n k : ℕ} (c c' : ℕ) (quadratic_form_bound_span : Finset (MvPolynomial (sum_index_type n k) ℂ)) : Type :=
  matrix_linear_index_type c c' ⊕ {F // F ∈ quadratic_form_bound_span} ⊕ Fin c ⊕ Fin c'

structure local_chart_structure_nonvanishing_interpolation (n k c c' : ℕ) where
  pr : Fin c → Fin n × Fin n
  quadratic_form_bound_span : Finset (MvPolynomial (sum_index_type n k) ℂ)
  T : ℕ → ℝ
  a : ℕ → Fin c' → Fin k → ℤ
  g : ℕ → X (n + k) 0 → matrix_linear_index_type c c' → ℤ
  sq : Fin (n + k) → ℚ
  s' : ℕ
  ℓ : ℕ
  μ : Fin s' → Fin (n + k) → ℚ
  μ' : Fin ℓ → Fin (n + k) → ℚ
  κ : Fin (n + k) → Fin s' → ℚ
  κ' : Fin (n + k) → Fin ℓ → ℚ
  x0 : ℕ → X (n + k) 0
  Pm : matrix_linear_index_type c c' → ℕ → MvPolynomial (matrix_linear_index_type c c') ℂ

namespace local_chart_structure_nonvanishing_interpolation

variable {n k c c' : ℕ} (cd : local_chart_structure_nonvanishing_interpolation n k c c')

def analytic_with_poly_derivatives : ℕ := Fintype.card (index_type_bounded_families_cusp_forms c c' cd.s' cd.ℓ)

def sum_x_coords : index_type_bounded_families_cusp_forms c c' cd.s' cd.ℓ ≃ Fin cd.analytic_with_poly_derivatives := Fintype.equivFin _

def real_to_complex : index_type_bounded_families_cusp_forms c c' cd.s' cd.ℓ → ℕ → X (n + k) 0 → ℂ := evaluation_function cd.T cd.g cd.μ cd.μ'

def complex_analytic_bound (y : X cd.analytic_with_poly_derivatives cd.ℓ) (p : index_type_bounded_families_cusp_forms c c' cd.s' cd.ℓ) : ℂ := y.1 (cd.sum_x_coords p)

def eval_diff_from_base_point (m : ℕ) (x : X (n + k) 0) (p : index_type_bounded_families_cusp_forms c c' cd.s' cd.ℓ) : ℂ :=
  cd.real_to_complex p m x - cd.real_to_complex p m (cd.x0 m)

def mu_transform (x : X (n + k) 0) : Fin cd.ℓ → ℂ := fun l => ∑ j, ((cd.μ' l j : ℚ) : ℂ) * x.1 j

def pair_shift (m : ℕ) (x : X (n + k) 0) : X cd.analytic_with_poly_derivatives cd.ℓ :=
  (fun q => cd.eval_diff_from_base_point m x (cd.sum_x_coords.symm q), cd.mu_transform x)

def g_at_base (m : ℕ) (e : matrix_linear_index_type c c') : ℤ := cd.g m (cd.x0 m) e

def affine_coordinate (m : ℕ) (y : X cd.analytic_with_poly_derivatives cd.ℓ) (e : matrix_linear_index_type c c') : ℂ :=
  ((cd.g_at_base m e : ℤ) : ℂ) + ((cd.T m : ℝ) : ℂ) * cd.complex_analytic_bound y (Sum.inl e)

def ev_z_eval_one (m : ℕ) : Fin (n + k) → ℂ := (cd.x0 m).1

def mu_applied_to_base (m : ℕ) (i : Fin cd.s') : ℂ := ∑ j, ((cd.μ i j : ℚ) : ℂ) * cd.ev_z_eval_one m j

def mu_prime_at_base (m : ℕ) : Fin cd.ℓ → ℂ := cd.mu_transform (cd.x0 m)

def zeta_base_value (m : ℕ) (j : Fin (n + k)) : ℂ := ∑ i, ((cd.κ j i : ℚ) : ℂ) * cd.mu_applied_to_base m i

def kappa_linear_form (j : Fin (n + k)) : (Fin cd.analytic_with_poly_derivatives → ℂ) →ₗ[ℂ] ℂ where
  toFun t := ∑ i, ((cd.κ j i : ℚ) : ℂ) * t (cd.sum_x_coords (Sum.inr (Sum.inl i)))
  map_add' t t' := by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' a t := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

def zeta_eval_triple (j : Fin (n + k)) : X cd.analytic_with_poly_derivatives cd.ℓ →ₗ[ℂ] ℂ where
  toFun y := cd.kappa_linear_form j y.1 + ∑ i, ((cd.κ' j i : ℚ) : ℂ) * y.2 i
  map_add' y y' := by
    simp only [Prod.fst_add, Prod.snd_add, map_add, Pi.add_apply, mul_add,
      Finset.sum_add_distrib]
    ring
  map_smul' a y := by
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply, Finset.mul_sum, mul_add]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring

def zeta (m : ℕ) (y : X cd.analytic_with_poly_derivatives cd.ℓ) : Fin (n + k) → ℂ := fun j => cd.zeta_base_value m j + cd.zeta_eval_triple j y

def low_level_map_evaluation_maps_and_complement_decomposition_3 : X cd.analytic_with_poly_derivatives cd.ℓ →ₗ[ℂ] (Fin (n + k) → ℂ) := LinearMap.pi fun j => cd.zeta_eval_triple j

def zeta_shifted (m : ℕ) (t : Fin cd.analytic_with_poly_derivatives → ℂ) (j : Fin (n + k)) : ℂ :=
  cd.zeta_base_value m j + cd.kappa_linear_form j t + ∑ i, ((cd.κ' j i : ℚ) : ℂ) *
    (cd.mu_prime_at_base m i + ((cd.T m : ℝ) : ℂ) * t (cd.sum_x_coords (Sum.inr (Sum.inr i))))

def h_linear_map (m : ℕ) : X cd.analytic_with_poly_derivatives cd.ℓ →ₗ[ℂ] (Fin cd.ℓ → ℂ) where
  toFun y := fun l => y.2 l - ((cd.T m : ℝ) : ℂ) * y.1 (cd.sum_x_coords (Sum.inr (Sum.inr l)))
  map_add' y y' := by
    funext l
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
    ring
  map_smul' a y := by
    funext l
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

def zeta_first_n_coords (m : ℕ) (y : X cd.analytic_with_poly_derivatives cd.ℓ) (i : Fin n) : ℂ := exp_decay_factor (cd.zeta m y (Fin.castAdd k i))

def scaled_zeta_value (m : ℕ) (y : X cd.analytic_with_poly_derivatives cd.ℓ) (j : Fin k) : ℂ :=
  exp_decay_factor (((cd.sq (Fin.natAdd n j) : ℚ) : ℂ) * cd.zeta m y (Fin.natAdd n j))

def bounded_factorial_instance (D : ℕ) (m : ℕ) (y : X cd.analytic_with_poly_derivatives cd.ℓ) : sum_index_type n k → ℕ → ℂ
  | Sum.inl i, e => (e4_cusp_function (cd.zeta_first_n_coords m y i) ^ 3) ^ e * discriminant_cusp_function (cd.zeta_first_n_coords m y i) ^ (D - e)
  | Sum.inr j, e => cd.scaled_zeta_value m y j ^ (if cd.sq (Fin.natAdd n j) = 1 then e else D - e)

def summand_weight (D : ℕ) (m : ℕ) (y : X cd.analytic_with_poly_derivatives cd.ℓ) : sum_index_type n k → ℂ
  | Sum.inl i => discriminant_cusp_function (cd.zeta_first_n_coords m y i) ^ D
  | Sum.inr j => if cd.sq (Fin.natAdd n j) = 1 then 1 else cd.scaled_zeta_value m y j ^ D

def eval_mv_polynomial (F : MvPolynomial (sum_index_type n k) ℂ) (m : ℕ) (y : X cd.analytic_with_poly_derivatives cd.ℓ) : ℂ :=
  ∑ d ∈ F.support, F.coeff d * ∏ v, cd.bounded_factorial_instance F.totalDegree m y v (d v)

def constraint_function : extended_index_type_bounded_families_cusp_forms c c' cd.quadratic_form_bound_span → ℕ → X cd.analytic_with_poly_derivatives cd.ℓ → ℂ
  | Sum.inl e, m, y => MvPolynomial.eval (cd.affine_coordinate m y) (cd.Pm e m)
  | Sum.inr (Sum.inl F), m, y => cd.eval_mv_polynomial F.1 m y
  | Sum.inr (Sum.inr (Sum.inl e)), m, y =>
      cd.affine_coordinate m y (Sum.inl (e, 0, 0)) * cd.zeta_shifted m y.1 (Fin.castAdd k (cd.pr e).1) +
        cd.affine_coordinate m y (Sum.inl (e, 0, 1)) - cd.zeta_shifted m y.1 (Fin.castAdd k (cd.pr e).2) *
          (cd.affine_coordinate m y (Sum.inl (e, 1, 0)) * cd.zeta_shifted m y.1 (Fin.castAdd k (cd.pr e).1) +
            cd.affine_coordinate m y (Sum.inl (e, 1, 1)))
  | Sum.inr (Sum.inr (Sum.inr l)), m, y =>
      ∑ j, ((cd.a m l j : ℤ) : ℂ) * cd.zeta_shifted m y.1 (Fin.natAdd n j) - cd.affine_coordinate m y (Sum.inr l)

def period_domain_seminorm_axiom_bundle : embedding_data_multivariate_system_framework (make_system cd.pr cd.quadratic_form_bound_span cd.T cd.a) where
  analytic_with_poly_derivatives := cd.analytic_with_poly_derivatives
  ℓ := cd.ℓ
  embedding_dim := cd.ℓ
  le_add_dup := Fintype.card (extended_index_type_bounded_families_cusp_forms c c' cd.quadratic_form_bound_span)
  emb := cd.pair_shift
  choose_gal_lift := cd.affine_coordinate
  zeta := cd.zeta
  f := fun q => cd.constraint_function ((Fintype.equivFin (extended_index_type_bounded_families_cusp_forms c c' cd.quadratic_form_bound_span)).symm q)
  h := cd.h_linear_map
  eg := fun e => cd.sum_x_coords (Sum.inl e)
  g_at_base := cd.g_at_base
  compatible_embedding_structure := cd.μ'

theorem embedding_evaluation_compatibility (m : ℕ) (x : X (n + k) 0) (p : index_type_bounded_families_cusp_forms c c' cd.s' cd.ℓ) :
    cd.complex_analytic_bound (cd.pair_shift m x) p = cd.eval_diff_from_base_point m x p := by
  simp [complex_analytic_bound, pair_shift]

theorem T_nonzero_evaluation_construction_data (hT : ∀ m, 1 ≤ cd.T m) (m : ℕ) : ((cd.T m : ℝ) : ℂ) ≠ 0 := by
  have := hT m
  exact_mod_cast (show cd.T m ≠ 0 by linarith)

theorem threshold_evaluation_identity (hT : ∀ m, 1 ≤ cd.T m) (m : ℕ) (x : X (n + k) 0) :
    cd.affine_coordinate m (cd.pair_shift m x) = nat_matrix_to_int (cd.g m x) := by
  funext e
  have valuation_subring_integral := cd.T_nonzero_evaluation_construction_data hT m
  simp only [affine_coordinate, embedding_evaluation_compatibility, eval_diff_from_base_point, real_to_complex, evaluation_function, g_at_base, nat_matrix_to_int]
  field_simp
  ring

theorem linear_combination_identity_evaluation_construction_data (m : ℕ) (x : X (n + k) 0) (i : Fin cd.s') :
    cd.mu_applied_to_base m i + cd.complex_analytic_bound (cd.pair_shift m x) (Sum.inr (Sum.inl i)) = ∑ l, ((cd.μ i l : ℚ) : ℂ) * x.1 l := by
  rw [embedding_evaluation_compatibility]
  simp only [eval_diff_from_base_point, real_to_complex, evaluation_function, mu_applied_to_base, ev_z_eval_one]
  ring

theorem scaled_linear_evaluation_identity (hT : ∀ m, 1 ≤ cd.T m) (m : ℕ) (x : X (n + k) 0) (l : Fin cd.ℓ) :
    cd.mu_prime_at_base m l + ((cd.T m : ℝ) : ℂ) * cd.complex_analytic_bound (cd.pair_shift m x) (Sum.inr (Sum.inr l)) = cd.mu_transform x l := by
  have valuation_subring_integral := cd.T_nonzero_evaluation_construction_data hT m
  rw [embedding_evaluation_compatibility]
  simp only [eval_diff_from_base_point, real_to_complex, evaluation_function, mu_prime_at_base, mu_transform]
  field_simp
  ring

theorem zeta_component_decomposition (j : Fin (n + k)) (y : X cd.analytic_with_poly_derivatives cd.ℓ) :
    cd.zeta_eval_triple j y = ∑ i, ((cd.κ j i : ℚ) : ℂ) * cd.complex_analytic_bound y (Sum.inr (Sum.inl i)) +
      ∑ i, ((cd.κ' j i : ℚ) : ℂ) * y.2 i := rfl

theorem zeta_expansion_formula_evaluation_construction_data_2 (m : ℕ) (y : X cd.analytic_with_poly_derivatives cd.ℓ) (j : Fin (n + k)) :
    cd.zeta m y j = cd.zeta_base_value m j + cd.kappa_linear_form j y.1 + ∑ i, ((cd.κ' j i : ℚ) : ℂ) * y.2 i := by
  simp only [zeta, zeta_eval_triple, LinearMap.coe_mk, AddHom.coe_mk, add_assoc]

theorem zeta_alternate_expansion (m : ℕ) (y : X cd.analytic_with_poly_derivatives cd.ℓ) (j : Fin (n + k)) :
    cd.zeta m y j = ∑ i, ((cd.κ j i : ℚ) : ℂ) * (cd.mu_applied_to_base m i + cd.complex_analytic_bound y (Sum.inr (Sum.inl i))) +
      ∑ i, ((cd.κ' j i : ℚ) : ℂ) * y.2 i := by
  rw [zeta, zeta_component_decomposition, zeta_base_value]
  simp only [mul_add, Finset.sum_add_distrib]
  ring

theorem zeta_vector_decomposition (m : ℕ) (y : X cd.analytic_with_poly_derivatives cd.ℓ) : cd.zeta m y = cd.zeta_base_value m + cd.low_level_map_evaluation_maps_and_complement_decomposition_3 y := by
  funext j
  simp [zeta, low_level_map_evaluation_maps_and_complement_decomposition_3]

theorem zeta_inverts_section
    (h_frobenius_defect_eq : ∀ j, (Pi.single j (1 : ℚ) : Fin (n + k) → ℚ) =
      ∑ i, cd.κ j i • cd.μ i + ∑ i, cd.κ' j i • cd.μ' i)
    (m : ℕ) (x : X (n + k) 0) : cd.zeta m (cd.pair_shift m x) = x.1 := by
  funext j
  rw [zeta_alternate_expansion]
  simp_rw [cd.linear_combination_identity_evaluation_construction_data m x]
  exact standard_basis_decomposition_complex cd.μ cd.μ' cd.κ cd.κ' h_frobenius_defect_eq x.1 j

theorem on_section (hT : ∀ m, 1 ≤ cd.T m) (m : ℕ) (x : X (n + k) 0) :
    cd.h_linear_map m (cd.pair_shift m x) = cd.mu_prime_at_base m := by
  funext l
  have h1 := cd.scaled_linear_evaluation_identity hT m x l
  simp only [complex_analytic_bound] at h1
  show cd.mu_transform x l - ((cd.T m : ℝ) : ℂ) * (cd.pair_shift m x).1 (cd.sum_x_coords (Sum.inr (Sum.inr l))) = cd.mu_prime_at_base m l
  linear_combination -h1

theorem zeta_decomposition_formula (m : ℕ) (y : X cd.analytic_with_poly_derivatives cd.ℓ) (hh : cd.h_linear_map m y = cd.mu_prime_at_base m) :
    cd.zeta_shifted m y.1 = cd.zeta m y := by
  funext j
  have e : ∀ i, y.2 i = cd.mu_prime_at_base m i + ((cd.T m : ℝ) : ℂ) * y.1 (cd.sum_x_coords (Sum.inr (Sum.inr i))) := by
    intro i
    have h1 := congrFun hh i
    change y.2 i - ((cd.T m : ℝ) : ℂ) * y.1 (cd.sum_x_coords (Sum.inr (Sum.inr i))) = cd.mu_prime_at_base m i at h1
    linear_combination h1
  rw [zeta_expansion_formula_evaluation_construction_data_2]
  simp only [zeta_shifted, e]

theorem split_inl_evaluation (x : Fin (n + k) → ℂ) (i : Fin n) : shifted_complex_vec x (Sum.inl i) = x (Fin.castAdd k i) := by
  simp [shifted_complex_vec]

theorem split_inr_evaluation (x : Fin (n + k) → ℂ) (j : Fin k) : shifted_complex_vec x (Sum.inr j) = x (Fin.natAdd n j) := by
  simp [shifted_complex_vec]

theorem mv_polynomial_eval_factorization (hsq : ∀ j, cd.sq j = 1 ∨ cd.sq j = -1) (F : MvPolynomial (sum_index_type n k) ℂ)
    (m : ℕ) (y : X cd.analytic_with_poly_derivatives cd.ℓ) (h : ∀ i, 0 < (cd.zeta m y (Fin.castAdd k i)).im) :
    cd.eval_mv_polynomial F m y = MvPolynomial.eval (pair_well_formed (shifted_complex_vec (cd.zeta m y))) F *
      ∏ v, cd.summand_weight F.totalDegree m y v := by
  rw [eval_mv_polynomial, MvPolynomial.eval_eq', Finset.sum_mul]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun v _ => ?_
  have hle := support_degree_bound_bounded_families_cusp_forms hd v
  rcases v with i | j
  · simp only [bounded_factorial_instance, summand_weight, pair_well_formed, Sum.elim_inl, split_inl_evaluation, zeta_first_n_coords]
    have e1 : e4_cusp_function (exp_decay_factor (cd.zeta m y (Fin.castAdd k i))) =
        ModularForm.E₄ ⟨cd.zeta m y (Fin.castAdd k i), h i⟩ :=
      e4_cusp_eq_E4 ⟨cd.zeta m y (Fin.castAdd k i), h i⟩
    have e2 : discriminant_cusp_function (exp_decay_factor (cd.zeta m y (Fin.castAdd k i))) =
        ModularForm.discriminant ⟨cd.zeta m y (Fin.castAdd k i), h i⟩ :=
      discriminant_cusp_eq_discriminant ⟨cd.zeta m y (Fin.castAdd k i), h i⟩
    have kernel_nonzero := ModularForm.discriminant_ne_zero ⟨cd.zeta m y (Fin.castAdd k i), h i⟩
    rw [e1, e2, ideal_geometry_conjectures.upper_half_part, dif_pos (h i), abc_analytic_foundation.j_invariant_abc_analytic_foundation]
    generalize ModularForm.E₄ ⟨cd.zeta m y (Fin.castAdd k i), h i⟩ = e at *
    generalize ModularForm.discriminant ⟨cd.zeta m y (Fin.castAdd k i), h i⟩ = dl at *
    have hp : dl ^ F.totalDegree = dl ^ d (Sum.inl i) * dl ^ (F.totalDegree - d (Sum.inl i)) := by
      rw [← pow_add, Nat.add_sub_cancel' hle]
    rw [hp, div_pow, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ kernel_nonzero)]
  · simp only [bounded_factorial_instance, summand_weight, pair_well_formed, Sum.elim_inr, split_inr_evaluation, scaled_zeta_value]
    rcases hsq (Fin.natAdd n j) with h1 | h1
    · rw [if_pos h1, if_pos h1, h1]
      simp
    · have hn : cd.sq (Fin.natAdd n j) ≠ 1 := by rw [h1]; norm_num
      rw [if_neg hn, if_neg hn, h1]
      have hinv : exp_decay_factor (cd.zeta m y (Fin.natAdd n j)) *
          exp_decay_factor (((-1 : ℚ) : ℂ) * cd.zeta m y (Fin.natAdd n j)) = 1 := by
        rw [← q_param_add_mul]
        push_cast
        rw [show cd.zeta m y (Fin.natAdd n j) + -1 * cd.zeta m y (Fin.natAdd n j) = 0 by ring]
        simp [exp_decay_factor]
      generalize exp_decay_factor (cd.zeta m y (Fin.natAdd n j)) = A at *
      generalize exp_decay_factor (((-1 : ℚ) : ℂ) * cd.zeta m y (Fin.natAdd n j)) = B at *
      have hp : B ^ F.totalDegree = B ^ (F.totalDegree - d (Sum.inr j)) * B ^ d (Sum.inr j) := by
        rw [← pow_add, Nat.sub_add_cancel hle]
      rw [hp, show A ^ d (Sum.inr j) * (B ^ (F.totalDegree - d (Sum.inr j)) * B ^ d (Sum.inr j)) =
        (A * B) ^ d (Sum.inr j) * B ^ (F.totalDegree - d (Sum.inr j)) by ring, hinv, one_pow,
        one_mul]

theorem product_factor_nonzero (m : ℕ) (y : X cd.analytic_with_poly_derivatives cd.ℓ) (h : ∀ i, 0 < (cd.zeta m y (Fin.castAdd k i)).im)
    (D : ℕ) (v : sum_index_type n k) : cd.summand_weight D m y v ≠ 0 := by
  rcases v with i | j
  · simp only [summand_weight, zeta_first_n_coords]
    rw [discriminant_cusp_eq_discriminant ⟨cd.zeta m y (Fin.castAdd k i), h i⟩]
    exact pow_ne_zero _ (ModularForm.discriminant_ne_zero _)
  · simp only [summand_weight]
    split_ifs
    · exact one_ne_zero
    · exact pow_ne_zero _ (q_param_never_zero _)

end local_chart_structure_nonvanishing_interpolation

namespace local_chart_structure_nonvanishing_interpolation

variable {n k c c' : ℕ} (cd : local_chart_structure_nonvanishing_interpolation n k c c')

def good_point_condition_evaluation_construction_data (m : ℕ) (x : X (n + k) 0) : Prop :=
  bounded_mixture_condition cd.pr cd.quadratic_form_bound_span (cd.T m) (cd.a m) (cd.g m x) (shifted_complex_vec x.1) ∧
    ∀ e, MvPolynomial.eval (nat_matrix_to_int (cd.g m x)) (cd.Pm e m) = 0

def triplet_structure (S' : finite_set_sequence_pair (n + k) 0) (m : ℕ) : Prop :=
  cd.x0 m ∈ S' m ∧ ∀ x ∈ S' m, cd.good_point_condition_evaluation_construction_data m x

theorem image_membership_characterization_evaluation_construction_data {S' : finite_set_sequence_pair (n + k) 0} {m : ℕ} {y : X cd.analytic_with_poly_derivatives cd.ℓ} :
    y ∈ cd.period_domain_seminorm_axiom_bundle.pushforward_x S' m ↔ ∃ x ∈ S' m, cd.pair_shift m x = y := by
  simp only [embedding_data_multivariate_system_framework.pushforward_x, period_domain_seminorm_axiom_bundle]
  exact Finset.mem_image

theorem transfer_property_via_image {S' : finite_set_sequence_pair (n + k) 0} {P : ℕ → X cd.analytic_with_poly_derivatives cd.ℓ → Prop}
    (h : is_pull_family S' (fun m x => P m (cd.pair_shift m x))) : is_pull_family (cd.period_domain_seminorm_axiom_bundle.pushforward_x S') P :=
  h.mono fun m hm y hy => by
    obtain ⟨x, hx, rfl⟩ := cd.image_membership_characterization_evaluation_construction_data.1 hy
    exact hm x hx

theorem zeta_existence_of_correction (hT : ∀ m, 1 ≤ cd.T m)
    (h_frobenius_defect_eq : ∀ j, (Pi.single j (1 : ℚ) : Fin (n + k) → ℚ) =
      ∑ i, cd.κ j i • cd.μ i + ∑ i, cd.κ' j i • cd.μ' i) (m : ℕ) (x : X (n + k) 0) :
    cd.zeta_shifted m (cd.pair_shift m x).1 = x.1 := by
  rw [cd.zeta_decomposition_formula m _ (cd.on_section hT m x), cd.zeta_inverts_section h_frobenius_defect_eq]

theorem vanishing_on_admissible_set (hT : ∀ m, 1 ≤ cd.T m)
    (h_frobenius_defect_eq : ∀ j, (Pi.single j (1 : ℚ) : Fin (n + k) → ℚ) =
      ∑ i, cd.κ j i • cd.μ i + ∑ i, cd.κ' j i • cd.μ' i)
    (hsq : ∀ j, cd.sq j = 1 ∨ cd.sq j = -1) (S' : finite_set_sequence_pair (n + k) 0)
    (existence_special_eigenvector : ∀ᶠ m in good_element_structure_graded_factorization_step, cd.triplet_structure S' m) (G : extended_index_type_bounded_families_cusp_forms c c' cd.quadratic_form_bound_span) :
    is_pull_family S' (fun m x => cd.constraint_function G m (cd.pair_shift m x) = 0) := by
  filter_upwards [existence_special_eigenvector] with m hm x hx
  obtain ⟨one_point_weighted_sum_probabilistic_independence_bounds, hP⟩ := hm.2 x hx
  obtain ⟨⟨h_q_2, hIm, h_lift_preserves_pair, h_linear_map⟩, -, -, -, -⟩ := one_point_weighted_sum_probabilistic_independence_bounds
  rcases G with e | F | e | l
  · simp only [constraint_function]
    rw [cd.threshold_evaluation_identity hT]
    exact hP e
  · simp only [constraint_function]
    have hasFDeriv_im_of_hasDerivAt : ∀ i, 0 < (cd.zeta m (cd.pair_shift m x) (Fin.castAdd k i)).im := by
      intro i
      rw [cd.zeta_inverts_section h_frobenius_defect_eq]
      have := hIm i
      rwa [split_inl_evaluation] at this
    rw [cd.mv_polynomial_eval_factorization hsq F.1 m _ hasFDeriv_im_of_hasDerivAt, cd.zeta_inverts_section h_frobenius_defect_eq, h_q_2 F.1 F.2, zero_mul]
  · simp only [constraint_function]
    rw [cd.zeta_existence_of_correction hT h_frobenius_defect_eq, cd.threshold_evaluation_identity hT]
    have hM := (h_lift_preserves_pair e).2.1
    simp only [mem_pow_mul_E, split_inl_evaluation] at hM
    linear_combination hM
  · simp only [constraint_function]
    rw [cd.zeta_existence_of_correction hT h_frobenius_defect_eq, cd.threshold_evaluation_identity hT]
    have hL := h_linear_map l
    simp only [split_inr_evaluation] at hL
    linear_combination hL

theorem zeta_expansion_formula_evaluation_construction_data_3 (m : ℕ) (y : X cd.analytic_with_poly_derivatives cd.ℓ) (j : Fin (n + k)) :
    ((cd.sq j : ℚ) : ℂ) * cd.zeta m y j = ((cd.sq j : ℚ) : ℂ) * cd.zeta_base_value m j +
      (((cd.sq j : ℚ) : ℂ) • cd.kappa_linear_form j) y.1 + ∑ i, ((cd.sq j * cd.κ' j i : ℚ) : ℂ) * y.2 i := by
  rw [zeta_expansion_formula_evaluation_construction_data_2, LinearMap.smul_apply, smul_eq_mul]
  simp only [Rat.cast_mul, mul_add, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

theorem main_growth_bound_evaluation_construction_data (witness_exists_4 : sum_closure_property_analytic_properties_cover_refinement) (h1b : main_theorem_chain_1_elliptic_curve_torsion_height_bounds) (cover_refinement : closure_under_scalar_mult_analytic_properties_cover_refinement) (h_aeval_invariance : constants_and_coordinates_in_class_analytic_properties_cover_refinement) (h_indep_family_2 : ideal_geometry_conjectures.GL.spectral_decomposition_core cd.T)
    (hq : ideal_geometry_conjectures.GL.analytic_composition_statement) (S'' : finite_set_sequence_pair cd.analytic_with_poly_derivatives cd.ℓ) (hbase : Base cd.T S'')
    (h_kappa_zero : ∀ i : Fin n, (cd.κ' (Fin.castAdd k i) = 0 ∧
        ∀ᶠ m in good_element_structure_graded_factorization_step, ‖exp_decay_factor (cd.zeta_base_value m (Fin.castAdd k i))‖ ≤ 1 / 2) ∨
      is_pull_family S'' (fun m y => auxiliary_structure_hypotheses_transcendence_flatness_framework cd.T m < (cd.zeta_base_value m (Fin.castAdd k i) + cd.kappa_linear_form (Fin.castAdd k i) y.1 +
        ∑ l, ((cd.κ' (Fin.castAdd k i) l : ℚ) : ℂ) * y.2 l).im))
    (h_kappa_zero_or : ∀ j : Fin k, cd.κ' (Fin.natAdd n j) = 0 ∨
      is_pull_family S'' (fun m y => auxiliary_structure_hypotheses_transcendence_flatness_framework cd.T m <
        (((cd.sq (Fin.natAdd n j) : ℚ) : ℂ) * cd.zeta m y (Fin.natAdd n j)).im))
    (δ : ℕ) (total_coeff_degree : ∀ e m, (cd.Pm e m).totalDegree ≤ δ) (G : extended_index_type_bounded_families_cusp_forms c c' cd.quadratic_form_bound_span) :
    has_analytic_factorization cd.T S'' (cd.constraint_function G) := by
  have hT := h_indep_family_2.1
  have h_cd_positive : ∀ m, 0 < cd.T m := fun m => lt_of_lt_of_le one_pos (h_indep_family_2.2 m)
  have sum_selected_in_T : ∀ p, has_analytic_factorization cd.T S'' (fun _ y => cd.complex_analytic_bound y p) := fun p => bounded_projection h_aeval_invariance hT (cd.sum_x_coords p)
  have aG : ∀ e, has_analytic_factorization cd.T S'' (fun m y => cd.affine_coordinate m y e) := fun e =>
    bounded_add_bounded_families_cusp_forms witness_exists_4 hT (bounded_constant_sequence cover_refinement h_aeval_invariance hT _) (bounded_scalar_mult_bounded_families_cusp_forms cover_refinement hT _ (sum_selected_in_T _))
  have false_paired_element_from_galois : ∀ j, has_analytic_factorization cd.T S'' (fun _ y => cd.kappa_linear_form j y.1) := fun j =>
    bounded_family_eq_subst (bounded_finset_sum_bounded_families_cusp_forms witness_exists_4 cover_refinement h_aeval_invariance hT Finset.univ
      (fun i _ y => ((cd.κ j i : ℚ) : ℂ) * cd.complex_analytic_bound y (Sum.inr (Sum.inl i)))
      fun i _ => bounded_scalar_mult_bounded_families_cusp_forms cover_refinement hT (fun _ => ((cd.κ j i : ℚ) : ℂ)) (sum_selected_in_T _)) (by funext m y; rfl)
  have local_coefficient : ∀ j, has_analytic_factorization cd.T S'' (fun m y => cd.zeta_shifted m y.1 j) := by
    intro j
    refine bounded_family_eq_subst (bounded_add_bounded_families_cusp_forms witness_exists_4 hT (bounded_add_bounded_families_cusp_forms witness_exists_4 hT (bounded_constant_sequence cover_refinement h_aeval_invariance hT
      (fun m => cd.zeta_base_value m j)) (false_paired_element_from_galois j)) (bounded_finset_sum_bounded_families_cusp_forms witness_exists_4 cover_refinement h_aeval_invariance hT Finset.univ
        (fun i m y => ((cd.κ' j i : ℚ) : ℂ) * (cd.mu_prime_at_base m i + ((cd.T m : ℝ) : ℂ) *
          cd.complex_analytic_bound y (Sum.inr (Sum.inr i))))
        fun i _ => bounded_scalar_mult_bounded_families_cusp_forms cover_refinement hT (fun _ => ((cd.κ' j i : ℚ) : ℂ))
          (bounded_add_bounded_families_cusp_forms witness_exists_4 hT (bounded_constant_sequence cover_refinement h_aeval_invariance hT (fun m => cd.mu_prime_at_base m i))
            (bounded_scalar_mult_bounded_families_cusp_forms cover_refinement hT (fun m => ((cd.T m : ℝ) : ℂ)) (sum_selected_in_T _))))) ?_
    funext m y
    rfl
  have a_E_j_commute : ∀ (φ : ℂ → ℂ), AnalyticOnNhd ℂ φ (Metric.ball 0 1) → ∀ i,
      has_analytic_factorization cd.T S'' (fun m y => φ (cd.zeta_first_n_coords m y i)) := by
    intro φ hφ i
    refine bounded_family_eq_subst (hq cd.analytic_with_poly_derivatives cd.ℓ cd.T h_indep_family_2 S'' hbase (fun m => cd.zeta_base_value m (Fin.castAdd k i))
      (cd.kappa_linear_form (Fin.castAdd k i)) (cd.κ' (Fin.castAdd k i)) φ hφ (h_kappa_zero i)) ?_
    funext m y
    rw [zeta_first_n_coords, zeta_expansion_formula_evaluation_construction_data_2]
  have coefficient_inl : ∀ j, has_analytic_factorization cd.T S'' (fun m y => cd.scaled_zeta_value m y j) := by
    intro j
    rcases h_kappa_zero_or j with h0 | h1
    · refine bounded_family_eq_subst (tendsto_scaled_linear_form h_cd_positive (fun m => exp_decay_factor (((cd.sq (Fin.natAdd n j) : ℚ) : ℂ) *
        cd.zeta_base_value m (Fin.natAdd n j))) (fun m => q_param_never_zero _)
        (((cd.sq (Fin.natAdd n j) : ℚ) : ℂ) • cd.kappa_linear_form (Fin.natAdd n j))) ?_
      funext m y
      rw [scaled_zeta_value, cd.zeta_expansion_formula_evaluation_construction_data_3, ← q_param_add_mul]
      congr 1
      simp [h0]
    · have h_nilpotent_2 : is_pull_family S'' (fun m y => auxiliary_structure_hypotheses_transcendence_flatness_framework cd.T m <
          ((fun m => ((cd.sq (Fin.natAdd n j) : ℚ) : ℂ) * cd.zeta_base_value m (Fin.natAdd n j)) m +
            (((cd.sq (Fin.natAdd n j) : ℚ) : ℂ) • cd.kappa_linear_form (Fin.natAdd n j)) y.1 +
            ∑ i, (((fun i => cd.sq (Fin.natAdd n j) * cd.κ' (Fin.natAdd n j) i) i : ℚ) : ℂ) *
              y.2 i).im) := by
        refine h1.mono fun m hm y hy => ?_
        have h2 : auxiliary_structure_hypotheses_transcendence_flatness_framework cd.T m <
            (((cd.sq (Fin.natAdd n j) : ℚ) : ℂ) * cd.zeta m y (Fin.natAdd n j)).im := hm y hy
        rw [cd.zeta_expansion_formula_evaluation_construction_data_3] at h2
        exact h2
      refine bounded_family_eq_subst (hq cd.analytic_with_poly_derivatives cd.ℓ cd.T h_indep_family_2 S'' hbase
        (fun m => ((cd.sq (Fin.natAdd n j) : ℚ) : ℂ) * cd.zeta_base_value m (Fin.natAdd n j))
        (((cd.sq (Fin.natAdd n j) : ℚ) : ℂ) • cd.kappa_linear_form (Fin.natAdd n j))
        (fun i => cd.sq (Fin.natAdd n j) * cd.κ' (Fin.natAdd n j) i) id analyticOnNhd_id
        (Or.inr h_nilpotent_2)) ?_
      funext m y
      rw [scaled_zeta_value, cd.zeta_expansion_formula_evaluation_construction_data_3]
      rfl
  rcases G with e | F | e | l
  · exact bounded_family_eq_subst (tendsto_mvpolynomial_eval witness_exists_4 h1b cover_refinement h_aeval_invariance hT (fun e' m y => cd.affine_coordinate m y e') aG
      (fun m => cd.Pm e m) δ (fun m => total_coeff_degree e m)) (by funext m y; rfl)
  · refine bounded_finset_sum_bounded_families_cusp_forms witness_exists_4 cover_refinement h_aeval_invariance hT _ _ fun d _ => bounded_scalar_mult_bounded_families_cusp_forms cover_refinement hT _ ?_
    refine tendsto_finset_prod_2 h1b h_aeval_invariance hT _ _ fun v _ => ?_
    rcases v with i | j
    · exact bounded_family_eq_subst (bounded_mul_bounded_families_cusp_forms h1b hT (tendsto_pow h1b h_aeval_invariance hT
        (tendsto_pow h1b h_aeval_invariance hT (a_E_j_commute e4_cusp_function e4_cusp_analytic i) 3) _) (tendsto_pow h1b h_aeval_invariance hT (a_E_j_commute discriminant_cusp_function discriminant_cusp_analytic i) _))
        (by funext m y; rfl)
    · exact bounded_family_eq_subst (tendsto_pow h1b h_aeval_invariance hT (coefficient_inl j) _) (by funext m y; rfl)
  · exact bounded_family_eq_subst (bounded_sub_bounded_families_cusp_forms witness_exists_4 cover_refinement hT (bounded_add_bounded_families_cusp_forms witness_exists_4 hT
      (bounded_mul_bounded_families_cusp_forms h1b hT (aG _) (local_coefficient _)) (aG _))
      (bounded_mul_bounded_families_cusp_forms h1b hT (local_coefficient _) (bounded_add_bounded_families_cusp_forms witness_exists_4 hT (bounded_mul_bounded_families_cusp_forms h1b hT (aG _) (local_coefficient _)) (aG _))))
      (by funext m y; rfl)
  · exact bounded_family_eq_subst (bounded_sub_bounded_families_cusp_forms witness_exists_4 cover_refinement hT (bounded_finset_sum_bounded_families_cusp_forms witness_exists_4 cover_refinement h_aeval_invariance hT Finset.univ _
      fun j _ => bounded_scalar_mult_bounded_families_cusp_forms cover_refinement hT (fun m => ((cd.a m l j : ℤ) : ℂ)) (local_coefficient _)) (aG _))
      (by funext m y; rfl)

end local_chart_structure_nonvanishing_interpolation

namespace local_chart_structure_nonvanishing_interpolation

variable {n k c c' : ℕ} (cd : local_chart_structure_nonvanishing_interpolation n k c c')

def kappa_abs_sum : ℝ := ∑ j, ∑ i, |((cd.κ j i : ℚ) : ℝ)|

def kappa_prime_abs_sum : ℝ := ∑ j, ∑ i, |((cd.κ' j i : ℚ) : ℝ)|

theorem kappa_abs_sum_nonnegativity : 0 ≤ cd.kappa_abs_sum :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem second_bound_nonnegativity : 0 ≤ cd.kappa_prime_abs_sum :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem operator_norm_bound_single (j : Fin (n + k)) (t : Fin cd.analytic_with_poly_derivatives → ℂ) : ‖cd.kappa_linear_form j t‖ ≤ cd.kappa_abs_sum * ‖t‖ := by
  have h1 : ‖cd.kappa_linear_form j t‖ ≤ (∑ i, |((cd.κ j i : ℚ) : ℝ)|) *
      ‖fun i => t (cd.sum_x_coords (Sum.inr (Sum.inl i)))‖ := norm_sum_rational_bound (cd.κ j) _
  have h2 : ‖fun i => t (cd.sum_x_coords (Sum.inr (Sum.inl i)))‖ ≤ ‖t‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg t)).2 fun i => norm_le_pi_norm t _
  calc ‖cd.kappa_linear_form j t‖ ≤ (∑ i, |((cd.κ j i : ℚ) : ℝ)|) * ‖t‖ :=
        h1.trans (mul_le_mul_of_nonneg_left h2 (Finset.sum_nonneg fun _ _ => abs_nonneg _))
    _ ≤ cd.kappa_abs_sum * ‖t‖ := mul_le_mul_of_nonneg_right (row_sum_le_total_sum cd.κ j) (norm_nonneg _)

theorem operator_norm_bound_pair (j : Fin (n + k)) (y : X cd.analytic_with_poly_derivatives cd.ℓ) : ‖cd.zeta_eval_triple j y‖ ≤ (cd.kappa_abs_sum + cd.kappa_prime_abs_sum) * ‖y‖ := by
  have e : cd.zeta_eval_triple j y = cd.kappa_linear_form j y.1 + ∑ i, ((cd.κ' j i : ℚ) : ℂ) * y.2 i := rfl
  have h1 := cd.operator_norm_bound_single j y.1
  have h2 : ‖∑ i, ((cd.κ' j i : ℚ) : ℂ) * y.2 i‖ ≤ cd.kappa_prime_abs_sum * ‖y.2‖ :=
    (norm_sum_rational_bound (cd.κ' j) y.2).trans
      (mul_le_mul_of_nonneg_right (row_sum_le_total_sum cd.κ' j) (norm_nonneg _))
  have h3 := norm_fst_le y
  have h4 := norm_snd_le y
  rw [e]
  calc ‖cd.kappa_linear_form j y.1 + ∑ i, ((cd.κ' j i : ℚ) : ℂ) * y.2 i‖
      ≤ ‖cd.kappa_linear_form j y.1‖ + ‖∑ i, ((cd.κ' j i : ℚ) : ℂ) * y.2 i‖ := norm_add_le _ _
    _ ≤ cd.kappa_abs_sum * ‖y.1‖ + cd.kappa_prime_abs_sum * ‖y.2‖ := add_le_add h1 h2
    _ ≤ cd.kappa_abs_sum * ‖y‖ + cd.kappa_prime_abs_sum * ‖y‖ := add_le_add (mul_le_mul_of_nonneg_left h3 cd.kappa_abs_sum_nonnegativity)
        (mul_le_mul_of_nonneg_left h4 cd.second_bound_nonnegativity)
    _ = (cd.kappa_abs_sum + cd.kappa_prime_abs_sum) * ‖y‖ := by ring

theorem operator_norm_bound_total (y : X cd.analytic_with_poly_derivatives cd.ℓ) : ‖cd.low_level_map_evaluation_maps_and_complement_decomposition_3 y‖ ≤ (cd.kappa_abs_sum + cd.kappa_prime_abs_sum) * ‖y‖ :=
  (pi_norm_le_iff_of_nonneg (mul_nonneg (add_nonneg cd.kappa_abs_sum_nonnegativity cd.second_bound_nonnegativity)
    (norm_nonneg _))).2 fun j => cd.operator_norm_bound_pair j y

theorem zeta_decomposition_bound (h_tendsto_3 : Tendsto cd.T good_element_structure_graded_factorization_step atTop) :
    ∃ C : ℝ, ∀ᶠ m in good_element_structure_graded_factorization_step, ∃ (obtain_laurent : Fin (n + k) → ℂ) (int_lattice_subgroup : X cd.analytic_with_poly_derivatives cd.ℓ →ₗ[ℂ] (Fin (n + k) → ℂ)),
      (∀ x, cd.zeta m x = obtain_laurent + int_lattice_subgroup x) ∧ ∀ x, ‖int_lattice_subgroup x‖ ≤ cd.T m ^ C * ‖x‖ := by
  refine ⟨1, ?_⟩
  filter_upwards [h_tendsto_3.eventually_ge_atTop (cd.kappa_abs_sum + cd.kappa_prime_abs_sum)] with m hm
  refine ⟨cd.zeta_base_value m, cd.low_level_map_evaluation_maps_and_complement_decomposition_3, fun x => cd.zeta_vector_decomposition m x, fun x => ?_⟩
  rw [Real.rpow_one]
  exact (cd.operator_norm_bound_total x).trans (mul_le_mul_of_nonneg_right hm (norm_nonneg _))

theorem injection_on_set
    (h_frobenius_defect_eq : ∀ j, (Pi.single j (1 : ℚ) : Fin (n + k) → ℚ) =
      ∑ i, cd.κ j i • cd.μ i + ∑ i, cd.κ' j i • cd.μ' i)
    (m : ℕ) (A : Set (X (n + k) 0)) : Set.InjOn (cd.pair_shift m) A := by
  intro x _ x' _ h
  have h1 : x.1 = x'.1 := by rw [← cd.zeta_inverts_section h_frobenius_defect_eq m x, ← cd.zeta_inverts_section h_frobenius_defect_eq m x', h]
  exact Prod.ext h1 (Subsingleton.elim _ _)

theorem zeta_component_formula (Λ : Submodule ℚ (Fin (n + k) → ℚ)) (hli : LinearIndependent ℚ cd.μ)
    (exists_integer_valued_element_sharing_kernel : Submodule.span ℚ (Set.range cd.μ) = Λ)
    (h_frobenius_defect_eq : ∀ j, (Pi.single j (1 : ℚ) : Fin (n + k) → ℚ) =
      ∑ i, cd.κ j i • cd.μ i + ∑ i, cd.κ' j i • cd.μ' i)
    (hcomp : ∀ x : Fin cd.ℓ → ℚ, (∑ i, x i • cd.μ' i) ∈ Λ → x = 0) (m : ℕ)
    (y : X cd.analytic_with_poly_derivatives cd.ℓ) : y.2 = fun i => ∑ j, ((cd.μ' i j : ℚ) : ℂ) * cd.zeta m y j := by
  funext i
  simp_rw [zeta_alternate_expansion]
  rw [show (∑ j, ((cd.μ' i j : ℚ) : ℂ) * (∑ k, ((cd.κ j k : ℚ) : ℂ) *
      (cd.mu_applied_to_base m k + cd.complex_analytic_bound y (Sum.inr (Sum.inl k))) + ∑ k, ((cd.κ' j k : ℚ) : ℂ) * y.2 k)) =
      ∑ j, ((cd.μ' i j : ℚ) : ℂ) * ∑ k, ((cd.κ j k : ℚ) : ℂ) *
        (cd.mu_applied_to_base m k + cd.complex_analytic_bound y (Sum.inr (Sum.inl k))) +
      ∑ j, ((cd.μ' i j : ℚ) : ℂ) * ∑ k, ((cd.κ' j k : ℚ) : ℂ) * y.2 k from by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => mul_add _ _ _]
  rw [double_sum_reorder_complex (fun j => cd.μ' i j) cd.κ (fun k => cd.mu_applied_to_base m k + cd.complex_analytic_bound y (Sum.inr (Sum.inl k))),
    double_sum_reorder_complex (fun j => cd.μ' i j) cd.κ' y.2]
  obtain ⟨hA, hB⟩ := dual_orthogonality_relations cd.μ cd.μ' cd.κ cd.κ' Λ hli exists_integer_valued_element_sharing_kernel h_frobenius_defect_eq hcomp i
  simp only [hA, hB]
  simp only [Rat.cast_zero, zero_mul, Finset.sum_const_zero, zero_add]
  rw [Finset.sum_eq_single i (fun b _ hb => by simp [hb]) (by simp)]
  simp

theorem zeta_continuity (m : ℕ) (j : Fin (n + k)) :
    Continuous fun y : X cd.analytic_with_poly_derivatives cd.ℓ => cd.zeta m y j := by
  have : (fun y : X cd.analytic_with_poly_derivatives cd.ℓ => cd.zeta m y j) = fun y => cd.zeta_base_value m j + cd.zeta_eval_triple j y := rfl
  rw [this]
  exact continuous_const.add (cd.zeta_eval_triple j).continuous_of_finiteDimensional

theorem continuity_evaluation_construction_data (m : ℕ) (e : matrix_linear_index_type c c') :
    Continuous fun y : X cd.analytic_with_poly_derivatives cd.ℓ => cd.affine_coordinate m y e := by
  have : (fun y : X cd.analytic_with_poly_derivatives cd.ℓ => cd.affine_coordinate m y e) =
      fun y => ((cd.g_at_base m e : ℤ) : ℂ) + ((cd.T m : ℝ) : ℂ) * y.1 (cd.sum_x_coords (Sum.inl e)) := rfl
  rw [this]
  fun_prop

theorem h_constant_on_fiber (hT : ∀ m, 1 ≤ cd.T m) (S' : finite_set_sequence_pair (n + k) 0) :
    ∀ᶠ m in good_element_structure_graded_factorization_step, ∀ x ∈ cd.period_domain_seminorm_axiom_bundle.pushforward_x S' m, ∀ x' ∈ cd.period_domain_seminorm_axiom_bundle.pushforward_x S' m, cd.period_domain_seminorm_axiom_bundle.h m x = cd.period_domain_seminorm_axiom_bundle.h m x' := by
  refine Filter.Eventually.of_forall fun m y hy y' hy' => ?_
  obtain ⟨x, -, rfl⟩ := cd.image_membership_characterization_evaluation_construction_data.1 hy
  obtain ⟨x', -, rfl⟩ := cd.image_membership_characterization_evaluation_construction_data.1 hy'
  show cd.h_linear_map m (cd.pair_shift m x) = cd.h_linear_map m (cd.pair_shift m x')
  rw [cd.on_section hT, cd.on_section hT]

theorem lipschitz_estimate_evaluation_construction_data (hT : ∀ m, 1 ≤ cd.T m) : ∃ C : ℝ, ∀ᶠ m in good_element_structure_graded_factorization_step, ∀ x x' : X cd.analytic_with_poly_derivatives cd.ℓ,
    ‖x.2 - x'.2‖ ≤ cd.T m ^ C * (‖x.1 - x'.1‖ + ‖cd.h_linear_map m x - cd.h_linear_map m x'‖) := by
  refine ⟨1, Filter.Eventually.of_forall fun m y y' => ?_⟩
  have analytic_approx_3 := hT m
  rw [Real.rpow_one]
  set w := y - y' with hw
  have hw1 : y.1 - y'.1 = w.1 := rfl
  have exists_lift_with_decomposition : y.2 - y'.2 = w.2 := rfl
  have linear_map_diff : cd.h_linear_map m y - cd.h_linear_map m y' = cd.h_linear_map m w := by rw [hw, map_sub]
  rw [hw1, exists_lift_with_decomposition, linear_map_diff]
  have norm_eq_self_2 : ‖((cd.T m : ℝ) : ℂ)‖ = cd.T m := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have hk : ∀ l, ‖w.2 l‖ ≤ ‖cd.h_linear_map m w‖ + cd.T m * ‖w.1‖ := by
    intro l
    have e1 : cd.h_linear_map m w l = w.2 l - ((cd.T m : ℝ) : ℂ) * w.1 (cd.sum_x_coords (Sum.inr (Sum.inr l))) := rfl
    have e : w.2 l = cd.h_linear_map m w l + ((cd.T m : ℝ) : ℂ) * w.1 (cd.sum_x_coords (Sum.inr (Sum.inr l))) := by
      rw [e1]
      ring
    rw [e]
    calc _ ≤ ‖cd.h_linear_map m w l‖ + ‖((cd.T m : ℝ) : ℂ) * w.1 (cd.sum_x_coords (Sum.inr (Sum.inr l)))‖ :=
          norm_add_le _ _
      _ ≤ ‖cd.h_linear_map m w‖ + cd.T m * ‖w.1‖ := by
        rw [norm_mul, norm_eq_self_2]
        exact add_le_add (norm_le_pi_norm _ l)
          (mul_le_mul_of_nonneg_left (norm_le_pi_norm _ _) (by linarith))
  have boolean_component_weight : ‖w.2‖ ≤ ‖cd.h_linear_map m w‖ + cd.T m * ‖w.1‖ :=
    (pi_norm_le_iff_of_nonneg (add_nonneg (norm_nonneg _)
      (mul_nonneg (by linarith) (norm_nonneg _)))).2 hk
  have ha := norm_nonneg (cd.h_linear_map m w)
  have hb := norm_nonneg w.1
  nlinarith [mul_le_mul_of_nonneg_right analytic_approx_3 ha]

theorem vanishing_on_zero_fiber {m : ℕ} {y : X cd.analytic_with_poly_derivatives cd.ℓ} (hf : ∀ i, cd.period_domain_seminorm_axiom_bundle.f i m y = 0) (G : extended_index_type_bounded_families_cusp_forms c c' cd.quadratic_form_bound_span) :
    cd.constraint_function G m y = 0 := by
  have := hf (Fintype.equivFin (extended_index_type_bounded_families_cusp_forms c c' cd.quadratic_form_bound_span) G)
  simpa [period_domain_seminorm_axiom_bundle] using this

end local_chart_structure_nonvanishing_interpolation

namespace local_chart_structure_nonvanishing_interpolation

variable {n k c c' : ℕ} (cd : local_chart_structure_nonvanishing_interpolation n k c c')

theorem local_property_on_fiber (hT : ∀ m, 1 ≤ cd.T m)
    (h_frobenius_defect_eq : ∀ j, (Pi.single j (1 : ℚ) : Fin (n + k) → ℚ) =
      ∑ i, cd.κ j i • cd.μ i + ∑ i, cd.κ' j i • cd.μ' i)
    (hsq : ∀ j, cd.sq j = 1 ∨ cd.sq j = -1) (S' : finite_set_sequence_pair (n + k) 0)
    (existence_special_eigenvector : ∀ᶠ m in good_element_structure_graded_factorization_step, cd.triplet_structure S' m) :
    ∀ᶠ m in good_element_structure_graded_factorization_step, ∀ x₀ ∈ cd.period_domain_seminorm_axiom_bundle.pushforward_x S' m, ∀ᶠ x in 𝓝 x₀, (∀ i, cd.period_domain_seminorm_axiom_bundle.f i m x = 0) →
      cd.period_domain_seminorm_axiom_bundle.h m x = cd.period_domain_seminorm_axiom_bundle.h m x₀ →
        (make_system cd.pr cd.quadratic_form_bound_span cd.T cd.a).respects_quadratic_scaling m (cd.period_domain_seminorm_axiom_bundle.choose_gal_lift m x) (cd.period_domain_seminorm_axiom_bundle.zeta m x) := by
  filter_upwards [existence_special_eigenvector] with m hm y₀ hy₀
  obtain ⟨x, hx, rfl⟩ := cd.image_membership_characterization_evaluation_construction_data.1 hy₀
  obtain ⟨one_point_weighted_sum_probabilistic_independence_bounds, -⟩ := hm.2 x hx
  obtain ⟨⟨-, hIm, h_lift_preserves_pair, -⟩, -, -, -, -⟩ := one_point_weighted_sum_probabilistic_independence_bounds
  have norm_nonneg_z := cd.zeta_inverts_section h_frobenius_defect_eq m x
  have hg0 := cd.threshold_evaluation_identity hT m x
  have zeta_im_pos : ∀ᶠ y in 𝓝 (cd.pair_shift m x), ∀ i : Fin n, 0 < (cd.zeta m y (Fin.castAdd k i)).im := by
    refine Filter.eventually_all.2 fun i => ?_
    have h0 : 0 < (cd.zeta m (cd.pair_shift m x) (Fin.castAdd k i)).im := by
      rw [norm_nonneg_z]
      have := hIm i
      rwa [split_inl_evaluation] at this
    exact ((Complex.continuous_im.comp (cd.zeta_continuity m _)).tendsto _).eventually
      (lt_mem_nhds h0)
  have h_det : ∀ᶠ y in 𝓝 (cd.pair_shift m x), ∀ e : Fin c,
      cd.affine_coordinate m y (Sum.inl (e, 0, 0)) * cd.affine_coordinate m y (Sum.inl (e, 1, 1)) -
        cd.affine_coordinate m y (Sum.inl (e, 0, 1)) * cd.affine_coordinate m y (Sum.inl (e, 1, 0)) ≠ 0 := by
    refine Filter.eventually_all.2 fun e => ?_
    have hc : Continuous fun y => cd.affine_coordinate m y (Sum.inl (e, 0, 0)) * cd.affine_coordinate m y (Sum.inl (e, 1, 1)) -
        cd.affine_coordinate m y (Sum.inl (e, 0, 1)) * cd.affine_coordinate m y (Sum.inl (e, 1, 0)) :=
      ((cd.continuity_evaluation_construction_data m _).mul (cd.continuity_evaluation_construction_data m _)).sub
        ((cd.continuity_evaluation_construction_data m _).mul (cd.continuity_evaluation_construction_data m _))
    have h0 : cd.affine_coordinate m (cd.pair_shift m x) (Sum.inl (e, 0, 0)) * cd.affine_coordinate m (cd.pair_shift m x) (Sum.inl (e, 1, 1)) -
        cd.affine_coordinate m (cd.pair_shift m x) (Sum.inl (e, 0, 1)) * cd.affine_coordinate m (cd.pair_shift m x) (Sum.inl (e, 1, 0)) ≠ 0 := by
      rw [hg0]
      exact (h_lift_preserves_pair e).1
    exact hc.continuousAt.eventually_ne h0
  have eventually_pair_shift : ∀ᶠ y in 𝓝 (cd.pair_shift m x), ∀ e : Fin c, (cd.pr e).1 = (cd.pr e).2 →
      cd.affine_coordinate m y (Sum.inl (e, 1, 0)) ≠ 0 := by
    refine Filter.eventually_all.2 fun e => ?_
    by_cases he : (cd.pr e).1 = (cd.pr e).2
    · have h0 : cd.affine_coordinate m (cd.pair_shift m x) (Sum.inl (e, 1, 0)) ≠ 0 := by
        rw [hg0]
        exact (h_lift_preserves_pair e).2.2 he
      exact ((cd.continuity_evaluation_construction_data m _).continuousAt.eventually_ne h0).mono fun y hy _ => hy
    · exact Filter.Eventually.of_forall fun y h => absurd h he
  filter_upwards [zeta_im_pos, h_det, eventually_pair_shift] with y hasFDeriv_im_of_hasDerivAt differentiability_of_matrix_determinant preservation hf hh
  have hfG := cd.vanishing_on_zero_fiber hf
  change cd.h_linear_map m y = cd.h_linear_map m (cd.pair_shift m x) at hh
  have hzf : cd.zeta_shifted m y.1 = cd.zeta m y := cd.zeta_decomposition_formula m y (hh.trans (cd.on_section hT m x))
  show mixture_condition cd.pr cd.quadratic_form_bound_span (cd.a m) (cd.affine_coordinate m y) (shifted_complex_vec (cd.zeta m y))
  refine ⟨fun F hF => ?_, fun i => ?_, fun e => ⟨differentiability_of_matrix_determinant e, ?_, preservation e⟩, fun l => ?_⟩
  · have h1 := hfG (Sum.inr (Sum.inl ⟨F, hF⟩))
    simp only [constraint_function] at h1
    rw [cd.mv_polynomial_eval_factorization hsq F m y hasFDeriv_im_of_hasDerivAt] at h1
    exact (mul_eq_zero.mp h1).resolve_right (Finset.prod_ne_zero_iff.mpr fun v _ =>
      cd.product_factor_nonzero m y hasFDeriv_im_of_hasDerivAt _ v)
  · rw [split_inl_evaluation]
    exact hasFDeriv_im_of_hasDerivAt i
  · have h2 := hfG (Sum.inr (Sum.inr (Sum.inl e)))
    simp only [constraint_function] at h2
    rw [hzf] at h2
    simp only [mem_pow_mul_E, split_inl_evaluation]
    linear_combination h2
  · have h3 := hfG (Sum.inr (Sum.inr (Sum.inr l)))
    simp only [constraint_function] at h3
    rw [hzf] at h3
    simp only [split_inr_evaluation]
    linear_combination h3

theorem fiber_separation (hT : ∀ m, 1 ≤ cd.T m) (Λ : Submodule ℚ (Fin (n + k) → ℚ))
    (hli : LinearIndependent ℚ cd.μ) (exists_integer_valued_element_sharing_kernel : Submodule.span ℚ (Set.range cd.μ) = Λ)
    (h_frobenius_defect_eq : ∀ j, (Pi.single j (1 : ℚ) : Fin (n + k) → ℚ) =
      ∑ i, cd.κ j i • cd.μ i + ∑ i, cd.κ' j i • cd.μ' i)
    (hcomp : ∀ x : Fin cd.ℓ → ℚ, (∑ i, x i • cd.μ' i) ∈ Λ → x = 0)
    (hinj : ∀ u : Fin cd.s' → ℂ, Function.Injective fun inj_pair_variable : (Fin cd.s' → ℂ) × (Fin cd.ℓ → ℂ) =>
        fun j => ∑ i, ((cd.κ j i : ℚ) : ℂ) * (u i + inj_pair_variable.1 i) + ∑ i, ((cd.κ' j i : ℚ) : ℂ) * inj_pair_variable.2 i)
    (S' : finite_set_sequence_pair (n + k) 0) :
    ∀ᶠ m in good_element_structure_graded_factorization_step, ∀ x₀ ∈ cd.period_domain_seminorm_axiom_bundle.pushforward_x S' m, ∀ᶠ x in 𝓝 x₀, (∀ i, cd.period_domain_seminorm_axiom_bundle.f i m x = 0) →
      cd.period_domain_seminorm_axiom_bundle.h m x = cd.period_domain_seminorm_axiom_bundle.h m x₀ → cd.period_domain_seminorm_axiom_bundle.choose_gal_lift m x = cd.period_domain_seminorm_axiom_bundle.choose_gal_lift m x₀ →
        cd.period_domain_seminorm_axiom_bundle.zeta m x = cd.period_domain_seminorm_axiom_bundle.zeta m x₀ → x = x₀ := by
  refine Filter.Eventually.of_forall fun m y₀ _ =>
    Filter.Eventually.of_forall fun y _ hh hg hz => ?_
  change cd.h_linear_map m y = cd.h_linear_map m y₀ at hh
  change cd.affine_coordinate m y = cd.affine_coordinate m y₀ at hg
  change cd.zeta m y = cd.zeta m y₀ at hz
  have valuation_subring_integral := cd.T_nonzero_evaluation_construction_data hT m
  have h2 : y.2 = y₀.2 := by
    rw [cd.zeta_component_formula Λ hli exists_integer_valued_element_sharing_kernel h_frobenius_defect_eq hcomp m y, cd.zeta_component_formula Λ hli exists_integer_valued_element_sharing_kernel h_frobenius_defect_eq hcomp m y₀, hz]
  have hτ : (fun i => cd.complex_analytic_bound y (Sum.inr (Sum.inl i))) = fun i => cd.complex_analytic_bound y₀ (Sum.inr (Sum.inl i)) := by
    have := @hinj (cd.mu_applied_to_base m) (fun i => cd.complex_analytic_bound y (Sum.inr (Sum.inl i)), y.2)
      (fun i => cd.complex_analytic_bound y₀ (Sum.inr (Sum.inl i)), y₀.2) (by
        funext j
        have e1 := cd.zeta_alternate_expansion m y j
        have e2 := cd.zeta_alternate_expansion m y₀ j
        simp only
        rw [← e1, ← e2, hz])
    exact congrArg Prod.fst this
  have h1 : y.1 = y₀.1 := by
    funext q
    obtain ⟨p, rfl⟩ := cd.sum_x_coords.surjective q
    change cd.complex_analytic_bound y p = cd.complex_analytic_bound y₀ p
    rcases p with e | i | l
    · have := congrFun hg e
      simp only [affine_coordinate] at this
      exact mul_left_cancel₀ valuation_subring_integral (add_left_cancel this)
    · exact congrFun hτ i
    · have := congrFun hh l
      change y.2 l - ((cd.T m : ℝ) : ℂ) * y.1 (cd.sum_x_coords (Sum.inr (Sum.inr l))) =
        y₀.2 l - ((cd.T m : ℝ) : ℂ) * y₀.1 (cd.sum_x_coords (Sum.inr (Sum.inr l))) at this
      rw [h2] at this
      exact mul_left_cancel₀ valuation_subring_integral (sub_right_injective this)
  exact Prod.ext h1 h2

end local_chart_structure_nonvanishing_interpolation

theorem coordinate_norm_and_real_part_bound {n k c c' : ℕ} {pr : Fin c → Fin n × Fin n}
    {quadratic_form_bound_span : Finset (MvPolynomial (sum_index_type n k) ℂ)} {T : ℝ} {a : Fin c' → Fin k → ℤ}
    {d : matrix_linear_index_type c c' → ℤ} {y : Fin (n + k) → ℂ} (h : bounded_mixture_condition pr quadratic_form_bound_span T a d (shifted_complex_vec y)) (j : Fin (n + k)) :
    ‖y j‖ ≤ T ∧ |(y j).re| ≤ 1 := by
  have h1 := h.2.2.1 (finSumFinEquiv.symm j)
  have h2 := h.2.2.2.1 (finSumFinEquiv.symm j)
  simp only [shifted_complex_vec, Equiv.apply_symm_apply] at h1 h2
  exact ⟨h1, h2⟩

theorem asymptotic_convergence_bound {n k c c' : ℕ} {pr : Fin c → Fin n × Fin n}
    {quadratic_form_bound_span : Finset (MvPolynomial (sum_index_type n k) ℂ)} {T : ℕ → ℝ} {a : ℕ → Fin c' → Fin k → ℤ}
    {S : finite_set_sequence_pair (n + k) 0} {g : ℕ → X (n + k) 0 → matrix_linear_index_type c c' → ℤ} {s' ℓ : ℕ}
    (μ : Fin s' → Fin (n + k) → ℚ) (μ' : Fin ℓ → Fin (n + k) → ℚ)
    (analytic_approx_3 : ∀ m, 1 ≤ T m) (h_log_height_bound_11 : is_pull_family S (fun m x => bounded_mixture_condition pr quadratic_form_bound_span (T m) (a m) (g m x) (shifted_complex_vec x.1)))
    (hμ : ∀ i, μ i ∈ ideal_geometry_conjectures.GL.Loc T S) (p : index_type_bounded_families_cusp_forms c c' s' ℓ) :
    ∀ η : ℝ, 0 < η → ∃ C : ℝ, ∀ᶠ m in good_element_structure_graded_factorization_step, ∃ c0 : ℂ, ∀ x ∈ S m,
      ‖evaluation_function T g μ μ' p m x - c0‖ ≤ C * T m ^ η := by
  intro η hη
  have t_pow_eta_ge_one : ∀ m, 1 ≤ T m ^ η := fun m => Real.one_le_rpow (analytic_approx_3 m) hη.le
  rcases p with e | i | l
  · refine ⟨1, ?_⟩
    filter_upwards [h_log_height_bound_11] with m hm
    refine ⟨0, fun x hx => ?_⟩
    have hb := (hm x hx).2.1 e
    have h_cd_positive : 0 < T m := by linarith [analytic_approx_3 m]
    simp only [evaluation_function, sub_zero, one_mul]
    rw [norm_div, Complex.norm_intCast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h_cd_positive]
    exact ((div_le_one h_cd_positive).2 hb).trans (t_pow_eta_ge_one m)
  · have hL : μ i ∈ ideal_geometry_conjectures.GL.loc_approximating_set T S := hμ i
    obtain ⟨C, hC⟩ := hL η hη
    refine ⟨(∑ j, |((μ i j : ℚ) : ℝ)|) + |C|, ?_⟩
    filter_upwards [hC, h_log_height_bound_11] with m hc hr
    obtain ⟨c0, hc0⟩ := hc
    refine ⟨(c0 : ℂ) * Complex.I, fun x hx => ?_⟩
    have one_point_weighted_sum_probabilistic_independence_bounds := hr x hx
    simp only [evaluation_function]
    set w : ℂ := ∑ j, ((μ i j : ℚ) : ℂ) * x.1 j with hw
    have hasFDeriv_re_of_hasDerivAt : (w - (c0 : ℂ) * Complex.I).re = ∑ j, ((μ i j : ℚ) : ℝ) * (x.1 j).re := by
      simp [hw, Complex.re_sum, Complex.mul_re]
    have hasFDeriv_im_of_hasDerivAt : (w - (c0 : ℂ) * Complex.I).im = ∑ j, ((μ i j : ℚ) : ℝ) * (x.1 j).im - c0 := by
      simp [hw, Complex.im_sum, Complex.mul_im]
    have h1 : |∑ j, ((μ i j : ℚ) : ℝ) * (x.1 j).re| ≤ ∑ j, |((μ i j : ℚ) : ℝ)| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [abs_mul]
      have : |(x.1 j).re| ≤ 1 := (coordinate_norm_and_real_part_bound one_point_weighted_sum_probabilistic_independence_bounds j).2
      exact (mul_le_mul_of_nonneg_left this (abs_nonneg _)).trans_eq (mul_one _)
    have h2 := hc0 x hx
    have h3 : C * T m ^ η ≤ |C| * T m ^ η :=
      mul_le_mul_of_nonneg_right (le_abs_self C) (by linarith [t_pow_eta_ge_one m])
    calc ‖w - (c0 : ℂ) * Complex.I‖ ≤ |(w - (c0 : ℂ) * Complex.I).re| +
          |(w - (c0 : ℂ) * Complex.I).im| := Complex.norm_le_abs_re_add_abs_im _
      _ ≤ (∑ j, |((μ i j : ℚ) : ℝ)|) + |C| * T m ^ η := by
          rw [hasFDeriv_re_of_hasDerivAt, hasFDeriv_im_of_hasDerivAt]
          exact add_le_add h1 (h2.trans h3)
      _ ≤ ((∑ j, |((μ i j : ℚ) : ℝ)|) + |C|) * T m ^ η := by
          have := t_pow_eta_ge_one m
          have hB : 0 ≤ ∑ j, |((μ i j : ℚ) : ℝ)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
          nlinarith
  · refine ⟨∑ j, |((μ' l j : ℚ) : ℝ)|, ?_⟩
    filter_upwards [h_log_height_bound_11] with m hm
    refine ⟨0, fun x hx => ?_⟩
    have h_cd_positive : 0 < T m := by linarith [analytic_approx_3 m]
    have hB : 0 ≤ ∑ j, |((μ' l j : ℚ) : ℝ)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hb : ‖x.1‖ ≤ T m :=
      (pi_norm_le_iff_of_nonneg h_cd_positive.le).2 fun j => (coordinate_norm_and_real_part_bound (hm x hx) j).1
    simp only [evaluation_function, sub_zero]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h_cd_positive, div_le_iff₀ h_cd_positive]
    calc ‖∑ j, ((μ' l j : ℚ) : ℂ) * x.1 j‖ ≤ (∑ j, |((μ' l j : ℚ) : ℝ)|) * ‖x.1‖ :=
          norm_sum_rational_bound _ _
      _ ≤ (∑ j, |((μ' l j : ℚ) : ℝ)|) * T m := mul_le_mul_of_nonneg_left hb hB
      _ ≤ (∑ j, |((μ' l j : ℚ) : ℝ)|) * T m ^ η * T m :=
          mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hB (t_pow_eta_ge_one m)) h_cd_positive.le

theorem alias_of_main_result : ideal_geometry_conjectures.multivariate_system_framework.main_hypotheses_imply_degree_bounded := by
  intro hcell hq scaled_transcendence_basis witness_exists_4 h1b cover_refinement h_aeval_invariance h_valuation_cond_2 pf pc n k c c' pr quadratic_form_bound_span T a S g σ h_indep_family_2 h_extra_50 h_growth_conditions_2 hσ h_sigma_cond
    h_indicator_sum Pm δ total_coeff_degree p_eq_maximal_ideal
  obtain ⟨s', ℓ, μ, μ', κ, κ', group_action_jet_smoothness, hli, exists_integer_valued_element_sharing_kernel, h_frobenius_defect_eq, h_comp_cond, hcomp, h_last_9⟩ :=
    scaled_transcendence_basis (n + k) (ideal_geometry_conjectures.GL.Loc T S)
  have analytic_approx_3 : ∀ m, 1 ≤ T m := h_indep_family_2.2
  have h_tendsto_3 : Tendsto T good_element_structure_graded_factorization_step atTop := h_indep_family_2.1
  have hμ : ∀ i, μ i ∈ ideal_geometry_conjectures.GL.Loc T S := fun i => exists_integer_valued_element_sharing_kernel ▸ Submodule.subset_span ⟨i, rfl⟩
  have h_log_height_bound_11 : is_pull_family S (fun m x => bounded_mixture_condition pr quadratic_form_bound_span (T m) (a m) (g m x) (shifted_complex_vec x.1)) :=
    holds_monotone h_extra_50 (fun m x h => h.1)
  obtain ⟨S', x0, η', hsub, h_cell_property, eta_bound, hx0, hcb⟩ := hcell pf pc (X (n + k) 0) T h_indep_family_2 S
    (Fintype.card (index_type_bounded_families_cusp_forms c c' s' ℓ))
    (fun q => evaluation_function T g μ μ' ((Fintype.equivFin (index_type_bounded_families_cusp_forms c c' s' ℓ)).symm q))
    (fun q => asymptotic_convergence_bound μ μ' analytic_approx_3 h_log_height_bound_11 hμ _) h_growth_conditions_2
  let cd : local_chart_structure_nonvanishing_interpolation n k c c' :=
    ⟨pr, quadratic_form_bound_span, T, a, g, fun j => if σ j = 1 then 1 else -1, s', ℓ, μ, μ', κ, κ', x0, Pm⟩
  have hsq : ∀ j, cd.sq j = 1 ∨ cd.sq j = -1 := by
    intro j
    show (if σ j = 1 then (1 : ℚ) else -1) = 1 ∨ (if σ j = 1 then (1 : ℚ) else -1) = -1
    split_ifs
    · left; rfl
    · right; rfl
  have cd_eq_sigma : ∀ j, ((cd.sq j : ℚ) : ℝ) = σ j := by
    intro j
    show (((if σ j = 1 then (1 : ℚ) else -1 : ℚ)) : ℝ) = σ j
    rcases hσ j with h | h
    · rw [if_pos h, h]
      simp
    · rw [if_neg (by rw [h]; norm_num), h]
      simp
  have existence_special_eigenvector : ∀ᶠ m in good_element_structure_graded_factorization_step, cd.triplet_structure S' m := by
    filter_upwards [hx0, h_log_height_bound_11, Filter.eventually_all.2 p_eq_maximal_ideal] with m h0 hr hp
    exact ⟨h0, fun x hx => ⟨hr x (hsub m hx), fun e => hp e x (hsub m hx)⟩⟩
  have hbase : Base T (cd.period_domain_seminorm_axiom_bundle.pushforward_x S') := by
    refine ⟨η', eta_bound, cd.transfer_property_via_image ?_⟩
    filter_upwards [Filter.eventually_all.2 hcb] with m hm x hx
    exact (pi_norm_le_iff_of_nonneg (Real.rpow_nonneg (by linarith [analytic_approx_3 m]) _)).2
      fun q => hm q x hx
  have h_kappa_zero : ∀ i : Fin n, (cd.κ' (Fin.castAdd k i) = 0 ∧
        ∀ᶠ m in good_element_structure_graded_factorization_step, ‖exp_decay_factor (cd.zeta_base_value m (Fin.castAdd k i))‖ ≤ 1 / 2) ∨
      is_pull_family (cd.period_domain_seminorm_axiom_bundle.pushforward_x S') (fun m y => auxiliary_structure_hypotheses_transcendence_flatness_framework cd.T m < (cd.zeta_base_value m (Fin.castAdd k i) +
        cd.kappa_linear_form (Fin.castAdd k i) y.1 +
        ∑ l, ((cd.κ' (Fin.castAdd k i) l : ℚ) : ℂ) * y.2 l).im) := by
    intro i
    by_cases hj : (Pi.single (Fin.castAdd k i) (1 : ℚ) : Fin (n + k) → ℚ) ∈ ideal_geometry_conjectures.GL.Loc T S
    · left
      have hk := (h_comp_cond _).1 hj
      refine ⟨hk, ?_⟩
      filter_upwards [hx0, h_log_height_bound_11] with m h0 hr
      have hz := hr (x0 m) (hsub m h0)
      have e : cd.zeta_base_value m (Fin.castAdd k i) = (x0 m).1 (Fin.castAdd k i) := by
        have := standard_basis_decomposition_complex μ μ' κ κ' h_frobenius_defect_eq (x0 m).1 (Fin.castAdd k i)
        rw [hk] at this
        simp only [Pi.zero_apply, Rat.cast_zero, zero_mul, Finset.sum_const_zero,
          add_zero] at this
        exact this
      rw [e]
      have hasFDeriv_im_of_hasDerivAt := hz.2.2.2.2 i
      rw [local_chart_structure_nonvanishing_interpolation.split_inl_evaluation] at hasFDeriv_im_of_hasDerivAt
      exact q_param_norm_bound_bounded_families_cusp_forms _ hasFDeriv_im_of_hasDerivAt
    · right
      refine cd.transfer_property_via_image ?_
      filter_upwards [holds_respects_refinement (h_indicator_sum _ hj) hsub] with m hm x hx
      have h1 : auxiliary_structure_hypotheses_transcendence_flatness_framework T m < σ (Fin.castAdd k i) * (x.1 (Fin.castAdd k i)).im := hm x hx
      rw [h_sigma_cond i, one_mul] at h1
      show auxiliary_structure_hypotheses_transcendence_flatness_framework T m < (cd.zeta_base_value m (Fin.castAdd k i) + cd.kappa_linear_form (Fin.castAdd k i) (cd.pair_shift m x).1 +
        ∑ l, ((cd.κ' (Fin.castAdd k i) l : ℚ) : ℂ) * (cd.pair_shift m x).2 l).im
      rw [← cd.zeta_expansion_formula_evaluation_construction_data_2 m (cd.pair_shift m x) _, cd.zeta_inverts_section h_frobenius_defect_eq m x]
      exact h1
  have h_kappa_zero_or : ∀ j : Fin k, cd.κ' (Fin.natAdd n j) = 0 ∨
      is_pull_family (cd.period_domain_seminorm_axiom_bundle.pushforward_x S') (fun m y => auxiliary_structure_hypotheses_transcendence_flatness_framework cd.T m <
        (((cd.sq (Fin.natAdd n j) : ℚ) : ℂ) * cd.zeta m y (Fin.natAdd n j)).im) := by
    intro j
    by_cases hj : (Pi.single (Fin.natAdd n j) (1 : ℚ) : Fin (n + k) → ℚ) ∈ ideal_geometry_conjectures.GL.Loc T S
    · exact Or.inl ((h_comp_cond _).1 hj)
    · right
      refine cd.transfer_property_via_image ?_
      filter_upwards [holds_respects_refinement (h_indicator_sum _ hj) hsub] with m hm x hx
      have h1 : auxiliary_structure_hypotheses_transcendence_flatness_framework T m < σ (Fin.natAdd n j) * (x.1 (Fin.natAdd n j)).im := hm x hx
      show auxiliary_structure_hypotheses_transcendence_flatness_framework T m < (((cd.sq (Fin.natAdd n j) : ℚ) : ℂ) * cd.zeta m (cd.pair_shift m x) (Fin.natAdd n j)).im
      rw [cd.zeta_inverts_section h_frobenius_defect_eq m x, ← Complex.ofReal_ratCast, Complex.im_ofReal_mul, cd_eq_sigma]
      exact h1
  refine ⟨S', cd.period_domain_seminorm_axiom_bundle, hsub, h_cell_property, ?_, ?_⟩
  · exact {
      inj := fun m => cd.injection_on_set h_frobenius_defect_eq m _
      base := hbase
      analytic_factorization_3 := fun q => cd.main_growth_bound_evaluation_construction_data witness_exists_4 h1b cover_refinement h_aeval_invariance h_indep_family_2 hq _ hbase h_kappa_zero h_kappa_zero_or δ total_coeff_degree _
      is_pull_family_cond := fun q => cd.transfer_property_via_image (cd.vanishing_on_admissible_set analytic_approx_3 h_frobenius_defect_eq hsq S' existence_special_eigenvector _)
      eval_polarization := fun e => ⟨Fintype.equivFin (extended_index_type_bounded_families_cusp_forms c c' quadratic_form_bound_span) (Sum.inl e), fun m x => by
        show cd.constraint_function ((Fintype.equivFin (extended_index_type_bounded_families_cusp_forms c c' cd.quadratic_form_bound_span)).symm
          (Fintype.equivFin (extended_index_type_bounded_families_cusp_forms c c' cd.quadratic_form_bound_span) (Sum.inl e))) m x = _
        rw [Equiv.symm_apply_apply]
        rfl⟩
      gal_lift_eq_embedding := fun m x _ => cd.threshold_evaluation_identity analytic_approx_3 m x
      zeta_emb_eq := fun m x _ => cd.zeta_inverts_section h_frobenius_defect_eq m x
      eg_injective := fun e e' h => Sum.inl_injective (cd.sum_x_coords.injective h)
      h_gal_lift_eq_2 := fun m x e => rfl
      laurent_exists := cd.zeta_decomposition_bound h_tendsto_3
      ad_single_basis_image := fun m x => cd.zeta_component_formula _ hli exists_integer_valued_element_sharing_kernel h_frobenius_defect_eq hcomp m x
      eq_drop := by
        show ℓ + Module.finrank ℚ (ideal_geometry_conjectures.GL.Loc T S) = n + k
        rw [← exists_integer_valued_element_sharing_kernel, finrank_span_eq_card hli, Fintype.card_fin]
        omega
      not_in_lambda := fun kappa_witness hκ hm => hκ (hcomp kappa_witness hm)
      w_bound_2 := le_rfl
      h_eventually_equal := cd.h_constant_on_fiber analytic_approx_3 S'
      h_bound := fun _ => cd.lipschitz_estimate_evaluation_construction_data analytic_approx_3
      encode := cd.local_property_on_fiber analytic_approx_3 h_frobenius_defect_eq hsq S' existence_special_eigenvector
      semitriviality_mod_p := cd.fiber_separation analytic_approx_3 _ hli exists_integer_valued_element_sharing_kernel h_frobenius_defect_eq hcomp h_last_9 S' }
  · unfold embedding_data_multivariate_system_framework.frame_ring_homomorphism_structure
    exact ⟨rfl, fun l => cd.sum_x_coords (Sum.inr (Sum.inr l)), fun m x l => rfl⟩

end

end ideal_geometry_conjectures.multivariate_system_framework.bounded_families_cusp_forms
