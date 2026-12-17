import Proofs.inflating_function_iterate
import Proofs.polydisc_topology_properties

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.analytic_diophantine_approximation.diophantine_coboundary_action
open MvPolynomial Filter Topology
open scoped Classical
variable {s a k r T T₀ x y : ℕ} {ζ : V s} {F : ℕ → ℕ} {ρ : ℝ} {𝒮 : Finset (MvPolynomial (Option (Fin r)) ℂ)}

theorem preconnected_zero_locus_dichotomy {X ι : Type} [TopologicalSpace X] [Fintype ι] {S : Set X} (c : IsPreconnected S) {g : ι → X → ℂ}
    (h : ∀ i, ContinuousOn (g i) S)
    (n : ∀ x ∈ S, ∀ y ∈ S, (Finset.univ.filter (g · x = 0)).card = (Finset.univ.filter (g · y = 0)).card) (i : ι) :
    (∀ x ∈ S, g i x = 0) ∨ ∀ x ∈ S, g i x ≠ 0 := by
  let _ : TopologicalSpace (Finset ι) := ⊥
  have : DiscreteTopology (Finset ι) := ⟨rfl⟩
  have k : ContinuousOn (fun x => Finset.univ.filter (g · x = 0)) S := fun x m => by
    rw [ContinuousWithinAt, nhds_discrete, tendsto_pure]
    have e : ∀ᶠ y in 𝓝[S] x, ∀ j, g j x ≠ 0 → g j y ≠ 0 := eventually_all.2 fun j => by
      by_cases z : g j x = 0
      · simp [z]
      · exact (Tendsto.eventually_ne (h j x m) z).mono fun _ p _ => p
    filter_upwards [e, self_mem_nhdsWithin] with y p q
    refine Finset.eq_of_subset_of_card_le (fun j l => ?_) (n x m y q).le
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, not_not.1 fun z => p j z (Finset.mem_filter.1 l).2⟩
  by_contra! H
  obtain ⟨⟨x, m, p⟩, y, m', q⟩ := H
  have e : Finset.univ.filter (g · y = 0) = Finset.univ.filter (g · x = 0) := c.constant k m' m
  exact p (Finset.mem_filter.1 (e.le (Finset.mem_filter.2 ⟨Finset.mem_univ i, q⟩))).2

theorem bound_A_by_F (o : good_growth_bound ζ F) {j : ℕ} (p : x ≤ A j T) (l : j ≤ 9 := by decide) : x ≤ F^[1] T := p.trans ((gl_scaling_invariance.A_monotone_lie_algebra_determinant_bounds l).trans (o.to_onnf_abbrev.le T))
theorem e_is_idempotent (o : good_growth_bound ζ F) (b : growth_param_conditions T) (p : x ≤ T) (q : y ≤ T) : x * y ≤ F^[1] T := bound_A_by_F o (gl_scaling_invariance.filter_mul_step b (j := 0) p q)
theorem scaled_matrix (o : good_growth_bound ζ F) (b : growth_param_conditions T) (p : x ≤ T) : x + 1 ≤ F^[1] T := bound_A_by_F o (gl_scaling_invariance.ad b (j := 0) p (gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements b (by norm_num)))

theorem primrec_fin_cons (cmp : composition_compatibility) (o : good_growth_bound ζ F) (b : growth_param_conditions T) {h : V a → V k} {β : V a → V r} (p : is_good_map ζ T ρ h) (q : is_good_map ζ T ρ β) (i : Fin k) :
    is_good_map ζ (F^[4] T) ρ fun x => (Fin.cons (h x i) (β x) : V (r + 1)) := by
  have u := (cmp _ ζ F T o b _ _ _ _ p).2.2.2.1 _ _ q
  refine u.replace_form (le_trans (by have := i.2; omega) u.2.1) fun j => ?_
  induction j using Fin.cases with
  | zero => exact ⟨Fin.castAdd r i, fun x _ => by simp⟩
  | succ j => exact ⟨Fin.natAdd k j, fun x _ => by simp⟩

variable (𝒮) in
def hypothesis_structure_nonzero_weights (a : ℕ) (ψ : V a → V (r + 1)) : Prop := ∀ P ∈ 𝒮, (∀ x ∈ subspace_data_structure 1000 a, (box_sum_over_finite_set P (Fin.tail (ψ x))).eval (ψ x 0) = 0) ∨
  ∀ x ∈ subspace_data_structure 1000 a, (box_sum_over_finite_set P (Fin.tail (ψ x))).eval (ψ x 0) ≠ 0
variable (𝒮 ρ) in
def eigendecomposition_data (β : V a → V r) (h : V a → V k) : Prop := ∀ P ∈ 𝒮, (∀ x ∈ subspace_data_structure ρ a, box_sum_over_finite_set P (β x) = 0) ∨
  ((∀ x ∈ subspace_data_structure ρ a, ∀ Y, (box_sum_over_finite_set P (β x)).eval Y = 0 → Y ∈ Set.range (h x)) ∧
    ∀ i, (∀ x ∈ subspace_data_structure ρ a, (box_sum_over_finite_set P (β x)).eval (h x i) = 0) ∨ ∀ x ∈ subspace_data_structure ρ a, (box_sum_over_finite_set P (β x)).eval (h x i) ≠ 0)

theorem injective_family_degree_bound (cmp : composition_compatibility) (fb : pushout_property) (o : good_growth_bound ζ F) (b : growth_param_conditions T) {β : V a → V r} {h : V a → V k} (c : big_bruhat_decomposition_data ζ T 1000 β) (l : is_good_map ζ T 1000 h)
    (inj : ∀ x ∈ subspace_data_structure 1000 a, Function.Injective (h x)) (H : eigendecomposition_data 1000 𝒮 β h) :
    auxiliary_structure_for_height_bound ζ (F^[69] T) {p : V (r + 1) | Fin.tail p ∈ β '' monotone_predicate_le a} (hypothesis_structure_nonzero_weights 𝒮) := by
  have bound_iterated := o.tower_one_lower_bound b 60
  have k_leq_R_bound := o.tower_one_lower_bound bound_iterated 4
  have e : F^[4] (F^[4] (F^[60] T)) = F^[68] T := by rw [iterate_compose, iterate_compose]
  have convolution_decomposition_under_partition := (fb _ ζ F T o b a k h l inj).push (R' := F^[68] T) (o.mono T (by omega)) subset_rfl
    (fun p => (Fin.cons (p 0) (β (Fin.tail p)) : V (r + 1))) (Q' := hypothesis_structure_nonzero_weights 𝒮) fun a' ψ n_complement q _ _ _ => by
      have l1 := (cmp _ ζ F _ o bound_iterated _ _ _ _ (c.1.mono (o.le 60 T) le_rfl)).2.2.1 _ _ _ n_complement.1.computable_list_tail fun w m => (q w m).1
      have choice_q_H_pi_bound := primrec_fin_cons cmp o k_leq_R_bound (n_complement.1.mono (o.le 4 _) le_rfl) l1 0
      rw [e] at choice_q_H_pi_bound
      refine ⟨⟨choice_q_H_pi_bound, fun w m => (injective_fderiv (choice_q_H_pi_bound.analytic w m).differentiableAt).2 fun v z => ?_⟩, fun P hP => ?_⟩
      · refine (injective_fderiv (n_complement.1.analytic w m).differentiableAt).1 (n_complement.2 w m) v fun j => ?_
        have dt := (n_complement.1.computable_list_tail.analytic w m).differentiableAt
        have z' : fderiv ℂ (fun x => Fin.tail (ψ x)) w v = 0 := c.2 _ (q w m).1 (by
          rw [map_zero, ← ContinuousLinearMap.comp_apply, ← fderiv_comp w (c.1.analytic _ (q w m).1).differentiableAt dt]
          exact funext fun i => (fderiv_component_analytic_diophantine_approximation (l1.analytic w m).differentiableAt v i).trans (z i.succ))
        induction j using Fin.cases with
        | zero => exact z 0
        | succ j => exact (fderiv_component_analytic_diophantine_approximation dt v j).symm.trans (congrFun z' j)
      · simp only [Function.comp_apply, Fin.tail_cons, Fin.cons_zero]
        exact (H P hP).imp (fun z w m => by rw [z _ (q w m).1, Polynomial.eval_zero]) fun z w m u => (q w m).2 (z.1 _ (q w m).1 _ u)
  have sec : ∀ i, auxiliary_structure_for_height_bound ζ (F^[68] T) ((fun x => (Fin.cons (h x i) (β x) : V (r + 1))) '' monotone_predicate_le a) (hypothesis_structure_nonzero_weights 𝒮) := fun i => by
    have choice_q_H_pi_bound := (primrec_fin_cons cmp o b l c.1 i).mono (o.mono T (k := 68) (by omega)) le_rfl
    refine auxiliary_structure_for_height_bound.one_2 ⟨choice_q_H_pi_bound, fun w m => (injective_fderiv (choice_q_H_pi_bound.analytic w m).differentiableAt).2 fun v z =>
      (injective_fderiv (c.1.analytic w m).differentiableAt).1 (c.2 w m) v fun j => z j.succ⟩ (fun P hP => ?_) (le_trans (by norm_num) (o.tower_one_lower_bound b 68))
    simp only [Fin.tail_cons, Fin.cons_zero]
    exact (H P hP).elim (fun z => .inl fun w m => by rw [z w m, Polynomial.eval_zero]) fun z => z.2 i
  refine auxiliary_structure_for_height_bound.finite_union_x (ι := Option (Fin k)) (T := fun i => i.elim ((fun p : V (a + 1) => (Fin.cons (p 0) (β (Fin.tail p)) : V (r + 1))) ''
      {p | Fin.tail p ∈ monotone_predicate_le a ∧ p 0 ∉ Set.range (h (Fin.tail p))}) fun i => (fun x => (Fin.cons (h x i) (β x) : V (r + 1))) '' monotone_predicate_le a)
    (fun i => by cases i; exacts [convolution_decomposition_under_partition, sec _]) (o.mono T (by omega)) ?_ ?_
  · rw [Fintype.card_option, Fintype.card_fin]
    exact (e_is_idempotent o (o.tower_one_lower_bound b 68) ((scaled_matrix o b l.2.1).trans (o.mono T (by omega))) le_rfl).trans_eq (iterate_compose F 1 68 T)
  · rintro p ⟨x, m, q⟩
    by_cases u : p 0 ∈ Set.range (h x)
    · obtain ⟨i, u⟩ := u
      exact ⟨some i, x, m, by simp only [u, q, Fin.cons_self_tail]⟩
    · exact ⟨none, Fin.cons (p 0) x, ⟨m, u⟩, by simp only [Fin.tail_cons, Fin.cons_zero, q, Fin.cons_self_tail]⟩

theorem diagonal_mono_eq_pow (n : ℕ) (w : V a) : mono (Matrix.diagonal fun _ => n) w = w ^ n := funext fun j =>
  (Finset.prod_eq_single j (fun i _ e => by rw [Matrix.diagonal_apply_ne' _ e, pow_zero]) (by simp)).trans (by simp)

theorem index_type_constructor (cmp : composition_compatibility) (ref : submodule_matrix_factorization) (ord : power_series_order_bound) (exists_root_at_places : one_implies_rho) (fb : pushout_property) (o : good_growth_bound ζ F) (b : growth_param_conditions T) {φ : V a → V r} (c : big_bruhat_decomposition_data ζ T 1000 φ)
    (A_factorial_bound : T₀.factorial ≤ T) (cl : ∀ P ∈ 𝒮, ∀ p, (box_sum_over_finite_set P p).natDegree ≠ 0 → pderiv none P ∈ 𝒮) (zp : ∀ 𝒬 ⊆ 𝒮, is_algebraic_relation ζ T₀ (∏ P ∈ 𝒬, P))
    (ring_hom_agreement_on_vanishing_elements : ∀ Q, is_algebraic_relation ζ T₀ Q → ∀ x ∈ subspace_data_structure 1000 a, ∀ x' ∈ subspace_data_structure 1000 a, (box_sum_over_finite_set Q (φ x)).degree = (box_sum_over_finite_set Q (φ x')).degree ∧
      (box_sum_over_finite_set Q (φ x)).roots.toFinset.card = (box_sum_over_finite_set Q (φ x')).roots.toFinset.card) :
    auxiliary_structure_for_height_bound ζ (F^[83] T) {p : V (r + 1) | Fin.tail p ∈ φ '' monotone_predicate_le a} (hypothesis_structure_nonzero_weights 𝒮) := by
  have integer_matrix_one : ∀ P ∈ 𝒮, is_algebraic_relation ζ T₀ P := fun P m => by simpa using zp {P} (by simpa using m)
  have i_two_ge_one : (1 : V a) ∈ monotone_predicate_le a := fun j => by simp
  have m1 : (1 : V a) ∈ subspace_data_structure 1000 a := subset_analytic_diophantine_approximation (by norm_num) i_two_ge_one
  have spec_condition_a : T₀ ≤ T := (Nat.self_le_factorial _).trans A_factorial_bound
  have majorant_bound_xkt : (65536 : ℝ) ≤ T := by exact_mod_cast b
  obtain ⟨𝒬, valuation_matrix⟩ : ∃ 𝒬 : Finset _, 𝒬 = 𝒮.filter fun P => box_sum_over_finite_set P (φ 1) ≠ 0 := ⟨_, rfl⟩
  have sub : 𝒬 ⊆ 𝒮 := valuation_matrix ▸ Finset.filter_subset _ _
  have nz : ∀ P ∈ 𝒮, ∀ x ∈ subspace_data_structure 1000 a, P ∈ 𝒬 ↔ box_sum_over_finite_set P (φ x) ≠ 0 := fun P m x max_bound_bounded_arithmetic_instances_3_2 => by
    rw [valuation_matrix, Finset.mem_filter, and_iff_right m, Ne, Ne, ← Polynomial.degree_eq_bot, ← Polynomial.degree_eq_bot, (ring_hom_agreement_on_vanishing_elements P (integer_matrix_one P m) 1 m1 x max_bound_bounded_arithmetic_instances_3_2).1]
  have partial_sum_mul_element : ∀ p, box_sum_over_finite_set (∏ P ∈ 𝒬, P) p = ∏ P ∈ 𝒬, box_sum_over_finite_set P p := fun p => map_prod (aeval _) _ _
  have int_matrix_to_rat_matrix_bilinear_form_shift_operator := zp 𝒬 sub
  generalize ∏ P ∈ 𝒬, P = Q at partial_sum_mul_element int_matrix_to_rat_matrix_bilinear_form_shift_operator
  have Q_nonneg_diagonal : box_sum_over_finite_set Q (φ 1) ≠ 0 := by rw [partial_sum_mul_element]; exact Finset.prod_ne_zero_iff.2 fun P m => (nz P (sub m) 1 m1).1 m
  have formal_derivative_coeffwise : (box_sum_over_finite_set Q (φ 1)).natDegree ≤ T₀ := (univariate_natDegree_bound _ _).trans int_matrix_to_rat_matrix_bilinear_form_shift_operator.degree_2
  have khatri_rao_transpose : (box_sum_over_finite_set Q (φ 1)).roots.toFinset.card ≤ T := ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _)).trans (formal_derivative_coeffwise.trans spec_condition_a)
  have directional_log_derivative := Polynomial.degree_eq_natDegree Q_nonneg_diagonal
  generalize (box_sum_over_finite_set Q (φ 1)).natDegree = d at formal_derivative_coeffwise directional_log_derivative
  have z_j_not_in_T : d.factorial ≤ T := (Nat.factorial_le formal_derivative_coeffwise).trans A_factorial_bound
  have r1 : (1 : ℝ) < 1 + 1 / T := lt_add_of_pos_right _ (by positivity)
  have fin_n_vector : (1 + 1 / T : ℝ) ^ d.factorial ≤ 1000 := by
    refine (pow_le_pow_right₀ r1.le z_j_not_in_T).trans ((pow_le_pow_left₀ (by positivity) ((add_comm _ _).trans_le (Real.add_one_le_exp (1 / T))) T).trans ?_)
    rw [← Real.exp_nat_mul, mul_one_div_cancel (by positivity)]
    exact Real.exp_one_lt_d9.le.trans (by norm_num)
  obtain ⟨h, analytic, hh⟩ := exists_root_at_places a d _ (1 + 1 / T) (fun x => box_sum_over_finite_set Q (φ x)) (by positivity)
    (fun i x m => by
      simp only [univariate_coefficient_formula]
      exact analyticAt_eval_mvPolynomial (analyticAt_pi_iff.1 (c.1.analytic x (monotone_in_radius_analytic_diophantine_approximation fin_n_vector m))) _)
    fun x m => ⟨(ring_hom_agreement_on_vanishing_elements Q int_matrix_to_rat_matrix_bilinear_form_shift_operator x (monotone_in_radius_analytic_diophantine_approximation fin_n_vector m) 1 m1).1.trans directional_log_derivative, (ring_hom_agreement_on_vanishing_elements Q int_matrix_to_rat_matrix_bilinear_form_shift_operator x (monotone_in_radius_analytic_diophantine_approximation fin_n_vector m) 1 m1).2⟩
  have h_homogeneous_dynamics := (ord _ ζ F T o b a c.1.1).1 (Matrix.diagonal fun _ => d.factorial) (1 + 1 / T)
    (fun i j => by rw [Matrix.diagonal_apply]; split_ifs; exacts [z_j_not_in_T, T.zero_le])
    (by rw [Matrix.diagonal_map Nat.cast_zero, Matrix.det_diagonal]; exact Finset.prod_ne_zero_iff.2 fun _ _ => Nat.cast_ne_zero.2 d.factorial_ne_zero)
  rw [funext (diagonal_mono_eq_pow d.factorial)] at h_homogeneous_dynamics
  have h_mu_exists_3 : Set.MapsTo (fun w : V a => w ^ d.factorial) (subspace_data_structure (1 + 1 / T) a) (subspace_data_structure 1000 a) := fun w m j => ⟨pow_ne_zero _ (m j).1,
    ((norm_pow _ _).trans_lt (pow_lt_pow_left₀ (m j).2 (norm_nonneg _) d.factorial_ne_zero)).trans_le fin_n_vector⟩
  have bound_iterated := o.tower_one_lower_bound b 1
  have le_two_pow_T := o.tower_one_lower_bound bound_iterated 4
  have implies_nine_le := o.tower_one_lower_bound le_two_pow_T 4
  have linear_bound_coefficient := c.comp h_homogeneous_dynamics h_mu_exists_3 ((cmp _ ζ F _ o bound_iterated _ _ _ _ (c.1.mono (o.le 1 T) le_rfl)).2.2.1 _ _ _ h_homogeneous_dynamics.1 h_mu_exists_3)
  have t_is_divisible_by_p : ∀ P ∈ 𝒬, ∀ w ∈ subspace_data_structure (1 + 1 / T) a, ∀ Y, (box_sum_over_finite_set P (φ (w ^ d.factorial))).eval Y = 0 → Y ∈ Set.range (h w) := fun P m w complement_wrt_subalgebra_sup Y z =>
    ((hh w complement_wrt_subalgebra_sup).2 Y).1 (by rw [partial_sum_mul_element, Polynomial.eval_prod]; exact Finset.prod_eq_zero m z)
  have co : ∀ P ∈ 𝒬, ∀ i, (∀ w ∈ subspace_data_structure (1 + 1 / T) a, (box_sum_over_finite_set P (φ (w ^ d.factorial))).eval (h w i) = 0) ∨
      ∀ w ∈ subspace_data_structure (1 + 1 / T) a, (box_sum_over_finite_set P (φ (w ^ d.factorial))).eval (h w i) ≠ 0 := fun P m => by
    have e : ∀ w ∈ subspace_data_structure (1 + 1 / T) a, (Finset.univ.filter fun i => (box_sum_over_finite_set P (φ (w ^ d.factorial))).eval (h w i) = 0).card =
        (box_sum_over_finite_set P (φ (w ^ d.factorial))).roots.toFinset.card := fun w complement_wrt_subalgebra_sup => by
      rw [← Finset.card_image_of_injective _ (hh w complement_wrt_subalgebra_sup).1]
      congr 1
      ext Y
      rw [Multiset.mem_toFinset, Polynomial.mem_roots ((nz P (sub m) _ (h_mu_exists_3 complement_wrt_subalgebra_sup)).1 m), Finset.mem_image]
      exact ⟨fun ⟨i, p, q⟩ => q ▸ (Finset.mem_filter.1 p).2, fun z => (t_is_divisible_by_p P m w complement_wrt_subalgebra_sup Y z).imp fun i q =>
        ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [q]; exact z⟩, q⟩⟩
    refine preconnected_zero_locus_dichotomy is_preconnected (g := fun i w => (box_sum_over_finite_set P (φ (w ^ d.factorial))).eval (h w i)) (fun i w complement_wrt_subalgebra_sup => ?_) fun w complement_wrt_subalgebra_sup w' h_remainder_12 =>
      (e w complement_wrt_subalgebra_sup).trans ((ring_hom_agreement_on_vanishing_elements P (integer_matrix_one P (sub m)) _ (h_mu_exists_3 complement_wrt_subalgebra_sup) _ (h_mu_exists_3 h_remainder_12)).2.trans (e w' h_remainder_12).symm)
    simp only [univariate_eval_formula]
    refine (analyticAt_eval_mvPolynomial (fun j => ?_) P).continuousAt.continuousWithinAt
    cases j
    exacts [analyticAt_pi_iff.1 (analytic w complement_wrt_subalgebra_sup) i, analyticAt_pi_iff.1 (linear_bound_coefficient.1.analytic w complement_wrt_subalgebra_sup) _]
  have submatrix_2 : ∀ i, ∃ P ∈ 𝒮, ∀ w ∈ subspace_data_structure (1 + 1 / T) a, (box_sum_over_finite_set P (φ (w ^ d.factorial))).eval (h w i) = 0 ∧
      (box_sum_over_finite_set P (φ (w ^ d.factorial))).derivative.eval (h w i) ≠ 0 := fun i => by
    have m0 : (1 : V a) ∈ subspace_data_structure (1 + 1 / T) a := subset_analytic_diophantine_approximation r1 i_two_ge_one
    have z := ((hh 1 m0).2 _).2 ⟨i, rfl⟩
    rw [partial_sum_mul_element, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at z
    obtain ⟨P, m, basis_product⟩ := (𝒬.filter fun P => (box_sum_over_finite_set P (φ (1 ^ d.factorial))).eval (h 1 i) = 0).exists_min_image
      (fun P => (box_sum_over_finite_set P (φ (1 ^ d.factorial))).natDegree) (z.imp fun _ => Finset.mem_filter.2)
    obtain ⟨m, z⟩ := Finset.mem_filter.1 m
    have d0 := (Polynomial.natDegree_pos_iff_degree_pos.2 (Polynomial.degree_pos_of_root ((nz P (sub m) _ (h_mu_exists_3 m0)).1 m) z)).ne'
    have m' := (nz _ (cl P (sub m) _ d0) _ (h_mu_exists_3 m0)).2 fun e => d0 (Polynomial.natDegree_eq_zero_of_derivative_eq_zero ((univariate_derivative_formula _ _).trans e))
    refine ⟨P, sub m, fun w complement_wrt_subalgebra_sup => ⟨(co P m i).resolve_right (fun q => q 1 m0 z) w complement_wrt_subalgebra_sup, ?_⟩⟩
    rw [univariate_derivative_formula]
    refine (co _ m' i).resolve_left (fun q => ?_) w complement_wrt_subalgebra_sup
    have := basis_product _ (Finset.mem_filter.2 ⟨m', q 1 m0⟩)
    rw [← univariate_derivative_formula] at this
    exact this.not_gt (Polynomial.natDegree_derivative_lt d0)
  choose P action_end hP using submatrix_2
  have h_snd_bound : T ≤ F^[4] (F^[1] T) := (o.le 1 T).trans (o.le 4 _)
  have galois_gl_finite_fiber_3 := (cmp _ ζ F _ o le_two_pow_T _ _ _ _ linear_bound_coefficient.1).2.2.2.2 _ (khatri_rao_transpose.trans h_snd_bound) h P analytic fun i => ⟨(integer_matrix_one _ (action_end i)).mono (spec_condition_a.trans h_snd_bound), hP i⟩
  obtain ⟨N, hN, a', ψ, hψ, block_to_move_alt⟩ := ref _ ζ F T o b a c.1.1
  have e : F^[69] (F^[4] (F^[4] (F^[4] (F^[1] T)))) = F^[82] T := by rw [iterate_compose, iterate_compose, iterate_compose, iterate_compose]
  refine auxiliary_structure_for_height_bound.finite_union_x (R := F^[82] T) (T := fun i => {p | Fin.tail p ∈ ((φ ∘ fun w => w ^ d.factorial) ∘ ψ i) '' monotone_predicate_le (a' i)}) (fun i => ?_)
    (o.mono T (by omega)) ?_ ?_
  · obtain ⟨n_complement, h_nat_degree_eq, -⟩ := hψ i
    have h_indep_pair_22 := n_complement.1.mono ((o.le 4 _).trans (o.le 4 _)) le_rfl
    rw [← e]
    refine injective_family_degree_bound cmp fb o (o.tower_one_lower_bound implies_nine_le 4) (linear_bound_coefficient.comp n_complement h_nat_degree_eq ((cmp _ ζ F _ o implies_nine_le _ _ _ _ (linear_bound_coefficient.1.mono (o.le 4 _) le_rfl)).2.2.1 _ _ _ h_indep_pair_22 h_nat_degree_eq))
      ((cmp _ ζ F _ o implies_nine_le _ _ _ _ galois_gl_finite_fiber_3).2.2.1 _ _ _ h_indep_pair_22 h_nat_degree_eq) (fun x m => (hh _ (h_nat_degree_eq m)).1) fun P m => ?_
    by_cases q : P ∈ 𝒬
    · exact .inr ⟨fun x max_bound_bounded_arithmetic_instances_3_2 => t_is_divisible_by_p P q _ (h_nat_degree_eq max_bound_bounded_arithmetic_instances_3_2), fun j => (co P q j).imp (fun z x max_bound_bounded_arithmetic_instances_3_2 => z _ (h_nat_degree_eq max_bound_bounded_arithmetic_instances_3_2)) fun z x max_bound_bounded_arithmetic_instances_3_2 => z _ (h_nat_degree_eq max_bound_bounded_arithmetic_instances_3_2)⟩
    · exact .inl fun x max_bound_bounded_arithmetic_instances_3_2 => not_not.1 fun z => q ((nz P m _ (h_mu_exists_3 (h_nat_degree_eq max_bound_bounded_arithmetic_instances_3_2))).2 z)
  · rw [Fintype.card_fin]
    exact (e_is_idempotent o (o.tower_one_lower_bound b 82) (hN.trans (o.mono T (by omega))) le_rfl).trans_eq (iterate_compose F 1 82 T)
  · rintro p ⟨x, m, q⟩
    choose w hw using fun j => IsAlgClosed.exists_pow_nat_eq (x j) d.factorial_pos
    obtain ⟨i, v, mv, e⟩ := block_to_move_alt w fun j => ⟨fun z => (m j).1 (by rw [← hw, z, zero_pow d.factorial_ne_zero]),
      (pow_le_one_iff_of_nonneg (norm_nonneg _) d.factorial_ne_zero).1 (by rw [← norm_pow, hw]; exact (m j).2)⟩
    exact ⟨i, v, mv, (congrArg φ (funext fun j => (congrArg (fun u : V a => u j ^ d.factorial) e).trans (hw j))).trans q⟩

theorem height_bind_le (o : good_growth_bound ζ F) (b : growth_param_conditions T) (l : r ≤ T) : ∃ 𝒮 : Finset (MvPolynomial (Option (Fin r)) ℂ),
    (∀ Q, is_algebraic_relation ζ T Q → rename (finSuccEquiv r) Q ∈ 𝒮) ∧ (∀ P ∈ 𝒮, ∀ p, (box_sum_over_finite_set P p).natDegree ≠ 0 → pderiv none P ∈ 𝒮) ∧
      ∀ 𝒬 ⊆ 𝒮, is_algebraic_relation ζ (F^[3] T) (∏ P ∈ 𝒬, P) := by
  have bound_iterated := o.tower_one_lower_bound b 1
  have u := o.le 1 T
  have r1 := scaled_matrix o b l
  have hL : ∀ j ≤ T, tower_exp_and_integral_bounds.nat_poly_bound_growth_bound_predicates^[3] (F^[1] T) * T ^ j ≤ A 2 (F^[1] T) := fun j h => gl_scaling_invariance.filter_mul_step bound_iterated (tower_exp_and_integral_bounds.iterated_map_bound_bounded_k bound_iterated) (gl_scaling_invariance.nat_poly_bound_growth_bound_predicates bound_iterated (j := 0) u (h.trans u))
  obtain ⟨S, cS, hS⟩ := finite_complex_polynomials_bounded_height (ζ := ζ) (κ := Option (Fin r)) (gl_scaling_invariance.tower_one_lower_bound bound_iterated (j := 2)) le_rfl
    (by rw [Fintype.card_option, Fintype.card_fin]; exact gl_scaling_invariance.ad bound_iterated (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer (o.infl_s_le_iterate 0 T)) (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer r1))
  rw [gl_scaling_invariance.A_composition_law_bounded_growth_height_transcendence] at cS
  have mk : ∀ P, (∃ j ≤ T, representable_by_polynomial ζ T (tower_exp_and_integral_bounds.nat_poly_bound_growth_bound_predicates^[3] (F^[1] T) * T ^ j) P ∧ ∀ p, (box_sum_over_finite_set P p).natDegree + j ≤ T) → P ∈ S.filter fun P =>
      ∃ j ≤ T, representable_by_polynomial ζ T (tower_exp_and_integral_bounds.nat_poly_bound_growth_bound_predicates^[3] (F^[1] T) * T ^ j) P ∧ ∀ p, (box_sum_over_finite_set P p).natDegree + j ≤ T := fun P ⟨j, h, z⟩ =>
    Finset.mem_filter.2 ⟨(hS P).2 (z.1.over_implies (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer u) (hL j h)), j, h, z⟩
  refine ⟨_, fun Q h => mk _ ?_, fun P m p d => mk _ ?_, fun 𝒬 sub => ?_⟩
  · have z := (h.implies_iterate3 o (k := 0) u (by rw [Fintype.card_fin]; exact r1)).rename (finSuccEquiv r)
    exact ⟨0, T.zero_le, by rw [pow_zero, mul_one]; exact z, fun p => (univariate_natDegree_bound _ p).trans z.degree_2⟩
  · obtain ⟨j, -, z, q⟩ := (Finset.mem_filter.1 m).2
    have := q p
    refine ⟨j + 1, by omega, by rw [pow_succ, ← mul_assoc]; exact z.over_partial_derivative none, fun p' => ?_⟩
    have := q p'
    have := Polynomial.natDegree_derivative_le (box_sum_over_finite_set P p')
    rw [← univariate_derivative_formula]
    omega
  · have z := representable_by_polynomial.height_prod_le (ζ := ζ) (d := fun _ => T) (L := fun _ => A 2 (F^[1] T)) (p := fun P => P) 𝒬 fun P m =>
      (Finset.mem_filter.1 (sub m)).2.elim fun j h => h.2.1.mono le_rfl (hL j h.1)
    have n := (Finset.card_le_card (sub.trans (Finset.filter_subset _ _))).trans cS
    have e : F^[1] (F^[1] T) ≤ F^[3] T := (iterate_compose F 1 1 T).trans_le (o.mono T (by omega))
    rw [Finset.sum_const, Finset.prod_const, smul_eq_mul] at z
    exact z.over_implies ((bound_A_by_F o (gl_scaling_invariance.filter_mul_step bound_iterated n (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer u))).trans e) ((bound_A_by_F o (gl_scaling_invariance.nat_poly_bound_growth_bound_predicates bound_iterated (gl_scaling_invariance.up le_rfl) n)).trans e)

theorem approximate_function (cmp : composition_compatibility) (ref : submodule_matrix_factorization) (ord : power_series_order_bound) (existence_of_commuting_projection : polynomial_root_invariance) (exists_root_at_places : one_implies_rho) (fb : pushout_property) : one_step_reduction := fun s ζ F R R₁ r o b l u matrix_map_subtype => by
  obtain ⟨𝒮, h1, h2, h3⟩ := height_bind_le o b l
  have card_le_two_pow_T := o.tower_one_lower_bound b 3
  have bound_iterated : growth_param_conditions R₁ := le_trans (o.tower_one_lower_bound b 5) u
  have A_factorial_bound : (F^[3] R).factorial ≤ R₁ := ((bound_A_by_F o (gl_scaling_invariance.A_factorial_bound card_le_two_pow_T (j := 0) le_rfl)).trans_eq (iterate_compose F 1 3 R)).trans ((o.mono R (by omega)).trans u)
  refine matrix_map_subtype.bind_2 (R₁ := F^[83] R₁) Fin.tail (Set.mapsTo_univ _ _) (fun a φ c q => ?_) (o.mono R₁ (by omega))
    (((e_is_idempotent o (o.tower_one_lower_bound bound_iterated 83) (o.le 83 R₁) le_rfl).trans_eq (iterate_compose F 1 83 R₁)).trans (o.mono R₁ (by omega)))
  refine (index_type_constructor cmp ref ord exists_root_at_places fb o bound_iterated c A_factorial_bound h2 h3 fun Q z x m x' m' => existence_of_commuting_projection _ ζ F _ o card_le_two_pow_T r (l.trans (o.le 3 R)) Q z _ _ fun P shifted_embedding_plus => ?_).mono
    le_rfl (fun p m => m.2) fun a' ψ _ g Q z => ?_
  · rw [iterate_compose] at shifted_embedding_plus
    exact (q P shifted_embedding_plus).elim (fun h => iff_of_true (h x m) (h x' m')) fun h => iff_of_false (h x m) (h x' m')
  · have e : ∀ p : V (r + 1), (box_sum_over_finite_set (rename (finSuccEquiv r) Q) (Fin.tail p)).eval (p 0) = eval p Q := fun p => by
      rw [univariate_eval_formula, eval_rename]
      congr 2
      funext i
      induction i using Fin.cases <;> simp [Fin.tail]
    simpa only [e] using g _ (h1 Q z)

theorem div_nat_map (st : one_step_reduction) : uniform_iteration_covering := fun s ζ F R r o b l => by
  induction r generalizing R with
  | zero =>
    refine (auxiliary_structure_for_height_bound.one_2 (φ := id) (Q := integrality_expansion ζ R) ⟨⟨l, l, 0, l, id, ⟨analyticOnNhd_id, fun i => i.elim0⟩, fun i => i.elim0, fun i => i.elim0⟩,
      fun _ _ => Function.injective_of_subsingleton _⟩ (fun Q _ => ?_) (le_trans (by norm_num) b)).mono le_rfl fun p _ => ⟨p, fun i => i.elim0, rfl⟩
    exact (em (eval 0 Q = 0)).imp (fun h x _ => Subsingleton.elim 0 x ▸ h) fun h x _ => Subsingleton.elim 0 x ▸ h
  | succ r ih =>
    have l' : r ≤ R := by omega
    have := st s ζ F R _ r o b l' (o.le _ _) (ih _ (o.tower_one_lower_bound b 5) (l'.trans (o.le 5 R)))
    rwa [iterate_compose, iterate_compose, show 110 + 115 * r + 5 = 115 * (r + 1) by omega] at this
end fast_growing_bounds_algebraic.analytic_diophantine_approximation.diophantine_coboundary_action
