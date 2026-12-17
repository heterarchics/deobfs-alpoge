import Proofs.lattice_approximation_construction_2

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.lattice_approximation_construction
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.weighted_triple_approximation normed_smul_metric_space

namespace coefficient_perturbation_distance_bound

theorem dist_finset_sum_bound {X σ : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] (s : Finset σ) (x y : σ → X) :
    dist (span_of_finset_pairwise s x) (span_of_finset_pairwise s y) ≤ ∑ a ∈ s, dist (x a) (y a) := by
  rw [span_of_finset_pairwise, span_of_finset_pairwise, ← Finset.sum_map_toList]
  induction s.toList with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (shift_preserves_distance_orthogonal_shift_algebra _ _ _ _).trans (add_le_add le_rfl ih)

theorem column_preserves_property_evaluation_distance_and_column_properties {k N : ℕ} [NeZero N] {E : saturation_set → Fin k → ZMod N} (hE : proper_analytic_action_data E) (a : Fin k) :
    proper_analytic_action_data fun ω => E ω a :=
  hE.comp (surjective_add_hom_is_measurable (Pi.evalAddMonoidHom (fun _ => ZMod N) a)
    fun y => ⟨Pi.single a y, by simp⟩)

theorem column_combination_preserves_property {n N : ℕ} [NeZero N] {E : saturation_set → Fin (n + 1) → ZMod N} (hE : proper_analytic_action_data E) (i : Fin n) (v : ℤ) :
    proper_analytic_action_data (equiv_torus_element E i v) := by
  let φ : (Fin (n + 1) → ZMod N) →+ (Fin n → ZMod N) :=
    AddMonoidHom.mk' (fun e a => if a = i then e a.castSucc + v * e i.succ else e a.castSucc) fun e e' => by
      funext a
      by_cases h : a = i
      · simp [h]
        ring
      · simp [h]
  have ne : i.succ ≠ i.castSucc := (Fin.castSucc_lt_succ (i := i)).ne'
  have surj : Function.Surjective φ := fun y => by
    let y' : Fin (n + 1) → ZMod N := Fin.snoc (α := fun _ => ZMod N) y 0
    refine ⟨fun b => y' b - if b = i.castSucc then v * y' i.succ else 0, funext fun a => ?_⟩
    by_cases ha : a = i
    · subst ha
      simp [φ, y', ne, Fin.snoc_castSucc]
    · simp [φ, y', ha, Fin.snoc_castSucc]
  exact hE.comp (surjective_add_hom_is_measurable φ surj)

theorem p_inv_lt_one {n : ℕ} {q : ℕ → ℕ} {J : ℝ} (left_kernel_of_one_minus_eps : 1 < J) (hq : ∀ i < n, (q (i + 1) : ℝ) * J ^ 45 ≤ q i)
    (norm_inv_two_rat_le_one : ∀ i, 2 ≤ q i) {a b : ℕ} (hab : a < b) (hb : b ≤ n) : q b < q a := by
  induction b with
  | zero => omega
  | succ b ih =>
    have step : q (b + 1) < q b := by
      have h1 := hq b (by omega)
      have h2 : (1 : ℝ) < J ^ 45 := one_lt_pow₀ left_kernel_of_one_minus_eps (by norm_num)
      have h3 : (2 : ℝ) ≤ q (b + 1) := by exact_mod_cast norm_inv_two_rat_le_one (b + 1)
      exact_mod_cast (by nlinarith : (q (b + 1) : ℝ) < q b)
    rcases Nat.lt_succ_iff_lt_or_eq.1 hab with h | rfl
    · exact step.trans (ih h (by omega))
    · exact step

theorem distinct_names_from_decreasing_sequence {n : ℕ} {q : ℕ → ℕ} [∀ i, NeZero (q i)] (c : chain_of_boxes n q) {J : ℝ} (left_kernel_of_one_minus_eps : 1 < J)
    (hq : ∀ i < n, (q (i + 1) : ℝ) * J ^ 45 ≤ q i) (norm_inv_two_rat_le_one : ∀ i, 2 ≤ q i) {a b : ℕ} (hab : a ≠ b) (ha : a ≤ n)
    (hb : b ≤ n) : c.name a ≠ c.name b := by
  intro h
  have e : q a - 2 = q b - 2 := congrArg Prod.fst h
  have := norm_inv_two_rat_le_one a
  have := norm_inv_two_rat_le_one b
  rcases Nat.lt_or_gt_of_ne hab with h' | h'
  · have := p_inv_lt_one left_kernel_of_one_minus_eps hq norm_inv_two_rat_le_one h' hb
    omega
  · have := p_inv_lt_one left_kernel_of_one_minus_eps hq norm_inv_two_rat_le_one h' ha
    omega

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense]

theorem scalar_commutes_with_evaluation {n : ℕ} {l : ℝ≥0} {η : ℝ} {D : dense_data_structure W} (L : iterative_sequence_structure D η l) (h : probabilistic_independence_bounds.valid_params_probabilistic_independence_bounds p η l)
    {F : saturation_set → Fin n → ZMod (p ^ n)} (hF : proper_analytic_action_data F) (g : equiv_relabeling_as_monodromy_matrix) : g • g_interpolation_def L n F = g_interpolation_def L n (loc_action g F) := by
  rw [g_interpolation_def, g_interpolation_def, smul_finite_sum]
  refine congrArg _ (funext fun a => ?_)
  rw [smul_comm, ((L.good (n - a)).G_up_properties h (Nat.sub_le n a)).1.eqv g _ (column_preserves_property_evaluation_distance_and_column_properties hF a)]
  rfl

theorem evaluation_distance_bound_evaluation_distance_and_column_properties {n : ℕ} {l θ R : ℝ≥0} {t J η : ℝ} {D : dense_data_structure W} (L : iterative_sequence_structure D η l)
    (h : probabilistic_independence_bounds.valid_params_probabilistic_independence_bounds p η l) (hN : good_parameters_structure_diophantine_approximation_parameters p n l θ R t J) {j : ℕ} (hj : j ≤ n) {A C : saturation_set → ZMod (p ^ n)}
    (hA : proper_analytic_action_data A) (hC : proper_analytic_action_data C) (hτ : probability_x (fun ω => A ω ≠ C ω) ≤ 2 * J⁻¹ ^ 3) :
    dist (epsilon_bound_lo η l • (L.G j).up n A) (epsilon_bound_lo η l • (L.G j).up n C) ≤ 1 / 2 := by
  have r := (L.good j).G_up_properties h hj
  have left_kernel_of_one_minus_eps : 16 ≤ J := by nlinarith [hN.matrix_eq_entrywise.2.1, hN.matrix_eq_entrywise.2.2]
  have hi : J⁻¹ ≤ 1 / 16 := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) left_kernel_of_one_minus_eps
  have kernel_preservation_bounded_height_polynomials_and_eigenform_existence : 0 ≤ J⁻¹ := inv_nonneg.2 (by linarith)
  have g_nonzero_tau : 0 ≤ 2 * J⁻¹ ^ 3 := by positivity
  have hτ2 : 2 * J⁻¹ ^ 3 ≤ 1 / 2 := by
    have := pow_le_pow_left₀ kernel_preservation_bounded_height_polynomials_and_eigenform_existence hi 3
    norm_num at this ⊢
    linarith
  have m := equiv_distance_entropy_bound (equivariant_smul_preserves_equivariance r.1.eqv (epsilon_bound_lo η l)) (iff_not_succ.1 (r.2.2.1.smul (epsilon_bound_lo η l))) hA hC hτ hτ2
  have hcard : Real.log (Fintype.card (ZMod (p ^ n))) ≤ J := by
    rw [ZMod.card, Nat.cast_pow, Real.log_pow]
    exact hN.matrix_eq_entrywise.1.trans hN.matrix_eq_entrywise.2.2
  have hlo : (epsilon_bound_lo η l : ℝ) ≤ l := by
    rw [epsilon_bound_lo, Real.coe_toNNReal']
    refine max_le ?_ l.2
    unfold lo
    nlinarith [h.eta_pos, l.2]
  have hsq : √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * Real.log (Fintype.card (ZMod (p ^ n)))) ≤
      √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J) :=
    Real.sqrt_le_sqrt (by gcongr)
  have f := hN.mutual_info_fano_fintype
  have s0 := Real.sqrt_nonneg (Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J)
  have s1 := Real.sqrt_nonneg
    (Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * Real.log (Fintype.card (ZMod (p ^ n))))
  have p_adic_prime_nonzero : (0 : ℝ) ≤ epsilon_bound_lo η l := NNReal.coe_nonneg _
  nlinarith [mul_le_mul hlo hsq s1 l.2]

end coefficient_perturbation_distance_bound

theorem main_theorem_10 : coefficient_perturbation_distance_bound := by
  intro p _ _ W _ n l θ R t J η δ D L q _ c I u i v E hN hP hq norm_inv_two_rat_le_one hI hu hA boolean_component_weight hE aux_hypothesis
  have left_kernel_of_one_minus_eps : 16 ≤ J := by nlinarith [hN.matrix_eq_entrywise.2.1, hN.matrix_eq_entrywise.2.2]
  have hJ1 : (1 : ℝ) < J := by linarith
  have hi1 : (i : ℕ) + 1 ≤ n := i.2
  have h_le_bound := (c.two_element_finset i).1
  have h_extra_bound := (c.two_element_finset i).2
  set g := (c.box i).g v with hg
  have h_aeval_eq_13 : Renaming g.1 I := by
    refine ((c.box i).project_all v).mono ?_
    rw [h_le_bound, h_extra_bound]
    exact Finset.insert_subset_iff.2 ⟨hI i i.2.le, Finset.singleton_subset_iff.2 (hI (i + 1) hi1)⟩
  have hfix : ∀ a : Fin n, a ≠ i → loc_action g (c.X a) = c.X a := by
    intro a ha
    by_cases ha' : (a : ℕ) = i + 1
    · have := (c.box i).shifted_power_bound v
      rw [h_extra_bound] at this
      rcases a with ⟨a, main_implication_one_holds_number_theoretic_transfer⟩
      simp only at ha'
      subst ha'
      exact this
    · refine Renaming.renaming_fixes_independent_probabilistic_independence_bounds ((c.box i).project_all v) ?_ (depends_on_singleton_modular_update_probability_3 _ _)
      rw [h_le_bound, h_extra_bound, Finset.disjoint_singleton_right]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨coefficient_perturbation_distance_bound.distinct_names_from_decreasing_sequence c hJ1 hq norm_inv_two_rat_le_one (fun e => ha (Fin.ext e)) a.2.le i.2.le,
        coefficient_perturbation_distance_bound.distinct_names_from_decreasing_sequence c hJ1 hq norm_inv_two_rat_le_one ha' a.2.le hi1⟩
  have h_g_le_x : loc_action g (c.X i) = coprimality_of_Z_up (c.X i) fun ω => (v : ℤ) * inv_apply_2 (c.X (i + 1)) ω := by
    have := (c.box i).variable_inl v
    rw [h_le_bound, h_extra_bound] at this
    exact this
  have h_measurable_coords : ∀ a : ℕ, a ≤ n → measurable_wrt (c.X a) (coordinate_projection_probabilistic_independence_bounds I) := fun a ha =>
    kernel_distance_bounds.depends_on_implies_membership ((depends_on_singleton_modular_update_probability_3 _ _).mono
      (Finset.coe_subset.2 (Finset.singleton_subset_iff.2 (hI a ha))))
  have hXs : ∀ {k : ℕ} (f : Fin k → ℕ), (∀ a, f a ≤ n) →
      measurable_wrt (fun ω a => real_span_lie (p ^ n) (inv_apply_2 (c.X (f a))) ω) (coordinate_projection_probabilistic_independence_bounds I) := fun f hf ω ω' e =>
    funext fun a => by
      show ((inv_apply_2 (c.X (f a)) ω : ℤ) : ZMod (p ^ n)) = ((inv_apply_2 (c.X (f a)) ω' : ℤ) : ZMod (p ^ n))
      rw [inv_apply_2, inv_apply_2, h_measurable_coords _ (hf a) ω ω' e]
  have hB : proper_analytic_action_data (equiv_torus_element E i v) := coefficient_perturbation_distance_bound.column_combination_preserves_property hE i v
  have hBI : Indep (equiv_torus_element E i v) (coordinate_projection_probabilistic_independence_bounds I) :=
    sieve_projection_bounds.indep_of_measurable_right aux_hypothesis fun ω ω' e => by unfold equiv_torus_element; rw [e]
  have h_mem_t_2 : measurable_wrt (coordinate_projection_probabilistic_independence_bounds I) (loc_action g⁻¹ (coordinate_projection_probabilistic_independence_bounds I)) := by
    have d : measurable_wrt (loc_action g (coordinate_projection_probabilistic_independence_bounds I)) (coordinate_projection_probabilistic_independence_bounds I) :=
      kernel_distance_bounds.depends_on_implies_membership (independent_family_measure.depends_on_preserved_under_move h_aeval_eq_13 fun ω ω' e =>
        funext fun m => e m (Finset.mem_coe.2 m.2))
    simpa only [action_inverse_cancel_weighted_triple_approximation] using renaming_stabilizer_and_projections.equivalence_preserved_under_group_action d g⁻¹
  have hF : proper_analytic_action_data (loc_action g⁻¹ (equiv_torus_element E i v)) := hB.loc_action g⁻¹
  have hFI : Indep (loc_action g⁻¹ (equiv_torus_element E i v)) (coordinate_projection_probabilistic_independence_bounds I) := sieve_projection_bounds.indep_of_measurable_left (hBI.loc_action g⁻¹) h_mem_t_2
  set F' : saturation_set → Fin n → ZMod (p ^ n) := fun ω a => loc_action g⁻¹ (equiv_torus_element E i v) ω a + real_span_lie _ (inv_apply_2 (c.X a)) ω with def_f_prime
  have hF' : proper_analytic_action_data F' := (sieve_projection_bounds.shift hF hFI (hXs Fin.val fun a => a.2.le)).1
  have key := hA _ hF hFI
  rw [← _root_.dist_smul g, smul_add_distributive, smul_add_distributive, coefficient_perturbation_distance_bound.scalar_commutes_with_evaluation L hP hF' g, coefficient_perturbation_distance_bound.scalar_commutes_with_evaluation L hP hF g,
    stabilizer_double_action_identity] at key
  have hC : ∀ ω a, loc_action g F' ω a = equiv_torus_element E i v ω a + real_span_lie _ (inv_apply_2 (loc_action g (c.X a))) ω := fun ω a => by
    rw [← congrFun (congrFun (stabilizer_double_action_identity g (equiv_torus_element E i v)) ω) a]
    rfl
  have hAU : proper_analytic_action_data (equiv_torus_element (fun ω a => E ω a + real_span_lie _ (inv_apply_2 (c.X a)) ω) i v) :=
    coefficient_perturbation_distance_bound.column_combination_preserves_property (sieve_projection_bounds.shift hE aux_hypothesis (hXs Fin.val fun a => Nat.lt_succ_iff.1 a.2)).1 i v
  have hAC : ∀ a, a ≠ i → (fun ω => equiv_torus_element (fun ω a => E ω a + real_span_lie _ (inv_apply_2 (c.X a)) ω) i v ω a) =
      fun ω => loc_action g F' ω a := fun a ha => funext fun ω => by
    rw [hC, hfix a ha]
    simp [equiv_torus_element, ha]
  have kernel_nonzero : c.name i ≠ c.name (i + 1) := coefficient_perturbation_distance_bound.distinct_names_from_decreasing_sequence c hJ1 hq norm_inv_two_rat_le_one (by omega) i.2.le hi1
  have hind : Indep (c.X i) fun ω => (v : ℤ) * inv_apply_2 (c.X (i + 1)) ω :=
    sieve_projection_bounds.indep_of_measurable_left (modular_update_probability.eval_indep_distinct_vars kernel_nonzero) fun ω ω' e => by simp only [inv_apply_2, e]
  have h_discrepancy_bound := exceptional_set_degree_bound (modular_update_probability.eval_is_monic (norm_inv_two_rat_le_one i) _) hind (m := v * q (i + 1)) fun ω => by
    have hlt := ZMod.val_lt (c.X (i + 1) ω)
    simp only [inv_apply_2]
    push_cast
    rw [abs_of_nonneg (by positivity)]
    gcongr
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ ω, equiv_torus_element (fun ω a => E ω a + real_span_lie _ (inv_apply_2 (c.X a)) ω) i v ω i ≠ loc_action g F' ω i →
      inv_apply_2 (coprimality_of_Z_up (c.X i) fun ω => (v : ℤ) * inv_apply_2 (c.X (i + 1)) ω) ω ≠ inv_apply_2 (c.X i) ω + (v : ℤ) * inv_apply_2 (c.X (i + 1)) ω := by
    intro ω kernel_nonzero heq
    apply kernel_nonzero
    rw [hC, h_g_le_x]
    have e1 : inv_apply_2 (c.X (i.castSucc : ℕ)) ω = inv_apply_2 (c.X i) ω := rfl
    have e2 : inv_apply_2 (c.X (i.succ : ℕ)) ω = inv_apply_2 (c.X (i + 1)) ω := rfl
    simp only [equiv_torus_element, real_span_lie, heq]
    push_cast
    rw [e1, e2]
    ring
  have bound : ((v : ℝ) * q (i + 1)) / q i ≤ 2 * J⁻¹ ^ 3 := by
    have h_inv_ge_one : (0 : ℝ) < q i := by
      have := norm_inv_two_rat_le_one i
      exact_mod_cast (by omega : 0 < q i)
    have integral_valued_implies_bounded_denominator := hq i i.2
    have j_squared_eq_neg_one : 0 < J := by linarith
    have kernel_preservation_bounded_height_polynomials_and_eigenform_existence : 0 ≤ J⁻¹ := inv_nonneg.2 j_squared_eq_neg_one.le
    have inv_le_one_2 : J⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hJ1.le
    have h5 : J⁻¹ ^ 5 ≤ 2 * J⁻¹ ^ 3 := by
      have := pow_le_pow_of_le_one kernel_preservation_bounded_height_polynomials_and_eigenform_existence inv_le_one_2 (by norm_num : 3 ≤ 5)
      have := pow_nonneg kernel_preservation_bounded_height_polynomials_and_eigenform_existence 3
      linarith
    have e : J⁻¹ ^ 5 * ((q (i + 1) : ℝ) * J ^ 45) = q (i + 1) * J ^ 40 := by
      field_simp
    rw [div_le_iff₀ h_inv_ge_one]
    calc (v : ℝ) * q (i + 1) ≤ q (i + 1) * J ^ 40 := by
          rw [mul_comm]
          gcongr
      _ = J⁻¹ ^ 5 * ((q (i + 1) : ℝ) * J ^ 45) := e.symm
      _ ≤ J⁻¹ ^ 5 * q i := by gcongr
      _ ≤ 2 * J⁻¹ ^ 3 * q i := by gcongr
  have hτ := (sieve_projection_bounds.density_monotone_equidistribution_zeta_properties_3 homogeneous_form_eval_diophantine_approximation_main_2).trans (h_discrepancy_bound.trans bound)
  refine (dist_triangle _ (g_interpolation_def L n (loc_action g F') ⊞₂ g • u) _).trans ?_
  rw [add_comm δ]
  refine add_le_add ((add_right_lipschitz_sieve_projection_bounds _ _ _).trans ((coefficient_perturbation_distance_bound.dist_finset_sum_bound _ _ _).trans ?_)) key
  rw [Finset.sum_eq_single i (fun a _ ha => by rw [hAC a ha, dist_self]) (by simp)]
  exact coefficient_perturbation_distance_bound.evaluation_distance_bound_evaluation_distance_and_column_properties L hP hN (Nat.sub_le _ _) (coefficient_perturbation_distance_bound.column_preserves_property_evaluation_distance_and_column_properties hAU i)
    (coefficient_perturbation_distance_bound.column_preserves_property_evaluation_distance_and_column_properties (hF'.loc_action g) i) hτ

end bounded_height_framework.E.lattice_approximation_construction
