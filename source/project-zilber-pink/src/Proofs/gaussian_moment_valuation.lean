module

public import Proofs.bounded_orbit_measure_convexity

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory

open scoped NNReal BigOperators

noncomputable section

namespace entropy_decomposition_determinant.probabilistic_independence_bounds

open normed_smul_metric_space katet_metric_space finite_strict_complete_distance

variable {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} {ι : Type} [Fintype ι]

section Normal

variable {L : Type*} [valued_complete_lattice L] {x y : step_function_structure_entropy_decomposition_determinant L} {p q r : ℝ}

private abbrev γ₂ : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)

private theorem gaussian_second_moment_probabilistic_independence_bounds : ∫ t, t ^ 2 ∂(gaussianReal 0 1) = 1 := by
  simpa [variance_eq_integral measurable_id'.aemeasurable] using
    variance_fun_id_gaussianReal (μ := 0) (v := 1)

private theorem linear_combination_gaussian_moment (α β : ℝ) : ∫ z, (α * z.1 + β * z.2) ^ 2 ∂γ₂ = α ^ 2 + β ^ 2 := by
  have inv_gamma_mul_eq_one : Integrable (fun t : ℝ => t ^ 2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 2).integrable_sq
  have i_two_ge_one : Integrable (fun t : ℝ => t) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  have c : Integrable (fun _ : ℝ => (1 : ℝ)) (gaussianReal 0 1) := integrable_const 1
  have e : (fun z : ℝ × ℝ => (α * z.1 + β * z.2) ^ 2) = fun z =>
      α ^ 2 * (z.1 ^ 2 * 1) + (2 * α * β * (z.1 * z.2) + β ^ 2 * (1 * z.2 ^ 2)) := by
    funext z; ring
  have j : Integrable (fun z : ℝ × ℝ => 2 * α * β * (z.1 * z.2) + β ^ 2 * (1 * z.2 ^ 2)) γ₂ :=
    ((i_two_ge_one.mul_prod i_two_ge_one).const_mul _).add ((c.mul_prod inv_gamma_mul_eq_one).const_mul _)
  rw [e, integral_add ((inv_gamma_mul_eq_one.mul_prod c).const_mul _) j,
    integral_add ((i_two_ge_one.mul_prod i_two_ge_one).const_mul _) ((c.mul_prod inv_gamma_mul_eq_one).const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_prod_mul (fun t : ℝ => t ^ 2) (fun _ : ℝ => (1 : ℝ)),
    integral_prod_mul (fun t : ℝ => t) (fun t : ℝ => t),
    integral_prod_mul (fun _ : ℝ => (1 : ℝ)) (fun t : ℝ => t ^ 2), gaussian_second_moment_probabilistic_independence_bounds,
    integral_id_gaussianReal]
  simp

theorem step_inf_val_multiplicative (h : ∀ a b, val (x.step a ⊓ y.step b) = bivariate_gaussian_probability p q r a b)
    (h0 : fin_sum_inclusion x y = 0) (a b : ℝ) :
    val (x.step a ⊓ y.step b) = val (x.step a) * val (y.step b) := by
  set T : ℝ × ℝ → ℝ × ℝ := fun z => (p * z.1, q * z.1 + r * z.2)
  have : IsProbabilityMeasure (γ₂.map T) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  have hm : ∀ s, MeasurableSet s → (γ₂.map T).real s = γ₂.real (T ⁻¹' s) := fun s hs => by
    rw [Measure.real, Measure.real, Measure.map_apply (by fun_prop) hs]
  have hl : step_function_structure_entropy_decomposition_determinant.joint_step_measure x y = γ₂.map T := step_function_structure_entropy_decomposition_determinant.joint_measure_uniqueness x y fun a b => by
    rw [h, bivariate_gaussian_probability, hm _ (measurableSet_Ici.prod measurableSet_Ici)]; rfl
  have hpq : p * q = 0 := by
    have e1 : p_adic_norm_formula x ^ 2 = p ^ 2 := by
      rw [step_function_structure_entropy_decomposition_determinant.second_moment_as_integral, ← step_function_structure_entropy_decomposition_determinant.joint_measure_fst_marginal_eq x y, hl, Measure.map_map (by fun_prop) (by fun_prop),
        integral_map (by fun_prop) (by fun_prop)]
      simpa [T] using linear_combination_gaussian_moment p 0
    have e2 : p_adic_norm_formula y ^ 2 = q ^ 2 + r ^ 2 := by
      rw [step_function_structure_entropy_decomposition_determinant.second_moment_as_integral, ← step_function_structure_entropy_decomposition_determinant.product_measure_snd_eq_second x y, hl, Measure.map_map (by fun_prop) (by fun_prop),
        integral_map (by fun_prop) (by fun_prop)]
      exact linear_combination_gaussian_moment q r
    have g_inverse_lipschitz : dist x y ^ 2 = (p - q) ^ 2 + r ^ 2 := by
      rw [step_function_structure_entropy_decomposition_determinant.integral_distance_squared_formula, hl, integral_map (by fun_prop) (by fun_prop)]
      convert linear_combination_gaussian_moment (p - q) (-r) using 2
      · funext z; simp only [T]; ring
      · ring
    have := h0; rw [fin_sum_inclusion, e1, e2, g_inverse_lipschitz] at this; linarith
  rw [← step_function_structure_entropy_decomposition_determinant.joint_measure_marginal_fst x y a, ← step_function_structure_entropy_decomposition_determinant.joint_measure_marginal_snd x y b, ← step_function_structure_entropy_decomposition_determinant.joint_cdf_quadrant_formula, hl,
    hm _ (measurableSet_Ici.prod measurableSet_Ici),
    hm _ (measurableSet_Ici.prod MeasurableSet.univ),
    hm _ (MeasurableSet.univ.prod measurableSet_Ici)]
  rcases mul_eq_zero.1 hpq with rfl | rfl
  · by_cases ha : a ≤ 0 <;> simp [T, Set.preimage, ha]
  · have e : ∀ (s t : Set ℝ),
        T ⁻¹' (s ×ˢ t) = ((fun u => p * u) ⁻¹' s) ×ˢ ((fun u => r * u) ⁻¹' t) :=
      fun s t => by ext z; simp [T]
    simp only [e, Set.preimage_univ, Measure.real, Measure.prod_prod, measure_univ,
      ENNReal.toReal_mul, mul_one, one_mul]

end Normal

private theorem move_preserves_finset_measures {g : equiv_relabeling_as_monodromy_matrix} {I I' : Finset pair_index_type_entropy_decomposition_determinant} (h : related_by_perm_on_finset g I I') :
    (submodule_family_from_aux I).move g.1 = submodule_family_from_aux I' ∧ (identity_lift_in_equivalence_class I).move g.1 = identity_lift_in_equivalence_class I' := by
  obtain ⟨τ, hg, hinv, h_zero_locus_prop, -⟩ := h
  have key : ∀ n, n ∈ I ↔ apply_perm_at_index τ n ∈ I' := fun n => by
    rw [← h_zero_locus_prop, Finset.mem_image]
    refine ⟨fun hn => ⟨n, hn, rfl⟩, fun ⟨m, hm, e⟩ => ?_⟩
    have := congrArg (apply_perm_at_index τ) e
    rw [hinv, hinv] at this
    exact this ▸ hm
  have proper_subgroup_existence : ∀ {J : Finset pair_index_type_entropy_decomposition_determinant} {ω ω' : saturation_set}, submodule_family_from_aux J ω ω' ↔ ∀ n ∈ J, ω n = ω' n := fun {_ _ _} =>
    ⟨fun h n hn => congrFun h ⟨n, hn⟩, fun h => funext fun n => h n.1 n.2⟩
  have search_elimination : ∀ {J : Finset pair_index_type_entropy_decomposition_determinant} {ω ω' : saturation_set}, identity_lift_in_equivalence_class J ω ω' ↔ ∀ n ∉ J, ω n = ω' n := fun {_ _ _} =>
    ⟨fun h n hn => congrFun h ⟨n, hn⟩, fun h => funext fun n => h n.1 n.2⟩
  refine ⟨?_, ?_⟩ <;> ext a b
  · change submodule_family_from_aux I (g.1.symm a) (g.1.symm b) ↔ submodule_family_from_aux I' a b
    rw [proper_subgroup_existence, proper_subgroup_existence, hg]
    simp only [independent_family_measure.perm_symm_apply_eq]
    exact ⟨fun H m hm => hinv m ▸ H (apply_perm_at_index τ m) ((key _).2 (by rwa [hinv])),
      fun H n hn => H _ ((key n).1 hn)⟩
  · change identity_lift_in_equivalence_class I (g.1.symm a) (g.1.symm b) ↔ identity_lift_in_equivalence_class I' a b
    rw [search_elimination, search_elimination, hg]
    simp only [independent_family_measure.perm_symm_apply_eq]
    exact ⟨fun H m hm =>
      hinv m ▸ H (apply_perm_at_index τ m) fun h => hm (by simpa [hinv] using (key _).1 h),
      fun H n hn => H _ fun h => hn ((key n).2 h)⟩

theorem step_inf_val_multiplicative_disjoint {I I' : Finset pair_index_type_entropy_decomposition_determinant} {x x' : path_x pair_index_type_entropy_decomposition_determinant} (h : x.is_valid_path I) (h' : x'.is_valid_path I')
    (hd : Disjoint I I') (a b : ℝ) :
    theta_log_map ((W.F x).step a ⊓ (W.F x').step b) = theta_log_map ((W.F x).step a) * theta_log_map ((W.F x').step b) := by
  obtain ⟨p, q, r, hn⟩ := W.normal x x' ⟨I, h⟩ ⟨I', h'⟩
  exact step_inf_val_multiplicative (L := W.M.Sub Unit) hn (W.F_orthogonal_disjoint_support h h' hd) a b

theorem exists_pairwise_disjoint_decomposition_probabilistic_independence_bounds_3 {I : Finset pair_index_type_entropy_decomposition_determinant} {x : path_x pair_index_type_entropy_decomposition_determinant} (h : x.is_valid_path I) :
    ∃ (g : ℕ → equiv_relabeling_as_monodromy_matrix) (J : ℕ → Finset pair_index_type_entropy_decomposition_determinant), Pairwise (fun i j => Disjoint (J i) (J j)) ∧
      ∀ i, (x.move (g i).1).is_valid_path (J i) := by
  obtain ⟨σ, J, hc, -⟩ := flat_measure_construction (Finset.disjoint_empty_left I) ∅
  exact ⟨σ, J, hc.disjoint_spans_preserved, fun i =>
    h.move (move_preserves_finset_measures (hc.H_property i)).1 (move_preserves_finset_measures (hc.H_property i)).2⟩

theorem biUnion_disjoint_next {J : ℕ → Finset pair_index_type_entropy_decomposition_determinant} (h : Pairwise fun i j => Disjoint (J i) (J j))
    (N : ℕ) : Disjoint ((Finset.range N).biUnion J) (J N) :=
  (Finset.disjoint_biUnion_left _ _ _).2 fun _ hi => h (Finset.mem_range.mp hi).ne

theorem F_preserves_property_probabilistic_independence_bounds {x : path_x pair_index_type_entropy_decomposition_determinant} (h : x.exact_normal_structure) : is_nonpositive_on_special_set (W.F x) := by
  obtain ⟨I, hI⟩ := h
  obtain ⟨g, J, left_kernel_of_one_minus_eps, hgx⟩ := exists_pairwise_disjoint_decomposition_probabilistic_independence_bounds_3 hI
  have homogeneous_component_preserved_under_move : ∀ i, g i • W.F x = W.F (path_x.move (g i : Equiv.Perm saturation_set) x) :=
    fun i => W.action_commutes_with_embedding_admissible_group_action (g i) ⟨I, hI⟩
  have hsum : ∀ n, ∃ y : path_x pair_index_type_entropy_decomposition_determinant, y.is_valid_path ((Finset.range n).biUnion J) ∧
      probabilistic_independence_bounds.average_in_convex_set (fun i => g i • W.F x) n = W.F y := by
    intro n; induction n with
    | zero => exact ⟨path_x.integrable_zero_2, path_x.monotone_on_empty, by rw [W.B_F_zero_is_zero]; rfl⟩
    | succ n ih =>
      obtain ⟨y, hy, hy'⟩ := ih
      refine ⟨y.add (path_x.move (g n : Equiv.Perm saturation_set) x), ?_, ?_⟩
      · rw [Finset.range_add_one, Finset.biUnion_insert, Finset.union_comm]
        exact hy.add (hgx n) (biUnion_disjoint_next left_kernel_of_one_minus_eps n)
      · rw [W.add _ _ _ _ hy (hgx n) (biUnion_disjoint_next left_kernel_of_one_minus_eps n), ← hy', ← homogeneous_component_preserved_under_move]; rfl
  refine bounded_orbit_implies_fixed g fun N => ?_
  obtain ⟨y, hy, hy'⟩ := hsum N
  rw [hy', homogeneous_component_preserved_under_move]
  exact W.F_orthogonal_disjoint_support hy (hgx N) (biUnion_disjoint_next left_kernel_of_one_minus_eps N)

theorem bilinear_form_vanishes_on_support {I : Finset pair_index_type_entropy_decomposition_determinant} {x : path_x pair_index_type_entropy_decomposition_determinant} (h : x.is_valid_path I) {y : W.M.F}
    (hy : all_steps_in_complement_family W I y) : fin_sum_inclusion (W.F x) y = 0 := by
  refine pairing_vanishes_by_induction (F_preserves_property_probabilistic_independence_bounds ⟨I, h⟩) (w_function_preserved_under_condition h) ?_ hy
  rintro U ⟨I', hd, x', b, -, hx', rfl⟩
  rw [pairing_multiplicative_formula fun a => by rw [inf_comm, mul_comm]; exact step_inf_val_multiplicative_disjoint h hx' hd a b,
    (W.F_d_vanishes ⟨I, h⟩).1, mul_zero]

def unit_sub_to_element (U : W.M.Sub Unit) : W.M.F := (step_function_structure_entropy_decomposition_determinant.lift_equiv U).translate_step (-theta_log_map U)

private theorem bilinear_form_sub_unit_meet (U V : W.M.Sub Unit) :
    fin_sum_inclusion (step_function_structure_entropy_decomposition_determinant.lift_equiv U) (unit_sub_to_element V) = theta_log_map (U ⊓ V) - theta_log_map U * theta_log_map V := by
  rw [unit_sub_to_element, step_function_structure_entropy_decomposition_determinant.pairing_add_const_left, step_function_structure_entropy_decomposition_determinant.pairing_of_L_eq_inf_val, step_function_structure_entropy_decomposition_determinant.step_mean_eq_val]
  change val (U ⊓ V) + -theta_log_map V * val U = val (U ⊓ V) - val U * theta_log_map V; ring

theorem smul_commutes_with_embedding (g : equiv_relabeling_as_monodromy_matrix) (U : W.M.Sub Unit) : g • unit_sub_to_element U = unit_sub_to_element ((W.act.hom g).app Unit U) :=
  step_function_structure_entropy_decomposition_determinant.ext <| funext fun a => by
    simp only [admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def, admissible_structure_entropy_decomposition_determinant.step_commutes_with_group_action_admissible_group_action, unit_sub_to_element, step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate, step_function_structure_entropy_decomposition_determinant.indicator_step_value,
      W.log_bound_invariant g Unit U]
    split_ifs <;> first | rfl | exact matroid_structure_entropy_decomposition_determinant_4.Hom.hom_map_top_hom_submodule_lattice_action_3 _ | exact matroid_structure_entropy_decomposition_determinant_4.Hom.hom_map_bot_hom_submodule_lattice_action_3 _

theorem pairing_formula_unit_sub (U : W.M.Sub Unit) (S : W.M.Sub ι) :
    integrated_slice_measure (unit_sub_to_element U) S = theta_log_map (M := W.M) (S ⊓ U.pow ι) - theta_log_map S * theta_log_map U := by
  rw [unit_sub_to_element, entropy_translation_formula]; ring

theorem bilinear_form_embedding_decomposition (U : W.M.Sub Unit) (y : W.M.F) :
    fin_sum_inclusion (unit_sub_to_element U) y = fin_sum_inclusion (step_function_structure_entropy_decomposition_determinant.lift_equiv U) y - theta_log_map U * y.step_mean := by
  rw [unit_sub_to_element, step_function_structure_entropy_decomposition_determinant.mean_shift_linearity]; ring

theorem multiplicative_meet_implies_orthogonal {U V : W.M.Sub Unit} (h : theta_log_map (U ⊓ V) = theta_log_map U * theta_log_map V) :
    fin_sum_inclusion (unit_sub_to_element U) (unit_sub_to_element V) = 0 := by
  rw [bilinear_form_embedding_decomposition, bilinear_form_sub_unit_meet, h, unit_sub_to_element, step_function_structure_entropy_decomposition_determinant.shift_mean_adds_constant, step_function_structure_entropy_decomposition_determinant.step_mean_eq_val,
    show entropy_decomposition_determinant.lift_sum_formula (W.M.Sub Unit) = 1 from W.mass]
  change theta_log_map U * theta_log_map V - theta_log_map U * theta_log_map V - theta_log_map U * (theta_log_map V + -theta_log_map V * 1) = 0
  ring

theorem step_preserves_span_membership {I : Finset pair_index_type_entropy_decomposition_determinant} {y : W.M.F} (h : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I y) (a : ℝ) :
    renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I (unit_sub_to_element (y.step a)) := by
  intro g I' hg hd
  rw [smul_commutes_with_embedding, ← step_commutes_with_action_probabilistic_independence_bounds, h g I' hg hd]

theorem bilinear_form_additive_on_step {I : Finset pair_index_type_entropy_decomposition_determinant} {x : path_x pair_index_type_entropy_decomposition_determinant} (h : x.is_valid_path I) (a : ℝ) {y z : W.M.F}
    (hy : all_steps_in_complement_family W I y) (hz : all_steps_in_complement_family W I z) :
    fin_sum_inclusion (unit_sub_to_element ((W.F x).step a)) (y ⊞₂ z) =
      fin_sum_inclusion (unit_sub_to_element ((W.F x).step a)) y + fin_sum_inclusion (unit_sub_to_element ((W.F x).step a)) z := by
  have hF : fin_sum_inclusion (W.F x) (y ⊞₂ z) = fin_sum_inclusion (W.F x) y + fin_sum_inclusion (W.F x) z := by
    rw [bilinear_form_vanishes_on_support h ((indexed_set_is_open_and_closed I).1.box y hy z hz), bilinear_form_vanishes_on_support h hy, bilinear_form_vanishes_on_support h hz, add_zero]
  rw [bilinear_form_embedding_decomposition, bilinear_form_embedding_decomposition, bilinear_form_embedding_decomposition, step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, step_function_structure_entropy_decomposition_determinant.step_preserves_additivity hF a]; ring

variable [W.IsDense]

theorem step_embedded_satisfies_property {I : Finset pair_index_type_entropy_decomposition_determinant} {x : path_x pair_index_type_entropy_decomposition_determinant} (h : x.is_valid_path I) (a : ℝ) :
    is_nonpositive_on_special_set (unit_sub_to_element ((W.F x).step a)) := by
  obtain ⟨g, J, left_kernel_of_one_minus_eps, hgx⟩ := exists_pairwise_disjoint_decomposition_probabilistic_independence_bounds_3 h
  have hz : ∀ i, g i • unit_sub_to_element ((W.F x).step a) = unit_sub_to_element ((W.F (path_x.move (g i) x)).step a) :=
    fun i => by rw [smul_commutes_with_embedding, W.transfer_map_on_scaled_filtration (g i) x a ⟨I, h⟩]
  have off : ∀ {N i}, i ≠ N → all_steps_in_complement_family W (J N) (g i • unit_sub_to_element ((W.F x).step a)) := fun hi => by
    rw [hz]
    exact renaming_disjoint_stabilizer_probabilistic_independence_bounds_3.identity_lift_in_equivalence_class (step_preserves_span_membership (lifted_element_satisfies_predicate (hgx _)) a) (left_kernel_of_one_minus_eps hi.symm)
  refine bounded_orbit_implies_fixed g fun N => ?_
  rw [hermitian_trace_form_symmetric, hz N]
  suffices ∀ n ≤ N, fin_sum_inclusion (unit_sub_to_element ((W.F (path_x.move (g N) x)).step a))
      (probabilistic_independence_bounds.average_in_convex_set (fun i => g i • unit_sub_to_element ((W.F x).step a)) n) = 0 from this N le_rfl
  intro n hn
  induction n with
  | zero => exact inner_zero_right_normed_cone_structure_3 _
  | succ n ih =>
    rw [probabilistic_independence_bounds.average_in_convex_set, bilinear_form_additive_on_step (hgx N) a
      (convex_cone_with_addition.average_in_convex_set (indexed_set_is_open_and_closed _).1 fun i hi => off (by omega))
      (off (by omega)), ih (by omega), hz n,
      multiplicative_meet_implies_orthogonal (step_inf_val_multiplicative_disjoint (hgx N) (hgx n) (left_kernel_of_one_minus_eps (by omega)) a a), add_zero]

theorem meet_pow_valuation_multiplicative {I : Finset pair_index_type_entropy_decomposition_determinant} {U : W.M.Sub Unit} (hU : U ∈ step_function_set path_x.exact_normal_structure W.F I)
    {S : W.M.Sub ι} (hS : is_disjoint_from W I S) : theta_log_map (M := W.M) (S ⊓ U.pow ι) = theta_log_map S * theta_log_map U := by
  obtain ⟨x, a, -, hx, rfl⟩ := hU
  set X := matroid_structure_entropy_decomposition_determinant_4.Sub.pow ι ((W.F x).step a)
  set l := theta_log_map ((W.F x).step a)
  have word : ∀ B, matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive (disjoint_complement_family W I) ι B → theta_log_map (B ⊓ X) = theta_log_map B * l := fun B hB =>
    sub_eq_zero.1 <| (pairing_formula_unit_sub _ B).symm.trans <| pairing_zero_under_vanishing (step_embedded_satisfies_property hx a)
      (step_preserves_span_membership (lifted_element_satisfies_predicate hx) a) (by
        rintro V ⟨I', hd, x', b, -, hx', rfl⟩
        rw [bilinear_form_sub_unit_meet, step_inf_val_multiplicative_disjoint hx' hx hd.symm b a, sub_self]) hB
  refine sub_eq_zero.1 (abs_nonpos_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_))
  obtain ⟨B, hB, hd⟩ := hS (ε / (1 + |l|)) (by positivity)
  have h1 : |theta_log_map (S ⊓ X) - theta_log_map (B ⊓ X)| ≤ _ :=
    (valued_lattice.abs_val_diff_le_dist_modular_lattice_metric_3 _ _).trans (valued_lattice.dist_inf_le S B X)
  have h2 : |theta_log_map S - theta_log_map B| * |l| ≤ _ :=
    mul_le_mul_of_nonneg_right (valued_lattice.abs_val_diff_le_dist_modular_lattice_metric_3 S B) (abs_nonneg l)
  have h3 := (lt_div_iff₀ (by positivity : (0 : ℝ) < 1 + |l|)).1 hd
  nlinarith [abs_sub (theta_log_map (S ⊓ X) - theta_log_map (B ⊓ X)) ((theta_log_map S - theta_log_map B) * l), abs_mul (theta_log_map S - theta_log_map B) l,
    congrArg abs (show theta_log_map (S ⊓ X) - theta_log_map S * l = theta_log_map (S ⊓ X) - theta_log_map (B ⊓ X) - (theta_log_map S - theta_log_map B) * l by
      rw [word B hB]; ring)]

theorem bilinear_form_vanishes_property_span {I : Finset pair_index_type_entropy_decomposition_determinant} {x y : W.M.F} (hN : is_nonpositive_on_special_set x) (hx : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I x)
    (hy : all_steps_in_complement_family W I y) : fin_sum_inclusion x y = 0 := by
  refine pairing_vanishes_by_induction hN hx (fun U hU => ?_) hy
  obtain ⟨I', hd, hU⟩ := hU
  rw [pairing_multiplicative_formula (fun a => ?_), bounded_element_vanishes hN, mul_zero]
  simpa [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_pow_unit_eq_id, inf_comm, mul_comm] using meet_pow_valuation_multiplicative hU (renaming_disjoint_stabilizer_probabilistic_independence_bounds_3.identity_lift_in_equivalence_class hx hd.symm a)

end entropy_decomposition_determinant.probabilistic_independence_bounds
