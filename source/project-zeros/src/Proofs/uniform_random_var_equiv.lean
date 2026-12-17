module

public import Proofs.zmod_coeff_map_surjective

public import Proofs.finset_sum_cone_lemmas

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace entropy_decomposition_determinant.probabilistic_independence_bounds

open normed_smul_metric_space katet_metric_space

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {j : ℕ}

section uniform_random_variable

variable {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {E E₀ : product_finite_type → Γ} {E' w_target : product_finite_type → Δ}

theorem uniform_random_variable.conj (h₀ : uniform_random_variable E₀) (h : uniform_random_variable E) : ∃ g : equiv_relabeling_as_monodromy_matrix, probabilistic_independence_bounds.loc_action g E₀ = E :=
  conj' h₀.1 h.1 fun c => (h₀.2 c).trans (h.2 c).symm

theorem uniform_random_variable.conj_pair_local (h₀ : uniform_random_variable (shifted_pair E₀ w_target)) (h : uniform_random_variable (shifted_pair E E')) :
    ∃ g : equiv_relabeling_as_monodromy_matrix, probabilistic_independence_bounds.loc_action g E₀ = E ∧ probabilistic_independence_bounds.loc_action g w_target = E' :=
  independent_family_measure.conj_pair_local h₀.1 h.1 fun c => (h₀.2 c).trans (h.2 c).symm

theorem uniform_random_variable.fst_2 (h : uniform_random_variable (shifted_pair E E')) : uniform_random_variable E := (indep_pair_iff_probabilistic_independence_bounds_3.1 h).1

theorem uniform_random_variable.snd (h : uniform_random_variable (shifted_pair E E')) : uniform_random_variable E' := (indep_pair_iff_probabilistic_independence_bounds_3.1 h).2.1

theorem uniform_random_variable.indep_2 (h : uniform_random_variable (shifted_pair E E')) : Indep E E' := (indep_pair_iff_probabilistic_independence_bounds_3.1 h).2.2

theorem uniform_random_variable.swap (h : uniform_random_variable (shifted_pair E E')) : uniform_random_variable (shifted_pair E' E) :=
  h.comp (equiv_is_valid (Equiv.prodComm Γ Δ))

theorem uniform_random_variable.rel_update (h : uniform_random_variable (shifted_pair E E')) (e : Δ → Γ ≃ Γ) :
    uniform_random_variable (shifted_pair (fun ω => e (E' ω) (E ω)) E') :=
  let ⟨u, u', i⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 h
  let ⟨v, w⟩ := i.rel_update u e
  indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨v, u', w⟩

theorem uniform_random_variable.add_shift [AddCommGroup Γ] (h : uniform_random_variable (shifted_pair E E')) (κ : Δ → Γ) :
    uniform_random_variable (shifted_pair (fun ω => E ω + κ (E' ω)) E') :=
  h.rel_update fun d => Equiv.addRight (κ d)

theorem uniform_random_variable.vec_pair {E' : product_finite_type → Γ} (h : uniform_random_variable (shifted_pair E E')) : uniform_random_variable fun ω α => ![E, E'] α ω := by
  convert h.comp (equiv_is_valid (piFinTwoEquiv fun _ => Γ).symm) using 1
  funext ω α
  fin_cases α <;> rfl

theorem uniform_random_variable.exists_basis_x (h : uniform_random_variable E) : ∃ B : partition_block, B.Is E := by
  obtain ⟨I, hI⟩ := h.1
  exact (h.indep_implies_exists_basis (Z := fun _ => ()) (indep_of_disjoint_index_sets hI (I' := ∅) (fun _ _ _ => rfl)
    (Finset.disjoint_empty_right _))).imp fun _ b => b.1

variable {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} {x y : (product_finite_type → Γ) → W.M.F}

theorem Eqv.invariant_x (hx : Eqv x) (hy : Eqv y) (h₀ : uniform_random_variable E₀) (h : uniform_random_variable E) :
    inner_product_form (x E) (y E) = inner_product_form (x E₀) (y E₀) := by
  obtain ⟨g, rfl⟩ := h₀.conj h
  rw [← hx g _ h₀, ← hy g _ h₀, smul_preserves_distance]

theorem Eqv.smul (hx : Eqv x) (c : ℝ≥0) : Eqv fun E => c • x E := fun g E hE => by
  simp only [← hx g E hE, smul_comm]

theorem Eqv.box (hx : Eqv x) (hy : Eqv y) : Eqv fun E => x E ⊞₂ y E := fun g E hE => by
  rw [smul_add_distributive, hx g E hE, hy g E hE]

theorem Le.smul_monotone [AddCommGroup Γ] (hx : Le x x) {ϱ bound_2 : ℝ≥0} (h_kernel_cond : ϱ ≤ bound_2) :
    Le (fun E => ϱ • x E) fun E => bound_2 • x E := fun E E' hE => by
  obtain ⟨δ, rfl⟩ := exists_add_of_le h_kernel_cond
  simp only
  rw [← add_smul_iterate, ← add_smul_iterate, ← smul_dist_add, ← smul_dist_add, hx E E' hE]

end uniform_random_variable

private theorem top_component_decomposition (g : transfer_structure_congruence p j) (l : ℕ) : (mk_pair_via_embedding even_embedding g l).top W = kernel_quotient_path_construction W (lift_to_zmod_p_pow (no_bad_pair_up_to_r g l)) := by
  unfold partition_block.top kernel_quotient_path_construction
  rw [is_property_of_construction]

open scaled_grid_lattice

namespace digit_extraction_teichmuller_units

theorem reduction_mod_p (x : ZMod (p ^ (j + 1))) :
    tensor_decomposition_constrained p 0 x = ZMod.castHom (dvd_pow_self p j.succ_ne_zero) (ZMod p) x := by
  rw [ZMod.castHom_apply, ZMod.cast_eq_val]
  simp [tensor_decomposition_constrained]

theorem teichmuller_nonzero (i : ℕ) : reduce_mod_p_probabilistic_independence_bounds_3 (single_finsupp_probabilistic_independence_bounds i : finsupp_zmod_p_pow p j) ≠ 0 := by simp [coeff_of_single]

theorem teichmuller_lift_component_is_unit (g : transfer_structure_congruence p j) (i : ℕ) : uniform_random_variable (lift_to_zmod_p_pow (no_bad_pair_up_to_r g i)) := nonzero_implies_independent (endo_coeff_nonzero g i)

theorem v_d_is_independent_set (i : ℕ) : uniform_random_variable (lift_to_zmod_p_pow (single_finsupp_probabilistic_independence_bounds i : finsupp_zmod_p_pow p j)) := nonzero_implies_independent (teichmuller_nonzero i)

theorem teichmuller_pair_is_unit (g : transfer_structure_congruence p j) : uniform_random_variable (shifted_pair (lift_to_zmod_p_pow (no_bad_pair_up_to_r g 0)) (lift_to_zmod_p_pow (no_bad_pair_up_to_r g 1))) := by
  obtain ⟨c, hc⟩ := endo_factors_through_coeff g
  have li := (single_independent (p := p) zero_ne_one).map' c.1.toLinearMap c.1.ker
  have := independent_implies_convolution_surjective_mod_p_pow even_embedding ![no_bad_pair_up_to_r g 0, no_bad_pair_up_to_r g 1]
    (by convert li using 1; funext i; fin_cases i <;> simp [← hc, coeff_of_single])
  exact this.comp (equiv_is_valid (piFinTwoEquiv _))

theorem linear_indep_extends_to_pair {a b : finsupp_zmod_p_pow p j} (h : LinearIndependent (ZMod p) ![reduce_mod_p_probabilistic_independence_bounds_3 a, reduce_mod_p_probabilistic_independence_bounds_3 b]) :
    ∃ g : transfer_structure_congruence p j, no_bad_pair_up_to_r g 0 = a ∧ no_bad_pair_up_to_r g 1 = b := by
  obtain ⟨g, hg⟩ := exists_extension_mod_p_pow ![a, b] (by convert h using 1; funext i; fin_cases i <;> rfl)
    Fin.valEmbedding
  exact ⟨g, hg 0, hg 1⟩

end digit_extraction_teichmuller_units

open digit_extraction_teichmuller_units

theorem Eqv.equiv_action_on_titchmuller {x : modular_function_space W (j + 1)} (hx : Eqv x) (g : transfer_structure_congruence p j) {a : finsupp_zmod_p_pow p j} (ha : reduce_mod_p_probabilistic_independence_bounds_3 a ≠ 0) :
    density_x _ even_embedding g • x (lift_to_zmod_p_pow a) = x (lift_to_zmod_p_pow (g.1 a)) := by
  rw [hx _ _ (nonzero_implies_independent ha), renaming_hom_eval even_embedding (zmod_card_ge_two (p := p) (j := j))]

theorem Eqv.equiv_dense_separation [W.IsDense] {x : modular_function_space W (j + 1)} (hx : Eqv x) (g : transfer_structure_congruence p j) {i i' : ℕ}
    (h : i ≠ i') : (mk_pair_via_embedding even_embedding g i).twisted_all_steps_in_complement W (x (lift_to_zmod_p_pow (no_bad_pair_up_to_r g i'))) := by
  have u := teichmuller_lift_component_is_unit (1 : transfer_structure_congruence p j) i'
  have e : x (lift_to_zmod_p_pow (no_bad_pair_up_to_r g i')) = density_x _ even_embedding g • x (lift_to_zmod_p_pow (no_bad_pair_up_to_r 1 i')) :=
    (hx.equiv_action_on_titchmuller g (endo_coeff_nonzero 1 i')).symm
  rw [e, partition_block.twisted_all_steps_in_complement, mk_pair_via_embedding, inv_smul_smul]
  refine ((hx.span_implies u).indep_implies_determined (I := {index_split (p ^ (j + 1)) (even_embedding i')}) fun ω ω' hω => ?_).sqrt_2
    (Finset.disjoint_singleton.2 fun e => h (even_embedding.injective (congrArg Prod.snd e)))
  rw [identity_coeff_at_index, lift_to_zmod_p_pow, single_finsupp_probabilistic_independence_bounds, eval_single_probabilistic_independence_bounds]
  unfold crt_push_filter
  rw [hω _ (by simp)]

namespace digit_extraction_teichmuller_units

private theorem finset_sum_pair {X σ : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] [DecidableEq σ]
    {a b : σ} (hab : a ≠ b) (u : σ → X) : span_of_finset_pairwise {a, b} u = u a ⊞₂ u b := by
  have hp : ({a, b} : Finset σ).toList.Perm [a, b] :=
    (Finset.toList_insert (by simpa using hab)).trans (by rw [Finset.toList_singleton])
  rcases List.pair_perm.mp hp.symm with h | h <;> simp [span_of_finset_pairwise, h, normed_smul_metric_space.op_zero_right]
  exact normed_smul_metric_space.op_commutativity _ _

theorem finsum_subset_pair_eq_add {X σ : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] [DecidableEq σ]
    {a b : σ} (hab : a ≠ b) {s : Finset σ} (hs : s ⊆ {a, b}) {u : σ → X}
    (hu : ∀ i ∉ s, u i = 0) : span_of_finset_pairwise s u = u a ⊞₂ u b := by
  have hs' := Finset.subset_singleton_iff.1 (Finset.subset_insert_iff.1 hs)
  by_cases ha : a ∈ s
  · rcases hs' with h | h <;> rw [← Finset.insert_erase ha, h]
    · rw [hu b fun hb => by simpa [h] using Finset.mem_erase.2 ⟨hab.symm, hb⟩]
      simp [span_of_finset_pairwise, normed_smul_metric_space.op_zero_right]
    · exact finset_sum_pair hab u
  · rw [Finset.erase_eq_of_notMem ha] at hs'
    rcases hs' with rfl | rfl <;> simp [span_of_finset_pairwise, hu, hab, normed_smul_metric_space.op_zero_right, normed_smul_metric_space.midpoint_zero_left]

theorem scaling_equals_nonneg_smul {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] (n n' : X) (c : ℝ≥0) :
    tag_of n n' c = c • n := by
  simp [tag_of, Real.toNNReal_eq_zero.2 (by simp : -(c : ℝ) ≤ 0), normed_smul_metric_space.op_zero_right]

theorem butterfly_decomposition_two_point (g : transfer_structure_congruence p j) (a b : ℝ≥0) :
    V_sum W even_embedding g (Finsupp.single 0 (a : ℝ) + Finsupp.single 1 (b : ℝ)) =
      a • kernel_quotient_path_construction W (lift_to_zmod_p_pow (no_bad_pair_up_to_r g 0)) ⊞₂ b • kernel_quotient_path_construction W (lift_to_zmod_p_pow (no_bad_pair_up_to_r g 1)) := by
  unfold V_sum
  rw [finsum_subset_pair_eq_add zero_ne_one (fun i hi => ?_)
    (fun i hi => by rw [Finsupp.notMem_support_iff.1 hi]; simp [tag_of])]
  · simp [scaling_equals_nonneg_smul, top_component_decomposition]
  · contrapose! hi
    simp_all

theorem single_zero_zmod_telemetry_and_teichmuller_units_3 (g : transfer_structure_congruence p j) (a : ℝ≥0) :
    V_sum W even_embedding g (Finsupp.single 0 (a : ℝ)) = a • kernel_quotient_path_construction W (lift_to_zmod_p_pow (no_bad_pair_up_to_r g 0)) := by
  simpa using butterfly_decomposition_two_point (W := W) g a 0

theorem cocycle_negation_conjugation (g : transfer_structure_congruence p j) (i : ℕ) :
    V_sum W even_embedding g (Finsupp.single i (-1)) = (mk_pair_via_embedding even_embedding g i).tag_negate W := by
  simp [V_sum, span_of_finset_pairwise, tag_of, Real.toNNReal_eq_zero.2 (by norm_num : (-1 : ℝ) ≤ 0)]

end digit_extraction_teichmuller_units

theorem eventually_approximation_probabilistic_independence_bounds.above_mem_C {G : modular_function_space W j} {g : transfer_structure_congruence p j} {β} {u : W.M.F} (hu : eventually_approximation_probabilistic_independence_bounds G g β u) : u ∈ closure_approximable_set G g :=
  subset_closure ⟨β, hu⟩

end entropy_decomposition_determinant.probabilistic_independence_bounds
