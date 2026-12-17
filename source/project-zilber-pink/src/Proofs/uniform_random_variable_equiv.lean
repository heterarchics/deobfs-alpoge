module

public import Proofs.coeff_map_zmod_lift

public import Proofs.finset_sum_cone_lemmas

namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds (add_smul_iterate)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
open _root_.entropy_decomposition_determinant _root_.entropy_decomposition_determinant.probabilistic_independence_bounds

open normed_smul_metric_space katet_metric_space

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {j : ℕ}

section proper_analytic_action_data

variable {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {E E₀ : saturation_set → Γ} {E' w_target : saturation_set → Δ}

theorem proper_analytic_action_data.conj (h₀ : proper_analytic_action_data E₀) (h : proper_analytic_action_data E) : ∃ g : equiv_relabeling_as_monodromy_matrix, probabilistic_independence_bounds.loc_action g E₀ = E :=
  conj' h₀.1 h.1 fun c => (h₀.2 c).trans (h.2 c).symm

theorem proper_analytic_action_data.exists_equiv_pair (h₀ : proper_analytic_action_data (pair_height_add E₀ w_target)) (h : proper_analytic_action_data (pair_height_add E E')) :
    ∃ g : equiv_relabeling_as_monodromy_matrix, probabilistic_independence_bounds.loc_action g E₀ = E ∧ probabilistic_independence_bounds.loc_action g w_target = E' :=
  independent_family_measure.exists_equiv_pair h₀.1 h.1 fun c => (h₀.2 c).trans (h.2 c).symm

theorem proper_analytic_action_data.prod_fst_x (h : proper_analytic_action_data (pair_height_add E E')) : proper_analytic_action_data E := (indep_pair_iff_probabilistic_independence_bounds_3.1 h).1

theorem proper_analytic_action_data.snd (h : proper_analytic_action_data (pair_height_add E E')) : proper_analytic_action_data E' := (indep_pair_iff_probabilistic_independence_bounds_3.1 h).2.1

theorem proper_analytic_action_data.indep_2 (h : proper_analytic_action_data (pair_height_add E E')) : Indep E E' := (indep_pair_iff_probabilistic_independence_bounds_3.1 h).2.2

theorem proper_analytic_action_data.swap (h : proper_analytic_action_data (pair_height_add E E')) : proper_analytic_action_data (pair_height_add E' E) :=
  h.comp (equiv_is_measurable (Equiv.prodComm Γ Δ))

theorem proper_analytic_action_data.apply_equiv_x (h : proper_analytic_action_data (pair_height_add E E')) (e : Δ → Γ ≃ Γ) :
    proper_analytic_action_data (pair_height_add (fun ω => e (E' ω) (E ω)) E') :=
  let ⟨u, u', i⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 h
  let ⟨v, w⟩ := i.apply_equiv_x u e
  indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨v, u', w⟩

theorem proper_analytic_action_data.add_shift [AddCommGroup Γ] (h : proper_analytic_action_data (pair_height_add E E')) (κ : Δ → Γ) :
    proper_analytic_action_data (pair_height_add (fun ω => E ω + κ (E' ω)) E') :=
  h.apply_equiv_x fun d => Equiv.addRight (κ d)

theorem proper_analytic_action_data.vec_pair {E' : saturation_set → Γ} (h : proper_analytic_action_data (pair_height_add E E')) : proper_analytic_action_data fun ω α => ![E, E'] α ω := by
  convert h.comp (equiv_is_measurable (piFinTwoEquiv fun _ => Γ).symm) using 1
  funext ω α
  fin_cases α <;> rfl

theorem proper_analytic_action_data.exists_basis_x (h : proper_analytic_action_data E) : ∃ B : partition_block, B.Is E := by
  obtain ⟨I, hI⟩ := h.1
  exact (h.dep_surjective_index (Z := fun _ => ()) (indep_of_disjoint_index_sets hI (I' := ∅) (fun _ _ _ => rfl)
    (Finset.disjoint_empty_right _))).imp fun _ b => b.1

variable {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} {x y : (saturation_set → Γ) → W.M.F}

theorem Eqv.invariant_2 (hx : Eqv x) (hy : Eqv y) (h₀ : proper_analytic_action_data E₀) (h : proper_analytic_action_data E) :
    fin_sum_inclusion (x E) (y E) = fin_sum_inclusion (x E₀) (y E₀) := by
  obtain ⟨g, rfl⟩ := h₀.conj h
  rw [← hx g _ h₀, ← hy g _ h₀, smul_preserves_distance]

theorem Eqv.smul (hx : Eqv x) (c : ℝ≥0) : Eqv fun E => c • x E := fun g E hE => by
  simp only [← hx g E hE, smul_comm]

theorem Eqv.box (hx : Eqv x) (hy : Eqv y) : Eqv fun E => x E ⊞₂ y E := fun g E hE => by
  rw [smul_add_distributive, hx g E hE, hy g E hE]

theorem Le.smul_monotone [AddCommGroup Γ] (hx : Le x x) {ϱ bound_3 : ℝ≥0} (h_kernel_cond : ϱ ≤ bound_3) :
    Le (fun E => ϱ • x E) fun E => bound_3 • x E := fun E E' hE => by
  obtain ⟨δ, rfl⟩ := exists_add_of_le h_kernel_cond
  simp only
  rw [← add_smul_iterate, ← add_smul_iterate, ← box_equivariant, ← box_equivariant, hx E E' hE]

end proper_analytic_action_data

private theorem top_component_decomposition (g : transfer_structure_congruence p j) (l : ℕ) : (mk_pair_via_embedding even_embedding g l).top W = gamma_condition W (lift_to_zmod_p_pow (apply_group_element_at_index g l)) := by
  unfold partition_block.top gamma_condition
  rw [is_property_of_construction]

open scaled_grid_lattice

namespace digit_extraction_teichmuller_units

theorem teichmuller_char_zero (x : ZMod (p ^ (j + 1))) :
    distribution_concentration_property p 0 x = ZMod.castHom (dvd_pow_self p j.succ_ne_zero) (ZMod p) x := by
  rw [ZMod.castHom_apply, ZMod.cast_eq_val]
  simp [distribution_concentration_property]

theorem teichmuller_nonzero (i : ℕ) : reduce_mod_p_probabilistic_independence_bounds_3 (single_finsupp_probabilistic_independence_bounds i : localization_at_prime_derivation_existence_localization p j) ≠ 0 := by simp [coeff_of_single]

theorem teichmuller_lift_component_is_unit (g : transfer_structure_congruence p j) (i : ℕ) : proper_analytic_action_data (lift_to_zmod_p_pow (apply_group_element_at_index g i)) := nonzero_implies_independent (endo_coeff_nonzero g i)

theorem teichmuller_nat_is_unit (i : ℕ) : proper_analytic_action_data (lift_to_zmod_p_pow (single_finsupp_probabilistic_independence_bounds i : localization_at_prime_derivation_existence_localization p j)) := nonzero_implies_independent (teichmuller_nonzero i)

theorem teichmuller_pair_is_unit (g : transfer_structure_congruence p j) : proper_analytic_action_data (pair_height_add (lift_to_zmod_p_pow (apply_group_element_at_index g 0)) (lift_to_zmod_p_pow (apply_group_element_at_index g 1))) := by
  obtain ⟨c, hc⟩ := endo_factors_through_coeff g
  have li := (single_independent (p := p) zero_ne_one).map' c.1.toLinearMap c.1.ker
  have := independent_implies_convolution_surjective_mod_p_pow even_embedding ![apply_group_element_at_index g 0, apply_group_element_at_index g 1]
    (by convert li using 1; funext i; fin_cases i <;> simp [← hc, coeff_of_single])
  exact this.comp (equiv_is_measurable (piFinTwoEquiv _))

theorem linear_indep_extends_to_pair {a b : localization_at_prime_derivation_existence_localization p j} (h : LinearIndependent (ZMod p) ![reduce_mod_p_probabilistic_independence_bounds_3 a, reduce_mod_p_probabilistic_independence_bounds_3 b]) :
    ∃ g : transfer_structure_congruence p j, apply_group_element_at_index g 0 = a ∧ apply_group_element_at_index g 1 = b := by
  obtain ⟨g, hg⟩ := exists_extension_mod_p_pow ![a, b] (by convert h using 1; funext i; fin_cases i <;> rfl)
    Fin.valEmbedding
  exact ⟨g, hg 0, hg 1⟩

end digit_extraction_teichmuller_units

open digit_extraction_teichmuller_units

theorem Eqv.equiv_action_on_titchmuller {x : divisibility_structure W (j + 1)} (hx : Eqv x) (g : transfer_structure_congruence p j) {a : localization_at_prime_derivation_existence_localization p j} (ha : reduce_mod_p_probabilistic_independence_bounds_3 a ≠ 0) :
    t_pow_r_eq _ even_embedding g • x (lift_to_zmod_p_pow a) = x (lift_to_zmod_p_pow (g.1 a)) := by
  rw [hx _ _ (nonzero_implies_independent ha), renaming_hom_eval even_embedding (two_le_p_pow_succ_scaled_grid_lattice_3 (p := p) (j := j))]

theorem Eqv.equiv_dense_separation [W.IsDense] {x : divisibility_structure W (j + 1)} (hx : Eqv x) (g : transfer_structure_congruence p j) {i i' : ℕ}
    (h : i ≠ i') : (mk_pair_via_embedding even_embedding g i).bounded_prime_predicate W (x (lift_to_zmod_p_pow (apply_group_element_at_index g i'))) := by
  have u := teichmuller_lift_component_is_unit (1 : transfer_structure_congruence p j) i'
  have e : x (lift_to_zmod_p_pow (apply_group_element_at_index g i')) = t_pow_r_eq _ even_embedding g • x (lift_to_zmod_p_pow (apply_group_element_at_index 1 i')) :=
    (hx.equiv_action_on_titchmuller g (endo_coeff_nonzero 1 i')).symm
  rw [e, partition_block.bounded_prime_predicate, mk_pair_via_embedding, inv_smul_smul]
  refine ((hx.span_implies u).indep_implies_determined (I := {trace_JAJA (p ^ (j + 1)) (even_embedding i')}) fun ω ω' hω => ?_).identity_lift_in_equivalence_class
    (Finset.disjoint_singleton.2 fun e => h (even_embedding.injective (congrArg Prod.snd e)))
  rw [identity_coeff_at_index, lift_to_zmod_p_pow, single_finsupp_probabilistic_independence_bounds, eval_single_probabilistic_independence_bounds]
  unfold submodule_finite_support_basis
  rw [hω _ (by simp)]

namespace digit_extraction_teichmuller_units

private theorem finsum_pair_eq_add {X σ : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] [DecidableEq σ]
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
    · exact finsum_pair_eq_add hab u
  · rw [Finset.erase_eq_of_notMem ha] at hs'
    rcases hs' with rfl | rfl <;> simp [span_of_finset_pairwise, hu, hab, normed_smul_metric_space.op_zero_right, normed_smul_metric_space.midpoint_zero_left]

theorem scaling_equals_nonneg_smul {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] (n n' : X) (c : ℝ≥0) :
    tag_of n n' c = c • n := by
  simp [tag_of, Real.toNNReal_eq_zero.2 (by simp : -(c : ℝ) ≤ 0), normed_smul_metric_space.op_zero_right]

theorem butterfly_decomposition_two_point (g : transfer_structure_congruence p j) (a b : ℝ≥0) :
    mf_from_embedding_finsupp W even_embedding g (Finsupp.single 0 (a : ℝ) + Finsupp.single 1 (b : ℝ)) =
      a • gamma_condition W (lift_to_zmod_p_pow (apply_group_element_at_index g 0)) ⊞₂ b • gamma_condition W (lift_to_zmod_p_pow (apply_group_element_at_index g 1)) := by
  unfold mf_from_embedding_finsupp
  rw [finsum_subset_pair_eq_add zero_ne_one (fun i hi => ?_)
    (fun i hi => by rw [Finsupp.notMem_support_iff.1 hi]; simp [tag_of])]
  · simp [scaling_equals_nonneg_smul, top_component_decomposition]
  · contrapose! hi
    simp_all

theorem single_zero_zmod_telemetry_and_teichmuller_units_3 (g : transfer_structure_congruence p j) (a : ℝ≥0) :
    mf_from_embedding_finsupp W even_embedding g (Finsupp.single 0 (a : ℝ)) = a • gamma_condition W (lift_to_zmod_p_pow (apply_group_element_at_index g 0)) := by
  simpa using butterfly_decomposition_two_point (W := W) g a 0

theorem single_neg_theta_equals_scalar_valuation (g : transfer_structure_congruence p j) (i : ℕ) :
    mf_from_embedding_finsupp W even_embedding g (Finsupp.single i (-1)) = (mk_pair_via_embedding even_embedding g i).neg_2 W := by
  simp [mf_from_embedding_finsupp, span_of_finset_pairwise, tag_of, Real.toNNReal_eq_zero.2 (by norm_num : (-1 : ℝ) ≤ 0)]

end digit_extraction_teichmuller_units

theorem eventually_approximation_probabilistic_independence_bounds.lift_zero_mem {G : divisibility_structure W j} {g : transfer_structure_congruence p j} {β} {u : W.M.F} (hu : eventually_approximation_probabilistic_independence_bounds G g β u) : u ∈ closure_approximable_set G g :=
  subset_closure ⟨β, hu⟩

end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
