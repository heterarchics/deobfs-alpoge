module

public import Proofs.bilinear_independence_bounds

namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure (dependent_fin_family_type card_singleton_partition depends_on_rename is_implies_depends_on_independent_family_measure_3 span_depends_on exists_rename_between_independent_blocks)
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure (is_iff_ker_eq_independent_family_measure_3 independent_implies measurable_pair_preservation joint_valid_implies_component_valid is_and_card_implies_surjective_independent_family_measure_3 pairwise_indep_proj_right)
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure (group_action_composition_probabilistic_independence_bounds)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.Indep
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.Indep (loc_action)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.Indep
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.Loc
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.Loc (pair_height_add)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.Loc
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.proper_analytic_action_data
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.proper_analytic_action_data (loc_action)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.proper_analytic_action_data
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds (conjugate_tau exists_surjective_renaming_reduction indep_finset_family independent_implies_convolution_surjective_mod_p_pow single_update_comb_eq indep_pi_iff)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.sc_teichmuller_lift
open _root_.entropy_decomposition_determinant _root_.entropy_decomposition_determinant.probabilistic_independence_bounds

open normed_smul_metric_space katet_metric_space

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {j : ℕ}

private theorem teichmuller_char_zero (x : ZMod (p ^ (j + 1))) :
    distribution_concentration_property p 0 x = ZMod.castHom (dvd_pow_self p j.succ_ne_zero) (ZMod p) x := by
  have : NeZero (p ^ (j + 1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  show ((x.val / p ^ 0 : ℕ) : ZMod p) = _
  rw [pow_zero, Nat.div_one, ZMod.castHom_apply, ZMod.cast_eq_val]

private theorem teichmuller_map_commutes_with_smul (c : ZMod (p ^ (j + 1))) (a : localization_at_prime_derivation_existence_localization p j) :
    reduce_mod_p_probabilistic_independence_bounds_3 (c • a) = distribution_concentration_property p 0 c • reduce_mod_p_probabilistic_independence_bounds_3 a :=
  Finsupp.ext fun _ => digit_zero_multiplicative_probabilistic_independence_bounds_3 _ _

theorem two_le_p_pow_succ_scaled_grid_lattice_3 (p j : ℕ) [Fact p.Prime] : 2 ≤ p ^ (j + 1) :=
  (Fact.out : p.Prime).two_le.trans (Nat.le_self_pow (Nat.succ_ne_zero j) p)

theorem coeff_map_additive (a b : localization_at_prime_derivation_existence_localization p j) : reduce_mod_p_probabilistic_independence_bounds_3 (a + b) = reduce_mod_p_probabilistic_independence_bounds_3 a + reduce_mod_p_probabilistic_independence_bounds_3 b :=
  Finsupp.ext fun _ => digit_zero_additive_probabilistic_independence_bounds_3 _ _

theorem coeff_map_smul_scaled_grid_lattice (s : ZMod p) (a : localization_at_prime_derivation_existence_localization p j) :
    reduce_mod_p_probabilistic_independence_bounds_3 ((s.val : ZMod (p ^ (j + 1))) • a) = s • reduce_mod_p_probabilistic_independence_bounds_3 a := by
  rw [teichmuller_map_commutes_with_smul, teichmuller_char_zero, map_natCast, ZMod.natCast_zmod_val]

theorem coeff_of_single (i : ℕ) : reduce_mod_p_probabilistic_independence_bounds_3 (single_finsupp_probabilistic_independence_bounds i : localization_at_prime_derivation_existence_localization p j) = Finsupp.single i 1 := by
  ext m; simp [reduce_mod_p_probabilistic_independence_bounds_3, single_finsupp_probabilistic_independence_bounds, Finsupp.single_apply, teichmuller_char_zero]

private theorem choose_maps_single_to_teichmuller_image (g : transfer_structure_congruence p j) (l : ℕ) :
    ((exists_surjective_renaming_reduction (p := p) (n := j)).choose g : (ℕ →₀ ZMod p) ≃ₗ[ZMod p] (ℕ →₀ ZMod p))
      (Finsupp.single l 1) = reduce_mod_p_probabilistic_independence_bounds_3 (apply_group_element_at_index g l) := by
  rw [← coeff_of_single]; exact (exists_surjective_renaming_reduction (p := p) (n := j)).choose_spec.2.1 g _

private theorem teichmuller_image_of_nonzero (g : transfer_structure_congruence p j) (l : ℕ) : reduce_mod_p_probabilistic_independence_bounds_3 (apply_group_element_at_index g l) ≠ 0 := by
  rw [← choose_maps_single_to_teichmuller_image]
  exact fun e => Finsupp.single_ne_zero.2 one_ne_zero
    (((exists_surjective_renaming_reduction (p := p) (n := j)).choose g).1.map_eq_zero_iff.1 e)

theorem independence_of_family_from_finset (g : transfer_structure_congruence p j) : LinearIndependent (ZMod p) ![reduce_mod_p_probabilistic_independence_bounds_3 (apply_group_element_at_index g 0), reduce_mod_p_probabilistic_independence_bounds_3 (apply_group_element_at_index g 1)] := by
  have hs : LinearIndependent (ZMod p) ![(Finsupp.single 0 1 : ℕ →₀ ZMod p), Finsupp.single 1 1] :=
    LinearIndependent.pair_iff.2 fun s t e => by
      simpa using And.intro (congrArg (· 0) e) (congrArg (· 1) e)
  convert hs.map' ((exists_surjective_renaming_reduction (p := p) (n := j)).choose g).1.toLinearMap
    ((exists_surjective_renaming_reduction (p := p) (n := j)).choose g).1.ker using 1
  ext1 i; fin_cases i <;> exact (choose_maps_single_to_teichmuller_image g _).symm

def one_point_swap_infinity_and_zero : OnePoint (ZMod p) → OnePoint (ZMod p)
  | OnePoint.infty => (0 : ZMod p)
  | (_ : ZMod p) => OnePoint.infty

theorem one_point_ne_involution_orthogonal_lift_decomposition_3 (s : OnePoint (ZMod p)) : s ≠ one_point_swap_infinity_and_zero s := by
  induction s using OnePoint.rec <;> simp [one_point_swap_infinity_and_zero]

theorem linear_indep_pair_under_involution {d d' : finsupp_zmod_p p} (h : LinearIndependent (ZMod p) ![d, d'])
    (s : OnePoint (ZMod p)) :
    LinearIndependent (ZMod p) ![one_point_linear_evaluation p d d' s, one_point_linear_evaluation p d d' (one_point_swap_infinity_and_zero s)] := by
  induction s using OnePoint.rec with
  | infty => exact LinearIndependent.pair_symm_iff.1 (by simpa [one_point_linear_evaluation, one_point_swap_infinity_and_zero] using h)
  | coe s => exact (LinearIndependent.pair_add_smul_left_iff s).2 h

theorem nonzero_orthogonal_lift_decomposition {d d' : finsupp_zmod_p p} (h : LinearIndependent (ZMod p) ![d, d'])
    (s : OnePoint (ZMod p)) :
    one_point_linear_evaluation p d d' s ≠ 0 :=
  (linear_indep_pair_under_involution h s).ne_zero 0

structure lift_compatibility_structure (g g' : transfer_structure_congruence p j) (s : OnePoint (ZMod p)) : Prop where
  line : lift_to_zmod_p_pow (apply_group_element_at_index g' 0) = one_point_linear_combo (lift_to_zmod_p_pow (apply_group_element_at_index g 0)) (lift_to_zmod_p_pow (apply_group_element_at_index g 1)) s
  lift_swap_eq : lift_to_zmod_p_pow (apply_group_element_at_index g' 1) = one_point_swap_combo (lift_to_zmod_p_pow (apply_group_element_at_index g 0)) (lift_to_zmod_p_pow (apply_group_element_at_index g 1)) s
  reduce_mod_p_eq_eval : reduce_mod_p_probabilistic_independence_bounds_3 (apply_group_element_at_index g' 0) = one_point_linear_evaluation p (reduce_mod_p_probabilistic_independence_bounds_3 (apply_group_element_at_index g 0)) (reduce_mod_p_probabilistic_independence_bounds_3 (apply_group_element_at_index g 1)) s
  h_cross_relation : reduce_mod_p_probabilistic_independence_bounds_3 (apply_group_element_at_index g' 1) = one_point_linear_evaluation p (reduce_mod_p_probabilistic_independence_bounds_3 (apply_group_element_at_index g 0)) (reduce_mod_p_probabilistic_independence_bounds_3 (apply_group_element_at_index g 1)) (one_point_swap_infinity_and_zero s)
  span : Submodule.span (ZMod (p ^ (j + 1))) (apply_group_element_at_index g' '' ({0, 1} : Finset ℕ)) =
    Submodule.span (ZMod (p ^ (j + 1))) (apply_group_element_at_index g '' ({0, 1} : Finset ℕ))

theorem exists_compatible_lift_orthogonal_lift_decomposition (g : transfer_structure_congruence p j) (s : OnePoint (ZMod p)) : ∃ g', lift_compatibility_structure g g' s := by
  have h := independence_of_family_from_finset g
  induction s using OnePoint.rec with
  | infty =>
    obtain ⟨g', hg⟩ := exists_extension_mod_p_pow ![apply_group_element_at_index g 1, apply_group_element_at_index g 0]
      (by convert LinearIndependent.pair_symm_iff.1 h using 1; ext1 i; fin_cases i <;> rfl)
      Fin.valEmbedding
    have e₀ : apply_group_element_at_index g' 0 = apply_group_element_at_index g 1 := hg 0
    have e₁ : apply_group_element_at_index g' 1 = apply_group_element_at_index g 0 := hg 1
    refine ⟨g', congrArg lift_to_zmod_p_pow e₀, congrArg lift_to_zmod_p_pow e₁, congrArg reduce_mod_p_probabilistic_independence_bounds_3 e₀, by simp [e₁, one_point_linear_evaluation, one_point_swap_infinity_and_zero], ?_⟩
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton,
      e₀, e₁, Set.pair_comm]
  | coe s =>
    have conjugate_tau : reduce_mod_p_probabilistic_independence_bounds_3 (apply_group_element_at_index g 0 + ((s.val : ℕ) : ZMod (p ^ (j + 1))) • apply_group_element_at_index g 1) =
        reduce_mod_p_probabilistic_independence_bounds_3 (apply_group_element_at_index g 0) + s • reduce_mod_p_probabilistic_independence_bounds_3 (apply_group_element_at_index g 1) := by
      rw [coeff_map_additive, coeff_map_smul_scaled_grid_lattice]
    obtain ⟨g', hg⟩ := exists_extension_mod_p_pow ![apply_group_element_at_index g 0 + ((s.val : ℕ) : ZMod (p ^ (j + 1))) • apply_group_element_at_index g 1, apply_group_element_at_index g 1]
      (by
        convert (LinearIndependent.pair_add_smul_left_iff s).2 h using 1
        ext1 i; fin_cases i
        · exact conjugate_tau
        · rfl)
      Fin.valEmbedding
    have e₀ : apply_group_element_at_index g' 0 = apply_group_element_at_index g 0 + ((s.val : ℕ) : ZMod (p ^ (j + 1))) • apply_group_element_at_index g 1 := hg 0
    have e₁ : apply_group_element_at_index g' 1 = apply_group_element_at_index g 1 := hg 1
    refine ⟨g', ?_, congrArg lift_to_zmod_p_pow e₁, (congrArg reduce_mod_p_probabilistic_independence_bounds_3 e₀).trans conjugate_tau, congrArg reduce_mod_p_probabilistic_independence_bounds_3 e₁, ?_⟩
    · rw [e₀, lift_to_zmod_p_pow, binary_form_additive, eval_smul_probabilistic_independence_bounds_3]
      rfl
    · simp only [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton,
        e₀, e₁]
      apply le_antisymm <;>
        rw [Submodule.span_le, Set.insert_subset_iff, Set.singleton_subset_iff] <;>
        simp only [SetLike.mem_coe, Submodule.mem_span_pair]
      · exact ⟨⟨1, _, by rw [one_smul]⟩, 0, 1, by simp⟩
      · exact ⟨⟨1, -((s.val : ℕ) : ZMod (p ^ (j + 1))), by simp⟩, 0, 1, by simp⟩

omit [Fact p.Prime] in
theorem identity_coeff_at_index (i : ℕ) : lift_to_zmod_p_pow (apply_group_element_at_index (1 : transfer_structure_congruence p j) i) = submodule_finite_support_basis (p ^ (j + 1)) (even_embedding i) :=
  eval_single_probabilistic_independence_bounds even_embedding i

theorem teichmuller_pair_is_unit (g : transfer_structure_congruence p j) : proper_analytic_action_data (pair_height_add (lift_to_zmod_p_pow (apply_group_element_at_index g 0)) (lift_to_zmod_p_pow (apply_group_element_at_index g 1))) :=
  independent_family_measure.equiv_preserves_valid_config (independent_implies_convolution_surjective_mod_p_pow even_embedding ![apply_group_element_at_index g 0, apply_group_element_at_index g 1] (by
    convert independence_of_family_from_finset g using 1; ext1 i; fin_cases i <;> rfl))
    (piFinTwoEquiv fun _ => ZMod (p ^ (j + 1)))

theorem single_coordinate_is_good (g : transfer_structure_congruence p j) (i : ℕ) : proper_analytic_action_data (lift_to_zmod_p_pow (apply_group_element_at_index g i)) :=
  (indep_pi_iff.1 (independent_implies_convolution_surjective_mod_p_pow even_embedding (fun _ : Fin 1 => apply_group_element_at_index g i)
    (linearIndependent_unique_iff.2 (teichmuller_image_of_nonzero g i)))).1 0

theorem equiv_basis_exists {E₁ E₂ : saturation_set → ZMod (p ^ (j + 1))} (hE : proper_analytic_action_data (pair_height_add E₁ E₂)) :
    ∃ σ : equiv_relabeling_as_monodromy_matrix, loc_action σ E₁ = lift_to_zmod_p_pow (apply_group_element_at_index (1 : transfer_structure_congruence p j) 0) ∧ loc_action σ E₂ = lift_to_zmod_p_pow (apply_group_element_at_index (1 : transfer_structure_congruence p j) 1) :=
  independent_family_measure.exists_equiv_pair hE.1 (teichmuller_pair_is_unit 1).1
    (independent_family_measure.independent_implies hE (teichmuller_pair_is_unit 1))

private theorem depends_on_singleton_orthogonal_lift_decomposition (q l : ℕ) : DependsOn (submodule_finite_support_basis q l) ({trace_JAJA q l} : Finset pair_index_type_entropy_decomposition_determinant) :=
  fun ω ω' h => by simp only [submodule_finite_support_basis, h (trace_JAJA q l) (by simp)]

theorem good_pair_with_indep_extension {E₁ E₂ : saturation_set → ZMod (p ^ (j + 1))} (hE : proper_analytic_action_data (pair_height_add E₁ E₂))
    {Δ : Type} {Z : saturation_set → Δ} (one_point_weighted_sum_probabilistic_independence_bounds : Indep (pair_height_add E₁ E₂) Z) :
    ∃ σ : equiv_relabeling_as_monodromy_matrix, loc_action σ E₁ = lift_to_zmod_p_pow (apply_group_element_at_index (1 : transfer_structure_congruence p j) 0) ∧ loc_action σ E₂ = lift_to_zmod_p_pow (apply_group_element_at_index (1 : transfer_structure_congruence p j) 1) ∧
      exists_finite_dependent_set_avoiding_indices p j (loc_action σ Z) := by
  have hq := two_le_p_pow_succ_scaled_grid_lattice_3 p j
  obtain ⟨I₁, hI₁⟩ := one_point_weighted_sum_probabilistic_independence_bounds.2.1
  obtain ⟨k, hk⟩ := Infinite.exists_notMem_finset (I₁.image Prod.snd)
  obtain ⟨k', hk'⟩ :=
    Infinite.exists_notMem_finset ((insert (trace_JAJA (p ^ (j + 1) + 1) k) I₁).image Prod.snd)
  have hN : p ^ (j + 1) + 1 ≤ Fintype.card
      (independent_family_measure.dependent_fin_family_type (insert (trace_JAJA (p ^ (j + 1) + 1) k) I₁)) := by
    simp only [independent_family_measure.dependent_fin_family_type, Fintype.card_pi, Fintype.card_fin]
    rw [Finset.prod_coe_sort _ class_with_size_at_least_two.size]
    refine le_trans ?_ (Nat.le_of_dvd (Finset.prod_pos fun a _ => by change 0 < a.1 + 2; omega)
      (Finset.dvd_prod_of_mem _ (Finset.mem_insert_self _ _)))
    change _ ≤ p ^ (j + 1) + 1 - 2 + 2; omega
  set J := insert (trace_JAJA (p ^ (j + 1) + 1) k) I₁ with left_kernel_of_one_minus_eps
  set N := Fintype.card (independent_family_measure.dependent_fin_family_type J) with h_n_def
  have hn : trace_JAJA N k' ∉ J := fun h => hk' (Finset.mem_image_of_mem Prod.snd h)
  have hcard : Fintype.card (independent_family_measure.dependent_fin_family_type {trace_JAJA N k'}) = N :=
    independent_family_measure.card_singleton_partition (by omega) k'
  let e := Fintype.equivOfCardEq hcard
  have h_is_coord_proj : (partition_block.image_finset_under_embedding_dense_module_evaluation {trace_JAJA N k'}).Is fun ω => e (coordinate_projection_probabilistic_independence_bounds {trace_JAJA N k'} ω) :=
    independent_family_measure.is_iff_ker_eq_independent_family_measure_3.2 (by rw [← ker_indicator_eq_partition {trace_JAJA N k'}]; ext ω ω'; exact e.injective.eq_iff)
  have h_det_unit : proper_analytic_action_data fun ω => e (coordinate_projection_probabilistic_independence_bounds {trace_JAJA N k'} ω) := independent_family_measure.is_and_card_implies_surjective_independent_family_measure_3 h_is_coord_proj hcard
  obtain ⟨g, h_fiberwise_renaming, -⟩ := independent_family_measure.exists_rename_between_independent_blocks (Finset.disjoint_singleton_left.2 hn)
    h_is_coord_proj (independent_family_measure.is_iff_ker_eq_independent_family_measure_3.2 (ker_indicator_eq_partition J)) h_det_unit (indep_finset_family J)
  have h_u_mem_2 : DependsOn (loc_action g Z) ↑({trace_JAJA N k'} : Finset pair_index_type_entropy_decomposition_determinant) := by
    refine independent_family_measure.depends_on_rename (independent_family_measure.is_implies_depends_on_independent_family_measure_3 h_is_coord_proj) ?_
    rw [← h_fiberwise_renaming]
    have hJ' : DependsOn Z (J : Set pair_index_type_entropy_decomposition_determinant) :=
      hI₁.mono (Finset.coe_subset.2 (Finset.subset_insert _ _))
    have hf : measurable_wrt Z (coordinate_projection_probabilistic_independence_bounds J) := fun ω ω' e => hJ' (by
      have e' : (Setoid.ker (coordinate_projection_probabilistic_independence_bounds J)) ω ω' := e
      rw [ker_indicator_eq_partition] at e'; exact fun n hn => congrFun e' ⟨n, hn⟩)
    exact fun ω ω' e => hf _ _ e
  have not_indep_x : ∀ l, DependsOn (lift_to_zmod_p_pow (apply_group_element_at_index (1 : transfer_structure_congruence p j) l)) ↑({trace_JAJA (p ^ (j + 1)) (even_embedding l)} : Finset pair_index_type_entropy_decomposition_determinant) :=
    fun l => by rw [identity_coeff_at_index]; exact depends_on_singleton_orthogonal_lift_decomposition _ _
  have hsize : N - 2 ≠ p ^ (j + 1) - 2 := by omega
  have h_torus : Indep (pair_height_add (lift_to_zmod_p_pow (apply_group_element_at_index (1 : transfer_structure_congruence p j) 0)) (lift_to_zmod_p_pow (apply_group_element_at_index (1 : transfer_structure_congruence p j) 1))) (loc_action g Z) := by
    refine indep_of_disjoint_index_sets (independent_family_measure.span_depends_on (not_indep_x 0) (not_indep_x 1)) h_u_mem_2
      (Finset.disjoint_singleton_right.2 fun h => ?_)
    rcases Finset.mem_union.1 h with h | h <;>
      exact hsize (congrArg Prod.fst (Finset.mem_singleton.1 h))
  have hU := teichmuller_pair_is_unit (1 : transfer_structure_congruence p j)
  obtain ⟨h, h_valuation_bound_7, z_fourth_power_bound⟩ := independent_family_measure.exists_equiv_pair (Loc.pair_height_add (proper_analytic_action_data.loc_action hE g).1 ⟨_, h_u_mem_2⟩)
      (Loc.pair_height_add hU.1 ⟨_, h_u_mem_2⟩)
    (independent_family_measure.measurable_pair_preservation (Indep.loc_action one_point_weighted_sum_probabilistic_independence_bounds g) h_torus
        (independent_family_measure.independent_implies (proper_analytic_action_data.loc_action hE g) hU) fun _ => rfl)
  refine ⟨h * g, ?_, ?_, ⟨{trace_JAJA N k'}, ?_, fun l hl => ?_⟩⟩
  · rw [independent_family_measure.group_action_composition_probabilistic_independence_bounds]; exact congrArg (fun F ω => (F ω).1) h_valuation_bound_7
  · rw [independent_family_measure.group_action_composition_probabilistic_independence_bounds]; exact congrArg (fun F ω => (F ω).2) h_valuation_bound_7
  · rw [independent_family_measure.group_action_composition_probabilistic_independence_bounds, z_fourth_power_bound]; exact h_u_mem_2
  · exact hsize (congrArg Prod.fst (Finset.mem_singleton.1 hl)).symm

theorem sigma_preserves_measure (σ : equiv_relabeling_as_monodromy_matrix) (x : W.M.F) : p_adic_norm_formula (σ • x) = p_adic_norm_formula x :=
  (congrArg (dist _) (smul_zero_eq_zero_indexed_family_kernel_3 σ).symm).trans (dist_smul σ x 0)

theorem equivariant_construction_commutes_with_sigma {q y : divisibility_structure W (j + 1)} (hq : Eqv q) (hy : Eqv y) {E₁ E₂ : saturation_set → ZMod (p ^ (j + 1))}
    (hE : proper_analytic_action_data (pair_height_add E₁ E₂)) (σ : equiv_relabeling_as_monodromy_matrix) (s) : σ • scaled_ker_projection q y E₁ E₂ s = scaled_ker_projection q y (loc_action σ E₁)
        (loc_action σ E₂) s := by
  have hl := single_update_comb_eq hE s
  rw [scaled_ker_projection, scaled_ker_projection, smul_add_distributive, hq σ _ (independent_family_measure.joint_valid_implies_component_valid hl.1),
    hy σ _ (independent_family_measure.pairwise_indep_proj_right hl.1)]
  induction s using OnePoint.rec <;> rfl

variable [W.IsDense]

theorem equivalence_class_membership {x : divisibility_structure W (j + 1)} (hx : Eqv x) (g : transfer_structure_congruence p j) : (mk_pair_via_embedding even_embedding g 0).bounded_prime_predicate W
    (x (lift_to_zmod_p_pow (apply_group_element_at_index g 1))) := by
  have hq := two_le_p_pow_succ_scaled_grid_lattice_3 p j
  have boolean_component_weight : loc_action (t_pow_r_eq (p ^ (j + 1)) even_embedding g)⁻¹ (lift_to_zmod_p_pow (apply_group_element_at_index g 1)) = lift_to_zmod_p_pow (apply_group_element_at_index (1 : transfer_structure_congruence p j) 1) := by
    rw [← map_inv, lift_to_zmod_p_pow, renaming_hom_eval even_embedding hq]
    congr 1
    show (g⁻¹ * g).1 (single_finsupp_probabilistic_independence_bounds 1) = single_finsupp_probabilistic_independence_bounds 1
    rw [inv_mul_cancel]
    rfl
  change all_steps_in_complement_family W {trace_JAJA (p ^ (j + 1)) (even_embedding 0)} ((t_pow_r_eq (p ^ (j + 1)) even_embedding g)⁻¹ • x (lift_to_zmod_p_pow (apply_group_element_at_index g 1)))
  rw [hx _ _ (single_coordinate_is_good g 1), boolean_component_weight]
  have hl : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 {trace_JAJA (p ^ (j + 1)) (even_embedding 1)} (x (lift_to_zmod_p_pow (apply_group_element_at_index (1 : transfer_structure_congruence p j) 1))) :=
    stabilizer_of_coloring.indep_implies_determined (Eqv.span_implies hx (single_coordinate_is_good 1 1))
      (by rw [identity_coeff_at_index]; exact depends_on_singleton_orthogonal_lift_decomposition _ _)
  refine renaming_disjoint_stabilizer_probabilistic_independence_bounds_3.identity_lift_in_equivalence_class hl (Finset.disjoint_singleton.2 fun h => ?_)
  exact absurd (congrArg Prod.snd h) (by change 2 * 0 ≠ 2 * 1; omega)

theorem independent_of_all.identity_lift_in_equivalence_class {y : W.M.F} (hy : independent_of_all p j y) (i : ℕ) : (mk_pair_via_embedding even_embedding (1 : transfer_structure_congruence p j) i).bounded_prime_predicate W y := by
  obtain ⟨I, hI, hA⟩ := hy
  change all_steps_in_complement_family W {trace_JAJA (p ^ (j + 1)) (even_embedding i)} ((t_pow_r_eq (p ^ (j + 1)) even_embedding 1)⁻¹ • y)
  rw [map_one, inv_one, one_smul]
  exact renaming_disjoint_stabilizer_probabilistic_independence_bounds_3.identity_lift_in_equivalence_class hI (Finset.disjoint_singleton_left.2 (hA _))

end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.sc_teichmuller_lift
