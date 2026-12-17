module

public import Proofs.independent_convolution_limit
public import Proofs.lift_decomposition_bounds

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.sc_butterfly_convolution
open _root_.entropy_decomposition_determinant _root_.entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space
variable {p : ℕ} [Fact p.Prime]

section admissible_data_probabilistic_independence_bounds
theorem linear_independent_two_vanishing_evals {d d' : finsupp_zmod_p p} {φ : complex_structure_matrix p} (hd : d ≠ 0) (h : φ d = 0) (h' : φ d' ≠ 0) :
    LinearIndependent (ZMod p) ![d, d'] := by
  refine LinearIndependent.pair_iff.2 fun s t e => ?_
  have e' := congrArg φ e
  simp [h, h'] at e'
  subst e'
  simp_all
theorem lapply_is_additive (a : ℕ) : is_nonzero_vanishing_eventually p (Finsupp.lapply a) := scaled_grid_lattice.lapply_is_additive a
variable {M : finite_strict_complete_distance.{0} (positive_valuation_set p)} (B : admissible_data_probabilistic_independence_bounds p M) {γ γ' δ : ℝ → ℝ≥0} (hγ : measurable_bdd_above_on_Ico p γ)
  (hγ' : measurable_bdd_above_on_Ico p γ') {d d' : finsupp_zmod_p p} {φ φ' : complex_structure_matrix p} (hφ : is_nonzero_vanishing_eventually p φ) (hφ' : is_nonzero_vanishing_eventually p φ')
include hγ hγ' hφ hφ'
theorem butterfly_exchange_law (h₁ : φ d ≠ 0) (h₂ : φ' d' ≠ 0) (h₃ : φ' d = 0) {k k' : M.F} (hk : B.is_orthogonal_to_span k)
    (hk' : B.is_orthogonal_to_span k') :
    (k ⊞₂ B.F γ d) ⊞₂ (k' ⊞₂ B.F γ' d') = (k ⊞₂ k') ⊞₂ (B.F γ d ⊞₂ B.F γ' d') := by
  have hd : d ≠ 0 := fun e => h₁ (by rw [e, map_zero])
  have o := B.weight_inverse_exists hγ' hφ' h₂
  have K := (sublevel_set_is_closed_cone B.val_eq_M_val o).cone
  have local_system_index_fintype : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (B.F γ' d') (B.H γ' φ') (B.F γ d) := (o.bilinear_form_tau_equivalence _).2 (by
    rw [B.f_f_indep_zero hγ hγ' (linear_independent_two_vanishing_evals hd h₃ h₂), B.f_h_vanishing_zero hγ hγ' hφ' hd h₃, add_zero])
  have ceil_t_pow := (hk.is_orthogonal_to_span_generalized hγ').2.2 d' φ' hφ' h₂
  have nonneg_kk := (hk'.is_orthogonal_to_span_generalized hγ').2.2 d' φ' hφ' h₂
  rw [← o.smooth_add_assoc (K.box _ ceil_t_pow _ local_system_index_fintype) nonneg_kk, op_commutativity (k ⊞₂ _) k', ← (B.weight_inverse_exists hγ hφ h₁).smooth_add_assoc
    ((hk'.is_orthogonal_to_span_generalized hγ).2.2 d φ hφ h₁) ((hk.is_orthogonal_to_span_generalized hγ).2.2 d φ hφ h₁), op_commutativity k' k,
    o.smooth_add_assoc (K.box _ ceil_t_pow _ nonneg_kk) local_system_index_fintype]
theorem integral_bound_by_butterfly (hδ : measurable_bdd_above_on_Ico p δ) (le : δ ≤ γ) (le' : δ ≤ γ') (h₁ : φ d = 1) (h₂ : φ d' = 0)
    (h₃ : φ' d = 0) (h₄ : φ' d' = 1) :
    ∫ μ, (δ μ * δ μ : ℝ) ∂B.m ≤ fin_sum_inclusion (B.F δ d) (B.F γ d' ⊞₂ B.F γ' (d + d')) := by
  have ha := hγ.sub_2 hδ.1
  have hb := hγ'.sub_2 hδ.1
  have hd : d ≠ 0 := fun e => by simp [e] at h₁
  have li := linear_independent_two_vanishing_evals hd h₃ (show φ' d' ≠ 0 by simp [h₄])
  have h_independence_3 := linear_independent_two_vanishing_evals (d' := d + d') hd h₃ (by simp [h₃, h₄])
  have hψ : ∀ α, is_nonzero_vanishing_eventually p (![φ, φ' - φ] α) := fun α => by
    fin_cases α
    · exact hφ
    · refine ⟨fun e => by simpa [h₂, h₄] using LinearMap.congr_fun e d', ?_⟩
      filter_upwards [hφ.2, hφ'.2] with n e e'
      simp [e, e']
  obtain ⟨𝒦, flat, mem, -⟩ := B.flat_commutes_with_sumSumSumComm ![d + d', d'] ![φ, φ' - φ] hψ fun α β => by
    fin_cases α <;> fin_cases β <;> simp [h₁, h₂, h₃, h₄]
  have m₀ : ∀ ε, measurable_bdd_above_on_Ico p ε → B.F ε (d + d') ∈ 𝒦 := fun ε hε => (mem ε 0 hε).1
  have m₁ : ∀ ε, measurable_bdd_above_on_Ico p ε → B.F ε d' ∈ 𝒦 := fun ε hε => (mem ε 1 hε).1
  have s : ∀ ε, δ ≤ ε → ε = δ + (ε - δ) := fun ε le => (add_tsub_cancel_of_le le).symm
  rw [s γ le, s γ' le']
  rw [B.f_map_add hδ ha (show d' ≠ 0 from li.ne_zero 1),
    B.f_map_add hδ hb (show d + d' ≠ 0 from h_independence_3.ne_zero 1),
    sc_butterfly_convolution.parallelogram_law_multilinear_form_constructions flat (m₁ δ hδ) (m₁ _ ha) (m₀ δ hδ) (m₀ _ hb), op_commutativity (B.F δ d'),
    B.f_add_indep_swap hδ li]
  refine le_trans ?_ ((add_le_add (additive_pairing _ _ _) (additive_pairing _ _ _)).trans (additive_pairing _ _ _))
  rw [B.f_f_inner_product hδ hδ hd, B.f_f_indep_zero hδ hδ li, B.f_f_indep_zero hδ ha li, B.f_f_indep_zero hδ hb h_independence_3]
  simp
end admissible_data_probabilistic_independence_bounds

variable {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {j : ℕ}
theorem coeff_of_single (m : ℕ) : reduce_mod_p_probabilistic_independence_bounds_3 (single_finsupp_probabilistic_independence_bounds m : localization_at_prime_derivation_existence_localization p j) = Finsupp.single m 1 := scaled_grid_lattice.coeff_of_single m
theorem coeff_map_additive (a b : localization_at_prime_derivation_existence_localization p j) : reduce_mod_p_probabilistic_independence_bounds_3 (a + b) = reduce_mod_p_probabilistic_independence_bounds_3 a + reduce_mod_p_probabilistic_independence_bounds_3 b := scaled_grid_lattice.coeff_map_additive a b
theorem teichmuller_nonzero (m : ℕ) : reduce_mod_p_probabilistic_independence_bounds_3 (single_finsupp_probabilistic_independence_bounds m : localization_at_prime_derivation_existence_localization p j) ≠ 0 := digit_extraction_teichmuller_units.teichmuller_nonzero m
theorem on_multilinear_form_constructions : independent_sequence fun m => lift_to_zmod_p_pow (single_finsupp_probabilistic_independence_bounds m : localization_at_prime_derivation_existence_localization p j) := fun _ _ _ i => independent_family_from_embedding_probabilistic_independence_bounds_3 1 i
theorem exists_g_with_prescribed_values {m : ℕ} (hm : m ≠ 0) :
    ∃ g : transfer_structure_congruence p j, apply_group_element_at_index g 0 = single_finsupp_probabilistic_independence_bounds 0 + single_finsupp_probabilistic_independence_bounds m ∧ apply_group_element_at_index g m = single_finsupp_probabilistic_independence_bounds m := by
  have e : (fun i => reduce_mod_p_probabilistic_independence_bounds_3 (![single_finsupp_probabilistic_independence_bounds 0 + single_finsupp_probabilistic_independence_bounds m, single_finsupp_probabilistic_independence_bounds m] i : localization_at_prime_derivation_existence_localization p j)) =
      ![Finsupp.single 0 1 + Finsupp.single m 1, Finsupp.single m 1] := by
    funext i
    fin_cases i <;> simp [coeff_map_additive, coeff_of_single]
  obtain ⟨g, hg⟩ := exists_extension_mod_p_pow ![single_finsupp_probabilistic_independence_bounds 0 + single_finsupp_probabilistic_independence_bounds m, single_finsupp_probabilistic_independence_bounds m]
    (e ▸ linear_independent_two_vanishing_evals (φ := Finsupp.lapply m - Finsupp.lapply 0)
      (fun h => by simpa [hm, hm.symm] using DFunLike.congr_fun h 0) (by simp [hm, hm.symm])
      (by simp [hm, hm.symm]))
    ⟨![0, m], fun a b e => by fin_cases a <;> fin_cases b <;> simp_all [eq_comm]⟩
  exact ⟨g, hg 0, hg 1⟩
private theorem span_equality_via_g (g : transfer_structure_congruence p j) {m : ℕ} (g₀ : apply_group_element_at_index g 0 = single_finsupp_probabilistic_independence_bounds 0 + single_finsupp_probabilistic_independence_bounds m) (gl_int_to_matrix_R : apply_group_element_at_index g m = single_finsupp_probabilistic_independence_bounds m) :
    Submodule.span (ZMod (p ^ (j + 1))) (apply_group_element_at_index g '' ({0, m} : Finset ℕ)) =
      Submodule.span (ZMod (p ^ (j + 1))) (apply_group_element_at_index 1 '' ({0, m} : Finset ℕ)) := by
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton, g₀,
    gl_int_to_matrix_R, scaled_grid_lattice.identity_coeff_at_index]
  refine Submodule.span_eq_span ?_ ?_ <;> rintro v (rfl | rfl) <;>
    rw [SetLike.mem_coe, Submodule.mem_span_pair]
  exacts [⟨1, 1, by simp⟩, ⟨0, 1, by simp⟩, ⟨1, -1, by simp⟩, ⟨0, 1, by simp⟩]
theorem butterfly_decomposition_two_point (g : transfer_structure_congruence p j) {a b : ℕ} (hab : a ≠ b) {s t : ℝ≥0} (hs : s ≠ 0) (ht : t ≠ 0) :
    mf_from_embedding_finsupp W even_embedding g (Finsupp.single a (s : ℝ) + Finsupp.single b (t : ℝ)) =
      s • gamma_condition W (lift_to_zmod_p_pow (apply_group_element_at_index g a)) ⊞₂ t • gamma_condition W (lift_to_zmod_p_pow (apply_group_element_at_index g b)) := by
  rw [mf_from_embedding_finsupp, digit_extraction_teichmuller_units.finsum_subset_pair_eq_add hab, (is_property_of_construction g a).top, (is_property_of_construction g b).top]
  · simp [digit_extraction_teichmuller_units.scaling_equals_nonneg_smul, Finsupp.single_apply, hab, hab.symm]
  · exact Finsupp.support_add.trans
      (Finset.union_subset_union Finsupp.support_single_subset Finsupp.support_single_subset)
  · intro i hi
    rw [Finsupp.notMem_support_iff.1 hi]
    exact (digit_extraction_teichmuller_units.scaling_equals_nonneg_smul _ _ 0).trans (normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3 _)
private theorem butterfly_scaling_monotone {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {w a b : M.F} {c ϱ : ℝ≥0}
    (le : c ≤ ϱ) (e : c • w ⊞₂ c • a = c • w ⊞₂ c • b) : ϱ • w ⊞₂ c • a = ϱ • w ⊞₂ c • b := by
  obtain ⟨δ, rfl⟩ := exists_add_of_le le
  have k : ∀ v, (c + δ) • w ⊞₂ c • v = (c • w ⊞₂ c • v) ⊞₂ δ • w := fun v => by
    rw [op_commutativity ((c + δ) • w), ← probabilistic_independence_bounds.add_smul_iterate, op_commutativity (c • v)]
  rw [k, k, e]
variable [W.IsDense] {D : dense_data_structure W} {η l : ℝ} {G : divisibility_structure W j} {O : valuation_lift_structure D η l G} (h : valid_params_probabilistic_independence_bounds p η l)
  (hG : good_function_structure_probabilistic_independence_bounds D η l j G) {c ϱ : ℝ≥0} {β : ℝ → ℝ≥0} {x : divisibility_structure W (j + 1)} (hx : O.Lift ϱ β x)
  {m : ℕ} (hm : m ≠ 0)
omit [W.IsDense] in
theorem scaled_is_equivalence (c : ℝ≥0) : Eqv fun E : saturation_set → ZMod (p ^ (j + 1)) => c • gamma_condition W E :=
  W_is_equiv.smul c
include h hG
theorem W_lift (g : transfer_structure_congruence p j) (i : ℕ) (c : ℝ≥0) :
    eventually_approximation_probabilistic_independence_bounds G g (Finsupp.single i c) (c • gamma_condition W (lift_to_zmod_p_pow (apply_group_element_at_index g i))) :=
  ((valuation_lift_structure.W_lift h hG g i).smul h hG c).congr h hG (congrArg _ (by simp))
include hx hm
theorem g_map_two_point_identity (hc : c ≠ 0) (le : c ≤ ϱ) :
    eventually_approximation_probabilistic_independence_bounds G 1 (Finsupp.single m (ϱ : ℝ) + Finsupp.single 0 (c : ℝ))
      (convolution_like_def c x (lift_to_zmod_p_pow (single_finsupp_probabilistic_independence_bounds 0)) (lift_to_zmod_p_pow (single_finsupp_probabilistic_independence_bounds m))) := by
  obtain ⟨g, g₀, gl_int_to_matrix_R⟩ := exists_g_with_prescribed_values (p := p) (j := j) hm
  have hu := (hx.lift_eval_on_single h hG g m).box h hG (W_lift h hG g 0 c)
  rw [gl_int_to_matrix_R, g₀, show lift_to_zmod_p_pow (single_finsupp_probabilistic_independence_bounds 0 + single_finsupp_probabilistic_independence_bounds m : localization_at_prime_derivation_existence_localization p j) = _ from binary_form_additive even_embedding _ _] at hu
  refine hu.congr h hG ?_
  have hb : ∀ i, (Finsupp.single 0 (c : ℝ) + Finsupp.single m (c : ℝ) : ℕ →₀ ℝ) i =
      if i ∈ ({0, m} : Finset ℕ) then (c : ℝ) else 0 := fun i => by
    by_cases h₀ : i = 0 <;> by_cases h₁ : i = m <;> simp_all [Finsupp.single_apply, eq_comm]
  have h_kernel_cond : ϱ ≠ 0 := (lt_of_lt_of_le (pos_iff_ne_zero.2 hc) le).ne'
  have key := lift_eq_of_span_eq h hG g 1 _ _ (span_equality_via_g g g₀ gl_int_to_matrix_R) c _ _ hb hb
  rw [butterfly_decomposition_two_point g (Ne.symm hm) hc hc, butterfly_decomposition_two_point 1 (Ne.symm hm) hc hc, g₀, gl_int_to_matrix_R, scaled_grid_lattice.identity_coeff_at_index,
    scaled_grid_lattice.identity_coeff_at_index] at key
  rw [butterfly_decomposition_two_point g hm h_kernel_cond hc, butterfly_decomposition_two_point 1 hm h_kernel_cond hc, g₀, gl_int_to_matrix_R, scaled_grid_lattice.identity_coeff_at_index, scaled_grid_lattice.identity_coeff_at_index]
  exact butterfly_scaling_monotone le ((op_commutativity _ _).trans (key.trans (op_commutativity _ _)))
theorem expansion_formula_multilinear_form_constructions (le : c ≤ ϱ) : O.to_onnf_abbrev (convolution_like_def c x (lift_to_zmod_p_pow (single_finsupp_probabilistic_independence_bounds 0)) (lift_to_zmod_p_pow (single_finsupp_probabilistic_independence_bounds m))) =
    ((ϱ • O.G' (single_finsupp_probabilistic_independence_bounds m) ⊞₂ c • O.G' (single_finsupp_probabilistic_independence_bounds 0)) ⊞₂ (O.Z.F β (Finsupp.single m 1) ⊞₂
      O.Z.F (fun _ => c) (Finsupp.single 0 1 + Finsupp.single m 1))) ⊞₂
        O.to_onnf_abbrev (c • has_relatively_compact_range D η l j (lift_to_zmod_p_pow (single_finsupp_probabilistic_independence_bounds 0 + single_finsupp_probabilistic_independence_bounds m))) := by
  obtain ⟨g, g₀, gl_int_to_matrix_R⟩ := exists_g_with_prescribed_values (p := p) (j := j) hm
  have b₀ : reduce_mod_p_probabilistic_independence_bounds_3 (apply_group_element_at_index g 0) = Finsupp.single 0 1 + Finsupp.single m 1 := by
    rw [g₀, coeff_map_additive, coeff_of_single, coeff_of_single]
  rw [← g₀, show convolution_like_def c x (lift_to_zmod_p_pow (single_finsupp_probabilistic_independence_bounds 0)) (lift_to_zmod_p_pow (single_finsupp_probabilistic_independence_bounds m)) = x (lift_to_zmod_p_pow (single_finsupp_probabilistic_independence_bounds m)) ⊞₂ c • gamma_condition W (lift_to_zmod_p_pow (apply_group_element_at_index g 0)) by
    rw [convolution_like_def, g₀, show lift_to_zmod_p_pow (single_finsupp_probabilistic_independence_bounds 0 + single_finsupp_probabilistic_independence_bounds m : localization_at_prime_derivation_existence_localization p j) = _ from binary_form_additive even_embedding _ _]]
  have hp := (show independent_sequence fun l => lift_to_zmod_p_pow (apply_group_element_at_index g l) from fun _ _ _ i => independent_family_from_embedding_probabilistic_independence_bounds_3 g i).pair_height_add
    (a := 0) (b := m) hm.symm
  simp only [gl_int_to_matrix_R] at hp
  have twisted_action : proper_analytic_action_data (lift_to_zmod_p_pow (apply_group_element_at_index g 0)) := joint_valid_implies_component_valid hp
  have n₀ := scaled_grid_lattice.endo_coeff_nonzero g 0
  have fix := (fixed_set_of_cocycle_nonempty_closed (X := W.M.F) (lift_to_zmod_p_pow (apply_group_element_at_index g 0))).1
  have ring_homomorphism_composition_special_vectors_and_weights := hx.lift_eval_on_single h hG g m
  have i₁ := valuation_lift_structure.G_up_lift h hG g m
  rw [gl_int_to_matrix_R] at ring_homomorphism_composition_special_vectors_and_weights i₁
  have residue_field_alg_inst : eventually_approximation_probabilistic_independence_bounds G g (Finsupp.single 0 (c : ℝ)) (c • lift_one_plus G (lift_to_zmod_p_pow (apply_group_element_at_index g 0))) :=
    (((O.lift_one_one h hG).lift_eval_on_single h hG g 0).smul h hG c).congr h hG (congrArg _ (by simp))
  have A := (pythagorean_indep_families (joint_valid_implies_independent hp) (((hG.transform_G_has_property h).valid_implies_well_formed _ twisted_action).smul c)
    (((hG.modified_gauss_sum_property_global h).valid_implies_well_formed _ twisted_action).smul c)
    (by rw [← box_equivariant, hG.transform_G_decomposition h twisted_action]; exact (loc_implies_of_construction twisted_action.1).smul c)
    (fix.smul c _ ((hG.transform_G_has_property h).eqv.span_implies twisted_action)) (fix.smul c _ ((hG.modified_gauss_sum_property_global h).eqv.span_implies twisted_action))
    (hx.Z_is_equivalence.eqv.span_implies (pairwise_indep_proj_right hp)) (fixed_set_of_cocycle_nonempty_closed (X := W.M.F) _).1.zero).2.2
  rw [op_zero_right, op_zero_right, ← box_equivariant, hG.transform_G_decomposition h twisted_action, op_commutativity (c • lift_one_plus G (lift_to_zmod_p_pow (apply_group_element_at_index g 0))),
    op_commutativity (c • gamma_condition W (lift_to_zmod_p_pow (apply_group_element_at_index g 0)))] at A
  have hV := span_equality_implies_invariant_equality h hG g 1 {0, m} {0, m} (span_equality_via_g g g₀ gl_int_to_matrix_R)
  simp only [lift_to_module_element, sc_butterfly_convolution.finsum_pair_eq_add (Ne.symm hm), gl_int_to_matrix_R, scaled_grid_lattice.identity_coeff_at_index] at hV
  have h_lift_property_3 := (O.O_map_add h hG ring_homomorphism_composition_special_vectors_and_weights.lift_zero_mem residue_field_alg_inst.lift_zero_mem).trans (by
    rw [hx.lift_eval_on_atom h hG (teichmuller_nonzero m), coeff_of_single,
      ((O.lift_one_one h hG).smul h hG c).lift_eval_on_atom h hG n₀, mul_one,
      show c • (1 : ℝ → ℝ≥0) = fun _ => c from funext fun _ => by simp, b₀])
  have cone := O.Z.orthogonal_set_is_nonempty.cone
  refine (congrArg O.to_onnf_abbrev A.symm).trans ((O.T.additive_inner_product_preserves_metric_and_group ?_).2.trans ?_)
  · filter_upwards [ring_homomorphism_composition_special_vectors_and_weights.box h hG (W_lift h hG g 0 c), ring_homomorphism_composition_special_vectors_and_weights.box h hG residue_field_alg_inst, scaled_grid_lattice.eventually_valuation_vanishes h hG g 0]
      with n e₁ e₂ e₃
    rw [A, e₁.2, ← e₂.2, inner_smul_right_normed_cone_structure, e₃, mul_zero, add_zero]
  show O.to_onnf_abbrev _ ⊞₂ O.to_onnf_abbrev _ = _
  exact congrArg (· ⊞₂ _) (h_lift_property_3.trans ((butterfly_exchange_law O.Z hx.is_orthogonal_to_span_generalized (measurable_bdd_above_on_Ico.const c) (lapply_is_additive m)
    (lapply_is_additive 0) (d := Finsupp.single m 1) (d' := Finsupp.single 0 1 + Finsupp.single m 1)
    (by simp) (by simp [hm]) (by simp [hm]) (cone.smul ϱ _ (O.Z_property_of_G_prime h hG (teichmuller_nonzero m)))
    (cone.smul c _ (O.Z_property_of_G_prime h hG n₀))).trans (congrArg (· ⊞₂ _)
    (butterfly_scaling_monotone (w := O.G' (single_finsupp_probabilistic_independence_bounds m)) (a := O.G' (apply_group_element_at_index g 0)) (b := O.G' (single_finsupp_probabilistic_independence_bounds 0))
      le ((box_equivariant c _ _).symm.trans ((congrArg (c • ·)
      ((O.O_map_add h hG i₁.lift_zero_mem (valuation_lift_structure.G_up_lift h hG g 0).lift_zero_mem).symm.trans ((congrArg O.to_onnf_abbrev
        ((op_commutativity _ _).trans (hV.trans (op_commutativity _ _)))).trans
        (O.O_map_add h hG (valuation_lift_structure.G_up_lift h hG 1 m).lift_zero_mem (valuation_lift_structure.G_up_lift h hG 1 0).lift_zero_mem)))).trans
      (box_equivariant c _ _)))))))
omit hx hm in
theorem G_prime_squared_equals_j_times_eta (m : ℕ) : p_adic_norm_formula (O.G' (single_finsupp_probabilistic_independence_bounds m)) ^ 2 = j * log_ratio_expr η := by
  rw [← norm_sq_eq_sq_norm]
  exact O.g_prime_self_inner_product h hG 1 m
theorem indicator_energy_bound (le : c ≤ ϱ) :
    c * c * (j * log_ratio_expr η) + ∫ μ, (((fun _ => c) ⊓ β) μ * ((fun _ => c) ⊓ β) μ : ℝ) ∂O.Z.m ≤
      fin_sum_inclusion (O.to_onnf_abbrev (convolution_like_def c x (lift_to_zmod_p_pow (single_finsupp_probabilistic_independence_bounds 0)) (lift_to_zmod_p_pow (single_finsupp_probabilistic_independence_bounds m))))
        (c • O.G' (single_finsupp_probabilistic_independence_bounds 0) ⊞₂ O.Z.F ((fun _ => c) ⊓ β) (Finsupp.single 0 1)) := by
  have hδ := (measurable_bdd_above_on_Ico.const (p := p) c).min hx.is_orthogonal_to_span_generalized.1
  have three_div_sqrt_t := (on_multilinear_form_constructions (p := p) (j := j)).pair_height_add hm.symm
  have h_finrank_le_s : proper_analytic_action_data (probabilistic_independence_bounds.pair_height_add (lift_to_zmod_p_pow (single_finsupp_probabilistic_independence_bounds 0 : localization_at_prime_derivation_existence_localization p j)) (lift_to_zmod_p_pow (single_finsupp_probabilistic_independence_bounds 0 + single_finsupp_probabilistic_independence_bounds m : localization_at_prime_derivation_existence_localization p j))) := by
    rw [show lift_to_zmod_p_pow (single_finsupp_probabilistic_independence_bounds 0 + single_finsupp_probabilistic_independence_bounds m : localization_at_prime_derivation_existence_localization p j) = _ from binary_form_additive even_embedding _ _]
    exact pairwise_indep_sum three_div_sqrt_t
  have norm_squared_bound := (O.lift_one_zero_up_succ h hG).Z_is_equivalence
  have const_in_poly_filtration := (fixed_set_of_cocycle_nonempty_closed (X := W.M.F) _).1.smul c _ ((hG.modified_gauss_sum_property_global h).eqv.span_implies (pairwise_indep_proj_right h_finrank_le_s))
  have k₀ := O.Z_property_of_G_prime h hG (teichmuller_nonzero 0)
  have cone := O.Z.orthogonal_set_is_nonempty.cone
  have g_in_v := additive_pairing (O.G' (single_finsupp_probabilistic_independence_bounds 0)) (ϱ • O.G' (single_finsupp_probabilistic_independence_bounds m)) (c • O.G' (single_finsupp_probabilistic_independence_bounds 0))
  rw [inner_smul_right_normed_cone_structure, inner_smul_right_normed_cone_structure, norm_sq_eq_sq_norm, G_prime_squared_equals_j_times_eta h hG] at g_in_v
  have seq_toM := additive_pairing (O.G' (single_finsupp_probabilistic_independence_bounds 0)) (O.Z.F β (Finsupp.single m 1))
    (O.Z.F (fun _ => c) (Finsupp.single 0 1 + Finsupp.single m 1))
  rw [(k₀.is_orthogonal_to_span_generalized hx.is_orthogonal_to_span_generalized).1 _ (by simp), (k₀.is_orthogonal_to_span_generalized (measurable_bdd_above_on_Ico.const c)).1 _ fun e => by
    simpa [hm.symm] using DFunLike.congr_fun e 0] at seq_toM
  have inverse_and_lift_in_subring := mul_nonneg ϱ.coe_nonneg ((inner_indep_families_zero (joint_valid_implies_independent three_div_sqrt_t) (norm_squared_bound.valid_implies_well_formed _ (joint_valid_implies_component_valid three_div_sqrt_t))
    (norm_squared_bound.eqv.span_implies (joint_valid_implies_component_valid three_div_sqrt_t)) (norm_squared_bound.eqv.span_implies (pairwise_indep_proj_right three_div_sqrt_t))).ge.trans (O.bilinear_form_monotone_under_O _ _))
  have gap_expression := (inner_indep_families_zero (joint_valid_implies_independent h_finrank_le_s) (norm_squared_bound.valid_implies_well_formed _ (joint_valid_implies_component_valid h_finrank_le_s)) (norm_squared_bound.eqv.span_implies (joint_valid_implies_component_valid h_finrank_le_s))
    const_in_poly_filtration).ge.trans (O.bilinear_form_monotone_under_O _ _)
  have h_z_in_v := ((cone.box _ (cone.smul ϱ _ (O.Z_property_of_G_prime h hG (teichmuller_nonzero m))) _
    (cone.smul c _ k₀)).is_orthogonal_to_span_generalized hδ).1 (Finsupp.single 0 1) (by simp)
  rw [hermitian_trace_form_symmetric] at h_z_in_v
  have x_param_var := integral_bound_by_butterfly O.Z hx.is_orthogonal_to_span_generalized (measurable_bdd_above_on_Ico.const c) (lapply_is_additive 0) (lapply_is_additive m) hδ
    inf_le_right inf_le_left (d := Finsupp.single 0 1) (d' := Finsupp.single m 1) (by simp)
    (by simp [hm.symm]) (by simp [hm]) (by simp)
  have complex_exponential_at_rational := O.to_nat_primrec h hG hδ (const_in_poly_filtration.mono (Z' := coordinate_projection_probabilistic_independence_bounds (character_set_range _ even_embedding _)) fun _ _ e =>
    eval_depends_on_finite_support even_embedding (Finset.subset_range_sup_succ _) fun n hn => congrFun e ⟨n, hn⟩)
    (by simp : (Finsupp.single 0 1 : finsupp_zmod_p p) ≠ 0)
  rw [expansion_formula_multilinear_form_constructions h hG hx hm le]
  refine le_trans ?_ (additive_pairing _ _ _)
  rw [inner_smul_right_normed_cone_structure, hermitian_trace_form_symmetric _ (O.G' _), hermitian_trace_form_symmetric _ (O.Z.F _ _), mul_assoc]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ c.2) ?_ <;>
    refine le_trans ?_ ((add_le_add (additive_pairing _ _ _) le_rfl).trans (additive_pairing _ _ _)) <;> linarith
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.sc_butterfly_convolution
