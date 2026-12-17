module

public import Proofs.dense_module_evaluation_2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
set_option linter.dupNamespace false
set_option linter.unusedSectionVars false
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space dense_module_embedding
variable {p : ℕ} [Fact p.Prime]

structure dense_data_structure (W : alg_closure_zmod_p_probabilistic_independence_bounds p) where
  convolution_identity_D : (ℝ → ℝ≥0) → (product_finite_type → ZMod p) → W.M.F
  eqv : ∀ γ, measurable_bdd_above_condition p γ → Eqv (convolution_identity_D γ)
  m : Measure ℝ
  B : (ℕ ↪ ℕ) → admissible_data_probabilistic_independence_bounds p W.M
  commutator_identity_algebraic_group_decomposition : ∀ ι, (B ι).m = m
  link : ∀ ι γ d, measurable_bdd_above_condition p γ → d ≠ 0 → (B ι).F γ d = convolution_identity_D γ (submodule_x p ι d)
  one : ∀ e, uniform_random_variable e → convolution_identity_D 1 e = kernel_quotient_path_construction W e
  support_truncation : ∀ ι φ i, (∀ l, i ≤ l → φ (Finsupp.single l 1) = 0) → φ ≠ 0 →
    (B ι).H 1 φ = kernel_quotient_path_construction W (dual_element_construction ι i φ) ⊞₂ indexed_module_construction W (variable_set_upto_n p ι i)

private theorem exists_equiv_between_good_vectors {Γ : Type} [Fintype Γ] {E E' : product_finite_type → Γ} (h : uniform_random_variable E) (h' : uniform_random_variable E') :
    ∃ g : equiv_relabeling_as_monodromy_matrix, loc_rename g E = E' := conj' h.1 h'.1 fun c => (h.2 c).trans (h'.2 c).symm
private theorem e_ne_zero_x (l : ℕ) : e p l ≠ 0 := Finsupp.single_ne_zero.2 one_ne_zero

variable {W : alg_closure_zmod_p_probabilistic_independence_bounds p}
theorem exp_tower_bound [W.IsDense] : Nonempty (dense_data_structure W) := ⟨{
  convolution_identity_D γ := transport_point_along_coloring (submodule_x p (.refl ℕ) (e p 0)) ((filtration_yields_object W (.refl ℕ)).F γ (e p 0))
  eqv _ hγ := (equiv_and_proj_fixed_point (nonzero_divisor_has_property (e_ne_zero_x 0)) (F_valuation_bound hγ (e_ne_zero_x 0))).1
  m := (filtration_yields_object W (.refl ℕ)).m
  B := filtration_yields_object W
  commutator_identity_algebraic_group_decomposition ι := m_invariant_under_embedding_dense_module_evaluation_2 W ι _
  link ι _ _ hγ hd := F_transfer_between_embeddings hγ _ ι hd
  one E hE := by
    obtain ⟨g, rfl⟩ := exists_equiv_between_good_vectors (nonzero_divisor_has_property (ι := .refl ℕ) (e_ne_zero_x 0)) hE
    rw [satisfies_eval_eq_smul (F_valuation_bound one_is_unit_mod_p (e_ne_zero_x 0)), F_at_one_eval (e_ne_zero_x 0), group_action_on g (eval_is_loc _)]
  support_truncation _ _ _ h h₀ := H_at_one_eval h₀ (vanishes_outside_range_iff_dense_module_evaluation_2.2 h) }⟩

namespace dense_data_structure
variable [W.IsDense] (D : dense_data_structure W) {γ γ' : ℝ → ℝ≥0} (hγ : measurable_bdd_above_condition p γ) (hγ' : measurable_bdd_above_condition p γ')
  {e e' : product_finite_type → ZMod p}

section height_bound_specialization
variable {ι : ℕ ↪ ℕ}
omit [W.IsDense] in
private theorem move_F_link (ι : ℕ ↪ ℕ) (g : equiv_relabeling_as_monodromy_matrix) (hγ : measurable_bdd_above_condition p γ) {d : finsupp_zmod_p p} (hd : d ≠ 0) :
    ((D.B ι).move g).F γ d = D.convolution_identity_D γ (loc_rename g (submodule_x p ι d)) := by
  rw [admissible_data_probabilistic_independence_bounds.move_f_eq_smul, D.link ι γ d hγ hd, D.eqv γ hγ g _ (nonzero_divisor_has_property hd)]
omit [W.IsDense] in
private theorem exists_B_matching_F (he : uniform_random_variable e) : ∃ B : admissible_data_probabilistic_independence_bounds p W.M, B.m = D.m ∧ ∀ {γ}, measurable_bdd_above_condition p γ →
    D.convolution_identity_D γ e = B.F γ (entropy_decomposition_determinant.probabilistic_independence_bounds.e p 0) := by
  obtain ⟨g, rfl⟩ := exists_equiv_between_good_vectors (nonzero_divisor_has_property (ι := .refl ℕ) (e_ne_zero_x 0)) he
  exact ⟨(D.B _).move g, D.commutator_identity_algebraic_group_decomposition _, fun hγ => (D.move_F_link _ g hγ (e_ne_zero_x 0)).symm⟩
omit [W.IsDense] in
private theorem H_one_eq_X {φ : monic_homogeneous_degree_condition p} (h₀ : φ ≠ 0) {n : ℕ} (hn : bounded_support_step (Finset.range n) φ) :
    (D.B ι).H 1 φ = build_module_element W ι (Finset.range n) φ := D.support_truncation ι φ n (vanishes_outside_range_iff_dense_module_evaluation_2.1 hn) h₀

private theorem from_finset {I : Finset pair_index_type_entropy_decomposition_determinant} (hI : ∀ l, index_shift_fn p (ι l) ∉ I) {y : W.M.F} (hy : renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 I y) :
    (D.B ι).is_invariant y := by
  refine (D.B ι).nonneg_pairing_implies_invariant (fun d hd => ?_) fun φ hφ => ?_
  · rw [D.link ι 1 d one_is_unit_mod_p hd, D.one _ (nonzero_divisor_has_property hd), dist_symm_normed_cone_structure, inner_prod_disjoint_supports (disjoint_from_avoiding_set fun l _ => hI l)
      (loc_implies_of_map (eval_is_loc d)) (support_subset_divisibility subset_rfl) hy]
  · obtain ⟨n, hn⟩ := (eventually_all_ranges hφ).exists
    rw [D.H_one_eq_X hφ.1 hn, dist_symm_normed_cone_structure,
      inner_prod_disjoint_supports (disjoint_from_avoiding_set fun l _ => hI l) (is_integral_dense_module_evaluation _ φ) (divisibility_dense_module_evaluation _ φ) hy]
private theorem from_quadratic_form_energy_orthogonality (ι : ℕ ↪ ℕ) {y : W.M.F} (hy : pointwise_stabilizer y) : (D.B ι).is_invariant y :=
  D.from_finset (I := ∅) (by simp) fun g _ _ _ => hy g

private def one_point_coords {σ : Type} [Fintype σ] (i : σ ↪ ℕ) : (σ → ZMod p) →ₗ[ZMod p] finsupp_zmod_p p :=
  Fintype.linearCombination (ZMod p) fun α => Finsupp.single (i α) 1
end height_bound_specialization

private theorem ae_mem_Ico_one_p : ∀ᵐ μ ∂D.m, μ ∈ Set.Ico (1 : ℝ) p := by
  rw [← D.commutator_identity_algebraic_group_decomposition (.refl ℕ)]
  exact (D.B _).complement_Ico_measure_zero

include hγ
theorem Z_equiv : eqv_and_measurable_structure (D.convolution_identity_D γ) := ⟨D.eqv γ hγ, fun E hE => by
  obtain ⟨g, rfl⟩ := exists_equiv_between_good_vectors (nonzero_divisor_has_property (ι := .refl ℕ) (e_ne_zero_x 0)) hE
  rw [← D.move_F_link _ g hγ (e_ne_zero_x 0), admissible_data_probabilistic_independence_bounds.move_f_eq_smul]
  refine is_nonpositive_on_special_set.g (fun y hy => ?_) g
  rw [dist_symm_normed_cone_structure, ((D.from_quadratic_form_energy_orthogonality _ hy).invariant_extends_to_all_levels hγ).1 _ (e_ne_zero_x 0)]⟩
theorem stdBasis_2 (he : uniform_random_variable e) {c : ZMod p} (hc : c ≠ 0) : D.convolution_identity_D γ (fun ω => c * e ω) = D.convolution_identity_D γ e := by
  obtain ⟨g, rfl⟩ := exists_equiv_between_good_vectors (nonzero_divisor_has_property (ι := .refl ℕ) (e_ne_zero_x 0)) he
  rw [← D.move_F_link _ g hγ (e_ne_zero_x 0), ← admissible_data_probabilistic_independence_bounds.F_zmod_smul_invariant _ hγ hc, D.move_F_link _ g hγ (smul_ne_zero hc (e_ne_zero_x 0)), eval_smul_probabilistic_independence_bounds_2]
  rfl
theorem smul (he : uniform_random_variable e) (c : ℝ≥0) : D.convolution_identity_D (c • γ) e = c • D.convolution_identity_D γ e := by
  obtain ⟨B, -, hB⟩ := D.exists_B_matching_F he
  rw [hB hγ, hB (hγ.smul c), B.F_nnreal_smul hγ c (e_ne_zero_x 0)]
section Two
include hγ'
theorem add (he : uniform_random_variable e) : D.convolution_identity_D (γ + γ') e = D.convolution_identity_D γ e ⊞₂ D.convolution_identity_D γ' e := by
  obtain ⟨B, -, hB⟩ := D.exists_B_matching_F he
  rw [hB hγ, hB hγ', hB (hγ.add hγ'), B.indicator_add_union hγ hγ' (e_ne_zero_x 0)]
theorem up_n_eq_low_iff (he : uniform_random_variable e) : inner_product_form (D.convolution_identity_D γ e) (D.convolution_identity_D γ' e) = ∫ μ, (γ μ * γ' μ : ℝ) ∂D.m := by
  obtain ⟨B, hm, hB⟩ := D.exists_B_matching_F he
  rw [hB hγ, hB hγ', B.f_f_invariant_under_relation hγ hγ' (e_ne_zero_x 0), hm]
theorem congr (he : uniform_random_variable e) (h : γ =ᵐ[D.m] γ') : D.convolution_identity_D γ e = D.convolution_identity_D γ' e := by
  obtain ⟨B, hm, hB⟩ := D.exists_B_matching_F he
  rw [hB hγ, hB hγ', B.f_well_defined_ae hγ hγ' (hm ▸ h) (e_ne_zero_x 0)]
omit hγ' in
private theorem nat_le_two_pow_power_of_two_bounds : Le (D.convolution_identity_D γ) (D.convolution_identity_D γ) := fun E E' hE => by
  obtain ⟨g, hg⟩ := exists_equiv_between_good_vectors (indep_pair_join_finite (ι := .refl ℕ) linear_independent_two_basis_vectors) hE
  obtain ⟨rfl, rfl⟩ : loc_rename g (submodule_x p (.refl ℕ) (entropy_decomposition_determinant.probabilistic_independence_bounds.e p 0)) = E ∧ loc_rename g (submodule_x p (.refl ℕ) (entropy_decomposition_determinant.probabilistic_independence_bounds.e p 1)) = E' :=
    ⟨congrArg (Prod.fst ∘ ·) hg, congrArg (Prod.snd ∘ ·) hg⟩
  have ne : entropy_decomposition_determinant.probabilistic_independence_bounds.e p 0 + entropy_decomposition_determinant.probabilistic_independence_bounds.e p 1 ≠ 0 := fun h => by simpa [entropy_decomposition_determinant.probabilistic_independence_bounds.e] using DFunLike.congr_fun h 0
  have := ((D.B (.refl ℕ)).move g).f_add_d_shifts_under_independent_pair hγ linear_independent_two_basis_vectors
  rwa [D.move_F_link _ g hγ (e_ne_zero_x 0), D.move_F_link _ g hγ (e_ne_zero_x 1), D.move_F_link _ g hγ ne, eval_poly_add_gl2_transform_polynomials] at this
private theorem integral_add_of_le (he : uniform_random_variable e) (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ ≤ γ' μ) :
    D.convolution_identity_D γ e ⊞₂ D.convolution_identity_D (γ' - γ) e = D.convolution_identity_D γ' e := by
  rw [← D.add hγ (hγ'.sub_2 hγ.1) he]
  exact D.congr (hγ.add (hγ'.sub_2 hγ.1)) hγ' he (D.ae_mem_Ico_one_p.mono fun μ hμ => add_tsub_cancel_of_le (h μ hμ))
theorem le (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ ≤ γ' μ) : Le (D.convolution_identity_D γ) (D.convolution_identity_D γ') := by
  refine correlated_preserves_order.2 (approx_iff_eventwise.2 fun E' h_k_exists => ?_)
  rw [← D.integral_add_of_le hγ hγ' h_k_exists h]
  exact approximate_independence_bound.box (D.Z_equiv hγ) ((D.eqv γ hγ).holds_operator_norm_indicator_properties h_k_exists) ((D.eqv _ (hγ'.sub_2 hγ.1)).holds_operator_norm_indicator_properties h_k_exists)
    (approx_iff_eventwise.1 (correlated_preserves_order.1 (D.nat_le_two_pow_power_of_two_bounds hγ)) E' h_k_exists)
end Two
theorem top_val (he : uniform_random_variable e) : inner_product_form (kernel_quotient_path_construction W e) (D.convolution_identity_D γ e) = ∫ μ, (γ μ : ℝ) ∂D.m := by
  simpa [D.one e he] using D.up_n_eq_low_iff one_is_unit_mod_p hγ he
omit hγ in
private theorem integral_const_2 (he : uniform_random_variable e) (ϱ : ℝ≥0) : D.convolution_identity_D (fun _ => ϱ) e = ϱ • kernel_quotient_path_construction W e := by
  rw [← D.one e he, ← D.smul one_is_unit_mod_p he]
  exact congrArg (D.convolution_identity_D · e) (funext fun _ => (mul_one ϱ).symm)
theorem G_le_W {ϱ : ℝ≥0} (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ ≤ ϱ) : Le (D.convolution_identity_D γ) fun e => ϱ • kernel_quotient_path_construction W e := fun E E' hE => by
  beta_reduce
  rw [← D.integral_const_2 (indep_pair_iff_probabilistic_independence_bounds_2.1 hE).2.1]
  exact D.le hγ (.const ϱ) h E E' hE
omit hγ
theorem zero_2 (he : uniform_random_variable e) : D.convolution_identity_D 0 e = 0 := (D.integral_const_2 he 0).trans (normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_2 _)
theorem measure_properties_quadratic_form_energy_orthogonality_2 : IsFiniteMeasure D.m ∧ D.m (Set.Ico 1 (p : ℝ))ᶜ = 0 ∧ D.m.real Set.univ = Real.log p := by
  have he := nonzero_divisor_has_property (ι := .refl ℕ) (e_ne_zero_x (p := p) 0)
  have mass := D.top_val one_is_unit_mod_p he
  rw [D.one _ he, inner_self_eq_norm_sq_normed_cone_structure_2, gaussian_variance_eq_entropy he.1, he.H, ZMod.card] at mass
  exact ⟨D.commutator_identity_algebraic_group_decomposition (.refl ℕ) ▸ inferInstance, D.ae_mem_Ico_one_p, by simpa using mass.symm⟩

private theorem finsum_smul_distrib_probabilistic_independence_bounds {σ : Type} (s : Finset σ) (u : σ → W.M.F) (c : ℝ≥0) :
    c • box_finset_sum s u = box_finset_sum s fun α => c • u α := by
  unfold box_finset_sum
  induction s.toList with
  | nil => exact normed_smul_metric_space.norm_smul_zero c
  | cons a l ih => exact (smul_sup_x c (u a) _).trans (congrArg _ ih)
private theorem finsum_eq_zero_of_all_zero_probabilistic_independence_bounds {σ : Type} {s : Finset σ} {u : σ → W.M.F} (h : ∀ α ∈ s, u α = 0) : box_finset_sum s u = 0 := by
  rw [← normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_2 (box_finset_sum s u), finsum_smul_distrib_probabilistic_independence_bounds, box_finset_sum, box_finset_sum]
  exact congrArg _ (List.map_congr_left fun α hα => by rw [h α (Finset.mem_toList.1 hα), normed_smul_metric_space.norm_smul_zero])
private theorem finsum_single_eq {σ : Type} [Fintype σ] [DecidableEq σ] {u : σ → W.M.F} {α : σ} (h : ∀ β ≠ α, u β = 0) :
    box_finset_sum Finset.univ u = u α := by
  rw [← Finset.insert_erase (Finset.mem_univ α), finset_barycenter_insert (cone_span_is_submonoid (u α) 0) (Finset.notMem_erase α _),
    finsum_eq_zero_of_all_zero_probabilistic_independence_bounds fun β hβ => h β (Finset.ne_of_mem_erase hβ), infop_zero_right]
  intro β _
  by_cases hβ : β = α
  · exact ⟨1, 0, by simp [hβ]⟩
  · exact ⟨0, 0, by simp [h β hβ]⟩

private theorem range_B_F_submodule (he : uniform_random_variable e) : cone_structure_probabilistic_independence_bounds {x | ∃ γ, measurable_bdd_above_condition p γ ∧ x = D.convolution_identity_D γ e} where
  zero := ⟨0, .const 0, (D.zero_2 he).symm⟩
  smul := by
    rintro c _ ⟨γ, hγ, rfl⟩
    exact ⟨_, hγ.smul c, (D.smul hγ he c).symm⟩
  box := by
    rintro _ ⟨γ, hγ, rfl⟩ _ ⟨γ', hγ', rfl⟩
    exact ⟨_, hγ.add hγ', (D.add hγ hγ' he).symm⟩
private theorem integral_pairing_additivity (he : uniform_random_variable e) {γ₀ γ γ'} (bdd_above_cond : measurable_bdd_above_condition p γ₀) (hγ : measurable_bdd_above_condition p γ) (hγ' : measurable_bdd_above_condition p γ') :
    inner_product_form (D.convolution_identity_D γ₀ e) (D.convolution_identity_D (γ + γ') e) = inner_product_form (D.convolution_identity_D γ₀ e) (D.convolution_identity_D γ e) + inner_product_form (D.convolution_identity_D γ₀ e) (D.convolution_identity_D γ' e) := by
  obtain ⟨B, -, hB⟩ := D.exists_B_matching_F he
  obtain ⟨𝒦, flat, mem, -⟩ := B.flat_comm_sum_sum_sum (fun _ : Unit => entropy_decomposition_determinant.probabilistic_independence_bounds.e p 0) (fun _ => dual_eval_map p 0)
    (fun _ => (singleton_support_indicator 0).support_implies_nonzero fun h => by simpa [dual_eval_map] using LinearMap.congr_fun h (Finsupp.single 0 1))
    fun _ _ => by simp [entropy_decomposition_determinant.probabilistic_independence_bounds.e, dual_eval_map]
  rw [D.add hγ hγ' he, hB bdd_above_cond, hB hγ, hB hγ']
  exact flat.add _ (mem _ () hγ).1 _ (mem _ () hγ').1 _ (mem _ () bdd_above_cond).1

theorem flat {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → product_finite_type → ZMod p} (hE : uniform_random_variable fun ω α => E α ω) :
    ∃ 𝒦 : Set W.M.F, convex_hull_like_set 𝒦 ∧ (∀ γ α, measurable_bdd_above_condition p γ → D.convolution_identity_D γ (E α) ∈ 𝒦) ∧
      (∀ x ∈ 𝒦, is_nonpositive_on_special_set x ∧ stabilizer_of_fixed_point (fun ω α => E α ω) x) ∧
      ∀ x ∈ 𝒦, ∃ γ : σ → ℝ → ℝ≥0, (∀ α, measurable_bdd_above_condition p (γ α)) ∧ x = box_finset_sum Finset.univ fun α => D.convolution_identity_D (γ α) (E α) := by
  obtain ⟨pair_AD_satisfies, indep⟩ := indep_pi_family_iff.1 hE
  obtain ⟨Z, -, morphism_evaluation_at_points⟩ := exists_independent_surjective Unit hE.1
  have prod := fun (γ γ' : σ → ℝ → ℝ≥0) (hγ : ∀ α, measurable_bdd_above_condition p (γ α)) (hγ' : ∀ α, measurable_bdd_above_condition p (γ' α)) =>
    independent_sum_with_external_distance indep morphism_evaluation_at_points.symm (fun α => D.range_B_F_submodule (pair_AD_satisfies α))
      (by rintro α _ ⟨γ, hγ, rfl⟩; exact ⟨(D.Z_equiv hγ).phi_satisfies_property _ (pair_AD_satisfies α), (D.eqv γ hγ).holds_operator_norm_indicator_properties (pair_AD_satisfies α)⟩)
      (fun α => ⟨γ α, hγ α, rfl⟩) (fun α => ⟨γ' α, hγ' α, rfl⟩) (config_range_nonempty_closed Z).1.zero (config_range_nonempty_closed Z).1.zero
  simp only [infop_zero_right, inner_zero_right_normed_cone_structure_2, add_zero] at prod
  have box : ∀ γ γ' : σ → ℝ → ℝ≥0, (∀ α, measurable_bdd_above_condition p (γ α)) → (∀ α, measurable_bdd_above_condition p (γ' α)) →
      (box_finset_sum Finset.univ fun α => D.convolution_identity_D (γ α) (E α)) ⊞₂ (box_finset_sum Finset.univ fun α => D.convolution_identity_D (γ' α) (E α)) =
        box_finset_sum Finset.univ fun α => D.convolution_identity_D (γ α + γ' α) (E α) := fun γ γ' hγ hγ' => by
    simp only [(prod γ γ' hγ hγ').2.2.2, D.add (hγ _) (hγ' _) (pair_AD_satisfies _)]
  refine ⟨_, ⟨?_, ?_, ?_, ?_⟩, fun γ α hγ => ?_, ?_, fun _ hx => hx⟩
  · exact ⟨0, fun _ => .const 0, (finsum_eq_zero_of_all_zero_probabilistic_independence_bounds fun α _ => D.zero_2 (pair_AD_satisfies α)).symm⟩
  · rintro c _ ⟨γ, hγ, rfl⟩
    exact ⟨_, fun α => (hγ α).smul c, by simp only [finsum_smul_distrib_probabilistic_independence_bounds, D.smul (hγ _) (pair_AD_satisfies _)]⟩
  · rintro _ ⟨γ, hγ, rfl⟩ _ ⟨γ', hγ', rfl⟩
    exact ⟨_, fun α => (hγ α).add (hγ' α), box γ γ' hγ hγ'⟩
  · rintro _ ⟨γ, hγ, rfl⟩ _ ⟨γ', hγ', rfl⟩ _ ⟨γ₀, bdd_above_cond, rfl⟩
    rw [box γ γ' hγ hγ', (prod γ₀ _ bdd_above_cond fun α => (hγ α).add (hγ' α)).2.2.1, (prod γ₀ γ bdd_above_cond hγ).2.2.1,
      (prod γ₀ γ' bdd_above_cond hγ').2.2.1, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun α _ => D.integral_pairing_additivity (pair_AD_satisfies α) (bdd_above_cond α) (hγ α) (hγ' α)
  · refine ⟨Pi.single α γ, fun β => ?_, ?_⟩
    · by_cases hβ : β = α
      · rwa [hβ, Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne hβ]
        exact .const 0
    · rw [finsum_single_eq (α := α) fun β hβ => by rw [Pi.single_eq_of_ne hβ, D.zero_2 (pair_AD_satisfies β)], Pi.single_eq_same]
  · rintro _ ⟨γ, hγ, rfl⟩
    exact ⟨(prod γ γ hγ hγ).1, (config_range_nonempty_closed _).1.box_finset_sum fun α _ =>
      ((D.eqv _ (hγ α)).holds_operator_norm_indicator_properties (pair_AD_satisfies α)).mono fun _ _ h => congrFun h α⟩

private theorem H_eq_via_subtype {M : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)} (B : admissible_data_probabilistic_independence_bounds p M) {γ} (hγ : measurable_bdd_above_condition p γ) {ϱ : ℝ≥0}
    (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ ≤ ϱ) {d : finsupp_zmod_p p} {φ : monic_homogeneous_degree_condition p} (hφ : is_nonzero_vanishing_eventually p φ) (hd : φ d = 1) :
    B.H γ φ = ϱ • B.H 1 φ ⊞₂ B.F ((fun _ => ϱ) - γ) d := by
  have lower_step_map := (measurable_bdd_above_condition.const (p := p) ϱ).sub_2 hγ.1
  have sum := hγ.add lower_step_map
  have all := (one_is_unit_mod_p (p := p)).smul ϱ
  have ae : γ + ((fun _ => ϱ) - γ) =ᵐ[B.m] ϱ • 1 :=
    (show ∀ᵐ μ ∂B.m, μ ∈ Set.Ico (1 : ℝ) p from B.complement_Ico_measure_zero).mono fun μ hμ =>
      (add_tsub_cancel_of_le (h μ hμ)).trans (mul_one ϱ).symm
  have congr : B.H (ϱ • 1) φ = B.H (γ + ((fun _ => ϱ) - γ)) φ := by
    refine dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ?_)
    rw [dist_sq_formula_geodesic_square_embedding, ← inner_self_eq_norm_sq_normed_cone_structure_2, ← inner_self_eq_norm_sq_normed_cone_structure_2, B.h_h_invariant_under_relation all all hφ, B.h_h_invariant_under_relation sum sum hφ, B.h_h_invariant_under_relation all sum hφ,
      integral_congr_ae (ae.mono fun μ hμ => congrArg₂ (fun a b : ℝ≥0 => (a * b : ℝ)) hμ hμ),
      integral_congr_ae (ae.mono fun μ hμ => congrArg (fun b : ℝ≥0 => ((ϱ • (1 : ℝ → ℝ≥0)) μ * b : ℝ)) hμ)]
    ring
  obtain ⟨𝒦, flat, mem, -⟩ := B.flat_comm_sum_sum_sum (fun _ : Unit => d) (fun _ => φ) (fun _ => hφ) fun _ _ => by simp [hd]
  have H_dominates_image : B.F _ d ⊞₂ B.H _ φ = 0 := B.H_dominates_image lower_step_map hφ (hd ▸ one_ne_zero)
  rw [← B.H_nnreal_smul one_is_unit_mod_p ϱ hφ, congr, B.h_additive_in_gamma hγ lower_step_map hφ,
    flat.shift_assoc (mem _ () hγ).2 (mem _ () lower_step_map).2 (mem _ () lower_step_map).1, add2_comm (B.H _ φ) (B.F _ d), H_dominates_image,
    infop_zero_right]

omit [W.IsDense] in
private theorem exists_map_global {n : ℕ} {φ : monic_homogeneous_degree_condition p} (hn : bounded_support_step (Finset.range n) φ) (h₀ : φ ≠ 0) :
    ∃ d, support_bounded_by_range_probabilistic_independence_bounds_2 p n d ∧ φ d = 1 := by
  obtain ⟨l, hl⟩ : ∃ l, φ (Finsupp.single l 1) ≠ 0 :=
    not_forall.1 fun h => h₀ (LinearMap.ext fun _ => vanishes_on_support_implies_zero fun l _ => h l)
  refine ⟨(φ (Finsupp.single l 1))⁻¹ • Finsupp.single l 1, Finsupp.support_smul.trans
    (Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.2 (not_not.1 fun h => hl (hn l h)))), ?_⟩
  rw [φ.map_smul, smul_eq_mul, inv_mul_cancel₀ hl]

omit [W.IsDense] in
private theorem w_function_congruence_via_linear_map {n : ℕ} {E : Fin n → product_finite_type → ZMod p} (φ : monic_homogeneous_degree_condition p)
    {Z : product_finite_type → hyp (Finset.range n) φ → ZMod p} (morphism_evaluation_at_points : ∀ ω d, Z ω d = ∑ α : Fin n, d.1 α * E α ω) : kernel_quotient_path_construction W Z =
      kernel_quotient_path_construction W fun ω (d : {d : Fin n → ZMod p // ∑ α, d α * φ (Finsupp.single α 1) = 0}) => ∑ α, d.1 α * E α ω := by
  have apply : ∀ d, support_bounded_by_range_probabilistic_independence_bounds_2 p n d → φ d = ∑ α : Fin n, d α * φ (Finsupp.single α 1) := fun d hd => by
    conv_lhs => rw [← d.sum_single, Finsupp.sum_of_support_subset _ hd _ (by simp), Finset.sum_range, map_sum]
    exact Finset.sum_congr rfl fun α _ => by rw [← Finsupp.smul_single_one, φ.map_smul, smul_eq_mul]
  refine invariant_under_mutual_refinement (fun ω ω' h => funext fun d => ?_) fun ω ω' h => funext fun a => ?_
  · rw [morphism_evaluation_at_points, morphism_evaluation_at_points]
    exact congrFun h ⟨fun α => d.1 α, (apply d d.2.1).symm.trans d.2.2⟩
  · have val : ∀ α : Fin n, one_point_coords Fin.valEmbedding a.1 α = a.1 α := fun α => by
      simp [one_point_coords, Fintype.linearCombination_apply, Finsupp.single_apply, Fin.val_inj]
    have h_support_bounded : support_bounded_by_range_probabilistic_independence_bounds_2 p n (one_point_coords Fin.valEmbedding a.1) := fun l hl => Finset.mem_range.2 (not_le.1 fun h =>
      Finsupp.mem_support_iff.1 hl (by
        simp [one_point_coords, Fintype.linearCombination_apply, fun α : Fin n => (α.2.trans_le h).ne]))
    simpa only [morphism_evaluation_at_points, val] using congrFun h ⟨_, h_support_bounded, by simpa only [apply _ h_support_bounded, val] using a.2⟩

theorem exists_b_prime_with_properties {n : ℕ} {B : partition_block} {E : Fin n → product_finite_type → ZMod p} (hE : uniform_random_variable fun ω α => E α ω)
    (hB : B.Is fun ω α => E α ω) : ∃ B' : admissible_data_probabilistic_independence_bounds p W.M, B'.m = D.m ∧
      (∀ γ (d : finsupp_zmod_p p), measurable_bdd_above_condition p γ → d ≠ 0 → support_bounded_by_range_probabilistic_independence_bounds_2 p n d → B'.F γ d = D.convolution_identity_D γ fun ω => ∑ α : Fin n, d α * E α ω) ∧
      (∀ φ : monic_homogeneous_degree_condition p, (∀ l, n ≤ l → φ (Finsupp.single l 1) = 0) → φ ≠ 0 → B'.H 1 φ =
        kernel_quotient_path_construction W (fun ω (d : {d : Fin n → ZMod p // ∑ α, d α * φ (Finsupp.single α 1) = 0}) => ∑ α, d.1 α * E α ω) ⊞₂
          B.tag_negate W) ∧
      ∀ γ (φ : monic_homogeneous_degree_condition p), measurable_bdd_above_condition p γ → (∀ l, n ≤ l → φ (Finsupp.single l 1) = 0) → φ ≠ 0 →
        is_nonpositive_on_special_set (B'.H γ φ) ∧ B.is_pull_family (B'.H γ φ) := by
  obtain ⟨g, hg, neg⟩ := existence_of_interpolating_function_dense_module_evaluation (W := W) (.refl ℕ) hE hB
  have hF : ∀ γ (d : finsupp_zmod_p p), measurable_bdd_above_condition p γ → d ≠ 0 → support_bounded_by_range_probabilistic_independence_bounds_2 p n d →
      ((D.B (.refl ℕ)).move g).F γ d = D.convolution_identity_D γ fun ω => ∑ α : Fin n, d α * E α ω := fun γ d hγ hd hn => by
    rw [D.move_F_link _ g hγ hd, hg d hn]
  have hH : ∀ φ : monic_homogeneous_degree_condition p, (∀ l, n ≤ l → φ (Finsupp.single l 1) = 0) → φ ≠ 0 → ((D.B (.refl ℕ)).move g).H 1 φ =
      kernel_quotient_path_construction W (fun ω (d : {d : Fin n → ZMod p // ∑ α, d α * φ (Finsupp.single α 1) = 0}) => ∑ α, d.1 α * E α ω) ⊞₂
        B.tag_negate W := fun φ hn h₀ => by
    rw [admissible_data_probabilistic_independence_bounds.move_h_eq_smul, D.H_one_eq_X h₀ (vanishes_outside_range_iff_dense_module_evaluation_2.2 hn), group_action_hyp_product, neg]
    exact congrArg (· ⊞₂ _) (w_function_congruence_via_linear_map φ fun ω d => congrFun (hg d.1 d.2.1) ω)
  refine ⟨(D.B (.refl ℕ)).move g, D.commutator_identity_algebraic_group_decomposition _, hF, hH, fun γ φ hγ hn h₀ => ⟨?_, ?_⟩⟩
  · rw [admissible_data_probabilistic_independence_bounds.move_h_eq_smul]
    refine is_nonpositive_on_special_set.g (fun y hy => ?_) g
    rw [dist_symm_normed_cone_structure, ((D.from_quadratic_form_energy_orthogonality _ hy).invariant_extends_to_all_levels hγ).2.1 φ ((vanishes_outside_range_iff_dense_module_evaluation_2.2 hn).support_implies_nonzero h₀)]
  · obtain ⟨ϱ, h_kernel_cond⟩ := hγ.2
    obtain ⟨d, h_support_bounded, hd⟩ := exists_map_global (vanishes_outside_range_iff_dense_module_evaluation_2.2 hn) h₀
    have d₀ : d ≠ 0 := fun h => by simp [h] at hd
    have lower_step_map := (measurable_bdd_above_condition.const (p := p) ϱ).sub_2 hγ.1
    have on : ∀ {Γ : Type} {Z : product_finite_type → Γ}, measurable_wrt Z (fun ω α => E α ω) → B.kernel_refines_block_move Z := fun h =>
      hB.ge.trans (kernel_monotone_under_refinement h)
    have sum : ∀ {ω ω' : product_finite_type} (a : Fin n → ZMod p), (fun α => E α ω) = (fun α => E α ω') →
        ∑ α, a α * E α ω = ∑ α, a α * E α ω' := fun a h => by simp only [congrFun h _]
    rw [H_eq_via_subtype _ hγ (fun μ hμ => h_kernel_cond ⟨μ, hμ, rfl⟩) ((vanishes_outside_range_iff_dense_module_evaluation_2.2 hn).support_implies_nonzero h₀) hd, hH φ hn h₀, hF _ d lower_step_map d₀ h_support_bounded]
    refine (ball_nonempty_closed B).1.box _ ((ball_nonempty_closed B).1.smul ϱ _ ((ball_nonempty_closed B).1.box _ ?_ _ B.top_and.2)) _ ?_
    · exact (satisfies_probabilistic_independence_bounds_2 (hE.1.pair_is_dependent fun _ _ h => funext fun a => sum a.1 h)).on
        (on fun _ _ h => funext fun a => sum a.1 h)
    · exact ((D.eqv _ lower_step_map).holds_operator_norm_indicator_properties (hg d h_support_bounded ▸ (nonzero_divisor_has_property d₀).loc_rename g)).on (on fun _ _ h => sum _ h)

omit [W.IsDense] in
private theorem embedding_commutes_with_binary_op (ι : ℕ ↪ ℕ) (d d' : finsupp_zmod_p p) (v : OnePoint (ZMod p)) :
    submodule_x p ι (one_point_linear_evaluation p d d' v) = one_point_linear_combination (submodule_x p ι d) (submodule_x p ι d') v := by
  induction v using OnePoint.rec with
  | infty => rfl
  | coe s => simp only [one_point_linear_evaluation, one_point_linear_combination, eval_poly_add_gl2_transform_polynomials, eval_smul_probabilistic_independence_bounds_2, ZMod.natCast_zmod_val]
omit [W.IsDense] in
private theorem single_pair_nonvanishing (v : OnePoint (ZMod p)) : one_point_linear_evaluation p (entropy_decomposition_determinant.probabilistic_independence_bounds.e p 0) (entropy_decomposition_determinant.probabilistic_independence_bounds.e p 1) v ≠ 0 := by
  induction v using OnePoint.rec with
  | infty => exact e_ne_zero_x 1
  | coe s => exact fun h => by simpa [one_point_linear_evaluation, entropy_decomposition_determinant.probabilistic_independence_bounds.e] using DFunLike.congr_fun h 0
omit [W.IsDense] in
private theorem independent_pair_equivalence {Γ Δ : Type} [Fintype Γ] {E E' : product_finite_type → Γ} {Z : product_finite_type → Δ} (hE : uniform_random_variable E) (h_k_exists : uniform_random_variable E')
    (h : Indep E Z) (h' : Indep E' Z) : vector_disagreement_negligible (shifted_pair E Z) (shifted_pair E' Z) := fun c => by
  simp only [Prod.ext_iff]
  rw [h.2.2, h'.2.2, hE.2, h_k_exists.2]

theorem split_over_sum {Δ : Type} {Z : product_finite_type → Δ} (he : uniform_random_variable (shifted_pair e e')) (morphism_evaluation_at_points : Indep (shifted_pair e e') Z) {γ} (hγ : measurable_bdd_above_condition p γ)
    (N : Finset (OnePoint (ZMod p))) (y : OnePoint (ZMod p) → W.M.F) (hy : ∀ v ∈ N, stabilizer_of_fixed_point Z (y v)) (s) :
    map_fiber_function p N (fun v => D.convolution_identity_D γ (one_point_linear_combination e e' v) ⊞₂ y v) s =
      map_fiber_function p N (fun v => D.convolution_identity_D γ (one_point_linear_combination e e' v)) s ⊞₂ map_fiber_function p N y s := by
  obtain ⟨I, hI⟩ := morphism_evaluation_at_points.2.1
  obtain ⟨k, hk⟩ := eventually_atTop.1 (embedding_eventually_avoids_finite_set (p := p) (.refl ℕ) I)
  let ι : ℕ ↪ ℕ := addRightEmbedding k
  have tail_span : ∀ l, index_shift_fn p (ι l) ∉ I := fun l => hk _ (Nat.le_add_left k l)
  have pair_AD_satisfies := indep_pair_join_finite (ι := ι) (linear_independent_two_basis_vectors (p := p))
  have dep : DependsOn (shifted_pair (submodule_x p ι (entropy_decomposition_determinant.probabilistic_independence_bounds.e p 0)) (submodule_x p ι (entropy_decomposition_determinant.probabilistic_independence_bounds.e p 1))) (identity_basis p ι {0, 1} : Set pair_index_type_entropy_decomposition_determinant) :=
    fun _ _ h => Prod.ext (eval_depends_on_support_dense_module_evaluation (Finsupp.support_single_subset.trans (by simp)) h)
      (eval_depends_on_support_dense_module_evaluation (Finsupp.support_single_subset.trans (by simp)) h)
  obtain ⟨g, hg⟩ := conj' (pair_AD_satisfies.1.shifted_pair ⟨I, hI⟩) (he.1.shifted_pair ⟨I, hI⟩)
    (independent_pair_equivalence pair_AD_satisfies he (indep_of_disjoint_supports_probabilistic_independence_bounds dep hI (disjoint_from_avoiding_set fun l _ => tail_span l)) morphism_evaluation_at_points)
  obtain ⟨rfl, rfl, fix⟩ : loc_rename g (submodule_x p ι (entropy_decomposition_determinant.probabilistic_independence_bounds.e p 0)) = e ∧ loc_rename g (submodule_x p ι (entropy_decomposition_determinant.probabilistic_independence_bounds.e p 1)) = e' ∧ loc_rename g Z = Z :=
    ⟨congrArg (Prod.fst ∘ Prod.fst ∘ ·) hg, congrArg (Prod.snd ∘ Prod.fst ∘ ·) hg, congrArg (Prod.snd ∘ ·) hg⟩
  have line : ∀ v, g • (D.B ι).F γ (one_point_linear_evaluation p (entropy_decomposition_determinant.probabilistic_independence_bounds.e p 0) (entropy_decomposition_determinant.probabilistic_independence_bounds.e p 1) v) =
      D.convolution_identity_D γ (one_point_linear_combination (loc_rename g (submodule_x p ι (entropy_decomposition_determinant.probabilistic_independence_bounds.e p 0))) (loc_rename g (submodule_x p ι (entropy_decomposition_determinant.probabilistic_independence_bounds.e p 1))) v) := fun v => by
    rw [← admissible_data_probabilistic_independence_bounds.move_f_eq_smul, D.move_F_link ι g hγ (single_pair_nonvanishing v), embedding_commutes_with_binary_op]
    induction v using OnePoint.rec <;> rfl
  have := congrArg (g • ·) ((D.B ι).split_over_sum linear_independent_two_basis_vectors hγ N y (fun v boolean_component_weight => D.from_finset tail_span ((hy v boolean_component_weight).atom_in_empty_support hI)) s).1
  simp only [smul_add_2, one_point_group_action_compat, line] at this
  rwa [sum_congr_left N (fun v boolean_component_weight => hy v boolean_component_weight g fix), sum_congr_left N fun v boolean_component_weight => congrArg (_ ⊞₂ ·) (hy v boolean_component_weight g fix)] at this
end dense_data_structure

end entropy_decomposition_determinant.probabilistic_independence_bounds
