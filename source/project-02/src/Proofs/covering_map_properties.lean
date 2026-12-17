import Proofs.vanishing_order_bump_functions

noncomputable section

open Set Filter Topology

namespace bounded_height_framework.height_bound_conjectures_2.Core

section minimal_prime_specialization
variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : structure_with_polynomial_data X n} {x : X}

private lemma structure_with_polynomial_data.monodromy_around_circle.comp {f : X → ℂ} (h : U.monodromy_around_circle f) : (U.comp x).monodromy_around_circle f :=
  fun O σ hσ => h O σ ⟨hσ.1, hσ.2.1, fun ξ hξ => ⟨connectedComponentIn_subset _ _ (hσ.2.2 ξ hξ).1, (hσ.2.2 ξ hξ).2⟩⟩

private lemma structure_with_polynomial_data.polynomial_growth_holomorphic.comp {f : X → ℂ} (h : U.polynomial_growth_holomorphic f) : (U.comp x).polynomial_growth_holomorphic f := by
  obtain ⟨hf, a, C, hC⟩ := h
  exact ⟨structure_with_polynomial_data.monodromy_around_circle.comp hf, a, C, fun y hy => hC y (connectedComponentIn_subset _ _ hy)⟩

private lemma structure_with_polynomial_data.admissible_data_condition_linear_recurrence_and_polynomial_bounds.comp {B : X → ℝ} (h : U.admissible_data_condition_linear_recurrence_and_polynomial_bounds B) : (U.comp x).admissible_data_condition_linear_recurrence_and_polynomial_bounds B := by
  obtain ⟨r, W, hW, hB⟩ := h
  exact ⟨r, W, fun i => structure_with_polynomial_data.polynomial_growth_holomorphic.comp (hW i), fun y hy => hB y (connectedComponentIn_subset _ _ hy)⟩

private lemma structure_with_polynomial_data.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation.comp {φ : X → ℝ} (h : U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation φ) : (U.comp x).finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation φ :=
  Submodule.span_mono (fun _ hB => structure_with_polynomial_data.admissible_data_condition_linear_recurrence_and_polynomial_bounds.comp hB) h

private lemma structure_with_polynomial_data.is_difference_of_basis_elements.comp {φ : X → ℝ} (h : U.is_difference_of_basis_elements φ) : (U.comp x).is_difference_of_basis_elements φ := by
  obtain ⟨B, B', hB, hB', hφ⟩ := h
  exact ⟨B, B', structure_with_polynomial_data.admissible_data_condition_linear_recurrence_and_polynomial_bounds.comp hB, structure_with_polynomial_data.admissible_data_condition_linear_recurrence_and_polynomial_bounds.comp hB', hφ⟩

private lemma connected_component_open {Z : Type*} [TopologicalSpace Z] {Ω W : Set Z}
    (hloc : ∀ x ∈ Ω, ∀ N ∈ 𝓝 x, ∃ V ⊆ N, IsPreconnected V ∧ V ∈ 𝓝 x)
    (hW : IsOpen W) (hw_2 : W ⊆ Ω) (x : Z) : IsOpen (connectedComponentIn W x) := by
  rw [isOpen_iff_mem_nhds]
  intro v frame_derivative_formula
  have h_t_sub : v ∈ W := connectedComponentIn_subset W x frame_derivative_formula
  obtain ⟨N, h_cross_ratio, hN, norm_times_unit⟩ := hloc v (hw_2 h_t_sub) W (hW.mem_nhds h_t_sub)
  rw [connectedComponentIn_eq frame_derivative_formula]
  exact Filter.mem_of_superset norm_times_unit (hN.subset_connectedComponentIn (mem_of_mem_nhds norm_times_unit) h_cross_ratio)

private lemma covering_map_restricted_to_connected_component {Y Z : Type*} [TopologicalSpace Y]
    [TopologicalSpace Z] (f : Y → Z) (P : Set Y) (Ω : Set Z) (sym_implies : IsOpen Ω)
    (hloc : ∀ x ∈ Ω, ∀ N ∈ 𝓝 x, ∃ V ⊆ N, IsPreconnected V ∧ V ∈ 𝓝 x)
    (hf : IsCoveringMapOn (P.domRestrict f) Ω) (h_maps_into : ∀ y ∈ P, f y ∈ Ω) (z : Y) :
    IsCoveringMapOn ((connectedComponentIn P z).domRestrict f) Ω := by
  set C := connectedComponentIn P z with hC
  set g : C → Z := C.domRestrict f with hg
  have h_intro_13 : C ⊆ P := connectedComponentIn_subset _ _
  have alg_elem_in_bot_over_alg_closed : Continuous g := continuous_iff_continuousAt.2 fun c =>
    (hf.continuousAt (h_maps_into _ (h_intro_13 c.2))).comp (continuous_inclusion h_intro_13).continuousAt
  intro x hx
  obtain ⟨inst, U, hxU, hU, -, H, hH⟩ := hf x hx
  set V := connectedComponentIn (U ∩ Ω) x
  have hVo : IsOpen V := connected_component_open hloc (hU.inter sym_implies) inter_subset_right x
  have hxV : x ∈ V := mem_connectedComponentIn ⟨hxU, hx⟩
  have hVU : V ⊆ U ∩ Ω := connectedComponentIn_subset _ _
  have h_pullback_eq : IsPreconnected V := isPreconnected_connectedComponentIn
  let s : (P.domRestrict f ⁻¹' {x}) → V → P := fun j v => (H.symm (⟨v.1, (hVU v.2).1⟩, j)).1
  have h_f_sj_eq_snd : ∀ j v, f (s j v).1 = v.1 := fun j v => by
    have := hH (H.symm (⟨v.1, (hVU v.2).1⟩, j))
    simp only [Homeomorph.apply_symm_apply] at this
    exact this.symm
  have h_second_eq_index : ∀ j v h, (H ⟨s j v, h⟩).2 = j := fun j v h => by
    change (H (H.symm (⟨v.1, (hVU v.2).1⟩, j))).2 = j
    rw [Homeomorph.apply_symm_apply]
  have h_continuous_s : ∀ j, Continuous fun v => (s j v).1 := fun j => continuous_subtype_val.comp
    (continuous_subtype_val.comp (H.symm.continuous.comp (Continuous.prodMk
      ((continuous_subtype_val).subtype_mk _) continuous_const)))
  have lintegral_tsum_ite_eq_change_of_vars : ∀ j (v w : V), (s j v).1 ∈ C → (s j w).1 ∈ C := by
    intro j v w frame_derivative_formula
    have : PreconnectedSpace V := Subtype.preconnectedSpace h_pullback_eq
    have hR : IsPreconnected (range fun v => (s j v).1) := isPreconnected_range (h_continuous_s j)
    rw [hC, connectedComponentIn_eq frame_derivative_formula]
    exact hR.subset_connectedComponentIn (mem_range_self v) (range_subset_iff.2 fun v => (s j v).2)
      (mem_range_self w)
  have det_equals : ∀ (y : P) (hy : f y ∈ V), s (H ⟨y, (hVU hy).1⟩).2 ⟨f y, hy⟩ = y := by
    intro y hy
    have h1 : H ⟨y, (hVU hy).1⟩ = (⟨f y, (hVU hy).1⟩, (H ⟨y, (hVU hy).1⟩).2) :=
      Prod.ext (Subtype.ext (hH _)) rfl
    change (H.symm (⟨f y, (hVU hy).1⟩, (H ⟨y, (hVU hy).1⟩).2)).1 = y
    rw [← h1, Homeomorph.symm_apply_apply]
  let J : Set (P.domRestrict f ⁻¹' {x}) := {j | (s j ⟨x, hxV⟩).1 ∈ C}
  have left_kernel_of_one_minus_eps : ∀ (c : C) (hc : f c.1 ∈ V), (H ⟨⟨c.1, h_intro_13 c.2⟩, (hVU hc).1⟩).2 ∈ J := fun c hc =>
    lintegral_tsum_ite_eq_change_of_vars _ ⟨f c.1, hc⟩ ⟨x, hxV⟩
      ((congrArg (· ∈ C) (congrArg Subtype.val (det_equals ⟨c.1, h_intro_13 c.2⟩ hc))).mpr c.2)
  have : DiscreteTopology J := by have := inst; infer_instance
  let H' : g ⁻¹' V ≃ₜ V × J :=
    { toFun := fun c => (⟨g c.1, c.2⟩, ⟨(H ⟨⟨c.1.1, h_intro_13 c.1.2⟩, (hVU c.2).1⟩).2, left_kernel_of_one_minus_eps c.1 c.2⟩)
      invFun := fun p => ⟨⟨(s p.2.1 p.1).1, lintegral_tsum_ite_eq_change_of_vars _ ⟨x, hxV⟩ p.1 p.2.2⟩,
        show f (s _ _).1 ∈ V by rw [h_f_sj_eq_snd]; exact p.1.2⟩
      left_inv := fun c => by
        apply Subtype.ext
        apply Subtype.ext
        have h := congrArg Subtype.val (det_equals ⟨c.1.1, h_intro_13 c.1.2⟩ c.2)
        exact h
      right_inv := fun p => Prod.ext (Subtype.ext (h_f_sj_eq_snd _ _)) (Subtype.ext (h_second_eq_index _ _ _))
      continuous_toFun := by
        refine Continuous.prodMk ((alg_elem_in_bot_over_alg_closed.comp continuous_subtype_val).subtype_mk _) ?_
        exact (continuous_snd.comp (H.continuous.comp
          (((continuous_inclusion h_intro_13).comp continuous_subtype_val).subtype_mk _))).subtype_mk _
      continuous_invFun := by
        refine ((continuous_subtype_val.comp (continuous_subtype_val.comp (H.symm.continuous.comp
          (Continuous.prodMk ((continuous_subtype_val.comp continuous_fst).subtype_mk _)
            (continuous_subtype_val.comp continuous_snd))))).subtype_mk _).subtype_mk _ }
  exact (show IsEvenlyCovered g x J from
    ⟨inferInstance, V, hxV, hVo, hVo.preimage alg_elem_in_bot_over_alg_closed, H', fun _ => rfl⟩).to_isEvenlyCovered_preimage

private lemma covering_map_composition (hU : U.valid_branch_chart) (x : X) :
    IsCoveringMapOn ((U.comp x).Ω.domRestrict (U.comp x).p) {ξ | MvPolynomial.eval ξ (U.comp x).Δ ≠ 0} := by
  have hopen : IsOpen {ξ : main_multivariable_approximation.lifting_data_valuation_ring_axioms n | MvPolynomial.eval ξ U.Δ ≠ 0} :=
    isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const
  refine covering_map_restricted_to_connected_component U.p U.Ω _ hopen (fun ξ _ N hN => ?_) hU.2.2.1 hU.2.1 x
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hN
  exact ⟨Metric.ball ξ ε, hball, (convex_ball ξ ε).isPreconnected, Metric.ball_mem_nhds ξ hε⟩

private lemma composition_inherits_property (hU : U.valid_branch_chart) (hx : x ∈ U.Ω) : (U.comp x).connected_branch_chart := by
  have hsub : (U.comp x).Ω ⊆ U.Ω := connectedComponentIn_subset _ _
  refine ⟨⟨hU.1, fun y hy => hU.2.1 y (hsub hy), covering_map_composition hU x, fun ξ => ?_⟩,
    isConnected_connectedComponentIn_iff.2 hx⟩
  exact (hU.2.2.2 ξ).subset (inter_subset_inter_left _ hsub)

end minimal_prime_specialization

private lemma implies_valuation_dimension_and_covering_bounds {X : Type} [TopologicalSpace X] {n : ℕ} {U : structure_with_polynomial_data X n} {φ : X → ℝ}
    (h : U.is_difference_of_basis_elements φ) : U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation φ := by
  obtain ⟨B, B', hB, hB', rfl⟩ := h
  exact Submodule.sub_mem _ (Submodule.subset_span hB) (Submodule.subset_span hB')

private lemma factorial_choose_ratio_bounds (n μ : ℕ) (hμ : 0 < μ) :
    1 ≤ ((n + 1).factorial : ℝ) * (((μ + n).choose (n + 1) : ℝ) / (μ : ℝ) ^ (n + 1)) ∧
      ((n + 1).factorial : ℝ) * (((μ + n).choose (n + 1) : ℝ) / (μ : ℝ) ^ (n + 1)) ≤ (1 + n / μ) ^ (n + 1) := by
  have hd : ((n + 1).factorial : ℝ) * ((μ + n).choose (n + 1) : ℝ) = ((μ + n).descFactorial (n + 1) : ℝ) := by
    exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose _ _).symm
  have ideal_restriction_norm_bound : (μ : ℝ) ^ (n + 1) ≤ ((μ + n).descFactorial (n + 1) : ℝ) := by
    have h := Nat.pow_sub_le_descFactorial (μ + n) (n + 1)
    rw [show μ + n + 1 - (n + 1) = μ by omega] at h
    exact_mod_cast h
  have h_pow_bound_8 : ((μ + n).descFactorial (n + 1) : ℝ) ≤ ((μ : ℝ) + n) ^ (n + 1) := by
    exact_mod_cast Nat.descFactorial_le_pow _ _
  have hμ' : (0 : ℝ) < μ := by exact_mod_cast hμ
  have hpos : (0 : ℝ) < (μ : ℝ) ^ (n + 1) := by positivity
  rw [← mul_div_assoc, hd]
  constructor
  · rw [le_div_iff₀ hpos]
    linarith
  · rw [div_le_iff₀ hpos, ← mul_pow]
    convert h_pow_bound_8 using 2
    field_simp

private lemma factorial_choose_ratio_tends_to_one (n : ℕ) :
    Tendsto (fun μ : ℕ => ((n + 1).factorial : ℝ) * (((μ + n).choose (n + 1) : ℝ) / (μ : ℝ) ^ (n + 1))) atTop
      (𝓝 1) := by
  have bound_monotone_exponent : Tendsto (fun μ : ℕ => (1 + (n : ℝ) / μ) ^ (n + 1)) atTop (𝓝 1) := by
    simpa using ((tendsto_const_div_atTop_nhds_zero_nat (n : ℝ)).const_add 1).pow (n + 1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds bound_monotone_exponent ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with μ hμ
    exact (factorial_choose_ratio_bounds n μ hμ).1
  · filter_upwards [eventually_gt_atTop 0] with μ hμ
    exact (factorial_choose_ratio_bounds n μ hμ).2

theorem opaque_main_theorem_unconditional : prop_deep := by
  intro f_is_additive main_hypothesis_bundle_assembled levels core_prop_5_premise star components n X _ A U ψ L h_homogeneous_4 hbound h_main_hypothesis hψ hL η hη
  obtain ⟨c, hc⟩ := core_prop_5_premise n X A U h_homogeneous_4 h_main_hypothesis
  set φ₀ : X → ℝ := L - (1 / 2 : ℝ) • ψ with hφ₀
  have h_exp_growth : U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation L := implies_valuation_dimension_and_covering_bounds hL
  obtain ⟨-, -, -, -, -, -, h_diff_witness, -⟩ := f_is_additive.weakly_differentiable_of_norm_bounded (n + 1) X U h_homogeneous_4.1
  have hαt : U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation U.α := Submodule.subset_span h_diff_witness
  have h_good_limit : U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation φ₀ := Submodule.sub_mem _ h_exp_growth (Submodule.smul_mem _ _ hψ)
  have htend : Tendsto (fun t : ℕ => ((c : ℝ) + 1) / t) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_const_div_atTop_nhds_zero_nat _,
      (eventually_gt_atTop 0).mono fun t ht => Set.mem_Ioi.2 (div_pos (by positivity) (Nat.cast_pos.2 ht))⟩
  have h_eventually_pos : ∀ᶠ t : ℕ in atTop, 0 < t ∧ U.atom_2 (φ₀ + (((c : ℝ) + 1) / t) • U.α) < U.atom_2 φ₀ + η / 3 :=
    (eventually_gt_atTop 0).and
      (((main_hypothesis_bundle_assembled.valuation_dim_implication n X U φ₀ h_homogeneous_4 h_good_limit).2.2.1.comp htend).eventually (gt_mem_nhds (by linarith)))
  obtain ⟨t, ht, htV⟩ := h_eventually_pos.exists
  set φ : X → ℝ := φ₀ + (((c : ℝ) + 1) / t) • U.α with hφ
  have hφt : U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation φ := Submodule.add_mem _ h_good_limit (Submodule.smul_mem _ _ hαt)
  have h_eventually_5 : ∀ᶠ μ : ℕ in atTop, 0 < μ ∧ ((n + 1).factorial : ℝ) *
      (((μ + n).choose (n + 1) : ℝ) / (μ : ℝ) ^ (n + 1)) * U.atom_2 φ < U.atom_2 φ + η / 3 := by
    refine (eventually_gt_atTop 0).and ?_
    have h := (factorial_choose_ratio_tends_to_one n).mul_const (U.atom_2 φ)
    rw [one_mul] at h
    exact h.eventually (gt_mem_nhds (by linarith))
  obtain ⟨μ, hμ, h_is_integral_16⟩ := h_eventually_5.exists
  set K : ℝ := ((μ + n).choose (n + 1) : ℝ) / (μ : ℝ) ^ (n + 1) with hK
  obtain ⟨i, z, hz, h_frobenius_lifting⟩ := hc (t * μ)
  set V := (U.pull (A.proj i)).comp z with hV
  obtain ⟨-, h_level_witness, -⟩ := levels X A i
  have hcov := f_is_additive.cover (n + 1) X (A.finite_intermediate_fields i) U (A.proj i) _ h_homogeneous_4.1 (h_level_witness (n + 1) U)
  have h_witness_change : V.connected_branch_chart := composition_inherits_property hcov.1 hz
  have h_maps_to : MapsTo (A.proj i) V.Ω U.Ω := fun w hw => connectedComponentIn_subset (A.proj i ⁻¹' U.Ω) z hw
  have h_has_good_limit_6 : V.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation (ψ ∘ A.proj i) := structure_with_polynomial_data.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation.comp (hcov.2.2.2.2.2.1 ψ hψ)
  have h_approximation_3 : V.is_difference_of_basis_elements (L ∘ A.proj i) := by
    obtain ⟨B, B', hB, hB', h_log_le⟩ := hL
    exact structure_with_polynomial_data.is_difference_of_basis_elements.comp ⟨B ∘ A.proj i, B' ∘ A.proj i, hcov.2.2.2.2.1 B hB, hcov.2.2.2.2.1 B' hB',
      by rw [h_log_le]; rfl⟩
  obtain ⟨r, hr, h_r_eq_phi0⟩ := components n i X A U z h_homogeneous_4 hz
  set η' : ℝ := η / (3 * (n + 1).factorial) with h_eta_def_2
  have eta_bound : 0 < η' := by positivity
  have h_nonzero_points_sum := star n c μ t i X A U ψ V (L ∘ A.proj i) hbound h_witness_change h_maps_to rfl h_has_good_limit_6 h_approximation_3 hμ ht h_frobenius_lifting η' eta_bound
  have hw : L ∘ A.proj i - (1 / 2 : ℝ) • (ψ ∘ A.proj i) + (((c : ℝ) + 1) / t) • V.α = φ ∘ A.proj i := rfl
  have h_composition := main_hypothesis_bundle_assembled.pullback_multiplicity_2 n X (A.finite_intermediate_fields i) U (A.proj i) _ φ h_homogeneous_4 (h_level_witness (n + 1) U) hφt
  have h_first_component_9 := (h_r_eq_phi0 φ hφt).1
  filter_upwards [h_nonzero_points_sum, eventually_ge_atTop i] with j hj hij
  obtain ⟨-, -, -, -, -, h_levels⟩ := levels X A j
  have h_null_space_bound : (L ∘ A.proj i) ∘ A.borel_step hij = L ∘ A.proj j := by
    rw [Function.comp_assoc, (h_levels i hij).1]
  have h_apply_2 := hj hij
  rw [h_null_space_bound, hw] at h_apply_2
  have hdim := (h_r_eq_phi0 L h_exp_growth).2 j hij
  have hidx : (A.N j).relIndex (A.N i) * (A.N i).index = (A.N j).index :=
    Subgroup.relIndex_mul_index (A.anti hij)
  have hF : (0 : ℝ) < (n + 1).factorial := by positivity
  have h_factorial_eta : ((n + 1).factorial : ℝ) * η' = η / 3 := by
    rw [h_eta_def_2]
    field_simp
  have hK0 : 0 ≤ ((n + 1).factorial : ℝ) * K := by positivity
  have hD : (dim ((U.pull (A.proj j)).bounded_function_subalgebra (L ∘ A.proj j)) : ℝ) ≤
      r * dim ((V.pull (A.borel_step hij)).bounded_function_subalgebra (L ∘ A.proj j)) := by exact_mod_cast hdim
  have h_integral_chi : (r : ℝ) ≤ (A.N i).index := by exact_mod_cast hr
  calc ((n + 1).factorial * dim ((U.pull (A.proj j)).bounded_function_subalgebra (L ∘ A.proj j)) : ℝ)
      ≤ (n + 1).factorial * (r * dim ((V.pull (A.borel_step hij)).bounded_function_subalgebra (L ∘ A.proj j))) :=
        mul_le_mul_of_nonneg_left hD hF.le
    _ ≤ (n + 1).factorial * (r * ((A.N j).relIndex (A.N i) * (K * V.atom_2 (φ ∘ A.proj i) + η'))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_apply_2 (Nat.cast_nonneg r)) hF.le
    _ = (A.N j).relIndex (A.N i) * (((n + 1).factorial * K) * (r * V.atom_2 (φ ∘ A.proj i)) +
        r * ((n + 1).factorial * η')) := by ring
    _ ≤ (A.N j).relIndex (A.N i) * (((n + 1).factorial * K) * ((A.N i).index * U.atom_2 φ) +
        (A.N i).index * (η / 3)) := by
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (Nat.cast_nonneg _)
        · exact mul_le_mul_of_nonneg_left (h_first_component_9.trans h_composition) hK0
        · rw [h_factorial_eta]
          exact mul_le_mul_of_nonneg_right h_integral_chi (by positivity)
    _ = ((A.N j).relIndex (A.N i) * (A.N i).index : ℕ) * ((n + 1).factorial * K * U.atom_2 φ + η / 3) := by
        push_cast
        ring
    _ ≤ (A.N j).index * (U.atom_2 (L - (1 / 2 : ℝ) • ψ) + η) := by
        rw [hidx]
        exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)

end bounded_height_framework.height_bound_conjectures_2.Core
