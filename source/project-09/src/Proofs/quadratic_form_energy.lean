module

public import Proofs.family_property_reindex

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
set_option linter.dupNamespace false
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] (D : dense_data_structure W)
namespace dense_data_structure
variable {σ : Type} [Fintype σ] [DecidableEq σ] {β : σ → ℝ → ℝ≥0} (hβ : ∀ α, measurable_bdd_above_condition p (β α))
  {E : Option σ → product_finite_type → ZMod p} (hE : uniform_random_variable fun ω o => E o ω) {γ γ' : ℝ → ℝ≥0} (a : ℝ)

def quadratic_form_energy_quadratic_form_energy_orthogonality (β : σ → ℝ → ℝ≥0) (E : Option σ → product_finite_type → ZMod p) (a : ℝ) (γ : ℝ → ℝ≥0) : ℝ :=
  step_function_structure_entropy_decomposition_determinant.second_moment_above_threshold (D.convolution_identity_D γ (E none)) (D.product_D_functional β fun α => E (some α)) a

include hβ hE
omit [W.IsDense] in
private theorem step_map_is_measurable : stabilizer_of_fixed_point (fun ω α => E (some α) ω) (D.product_D_functional β fun α => E (some α)) :=
  D.product_D_functional_measurable hβ (hE.sub_reindex_invariant (Option.some_injective σ))

omit [W.IsDense] in
theorem energy_independent_of_embedding (hγ : measurable_bdd_above_condition p γ) {E' : Option σ → product_finite_type → ZMod p} (h_k_exists : uniform_random_variable fun ω o => E' o ω) :
    D.quadratic_form_energy_quadratic_form_energy_orthogonality β E a γ = D.quadratic_form_energy_quadratic_form_energy_orthogonality β E' a γ := by
  obtain ⟨g, hg⟩ := hE.complex_ring_equiv_roots h_k_exists
  rw [quadratic_form_energy_quadratic_form_energy_orthogonality, ← step_invariant_under_group_action g, D.eqv γ hγ g _ (hE.multiset_nil none), D.group_action_on_product_D g hβ (hE.sub_reindex_invariant (Option.some_injective σ))]
  simp only [hg, quadratic_form_energy_quadratic_form_energy_orthogonality]

private theorem joint_representation_exists (hγ : measurable_bdd_above_condition p γ) (hγ' : measurable_bdd_above_condition p γ') :
    ∃ (ν : Measure (Bool ⊕ σ → ℝ)) (_ : IsFiniteMeasure ν) (Φ : step_function_structure_entropy_decomposition_determinant.Flat (W.M.Sub Unit) ν) (f f' g : _ → ℝ),
      Φ.Rep f (D.convolution_identity_D γ (E none)) ∧ Φ.Rep f' (D.convolution_identity_D γ' (E none)) ∧ Φ.Rep g (D.product_D_functional β fun α => E (some α)) := by
  obtain ⟨ν, fin, Φ, rep⟩ := D.exists_bounded_finite_set hE (J := Bool ⊕ σ) (Sum.elim (fun _ => none) some)
    (Sum.elim (fun b => cond b γ γ') β) (by rintro (⟨_ | _⟩ | α); exacts [hγ', hγ, hβ α])
  exact ⟨ν, fin, Φ, _, _, _, rep (.inl true), rep (.inl false), flat_rep_sum_preservation _ fun α => rep (.inr α)⟩

theorem energy_scales_quadratically (hγ : measurable_bdd_above_condition p γ) (c : ℝ≥0) : D.quadratic_form_energy_quadratic_form_energy_orthogonality β E a (c • γ) = c ^ 2 * D.quadratic_form_energy_quadratic_form_energy_orthogonality β E a γ := by
  obtain ⟨ν, _, Φ, f, -, g, zeta_norm_bounds, -, m_theorem⟩ := D.joint_representation_exists hβ hE hγ hγ
  rw [quadratic_form_energy_quadratic_form_energy_orthogonality, D.smul hγ (hE.multiset_nil none), step_function_structure_entropy_decomposition_determinant.Flat.flat_energy_smul zeta_norm_bounds m_theorem, quadratic_form_energy_quadratic_form_energy_orthogonality]

theorem energy_sqrt_lipschitz (hγ : measurable_bdd_above_condition p γ) (hγ' : measurable_bdd_above_condition p γ') :
    |√(D.quadratic_form_energy_quadratic_form_energy_orthogonality β E a γ) - √(D.quadratic_form_energy_quadratic_form_energy_orthogonality β E a γ')| ≤ dist (D.convolution_identity_D γ (E none)) (D.convolution_identity_D γ' (E none)) := by
  obtain ⟨ν, _, Φ, f, f', g, zeta_norm_bounds, h_13, m_theorem⟩ := D.joint_representation_exists hβ hE hγ hγ'
  exact step_function_structure_entropy_decomposition_determinant.Flat.flat_energy_sqrt_lipschitz zeta_norm_bounds h_13 m_theorem a

theorem energy_additive_on_disjoint_supports (hγ : measurable_bdd_above_condition p γ) (hγ' : measurable_bdd_above_condition p γ') (h : ∀ μ, γ μ * γ' μ = 0) :
    D.quadratic_form_energy_quadratic_form_energy_orthogonality β E a (γ + γ') = D.quadratic_form_energy_quadratic_form_energy_orthogonality β E a γ + D.quadratic_form_energy_quadratic_form_energy_orthogonality β E a γ' := by
  obtain ⟨ν, _, Φ, f, f', g, zeta_norm_bounds, h_13, m_theorem⟩ := D.joint_representation_exists hβ hE hγ hγ'
  have lower_step_map := D.step_map_is_measurable hβ hE
  rw [quadratic_form_energy_quadratic_form_energy_orthogonality, D.add hγ hγ' (hE.multiset_nil none)]
  refine D.flat_energy_additivity hγ (hE.multiset_nil none) hE.1 (D.digit_projection_d_apply hγ' hE none)
    (lower_step_map.mono fun _ _ e => funext fun α => congrFun e (some α)) ?_
    (D.orthogonality_independent_components hγ hE (fun α => Option.some_ne_none α) lower_step_map) zeta_norm_bounds h_13 m_theorem a
  simp only [D.up_n_eq_low_iff hγ hγ' (hE.multiset_nil none), ← NNReal.coe_mul, h, NNReal.coe_zero, integral_zero]

theorem energy_of_unit_weight : D.quadratic_form_energy_quadratic_form_energy_orthogonality β E a 1 = val ((D.product_D_functional β fun α => E (some α)).step a) * Real.log p := by
  rw [quadratic_form_energy_quadratic_form_energy_orthogonality, D.one _ (hE.multiset_nil none),
    step_function_structure_entropy_decomposition_determinant.inner_product_factorization (val_step_mul_independence (hE.family_property_independence fun α => Option.some_ne_none α) (D.step_map_is_measurable hβ hE)),
    gaussian_variance_eq_entropy (hE.multiset_nil none).1, (hE.multiset_nil none).H, ZMod.card]

private abbrev option_card_weight (σ : Type) : Option σ → ℕ
  | none => 2
  | some _ => 1

theorem energy_invariant_under_sqrt2_scaling (hγ : measurable_bdd_above_condition p γ) : D.quadratic_form_energy_quadratic_form_energy_orthogonality β E a (γ ∘ scaled_log_quotient p √2) = D.quadratic_form_energy_quadratic_form_energy_orthogonality β E a γ := by
  have hr : measurable_bdd_above_condition p (γ ∘ scaled_log_quotient p √2) := hγ.scaled_log_quotient (Real.sqrt_pos.2 two_pos)
  obtain ⟨E', h_k_exists⟩ := exists_independent_zmod_family p (Σ o, Fin (option_card_weight σ o))
  obtain ⟨M₀, φ, ψ, hφ, hψ, x, x', -, hx⟩ := D.curried_module (option_card_weight σ) (by rintro (_ | _) <;> simp) hE h_k_exists
  let i : Fin 2 → Option σ → Σ o, Fin (option_card_weight σ o) := fun l o => o.elim ⟨none, l⟩ fun α => ⟨some α, 0⟩
  have hi : ∀ l, Function.Injective (i l) := fun l =>
    Function.LeftInverse.injective (g := Sigma.fst) (by rintro (_ | _) <;> rfl)
  have pair_AD_satisfies := fun l => h_k_exists.sub_reindex_invariant (hi l)
  set y := D.product_D_functional β fun α => E' ⟨some α, 0⟩ with hy
  have successor_x : stabilizer_of_fixed_point (fun ω α => E' ⟨some α, 0⟩ ω) y := D.step_map_is_measurable hβ (pair_AD_satisfies 0)
  have transfer : D.quadratic_form_energy_quadratic_form_energy_orthogonality β E a γ = step_function_structure_entropy_decomposition_determinant.second_moment_above_threshold ((NNReal.sqrt 2)⁻¹ • box_finset_sum Finset.univ fun l : Fin 2 =>
      D.convolution_identity_D (γ ∘ scaled_log_quotient p √2) (E' ⟨none, l⟩)) y a := by
    have left : finite_strict_complete_distance.cone_maps_to_cone φ hφ (box_finset_sum Finset.univ fun α => x (some α, ⟨β α, hβ α⟩)) = D.product_D_functional β fun α => E (some α) := by
      rw [map_preserves_finset_sum]
      exact congrArg _ (funext fun α => (hx (some α) ⟨β α, hβ α⟩).1)
    have right : finite_strict_complete_distance.cone_maps_to_cone ψ hψ (box_finset_sum Finset.univ fun α => x (some α, ⟨β α, hβ α⟩)) = y := by
      rw [map_preserves_finset_sum]
      refine congrArg _ (funext fun α => (hx (some α) ⟨β α, hβ α⟩).2.trans ?_)
      simpa [box_finset_sum] using D.D_invariant_under_sqrt_composition (hβ α) (h_k_exists.multiset_nil _) (q := 1) (n := 0) rfl
    rw [quadratic_form_energy_quadratic_form_energy_orthogonality, ← (hx none ⟨γ, hγ⟩).1, ← left, map_preserves_binary_operation, ← map_preserves_binary_operation ψ hψ, right, (hx none ⟨γ, hγ⟩).2]
    simp only [Nat.cast_ofNat]
  obtain ⟨ν, _, Φ, rep⟩ := D.exists_bounded_finite_set h_k_exists id (fun j => j.1.elim (γ ∘ scaled_log_quotient p √2) β)
    (by rintro ⟨_ | α, l⟩; exacts [hr, hβ α])
  have ry : Φ.Rep _ y := flat_rep_sum_preservation _ fun α => rep ⟨some α, 0⟩
  have rho_x_equals_T : ∀ l : Fin 2, Φ.Rep (fun ω => ω ⟨none, l⟩) (D.convolution_identity_D (γ ∘ scaled_log_quotient p √2) (E' ⟨none, l⟩)) := fun l => rep ⟨none, l⟩
  have r₀ := rho_x_equals_T 0
  have r₁ := rho_x_equals_T 1
  have finite_sum_preserves_class := flat_rep_sum_preservation Finset.univ rho_x_equals_T
  have two : (box_finset_sum Finset.univ fun l : Fin 2 => D.convolution_identity_D (γ ∘ scaled_log_quotient p √2) (E' ⟨none, l⟩)) =
      D.convolution_identity_D (γ ∘ scaled_log_quotient p √2) (E' ⟨none, 0⟩) ⊞₂ D.convolution_identity_D (γ ∘ scaled_log_quotient p √2) (E' ⟨none, 1⟩) :=
    step_function_structure_entropy_decomposition_determinant.Flat.unique_2 (by simpa only [Fin.sum_univ_two] using finite_sum_preserves_class) (Φ.add r₀ r₁)
  have greedy_orthogonal_outside : inner_product_form (D.convolution_identity_D (γ ∘ scaled_log_quotient p √2) (E' ⟨none, 0⟩)) (D.convolution_identity_D (γ ∘ scaled_log_quotient p √2) (E' ⟨none, 1⟩)) = 0 :=
    D.orthogonality_independent_components hr h_k_exists (i := fun _ : Unit => ⟨none, 1⟩) (by simp)
      (((D.eqv _ hr).path_independent_of_z (h_k_exists.multiset_nil _)).mono fun _ _ e => congrFun e ())
  rw [transfer, two, step_function_structure_entropy_decomposition_determinant.Flat.flat_energy_smul (Φ.add r₀ r₁) ry, D.flat_energy_additivity hr (h_k_exists.multiset_nil _) h_k_exists.1 (D.digit_projection_d_apply hr h_k_exists _)
    (successor_x.mono fun _ _ e => funext fun α => congrFun e _) greedy_orthogonal_outside (D.orthogonality_independent_components hr h_k_exists (by simp) successor_x) r₀ r₁ ry]
  have e₀ := D.energy_independent_of_embedding hβ hE a hr (pair_AD_satisfies 0)
  have e₁ := D.energy_independent_of_embedding hβ hE a hr (pair_AD_satisfies 1)
  change _ = _ * (D.quadratic_form_energy_quadratic_form_energy_orthogonality β (fun o => E' (i 0 o)) a _ + D.quadratic_form_energy_quadratic_form_energy_orthogonality β (fun o => E' (i 1 o)) a _)
  rw [← e₀, ← e₁, NNReal.coe_inv, inv_pow, ← NNReal.coe_pow, NNReal.sq_sqrt, NNReal.coe_ofNat]
  ring

omit hβ in
private theorem indicator_energy_equals_real_measure {I : Set ℝ} (hI : MeasurableSet I) :
    norm_from_origin (D.convolution_identity_D (I.indicator 1) (E none)) ^ 2 = D.m.real I := by
  have invariant_extends_to_all_levels : measurable_bdd_above_condition p (I.indicator 1) := (measurable_bdd_above_condition.const 1).admissible_indicator hI
  rw [← dist_self_eq_norm_sq, D.up_n_eq_low_iff invariant_extends_to_all_levels invariant_extends_to_all_levels (hE.multiset_nil none), ← integral_indicator_one hI]
  congr 1
  ext μ
  by_cases hμ : μ ∈ I <;> simp [hμ]

theorem energy_of_indicator (hp : 3 ≤ p) {I : Set ℝ} (hI : MeasurableSet I) :
    D.quadratic_form_energy_quadratic_form_energy_orthogonality β E a (I.indicator 1) = val ((D.product_D_functional β fun α => E (some α)).step a) * D.m.real I := by
  have := D.measure_D_is_finite
  have invariant_extends_to_all_levels : ∀ {I : Set ℝ}, MeasurableSet I → measurable_bdd_above_condition p (I.indicator 1) := (measurable_bdd_above_condition.const 1).admissible_indicator
  have le : ∀ I, MeasurableSet I → D.quadratic_form_energy_quadratic_form_energy_orthogonality β E a (I.indicator 1) ≤ D.m.real I := fun I hI =>
    (step_function_structure_entropy_decomposition_determinant.inner_product_le_norm_sq _ _ _).trans_eq (D.indicator_energy_equals_real_measure hE hI)
  obtain ⟨ν, _, hν⟩ := extend_additive_set_function_to_measure D.m (fun I => D.quadratic_form_energy_quadratic_form_energy_orthogonality β E a (I.indicator 1))
    (fun _ _ => step_function_structure_entropy_decomposition_determinant.second_moment_nonneg _ _ _) le fun I I' hI hI' hd => by
      rw [Set.indicator_union_of_disjoint hd, ← D.energy_additive_on_disjoint_supports hβ hE a (invariant_extends_to_all_levels hI) (invariant_extends_to_all_levels hI') fun μ => by
        rw [← Set.inter_indicator_mul, hd.inter_eq, Set.indicator_empty]]
      rfl
  have total := hν _ .univ
  rw [Set.indicator_univ, D.energy_of_unit_weight hβ hE] at total
  obtain ⟨s, hs⟩ : ∃ s : ℝ≥0, val ((D.product_D_functional β fun α => E (some α)).step a) = s := ⟨⟨_, valued_complete_lattice.val_nonneg_orthogonal_pair_lattice_steps_2 _⟩, rfl⟩
  rw [hs] at total ⊢
  rw [← hν I hI]
  rcases eq_or_ne s 0 with rfl | h0
  · exact le_antisymm ((measureReal_mono I.subset_univ).trans_eq (by simpa using total))
      (by simp)
  have supp : ν (Set.Ico 1 (p : ℝ))ᶜ = 0 := (measureReal_eq_zero_iff).1 (le_antisymm (by
    rw [hν _ measurableSet_Ico.compl]
    exact (le _ measurableSet_Ico.compl).trans_eq ((measureReal_eq_zero_iff).2 D.complement_Ico_measure_zero)) measureReal_nonneg)
  have inv : ν.map (scaled_log_quotient p √2) = ν := Measure.ext fun I hI => (measureReal_eq_measureReal_iff).1 (by
    rw [map_measureReal_apply (measurable_power_map _) hI, hν _ (measurable_power_map _ hI), hν _ hI,
      ← D.energy_invariant_under_sqrt2_scaling hβ hE a (invariant_extends_to_all_levels hI)]
    rfl)
  have eq := measure_uniqueness_log_p hp (s⁻¹ • ν) (by rw [Measure.smul_apply, supp, _root_.smul_zero])
    (by rw [measureReal_nnreal_smul_apply, total, NNReal.coe_inv, inv_mul_cancel_left₀ (NNReal.coe_ne_zero.2 h0)])
    (by rw [Measure.map_smul _ (measurable_power_map _).aemeasurable, inv])
  rw [D.D_measure_eq_canonical hp, ← eq, measureReal_nnreal_smul_apply, NNReal.coe_inv, mul_inv_cancel_left₀ (NNReal.coe_ne_zero.2 h0)]

private theorem energy_of_simple_function (hp : 3 ≤ p) (f : SimpleFunc ℝ ℝ≥0) :
    D.quadratic_form_energy_quadratic_form_energy_orthogonality β E a f = val ((D.product_D_functional β fun α => E (some α)).step a) * norm_from_origin (D.convolution_identity_D f (E none)) ^ 2 := by
  induction f using SimpleFunc.induction with
  | @const c I hI =>
    have e : ⇑(SimpleFunc.piecewise I hI (SimpleFunc.const ℝ c) (SimpleFunc.const ℝ 0)) = c • I.indicator 1 := by
      ext μ
      by_cases hμ : μ ∈ I <;> simp [hμ]
    have invariant_extends_to_all_levels : measurable_bdd_above_condition p (I.indicator 1) := (measurable_bdd_above_condition.const 1).admissible_indicator hI
    rw [e, D.energy_scales_quadratically hβ hE a invariant_extends_to_all_levels, D.smul invariant_extends_to_all_levels (hE.multiset_nil none), norm_smul_normed_cone_structure, mul_pow, D.indicator_energy_equals_real_measure hE hI,
      D.energy_of_indicator hβ hE a hp hI]
    ring
  | @add f g hd hf hg =>
    have pf : measurable_bdd_above_condition p f := simple_func_satisfies_property f
    have poly_grade : measurable_bdd_above_condition p g := simple_func_satisfies_property g
    have zero : ∀ μ, f μ * g μ = 0 := fun μ => by
      by_contra h
      exact Set.disjoint_left.1 hd (left_ne_zero_of_mul h) (right_ne_zero_of_mul h)
    rw [SimpleFunc.coe_add, D.energy_additive_on_disjoint_supports hβ hE a pf poly_grade zero, hf, hg, D.add pf poly_grade (hE.multiset_nil none), norm_add_sq_x,
      D.up_n_eq_low_iff pf poly_grade (hE.multiset_nil none)]
    simp only [← NNReal.coe_mul, zero, NNReal.coe_zero, integral_zero]
    ring

theorem energy_general_formula (hp : 3 ≤ p) (hγ : measurable_bdd_above_condition p γ) :
    D.quadratic_form_energy_quadratic_form_energy_orthogonality β E a γ = val ((D.product_D_functional β fun α => E (some α)).step a) * norm_from_origin (D.convolution_identity_D γ (E none)) ^ 2 := by
  have := D.measure_D_is_finite
  obtain ⟨f, hf⟩ := hγ.approximate_by_simple_funcs_L2 D.complement_Ico_measure_zero
  have of_target : Tendsto (fun n => dist (D.convolution_identity_D (f n) (E none)) (D.convolution_identity_D γ (E none))) atTop (𝓝 0) := by
    simpa only [← D.rep_distance_squared (simple_func_satisfies_property _) hγ (hE.multiset_nil none), Real.sqrt_sq dist_nonneg, Real.sqrt_zero]
      using hf.sqrt
  have tendsto_sqrt_energy : Tendsto (fun n => √(D.quadratic_form_energy_quadratic_form_energy_orthogonality β E a (f n))) atTop (𝓝 √(D.quadratic_form_energy_quadratic_form_energy_orthogonality β E a γ)) :=
    tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
      (fun n => D.energy_sqrt_lipschitz hβ hE a (simple_func_satisfies_property _) hγ) of_target)
  have h_dist_bound_6 := ((((tendsto_iff_dist_tendsto_zero.2 of_target).dist (tendsto_const_nhds (x := 0))).pow 2).const_mul
    (val ((D.product_D_functional β fun α => E (some α)).step a))).sqrt
  simp only [D.energy_of_simple_function hβ hE a hp] at tendsto_sqrt_energy
  exact (Real.sqrt_inj (step_function_structure_entropy_decomposition_determinant.second_moment_nonneg _ _ _) (mul_nonneg (valued_complete_lattice.val_nonneg_orthogonal_pair_lattice_steps_2 _) (sq_nonneg _))).1
    (tendsto_nhds_unique tendsto_sqrt_energy h_dist_bound_6)
end dense_data_structure

end entropy_decomposition_determinant.probabilistic_independence_bounds
