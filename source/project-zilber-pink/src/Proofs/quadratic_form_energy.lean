module

public import Proofs.independent_family_properties

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

set_option linter.dupNamespace false

noncomputable section

namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
open _root_.entropy_decomposition_determinant _root_.entropy_decomposition_determinant.probabilistic_independence_bounds

open normed_smul_metric_space katet_metric_space

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] (D : dense_data_structure W)

namespace dense_data_structure

variable {σ : Type} [Fintype σ] [DecidableEq σ] {β : σ → ℝ → ℝ≥0} (hβ : ∀ α, measurable_bdd_above_on_Ico p (β α))
  {E : Option σ → saturation_set → ZMod p} (hE : proper_analytic_action_data fun ω o => E o ω) {γ γ' : ℝ → ℝ≥0} (a : ℝ)

def quadratic_form_energy_quadratic_form_energy_orthogonality (β : σ → ℝ → ℝ≥0) (E : Option σ → saturation_set → ZMod p) (a : ℝ) (γ : ℝ → ℝ≥0) : ℝ :=
  step_function_structure_entropy_decomposition_determinant.second_moment_above_threshold (D.convolution_decomposition_under_partition γ (E none)) (D.combine_integrals β fun α => E (some α)) a

private lemma measurable_some_restriction {E : Option σ → saturation_set → ZMod p}
    (hE : proper_analytic_action_data fun ω o => E o ω) : proper_analytic_action_data fun ω α => E (some α) ω :=
  proper_analytic_action_data.indep_family_reindex hE (Option.some_injective σ)

private lemma tower_step_measurable (D : dense_data_structure W)
    {β : σ → ℝ → NNReal} (hβ : ∀ α, measurable_bdd_above_on_Ico p (β α)) {E : Option σ → saturation_set → ZMod p}
    (hE : proper_analytic_action_data fun ω o => E o ω) :
    stabilizer_of_coloring (fun ω o => E o ω) (D.combine_integrals β fun α => E (some α)) :=
  stabilizer_of_coloring.mono (dense_data_structure.combined_element_in_independent_family D hβ (measurable_some_restriction hE))
    fun _ _ hω => funext fun α => congrFun hω (some α)

private lemma existence_flat_measure_representations (D : dense_data_structure W)
    {β : σ → ℝ → NNReal} (hβ : ∀ α, measurable_bdd_above_on_Ico p (β α)) {E : Option σ → saturation_set → ZMod p}
    (hE : proper_analytic_action_data fun ω o => E o ω) {γ γ' : ℝ → NNReal} (hγ : measurable_bdd_above_on_Ico p γ) (hγ' : measurable_bdd_above_on_Ico p γ') :
    ∃ (ν : Measure (Option (Option σ) → ℝ)) (_ : IsFiniteMeasure ν)
      (Φ : step_function_structure_entropy_decomposition_determinant.Flat (W.M.Sub Unit) ν) (f f' g : (Option (Option σ) → ℝ) → ℝ),
      Φ.Rep f (D.convolution_decomposition_under_partition γ (E none)) ∧ Φ.Rep f' (D.convolution_decomposition_under_partition γ' (E none)) ∧
        Φ.Rep g (D.combine_integrals β fun α => E (some α)) := by
  obtain ⟨ν, hν, Φ, hΦ⟩ := dense_data_structure.existence_of_flat_representative D hE
    (J := Option (Option σ))
    (fun j => j.elim none id) (fun j => j.elim γ' fun o => o.elim γ β)
    (by rintro (_ | _ | α); exacts [hγ', hγ, hβ α])
  exact ⟨ν, hν, Φ, fun ω => ω (some none), fun ω => ω none, fun ω => ∑ α, ω (some (some α)),
    hΦ (some none), hΦ none, flat_rep_sum Finset.univ fun α => hΦ (some (some α))⟩

private lemma indicator_measurable_p {I : Set ℝ} (hI : MeasurableSet I) : measurable_bdd_above_on_Ico p (I.indicator 1) :=
  ⟨measurable_one.indicator hI, ⟨1, by
    rintro _ ⟨μ, -, rfl⟩
    by_cases hμ : μ ∈ I <;> simp [hμ]⟩⟩

private lemma squared_integral_equals_measure (D : dense_data_structure W)
    {e : saturation_set → ZMod p} (he : proper_analytic_action_data e) {I : Set ℝ} (hI : MeasurableSet I) :
    normed_smul_metric_space.p_adic_norm_formula (D.convolution_decomposition_under_partition (I.indicator 1) e) ^ 2 = D.m.real I := by
  rw [← normed_smul_metric_space.norm_sq_eq_sq_norm, dense_data_structure.invariant_2 D (indicator_measurable_p hI)
    (indicator_measurable_p hI) he]
  have hsq : ∀ μ, ((I.indicator 1 μ : NNReal) : ℝ) * (I.indicator 1 μ : NNReal) =
      I.indicator (1 : ℝ → ℝ) μ := by
    intro μ
    by_cases hμ : μ ∈ I <;> simp [hμ]
  simp_rw [hsq]
  exact integral_indicator_one hI

include hβ hE

omit [W.IsDense] in
theorem independent_of_E_quadratic_form_energy_orthogonality (hγ : measurable_bdd_above_on_Ico p γ) {E' : Option σ → saturation_set → ZMod p} (h_k_exists_3 : proper_analytic_action_data fun ω o => E' o ω) :
    D.quadratic_form_energy_quadratic_form_energy_orthogonality β E a γ = D.quadratic_form_energy_quadratic_form_energy_orthogonality β E' a γ := by
  obtain ⟨g, hg⟩ := proper_analytic_action_data.equiv_basis_exists hE h_k_exists_3
  have hb : g • D.convolution_decomposition_under_partition γ (E none) = D.convolution_decomposition_under_partition γ (E' none) := by
    rw [D.eqv γ hγ g _ (proper_analytic_action_data.one_2 hE none), hg]
  have hr : g • D.combine_integrals β (fun α => E (some α)) = D.combine_integrals β fun α => E' (some α) := by
    rw [dense_data_structure.group_action_on_combined_element D g hβ (measurable_some_restriction hE)]
    simp only [hg]
  show step_function_structure_entropy_decomposition_determinant.second_moment_above_threshold _ _ a = step_function_structure_entropy_decomposition_determinant.second_moment_above_threshold _ _ a
  rw [← hb, ← hr, group_action_preserves_distance]

theorem scaling_quadratic (hγ : measurable_bdd_above_on_Ico p γ) (c : ℝ≥0) : D.quadratic_form_energy_quadratic_form_energy_orthogonality β E a (c • γ) = c ^ 2 * D.quadratic_form_energy_quadratic_form_energy_orthogonality β E a γ := by
  obtain ⟨ν, hν, Φ, f, -, g, hf, -, hg⟩ := existence_flat_measure_representations D hβ hE hγ hγ
  show step_function_structure_entropy_decomposition_determinant.second_moment_above_threshold _ _ a = _ * step_function_structure_entropy_decomposition_determinant.second_moment_above_threshold _ _ a
  rw [dense_data_structure.smul D hγ (proper_analytic_action_data.one_2 hE none)]
  exact step_function_structure_entropy_decomposition_determinant.Flat.flat_cross_energy_smul hf hg c a

theorem sqrt_lipschitz (hγ : measurable_bdd_above_on_Ico p γ) (hγ' : measurable_bdd_above_on_Ico p γ') :
    |√(D.quadratic_form_energy_quadratic_form_energy_orthogonality β E a γ) - √(D.quadratic_form_energy_quadratic_form_energy_orthogonality β E a γ')| ≤ dist (D.convolution_decomposition_under_partition γ (E none)) (D.convolution_decomposition_under_partition γ' (E none)) := by
  obtain ⟨ν, hν, Φ, f, f', g, hf, hf', hg⟩ := existence_flat_measure_representations D hβ hE hγ hγ'
  exact step_function_structure_entropy_decomposition_determinant.Flat.flat_cross_energy_lipschitz hf hf' hg a

theorem additive_on_disjoint (hγ : measurable_bdd_above_on_Ico p γ) (hγ' : measurable_bdd_above_on_Ico p γ') (h : ∀ μ, γ μ * γ' μ = 0) :
    D.quadratic_form_energy_quadratic_form_energy_orthogonality β E a (γ + γ') = D.quadratic_form_energy_quadratic_form_energy_orthogonality β E a γ + D.quadratic_form_energy_quadratic_form_energy_orthogonality β E a γ' := by
  obtain ⟨ν, hν, Φ, f, f', g, hf, hf', hg⟩ := existence_flat_measure_representations D hβ hE hγ hγ'
  have he := proper_analytic_action_data.one_2 hE none
  have hz := dense_data_structure.combined_element_in_independent_family D hβ (measurable_some_restriction hE)
  have hip : normed_smul_metric_space.fin_sum_inclusion (D.convolution_decomposition_under_partition γ (E none)) (D.convolution_decomposition_under_partition γ' (E none)) = 0 := by
    rw [dense_data_structure.invariant_2 D hγ hγ' he]
    simp [← NNReal.coe_mul, h]
  have h_triple_bound_3 : normed_smul_metric_space.fin_sum_inclusion (D.convolution_decomposition_under_partition γ (E none)) (D.combine_integrals β fun α => E (some α)) = 0 :=
    dense_data_structure.orthogonality_of_distinct_indices D hγ hE (i := some) (fun t => Option.some_ne_none t) hz
  show step_function_structure_entropy_decomposition_determinant.second_moment_above_threshold _ _ a = step_function_structure_entropy_decomposition_determinant.second_moment_above_threshold _ _ a + step_function_structure_entropy_decomposition_determinant.second_moment_above_threshold _ _ a
  rw [dense_data_structure.add D hγ hγ' he]
  exact dense_data_structure.convolution_additivity_orthogonal D hγ he hE.1
    (dense_data_structure.eval_is_nonneg D hγ' hE none) (tower_step_measurable D hβ hE) hip h_triple_bound_3 hf hf' hg a

theorem of_constant_one_quadratic_form_energy_orthogonality : D.quadratic_form_energy_quadratic_form_energy_orthogonality β E a 1 = val ((D.combine_integrals β fun α => E (some α)).step a) * Real.log p := by
  have he := proper_analytic_action_data.one_2 hE none
  have hind := proper_analytic_action_data.indep_element_vs_rest hE (a := none) (i := some)
    fun t => Option.some_ne_none t
  have hz := dense_data_structure.combined_element_in_independent_family D hβ (measurable_some_restriction hE)
  show step_function_structure_entropy_decomposition_determinant.second_moment_above_threshold _ _ a = _
  rw [D.one _ he, step_function_structure_entropy_decomposition_determinant.eq_under_independence (val_mul_on_independent_step hind hz) a,
    norm_sq_W_eq_H he.1, proper_analytic_action_data.H he, ZMod.card]

private abbrev option_card_weight (σ : Type) : Option σ → ℕ
  | none => 2
  | some _ => 1

theorem invariant_under_composition (hγ : measurable_bdd_above_on_Ico p γ) : D.quadratic_form_energy_quadratic_form_energy_orthogonality β E a (γ ∘ compose_power_map p √2) = D.quadratic_form_energy_quadratic_form_energy_orthogonality β E a γ := by
  let q : Option σ → ℕ := fun o => o.elim 2 fun _ => 1
  have hq : ∀ o, 0 < q o := by rintro (_ | _) <;> simp [q]
  obtain ⟨E', h_k_exists_3⟩ := exists_indep_zmod_family p ((o : Option σ) × Fin (q o))
  obtain ⟨M₀, φ, ψ, hφ, hψ, x, -, -, hx⟩ := dense_data_structure.exists_homomorphism_with_evaluation_property D q hq hE h_k_exists_3
  have h2 : (√2 : ℝ) = √((2 : ℕ) : ℝ) := by norm_num
  rw [h2]
  set h_scaled_log_def := γ ∘ compose_power_map p √((2 : ℕ) : ℝ)
  have h_gamma_bound_7 : measurable_bdd_above_on_Ico p h_scaled_log_def := measurable_bdd_above_on_Ico.compose_power_map hγ (Real.sqrt_pos.2 (by norm_num))
  let i : Fin 2 → Option σ → (o : Option σ) × Fin (q o) := fun l o =>
    o.elim ⟨none, l⟩ fun α => ⟨some α, ⟨0, Nat.one_pos⟩⟩
  have hi : ∀ l, Function.Injective (i l) := by
    intro l
    rintro (_ | α) (_ | α') hh
    · rfl
    · exact absurd (congrArg Sigma.fst hh) nofun
    · exact absurd (congrArg Sigma.fst hh) nofun
    · exact congrArg some (Option.some.inj (congrArg Sigma.fst hh))
  let b : Fin 2 → W.M.F := fun l => D.convolution_decomposition_under_partition h_scaled_log_def (E' (i l none))
  let y : W.M.F := D.combine_integrals β fun α => E' (i 0 (some α))
  have h_eisenstein_data : ∀ l, proper_analytic_action_data fun ω o => E' (i l o) ω := fun l => proper_analytic_action_data.indep_family_reindex h_k_exists_3 (hi l)
  have hbx : D.convolution_decomposition_under_partition γ (E none) = finite_strict_complete_distance.lift_filter_from_submodule φ hφ (x (none, ⟨γ, hγ⟩)) := (hx none ⟨γ, hγ⟩).1.symm
  have hrx : (D.combine_integrals β fun α => E (some α)) =
      finite_strict_complete_distance.lift_filter_from_submodule φ hφ (span_of_finset_pairwise Finset.univ fun α => x (some α, ⟨β α, hβ α⟩)) := by
    rw [flat_rep_sum_commutes]
    exact congrArg _ <| funext fun α => (hx (some α) ⟨β α, hβ α⟩).1.symm
  have h_height_bound_9 : finite_strict_complete_distance.lift_filter_from_submodule ψ hψ (x (none, ⟨γ, hγ⟩)) =
      (NNReal.sqrt ((2 : ℕ) : NNReal))⁻¹ • span_of_finset_pairwise (Finset.univ : Finset (Fin 2)) b :=
    (hx none ⟨γ, hγ⟩).2
  have h_cone_maps_to : finite_strict_complete_distance.lift_filter_from_submodule ψ hψ (span_of_finset_pairwise Finset.univ fun α => x (some α, ⟨β α, hβ α⟩)) = y := by
    rw [flat_rep_sum_commutes]
    refine congrArg (span_of_finset_pairwise Finset.univ) (funext fun α => ?_)
    have hs : NNReal.sqrt ((q (some α) : ℕ) : NNReal) = 1 := by simp [q]
    have house_one_le_one_house_function_and_theta_polynomials : (Finset.univ : Finset (Fin (q (some α)))) = {⟨0, Nat.one_pos⟩} :=
      Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.mem_univ _, fun l _ => Fin.ext (by
        have := l.2
        simp only [q, Option.elim_some] at this
        simp only
        omega)⟩
    rw [(hx (some α) ⟨β α, hβ α⟩).2, hs, inv_one, one_smul, house_one_le_one_house_function_and_theta_polynomials]
    simp only [span_of_finset_pairwise, Finset.toList_singleton, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
    rw [op_commutativity, midpoint_zero_left]
    exact dense_data_structure.integral_invariant_under_composition D (hβ α) (proper_analytic_action_data.one_2 h_k_exists_3 _) (q := q (some α)) (n := 0)
      (by simp [q])
  obtain ⟨ν, hν, Φ, hΦ⟩ := dense_data_structure.existence_of_flat_representative D h_k_exists_3 (J := Fin 2 ⊕ σ)
    (Sum.elim (fun l => i l none) fun α => i 0 (some α)) (Sum.elim (fun _ => h_scaled_log_def) β)
    (by rintro (_ | α); exacts [h_gamma_bound_7, hβ α])
  have hb : ∀ l, Φ.Rep (fun ω => ω (Sum.inl l)) (b l) := fun l => hΦ (Sum.inl l)
  have hy : Φ.Rep (fun ω => ∑ α, ω (Sum.inr α)) y := flat_rep_sum Finset.univ fun α => hΦ (Sum.inr α)
  have hB : span_of_finset_pairwise Finset.univ b = normed_smul_metric_space.box (b 0) (b 1) := by
    have := flat_rep_sum Finset.univ hb
    simp only [Fin.sum_univ_two] at this
    exact step_function_structure_entropy_decomposition_determinant.Flat.lift_ae_eq_implies_eq this (Φ.add (hb 0) (hb 1))
  have h_stabilizer_9 : stabilizer_of_coloring (fun ω (_ : Unit) => E' (i 1 none) ω) (b 1) :=
    stabilizer_of_coloring.mono (Eqv.span_implies (D.eqv h_scaled_log_def h_gamma_bound_7) (proper_analytic_action_data.one_2 h_k_exists_3 _))
      fun _ _ hω => congrFun hω ()
  have of_add_eq : stabilizer_of_coloring (fun ω α => E' (i 0 (some α)) ω) y :=
    dense_data_structure.combined_element_in_independent_family D hβ (proper_analytic_action_data.indep_family_reindex h_k_exists_3 fun α α' hh => Option.some.inj (hi 0 hh))
  have hip : normed_smul_metric_space.fin_sum_inclusion (b 0) (b 1) = 0 :=
    dense_data_structure.orthogonality_of_distinct_indices D h_gamma_bound_7 h_k_exists_3 (i := fun _ : Unit => i 1 none)
      (fun _ hh => absurd (congrArg (fun s => s.2.val) hh) (by simp [i])) h_stabilizer_9
  have h_triple_bound_3 : normed_smul_metric_space.fin_sum_inclusion (b 0) y = 0 :=
    dense_data_structure.orthogonality_of_distinct_indices D h_gamma_bound_7 h_k_exists_3 (i := fun α => i 0 (some α))
      (fun _ hh => by have := congrArg Sigma.fst hh; simp [i] at this) of_add_eq
  have hsplit : step_function_structure_entropy_decomposition_determinant.second_moment_above_threshold (normed_smul_metric_space.box (b 0) (b 1)) y a = step_function_structure_entropy_decomposition_determinant.second_moment_above_threshold (b 0) y a + step_function_structure_entropy_decomposition_determinant.second_moment_above_threshold (b 1) y a :=
    dense_data_structure.convolution_additivity_orthogonal D h_gamma_bound_7 (proper_analytic_action_data.one_2 h_k_exists_3 _) h_k_exists_3.1
      (dense_data_structure.eval_is_nonneg D h_gamma_bound_7 h_k_exists_3 _)
      (stabilizer_of_coloring.mono of_add_eq fun _ _ hω => funext fun α => congrFun hω _)
      hip h_triple_bound_3 (hb 0) (hb 1) hy a
  have hconj : ∀ l, step_function_structure_entropy_decomposition_determinant.second_moment_above_threshold (b l) y a = D.quadratic_form_energy_quadratic_form_energy_orthogonality β E a h_scaled_log_def := by
    intro l
    rw [← independent_of_E_quadratic_form_energy_orthogonality D hβ (h_eisenstein_data l) a h_gamma_bound_7 hE]
    rfl
  show _ = step_function_structure_entropy_decomposition_determinant.second_moment_above_threshold _ _ a
  rw [hbx, hrx, isometry_preserves_distance_probabilistic_independence_bounds_4, ← isometry_preserves_distance_probabilistic_independence_bounds_4 ψ hψ, h_height_bound_9, h_cone_maps_to, hB,
    step_function_structure_entropy_decomposition_determinant.Flat.flat_cross_energy_smul (Φ.add (hb 0) (hb 1)) hy, hsplit, hconj, hconj]
  have hc : (((NNReal.sqrt ((2 : ℕ) : NNReal))⁻¹ : NNReal) : ℝ) ^ 2 = 1 / 2 := by
    push_cast
    rw [inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [hc]
  ring

theorem of_indicator_quadratic_form_energy_orthogonality (hp : 3 ≤ p) {I : Set ℝ} (hI : MeasurableSet I) :
    D.quadratic_form_energy_quadratic_form_energy_orthogonality β E a (I.indicator 1) = val ((D.combine_integrals β fun α => E (some α)).step a) * D.m.real I := by
  have he := proper_analytic_action_data.one_2 hE none
  have := dense_data_structure.measure_is_finite_quadratic_form_energy_orthogonality D
  set s := val ((D.combine_integrals β fun α => E (some α)).step a)
  obtain ⟨ν, hν, h_val_bound_12⟩ := exists_measure_from_set_function D.m (fun J => D.quadratic_form_energy_quadratic_form_energy_orthogonality β E a (J.indicator 1))
    (fun _ _ => step_function_structure_entropy_decomposition_determinant.nonneg_orthogonal_pair_lattice_steps_3 _ _ _)
    (fun _ left_kernel_of_one_minus_eps => (step_function_structure_entropy_decomposition_determinant.le_sq_orthogonal_pair_lattice_steps _ _ _).trans (squared_integral_equals_measure D he left_kernel_of_one_minus_eps).le)
    (fun J J' left_kernel_of_one_minus_eps hJ' hd => by
      rw [Set.indicator_union_of_disjoint hd]
      refine additive_on_disjoint D hβ hE a (indicator_measurable_p left_kernel_of_one_minus_eps) (indicator_measurable_p hJ') fun μ => ?_
      by_cases hμ : μ ∈ J
      · simp [hμ, Set.disjoint_left.1 hd hμ]
      · simp [hμ])
  have huniv : ν.real Set.univ = s * Real.log p := by
    rw [h_val_bound_12 _ MeasurableSet.univ, Set.indicator_univ]
    exact of_constant_one_quadratic_form_energy_orthogonality D hβ hE a
  rw [← h_val_bound_12 I hI, dense_data_structure.dense_system_measure_is_canonical D hp]
  have nonvanishing_log_representation : 0 < Real.log p := Real.log_pos (by exact_mod_cast (by omega : 1 < p))
  rcases eq_or_ne s 0 with h0 | h0
  · rw [h0, zero_mul] at huniv ⊢
    exact le_antisymm (huniv ▸ measureReal_mono (Set.subset_univ I)) measureReal_nonneg
  have hs : 0 < s := by
    rcases lt_or_gt_of_ne h0 with h1 | h1
    · nlinarith [measureReal_nonneg (μ := ν) (s := Set.univ)]
    · exact h1
  have hsupp : ν (Set.Ico 1 (p : ℝ))ᶜ = 0 := by
    have left_kernel_of_one_minus_eps : MeasurableSet (Set.Ico 1 (p : ℝ))ᶜ := measurableSet_Ico.compl
    have hle := (h_val_bound_12 _ left_kernel_of_one_minus_eps).trans_le ((step_function_structure_entropy_decomposition_determinant.le_sq_orthogonal_pair_lattice_steps _ _ _).trans (squared_integral_equals_measure D he left_kernel_of_one_minus_eps).le)
    have hm0 : D.m.real (Set.Ico 1 (p : ℝ))ᶜ = 0 := by
      simp [measureReal_def, dense_data_structure.measure_complement_ico_zero D]
    rw [hm0] at hle
    exact (measureReal_eq_zero_iff (measure_ne_top ν _)).1 (le_antisymm hle measureReal_nonneg)
  have h_rotation_invariant : Measure.map (compose_power_map p √2) ν = ν := by
    refine Measure.ext fun J left_kernel_of_one_minus_eps => ?_
    have hJ' : MeasurableSet (compose_power_map p √2 ⁻¹' J) := power_map_measurable _ left_kernel_of_one_minus_eps
    rw [Measure.map_apply (power_map_measurable (p := p) _) left_kernel_of_one_minus_eps, ← ENNReal.toReal_eq_toReal_iff'
      (measure_ne_top ν _) (measure_ne_top ν _)]
    change ν.real _ = ν.real _
    rw [h_val_bound_12 _ hJ', h_val_bound_12 _ left_kernel_of_one_minus_eps]
    have hind : (compose_power_map p √2 ⁻¹' J).indicator (1 : ℝ → NNReal) = J.indicator 1 ∘ compose_power_map p √2 := by
      funext μ
      by_cases hμ : compose_power_map p √2 μ ∈ J <;> simp [hμ]
    rw [hind]
    exact invariant_under_composition D hβ hE a (indicator_measurable_p left_kernel_of_one_minus_eps)
  set c : NNReal := (Real.toNNReal s)⁻¹
  have hc : (c : ℝ) = s⁻¹ := by simp [c, hs.le]
  have finrank_eq_3 : ∀ J, (c • ν).real J = s⁻¹ * ν.real J := fun J => by
    simp [measureReal_def, hc]
  have h_log_nonneg_10 := unique_invariant_measure_is_canonical hp (c • ν)
    (by simp [hsupp])
    (by rw [finrank_eq_3, huniv]; field_simp)
    (by rw [Measure.map_smul, h_rotation_invariant]; exact (power_map_measurable (p := p) _).aemeasurable)
  rw [← h_log_nonneg_10, finrank_eq_3]
  field_simp

private lemma of_simple_func (hp : 3 ≤ p) (f : SimpleFunc ℝ NNReal) :
    D.quadratic_form_energy_quadratic_form_energy_orthogonality β E a f =
      val ((D.combine_integrals β fun α => E (some α)).step a) * normed_smul_metric_space.p_adic_norm_formula (D.convolution_decomposition_under_partition f (E none)) ^ 2 := by
  have he := proper_analytic_action_data.one_2 hE none
  refine SimpleFunc.induction (fun c {I} hI => ?_) (fun f g hdis hf hg => ?_) f
  · have hpc : ⇑(SimpleFunc.piecewise I hI (SimpleFunc.const ℝ c) (SimpleFunc.const ℝ 0)) =
        c • I.indicator 1 := by
      funext μ
      by_cases hμ : μ ∈ I <;> simp [hμ]
    rw [hpc, scaling_quadratic D hβ hE a (indicator_measurable_p hI) c, of_indicator_quadratic_form_energy_orthogonality D hβ hE a hp hI,
      dense_data_structure.smul D (indicator_measurable_p hI) he, normed_smul_metric_space.norm_smul_nnreal, mul_pow,
      squared_integral_equals_measure D he hI]
    ring
  · have hfg : ∀ μ, f μ * g μ = 0 := by
      intro μ
      by_cases hfμ : f μ = 0
      · simp [hfμ]
      · have h_disjoint_mem := Set.disjoint_left.1 hdis (Function.mem_support.2 hfμ)
        simp only [Function.mem_support, not_not] at h_disjoint_mem
        simp [h_disjoint_mem]
    have hip : normed_smul_metric_space.fin_sum_inclusion (D.convolution_decomposition_under_partition f (E none)) (D.convolution_decomposition_under_partition g (E none)) = 0 := by
      rw [dense_data_structure.invariant_2 D (simple_func f) (simple_func g) he]
      simp [← NNReal.coe_mul, hfg]
    rw [SimpleFunc.coe_add, additive_on_disjoint D hβ hE a (simple_func f) (simple_func g) hfg,
      hf, hg, dense_data_structure.add D (simple_func f) (simple_func g) he,
      normed_smul_metric_space.norm_sq_expansion, hip]
    ring

theorem general_formula (hp : 3 ≤ p) (hγ : measurable_bdd_above_on_Ico p γ) :
    D.quadratic_form_energy_quadratic_form_energy_orthogonality β E a γ = val ((D.combine_integrals β fun α => E (some α)).step a) * p_adic_norm_formula (D.convolution_decomposition_under_partition γ (E none)) ^ 2 := by
  have he := proper_analytic_action_data.one_2 hE none
  have := dense_data_structure.measure_is_finite_quadratic_form_energy_orthogonality D
  set s := val ((D.combine_integrals β fun α => E (some α)).step a)
  have hs : 0 ≤ s := by
    have h1 := of_constant_one_quadratic_form_energy_orthogonality D hβ hE a
    have h2 : 0 ≤ D.quadratic_form_energy_quadratic_form_energy_orthogonality β E a 1 := step_function_structure_entropy_decomposition_determinant.nonneg_orthogonal_pair_lattice_steps_3 _ _ _
    have nonvanishing_log_representation : 0 < Real.log p := Real.log_pos (by exact_mod_cast (by omega : 1 < p))
    rw [h1] at h2
    exact nonneg_of_mul_nonneg_left h2 nonvanishing_log_representation
  obtain ⟨f, hf⟩ := measurable_bdd_above_on_Ico.approx_by_simple hγ
    (dense_data_structure.measure_complement_ico_zero D)
  set b := D.convolution_decomposition_under_partition γ (E none)
  have hd : Filter.Tendsto (fun n => dist (D.convolution_decomposition_under_partition (f n) (E none)) b) Filter.atTop (nhds 0) := by
    have hsq := (Real.continuous_sqrt.tendsto 0).comp hf
    rw [Real.sqrt_zero] at hsq
    refine hsq.congr fun n => ?_
    simp only [Function.comp_apply]
    rw [← dense_data_structure.integral_distance_squared_formula D (simple_func (f n)) hγ he,
      Real.sqrt_sq dist_nonneg]
  have hu : Filter.Tendsto (fun n => √(D.quadratic_form_energy_quadratic_form_energy_orthogonality β E a (f n))) Filter.atTop
      (nhds √(D.quadratic_form_energy_quadratic_form_energy_orthogonality β E a γ)) := by
    refine tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm (fun n => ?_) hd)
    rw [Real.norm_eq_abs]
    exact sqrt_lipschitz D hβ hE a (simple_func (f n)) hγ
  have boolean_component_weight : Filter.Tendsto (fun n => √(D.quadratic_form_energy_quadratic_form_energy_orthogonality β E a (f n))) Filter.atTop
      (nhds (√s * normed_smul_metric_space.p_adic_norm_formula b)) := by
    have hmul := hd.const_mul √s
    rw [mul_zero] at hmul
    refine tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm (fun n => ?_) hmul)
    rw [of_simple_func D hβ hE a hp (f n), Real.sqrt_mul hs, Real.sqrt_sq (normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 _),
      Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg (Real.sqrt_nonneg s)]
    exact mul_le_mul_of_nonneg_left (abs_dist_sub_le _ _ 0) (Real.sqrt_nonneg s)
  have hlim := tendsto_nhds_unique hu boolean_component_weight
  have h0 : 0 ≤ D.quadratic_form_energy_quadratic_form_energy_orthogonality β E a γ := step_function_structure_entropy_decomposition_determinant.nonneg_orthogonal_pair_lattice_steps_3 _ _ _
  rw [← Real.sq_sqrt h0, hlim, mul_pow, Real.sq_sqrt hs]

end dense_data_structure

end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
