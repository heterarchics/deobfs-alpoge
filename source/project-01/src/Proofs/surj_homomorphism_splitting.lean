module

public import Proofs.iterative_good_step_sequence

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.main_step_subset_bound
open normed_smul_metric_space katet_metric_space
variable {Γ Δ Θ : Type} [AddCommGroup Γ] [AddCommGroup Δ] [AddCommGroup Θ]

private theorem exists_of_x (φ : Γ →+ Δ) (hφ : Function.Surjective φ) : ∃ (s : Δ → Γ) (ψ : Γ → φ.ker),
    (∀ x, s (φ x) + ψ x = x) ∧ (∀ x (k : φ.ker), ψ (x + k) = k + ψ x) ∧ Function.Bijective fun x => (ψ x, φ x) := by
  obtain ⟨s, hs⟩ := hφ.hasRightInverse
  have ker : ∀ k : φ.ker, φ k = 0 := fun k => k.2
  refine ⟨s, fun x => ⟨x - s (φ x), by simp [hs _]⟩, fun x => by simp, fun x k => Subtype.ext ?_,
    fun x y e => ?_, fun ⟨k, a⟩ => ⟨k + s a, ?_⟩⟩
  · simp only [map_add, ker, add_zero, AddSubgroup.coe_add]
    abel
  · obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
    exact sub_left_injective ((congrArg Subtype.val e₁).trans (congrArg (y - s ·) e₂.symm))
  · simp [ker, hs _]

variable [Fintype Γ] [Fintype Δ] [Fintype Θ] {E E' : product_finite_type → Γ}
omit [AddCommGroup Γ] [AddCommGroup Δ] [AddCommGroup Θ] in
private theorem indep_preserved_under_bijective_pairing (hE : proper_analytic_action_data E) {ψ : Γ → Θ} {φ : Γ → Δ} (bij : Function.Bijective fun x => (ψ x, φ x))
    {Λ : Type} {Z : product_finite_type → Λ} (h : Indep Z E) : proper_analytic_action_data (ψ ∘ E) ∧ Indep (ψ ∘ E) (computable_pair_computable_function_closure_5_2 Z (φ ∘ E)) := by
  have parts : proper_analytic_action_data (computable_pair_computable_function_closure_5_2 (ψ ∘ E) (φ ∘ E)) := hE.comp (equiv_preserves_independence_probabilistic_independence_bounds (Equiv.ofBijective _ bij))
  exact ⟨parts.computable_fst_computable_function_closure_5, ((h.mono (fun _ _ e => e) fun _ _ e => congrArg (fun x => (ψ x, φ x)) e).shift_assoc parts.indep_pair_indep).2⟩

variable {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} [W.IsDense]
theorem free_energy_invariance_under_surj_hom {φ : Γ →+ Δ} (hφ : Function.Surjective φ) {χ : Γ →+ Θ} (hχ : Function.Surjective χ) {μ : Γ →+ Γ}
    (maps : ∀ x, χ x = 0 → φ (μ x) = 0) (mvpoly_eq_sum_monomials_from_support : ∀ y, φ y = 0 → ∃ x, χ x = 0 ∧ μ x = y) (hE : proper_analytic_action_data (computable_pair_computable_function_closure_5_2 E E'))
    (c : ℝ≥0) {y : W.M.F} (hy : stabilizer_of_fixed_point (χ ∘ E') y) : proj_onto_config_range E (c • algebraic_zeros_property W (fun ω => E ω + μ (E' ω)) ⊞₂ y) =
      proj_onto_config_range (φ ∘ E) (c • algebraic_zeros_property W (fun ω => φ (E ω + μ (E' ω))) ⊞₂ y) := by
  classical
  obtain ⟨s, ψ, -, add, bij⟩ := exists_of_x φ hφ
  obtain ⟨s', ψ', sum, -, h_sum⟩ := exists_of_x χ hχ
  let μ' : χ.ker →+ φ.ker := (μ.comp χ.ker.subtype).codRestrict φ.ker fun x => maps x x.2
  have truncation_roundtrip : Function.Surjective μ' := fun y =>
    let ⟨x, hx, e⟩ := mvpoly_eq_sum_monomials_from_support y y.2
    ⟨⟨x, hx⟩, Subtype.ext e⟩
  obtain ⟨u', alg_indep_from_trdeg_and_nonzero⟩ := indep_preserved_under_bijective_pairing hE.snd h_sum hE.indep_pair_indep
  have high : Indep (fun ω => ψ (E ω + μ (E' ω))) (computable_pair_computable_function_closure_5_2 E (χ ∘ E')) := by
    convert ((alg_indep_from_trdeg_and_nonzero.mono (fun _ _ e => congrArg μ' e) fun _ _ e => e).shear_map (u'.comp (surj_hom_preserves_independence μ' truncation_roundtrip))
      fun a => Equiv.addRight (ψ (a.1 + μ (s' a.2)))).2 using 2 with ω
    conv_lhs => rw [← sum (E' ω), map_add, ← add_assoc]
    exact add _ (μ' (ψ' (E' ω)))
  have low : measurable_wrt (fun ω => φ (E ω + μ (E' ω))) (computable_pair_computable_function_closure_5_2 (χ ∘ E') (φ ∘ E)) := fun ω ω' e => by
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
    have := maps (E' ω - E' ω') (by rw [map_sub]; exact sub_eq_zero.2 e₁)
    rw [map_sub, map_sub, sub_eq_zero] at this
    simp only [map_add, this]
    exact congrArg (· + _) e₂
  have approximation_valuation_monotone : measurable_wrt (computable_pair_computable_function_closure_5_2 (χ ∘ E') (φ ∘ E)) (computable_pair_computable_function_closure_5_2 E (χ ∘ E')) := fun _ _ e =>
    congrArg (fun a => (a.2, φ a.1)) e
  have split : algebraic_zeros_property W (fun ω => E ω + μ (E' ω)) =
      algebraic_zeros_property W (fun ω => ψ (E ω + μ (E' ω))) ⊞₂ algebraic_zeros_property W fun ω => φ (E ω + μ (E' ω)) := by
    rw [← (independent_gaussian_additivity (high.mono (fun _ _ e => e) fun _ _ e => low _ _ (approximation_valuation_monotone _ _ e))).1]
    exact invariant_under_mutual_refinement (fun _ _ e => bij.1 e) fun _ _ e => congrArg (fun x => (ψ x, φ x)) e
  have ind := (indep_preserved_under_bijective_pairing hE.computable_fst_computable_function_closure_5 bij (hE.indep_pair_indep.symm.mono (fun _ _ e => congrArg χ e) fun _ _ e => e)).2
  have fixed_by_all_equiv_implies_in_field := (config_range_nonempty_closed _).1.smul c _ ((satisfies_probabilistic_independence_bounds_2 (W := W) (ind.2.1.pair_is_dependent low)).mono low)
  have stabilizer_mono : stabilizer_of_fixed_point (computable_pair_computable_function_closure_5_2 (χ ∘ E') (φ ∘ E)) y := hy.mono fun _ _ e => congrArg Prod.fst e
  have fix := (config_range_nonempty_closed _).1.box _ fixed_by_all_equiv_implies_in_field _ stabilizer_mono
  have phi_satisfies_property := (loc_implies_of_map (W := W) high.1).smul c
  have fix' := (config_range_nonempty_closed _).1.smul c _ (satisfies_probabilistic_independence_bounds_2 (W := W) high.1)
  have zero : is_nonpositive_on_special_set (0 : W.M.F) := fun u _ => (inner_zero_right_normed_cone_structure_2 u).le
  have drop := proj_add_independent_left (Z := φ ∘ E) ind (fun _ _ e => congrArg Prod.snd e) zero (config_range_nonempty_closed _).1.zero fix
  rw [midpoint_zero_left, midpoint_zero_left] at drop
  rw [split, smul_sup_2, ← (isometry_and_assoc_independent high phi_satisfies_property fix' (stabilizer_of_fixed_point.mono fixed_by_all_equiv_implies_in_field approximation_valuation_monotone) (stabilizer_mono.mono approximation_valuation_monotone)).2,
    proj_add_independent_right high (fun _ _ e => congrArg Prod.fst e) phi_satisfies_property fix' (stabilizer_of_fixed_point.mono fix approximation_valuation_monotone), ← drop]
  exact barycenter_well_defined (fun _ _ e => bij.1 e) (fun _ _ e => congrArg (fun x => (ψ x, φ x)) e) _

theorem equivariant_function_composition_invariance {φ : Γ →+ Δ} (hφ : Function.Surjective φ) {y : (product_finite_type → Δ) → W.M.F} (hy : Eqv y) (c : ℝ≥0)
    (hE : proper_analytic_action_data E) : closed_under W c (fun E => y (φ ∘ E)) E = closed_under W c y (φ ∘ E) := by
  obtain ⟨E', h_k_exists_2, ind⟩ := integer_module_rank_bound Γ hE.1
  have bal := surj_hom_preserves_independence φ hφ
  have u : proper_analytic_action_data (computable_pair_computable_function_closure_5_2 E E') := indep_pair_iff_probabilistic_independence_bounds_2.2 ⟨hE, h_k_exists_2, ind.symm⟩
  have u' : proper_analytic_action_data (computable_pair_computable_function_closure_5_2 (φ ∘ E) (φ ∘ E')) := indep_pair_iff_probabilistic_independence_bounds_2.2 ⟨hE.comp bal, h_k_exists_2.comp bal,
    ind.symm.mono (fun _ _ e => congrArg φ e) fun _ _ e => congrArg φ e⟩
  have := free_energy_invariance_under_surj_hom (μ := AddMonoidHom.id Γ) hφ hφ (fun _ e => e) (fun y e => ⟨y, e, rfl⟩) u c (hy.holds_operator_norm_indicator_properties u'.snd)
  rw [equals_shift (hy.comp bal) c u, equals_shift hy c u', add2_comm, add2_comm (y _)]
  simpa only [AddMonoidHom.id_apply, map_add, Function.comp_apply] using this

end entropy_decomposition_determinant.probabilistic_independence_bounds.main_step_subset_bound
