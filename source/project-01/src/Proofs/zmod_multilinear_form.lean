module

public import Proofs.conditional_expectation_id

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.sc_butterfly_convolution
open normed_smul_metric_space katet_metric_space
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ}

def zmod_pow_equiv_fin_arrow_zmod (p n : ℕ) [Fact p.Prime] : ZMod (p ^ n) ≃ (Fin n → ZMod p) := Equiv.ofBijective _ (digit_decomposition_bijective n)
theorem equiv_coeff_extract {i : ℕ} (hi : i < n) (v : Fin n → ZMod p) : zmod_digit_extraction p i ((zmod_pow_equiv_fin_arrow_zmod p n).symm v) = v ⟨i, hi⟩ :=
  congrFun ((zmod_pow_equiv_fin_arrow_zmod p n).apply_symm_apply v) ⟨i, hi⟩
def multilinear_form_from_zmod_data (D : dense_data_structure W) (γ : ℕ → ℝ → ℝ≥0) (E : product_finite_type → Fin n → ZMod p) : W.M.F := digit_weighted_sum D n γ ((zmod_pow_equiv_fin_arrow_zmod p n).symm ∘ E)

variable [W.IsDense] (D : dense_data_structure W) {γ γ' : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, measurable_bdd_above_condition p (γ i)) (hγ' : ∀ i, measurable_bdd_above_condition p (γ' i))
  {E E' : product_finite_type → Fin n → ZMod p}
omit [W.IsDense] in
theorem multilinear_form_eq_sum_over_range {E : product_finite_type → Fin n → ZMod p} {u : ℕ → W.M.F}
    (h : ∀ i : Fin n, D.convolution_identity_D (γ i) (fun ω => E ω i) = u i) : multilinear_form_from_zmod_data D γ E = box_finset_sum (Finset.range n) u :=
  finsum_congr_probabilistic_independence_bounds fun i hi => (congrArg _ (funext fun ω => equiv_coeff_extract (Finset.mem_range.1 hi) (E ω))).trans
    (h ⟨i, Finset.mem_range.1 hi⟩)
theorem unit_weight_multilinear_form_eq_standard (hE : proper_analytic_action_data E) : multilinear_form_from_zmod_data D (fun _ => 1) E = algebraic_zeros_property W E :=
  (weighted_measure_ones_equals_plain (measurable_comp_equiv hE _)).trans
    (invariant_under_mutual_refinement (fun _ _ e => congrArg (zmod_pow_equiv_fin_arrow_zmod p n).symm e) fun _ _ e => (zmod_pow_equiv_fin_arrow_zmod p n).symm.injective e)
theorem multilinear_form_in_compact_set (hE : proper_analytic_action_data E) : ∃ 𝒦 : Set W.M.F, convex_hull_like_set 𝒦 ∧
    ∀ γ : ℕ → ℝ → ℝ≥0, (∀ i, measurable_bdd_above_condition p (γ i)) → multilinear_form_from_zmod_data D γ E ∈ 𝒦 := by
  obtain ⟨𝒦, flat, mem, -⟩ := D.flat (E := fun α ω => E ω α) hE
  refine ⟨𝒦, flat, fun γ hγ => (convex_set_implies_closed_under_op flat).box_finset_sum fun i hi => ?_⟩
  exact (congrArg (D.convolution_identity_D (γ i)) (funext fun ω => equiv_coeff_extract (Finset.mem_range.1 hi) (E ω))).symm ▸
    mem (γ i) ⟨i, Finset.mem_range.1 hi⟩ (hγ i)
include hγ
theorem multilinear_form_satisfies_property : eqv_and_measurable_structure (multilinear_form_from_zmod_data (n := n) D γ) :=
  ⟨(weighted_measure_well_defined hγ).eqv.comp (equiv_preserves_independence_probabilistic_independence_bounds _), fun _ hE => (weighted_measure_well_defined hγ).phi_satisfies_property _ (measurable_comp_equiv hE _)⟩
theorem multilinear_form_neg_invariant (hE : proper_analytic_action_data E) : multilinear_form_from_zmod_data D γ (fun ω => -E ω) = multilinear_form_from_zmod_data D γ E := by
  refine multilinear_form_eq_sum_over_range D fun i => ?_
  have := D.mem_and_inv_mem_implies_reduction_nonzero (hγ i) ((indep_pi_family_iff (E := fun α ω => E ω α)).1 hE |>.1 i) (c := -1) (by simp)
  simp only [neg_mul, one_mul] at this
  exact this.trans (congrArg _ (funext fun ω => (equiv_coeff_extract i.2 (E ω)).symm))
include hγ'
theorem multilinear_form_additive_in_weights (hE : proper_analytic_action_data E) : multilinear_form_from_zmod_data D (γ + γ') E = multilinear_form_from_zmod_data D γ E ⊞₂ multilinear_form_from_zmod_data D γ' E :=
  (weighted_measure_linearity hγ hγ' 1 (measurable_comp_equiv hE _)).1
theorem boxsum_decomposition (hE : proper_analytic_action_data (computable_pair_computable_function_closure_5_2 E E')) : multilinear_form_from_zmod_data D γ E ⊞₂ multilinear_form_from_zmod_data D γ' E' = box_finset_sum (Finset.range n) fun i =>
    D.convolution_identity_D (γ i) (zmod_digit_extraction p i ∘ (zmod_pow_equiv_fin_arrow_zmod p n).symm ∘ E) ⊞₂ D.convolution_identity_D (γ' i) (zmod_digit_extraction p i ∘ (zmod_pow_equiv_fin_arrow_zmod p n).symm ∘ E') := by
  obtain ⟨𝒦, flat, mem, -⟩ := D.flat (E := fun (α : Fin n ⊕ Fin n) ω => Sum.elim (E ω) (E' ω) α)
    (measurable_comp_equiv hE (Equiv.sumArrowEquivProdArrow _ _ _).symm)
  refine finsum_distrib flat (fun i hi => ?_) fun i hi => ?_
  · exact (congrArg (D.convolution_identity_D (γ i)) (funext fun ω => equiv_coeff_extract (Finset.mem_range.1 hi) (E ω))).symm ▸
      mem (γ i) (.inl ⟨i, Finset.mem_range.1 hi⟩) (hγ i)
  · exact (congrArg (D.convolution_identity_D (γ' i)) (funext fun ω => equiv_coeff_extract (Finset.mem_range.1 hi) (E' ω))).symm ▸
      mem (γ' i) (.inr ⟨i, Finset.mem_range.1 hi⟩) (hγ' i)
theorem boxsum_monotone_le (h : ∀ i μ, γ i μ ≤ γ' i μ) : Le (multilinear_form_from_zmod_data (n := n) D γ) (multilinear_form_from_zmod_data D γ') := fun E E' hE => by
  rw [boxsum_decomposition D hγ hγ' hE, boxsum_decomposition D hγ hγ' (measurable_swap_pair (measurable_add_snd_of_pair hE))]
  refine finsum_congr_probabilistic_independence_bounds fun i hi => ?_
  have hi := Finset.mem_range.1 hi
  simp only [Function.comp_def, equiv_coeff_extract hi, Pi.add_apply]
  refine D.le (hγ i) (hγ' i) (fun μ _ => h i μ) _ _ (indep_pair_iff_probabilistic_independence_bounds_2.2 ⟨?_, ?_, ?_⟩)
  · exact ((indep_pi_family_iff (E := fun α ω => E ω α)).1 (indep_of_pair_fst hE)).1 _
  · exact ((indep_pi_family_iff (E := fun α ω => E' ω α)).1 (indep_of_pair_snd hE)).1 _
  · exact (pair_indep_of_joint_measurable hE).mono (fun _ _ e => congrFun e _) fun _ _ e => congrFun e _

theorem boxsum_meet_identity {ϱ : ℝ≥0} (h0 : ϱ ≠ 0) (h_kernel_cond : ∀ i μ, γ i μ ≤ ϱ) (hE : proper_analytic_action_data (computable_pair_computable_function_closure_5_2 E E')) :
    proj_onto_config_range E (multilinear_form_from_zmod_data D γ E' ⊞₂ multilinear_form_from_zmod_data D γ' fun ω => E ω + E' ω) = multilinear_form_from_zmod_data D (γ' ⊓ γ) E := by
  have one_point_to_k : ∀ i, measurable_bdd_above_condition p ((γ' ⊓ γ) i) := fun i => (hγ' i).min (hγ i).1
  have pa : ∀ i, measurable_bdd_above_condition p ((ϱ⁻¹ • (γ - γ')) i) := fun i => ((hγ i).sub_2 (hγ' i).1).smul ϱ⁻¹
  have pb : ∀ i, measurable_bdd_above_condition p ((γ' - γ) i) := fun i => (hγ' i).sub_2 (hγ i).1
  have pc : ∀ i, measurable_bdd_above_condition p ((1 - ϱ⁻¹ • (γ - γ')) i) := fun i => (measurable_bdd_above_condition.const 1).sub_2 (pa i).1
  have ac : ϱ⁻¹ • (γ - γ') + (1 - ϱ⁻¹ • (γ - γ')) = fun _ => 1 := by
    funext i μ
    refine add_tsub_cancel_of_le ?_
    change ϱ⁻¹ * (γ i μ - γ' i μ) ≤ 1
    rw [inv_mul_le_iff₀ (pos_iff_ne_zero.2 h0), mul_one]
    exact tsub_le_self.trans (h_kernel_cond i μ)
  have xa : γ' ⊓ γ + ϱ • ϱ⁻¹ • (γ - γ') = γ := by
    rw [smul_inv_smul₀ h0]
    funext i μ
    exact (add_comm _ _).trans ((congrArg _ (min_comm _ _)).trans tsub_add_min)
  have weighted_assignment_eval : γ' ⊓ γ + (γ' - γ) = γ' := funext₂ fun i μ => (add_comm _ _).trans tsub_add_min
  have compl : ∀ E : product_finite_type → Fin n → ZMod p, proper_analytic_action_data E →
      multilinear_form_from_zmod_data D (ϱ⁻¹ • (γ - γ')) E ⊞₂ multilinear_form_from_zmod_data D (1 - ϱ⁻¹ • (γ - γ')) E = algebraic_zeros_property W E := fun E hE => by
    rw [← multilinear_form_additive_in_weights D pa pc hE, ac, unit_weight_multilinear_form_eq_standard D hE]
  have add : ∀ δ : ℕ → ℝ → ℝ≥0, (∀ i, measurable_bdd_above_condition p (δ i)) → ∀ E : product_finite_type → Fin n → ZMod p, proper_analytic_action_data E →
      inner_product_def (multilinear_form_from_zmod_data D δ E) (algebraic_zeros_property W E) = inner_product_def (multilinear_form_from_zmod_data D δ E) (multilinear_form_from_zmod_data D (ϱ⁻¹ • (γ - γ')) E) +
        inner_product_def (multilinear_form_from_zmod_data D δ E) (multilinear_form_from_zmod_data D (1 - ϱ⁻¹ • (γ - γ')) E) := fun δ hδ E hE => by
    obtain ⟨𝒦, flat, mem⟩ := multilinear_form_in_compact_set D hE
    rw [← compl E hE, flat.add _ (mem _ pa) _ (mem _ pc) _ (mem _ hδ)]
  have sum : ∀ E : product_finite_type → Fin n → ZMod p, proper_analytic_action_data E → multilinear_form_from_zmod_data D (γ' ⊓ γ) E ⊞₂ multilinear_form_from_zmod_data D (γ' - γ) E = multilinear_form_from_zmod_data D γ' E := fun E hE => by
    rw [← multilinear_form_additive_in_weights D one_point_to_k pb hE, weighted_assignment_eval]
  have := bilinear_identity (multilinear_form_satisfies_property D pa) (multilinear_form_satisfies_property D pc) (multilinear_form_satisfies_property D one_point_to_k) (multilinear_form_satisfies_property D pb)
    ⟨fun g E hE => by rw [sum E hE, sum _ (hE.loc_rename g), (multilinear_form_satisfies_property D hγ').eqv g E hE],
      fun E hE => by rw [sum E hE]; exact (multilinear_form_satisfies_property D hγ').phi_satisfies_property E hE⟩
    (boxsum_monotone_le D pc pc fun _ _ => le_rfl) (boxsum_monotone_le D one_point_to_k one_point_to_k fun _ _ => le_rfl)
    (fun E E' hE => by
      beta_reduce
      rw [sum E' (indep_of_pair_snd hE)]
      exact boxsum_monotone_le D one_point_to_k hγ' (fun _ _ => min_le_left _ _) E E' hE)
    (fun E hE => multilinear_form_neg_invariant D one_point_to_k hE) compl (fun E hE => (add _ one_point_to_k E hE).le) (fun E hE => ?_) ϱ hE
  · rwa [sum _ (indep_of_pair_snd (pointwise_sum_is_sum_free hE)), multilinear_form_from_zmod_data, multilinear_form_from_zmod_data, ← (weighted_measure_linearity pa pa ϱ (measurable_comp_equiv (indep_of_pair_snd hE) _)).2.1,
      ← (weighted_measure_linearity (γ' := ϱ • ϱ⁻¹ • (γ - γ')) one_point_to_k (fun i => (pa i).smul ϱ) 1 (measurable_comp_equiv (indep_of_pair_snd hE) _)).1,
      xa] at this
  · rw [add _ pb E hE, multilinear_form_from_zmod_data, multilinear_form_from_zmod_data, (weighted_measure_linearity pb pa 1 (measurable_comp_equiv hE _)).2.2, Finset.sum_eq_zero, zero_add]
    refine fun i _ => integral_eq_zero_of_ae (.of_forall fun μ => ?_)
    rcases le_total (γ i μ) (γ' i μ) with h | h <;> simp [tsub_eq_zero_of_le h]

end entropy_decomposition_determinant.probabilistic_independence_bounds.sc_butterfly_convolution
