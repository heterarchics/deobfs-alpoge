module

public import Proofs.pairing_complement_bounds

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace entropy_decomposition_determinant.probabilistic_independence_bounds.sc_butterfly_convolution

open normed_smul_metric_space katet_metric_space

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ}

def zmod_pn_digit_equiv (p n : ℕ) [Fact p.Prime] : ZMod (p ^ n) ≃ (Fin n → ZMod p) :=
  Equiv.ofBijective _ (digit_bijective n)

theorem zmod_pn_digit_extract {i : ℕ} (hi : i < n) (v : Fin n → ZMod p) :
    tensor_decomposition_constrained p i ((zmod_pn_digit_equiv p n).symm v) = v ⟨i, hi⟩ := by
  simpa [zmod_pn_digit_equiv] using
    congrFun (Equiv.ofBijective_apply_symm_apply _ (digit_bijective (p := p) n) v) ⟨i, hi⟩

private theorem integral_digit_composition (D : dense_data_structure W) (γ : ℕ → ℝ → ℝ≥0) (E : product_finite_type → Fin n → ZMod p) {i : ℕ}
    (hi : i < n) :
    D.filter_set_def (γ i) (tensor_decomposition_constrained p i ∘ (zmod_pn_digit_equiv p n).symm ∘ E) = D.filter_set_def (γ i) fun ω => E ω ⟨i, hi⟩ :=
  congrArg _ (funext fun _ => zmod_pn_digit_extract hi _)

def multifreq_from_digit_tuple (D : dense_data_structure W) (γ : ℕ → ℝ → ℝ≥0) (E : product_finite_type → Fin n → ZMod p) : W.M.F :=
  digit_weighted_sum D n γ ((zmod_pn_digit_equiv p n).symm ∘ E)

variable [W.IsDense] (D : dense_data_structure W) {γ γ' : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, measurable_bdd_above_on_Ico p (γ i))
  (hγ' : ∀ i, measurable_bdd_above_on_Ico p (γ' i)) {E E' : product_finite_type → Fin n → ZMod p}

omit [W.IsDense] in
theorem multifreq_as_sum_of_integrals {E : product_finite_type → Fin n → ZMod p} {u : ℕ → W.M.F}
    (h : ∀ i : Fin n, D.filter_set_def (γ i) (fun ω => E ω i) = u i) :
    multifreq_from_digit_tuple D γ E = span_of_finset_pairwise (Finset.range n) u :=
  finset_sum_congr_modular_pair_constructions fun i hi => (integral_digit_composition D γ E (Finset.mem_range.1 hi)).trans (h ⟨i, _⟩)

theorem multifreq_unit_weight_identity (hE : uniform_random_variable E) : multifreq_from_digit_tuple D (fun _ => 1) E = kernel_quotient_path_construction W E := by
  rw [multifreq_from_digit_tuple, unit_weight_recovers_W (D := D) (hE.comp (equiv_is_valid _))]
  unfold kernel_quotient_path_construction; congr 2; ext a b; exact (zmod_pn_digit_equiv p n).symm.injective.eq_iff

theorem multifreq_in_compact_set (hE : uniform_random_variable E) : ∃ 𝒦 : Set W.M.F, convex_hull_like_set 𝒦 ∧
    ∀ γ : ℕ → ℝ → ℝ≥0, (∀ i, measurable_bdd_above_on_Ico p (γ i)) → multifreq_from_digit_tuple D γ E ∈ 𝒦 := by
  obtain ⟨𝒦, cone_indep_bounds, mem, -, -⟩ := D.flat (E := fun (α : Fin n) ω => E ω α) hE
  exact ⟨𝒦, cone_indep_bounds, fun γ hγ => (convex_set_implies_midpoint_closed cone_indep_bounds).span_of_finset_pairwise fun i hi =>
    (integral_digit_composition D γ E (Finset.mem_range.1 hi)).symm ▸ mem _ _ (hγ i)⟩

include hγ

theorem multifreq_is_valid : eqv_and_measurable_structure (multifreq_from_digit_tuple (n := n) D γ) := by
  have h := weight_family_is_admissible (D := D) (j := n) hγ
  exact ⟨h.eqv.comp (equiv_is_valid _), fun _ hE => h.apply_satisfies _ (hE.comp (equiv_is_valid _))⟩

theorem multifreq_negation_invariance (hE : uniform_random_variable E) : multifreq_from_digit_tuple D γ (fun ω => -E ω) = multifreq_from_digit_tuple D γ E := by
  have hc := ((indep_pi_iff (E := fun α ω => E ω α)).1 hE).1
  refine finset_sum_congr_modular_pair_constructions fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [integral_digit_composition D γ _ hi, integral_digit_composition D γ _ hi]
  simpa [neg_one_mul] using D.stdBasis_x (hγ i) (hc ⟨i, hi⟩) (c := -1) (neg_ne_zero.2 one_ne_zero)

include hγ'

theorem multifreq_additive_weights (hE : uniform_random_variable E) : multifreq_from_digit_tuple D (γ + γ') E = multifreq_from_digit_tuple D γ E ⊞₂ multifreq_from_digit_tuple D γ' E :=
  (weight_family_linearity (D := D) hγ hγ' 0 (hE.comp (equiv_is_valid _))).1

theorem multifreq_binary_decomposition (hE : uniform_random_variable (shifted_pair E E')) : multifreq_from_digit_tuple D γ E ⊞₂ multifreq_from_digit_tuple D γ' E' = span_of_finset_pairwise (Finset.range n) fun i =>
    D.filter_set_def (γ i) (tensor_decomposition_constrained p i ∘ (zmod_pn_digit_equiv p n).symm ∘ E) ⊞₂
      D.filter_set_def (γ' i) (tensor_decomposition_constrained p i ∘ (zmod_pn_digit_equiv p n).symm ∘ E') := by
  let F : Fin n ⊕ Fin n → product_finite_type → ZMod p := Sum.elim (fun α ω => E ω α) (fun α ω => E' ω α)
  have hF : uniform_random_variable fun ω α => F α ω := by
    convert hE.comp
      (equiv_is_valid (Equiv.sumArrowEquivProdArrow (Fin n) (Fin n) (ZMod p)).symm) using 1
    funext ω α; cases α <;> rfl
  obtain ⟨𝒦, cone_indep_bounds, mem, -, -⟩ := D.flat hF
  refine finset_sum_distributes cone_indep_bounds (fun i hi => ?_) fun i hi => ?_ <;> rw [Finset.mem_range] at hi
  · rw [integral_digit_composition D γ E hi]; exact mem _ (Sum.inl ⟨i, hi⟩) (hγ i)
  · rw [integral_digit_composition D γ' E' hi]; exact mem _ (Sum.inr ⟨i, hi⟩) (hγ' i)

theorem multifreq_monotone_weights (h : ∀ i μ, γ i μ ≤ γ' i μ) : Le (multifreq_from_digit_tuple (n := n) D γ) (multifreq_from_digit_tuple D γ') := by
  intro E E' hE
  have one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable fun ω (α : Fin n) => (E ω α, E' ω α) :=
    hE.comp (equiv_is_valid (Equiv.arrowProdEquivProdArrow _ _ _).symm)
  have hc := ((indep_pi_iff (E := fun α ω => (E ω α, E' ω α))).1 one_point_weighted_sum_probabilistic_independence_bounds).1
  rw [multifreq_binary_decomposition D hγ hγ' (pairwise_indep_symm (pairwise_indep_sum_left hE)), multifreq_binary_decomposition D hγ hγ' hE]
  refine finset_sum_congr_modular_pair_constructions fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [integral_digit_composition D γ _ hi, integral_digit_composition D γ' _ hi, integral_digit_composition D γ _ hi]
  exact D.le (hγ i) (hγ' i) (fun μ _ => h i μ) _ _ (hc ⟨i, hi⟩)

theorem multifreq_truncation_identity {ϱ : ℝ≥0} (h0 : ϱ ≠ 0) (h_kernel_cond : ∀ i μ, γ i μ ≤ ϱ) (hE : uniform_random_variable (shifted_pair E E')) :
    preserves_truncation E (multifreq_from_digit_tuple D γ E' ⊞₂ multifreq_from_digit_tuple D γ' fun ω => E ω + E' ω) = multifreq_from_digit_tuple D (γ' ⊓ γ) E := by
  set δ : ℕ → ℝ → ℝ≥0 := γ' ⊓ γ with hδ
  set α : ℕ → ℝ → ℝ≥0 := ϱ⁻¹ • (γ - δ) with hα
  have prod_measure_fact : ∀ i, measurable_bdd_above_on_Ico p (δ i) := fun i => (hγ' i).min (hγ i).1
  have pb : ∀ i, measurable_bdd_above_on_Ico p ((γ' - δ) i) := fun i => (hγ' i).comp_2 (prod_measure_fact i).1
  have poly_grade : ∀ i, measurable_bdd_above_on_Ico p ((γ - δ) i) := fun i => (hγ i).comp_2 (prod_measure_fact i).1
  have pa : ∀ i, measurable_bdd_above_on_Ico p (α i) := fun i => (poly_grade i).smul ϱ⁻¹
  have pc : ∀ i, measurable_bdd_above_on_Ico p ((1 - α) i) := fun i => (measurable_bdd_above_on_Ico.const 1).comp_2 (pa i).1
  have h_k_exists_2 := pair_independent_snd hE
  have truncated_expansion : ∀ u : product_finite_type → Fin n → ZMod p, uniform_random_variable u →
      multifreq_from_digit_tuple D γ' u = multifreq_from_digit_tuple D δ u ⊞₂ multifreq_from_digit_tuple D (γ' - δ) u := fun u hu => by
    rw [← multifreq_additive_weights D prod_measure_fact pb hu]; congr 1; funext i μ; exact (add_tsub_cancel_of_le inf_le_left).symm
  have aeval_valuation_one_preserved : multifreq_from_digit_tuple D γ E' = multifreq_from_digit_tuple D δ E' ⊞₂ ϱ • multifreq_from_digit_tuple D α E' := by
    have hs : ϱ • multifreq_from_digit_tuple D α E' = multifreq_from_digit_tuple D (ϱ • α) E' :=
      (weight_family_linearity (D := D) pa pa ϱ (h_k_exists_2.comp (equiv_is_valid _))).2.1.symm
    rw [hs, hα, smul_inv_smul₀ h0, ← multifreq_additive_weights D prod_measure_fact poly_grade h_k_exists_2]; congr 1; funext i μ
    exact (add_tsub_cancel_of_le inf_le_right).symm
  have compl (u : product_finite_type → Fin n → ZMod p) (hu : uniform_random_variable u) : multifreq_from_digit_tuple D α u ⊞₂ multifreq_from_digit_tuple D (1 - α) u = kernel_quotient_path_construction W u := by
    rw [← multifreq_additive_weights D pa pc hu, ← multifreq_unit_weight_identity D hu]; congr 1; funext i μ
    refine add_tsub_cancel_of_le ?_
    calc α i μ = ϱ⁻¹ * (γ i μ - δ i μ) := rfl
      _ ≤ ϱ⁻¹ * ϱ := by gcongr; exact tsub_le_self.trans (h_kernel_cond i μ)
      _ = 1 := inv_mul_cancel₀ h0
  have z : ∀ i μ, (γ' - δ) i μ * α i μ = 0 := fun i μ => by
    rcases le_total (γ' i μ) (γ i μ) with h | h <;> simp [hδ, hα, h]
  rw [aeval_valuation_one_preserved, truncated_expansion _ (pair_independent_snd (pairwise_indep_sum hE))]
  refine nested_pairing_identity (multifreq_is_valid D pa) (multifreq_is_valid D pc) (multifreq_is_valid D prod_measure_fact) (multifreq_is_valid D pb)
    ⟨fun g u hu => ?_, fun u hu => ?_⟩ (multifreq_monotone_weights D pc pc fun _ _ => le_rfl)
    (multifreq_monotone_weights D prod_measure_fact prod_measure_fact fun _ _ => le_rfl) (fun u u' hu => ?_) (fun _ hu => multifreq_negation_invariance D prod_measure_fact hu) compl
    (fun u hu => ?_) (fun u hu => ?_) ϱ hE
  · rw [← truncated_expansion _ hu, ← truncated_expansion _ (hu.loc_action g)]; exact (multifreq_is_valid D hγ').eqv g u hu
  · rw [← truncated_expansion _ hu]; exact (multifreq_is_valid D hγ').apply_satisfies u hu
  · dsimp only; rw [← truncated_expansion _ (pair_independent_snd hu)]; exact multifreq_monotone_weights D prod_measure_fact hγ' (fun i μ => inf_le_left) u u' hu
  · obtain ⟨𝒦, cone_indep_bounds, m⟩ := multifreq_in_compact_set D hu
    rw [← compl u hu]; exact (cone_indep_bounds.add _ (m _ pa) _ (m _ pc) _ (m _ prod_measure_fact)).le
  · obtain ⟨𝒦, cone_indep_bounds, m⟩ := multifreq_in_compact_set D hu
    rw [← compl u hu, cone_indep_bounds.add _ (m _ pa) _ (m _ pc) _ (m _ pb)]
    have := (weight_family_linearity (D := D) (j := n) pb pa 0 (hu.comp (equiv_is_valid (zmod_pn_digit_equiv p n).symm))).2.2
    simp only [← NNReal.coe_mul, z, NNReal.coe_zero, MeasureTheory.integral_zero,
      Finset.sum_const_zero] at this
    change inner_product_form (multifreq_from_digit_tuple D (γ' - δ) u) (multifreq_from_digit_tuple D α u) = 0 at this
    rw [this, zero_add]

end entropy_decomposition_determinant.probabilistic_independence_bounds.sc_butterfly_convolution
