import Proofs.braid_monodromy_axioms

noncomputable section

open Set Filter Topology Metric Polynomial

namespace bounded_height_framework.height_bound_conjectures_2.root_continuation_monodromy

private lemma interp_poly_coeff_root_continuity_and_factorization {d : ℕ} (b : Fin d → ℂ) (j : Fin d) : (pad_with_N b).coeff j = b j := by
  simp [pad_with_N, coeff_X_pow, Fin.val_inj, j.isLt.ne]

private lemma poly_from_roots_monic_degree {d : ℕ} (b : Fin d → ℂ) : (pad_with_N b).Monic ∧ (pad_with_N b).natDegree = d := by
  have h := degree_sum_fin_lt b
  refine ⟨monic_X_pow_add h, ?_⟩
  rw [pad_with_N, natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow])]
  simp

private lemma coeff_vec_injective {d : ℕ} : Function.Injective (pad_with_N (d := d)) := by
  intro b b' h
  funext j
  have := congrArg (fun p : ℂ[X] => p.coeff j) h
  simpa [interp_poly_coeff_root_continuity_and_factorization] using this

private def coeffs_of_prod_linear_factors {d : ℕ} (y : Fin d → ℂ) : Fin d → ℂ := fun i => (∏ j, (X - C (y j))).coeff i

private lemma poly_from_roots_of_coeff_map {d : ℕ} (y : Fin d → ℂ) : pad_with_N (coeffs_of_prod_linear_factors y) = ∏ i, (X - C (y i)) := by
  have hm : (∏ i, (X - C (y i))).Monic := monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (y i)
  have hd : (∏ i, (X - C (y i))).natDegree = d := by
    rw [natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C (y i)]
    simp
  have hs := hm.as_sum
  rw [hd] at hs
  rw [hs, pad_with_N]
  congr 1
  exact Fin.sum_univ_eq_sum_range (fun i => C ((∏ i, (X - C (y i))).coeff i) * X ^ i) d

private lemma coeff_of_prod_linear_analytic {d : ℕ} (n : ℕ) :
    AnalyticOnNhd ℂ (fun y : Fin d → ℂ => (∏ i, (X - C (y i))).coeff n) univ := by
  have key := Finset.prod_induction (s := Finset.univ) (fun i : Fin d => fun y : Fin d → ℂ => X - C (y i))
    (fun P : (Fin d → ℂ) → ℂ[X] => ∀ n, AnalyticOnNhd ℂ (fun y => (P y).coeff n) univ) ?_ ?_ ?_
  · simpa only [Finset.prod_apply] using key n
  · intro P Q hP hQ m
    simp only [Pi.mul_apply, coeff_mul]
    exact Finset.analyticOnNhd_fun_sum _ fun (k : ℕ × ℕ) _ => (hP k.1).mul (hQ k.2)
  · intro m
    simp only [Pi.one_apply]
    exact analyticOnNhd_const
  · intro i _ m
    by_cases hm : m = 0
    · subst hm
      simp only [coeff_sub, coeff_X_zero, coeff_C_zero]
      exact analyticOnNhd_const.sub ((ContinuousLinearMap.proj i : (Fin d → ℂ) →L[ℂ] ℂ).analyticOnNhd _)
    · simp only [coeff_sub, coeff_C, hm, ite_false, sub_zero]
      exact analyticOnNhd_const

private lemma coeff_map_analytic {d : ℕ} : AnalyticOnNhd ℂ (coeffs_of_prod_linear_factors (d := d)) univ :=
  AnalyticOnNhd.pi (f := fun (i : Fin d) (y : Fin d → ℂ) => (∏ j, (X - C (y j))).coeff i)
    fun i => coeff_of_prod_linear_analytic (i : ℕ)

private lemma monic_splits_over_complex {d : ℕ} (b : Fin d → ℂ) : ∃ y : Fin d → ℂ, pad_with_N b = ∏ i, (X - C (y i)) := by
  obtain ⟨hm, hd⟩ := poly_from_roots_monic_degree b
  have hc : (pad_with_N b).roots.card = d := IsAlgClosed.card_roots_eq_natDegree.trans hd
  have hp := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hm (hc.trans hd.symm)
  obtain ⟨l, hl⟩ : ∃ l : List ℂ, (l : Multiset ℂ) = (pad_with_N b).roots := ⟨_, Multiset.coe_toList _⟩
  rw [← hl] at hc hp
  rw [Multiset.coe_card] at hc
  refine ⟨fun i => l.get (Fin.cast hc.symm i), ?_⟩
  rw [← hp, Multiset.map_coe, Multiset.prod_coe]
  exact (Fin.prod_univ_fun_getElem l (fun a => X - C a)).symm.trans
    (Equiv.prod_comp (finCongr hc.symm) (fun j => X - C (l.get j))).symm

private lemma root_norm_bound_root_continuation_monodromy {d : ℕ} (b : Fin d → ℂ) {z : ℂ} (hz : (pad_with_N b).IsRoot z) :
    ‖z‖ ≤ 1 + ∑ i, ‖b i‖ := by
  cases d with
  | zero => simp [pad_with_N, IsRoot] at hz
  | succ n =>
    rcases le_or_gt ‖z‖ 1 with h | h
    · linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => norm_nonneg (b i)]
    · have hz' : z ^ (n + 1) = -∑ i, b i * z ^ (i : ℕ) := by
        simp [IsRoot, pad_with_N, eval_finsetSum] at hz
        linear_combination hz
      have h1 : ‖z‖ ^ n * ‖z‖ ≤ ‖z‖ ^ n * ∑ i, ‖b i‖ := by
        rw [← pow_succ, ← norm_pow, hz', norm_neg, Finset.mul_sum]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [norm_mul, norm_pow, mul_comm]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h.le (by omega)) (norm_nonneg _)
      have := le_of_mul_le_mul_left h1 (by positivity)
      linarith

private lemma poly_roots_permutation {d : ℕ} (a c : Fin d → ℂ)
    (h : ∏ i, (X - C (a i)) = ∏ i, (X - C (c i))) : ∃ σ : Equiv.Perm (Fin d), a ∘ σ = c := by
  classical
  have hroots : ∀ e : Fin d → ℂ, (∏ i, (X - C (e i))).roots = Multiset.map e Finset.univ.val := by
    intro e
    have hf : (fun i => X - C (e i)) = (fun z => X - C z) ∘ e := rfl
    rw [Finset.prod_eq_multiset_prod, hf, ← Multiset.map_map, roots_multiset_prod_X_sub_C]
  have hm := congrArg Polynomial.roots h
  rw [hroots, hroots] at hm
  have hcard : ∀ z, Fintype.card {i // c i = z} = Fintype.card {i // a i = z} := by
    intro z
    have := congrArg (Multiset.count z) hm
    simp only [Multiset.count_map] at this
    rw [Fintype.card_subtype, Fintype.card_subtype]
    simpa [eq_comm, Finset.card, Finset.filter_val] using this.symm
  let e : ∀ z, {i // c i = z} ≃ {i // a i = z} := fun z => Fintype.equivOfCardEq (hcard z)
  refine ⟨(Equiv.sigmaFiberEquiv c).symm.trans ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv a)), ?_⟩
  funext i
  simp [Equiv.sigmaFiberEquiv, Equiv.sigmaCongrRight]
  exact (e (c i) ⟨i, rfl⟩).2

private lemma roots_continuous_perturbation {d : ℕ} (b y : Fin d → ℂ) (hy : pad_with_N b = ∏ i, (X - C (y i)))
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ b' in 𝓝 b, ∃ y' : Fin d → ℂ, pad_with_N b' = ∏ i, (X - C (y' i)) ∧ ‖y' - y‖ < δ := by
  by_contra kernel_nonzero
  rw [Filter.not_eventually] at kernel_nonzero
  obtain ⟨bs, hbs, ht_result⟩ := exists_seq_forall_of_frequently kernel_nonzero
  choose Y_sum_component unique_derivation_implies_homogeneous_irreducibility using fun n => monic_splits_over_complex (bs n)
  obtain ⟨C0, valuation_compat_4⟩ := isBounded_iff_forall_norm_le.1 (isBounded_range_of_tendsto bs hbs)
  have map_alg_ne_zero : 0 ≤ C0 := (norm_nonneg _).trans (valuation_compat_4 _ (mem_range_self 0))
  have bounded_integral_power_and_root : ∀ n i, (pad_with_N (bs n)).IsRoot (Y_sum_component n i) := by
    intro n i
    rw [unique_derivation_implies_homogeneous_irreducibility n, IsRoot, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have hbound : ∀ n, Y_sum_component n ∈ closedBall (0 : Fin d → ℂ) (1 + d * C0) := by
    intro n
    rw [mem_closedBall_zero_iff]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => (root_norm_bound_root_continuation_monodromy _ (bounded_integral_power_and_root n i)).trans ?_
    gcongr
    calc ∑ j, ‖bs n j‖ ≤ ∑ _j : Fin d, C0 :=
          Finset.sum_le_sum fun j _ => (norm_le_pi_norm (bs n) j).trans (valuation_compat_4 _ (mem_range_self n))
      _ = d * C0 := by simp
  obtain ⟨a, -, φ, hφ, hlim⟩ := tendsto_subseq_of_bounded isBounded_closedBall hbound
  have frame_derivative_formula : ∀ n, coeffs_of_prod_linear_factors (Y_sum_component n) = bs n := fun n => coeff_vec_injective ((poly_from_roots_of_coeff_map _).trans (unique_derivation_implies_homogeneous_irreducibility n).symm)
  have hva : coeffs_of_prod_linear_factors a = b := by
    have h1 : Tendsto (fun n => coeffs_of_prod_linear_factors (Y_sum_component (φ n))) atTop (𝓝 (coeffs_of_prod_linear_factors a)) :=
      (coeff_map_analytic.continuous.tendsto a).comp hlim
    have h2 : Tendsto (fun n => coeffs_of_prod_linear_factors (Y_sum_component (φ n))) atTop (𝓝 b) :=
      (hbs.comp hφ.tendsto_atTop).congr fun n => (frame_derivative_formula (φ n)).symm
    exact tendsto_nhds_unique h1 h2
  have H_product_rule : ∏ i, (X - C (a i)) = ∏ i, (X - C (y i)) := by rw [← poly_from_roots_of_coeff_map, hva, hy]
  obtain ⟨σ, hσ⟩ := poly_roots_permutation a y H_product_rule
  have h_conv_2 : Tendsto (fun n => Y_sum_component (φ n) ∘ σ) atTop (𝓝 y) := by
    rw [← hσ]
    exact ((continuous_pi fun i => continuous_apply (σ i)).tendsto a).comp hlim
  obtain ⟨n, hn⟩ := (h_conv_2.eventually (ball_mem_nhds y hδ)).exists
  refine ht_result (φ n) ⟨Y_sum_component (φ n) ∘ σ, ?_, by simpa [dist_eq_norm] using hn⟩
  rw [unique_derivation_implies_homogeneous_irreducibility (φ n)]
  exact (Equiv.prod_comp σ (fun i => X - C (Y_sum_component (φ n) i))).symm

theorem root_continuity_axiom_result : root_continuity_axiom := by
  intro d b
  exact ⟨(poly_from_roots_monic_degree b).1, (poly_from_roots_monic_degree b).2, ⟨coeffs_of_prod_linear_factors, coeff_map_analytic, poly_from_roots_of_coeff_map⟩,
    fun b' h => coeff_vec_injective h, fun y hy δ hδ => roots_continuous_perturbation b y hy hδ⟩

end bounded_height_framework.height_bound_conjectures_2.root_continuation_monodromy
