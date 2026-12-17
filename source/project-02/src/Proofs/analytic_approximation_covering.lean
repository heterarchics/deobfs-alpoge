import Proofs.multiplicity_chart_invariance

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace bounded_height_framework.height_bound_conjectures_2.valuation_dimension_and_covering_bounds
open main_multivariable_approximation (lifting_data_valuation_ring_axioms squared_norm_sum_main_multivariable_approximation)

variable {X : Type} [TopologicalSpace X]

private lemma cover_has_partition_of_unity {m : ℕ} (U : structure_with_polynomial_data X m) : U.degree_d_covering id 1 := by
  refine ⟨fun x _ => ?_, fun x _ => by simp⟩
  have h : IsEvenlyCovered (id : X → X) x Unit :=
    ⟨inferInstance, univ, mem_univ x, isOpen_univ, isOpen_univ,
      ((Homeomorph.Set.univ X).trans (Homeomorph.prodUnique X Unit).symm).trans
        ((Homeomorph.Set.univ X).symm.prodCongr (Homeomorph.refl Unit)), fun y => rfl⟩
  exact h.to_isEvenlyCovered_preimage

private lemma transition_preserves_root_property (hl : entropy_admissibility) (h_trans_basis : base_setup_properties) {m d : ℕ} {U : structure_with_polynomial_data X m} {y : X → lifting_data_valuation_ring_axioms (d + 2)}
    {κ : X → ℝ} (hU : U.valid_branch_chart) (hy : U.is_admissible_tuple y) (hκ : U.weight_function_structure y κ) (v : ℤ × ℤ × ℤ) :
    U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation (U.bounded_hull y κ v) := by
  obtain ⟨-, -, -, -, -, -, hα, -, -⟩ := hl.weakly_differentiable_of_norm_bounded m X U hU
  have hψ := (h_trans_basis m d X U y hU hy).1
  obtain ⟨c, hc⟩ := hκ.free
  have h_generic : ∀ B, U.admissible_data_condition_linear_recurrence_and_polynomial_bounds B → U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation B := fun B hB => Submodule.subset_span hB
  have aeval_comp_eq : U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation κ := by
    have : κ = (κ + (c : ℝ) • U.α) - (c : ℝ) • U.α := by abel
    rw [this]
    exact Submodule.sub_mem _ (h_generic _ hc) (Submodule.smul_mem _ _ (h_generic _ hα))
  exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (h_generic _ hα))
    (Submodule.smul_mem _ _ (h_generic _ hψ))) (Submodule.smul_mem _ _ aeval_comp_eq)

private lemma exists_sigma_approximation (hl : entropy_admissibility) {m : ℕ} {U V : structure_with_polynomial_data X m} {J : X → ℂ} (hU : U.connected_branch_chart)
    (hUV : U.graded_automorphism V J) {φ : X → ℝ} (hφ : ContinuousOn φ U.Ω) {h : X → ℂ} (hh : h ∈ V.bounded_function_subalgebra (φ - V.α)) :
    ∃ σ : Fin (m + 1) → X → ℂ, (∀ i, σ i ∈ U.bounded_function_subalgebra φ) ∧ ∀ x ∈ V.Ω, max_abs_value σ x = ‖h x‖ ^ 2 * (1 + squared_norm_sum_main_multivariable_approximation (V.p x)) := by
  obtain ⟨non_splitting_chain, house_zero_eq_zero_house_function_and_theta_polynomials, C, hC⟩ := hh
  have analytic_at_squared_norm : ∀ x, 0 ≤ squared_norm_sum_main_multivariable_approximation (V.p x) := fun x => Finset.sum_nonneg fun j _ => by positivity
  have exp_nilpotent_intertiner : ∀ x, Real.exp (V.α x) = 1 + squared_norm_sum_main_multivariable_approximation (V.p x) := fun x => by
    unfold structure_with_polynomial_data.α
    rw [Real.exp_log]
    linarith [analytic_at_squared_norm x]
  have log_bound_2 : ∀ x ∈ V.Ω, ‖h x‖ ^ 2 * (1 + squared_norm_sum_main_multivariable_approximation (V.p x)) ≤ C * Real.exp (φ x) := by
    intro x hx
    have h1 := hC x hx
    rw [← exp_nilpotent_intertiner, show φ x = (φ - V.α) x + V.α x by simp, Real.exp_add, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
  have hypothesis_name : ∀ i : Fin m, V.monodromy_around_circle fun x => V.p x i := by
    intro i O σ' hσ'
    refine ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m => ℂ) i).differentiable.differentiableOn).congr
      fun ξ hξ => ?_
    simp [(hσ'.2.2 ξ hξ).2]
  let f : Fin (m + 1) → X → ℂ := Fin.cons h (fun i x => h x * V.p x i)
  have rational_in_zmultiples_implies_zero : f 0 = h := rfl
  have bilinear_form_sub_left : ∀ i : Fin m, f i.succ = fun x => h x * V.p x i := fun i => rfl
  have hfb : ∀ i, ∀ x ∈ V.Ω, ‖f i x‖ ^ 2 ≤ ‖h x‖ ^ 2 * (1 + squared_norm_sum_main_multivariable_approximation (V.p x)) := by
    intro i x hx
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [rational_in_zmultiples_implies_zero]
      nlinarith [analytic_at_squared_norm x, sq_nonneg ‖h x‖]
    · rw [bilinear_form_sub_left, norm_mul, mul_pow]
      have hj : ‖V.p x j‖ ^ 2 ≤ squared_norm_sum_main_multivariable_approximation (V.p x) :=
        Finset.single_le_sum (f := fun j => ‖V.p x j‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ j)
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h_f_in_ring : ∀ i, f i ∈ V.bounded_function_subalgebra φ := by
    intro i
    refine ⟨?_, ?_, C, fun x hx => (hfb i x hx).trans (log_bound_2 x hx)⟩
    · refine Fin.cases non_splitting_chain (fun j => ?_) i
      rw [bilinear_form_sub_left]
      intro O σ' hσ'
      exact (non_splitting_chain O σ' hσ').mul (hypothesis_name j O σ' hσ')
    · intro x hx
      refine Fin.cases (house_zero_eq_zero_house_function_and_theta_polynomials x hx) (fun j => ?_) i
      simp [bilinear_form_sub_left, house_zero_eq_zero_house_function_and_theta_polynomials x hx]
  have group_morphism_eq_of_hom_eq := fun i => (((hl.change m X U V J hU hUV).2.2.2 X id 1 (cover_has_partition_of_unity U)).2.2.2.2 φ hφ).2.1 (f i)
    (h_f_in_ring i)
  choose σ hσ h_sigma_8 using group_morphism_eq_of_hom_eq
  refine ⟨σ, fun i => hσ i, fun x hx => ?_⟩
  have h_val_ge_one : ∀ i, σ i x = f i x := fun i => h_sigma_8 i hx
  simp only [max_abs_value, squared_norm_sum_main_multivariable_approximation, h_val_ge_one, Fin.sum_univ_succ, rational_in_zmultiples_implies_zero, bilinear_form_sub_left, norm_mul, mul_pow]
  rw [← Finset.mul_sum]
  ring

private lemma nonvanishing_transfer_between_domains (hl : entropy_admissibility) {m : ℕ} {V T : structure_with_polynomial_data X m} {J : X → ℂ} (hV : V.connected_branch_chart)
    (mem_v : V.graded_automorphism T J) {h : X → ℂ} (hh : V.monodromy_around_circle h) (hx : ∃ x ∈ V.Ω, h x ≠ 0) : ∃ x ∈ T.Ω, h x ≠ 0 := by
  obtain ⟨-, -, -, -, -, hcont, fiber_product_construction, -⟩ := hl.lintegral_tsum_ite_eq_change_of_vars m X V hV.1
  obtain ⟨k, hk, h_is_open_biunion, -⟩ := mem_v.2.2.1
  obtain ⟨x₀, hx₀⟩ := mem_v.2.1
  rw [h_is_open_biunion] at hx₀ ⊢
  obtain ⟨x0_in_omega, h_second_component_6⟩ := hx₀
  have h_second_component_17 := (fiber_product_construction hV.2.isPreconnected h hh hx).1 x0_in_omega
  have orthogonality_condition : ContinuousWithinAt k V.Ω x₀ := hcont k hk.1 x₀ x0_in_omega
  have hmem : k ⁻¹' {0}ᶜ ∈ 𝓝[V.Ω] x₀ :=
    orthogonality_condition.preimage_mem_nhdsWithin (isOpen_compl_singleton.mem_nhds h_second_component_6)
  obtain ⟨t, ht, height_one_spectrum_of_maximal⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hmem
  obtain ⟨y, specialization_transfer_preservation_polynomial_evaluation_and_n, hyV, hy⟩ := mem_closure_iff_nhds.1 h_second_component_17 t ht
  exact ⟨y, ⟨hyV, height_one_spectrum_of_maximal ⟨specialization_transfer_preservation_polynomial_evaluation_and_n, hyV⟩⟩, hy⟩

private lemma nonvanishing_from_weighted_bound {m l : ℕ} {T : structure_with_polynomial_data X m} {h q : X → ℂ} (hh : T.monodromy_around_circle h) (hq : T.monodromy_around_circle q)
    (zero_character_bounded_denominator : ∀ x ∈ T.Ω, q x ≠ 0) {ψ : X → ℝ} {K : ℝ}
    (hb : ∀ x ∈ T.Ω, ‖h x‖ ^ 2 ≤ K * (‖q x‖ ^ 2) ^ l * Real.exp (ψ x)) (hx : ∃ x ∈ T.Ω, h x ≠ 0) :
    ∃ g ∈ T.bounded_function_subalgebra ψ, g ≠ 0 := by
  classical
  obtain ⟨x₀, hx₀, h_remainder_7⟩ := hx
  refine ⟨fun x => if x ∈ T.Ω then h x * (q x)⁻¹ ^ l else 0, ⟨?_, ?_, K, ?_⟩, ?_⟩
  · intro O σ hσ
    have hd : DifferentiableOn ℂ (fun ξ => h (σ ξ) * (q (σ ξ))⁻¹ ^ l) O :=
      (hh O σ hσ).mul (((hq O σ hσ).inv fun ξ hξ => zero_character_bounded_denominator _ (hσ.2.2 ξ hξ).1).pow l)
    refine hd.congr fun ξ hξ => ?_
    simp [Function.comp, (hσ.2.2 ξ hξ).1]
  · intro x hx
    simp [hx]
  · intro x h_prod_ne_zero
    have hQ : 0 < (‖q x‖ ^ 2) ^ l := pow_pos (pow_pos (norm_pos_iff.2 (zero_character_bounded_denominator x h_prod_ne_zero)) 2) l
    have e : ‖h x * (q x)⁻¹ ^ l‖ ^ 2 = ‖h x‖ ^ 2 / (‖q x‖ ^ 2) ^ l := by
      rw [norm_mul, norm_pow, norm_inv, div_eq_mul_inv]
      ring
    simp only [h_prod_ne_zero, ite_true]
    rw [e, div_le_iff₀ hQ]
    calc ‖h x‖ ^ 2 ≤ K * (‖q x‖ ^ 2) ^ l * Real.exp (ψ x) := hb x h_prod_ne_zero
      _ = K * Real.exp (ψ x) * (‖q x‖ ^ 2) ^ l := by ring
  · intro h0
    have := congrFun h0 x₀
    simp [hx₀, h_remainder_7, zero_character_bounded_denominator x₀ hx₀] at this

private lemma algebraic_inequality_bound_analytic_approximation_and_vanishing {l c : ℕ} (hl : 0 < l) {a s u w q t C C₂ : ℝ} (ha : 0 ≤ a) (hs : 0 ≤ s) (hu : 0 ≤ u)
    (hw : 0 ≤ w) (hq : 0 ≤ q) (ht : 0 ≤ t)
    (h₁ : (a * (1 + s)) ^ (l : ℝ)⁻¹ * Real.exp (c * Real.log (1 + u)) ≤ C * w)
    (h₂ : w * (1 + u) ≤ C₂ * (q * (1 + t))) :
    a ≤ (max C 0 * max C₂ 0) ^ l * q ^ l *
      Real.exp (l * (Real.log (1 + t) - (c + 1 : ℝ) * Real.log (1 + u)) - Real.log (1 + s)) := by
  have hA : 0 ≤ a * (1 + s) := mul_nonneg ha (by linarith)
  have h_first_component_13 : Real.exp (Real.log (1 + u)) = 1 + u := Real.exp_log (by linarith)
  have h1s : Real.exp (Real.log (1 + s)) = 1 + s := Real.exp_log (by linarith)
  have h1t : Real.exp (Real.log (1 + t)) = 1 + t := Real.exp_log (by linarith)
  have hC : 0 ≤ max C 0 := le_max_right _ _
  have hC₂ : 0 ≤ max C₂ 0 := le_max_right _ _
  have hR : 0 ≤ (a * (1 + s)) ^ (l : ℝ)⁻¹ := Real.rpow_nonneg hA _
  have h3 : (a * (1 + s)) ^ (l : ℝ)⁻¹ * Real.exp ((c + 1 : ℝ) * Real.log (1 + u)) ≤
      max C 0 * max C₂ 0 * (q * (1 + t)) := by
    have e : Real.exp ((c + 1 : ℝ) * Real.log (1 + u)) = Real.exp (c * Real.log (1 + u)) * (1 + u) := by
      rw [add_mul, one_mul, Real.exp_add, h_first_component_13]
    rw [e, ← mul_assoc]
    calc (a * (1 + s)) ^ (l : ℝ)⁻¹ * Real.exp (c * Real.log (1 + u)) * (1 + u)
        ≤ (max C 0 * w) * (1 + u) :=
          mul_le_mul_of_nonneg_right (h₁.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hw))
            (by linarith)
      _ = max C 0 * (w * (1 + u)) := by ring
      _ ≤ max C 0 * (max C₂ 0 * (q * (1 + t))) :=
          mul_le_mul_of_nonneg_left
            (h₂.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg hq (by linarith)))) hC
      _ = max C 0 * max C₂ 0 * (q * (1 + t)) := by ring
  have h4 := pow_le_pow_left₀ (mul_nonneg hR (Real.exp_pos _).le) h3 l
  rw [mul_pow, Real.rpow_inv_natCast_pow hA (by omega), ← Real.exp_nat_mul] at h4
  have hE : 0 < Real.exp (l * ((c + 1 : ℝ) * Real.log (1 + u))) * (1 + s) :=
    mul_pos (Real.exp_pos _) (by linarith)
  have inverse_complexity_factor : Real.exp (l * (Real.log (1 + t) - (c + 1 : ℝ) * Real.log (1 + u)) - Real.log (1 + s)) =
      (1 + t) ^ l / (Real.exp (l * ((c + 1 : ℝ) * Real.log (1 + u))) * (1 + s)) := by
    rw [show (l : ℝ) * (Real.log (1 + t) - (c + 1 : ℝ) * Real.log (1 + u)) - Real.log (1 + s) =
        l * Real.log (1 + t) - (l * ((c + 1 : ℝ) * Real.log (1 + u)) + Real.log (1 + s)) by ring,
      Real.exp_sub, Real.exp_add, h1s, Real.exp_nat_mul, h1t]
  rw [inverse_complexity_factor, ← mul_div_assoc, le_div_iff₀ hE]
  calc a * (Real.exp (l * ((c + 1 : ℝ) * Real.log (1 + u))) * (1 + s))
      = a * (1 + s) * Real.exp (l * ((c + 1 : ℝ) * Real.log (1 + u))) := by ring
    _ ≤ (max C 0 * max C₂ 0 * (q * (1 + t))) ^ l := h4
    _ = (max C 0 * max C₂ 0) ^ l * q ^ l * (1 + t) ^ l := by
      rw [mul_pow (max C 0 * max C₂ 0), mul_pow q, ← mul_assoc]

private lemma weight_function_agreement_on_subdomain (hl : entropy_admissibility) {n : ℕ} {V W : structure_with_polynomial_data X (n + 1)} (hV : V.valid_branch_chart) (hW : W.valid_branch_chart)
    (hp : W.p = V.p) (sym_implies : W.Ω ⊆ V.Ω) (kernel_nonzero : V.Ω.Nonempty) (total_coeff_degree : W.degree_2 = V.degree_2) {φ : X → ℝ}
    (hφ : V.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation φ) : W.limit_valuation φ = V.limit_valuation φ := by
  have hpos : 1 ≤ V.degree_2 := by
    obtain ⟨x, hx⟩ := kernel_nonzero
    have hcard := (hl.lintegral_tsum_ite_eq_change_of_vars (n + 1) X V hV).2.1 (V.p x) (hV.2.1 x hx)
    have hfin : (V.fiber_of_p (V.p x)).Finite := hV.2.2.2 _
    have hmem : x ∈ V.fiber_of_p (V.p x) := ⟨hx, rfl⟩
    rw [← hcard]
    exact Nat.one_le_iff_ne_zero.mpr ((Set.ncard_pos hfin).mpr ⟨x, hmem⟩).ne'
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ᶠ L in integer_real_part_set n, (W.line_chart L).frame_degree φ = (V.line_chart L).frame_degree φ := by
    filter_upwards [(hl.line n).2.2.2.2.2 X V hV, (hl.line n).2.2.2.2.2 X W hW] with L h_lv_zero three_div_sqrt_t
    obtain ⟨h_exists_18, h_second_component_20, -, -, -, h_prop_4, -, -⟩ := h_lv_zero
    obtain ⟨h_extend_w, h_sqrt_bound_2, -⟩ := three_div_sqrt_t
    obtain ⟨a, c, hac⟩ := ((hl.degree X (V.line_chart L) h_exists_18).2.2.2.2 φ (h_prop_4 φ hφ)).1
    refine (hl.degree X (W.line_chart L) h_extend_w).1 φ _ ⟨a, c, fun s hs hsa => ?_⟩
    have hsub : (W.line_chart L).fiber_of_p s ⊆ (V.line_chart L).fiber_of_p s := by
      rintro x ⟨⟨hxW, hxL⟩, hxs⟩
      refine ⟨⟨sym_implies hxW, ?_⟩, ?_⟩
      · rw [hp] at hxL; exact hxL
      · simp only [structure_with_polynomial_data.line_chart, Set.mem_preimage, Set.mem_singleton_iff] at hxs ⊢
        rw [← hp]; exact hxs
    have h_last_obtain_4 := (hl.lintegral_tsum_ite_eq_change_of_vars 1 X (W.line_chart L) h_extend_w).2.1 s hs
    have hne' : ((W.line_chart L).fiber_of_p s).Nonempty := by
      apply Set.nonempty_of_ncard_ne_zero
      rw [h_last_obtain_4, h_sqrt_bound_2, total_coeff_degree]; omega
    obtain ⟨z, hz⟩ := hne'
    have hzV := hsub hz
    have h_in_span_2 : MvPolynomial.eval s (V.line_chart L).Δ ≠ 0 := by
      have h1 := h_exists_18.2.1 z hzV.1
      have h2 : (V.line_chart L).p z = s := hzV.2
      rwa [h2] at h1
    have h_tsum_eq := (hl.lintegral_tsum_ite_eq_change_of_vars 1 X (V.line_chart L) h_exists_18).2.1 s h_in_span_2
    have heq : (W.line_chart L).fiber_of_p s = (V.line_chart L).fiber_of_p s :=
      Set.eq_of_subset_of_ncard_le hsub (by rw [h_last_obtain_4, h_tsum_eq, h_sqrt_bound_2, h_second_component_20, total_coeff_degree]) (h_exists_18.2.2.2 s)
    rw [heq]
    exact hac s h_in_span_2 hsa
  unfold structure_with_polynomial_data.limit_valuation
  congr 1
  ext b
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hb
    filter_upwards [hb, homogeneous_form_eval_diophantine_approximation_main_2] with L h1 h2
    rw [← h2]; exact h1
  · intro hb
    filter_upwards [hb, homogeneous_form_eval_diophantine_approximation_main_2] with L h1 h2
    rw [h2]; exact h1

theorem core_main_result_analytic_approximation_and_vanishing : prop_e_hypothesis_chain := by
  intro hl h_common_result _ hvc cone_witt_cond quadratic_form_bound_by_rank homogeneous_form_eval_diophantine_approximation_main_2 row_op_closed h_trans_basis n d X _ U y κ hD
  obtain ⟨hu_prop, -, hy, -, hcan⟩ := hD
  have hUs := hu_prop.1
  obtain ⟨c₀, hex⟩ := hcan.exact
  refine ⟨c₀ + 1, fun v V' l h_last_bound hbelow => ?_⟩
  obtain ⟨⟨J', hUV'⟩, h', hh', h_below_bound⟩ := hbelow
  have derivation_comb_zero := transition_preserves_root_property hl h_trans_basis hUs hy hcan v
  obtain ⟨-, -, -, -, -, -, weak_diff_bound, -, htc⟩ := hl.weakly_differentiable_of_norm_bounded (n + 1) X U hUs
  have h_good_limit_7 : ∀ {W : structure_with_polynomial_data X (n + 1)} {B}, W.admissible_data_condition_linear_recurrence_and_polynomial_bounds B → W.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation B := fun hB => Submodule.subset_span hB
  have h_has_good_limit_7 : U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation ((l : ℝ) • U.bounded_hull y κ v) := Submodule.smul_mem _ _ derivation_comb_zero
  obtain ⟨h_change_result_2, h_change_result_3, h_change_result, -⟩ := hl.change (n + 1) X U V' J' hu_prop hUV'
  obtain ⟨σ, hσ, h_val_ge_one⟩ := exists_sigma_approximation hl hu_prop hUV' (htc _ h_has_good_limit_7).1 hh'
  obtain ⟨C, hC⟩ := hex v l (n + 2) σ h_last_bound hσ
  have hφ₀ : U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation (U.bounded_hull y κ v + (c₀ : ℝ) • U.α) :=
    Submodule.add_mem _ derivation_comb_zero (Submodule.smul_mem _ _ (h_good_limit_7 weak_diff_bound))
  obtain ⟨r, W, hW, h_bound_99⟩ := (homogeneous_form_eval_diophantine_approximation_main_2 (n + 1) X U _ hUs hφ₀).2
  have hdom : ∀ x ∈ U.Ω, max_abs_value σ x ^ (l : ℝ)⁻¹ * Real.exp (c₀ * U.α x) ≤ C * max_abs_value W x := by
    intro x hx
    obtain ⟨f, hf, hfb, hfx⟩ := hC x hx
    exact hfx.trans (h_bound_99 f C hf (fun z hz => by simpa using hfb z hz) x hx)
  have h_vanishes_outside : ∀ x ∉ V'.Ω, h' x = 0 := hh'.2.1
  obtain ⟨x₁, hx₁⟩ := Function.ne_iff.1 h_below_bound
  have x1_in_domain : x₁ ∈ V'.Ω := by
    by_contra hx
    exact hx₁ (h_vanishes_outside x₁ hx)
  obtain ⟨k', -, h_witness_101, -⟩ := hUV'.2.2.1
  have v_le_u : V'.Ω ⊆ U.Ω := fun x hx => by rw [h_witness_101] at hx; exact hx.1
  have h_w_nonneg : W ≠ 0 := by
    rintro rfl
    have h1 := hdom x₁ (v_le_u x1_in_domain)
    have h_sqrt_pos : max_abs_value (0 : Fin r → X → ℂ) x₁ = 0 := by simp [max_abs_value, squared_norm_sum_main_multivariable_approximation]
    rw [h_sqrt_pos, mul_zero, h_val_ge_one x₁ x1_in_domain] at h1
    have hpos : 0 < ‖h' x₁‖ ^ 2 * (1 + squared_norm_sum_main_multivariable_approximation (V'.p x₁)) := by
      have : 0 ≤ squared_norm_sum_main_multivariable_approximation (V'.p x₁) := Finset.sum_nonneg fun i _ => by positivity
      have : 0 < ‖h' x₁‖ := norm_pos_iff.2 hx₁
      positivity
    have := mul_pos (Real.rpow_pos_of_pos hpos (l : ℝ)⁻¹) (Real.exp_pos (c₀ * U.α x₁))
    linarith
  obtain ⟨V, hM, C₂, h_extra_8, inductive_step_result, hMb⟩ := row_op_closed (n + 1) r X U _ W hu_prop hφ₀ hW h_w_nonneg
  have h_multiset_sum_eq : U.bounded_hull y κ v + (c₀ : ℝ) • U.α + U.α = U.bounded_hull y κ (v + (((c₀ + 1 : ℕ) : ℤ), 0, 0)) := by
    funext x
    simp only [structure_with_polynomial_data.bounded_hull, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Prod.fst_add, Prod.snd_add, add_zero]
    push_cast
    ring
  rw [h_multiset_sum_eq] at h_extra_8
  refine ⟨V, h_extra_8, ?_⟩
  obtain ⟨⟨J, hUV⟩, -⟩ := h_extra_8
  obtain ⟨h_good_hypotheses_3, component_weight, -, -⟩ := hl.change (n + 1) X U V J hu_prop hUV
  obtain ⟨T, I, I', h_cd_positive, mem_v, h_separated⟩ := h_common_result (n + 1) X U V V' J J' hu_prop hUV hUV'
  obtain ⟨h_moller_condition, h_inductive_step_7, good_limit_2, -⟩ := hl.change (n + 1) X V T I h_good_hypotheses_3 mem_v
  obtain ⟨-, -, h_inductive_step_4, -⟩ := hl.change (n + 1) X V' T I' h_change_result_2 h_separated
  obtain ⟨T₂, I₂, -, h_indep_15, interval_bound, -⟩ := h_common_result (n + 1) X V' T T I' I' h_change_result_2 h_separated h_separated
  obtain ⟨h_change_witness, -, -, -⟩ := hl.change (n + 1) X T T₂ I₂ h_moller_condition interval_bound
  have hsub : ∀ {A B : structure_with_polynomial_data X (n + 1)} {K : X → ℂ}, A.graded_automorphism B K → B.Ω ⊆ A.Ω := by
    intro A B K hAB x hx
    obtain ⟨k, -, hk, -⟩ := hAB.2.2.1
    rw [hk] at hx
    exact hx.1
  have omega_subset_2 : T₂.Ω ⊆ T.Ω := hsub interval_bound
  have h_quad_relation : T.Ω ⊆ V.Ω := hsub mem_v
  have omega_subset : T.Ω ⊆ V'.Ω := hsub h_separated
  have hVU : V.Ω ⊆ U.Ω := hsub hUV
  set c : ℕ := c₀ + 1 with hc
  set φ : X → ℝ := V.α - (c : ℝ) • U.α with hφ
  have h_weakly_differentiable : V.admissible_data_condition_linear_recurrence_and_polynomial_bounds V.α := by
    obtain ⟨-, -, -, -, -, -, h, -, -⟩ := hl.weakly_differentiable_of_norm_bounded (n + 1) X V h_good_hypotheses_3.1
    exact h
  have h_phi_zero_2 : T.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation φ := Submodule.sub_mem _ (h_good_limit_7 (h_inductive_step_7 _ h_weakly_differentiable))
    (Submodule.smul_mem _ _ (h_good_limit_7 (h_inductive_step_7 _ (component_weight _ weak_diff_bound))))
  have h_admissible_data_2 : T.admissible_data_condition_linear_recurrence_and_polynomial_bounds U.α := h_inductive_step_7 _ (component_weight _ weak_diff_bound)
  have h_t2_alpha_eq : T₂.α = V'.α := by
    funext x
    simp only [structure_with_polynomial_data.α, h_indep_15]
  have h_mem_kernel : V'.polynomial_growth_holomorphic h' := by
    have has_good_limit_13 : V'.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation ((l : ℝ) • U.bounded_hull y κ v - V'.α) :=
      Submodule.sub_mem _ (h_change_result _ h_has_good_limit_7) (h_good_limit_7 (by
        obtain ⟨-, -, -, -, -, -, h, -, -⟩ := hl.weakly_differentiable_of_norm_bounded (n + 1) X V' h_change_result_2.1
        exact h))
    exact ((hl.chart_growth_finiteness (n + 1) X V' h_change_result_2.1).2 _ has_good_limit_13).2.2.1 h' (Or.inr hh')
  have h_poly_growth_6 : T.polynomial_growth_holomorphic h' := h_separated.2.2.2.1 h' h_mem_kernel
  have h_poly_growth_2 : T₂.polynomial_growth_holomorphic h' := interval_bound.2.2.2.1 h' h_poly_growth_6
  have h_poly_growth_4 : T₂.polynomial_growth_holomorphic hM := interval_bound.2.2.2.1 _ (mem_v.2.2.2.1 _ (hUV.2.2.2.1 _ inductive_step_result))
  obtain ⟨x₂, hx₂, clopen_constant⟩ := nonvanishing_transfer_between_domains hl h_change_result_2 h_separated h_mem_kernel.1 ⟨x₁, x1_in_domain, hx₁⟩
  obtain ⟨x₃, hx₃, nonvanishing_transfer_2⟩ := nonvanishing_transfer_between_domains hl h_moller_condition interval_bound h_poly_growth_6.1 ⟨x₂, hx₂, clopen_constant⟩
  have hbound : ∀ x ∈ T₂.Ω, ‖h' x‖ ^ 2 ≤ (max C 0 * max C₂ 0) ^ l * (‖hM x‖ ^ 2) ^ l *
      Real.exp (((l : ℝ) • φ - T₂.α) x) := by
    intro x hx
    have h_prod_ne_zero := omega_subset_2 hx
    have hxV := h_quad_relation h_prod_ne_zero
    have h_x_in_set := omega_subset h_prod_ne_zero
    have hxU := hVU hxV
    have h1 := hdom x hxU
    rw [h_val_ge_one x h_x_in_set] at h1
    have h2 := (hMb x hxV).2
    have hn : ∀ {k : ℕ} (z : Fin k → ℂ), 0 ≤ squared_norm_sum_main_multivariable_approximation z := fun z => Finset.sum_nonneg fun i _ => by positivity
    have h_coeff_eq_15 : (‖h' x‖ ^ 2 * (1 + squared_norm_sum_main_multivariable_approximation (V'.p x))) ^ (l : ℝ)⁻¹ * Real.exp (c₀ * Real.log (1 + squared_norm_sum_main_multivariable_approximation (U.p x))) ≤
        C * max_abs_value W x := h1
    have key := algebraic_inequality_bound_analytic_approximation_and_vanishing (c := c₀) (a := ‖h' x‖ ^ 2) (s := squared_norm_sum_main_multivariable_approximation (V'.p x)) (u := squared_norm_sum_main_multivariable_approximation (U.p x)) (w := max_abs_value W x)
      (q := ‖hM x‖ ^ 2) (t := squared_norm_sum_main_multivariable_approximation (V.p x)) h_last_bound (sq_nonneg _) (hn _) (hn _) (hn _) (sq_nonneg _) (hn _) h_coeff_eq_15 h2
    convert key using 3
    simp only [hφ, h_t2_alpha_eq, hc, structure_with_polynomial_data.α, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  obtain ⟨g, hg, hg0⟩ := nonvanishing_from_weighted_bound h_poly_growth_2.1 h_poly_growth_4.1
    (fun x hx => ((hMb x (h_quad_relation (omega_subset_2 hx))).1)) hbound ⟨x₃, hx₃, nonvanishing_transfer_2⟩
  have h_equiv_structure : T.equiv_structure T₂ ((l : ℝ) • φ) := ⟨⟨I₂, interval_bound⟩, g, hg, hg0⟩
  have h_z_2 : (0 : ℝ) < l := by exact_mod_cast h_last_bound
  have h_quad_form_bound := quadratic_form_bound_by_rank n X T T₂ φ U.α l (c : ℝ) h_moller_condition h_phi_zero_2 h_admissible_data_2 h_z_2 h_equiv_structure
  have hφc : φ + (c : ℝ) • U.α = V.α := by simp [hφ]
  rw [hφc] at h_quad_form_bound
  have hα' : V'.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation V'.α := h_good_limit_7 (by
    obtain ⟨-, -, -, -, -, -, h, -, -⟩ := hl.weakly_differentiable_of_norm_bounded (n + 1) X V' h_change_result_2.1
    exact h)
  have pairing_eq : T₂.degree_2 = V'.degree_2 := by
    have e1 := (cone_witt_cond n X T₂ h_change_witness).2.1
    have e2 := (cone_witt_cond n X V' h_change_result_2).2.1
    have eval_one_neg_three_sum_twelve := (hvc n X T T₂ I₂ V'.α h_moller_condition interval_bound (h_inductive_step_4 _ hα')).1
    have eval_one_plus_three_sum_twelve := (hvc n X V' T I' V'.α h_change_result_2 h_separated hα').1
    rw [h_t2_alpha_eq] at e1
    exact_mod_cast e1.symm.trans (eval_one_neg_three_sum_twelve.trans (eval_one_plus_three_sum_twelve.trans e2))
  have h_nat_degree_le_p : T₂.limit_valuation U.α = V'.limit_valuation U.α :=
    weight_function_agreement_on_subdomain hl h_change_result_2.1 h_change_witness.1 h_indep_15 (omega_subset_2.trans omega_subset) hUV'.2.1 pairing_eq (h_good_limit_7 (h_change_result_3 _ weak_diff_bound))
  have eval_zero_neg_poly_eq_t_minus_three_sq := (hvc n X V T I V.α h_good_hypotheses_3 mem_v (h_good_limit_7 h_weakly_differentiable)).1
  have eval_zero_neg_poly_eq_three_t_minus_one_sq := (cone_witt_cond n X V h_good_hypotheses_3).2.1
  rw [pairing_eq, h_nat_degree_le_p, eval_zero_neg_poly_eq_t_minus_three_sq, eval_zero_neg_poly_eq_three_t_minus_one_sq] at h_quad_form_bound
  exact h_quad_form_bound

end bounded_height_framework.height_bound_conjectures_2.valuation_dimension_and_covering_bounds
