import Proofs.height_theta_series_approximation
import Proofs.gaussian_transform_class
import Proofs.int_to_real_dense_embedding

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.m_def_7
open Matrix Complex Filter Topology
open bilinear_form_shift_operator (structure_morphism_data exp_decay_factor evaluate_over_D smooth_decay_condition extremal_vector_structure norm_sq_of_bounded_degree)

private theorem sumfun_zero_is_zero {ι : Type} : evaluate_over_D (0 : ι → ℤ) = 0 := by
  funext i; simp [evaluate_over_D]

private theorem sumfun_additive {ι : Type} (a b : ι → ℤ) : evaluate_over_D (a + b) = evaluate_over_D a + evaluate_over_D b := by
  funext i; simp [evaluate_over_D]

variable {ι : Type} [Fintype ι]

private theorem vanishing_on_affine_line {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ} {f : (ι → ℝ) → ℂ}
    (hf : smooth_decay_condition E J f) (q w : ι → ℝ) (h : ∀ t : ℝ, f (t • w + q) = 0) : f (J *ᵥ w + q) = 0 := by
  set g : ℂ → ℂ := fun t =>
    structure_morphism_data E q f (bilinear_form_shift_operator.cons_bit J t w) * exp ((Real.pi * ‖t‖ ^ 2 * norm_sq_of_bounded_degree E J w / 2 : ℝ) : ℂ) with hg
  have hd : Differentiable ℂ g := hf.matrix_eq_entrywise q w
  have finrank_eq_3 : ∀ t : ℝ, g t = 0 := by
    intro t
    simp [hg, structure_morphism_data, bilinear_form_shift_operator.cons_bit, h]
  have delta_neighborhood : ∃ᶠ z in 𝓝[≠] (0 : ℂ), g z = 0 := by
    have ht : Tendsto (fun n : ℕ => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
      · simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
      · simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Complex.ofReal_eq_zero]
        positivity
    exact ht.frequently (Frequently.of_forall fun n => finrank_eq_3 _)
  have hI : g I = 0 :=
    AnalyticOnNhd.eqOn_zero_of_preconnected_of_frequently_eq_zero (f := g) (fun z _ => hd.analyticAt z)
      isPreconnected_univ (Set.mem_univ 0) delta_neighborhood (Set.mem_univ I)
  simpa [hg, structure_morphism_data, bilinear_form_shift_operator.cons_bit, bilinear_form_shift_operator.exp_decay_factor, Complex.exp_ne_zero] using hI

private theorem vanishing_on_line_from_dyadic {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ} {f : (ι → ℝ) → ℂ}
    (hf : smooth_decay_condition E J f) (q w : ι → ℝ) (h : ∀ n : ℕ, f ((1 / 2 ^ n : ℝ) • w + q) = 0) (t : ℝ) :
    f (t • w + q) = 0 := by
  set g : ℂ → ℂ := fun t =>
    structure_morphism_data E q f (bilinear_form_shift_operator.cons_bit J t w) * exp ((Real.pi * ‖t‖ ^ 2 * norm_sq_of_bounded_degree E J w / 2 : ℝ) : ℂ) with hg
  have hd : Differentiable ℂ g := hf.matrix_eq_entrywise q w
  have existence_special_eigenvector : ∀ n : ℕ, g ((1 / 2 ^ n : ℝ) : ℂ) = 0 := by
    intro n
    simp only [hg, structure_morphism_data, bilinear_form_shift_operator.cons_bit, Complex.ofReal_re, Complex.ofReal_im, zero_smul, add_zero]
    rw [h n]
    simp
  have delta_neighborhood : ∃ᶠ z in 𝓝[≠] (0 : ℂ), g z = 0 := by
    have ht : Tendsto (fun n : ℕ => ((1 / 2 ^ n : ℝ) : ℂ)) atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
      · have h0 : Tendsto (fun n : ℕ => (1 / 2 ^ n : ℝ)) atTop (𝓝 0) := by
          have h2 := tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ)))
          simpa [one_div, Function.comp_def] using h2
        simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp h0
      · simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Complex.ofReal_eq_zero]
        positivity
    exact ht.frequently (Frequently.of_forall existence_special_eigenvector)
  have height_of_finite_family_nonneg : g (t : ℂ) = 0 :=
    AnalyticOnNhd.eqOn_zero_of_preconnected_of_frequently_eq_zero (f := g) (fun z _ => hd.analyticAt z)
      isPreconnected_univ (Set.mem_univ 0) delta_neighborhood (Set.mem_univ _)
  simp only [hg, structure_morphism_data, bilinear_form_shift_operator.cons_bit, Complex.ofReal_re, Complex.ofReal_im, zero_smul, add_zero] at height_of_finite_family_nonneg
  simpa [bilinear_form_shift_operator.exp_decay_factor, Complex.exp_ne_zero] using height_of_finite_family_nonneg

variable [DecidableEq ι]

private theorem vanishing_on_submodule_from_lattice {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ} {f : (ι → ℝ) → ℂ}
    (L : AddSubgroup (ι → ℤ)) (N : ℕ) (w : ι → ℝ) (hN : 0 < N) (hL : ∀ a : ι → ℤ, N • a ∈ L)
    (hf : smooth_decay_condition E J f) (hz : ∀ n : ℕ, ∀ a ∈ L, f ((1 / 2 ^ n : ℝ) • w + evaluate_over_D a) = 0) :
    ∃ W ∈ extremal_vector_structure J w, ∀ x ∈ W, f x = 0 := by
  let P : Set (Submodule ℝ (ι → ℝ)) := {U | w ∈ U ∧ ∀ u ∈ U, ∀ a ∈ L, f (u + evaluate_over_D a) = 0}
  have has_deriv_at_smul_single : Submodule.span ℝ {w} ∈ P := by
    refine ⟨Submodule.mem_span_singleton_self _, fun u hu a ha => ?_⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hu
    exact vanishing_on_line_from_dyadic hf (evaluate_over_D a) w (fun n => hz n a ha) c
  obtain ⟨U, u_maximal, hmax⟩ := set_has_maximal_iff_noetherian.2 inferInstance P ⟨_, has_deriv_at_smul_single⟩
  have grow_function : ∀ V ∈ P, U ≤ V → V ≤ U := fun V hV hUV => by
    by_contra hVU
    exact hmax V hV (lt_of_le_of_ne hUV fun e => hVU (e ▸ le_rfl))
  have left_kernel_of_one_minus_eps : ∀ x ∈ U, J *ᵥ x ∈ U := by
    intro x hx
    let V := U ⊔ U.map (Matrix.mulVecLin J)
    have hV : V ∈ P := by
      refine ⟨Submodule.mem_sup_left u_maximal.1, fun v boolean_component_weight a ha => ?_⟩
      obtain ⟨u, hu, y, hy, rfl⟩ := Submodule.mem_sup.1 boolean_component_weight
      obtain ⟨u', hu', rfl⟩ := Submodule.mem_map.1 hy
      have := vanishing_on_affine_line hf (u + evaluate_over_D a) u' fun t => by
        rw [← add_assoc]
        exact u_maximal.2 _ (U.add_mem (U.smul_mem t hu') hu) a ha
      rwa [Matrix.mulVecLin_apply, show u + J *ᵥ u' + evaluate_over_D a = J *ᵥ u' + (u + evaluate_over_D a) by abel]
    exact grow_function V hV le_sup_left
      (Submodule.mem_sup_right (Submodule.mem_map_of_mem (f := Matrix.mulVecLin J) hx))
  rcases bilinear_form_shift_operator.main_module_assembly ι U L N hN hL with log_height_rational_bound | ⟨v, hvU, boolean_component_weight⟩
  · refine ⟨U, ⟨log_height_rational_bound, left_kernel_of_one_minus_eps, u_maximal.1⟩, fun x hx => ?_⟩
    simpa [sumfun_zero_is_zero] using u_maximal.2 x hx 0 L.zero_mem
  · exfalso
    let S : Set (ι → ℝ) := {x | ∃ u ∈ U, ∃ a ∈ L, x = u + evaluate_over_D a}
    have hS : ∀ x ∈ closure S, f x = 0 := by
      have hsub : S ⊆ f ⁻¹' {0} := by
        rintro _ ⟨u, hu, a, ha, rfl⟩
        exact u_maximal.2 u hu a ha
      exact fun x hx => closure_minimal hsub (isClosed_singleton.preimage hf.cont) hx
    have bound_add_diophantine_approximation_bounds_7 : ∀ y ∈ S, ∀ x ∈ closure S, x + y ∈ closure S := by
      rintro _ ⟨u, hu, a, ha, rfl⟩ x hx
      refine map_mem_closure (f := fun x => x + (u + evaluate_over_D a)) (by fun_prop) hx ?_
      rintro _ ⟨u', hu', a', ha', rfl⟩
      refine ⟨u' + u, U.add_mem hu' hu, a' + a, L.add_mem ha' ha, ?_⟩
      simp only [sumfun_additive]
      abel
    let V := U ⊔ Submodule.span ℝ {v}
    have hV : V ∈ P := by
      refine ⟨Submodule.mem_sup_left u_maximal.1, fun x hx a ha => ?_⟩
      obtain ⟨u, hu, y, hy, rfl⟩ := Submodule.mem_sup.1 hx
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
      have := hS _ (bound_add_diophantine_approximation_bounds_7 _ ⟨u, hu, a, ha, rfl⟩ _ (boolean_component_weight c))
      rwa [show c • v + (u + evaluate_over_D a) = u + c • v + evaluate_over_D a by abel] at this
    exact hvU (grow_function V hV le_sup_left
      (Submodule.mem_sup_right (Submodule.mem_span_singleton_self v)))

private def coefficient_vanishing_submodule {ι : Type} (r : ℕ) (f : Fin r → (ι → ℝ) → ℂ) (L : AddSubgroup (ι → ℤ))
    (w : ι → ℝ) (n : ℕ) : Submodule ℂ (Fin r → ℂ) where
  carrier := {ξ | ∀ j : ℤ, |j| ≤ 2 ^ n → ∀ a ∈ L, ∑ i, ξ i * f i (((j : ℝ) / 2 ^ n) • w + evaluate_over_D a) = 0}
  add_mem' := by
    intro ξ ζ hξ hζ j hj a ha
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, hξ j hj a ha, hζ j hj a ha, add_zero]
  zero_mem' := by
    intro j _ a ha
    simp
  smul_mem' := by
    intro c ξ hξ j hj a ha
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hξ j hj a ha, mul_zero]

private lemma coefficient_submodule_decreasing {ι : Type} (r : ℕ) (f : Fin r → (ι → ℝ) → ℂ)
    (L : AddSubgroup (ι → ℤ)) (w : ι → ℝ) (n : ℕ) :
    coefficient_vanishing_submodule r f L w (n + 1) ≤ coefficient_vanishing_submodule r f L w n := by
  intro ξ hξ j hj a ha
  have hj2 : |2 * j| ≤ 2 ^ (n + 1) := by
    rw [abs_mul, pow_succ]
    have : |(2 : ℤ)| = 2 := by norm_num
    rw [this]
    linarith
  have h := hξ (2 * j) hj2 a ha
  have existence_special_eigenvector : ((2 * j : ℤ) : ℝ) / 2 ^ (n + 1) = (j : ℝ) / 2 ^ n := by
    push_cast
    rw [pow_succ]
    field_simp
  rw [existence_special_eigenvector] at h
  exact h

theorem main_result_ref : theta_series_lie_algebra.height_bounds_and_theta_series_approximation.least_value_vanishing := by
  intro ι _ _ E J r f L N w W hN hL hf hW hξ
  set V := coefficient_vanishing_submodule r f L w
  have hanti : Antitone V := antitone_nat_of_succ_le (coefficient_submodule_decreasing r f L w)
  have kernel_nonzero : ∀ n, V n ≠ ⊥ := by
    intro n h
    obtain ⟨ξ, xi_ne_zero, h_xi_pow_eq_one⟩ := hξ n
    have hmem : ξ ∈ V n := h_xi_pow_eq_one
    rw [h, Submodule.mem_bot] at hmem
    exact xi_ne_zero hmem
  obtain ⟨n₀, hn₀⟩ : ∃ n₀, ∀ n, Module.finrank ℂ (V n₀) ≤ Module.finrank ℂ (V n) := by
    obtain ⟨n₀, h⟩ := Nat.sInf_mem (Set.range_nonempty fun n => Module.finrank ℂ (V n))
    refine ⟨n₀, fun n => ?_⟩
    have h' : Module.finrank ℂ (V n₀) = _ := h
    rw [h']
    exact Nat.sInf_le ⟨n, rfl⟩
  have cubic_diophantine_bound_for_helper_fn : ∀ n, V n₀ ≤ V n := by
    intro n
    have hmax : V (max n n₀) = V n₀ :=
      Submodule.eq_of_le_of_finrank_le (hanti (le_max_right n n₀)) (hn₀ _)
    exact hmax ▸ hanti (le_max_left n n₀)
  obtain ⟨ξ, h_kernel_nonzero_2, xi_ne_zero⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (kernel_nonzero n₀)
  have hF : smooth_decay_condition E J fun p => ∑ i, ξ i * f i p := (bilinear_form_shift_operator.index_type_main_holds ι E J).2.2 r ξ f hf
  have hz : ∀ n : ℕ, ∀ a ∈ L, (fun p => ∑ i, ξ i * f i p) ((1 / 2 ^ n : ℝ) • w + evaluate_over_D a) = 0 := by
    intro n a ha
    have h1 : |(1 : ℤ)| ≤ 2 ^ n := by
      rw [abs_one]; exact one_le_pow₀ (by norm_num)
    have := cubic_diophantine_bound_for_helper_fn n h_kernel_nonzero_2 1 h1 a ha
    simpa using this
  obtain ⟨W', hW', house_zero_eq_zero_house_function_and_theta_polynomials⟩ := vanishing_on_submodule_from_lattice L N w hN hL hF hz
  exact ⟨ξ, xi_ne_zero, fun x hx => house_zero_eq_zero_house_function_and_theta_polynomials x (hW.2 hW' hx)⟩

end theta_series_lie_algebra.m_def_7
