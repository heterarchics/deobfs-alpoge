import Proofs.multiplicity_chart_invariance

noncomputable section

open MeasureTheory Set Filter Topology

namespace bounded_height_framework.height_bound_conjectures_2.valuation_dimension_and_covering_bounds
open main_multivariable_approximation (lifting_data_valuation_ring_axioms squared_norm_sum_main_multivariable_approximation)

private lemma cone_squared_norm_nonnegativity {ι : Type} [Fintype ι] (v : ι → ℂ) : 0 ≤ squared_norm_sum_main_multivariable_approximation v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma asymptotic_bound_implies_inequality {n : ℕ} {c D : ℝ} (hD : 0 ≤ D)
    (h : ∃ᶠ k : ℕ in atTop,
      c * (k : ℝ) ^ (n + 1) ≤ (n + 1).factorial * (D * ((k + (n + 1)).choose (n + 1) : ℕ))) :
    c ≤ D := by
  by_contra hc
  push Not at hc
  have hlim : Tendsto (fun k : ℕ => D * (1 + (n + 1 : ℝ) / k) ^ (n + 1)) atTop (𝓝 (D * (1 + 0) ^ (n + 1))) :=
    tendsto_const_nhds.mul ((tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat _)).pow _)
  rw [add_zero, one_pow, mul_one] at hlim
  obtain ⟨k, hk, transfer_prop_a, from_membership⟩ :=
    (h.and_eventually ((hlim.eventually (gt_mem_nhds hc)).and (eventually_ge_atTop 1))).exists
  have h_k_pos : (0 : ℝ) < k := by exact_mod_cast from_membership
  have h_sum_choose : ((n + 1).factorial : ℝ) * ((k + (n + 1)).choose (n + 1) : ℕ) ≤ ((k : ℝ) + (n + 1)) ^ (n + 1) := by
    have := Nat.descFactorial_le_pow (k + (n + 1)) (n + 1)
    rw [Nat.descFactorial_eq_factorial_mul_choose] at this
    exact_mod_cast this
  have h1 : D * (1 + (n + 1 : ℝ) / k) ^ (n + 1) * (k : ℝ) ^ (n + 1) = D * ((k : ℝ) + (n + 1)) ^ (n + 1) := by
    rw [mul_assoc, ← mul_pow]
    congr 2
    field_simp
  have h2 : c * (k : ℝ) ^ (n + 1) ≤ D * ((k : ℝ) + (n + 1)) ^ (n + 1) :=
    calc c * (k : ℝ) ^ (n + 1) ≤ _ := hk
      _ = D * (((n + 1).factorial : ℝ) * ((k + (n + 1)).choose (n + 1) : ℕ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h_sum_choose hD
  have h3 : D * (1 + (n + 1 : ℝ) / k) ^ (n + 1) * (k : ℝ) ^ (n + 1) < c * (k : ℝ) ^ (n + 1) :=
    mul_lt_mul_of_pos_right transfer_prop_a (pow_pos h_k_pos _)
  linarith

private lemma zero_set_dim_zero {X : Type} {A : Set (X → ℂ)} (h : ∀ f ∈ A, f = 0) : dim A = 0 := by
  unfold dim
  rw [Submodule.span_eq_bot.2 h]
  exact finrank_bot ℂ _

private lemma injective_linear_map_dim_bound {X : Type} {A B : Set (X → ℂ)} (T : (X → ℂ) →ₗ[ℂ] (X → ℂ))
    (hB : Module.Finite ℂ (Submodule.span ℂ B)) (hAB : ∀ f ∈ A, T f ∈ B)
    (hinj : ∀ f ∈ Submodule.span ℂ A, T f = 0 → f = 0) : dim A ≤ dim B := by
  have is_unit_preserved_under_ring_map : Submodule.map T (Submodule.span ℂ A) ≤ Submodule.span ℂ B := by
    rw [Submodule.map_span]
    exact Submodule.span_mono (by rintro _ ⟨f, hf, rfl⟩; exact hAB f hf)
  let S : Submodule.span ℂ A →ₗ[ℂ] Submodule.span ℂ B :=
    (T.domRestrict (Submodule.span ℂ A)).codRestrict (Submodule.span ℂ B) fun f => is_unit_preserved_under_ring_map ⟨f, f.2, rfl⟩
  have hS : Function.Injective S := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    have : T f = 0 := by simpa [S] using congrArg Subtype.val hf
    exact Subtype.ext (hinj f f.2 this)
  exact LinearMap.finrank_le_finrank_of_injective hS

private lemma power_of_bounded_function_is_bounded (hL : entropy_admissibility) {n : ℕ} {X : Type} [TopologicalSpace X] {U : structure_with_polynomial_data X n} (hU : U.valid_branch_chart)
    {h : X → ℂ} (hh : U.polynomial_growth_holomorphic h) (k : ℕ) : U.polynomial_growth_holomorphic (h ^ k) := by
  obtain ⟨coefficients_realizable_as_mvpolynomials, mv_poly_bounded, -⟩ := hL.weakly_differentiable_of_norm_bounded n X U hU
  induction k with
  | zero =>
    have := coefficients_realizable_as_mvpolynomials 1
    simp only [map_one] at this
    rw [pow_zero]
    exact this
  | succ k ih =>
    rw [pow_succ]
    exact (mv_poly_bounded _ _ ih hh).2

private lemma vanishing_on_cover_implies_zero (hL : entropy_admissibility) {n : ℕ} {X : Type} [TopologicalSpace X] {U V : structure_with_polynomial_data X n}
    {J : X → ℂ} (hU : U.connected_branch_chart) (hUV : U.graded_automorphism V J) {f : X → ℂ} (hf : U.monodromy_around_circle f)
    (hoff : ∀ x ∉ U.Ω, f x = 0) (house_zero_eq_zero_house_function_and_theta_polynomials : ∀ x ∈ V.Ω, f x = 0) : f = 0 := by
  obtain ⟨-, ⟨x₀, hx₀⟩, ⟨g, hg, h_extra_bound_11, -⟩, -⟩ := hUV
  obtain ⟨-, -, -, -, -, hcont, fiber_product_construction, -⟩ := hL.lintegral_tsum_ite_eq_change_of_vars n X U hU.1
  funext x
  by_cases hx : x ∈ U.Ω
  swap
  · exact hoff x hx
  by_contra hfx
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat := (fiber_product_construction hU.2.isPreconnected f hf ⟨x, hx, hfx⟩).1
  rw [h_extra_bound_11] at hx₀
  obtain ⟨hx0_in_u, g_nonzero_at_x⟩ := hx₀
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ᶠ y in 𝓝[U.Ω] x₀, g y ≠ 0 := (hcont g hg.1 x₀ hx0_in_u).eventually_ne g_nonzero_at_x
  have hmem : x₀ ∈ closure {y ∈ U.Ω | f y ≠ 0} := nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat hx0_in_u
  rw [mem_closure_iff_nhdsWithin_neBot] at hmem
  have hle : 𝓝[{y ∈ U.Ω | f y ≠ 0}] x₀ ≤ 𝓝[U.Ω] x₀ := nhdsWithin_mono _ fun y hy => hy.1
  obtain ⟨y, hgy, hy⟩ := ((homogeneous_form_eval_diophantine_approximation_main_2.filter_mono hle).and self_mem_nhdsWithin).exists
  exact hy.2 (house_zero_eq_zero_house_function_and_theta_polynomials y (by rw [h_extra_bound_11]; exact ⟨hy.1, hgy⟩))

private lemma power_bound_composition_valuation_dimension_and_covering_bounds {s d a w u e C₁ C₂ : ℝ} {E k : ℕ} (hk : 0 < k) (hs : 0 ≤ s) (hd : 0 ≤ d) (hw : 0 ≤ w)
    (hu : 1 ≤ u) (h₁ : s ^ (2 / (k : ℝ)) * d ^ (2 * E) ≤ C₁ * w) (h₂ : w * u ≤ C₂ * (a ^ 2 * e)) :
    s ^ 2 * d ^ (2 * (E * k)) ≤ (max C₁ 0 * C₂) ^ k * (a ^ (2 * k) * e ^ k) := by
  have hw' : w ≤ C₂ * (a ^ 2 * e) := le_trans (le_mul_of_one_le_right hw hu) h₂
  have hb : s ^ (2 / (k : ℝ)) * d ^ (2 * E) ≤ max C₁ 0 * C₂ * (a ^ 2 * e) :=
    calc _ ≤ C₁ * w := h₁
      _ ≤ max C₁ 0 * w := mul_le_mul_of_nonneg_right (le_max_left _ _) hw
      _ ≤ max C₁ 0 * (C₂ * (a ^ 2 * e)) := mul_le_mul_of_nonneg_left hw' (le_max_right _ _)
      _ = _ := by ring
  have ha : 0 ≤ s ^ (2 / (k : ℝ)) * d ^ (2 * E) := by positivity
  have house_pow_le_pow_house := pow_le_pow_left₀ ha hb k
  have pfaffian_as_determinant_of_submatrix : (s ^ (2 / (k : ℝ))) ^ k = s ^ 2 := by
    rw [← Real.rpow_mul_natCast hs, div_mul_cancel₀ _ (by positivity : (k : ℝ) ≠ 0)]
    exact Real.rpow_two s
  calc s ^ 2 * d ^ (2 * (E * k)) = (s ^ (2 / (k : ℝ)) * d ^ (2 * E)) ^ k := by
        rw [mul_pow, pfaffian_as_determinant_of_submatrix, ← pow_mul, mul_assoc]
    _ ≤ _ := house_pow_le_pow_house
    _ = _ := by ring

private lemma dimension_bound_via_polynomial_growth (hL : entropy_admissibility) {n : ℕ} {X : Type} [TopologicalSpace X] {U V : structure_with_polynomial_data X n}
    {J : X → ℂ} (hU : U.connected_branch_chart) (hUV : U.graded_automorphism V J) {ψ : X → ℝ} (hψ : U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation ψ) (E k : ℕ)
    {h : X → ℂ} (hh : U.polynomial_growth_holomorphic h) (height_bound_with_discriminant_height_and_lattice_definitions : ∀ x ∈ V.Ω, h x ≠ 0)
    (hbound : ∀ σ ∈ U.bounded_function_subalgebra ψ, ∃ C : ℝ, ∀ x ∈ V.Ω, ‖σ x‖ ^ 2 * ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ (2 * (E * k)) ≤
      C * (‖h x‖ ^ (2 * k) * (1 + squared_norm_sum_main_multivariable_approximation (V.p x)) ^ k)) :
    dim (U.bounded_function_subalgebra ψ) ≤ dim (V.bounded_function_subalgebra ((k : ℝ) • V.α)) := by
  have hUs := hU.1
  obtain ⟨hVs, -, ⟨g, -, h_extra_bound_11, -⟩, infimum_related_value, -⟩ := id hUV
  have hVU : ∀ x ∈ V.Ω, x ∈ U.Ω := fun x hx => by rw [h_extra_bound_11] at hx; exact hx.1
  obtain ⟨coefficients_realizable_as_mvpolynomials, -⟩ := hL.weakly_differentiable_of_norm_bounded n X U hUs
  obtain ⟨-, h_weak_diff_3, weak_diff_bound_2, -, h_diff, -, h_weakly_diff_2, -⟩ := hL.weakly_differentiable_of_norm_bounded n X V hVs
  obtain ⟨-, h_finite_union_2⟩ := hL.chart_growth_finiteness n X U hUs
  obtain ⟨-, finite_dim⟩ := hL.chart_growth_finiteness n X V hVs
  obtain ⟨-, -, h_deformation, -⟩ := hL.mass n X U hUs
  set P : X → ℂ := fun x => MvPolynomial.eval (U.p x) (U.Δ ^ (E * k)) with hP
  have hm : V.polynomial_growth_holomorphic (P * (h ^ k)⁻¹) :=
    (h_weak_diff_3 _ _ (infimum_related_value _ (coefficients_realizable_as_mvpolynomials _))
      (h_diff _ (infimum_related_value _ (power_of_bounded_function_is_bounded hL hUs hh k)) fun x hx => pow_ne_zero _ (height_bound_with_discriminant_height_and_lattice_definitions x hx))).2
  have hm0 : ∀ x ∈ V.Ω, (P * (h ^ k)⁻¹) x ≠ 0 := by
    intro x hx
    simp only [hP, Pi.mul_apply, Pi.inv_apply, Pi.pow_apply, map_pow]
    exact mul_ne_zero (pow_ne_zero _ (hUs.2.1 x (hVU x hx))) (inv_ne_zero (pow_ne_zero _ (height_bound_with_discriminant_height_and_lattice_definitions x hx)))
  have left_kernel_prop : V.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation ((k : ℝ) • V.α) := Submodule.smul_mem _ _ (Submodule.subset_span h_weakly_diff_2)
  apply injective_linear_map_dim_bound (LinearMap.mulLeft ℂ (V.Ω.indicator (P * (h ^ k)⁻¹))) (finite_dim _ left_kernel_prop).2.1
  · intro σ hσ
    have h_trans_degree : U.polynomial_growth_holomorphic σ := (h_finite_union_2 ψ hψ).2.2.1 σ (Or.inr hσ)
    obtain ⟨C, hC⟩ := hbound σ hσ
    refine ⟨?_, ?_, C, ?_⟩
    · refine (weak_diff_bound_2 _ _ (h_weak_diff_3 _ _ hm (infimum_related_value _ h_trans_degree)).2 fun x hx => ?_).1
      simp [Set.indicator_of_mem hx]
    · intro x hx
      simp [Set.indicator_of_notMem hx]
    · intro x hx
      have hb := hC x hx
      have ha : 0 < ‖h x‖ ^ k := pow_pos (norm_pos_iff.2 (height_bound_with_discriminant_height_and_lattice_definitions x hx)) k
      have he : Real.exp (((k : ℝ) • V.α) x) = (1 + squared_norm_sum_main_multivariable_approximation (V.p x)) ^ k := by
        rw [Pi.smul_apply, smul_eq_mul, Real.exp_nat_mul, structure_with_polynomial_data.α, Real.exp_log (by
          have := cone_squared_norm_nonnegativity (V.p x); linarith)]
      rw [he, LinearMap.mulLeft_apply, Pi.mul_apply, Set.indicator_of_mem hx]
      simp only [hP, Pi.mul_apply, Pi.inv_apply, Pi.pow_apply, map_pow, norm_mul, norm_inv, norm_pow]
      rw [show (‖MvPolynomial.eval (U.p x) U.Δ‖ ^ (E * k) * (‖h x‖ ^ k)⁻¹ * ‖σ x‖) ^ 2 =
          ‖σ x‖ ^ 2 * ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ (2 * (E * k)) / (‖h x‖ ^ k) ^ 2 by
        field_simp; ring, div_le_iff₀ (by positivity)]
      calc _ ≤ _ := hb
        _ = _ := by ring
  · intro f hf h_support_finite_7
    have hfA : f ∈ U.bounded_function_subalgebra ψ := (h_deformation ψ).subset (SetLike.mem_coe.2 hf)
    obtain ⟨hfhol, h_holomorphic, -⟩ := hfA
    refine vanishing_on_cover_implies_zero hL hU hUV hfhol h_holomorphic fun x hx => ?_
    have := congrFun h_support_finite_7 x
    simp only [LinearMap.mulLeft_apply, Pi.mul_apply, Set.indicator_of_mem hx, Pi.zero_apply] at this
    exact (mul_eq_zero.1 this).resolve_left (hm0 x hx)

theorem box_twist_to_volume_approximation_by_scaling : prop_i_volume_approximation_by_scaling_implication := by
  intro hL _ h_extra_hypothesis_5 h_intro_arg _ h_extra_86 intro_hypothesis_4 n X _ U φ hU hφ hvol ε hε
  have hUs := hU.1
  obtain ⟨-, -, -, -, -, -, h_diff_witness, -⟩ := hL.weakly_differentiable_of_norm_bounded (n + 1) X U hUs
  have has_good_limit_14 : U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation U.α := Submodule.subset_span h_diff_witness
  have hα0 : ∀ x, 0 ≤ U.α x := fun x =>
    Real.log_nonneg (by have := cone_squared_norm_nonnegativity (U.p x); linarith)
  set φ' : X → ℝ := φ + (ε / 2) • U.α with hφ'
  have h_has_good_limit_2 : U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation φ' := Submodule.add_mem _ hφ (Submodule.smul_mem _ _ has_good_limit_14)
  obtain ⟨E, c, hdom⟩ := intro_hypothesis_4 (n + 1) X U φ' hUs h_has_good_limit_2
  have hε2 : 0 < ε / 2 := by positivity
  obtain ⟨l, hl⟩ := exists_nat_gt ((c + 1) / (ε / 2))
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : (c : ℝ) + 1 ≤ l * (ε / 2) := ((div_lt_iff₀ hε2).1 hl).le
  have h_lam_pos : (0 : ℝ) < l := lt_of_le_of_lt (by positivity) hl
  have h_last_bound : 0 < l := by exact_mod_cast h_lam_pos
  obtain ⟨r, W, hW, h_dom_result⟩ := hdom l
  have key : ∀ D : ℝ, 0 ≤ D → (∀ k : ℕ, 1 ≤ k → (dim (U.bounded_function_subalgebra ((k : ℝ) • (l : ℝ) • φ')) : ℝ) ≤
      D * ((k + (n + 1)).choose (n + 1) : ℕ)) → (l : ℝ) ^ (n + 1) * U.atom_2 φ ≤ D := by
    intro D hD hdim
    obtain ⟨-, hhom, -⟩ := h_intro_arg n X U φ hU hφ
    rw [← hhom l h_lam_pos]
    refine le_of_forall_lt_imp_le_of_dense fun c' hc' => ?_
    have delta_neighborhood := (h_extra_hypothesis_5 n X U ((l : ℝ) • φ) c' hUs (Submodule.smul_mem _ _ hφ)).2 hc' (l * (ε / 2))
      (by positivity)
    refine asymptotic_bound_implies_inequality (n := n) hD ((delta_neighborhood.and_eventually (eventually_ge_atTop 1)).mono ?_)
    rintro k ⟨hk, from_membership⟩
    have hw : (k : ℝ) • ((l : ℝ) • φ + ((l : ℝ) * (ε / 2)) • U.α) = (k : ℝ) • (l : ℝ) • φ' := by
      funext x
      simp only [hφ', Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      ring
    rw [hw] at hk
    calc _ ≤ _ := hk
      _ ≤ _ := mul_le_mul_of_nonneg_left (hdim k from_membership) (by positivity)
  by_cases h_w_nonneg : W = 0
  · exfalso
    have h0 := key 0 le_rfl fun k hk => ?_
    · have : 0 < (l : ℝ) ^ (n + 1) * U.atom_2 φ := by positivity
      linarith
    · rw [zero_mul, Nat.cast_nonpos]
      refine zero_set_dim_zero fun σ hσ => ?_
      have h_k_pos : (0 : ℝ) < k := by exact_mod_cast hk
      obtain ⟨C, hC⟩ := h_dom_result k h_k_pos σ hσ
      funext x
      by_cases hx : x ∈ U.Ω
      · have hb := hC x hx
        have hsq : max_abs_value W x = 0 := by simp [h_w_nonneg, max_abs_value, squared_norm_sum_main_multivariable_approximation]
        rw [hsq, mul_zero] at hb
        have hΔ : 0 < ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ (2 * E) := pow_pos (norm_pos_iff.2 (hUs.2.1 x hx)) _
        have h1 : ‖σ x‖ ^ (2 / (k : ℝ)) = 0 := by
          refine le_antisymm ?_ (Real.rpow_nonneg (norm_nonneg _) _)
          by_contra kernel_nonzero
          push Not at kernel_nonzero
          have := mul_pos kernel_nonzero hΔ
          linarith
        rw [Real.rpow_eq_zero (norm_nonneg _) (by positivity)] at h1
        simpa using h1
      · exact hσ.2.1 x hx
  have has_good_limit_7 : U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation ((l : ℝ) • φ' + (c : ℝ) • U.α) :=
    Submodule.add_mem _ (Submodule.smul_mem _ _ h_has_good_limit_2) (Submodule.smul_mem _ _ has_good_limit_14)
  obtain ⟨V, h, C₂, ⟨⟨J, hUV⟩, h', h_uv_cond, h_below_bound⟩, h_coverage, h_remainder_12⟩ :=
    h_extra_86 (n + 1) r X U ((l : ℝ) • φ' + (c : ℝ) • U.α) W hU has_good_limit_7 hW h_w_nonneg
  have hVU : ∀ x ∈ V.Ω, x ∈ U.Ω := by
    obtain ⟨-, -, ⟨g, -, h_extra_bound_11, -⟩, -⟩ := hUV
    intro x hx
    rw [h_extra_bound_11] at hx
    exact hx.1
  refine ⟨V, l, h_last_bound, ⟨⟨J, hUV⟩, h', ?_, h_below_bound⟩, ?_⟩
  · obtain ⟨non_splitting_chain, hoff, C, hC⟩ := h_uv_cond
    refine ⟨non_splitting_chain, hoff, max C 0, fun x hx => ?_⟩
    have hle : ((l : ℝ) • φ' + (c : ℝ) • U.α + U.α - V.α) x ≤ ((l : ℝ) • (φ + ε • U.α) - V.α) x := by
      have := mul_le_mul_of_nonneg_right nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat (hα0 x)
      simp only [hφ', Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith
    calc ‖h' x‖ ^ 2 ≤ C * Real.exp (((l : ℝ) • φ' + (c : ℝ) • U.α + U.α - V.α) x) := hC x hx
      _ ≤ max C 0 * Real.exp (((l : ℝ) • φ' + (c : ℝ) • U.α + U.α - V.α) x) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hle) (le_max_right _ _)
  · have hVs : V.valid_branch_chart := hUV.1
    have hdim : ∀ k : ℕ, 1 ≤ k → dim (U.bounded_function_subalgebra ((k : ℝ) • (l : ℝ) • φ')) ≤ dim (V.bounded_function_subalgebra ((k : ℝ) • V.α)) := by
      intro k hk
      have h_k_pos : (0 : ℝ) < k := by exact_mod_cast hk
      refine dimension_bound_via_polynomial_growth hL hU hUV (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ h_has_good_limit_2)) E k h_coverage
        (fun x hx => (h_remainder_12 x hx).1) fun σ hσ => ?_
      obtain ⟨C₁, hC₁⟩ := h_dom_result k h_k_pos σ hσ
      exact ⟨(max C₁ 0 * C₂) ^ k, fun x hx => power_bound_composition_valuation_dimension_and_covering_bounds hk (norm_nonneg _) (norm_nonneg _)
        (cone_squared_norm_nonnegativity _) (by have := cone_squared_norm_nonnegativity (U.p x); linarith) (hC₁ x (hVU x hx)) (h_remainder_12 x hx).2⟩
    have h_aux_7 := key V.degree_2 (Nat.cast_nonneg _) fun k hk => by
      have h1 := (hdim k hk).trans ((hL.chart_growth_finiteness (n + 1) X V hVs).1 k)
      exact_mod_cast h1
    exact_mod_cast h_aux_7

end bounded_height_framework.height_bound_conjectures_2.valuation_dimension_and_covering_bounds
