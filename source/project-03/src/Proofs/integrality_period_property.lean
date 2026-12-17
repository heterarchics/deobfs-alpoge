module
public import Proofs.kahler_wedge_period_integral

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open MvPolynomial

private lemma ring_hom_commutes_with_aeval_gaussian_theta_transformations {A B σ : Type*} [CommRing A] [CommRing B] (φ : A →+* B) (f : σ → A)
    (p : MvPolynomial σ ℤ) : φ (aeval f p) = aeval (φ ∘ f) p := by
  simp only [aeval_def, hom_eval₂]
  congr 1
  exact Subsingleton.elim _ _

private lemma weighted_homogeneous_scaling_gaussian_theta_transformations_3 {A σ : Type*} [CommRing A] (w : σ → ℕ) (f : σ → A) (t : A)
    {m : ℕ} (p : MvPolynomial σ ℤ) (hp : p.IsWeightedHomogeneous w m) :
    aeval (fun v => t ^ w v * f v) p = t ^ m * aeval f p := by
  classical
  conv_lhs => rw [p.as_sum]
  conv_rhs => rw [p.as_sum]
  simp only [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hw : Finsupp.weight w d = m := hp (mem_support_iff.mp hd)
  simp only [aeval_monomial, Finsupp.prod, mul_pow, Finset.prod_mul_distrib, ← pow_mul,
    Finset.prod_pow_eq_pow_sum]
  rw [← hw, Finsupp.weight_apply, Finsupp.sum]
  simp only [smul_eq_mul, mul_comm (w _)]
  ring

private lemma weighted_homogeneous_polynomial_identity {A ι κ : Type*} [CommRing A] {n G : ℕ}
    (d : Fin n → MvPolynomial (ι ⊕ κ) ℤ)
    (hd : ∀ j, (d j).IsWeightedHomogeneous (Sum.elim (fun _ => 0) (fun _ => 1)) ((j + 1) * G))
    (u : ι → A) (v : κ → A) (t V : A) :
    (V * t ^ G) ^ n + ∑ j : Fin n, aeval (Sum.elim u fun c => v c * t) (d j) *
        (V * t ^ G) ^ (n - 1 - (j : ℕ)) =
      t ^ (G * n) * (V ^ n + ∑ j : Fin n, aeval (Sum.elim u v) (d j) * V ^ (n - 1 - (j : ℕ))) := by
  have hsub : (Sum.elim u fun c => v c * t) = fun s =>
      t ^ (Sum.elim (fun _ => 0) (fun _ => 1) s : ℕ) * Sum.elim u v s := by
    funext s
    cases s <;> simp [mul_comm]
  rw [hsub, mul_add, Finset.mul_sum]
  congr 1
  · rw [mul_pow, ← pow_mul, mul_comm]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [weighted_homogeneous_scaling_gaussian_theta_transformations_3 _ _ _ _ (hd j), mul_pow, ← pow_mul]
    have hj : (j + 1 : ℕ) + (n - 1 - j) = n := by omega
    have : G * n = (j + 1) * G + G * (n - 1 - j) := by
      conv_lhs => rw [← hj]
      ring
    rw [this, pow_add]
    ring

private lemma integral_from_polynomial_relation_gaussian_theta_transformations_2 {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    {n : ℕ} (c : Fin n → R) (w : A)
    (h : w ^ n + ∑ j : Fin n, algebraMap R A (c j) * w ^ (n - 1 - (j : ℕ)) = 0) :
    IsIntegral R w := by
  classical
  refine ⟨Polynomial.X ^ n + ∑ j : Fin n, Polynomial.C (c j) * Polynomial.X ^ (n - 1 - (j : ℕ)),
    ?_, ?_⟩
  · apply Polynomial.monic_X_pow_add
    refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
    rcases n with _ | n
    · simp
    · refine (Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun j _ => ?_
      refine lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le _ _) ?_
      exact_mod_cast (by omega : n + 1 - 1 - (j : ℕ) < n + 1)
  · simpa [Polynomial.eval₂_finsetSum] using h

theorem integrality_main_period_property : main_period_property_implication := by
  intro hq exp_nilpotent_intertiner has_deriv_at_smul_single hbase hinj h_aeval_zero_4 hrw hχ g M hM N₁ h4 hU τ hτ L _ _ i y κ hκ _ F _ _ ρ hρ m₀
    h_diff_determinant L' _ _ _ K' _ _ _ _ _ _ b a β hyb hx0 group_convolution_form hdu
  classical
  have hθ : ∀ c, theta_series_zero_linear_term M τ c = κ * i (y c) := fun c => by
    simpa using congrFun hκ c
  have h_nonneg_expression : κ ≠ 0 := by
    rintro rfl
    obtain ⟨T, hT, kernel_nonzero⟩ := hχ g M hM h4 τ hτ
    obtain ⟨c, h_case, -⟩ := hT.2.surjOn (show ((fun _ => 0, fun _ => 0) : (Fin g → ℕ) × (Fin g → ℕ)) ∈
      {e : (Fin g → ℕ) × (Fin g → ℕ) | ∀ j, e.1 j < 2 ∧ e.2 j < 2} by simp)
    apply kernel_nonzero
    simp only [product_of_variables_gaussian_theta_transformations, map_prod, eval_X, eval_tau_at_c]
    exact Finset.prod_eq_zero (Finset.mem_coe.mp h_case) (by simp [hθ])
  have corollary_Q : theta_series_zero_linear_term M τ b ≠ 0 := by
    rw [hθ]
    exact mul_ne_zero h_nonneg_expression ((map_ne_zero i).mpr hyb)
  have key : ∀ e : Fin (g + 1) → derivation_rank_kernel_structure g M, ∃ V : intermediate_field_from_ratio hM ρ,
      kaehler_differential_wedge_sum L (fun j => normalized_evaluation hM ρ (e j)) =
        (V * algebraMap L (intermediate_field_from_ratio hM ρ) (y b ^ 2)) • m₀.canonical_kahler_generator L _ ∧
      ∃ (n : ℕ) (d : Fin n → MvPolynomial (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) ℤ),
        (∀ j, (d j).IsWeightedHomogeneous (Sum.elim (fun _ => 0) (fun _ => 1))
          ((j + 1) * (g + 1))) ∧
        ((N₁ : intermediate_field_from_ratio hM ρ) * V) ^ n + ∑ j : Fin n,
          aeval (Sum.elim (fun c => algebraMap L (intermediate_field_from_ratio hM ρ) (y c / y b))
            (normalized_evaluation hM ρ)) (d j) * ((N₁ : intermediate_field_from_ratio hM ρ) * V) ^ (n - 1 - (j : ℕ))
          = 0 := by
    intro e
    obtain ⟨c, hc⟩ := has_deriv_at_smul_single g L (intermediate_field_from_ratio hM ρ) m₀
      (kaehler_differential_wedge_sum L fun j => normalized_evaluation hM ρ (e j))
    have hA : algebraMap L (intermediate_field_from_ratio hM ρ) (y b ^ 2) ≠ 0 :=
      (map_ne_zero _).mpr (pow_ne_zero 2 hyb)
    obtain ⟨V, c_in_span⟩ : ∃ V, V * algebraMap L (intermediate_field_from_ratio hM ρ) (y b ^ 2) = c :=
      ⟨c / algebraMap L (intermediate_field_from_ratio hM ρ) (y b ^ 2), div_mul_cancel₀ c hA⟩
    refine ⟨V, by rw [c_in_span]; exact hc, ?_⟩
    obtain ⟨n, d, hd, fiber_product_construction⟩ := hU (fun s => Option.elim s (e 0) fun j => e j.succ) b
    refine ⟨n, d, hd, ?_⟩
    have finrank_eq_3 := hrw g M hM τ hτ L i y κ hκ h_nonneg_expression F ρ hρ m₀ h_diff_determinant b e V hyb
      (by rw [smul_smul, c_in_span]; exact hc)
    let subst : derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M →
        MvPolynomial (Option (derivation_rank_kernel_structure g M)) L :=
      Sum.elim (fun c => MvPolynomial.C (y c / y b)) (fun c => X (some c))
    let P : MvPolynomial (Option (derivation_rank_kernel_structure g M)) L :=
      ((N₁ : MvPolynomial (Option (derivation_rank_kernel_structure g M)) L) * X none) ^ n + ∑ j : Fin n,
        aeval subst (d j) * ((N₁ : MvPolynomial (Option (derivation_rank_kernel_structure g M)) L) * X none) ^
          (n - 1 - (j : ℕ))
    let k : Option (derivation_rank_kernel_structure g M) → intermediate_field_from_ratio hM ρ :=
      fun o => Option.elim o V (normalized_evaluation hM ρ)
    have h_aeval_comp : (⇑(aeval k : MvPolynomial _ L →ₐ[L] intermediate_field_from_ratio hM ρ).toRingHom ∘ subst) =
        Sum.elim (fun c => algebraMap L (intermediate_field_from_ratio hM ρ) (y c / y b))
          (normalized_evaluation hM ρ) := by
      funext s
      cases s <;> simp [subst, k]
    have build_W_prime_M_F_from_E : aeval k P = ((N₁ : intermediate_field_from_ratio hM ρ) * V) ^ n + ∑ j : Fin n,
          aeval (Sum.elim (fun c => algebraMap L (intermediate_field_from_ratio hM ρ) (y c / y b))
            (normalized_evaluation hM ρ)) (d j) *
            ((N₁ : intermediate_field_from_ratio hM ρ) * V) ^ (n - 1 - (j : ℕ)) := by
      simp only [P, map_add, map_pow, map_mul, map_natCast, map_sum, aeval_X]
      refine congrArg₂ _ rfl (Finset.sum_congr rfl fun j _ => ?_)
      rw [← h_aeval_comp, ← ring_hom_commutes_with_aeval_gaussian_theta_transformations]
      rfl
    rw [← build_W_prime_M_F_from_E]
    apply hinj g M hM L i τ F ρ hτ hρ
    obtain ⟨hr, homogeneous_form_eval_diophantine_approximation_main_2⟩ := h_aeval_zero_4 g M hM L i τ F ρ hτ hρ
    filter_upwards [homogeneous_form_eval_diophantine_approximation_main_2 _ P k, MeasureTheory.ae_all_iff.2 hr, finrank_eq_3] with z hz h_log_deriv_eq h_norm_bound
    rw [hz]
    set t := (theta_series_with_shift_gaussian_theta_transformations_3 M τ z (zero_cocycle hM))⁻¹
    set fiber_snd_image := fun o => twisted_rational_eval i τ (Equiv.refl _) (fun _ => 1) ρ
      ((k o : intermediate_field_from_ratio hM ρ) : F) z
    have hs : (⇑(eval₂Hom i fiber_snd_image) ∘ subst) = Sum.elim
        (fun c => theta_series_zero_linear_term M τ c / theta_series_zero_linear_term M τ b)
        (fun c => theta_series_with_shift_gaussian_theta_transformations_3 M τ z c * t) := by
      funext s
      cases s with
      | inl c => simp [subst, hθ, map_div₀, mul_div_mul_left _ _ h_nonneg_expression]
      | inr c => simp [subst, fiber_snd_image, k, h_log_deriv_eq c, div_eq_mul_inv, t]
    have v_none_eq_x : fiber_snd_image none =
        normalized_period_integral M τ z (fun s => Option.elim s (e 0) fun j => e j.succ) b *
          t ^ (g + 1) := by
      simp [fiber_snd_image, k, h_norm_bound, div_eq_mul_inv, inv_pow, t]
    show eval₂Hom i fiber_snd_image P = 0
    have log_height_bound_2 : ∀ j, eval₂Hom i fiber_snd_image (aeval subst (d j)) = aeval (Sum.elim
        (fun c => theta_series_zero_linear_term M τ c / theta_series_zero_linear_term M τ b)
        (fun c => theta_series_with_shift_gaussian_theta_transformations_3 M τ z c * t)) (d j) := fun j => by
      rw [← hs]
      exact ring_hom_commutes_with_aeval_gaussian_theta_transformations _ _ _
    simp only [P, map_add, map_pow, map_mul, map_natCast, map_sum, eval₂Hom_X', log_height_bound_2, v_none_eq_x]
    rw [show ∀ w : ℂ, (N₁ : ℂ) * (w * t ^ (g + 1)) = N₁ * w * t ^ (g + 1) from fun w => by ring,
      weighted_homogeneous_polynomial_identity d hd (fun c => theta_series_zero_linear_term M τ c / theta_series_zero_linear_term M τ b)
        (fun c => theta_series_with_shift_gaussian_theta_transformations_3 M τ z c) t, fiber_product_construction τ hτ corollary_Q z, mul_zero]

  choose V hVW prime_spec using key
  set x0 : K' := sum_over_coefficient_times_generator hM ρ (a 0)
  have hW : kaehler_differential_wedge_sum L' (fun j => (sum_over_coefficient_times_generator hM ρ (a j) : K')) =
      ∑ e : Fin (g + 1) → derivation_rank_kernel_structure g M, (∏ j, algebraMap L' K' (a j (e j))) •
        ((algebraMap (intermediate_field_from_ratio hM ρ) K' (V e) * algebraMap L K' (y b ^ 2)) •
          m₀.canonical_kahler_generator L' K') := by
    rw [show (fun j => (sum_over_coefficient_times_generator hM ρ (a j) : K')) = fun j => ∑ c, algebraMap L' K' (a j c) *
        algebraMap (intermediate_field_from_ratio hM ρ) K' (normalized_evaluation hM ρ c) from rfl, exp_nilpotent_intertiner]
    refine Finset.sum_congr rfl fun e _ => ?_
    have hb := hbase g L (intermediate_field_from_ratio hM ρ) m₀ L' K' (fun j => normalized_evaluation hM ρ (e j)) _
      (hVW e)
    rw [map_mul, ← IsScalarTower.algebraMap_apply] at hb
    exact congrArg _ hb
  have h_scalar_mul : x0 ^ (g + 1) • exteriorPower.ιMulti K' g (fun j : Fin g =>
      KaehlerDifferential.D L' K' ((sum_over_coefficient_times_generator hM ρ (a j.succ) : K') / x0)) =
      kaehler_differential_wedge_sum L' (fun j => (sum_over_coefficient_times_generator hM ρ (a j) : K')) :=
    hq g L' K' (fun j => (sum_over_coefficient_times_generator hM ρ (a j) : K')) hx0
  have kernel_nonzero : algebraMap L K' (y b ^ 2) • m₀.canonical_kahler_generator L' K' ≠ 0 :=
    smul_ne_zero ((map_ne_zero _).2 (pow_ne_zero 2 hyb)) group_convolution_form
  have hβ : x0 ^ (g + 1) * β = ∑ e : Fin (g + 1) → derivation_rank_kernel_structure g M,
      (∏ j, algebraMap L' K' (a j (e j))) * algebraMap (intermediate_field_from_ratio hM ρ) K' (V e) := by
    apply smul_left_injective K' kernel_nonzero
    simp only
    rw [← smul_smul, ← hdu, h_scalar_mul, hW, Finset.sum_smul]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [mul_smul]
  have hY : ∀ c, algebraMap L K' (y c / y b) ∈ Algebra.adjoin ℤ
      (Set.range (fun e : integralClosure ℤ L' => algebraMap L' K' e) ∪
        Set.range (fun wronskian_det_derivation_valuation_bounds_6 : Fin (g + 1) × derivation_rank_kernel_structure g M => algebraMap L' K' (a wronskian_det_derivation_valuation_bounds_6.1 wronskian_det_derivation_valuation_bounds_6.2)) ∪
        Set.range (fun c => algebraMap L K' (y c / y b)) ∪
        Set.range (fun c => algebraMap (intermediate_field_from_ratio hM ρ) K' (normalized_evaluation hM ρ c) / x0)) :=
    fun c => Algebra.subset_adjoin (Or.inl (Or.inr ⟨c, rfl⟩))
  have hR : ∀ c, algebraMap (intermediate_field_from_ratio hM ρ) K' (normalized_evaluation hM ρ c) / x0 ∈ Algebra.adjoin ℤ
      (Set.range (fun e : integralClosure ℤ L' => algebraMap L' K' e) ∪
        Set.range (fun wronskian_det_derivation_valuation_bounds_6 : Fin (g + 1) × derivation_rank_kernel_structure g M => algebraMap L' K' (a wronskian_det_derivation_valuation_bounds_6.1 wronskian_det_derivation_valuation_bounds_6.2)) ∪
        Set.range (fun c => algebraMap L K' (y c / y b)) ∪
        Set.range (fun c => algebraMap (intermediate_field_from_ratio hM ρ) K' (normalized_evaluation hM ρ c) / x0)) :=
    fun c => Algebra.subset_adjoin (Or.inr ⟨c, rfl⟩)
  have hA : ∀ j c, algebraMap L' K' (a j c) ∈ Algebra.adjoin ℤ
      (Set.range (fun e : integralClosure ℤ L' => algebraMap L' K' e) ∪
        Set.range (fun wronskian_det_derivation_valuation_bounds_6 : Fin (g + 1) × derivation_rank_kernel_structure g M => algebraMap L' K' (a wronskian_det_derivation_valuation_bounds_6.1 wronskian_det_derivation_valuation_bounds_6.2)) ∪
        Set.range (fun c => algebraMap L K' (y c / y b)) ∪
        Set.range (fun c => algebraMap (intermediate_field_from_ratio hM ρ) K' (normalized_evaluation hM ρ c) / x0)) :=
    fun j c => Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨(j, c), rfl⟩)))
  have hint : ∀ e, IsIntegral (Algebra.adjoin ℤ
      (Set.range (fun e : integralClosure ℤ L' => algebraMap L' K' e) ∪
        Set.range (fun wronskian_det_derivation_valuation_bounds_6 : Fin (g + 1) × derivation_rank_kernel_structure g M => algebraMap L' K' (a wronskian_det_derivation_valuation_bounds_6.1 wronskian_det_derivation_valuation_bounds_6.2)) ∪
        Set.range (fun c => algebraMap L K' (y c / y b)) ∪
        Set.range (fun c => algebraMap (intermediate_field_from_ratio hM ρ) K' (normalized_evaluation hM ρ c) / x0)))
      ((N₁ : K') * algebraMap (intermediate_field_from_ratio hM ρ) K' (V e) * x0⁻¹ ^ (g + 1)) := by
    intro e
    obtain ⟨n, d, hd, hE⟩ := prime_spec e
    refine integral_from_polynomial_relation_gaussian_theta_transformations_2
      (fun j => aeval (Sum.elim (fun c => ⟨_, hY c⟩) (fun c => ⟨_, hR c⟩)) (d j)) _ ?_
    have h_alg_map : ∀ j, algebraMap (Algebra.adjoin ℤ
        (Set.range (fun e : integralClosure ℤ L' => algebraMap L' K' e) ∪
          Set.range (fun wronskian_det_derivation_valuation_bounds_6 : Fin (g + 1) × derivation_rank_kernel_structure g M => algebraMap L' K' (a wronskian_det_derivation_valuation_bounds_6.1 wronskian_det_derivation_valuation_bounds_6.2)) ∪
          Set.range (fun c => algebraMap L K' (y c / y b)) ∪
          Set.range (fun c => algebraMap (intermediate_field_from_ratio hM ρ) K' (normalized_evaluation hM ρ c) / x0)))
        K' (aeval (Sum.elim (fun c => ⟨_, hY c⟩) (fun c => ⟨_, hR c⟩)) (d j)) =
        aeval (Sum.elim (fun c => algebraMap L K' (y c / y b))
          (fun c => algebraMap (intermediate_field_from_ratio hM ρ) K' (normalized_evaluation hM ρ c) * x0⁻¹)) (d j) := by
      intro j
      rw [← RingHom.coe_coe (algebraMap _ K'), ring_hom_commutes_with_aeval_gaussian_theta_transformations]
      refine congrArg (fun f => aeval f (d j)) (funext fun s => ?_)
      cases s <;> simp [div_eq_mul_inv]
    simp only [h_alg_map]
    rw [weighted_homogeneous_polynomial_identity d hd (fun c => algebraMap L K' (y c / y b))
      (fun c => algebraMap (intermediate_field_from_ratio hM ρ) K' (normalized_evaluation hM ρ c)) x0⁻¹]
    have h_k_exists_2 : ((N₁ : K') * algebraMap (intermediate_field_from_ratio hM ρ) K' (V e)) ^ n + ∑ j : Fin n,
        aeval (Sum.elim (fun c => algebraMap L K' (y c / y b))
          (fun c => algebraMap (intermediate_field_from_ratio hM ρ) K' (normalized_evaluation hM ρ c))) (d j) *
        ((N₁ : K') * algebraMap (intermediate_field_from_ratio hM ρ) K' (V e)) ^ (n - 1 - (j : ℕ)) = 0 := by
      have h := congrArg (algebraMap (intermediate_field_from_ratio hM ρ) K') hE
      rw [map_zero] at h
      rw [← h]
      simp only [map_add, map_pow, map_mul, map_natCast, map_sum]
      refine congrArg₂ _ rfl (Finset.sum_congr rfl fun j _ => ?_)
      refine congrArg₂ _ ?_ rfl
      rw [ring_hom_commutes_with_aeval_gaussian_theta_transformations]
      refine congrArg (fun f => aeval f (d j)) (funext fun s => ?_)
      cases s <;> simp [← IsScalarTower.algebraMap_apply]
    rw [h_k_exists_2, mul_zero]
  have h_norm_not_dvd : (N₁ : K') * β = ∑ e : Fin (g + 1) → derivation_rank_kernel_structure g M,
      (∏ j, algebraMap L' K' (a j (e j))) *
        ((N₁ : K') * algebraMap (intermediate_field_from_ratio hM ρ) K' (V e) * x0⁻¹ ^ (g + 1)) := by
    have hx : x0 ^ (g + 1) ≠ 0 := pow_ne_zero _ hx0
    have hβ' : β = (∑ e : Fin (g + 1) → derivation_rank_kernel_structure g M,
        (∏ j, algebraMap L' K' (a j (e j))) * algebraMap (intermediate_field_from_ratio hM ρ) K' (V e)) *
          x0⁻¹ ^ (g + 1) := by
      rw [← hβ, inv_pow]
      field_simp
    rw [hβ', Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ => by ring
  rw [h_norm_not_dvd]
  refine IsIntegral.sum _ fun e _ => IsIntegral.mul (IsIntegral.prod _ fun j _ => ?_) (hint e)
  exact isIntegral_algebraMap (x := (⟨_, hA j (e j)⟩ : Algebra.adjoin ℤ _))

end bounded_height_framework.gaussian_theta_transformations
