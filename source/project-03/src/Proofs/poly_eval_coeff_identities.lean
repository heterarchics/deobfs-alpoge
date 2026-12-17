module
public import Proofs.gaussian_theta_degree_bound
public import Proofs.witt_ghost_evaluation
public import Proofs.witt_vector_denominators
public import Proofs.witt_vector_root_factorization

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open MvPolynomial entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions height_bound_roth_theorem witt_ghost_evaluation

section Main

variable {𝒞 : Cone} {d₀ d' : ℕ} {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

private theorem eval_comp_eq_map_eval (x : tree_truncation_data p (height_bound_roth_theorem 𝒞 d₀ d') S) (ρ : WittVector p S)
    (q r : Polynomial (base_ring_multivariate_polynomial 𝒞 d₀ d')) :
    ghost_eval_ring_hom x ρ (q.comp r) = (q.map (eval_ring_hom_to_witt x)).eval (ghost_eval_ring_hom x ρ r) := by
  simp [ghost_eval_ring_hom, Polynomial.map_comp, Polynomial.eval_comp]

private theorem aeval_commutes_with_map_gaussian_theta_transformations (x : tree_truncation_data p (height_bound_roth_theorem 𝒞 d₀ d') S) (ρ : WittVector p S)
    (f : 𝒞.θ ⊕ 𝒞.η → Polynomial (base_ring_multivariate_polynomial 𝒞 d₀ d'))
    (G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) :
    ghost_eval_ring_hom x ρ (aeval f G) = aeval (fun v => ghost_eval_ring_hom x ρ (f v)) G := by
  induction G using MvPolynomial.induction_on with
  | C n => simp
  | add G H hG hH => simp [hG, hH]
  | mul_X G v hG => simp [hG]

private theorem aeval_specialization_eq (x : tree_truncation_data p (height_bound_roth_theorem 𝒞 d₀ d') S) (c : Bool)
    (ρ : WittVector p S) (G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) :
    ghost_eval_ring_hom x ρ (aeval (evaluation_pair c) G) = aeval (mapped_evaluation c x ρ) G :=
  aeval_commutes_with_map_gaussian_theta_transformations x ρ _ G

private theorem eval_coeff_zero_eq_map_coeff (q : Polynomial (WittVector p S)) (r : WittVector p S) :
    (q.eval r).coeff 0 = (q.map WittVector.constantCoeff).eval (r.coeff 0) := by
  rw [← WittVector.constantCoeff_apply, ← WittVector.constantCoeff_apply, Polynomial.eval_map,
    ← Polynomial.eval₂_id, Polynomial.hom_eval₂, RingHom.comp_id]

private theorem norm_coeff_zero_product_formula (x : tree_truncation_data p (height_bound_roth_theorem 𝒞 d₀ d') S) (c : Bool)
    (ρ : Fin d' → WittVector p S)
    (hρ : ∀ h : Polynomial (WittVector p S),
      discriminant_of_polynomial ((monic_polynomial_degree_dprime (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (eval_ring_hom_to_witt x)) d' h =
        ∏ σ, h.eval (ρ σ))
    (h : Polynomial (base_ring_multivariate_polynomial 𝒞 d₀ d')) :
    (eval_ring_hom_to_witt x (discriminant_of_polynomial (monic_polynomial_degree_dprime c) d' h)).coeff 0 = ∏ σ, (ghost_eval_ring_hom x (ρ σ) h).coeff 0 := by
  rw [resultant_commutes_with_ring_map_gaussian_theta_transformations _ (char_poly_monic_gaussian_theta_transformations c), hρ, ← WittVector.constantCoeff_apply, map_prod]
  rfl

private theorem unit_valued_vanishing_implies_zero (x : tree_truncation_data p (height_bound_roth_theorem 𝒞 d₀ d') S)
    (h₁ : IsUnit (x (den true)))
    (h₂ : IsUnit (x (den false))) (h₃ : IsUnit (x inject_unit)) (E : base_ring_multivariate_polynomial 𝒞 d₀ d')
    (hE : aeval x (lift_element_gaussian_theta_transformations E) = 0) : eval_ring_hom_to_witt x E = 0 := by
  obtain ⟨u, hu, he⟩ := unit_factor_of_aeval x h₁ h₂ h₃ E
  rw [he] at hE
  exact hu.mul_right_eq_zero.1 hE

private theorem unit_valued_nonzero_coeff_zero (x : tree_truncation_data p (height_bound_roth_theorem 𝒞 d₀ d') S)
    (h₁ : IsUnit (x (den true))) (h₂ : IsUnit (x (den false))) (h₃ : IsUnit (x inject_unit))
    (E : base_ring_multivariate_polynomial 𝒞 d₀ d') (hE : (aeval x (lift_element_gaussian_theta_transformations E)).coeff 0 ≠ 0) :
    (eval_ring_hom_to_witt x E).coeff 0 ≠ 0 := by
  obtain ⟨u, -, he⟩ := unit_factor_of_aeval x h₁ h₂ h₃ E
  rw [he, WittVector.mul_coeff_zero] at hE
  exact right_ne_zero_of_mul hE

private theorem ev_X_coeff_zero_pow_p [Algebra (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S] (x : tree_truncation_data p (height_bound_roth_theorem 𝒞 d₀ d') S)
    (l : height_bound_roth_theorem 𝒞 d₀ d') :
    ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fixed_degree_two 𝒞 d₀ d') x (map_stab p _ _ (X l)) = (x l).coeff 0 ^ p := by
  have hu : (teichm_ller_lift p (fixed_degree_two 𝒞 d₀ d') (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) l).coeff 0 =
      X ⟨(l, 0), by simp [fixed_degree_two]⟩ := by
    simp [teichm_ller_lift, fixed_degree_two]
  have hx : ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fixed_degree_two 𝒞 d₀ d') x (X ⟨(l, 0), by simp [fixed_degree_two]⟩) =
      (x l).coeff 0 :=
    MvPolynomial.aeval_X _ _
  rw [map_stab, MvPolynomial.aeval_X, hu, map_pow, hx]
  simp [fixed_degree_two]

private theorem map_den_element_eq_x (x : tree_truncation_data p (height_bound_roth_theorem 𝒞 d₀ d') S) (c : Bool) :
    eval_ring_hom_to_witt x (X (den c)) = x (den c) := by
  cases c <;> simp [eval_ring_hom_to_witt, normalized_coefficient_map, den, matches_bool_inl, is_fin_dprime_subcase]

private theorem nonvanishing_under_unit_coeff_zero {S : Type} [Field S] (x : tree_truncation_data p (height_bound_roth_theorem 𝒞 d₀ d') S)
    (a₀ : 𝒞.θ) (α : 𝒞.A)
    (hunit :
      IsUnit ((aeval x (discriminant_element (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α)).coeff 0)) :
    (x (den true)).coeff 0 ≠ 0 ∧ (x (den false)).coeff 0 ≠ 0 ∧
    (x inject_unit).coeff 0 ≠ 0 ∧
    (∀ c, (aeval x (lift_element_gaussian_theta_transformations (discriminant_of_polynomial (monic_polynomial_degree_dprime c) d'
      ((Polynomial.derivative (monic_polynomial_degree_d0 c)).comp (poly_from_X_values c))))).coeff 0 ≠ 0) ∧
    (∀ c, (aeval x (lift_element_gaussian_theta_transformations (discriminant_of_polynomial (monic_polynomial_degree_dprime c) d' (poly_from_X_values_c c)))).coeff 0 ≠ 0) ∧
    (aeval x (lift_element_gaussian_theta_transformations (discriminant_of_polynomial (monic_polynomial_degree_dprime true) d'
      (aeval (evaluation_pair true) (𝒞.Δ α))))).coeff 0 ≠ 0 ∧
    (aeval x (lift_element_gaussian_theta_transformations gen_base_element)).coeff 0 ≠ 0 := by
  have h := hunit.ne_zero
  rw [← WittVector.constantCoeff_apply] at h
  simp only [discriminant_element, map_mul, Fintype.prod_bool, aeval_X, mul_ne_zero_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, ⟨⟨⟨-, h_diff_det_2⟩, h_aeval_ne_zero⟩, ⟨⟨-, hDf⟩, hGf⟩⟩⟩, -⟩, hΔ⟩, hN⟩ := h
  rw [WittVector.constantCoeff_apply] at h₁ h₂ h₃ h_diff_det_2 h_aeval_ne_zero hDf hGf hΔ hN
  exact ⟨h₁, h₂, h₃, fun c => by cases c; exacts [hDf, h_diff_det_2],
    fun c => by cases c; exacts [hGf, h_aeval_ne_zero], hΔ, hN⟩

private theorem cone_witt_vector_coefficient_expansion [Algebra (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S] (g a b : ℕ) (a₀ : 𝒞.θ) (c : Bool)
    (P : 𝒞.Φ → computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 𝒞.depth) (x : tree_truncation_data p (height_bound_roth_theorem 𝒞 d₀ d') S)
    (ρ : WittVector p S) :
    key_scalar_expression g a b a₀ c P x ρ =
      (ghost_eval_ring_hom x ρ ((Polynomial.derivative (monic_polynomial_degree_d0 c)).comp (poly_from_X_values c))).coeff 0 ^ (p * g * a) *
        (∑ f, (ghost_eval_ring_hom x ρ (poly_from_phi c f)).coeff 0 ^ p *
          ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 𝒞.depth (mapped_evaluation c x ρ) (P f)) ^ a *
        ((mapped_evaluation c x ρ (Sum.inl a₀)).coeff 0) ^ (p - a * b) := by
  rw [key_scalar_expression, eval_comp_eq_map_eval]
  rfl

private theorem cone_vanishing_sum_identity (x : tree_truncation_data p (height_bound_roth_theorem 𝒞 d₀ d') S) (g : ℕ) (c : Bool)
    (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : ∀ i, eval_ring_hom_to_witt x (gen_family_A (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g c i) = 0)
    (r : WittVector p S)
    (hr : ((monic_polynomial_degree_dprime (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (eval_ring_hom_to_witt x)).eval r = 0) :
    ∑ f, ghost_eval_ring_hom x r (poly_from_phi c f) * aeval (mapped_evaluation c x r) (𝒞.W f) ^ g =
      ghost_eval_ring_hom x r (poly_from_X_values_c c) ^ g := by
  have h := ghost_eval_vanishes_on_ideal x c _ r (fun k => nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat (Sum.inr (Sum.inr k))) hr
  rw [map_sub, map_sum, map_pow, sub_eq_zero] at h
  rw [← h]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [map_mul, map_pow, aeval_specialization_eq]

private theorem field_element_power_exchange {K : Type*} [Field K] {p a b g e k₁ wp equiv_gamma_in_lie_algebra : ℕ}
    (hab : a * b ≤ p) (hw : a * e + 1 + equiv_gamma_in_lie_algebra = a * g * k₁ + wp) (D D' G G' μ Y T T' : K) (hμ : μ ≠ 0)
    (h : T' * G ^ (p * g) * μ ^ (p * g * k₁) = T * G' ^ (p * g) * μ ^ (p * e + b)) :
    D' ^ (p * g * a) * T' ^ a * (μ * Y) ^ (p - a * b) * ((D * G) ^ (g * a)) ^ p * (μ ^ equiv_gamma_in_lie_algebra) ^ p =
      D ^ (p * g * a) * T ^ a * Y ^ (p - a * b) * ((D' * G') ^ (g * a)) ^ p * (μ ^ wp) ^ p := by
  obtain ⟨q, rfl⟩ : ∃ q, p = a * b + q := ⟨p - a * b, by omega⟩
  have hq : a * b + q - a * b = q := by omega
  rw [hq]
  have h' : (T' * G ^ ((a * b + q) * g) * μ ^ ((a * b + q) * g * k₁)) ^ a =
      (T * G' ^ ((a * b + q) * g) * μ ^ ((a * b + q) * e + b)) ^ a := by rw [h]
  apply mul_right_cancel₀ (pow_ne_zero ((a * b + q) * g * k₁ * a) hμ)
  have E : (μ ^ wp) ^ (a * b + q) * μ ^ ((a * b + q) * g * k₁ * a) =
      μ ^ ((a * b + q) * (a * e + 1 + equiv_gamma_in_lie_algebra)) := by
    rw [← pow_mul, ← pow_add, hw]
    congr 1
    ring
  linear_combination (D' ^ ((a * b + q) * g * a) * D ^ ((a * b + q) * g * a) * Y ^ q *
      μ ^ (q + equiv_gamma_in_lie_algebra * (a * b + q))) * h' -
    (D ^ ((a * b + q) * g * a) * T ^ a * Y ^ q * ((D' * G') ^ (g * a)) ^ (a * b + q)) * E

end Main

private theorem witt_vector_map_commutes_with_ev {p : ℕ} [Fact p.Prime] {ι : Type} (dep : ι → ℕ) {S T : Type}
    [CommRing S] [CommRing T] [Algebra (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S] [Algebra (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) T]
    (φ : S →ₐ[probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p] T) (x : tree_truncation_data p ι S) (Q : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) dep) :
    ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) dep (fun l => WittVector.map (φ : S →+* T) (x l)) Q =
      φ (ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) dep x Q) := by
  simp only [ev]
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  congr 1

private theorem witt_vector_map_commutes_with_aeval_gaussian_theta_transformations {p : ℕ} [Fact p.Prime] {ι : Type} {S T : Type} [CommRing S]
    [CommRing T] (φ : S →+* T) (x : ι → WittVector p S) (E : MvPolynomial ι ℤ) :
    aeval (fun l => WittVector.map φ (x l)) E = WittVector.map φ (aeval x E) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_comp_left]
  congr 1
  exact RingHom.ext_int _ _

private theorem cone_evaluation_equality_under_vanishing (hsplit : root_factorization_over_alg_closed) {𝒞 : Cone}
    {d₀ d' g e b a a' : ℕ}
    {a₀ : 𝒞.θ} {α : 𝒞.A} {p : ℕ} [Fact p.Prime] (hab : a * b ≤ p)
    {P : 𝒞.Φ → computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 𝒞.depth} (hP : 𝒞.weighted_homogeneity_condition p g e b P)
    {R R' : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fixed_degree_two 𝒞 d₀ d')}
    (hR : factorization_property_gaussian_theta_transformations p g a b a' a₀ true P R) (hR' : factorization_property_gaussian_theta_transformations p g a b a' a₀ false P R')
    (S : Type) [Field S] [IsAlgClosed S] [Algebra (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S]
    (x : tree_truncation_data p (height_bound_roth_theorem 𝒞 d₀ d') S)
    (h_aeval_eq_zero : ∀ i, aeval x (all_generators_lifted (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' i) = 0)
    (hunit :
      IsUnit ((aeval x (discriminant_element (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α)).coeff 0)) :
    ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ x (map_stab p _ _ (X (inject_fin_six 1)) * R) =
      ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ x (map_stab p _ _ (X (inject_fin_six 0)) * R') := by
  classical
  have : CharP S p := charP_of_injective_algebraMap (algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S).injective p
  obtain ⟨hn₁, hn₂, hn₃, hD, hG, hΔ, hN⟩ := nonvanishing_under_unit_coeff_zero x a₀ α hunit
  have hu₁ := WittVector.isUnit_of_coeff_zero_ne_zero _ hn₁
  have hu₂ := WittVector.isUnit_of_coeff_zero_ne_zero _ hn₂
  have hu₃ := WittVector.isUnit_of_coeff_zero_ne_zero _ hn₃
  have intermediate_claim :
      ∀ c i, eval_ring_hom_to_witt x (gen_family_A (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g c i) = 0 :=
    fun c i => unit_valued_vanishing_implies_zero x hu₁ hu₂ hu₃ _ (h_aeval_eq_zero (Sum.inl (c, i)))
  have h_shift_degree_eq :
      ∀ i, eval_ring_hom_to_witt x (gen_family_B (𝒞 := 𝒞) (d₀ := d₀) (d' := d') i) = 0 :=
    fun i => unit_valued_vanishing_implies_zero x hu₁ hu₂ hu₃ _ (h_aeval_eq_zero (Sum.inr (Sum.inl i)))
  have pos_log_bound :
      x (inject_fin_six 0) * eval_ring_hom_to_witt x (element_negative_exponent (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a') =
        x (inject_fin_six 1) *
          eval_ring_hom_to_witt x (element_positive_exponent (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a') := by
    obtain ⟨u, hu, h₁, h₂⟩ := ghost_map_cross_unit_multiple x hu₁ hu₂ hu₃
      (element_negative_exponent (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a') (element_positive_exponent g e a a')
    have h := h_aeval_eq_zero (Sum.inr (Sum.inr 0))
    simp only [all_generators_lifted, relation_family, map_sub, map_mul, aeval_X, h₁, h₂] at h
    apply hu.mul_left_cancel
    linear_combination h
  obtain ⟨ρ, hc, hinj, hnorm⟩ := hsplit 𝒞 d₀ d' a₀ α true p S x hunit
  obtain ⟨ρ', hc', -, h_log_height_bound_15⟩ := hsplit 𝒞 d₀ d' a₀ α false p S x hunit
  have bounded_integral_power_and_root : ∀ σ,
      ((monic_polynomial_degree_dprime (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true).map (eval_ring_hom_to_witt x)).eval (ρ σ) =
        0 := by
    intro σ
    rw [hc, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ σ) (by simp)
  set witt_map : Fin d' → WittVector p S := fun σ => ghost_eval_ring_hom x (ρ σ) poly_from_fixed_values
  set lam : Fin d' → WittVector p S := fun σ => ghost_eval_ring_hom x (ρ σ) poly_eval_true_fixed
  have h_forall_sigma : ∀ σ,
      ((monic_polynomial_degree_dprime (𝒞 := 𝒞) (d₀ := d₀) (d' := d') false).map (eval_ring_hom_to_witt x)).eval (witt_map σ) =
        0 := by
    intro σ
    have h := ghost_eval_vanishes_on_ideal x true _ (ρ σ) (fun k => h_shift_degree_eq (Sum.inl k)) (bounded_integral_power_and_root σ)
    rwa [eval_comp_eq_map_eval] at h
  have hinv : ∀ σ,
      ((poly_from_other_fixed_values (𝒞 := 𝒞) (d₀ := d₀) (d' := d')).map (eval_ring_hom_to_witt x)).eval (witt_map σ) =
        ρ σ := by
    intro σ
    have h := ghost_eval_vanishes_on_ideal x true _ (ρ σ) (fun k => h_shift_degree_eq (Sum.inr (Sum.inl k))) (bounded_integral_power_and_root σ)
    rw [map_sub, eval_comp_eq_map_eval, sub_eq_zero] at h
    rw [h]
    simp [ghost_eval_ring_hom]
  have existence_special_eigenvector : ∀ σ, mapped_evaluation false x (witt_map σ) =
      fun v => lam σ ^ 𝒞.action_2 v * mapped_evaluation true x (ρ σ) v := by
    intro σ
    funext v
    have h := ghost_eval_vanishes_on_ideal x true _ (ρ σ) (fun k => h_shift_degree_eq (Sum.inr (Sum.inr (v, k)))) (bounded_integral_power_and_root σ)
    rw [map_sub, eval_comp_eq_map_eval, map_mul, map_pow, sub_eq_zero] at h
    exact h
  have coeff_zero_injective : Function.Injective fun σ => (witt_map σ).coeff 0 := by
    intro σ τ hστ
    apply hinj
    simp only at hστ ⊢
    rw [← hinv σ, ← hinv τ, eval_coeff_zero_eq_map_coeff, eval_coeff_zero_eq_map_coeff, hστ]
  have injective_fn : Function.Injective witt_map := fun σ τ h => coeff_zero_injective (by simp only [h])
  have hms := roots_determine_multiset ρ' witt_map injective_fn (fun σ => by rw [← hc']; exact h_forall_sigma σ)
  have H_product_rule : ∀ {M : Type} [CommMonoid M] (F : WittVector p S → M),
      ∏ τ, F (ρ' τ) = ∏ σ, F (witt_map σ) := by
    intro M _ F
    rw [Finset.prod_eq_multiset_prod, Finset.prod_eq_multiset_prod,
      show (Finset.univ.val.map fun τ => F (ρ' τ)) = (Finset.univ.val.map ρ').map F from
        (Multiset.map_map F ρ' _).symm, hms, Multiset.map_map]
    rfl
  have imag_lower_bound : (monic_polynomial_degree_dprime (𝒞 := 𝒞) (d₀ := d₀) (d' := d') false).map (eval_ring_hom_to_witt x) =
      ∏ σ, (Polynomial.X - Polynomial.C (witt_map σ)) := by
    rw [hc']
    exact H_product_rule fun r => Polynomial.X - Polynomial.C r
  have h_witt_vector_4 : ∀ h : Polynomial (WittVector p S),
      discriminant_of_polynomial ((monic_polynomial_degree_dprime (𝒞 := 𝒞) (d₀ := d₀) (d' := d') false).map (eval_ring_hom_to_witt x)) d' h =
        ∏ σ, h.eval (witt_map σ) := fun h => by
    rw [h_log_height_bound_15 h]
    exact H_product_rule fun r => h.eval r
  have hroots : ∀ (c : Bool) (r : Fin d' → WittVector p S),
      (∀ h : Polynomial (WittVector p S),
        discriminant_of_polynomial ((monic_polynomial_degree_dprime (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (eval_ring_hom_to_witt x)) d' h =
          ∏ σ, h.eval (r σ)) →
      ∀ (E : Polynomial (base_ring_multivariate_polynomial 𝒞 d₀ d')),
        (aeval x (lift_element_gaussian_theta_transformations (discriminant_of_polynomial (monic_polynomial_degree_dprime c) d' E))).coeff 0 ≠ 0 →
        ∀ σ, (ghost_eval_ring_hom x (r σ) E).coeff 0 ≠ 0 := by
    intro c r hr E hE σ
    have h := unit_valued_nonzero_coeff_zero x hu₁ hu₂ hu₃ _ hE
    rw [norm_coeff_zero_product_formula x c r hr] at h
    exact Finset.prod_ne_zero_iff.mp h σ (Finset.mem_univ σ)
  have hμ : ∀ σ, (lam σ).coeff 0 ≠ 0 := hroots true ρ hnorm _ hN
  have coeff_zero_ne : ∀ σ, (ghost_eval_ring_hom x (ρ σ) (poly_from_X_values_c true)).coeff 0 ≠ 0 :=
    hroots true ρ hnorm _ (hG true)
  have h_q_2 : ∀ σ, (ghost_eval_ring_hom x (witt_map σ) (poly_from_X_values_c false)).coeff 0 ≠ 0 :=
    hroots false witt_map h_witt_vector_4 _ (hG false)
  have hDs : ∀ σ, (ghost_eval_ring_hom x (witt_map σ)
      ((Polynomial.derivative (monic_polynomial_degree_d0 false)).comp (poly_from_X_values false))).coeff 0 ≠ 0 :=
    hroots false witt_map h_witt_vector_4 _ (hD false)
  have h_deformation : Submodule.span _ (𝒞.noetherian_basis : Set _) = 𝒞.I :=
    Classical.choose_spec (IsNoetherian.noetherian 𝒞.I)
  have hy : ∀ σ, 𝒞.cone_good_point (mapped_evaluation true x (ρ σ)) := by
    intro σ
    refine ⟨fun G h_g_in_i => ?_, α, ?_⟩
    · have hle : 𝒞.I ≤ RingHom.ker (aeval (mapped_evaluation true x (ρ σ))).toRingHom := by
        rw [← h_deformation]
        refine Submodule.span_le.mpr fun G hG => ?_
        have h := ghost_eval_vanishes_on_ideal x true _ (ρ σ)
          (fun k => intermediate_claim true (Sum.inr (Sum.inl (⟨G, hG⟩, k)))) (bounded_integral_power_and_root σ)
        rw [aeval_specialization_eq] at h
        exact RingHom.mem_ker.mpr h
      exact RingHom.mem_ker.mp (hle h_g_in_i)
    · have h := hroots true ρ hnorm _ hΔ σ
      rw [aeval_specialization_eq] at h
      exact Ne.isUnit h
  have hw : a * e + 1 + (-(exponent_formula_gaussian_theta_transformations (𝒞 := 𝒞) g e a)).toNat =
      a * g * 𝒞.k₁ + (exponent_formula_gaussian_theta_transformations (𝒞 := 𝒞) g e a).toNat := by
    have h1 := Int.toNat_sub_toNat_neg (exponent_formula_gaussian_theta_transformations (𝒞 := 𝒞) g e a)
    have h2 : exponent_formula_gaussian_theta_transformations (𝒞 := 𝒞) g e a = a * ((e : ℤ) - g * 𝒞.k₁) + 1 := rfl
    zify
    linear_combination -h1 - h2
  have hw1 : 𝒞.action_2 (Sum.inl a₀) = 1 := rfl
  have h_nonzero_points_sum : ∀ σ, key_scalar_expression g a b a₀ false P x (witt_map σ) *
      (((ghost_eval_ring_hom x (ρ σ) ((Polynomial.derivative (monic_polynomial_degree_d0 true)).comp
        (poly_from_X_values true))).coeff 0 *
        (ghost_eval_ring_hom x (ρ σ) (poly_from_X_values_c true)).coeff 0) ^ (g * a)) ^ p *
      ((lam σ).coeff 0 ^ (-(exponent_formula_gaussian_theta_transformations (𝒞 := 𝒞) g e a)).toNat) ^ p =
      key_scalar_expression g a b a₀ true P x (ρ σ) *
      (((ghost_eval_ring_hom x (witt_map σ) ((Polynomial.derivative (monic_polynomial_degree_d0 false)).comp
        (poly_from_X_values false))).coeff 0 *
        (ghost_eval_ring_hom x (witt_map σ) (poly_from_X_values_c false)).coeff 0) ^ (g * a)) ^ p *
      ((lam σ).coeff 0 ^ (exponent_formula_gaussian_theta_transformations (𝒞 := 𝒞) g e a).toNat) ^ p := by
    intro σ
    have hs := cross_evaluation_identity hP (mapped_evaluation true x (ρ σ)) (hy σ) (lam σ) (hμ σ)
      (fun f => ghost_eval_ring_hom x (ρ σ) (poly_from_phi true f))
      (fun f => ghost_eval_ring_hom x (witt_map σ) (poly_from_phi false f))
      (ghost_eval_ring_hom x (ρ σ) (poly_from_X_values_c true)) (ghost_eval_ring_hom x (witt_map σ) (poly_from_X_values_c false)) (coeff_zero_ne σ)
      (cone_vanishing_sum_identity x g true (intermediate_claim true) (ρ σ) (bounded_integral_power_and_root σ))
      (by rw [← existence_special_eigenvector σ]; exact cone_vanishing_sum_identity x g false (intermediate_claim false) (witt_map σ) (h_forall_sigma σ))
    rw [cone_witt_vector_coefficient_expansion, cone_witt_vector_coefficient_expansion, existence_special_eigenvector σ]
    simp only [hw1, pow_one, WittVector.mul_coeff_zero]
    exact field_element_power_exchange hab hw _ _ _ _ _ _ _ _ (hμ σ) hs
  have hNF : ∀ (c : Bool) (r : Fin d' → WittVector p S),
      (∀ h : Polynomial (WittVector p S),
        discriminant_of_polynomial ((monic_polynomial_degree_dprime (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (eval_ring_hom_to_witt x)) d' h =
          ∏ σ, h.eval (r σ)) →
      (eval_ring_hom_to_witt x (gen_derivative_power (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g a c)).coeff 0 =
        ∏ σ, ((ghost_eval_ring_hom x (r σ) ((Polynomial.derivative (monic_polynomial_degree_d0 c)).comp
          (poly_from_X_values c))).coeff 0 *
          (ghost_eval_ring_hom x (r σ) (poly_from_X_values_c c)).coeff 0) ^ (g * a) := by
    intro c r hr
    rw [gen_derivative_power, norm_coeff_zero_product_formula x c r hr]
    refine Finset.prod_congr rfl fun σ _ => ?_
    simp only [map_pow, map_mul, ← WittVector.constantCoeff_apply]
  have hL : (eval_ring_hom_to_witt x (gen_base_element (𝒞 := 𝒞) (d₀ := d₀) (d' := d'))).coeff 0 =
      ∏ σ, (lam σ).coeff 0 := norm_coeff_zero_product_formula x true ρ hnorm _
  have h_root_intro :
      (eval_ring_hom_to_witt x (element_positive_exponent (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a')).coeff 0 =
      (x (den true)).coeff 0 ^ a' *
        (∏ σ, ((ghost_eval_ring_hom x (ρ σ) ((Polynomial.derivative (monic_polynomial_degree_d0 true)).comp
          (poly_from_X_values true))).coeff 0 * (ghost_eval_ring_hom x (ρ σ) (poly_from_X_values_c true)).coeff 0) ^ (g * a)) *
        (∏ σ, (lam σ).coeff 0) ^ (-(exponent_formula_gaussian_theta_transformations (𝒞 := 𝒞) g e a)).toNat := by
    rw [← hL, ← hNF true ρ hnorm, ← map_den_element_eq_x x true]
    simp only [element_positive_exponent, map_mul, map_pow, ← WittVector.constantCoeff_apply]
  have h_aeval_nonzero :
      (eval_ring_hom_to_witt x (element_negative_exponent (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a')).coeff 0 =
      (x (den false)).coeff 0 ^ a' *
        (∏ σ, ((ghost_eval_ring_hom x (witt_map σ) ((Polynomial.derivative (monic_polynomial_degree_d0 false)).comp
          (poly_from_X_values false))).coeff 0 *
            (ghost_eval_ring_hom x (witt_map σ) (poly_from_X_values_c false)).coeff 0) ^ (g * a)) *
        (∏ σ, (lam σ).coeff 0) ^ (exponent_formula_gaussian_theta_transformations (𝒞 := 𝒞) g e a).toNat := by
    rw [← hL, ← hNF false witt_map h_witt_vector_4, ← map_den_element_eq_x x false]
    simp only [element_negative_exponent, map_mul, map_pow, ← WittVector.constantCoeff_apply]
  have intertwining_structured_decomposition_partition_3 := congrArg (fun w : WittVector p S => w.coeff 0 ^ p) pos_log_bound
  simp only [WittVector.mul_coeff_zero, h_root_intro, h_aeval_nonzero] at intertwining_structured_decomposition_partition_3
  have v_le_bound_expr : (∏ σ, key_scalar_expression g a b a₀ false P x (witt_map σ)) *
      (∏ σ, ((ghost_eval_ring_hom x (ρ σ) ((Polynomial.derivative (monic_polynomial_degree_d0 true)).comp
        (poly_from_X_values true))).coeff 0 *
          (ghost_eval_ring_hom x (ρ σ) (poly_from_X_values_c true)).coeff 0) ^ (g * a)) ^ p *
      ((∏ σ, (lam σ).coeff 0) ^ (-(exponent_formula_gaussian_theta_transformations (𝒞 := 𝒞) g e a)).toNat) ^ p =
      (∏ σ, key_scalar_expression g a b a₀ true P x (ρ σ)) *
      (∏ σ, ((ghost_eval_ring_hom x (witt_map σ) ((Polynomial.derivative (monic_polynomial_degree_d0 false)).comp
        (poly_from_X_values false))).coeff 0 *
          (ghost_eval_ring_hom x (witt_map σ) (poly_from_X_values_c false)).coeff 0) ^ (g * a)) ^ p *
      ((∏ σ, (lam σ).coeff 0) ^ (exponent_formula_gaussian_theta_transformations (𝒞 := 𝒞) g e a).toNat) ^ p := by
    simp only [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun σ _ => h_nonzero_points_sum σ
  rw [map_mul, map_mul, ev_X_coeff_zero_pow_p, ev_X_coeff_zero_pow_p,
    hR.2.2 S x ρ (fun i => h_aeval_eq_zero (Sum.inl (true, i))) (Ne.isUnit hn₁) hc,
    hR'.2.2 S x witt_map (fun i => h_aeval_eq_zero (Sum.inl (false, i))) (Ne.isUnit hn₂) imag_lower_bound]
  have coeff_zero_pow_2 : ((x (den false)).coeff 0 ^ a' *
        (∏ σ, ((ghost_eval_ring_hom x (witt_map σ) ((Polynomial.derivative (monic_polynomial_degree_d0 false)).comp
          (poly_from_X_values false))).coeff 0 *
            (ghost_eval_ring_hom x (witt_map σ) (poly_from_X_values_c false)).coeff 0) ^ (g * a)) *
        (∏ σ, (lam σ).coeff 0) ^ (exponent_formula_gaussian_theta_transformations (𝒞 := 𝒞) g e a).toNat) ^ p ≠ 0 := by
    refine pow_ne_zero _ (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hn₂) ?_) ?_)
    · exact Finset.prod_ne_zero_iff.mpr fun σ _ => pow_ne_zero _ (mul_ne_zero (hDs σ) (h_q_2 σ))
    · exact pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun σ _ => hμ σ)
  apply mul_right_cancel₀ coeff_zero_pow_2
  linear_combination (-((x (inject_fin_six 1)).coeff 0 ^ p * (x (den true)).coeff 0 ^ (p * a') *
      (x (den false)).coeff 0 ^ (p * a'))) * v_le_bound_expr -
    ((x (den false)).coeff 0 ^ (p * a') * ∏ σ, key_scalar_expression g a b a₀ false P x (witt_map σ)) * intertwining_structured_decomposition_partition_3

public theorem witt_vector_evaluation_coincidence_main : witt_vector_evaluation_coincidence := by
  intro 𝒞 d₀ d' g e b a a' a₀ α p _ hab P hP R R' hR hR' S _ _ x h_aeval_eq_zero hunit
  let φ : S →ₐ[probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p] AlgebraicClosure S :=
    IsScalarTower.toAlgHom (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S (AlgebraicClosure S)
  have hφ : Function.Injective φ := φ.toRingHom.injective
  have key := cone_evaluation_equality_under_vanishing (main_result_104 witt_vector_root_factorization_result) hab hP hR
    hR' (AlgebraicClosure S)
    (fun l => WittVector.map (φ : S →+* AlgebraicClosure S) (x l))
    (fun i => by rw [witt_vector_map_commutes_with_aeval_gaussian_theta_transformations, h_aeval_eq_zero i, map_zero])
    (by rw [witt_vector_map_commutes_with_aeval_gaussian_theta_transformations, WittVector.map_coeff]; exact hunit.map φ)
  rw [witt_vector_map_commutes_with_ev, witt_vector_map_commutes_with_ev] at key
  exact hφ key

end bounded_height_framework.gaussian_theta_transformations
