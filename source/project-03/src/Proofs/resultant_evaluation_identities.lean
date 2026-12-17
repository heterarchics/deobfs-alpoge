module
public import Proofs.gaussian_theta_index_types

@[expose] public section

namespace bounded_height_framework.gaussian_theta_transformations


section section_start_17

variable {R W : Type*} [CommRing R] [CommRing W]

open Polynomial in
private theorem eval_via_modular_remainder (c F : W[X]) (hc : c.Monic) {d : ℕ} (hd : c.natDegree = d)
    (moller_character_formula : 0 < d) (ρ : W) (hρ : c.eval ρ = 0) :
    F.eval ρ = ∑ i : Fin d, (F %ₘ c).coeff i * ρ ^ (i : ℕ) := by
  have hc1 : c ≠ 1 := by
    rintro rfl
    simp at hd
    omega
  have hlt : (F %ₘ c).natDegree < d := hd ▸ natDegree_modByMonic_lt F hc hc1
  have h1 : F.eval ρ = (F %ₘ c).eval ρ := by
    conv_lhs => rw [← modByMonic_add_div F c]
    simp [hρ]
  rw [h1, eval_eq_sum_range' hlt]
  exact (Fin.sum_univ_eq_sum_range (fun i => (F %ₘ c).coeff i * ρ ^ i) d).symm

open Polynomial in
private theorem resultant_divisibility_gaussian_theta_transformations (c h : W[X]) (hc : c.Monic) {d : ℕ} (hd : c.natDegree = d)
    (moller_character_formula : 0 < d) (ρ : W) (hρ : c.eval ρ = 0) : h.eval ρ ∣ discriminant_of_polynomial c d h := by
  classical
  set π := Ideal.Quotient.mk (Ideal.span {h.eval ρ})
  have hs : π (h.eval ρ) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  set M := π.mapMatrix (multiplication_matrix c d h)
  set v : Fin d → _ := fun i => π (ρ ^ (i : ℕ))
  have boolean_component_weight : Matrix.vecMul v M = 0 := by
    funext j
    have hj := eval_via_modular_remainder c (X ^ (j : ℕ) * h) hc hd moller_character_formula ρ hρ
    simp only [eval_mul, eval_pow, eval_X] at hj
    have : Matrix.vecMul v M j = π (ρ ^ (j : ℕ) * h.eval ρ) := by
      rw [hj, map_sum]
      simp only [Matrix.vecMul, dotProduct, v, M, RingHom.mapMatrix_apply, Matrix.map_apply,
        multiplication_matrix, remainder_coeff_vector, Matrix.of_apply, map_mul]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [this, map_mul, hs, mul_zero]
    rfl
  have det_bound_divisibility : M.det • v = 0 := by
    have := congrArg (fun w => Matrix.vecMul w M.adjugate) boolean_component_weight
    simpa [Matrix.vecMul_vecMul, Matrix.mul_adjugate, Matrix.vecMul_smul] using this
  have h0 : M.det = 0 := by
    have := congrFun det_bound_divisibility ⟨0, moller_character_formula⟩
    simpa [v] using this
  have : π (discriminant_of_polynomial c d h) = 0 := by
    rw [discriminant_of_polynomial, RingHom.map_det]
    exact h0
  exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp this)

open Polynomial in
private theorem resultant_commutes_with_ring_map_gaussian_theta_transformations (φ : R →+* W) (c h : R[X]) (hc : c.Monic) (d : ℕ) :
    φ (discriminant_of_polynomial c d h) = discriminant_of_polynomial (c.map φ) d (h.map φ) := by
  rw [discriminant_of_polynomial, RingHom.map_det, discriminant_of_polynomial]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, multiplication_matrix, remainder_coeff_vector,
    Matrix.of_apply]
  rw [show (X ^ (j : ℕ) * h.map φ : W[X]) = (X ^ (j : ℕ) * h).map φ by simp,
    ← map_modByMonic φ hc, coeff_map]

end section_start_17

open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial height_bound_roth_theorem

section h_section_3

private theorem aeval_shifted_variable_identity {ι W : Type} [CommRing W] (T : ι → Prop) [DecidablePred T] (n : ι)
    (f : ι → W) (u : W) (hu : f n * u = 1) (E : MvPolynomial ι ℤ) :
    aeval f (shift_degree_to_sup_n T n E) = f n ^ (E.support.sup (weighted_sum_of_finsupp_gaussian_theta_transformations T)) *
      aeval (fun i => if T i then f i * u else f i) E := by
  classical
  set D := E.support.sup (weighted_sum_of_finsupp_gaussian_theta_transformations T)
  conv_rhs => rw [E.as_sum]
  simp only [shift_degree_to_sup_n, map_sum, Finset.mul_sum, aeval_monomial]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hle : weighted_sum_of_finsupp_gaussian_theta_transformations T m ≤ D := Finset.le_sup hm
  rw [Finsupp.prod_add_index' (by simp) (by intros; rw [pow_add]),
    Finsupp.prod_single_index (by simp)]
  have H_product_rule : (m.prod fun i k => (if T i then f i * u else f i) ^ k) =
      (m.prod fun i k => f i ^ k) * u ^ weighted_sum_of_finsupp_gaussian_theta_transformations T m := by
    simp only [Finsupp.prod, weighted_sum_of_finsupp_gaussian_theta_transformations, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    split_ifs <;> simp [mul_pow]
  rw [H_product_rule]
  have hD : f n ^ D = f n ^ (D - weighted_sum_of_finsupp_gaussian_theta_transformations T m) * f n ^ weighted_sum_of_finsupp_gaussian_theta_transformations T m := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  have hu' : f n ^ weighted_sum_of_finsupp_gaussian_theta_transformations T m * u ^ weighted_sum_of_finsupp_gaussian_theta_transformations T m = 1 := by
    rw [← mul_pow, hu, one_pow]
  rw [hD]
  linear_combination (-(algebraMap ℤ W (E.coeff m)) * (m.prod fun i k => f i ^ k) *
    f n ^ (D - weighted_sum_of_finsupp_gaussian_theta_transformations T m)) * hu'

variable {𝒞 : Cone} {d₀ d' p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

private theorem unit_factor_of_aeval (x : tree_truncation_data p (height_bound_roth_theorem 𝒞 d₀ d') S) (h₁ : IsUnit (x (den true)))
    (h₂ : IsUnit (x (den false))) (h₃ : IsUnit (x inject_unit)) (E : base_ring_multivariate_polynomial 𝒞 d₀ d') :
    ∃ U, IsUnit U ∧ aeval x (lift_element_gaussian_theta_transformations E) = U * eval_ring_hom_to_witt x E := by
  classical
  unfold lift_element_gaussian_theta_transformations
  rw [aeval_shifted_variable_identity _ _ x _ (Ring.mul_inverse_cancel _ h₁)]
  rw [aeval_shifted_variable_identity _ _ _ (Ring.inverse (x (den false))) (by
    simpa [matches_bool_inl, den] using Ring.mul_inverse_cancel _ h₂)]
  rw [aeval_shifted_variable_identity _ _ _ (Ring.inverse (x inject_unit)) (by
    simpa [matches_bool_inl, inject_unit] using Ring.mul_inverse_cancel _ h₃)]
  have e₁ : ¬ matches_bool_inl (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true (den false) := by
    simp [matches_bool_inl, den]
  have e₂ : ¬ matches_bool_inl (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true inject_unit := by
    simp [matches_bool_inl, inject_unit]
  have e₃ : ¬ matches_bool_inl (𝒞 := 𝒞) (d₀ := d₀) (d' := d') false inject_unit := by
    simp [matches_bool_inl, inject_unit]
  simp only [e₁, e₂, e₃, ↓reduceIte]
  rw [← mul_assoc, ← mul_assoc]
  refine ⟨_, ?_, congrArg₂ (· * ·) rfl ?_⟩
  · exact ((h₁.pow _).mul (h₂.pow _)).mul (h₃.pow _)
  rw [eval_ring_hom_to_witt, coe_eval₂Hom, aeval_def, algebraMap_int_eq]
  congr 1
  funext t
  rcases t with ⟨_ | _, _ | _⟩ | (_ | _) | _ <;>
    simp [normalized_coefficient_map, matches_bool_inl, is_fin_dprime_subcase, den, inject_unit]

end h_section_3

section Roots

variable {𝒞 : Cone} {d₀ d' p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

private theorem char_poly_monic_gaussian_theta_transformations (c : Bool) : (monic_polynomial_degree_dprime (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).Monic := by
  unfold monic_polynomial_degree_dprime
  exact Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt _)

private theorem map_eval_aeval_commute_gaussian_theta_transformations (x : tree_truncation_data p (height_bound_roth_theorem 𝒞 d₀ d') S) (ρ : WittVector p S) {κ : Type}
    (q : κ → Polynomial (base_ring_multivariate_polynomial 𝒞 d₀ d')) (G : MvPolynomial κ ℤ) :
    ((aeval q G).map (eval_ring_hom_to_witt x)).eval ρ = aeval (fun v => ((q v).map (eval_ring_hom_to_witt x)).eval ρ) G := by
  induction G using MvPolynomial.induction_on with
  | C a => simp
  | add G₁ G₂ h₁ h₂ => simp [h₁, h₂]
  | mul_X G v h => simp [h]

private theorem map_aeval_eval_identity (c : Bool) (x : tree_truncation_data p (height_bound_roth_theorem 𝒞 d₀ d') S)
    (ρ : WittVector p S) (G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) :
    ((aeval (evaluation_pair c) G).map (eval_ring_hom_to_witt x)).eval ρ = aeval (mapped_evaluation c x ρ) G :=
  map_eval_aeval_commute_gaussian_theta_transformations x ρ _ G

private theorem constant_coeff_nonzero_transfer (x : tree_truncation_data p (height_bound_roth_theorem 𝒞 d₀ d') S)
    (h₁ : IsUnit (x (den true))) (h₂ : IsUnit (x (den false))) (h₃ : IsUnit (x inject_unit))
    (ρ : WittVector p S)
    (h_nat_degree_bound_3 : ((monic_polynomial_degree_dprime (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true).map (eval_ring_hom_to_witt x)).Monic)
    (total_coeff_degree : ((monic_polynomial_degree_dprime (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true).map (eval_ring_hom_to_witt x)).natDegree = d')
    (moller_character_formula : 0 < d')
    (hρ : ((monic_polynomial_degree_dprime (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true).map (eval_ring_hom_to_witt x)).eval ρ = 0)
    (H : Polynomial (base_ring_multivariate_polynomial 𝒞 d₀ d'))
    (hN : (aeval x (lift_element_gaussian_theta_transformations (discriminant_of_polynomial (monic_polynomial_degree_dprime true) d' H))).coeff 0 ≠ 0) :
    ((H.map (eval_ring_hom_to_witt x)).eval ρ).coeff 0 ≠ 0 := by
  obtain ⟨U, -, hU⟩ := unit_factor_of_aeval x h₁ h₂ h₃ (discriminant_of_polynomial (monic_polynomial_degree_dprime true) d' H)
  rw [hU, resultant_commutes_with_ring_map_gaussian_theta_transformations _ _ _ (char_poly_monic_gaussian_theta_transformations true)] at hN
  obtain ⟨k, hk⟩ := resultant_divisibility_gaussian_theta_transformations _ (H.map (eval_ring_hom_to_witt x)) h_nat_degree_bound_3 total_coeff_degree moller_character_formula ρ hρ
  rw [hk, WittVector.mul_coeff_zero, WittVector.mul_coeff_zero] at hN
  exact left_ne_zero_of_mul (right_ne_zero_of_mul hN)

private theorem vanishing_under_aeval_hypothesis (x : tree_truncation_data p (height_bound_roth_theorem 𝒞 d₀ d') S)
    (h₁ : IsUnit (x (den true))) (h₂ : IsUnit (x (den false))) (h₃ : IsUnit (x inject_unit))
    (ρ : WittVector p S)
    (h_nat_degree_bound_3 : ((monic_polynomial_degree_dprime (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true).map (eval_ring_hom_to_witt x)).Monic)
    (total_coeff_degree : ((monic_polynomial_degree_dprime (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true).map (eval_ring_hom_to_witt x)).natDegree = d')
    (moller_character_formula : 0 < d')
    (hρ : ((monic_polynomial_degree_dprime (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true).map (eval_ring_hom_to_witt x)).eval ρ = 0)
    (F : Polynomial (base_ring_multivariate_polynomial 𝒞 d₀ d'))
    (hF : ∀ k, aeval x (lift_element_gaussian_theta_transformations (extract_coefficients_gaussian_theta_transformations true F k)) = 0) :
    (F.map (eval_ring_hom_to_witt x)).eval ρ = 0 := by
  rw [eval_via_modular_remainder _ _ h_nat_degree_bound_3 total_coeff_degree moller_character_formula ρ hρ]
  refine Finset.sum_eq_zero fun k _ => ?_
  obtain ⟨U, hU, hE⟩ := unit_factor_of_aeval x h₁ h₂ h₃ (extract_coefficients_gaussian_theta_transformations true F k)
  rw [hF k] at hE
  have h0 : eval_ring_hom_to_witt x ((F %ₘ monic_polynomial_degree_dprime true).coeff k) = 0 := (hU.mul_right_eq_zero).mp hE.symm
  rw [← Polynomial.map_modByMonic _ (char_poly_monic_gaussian_theta_transformations true), Polynomial.coeff_map, h0, zero_mul]

end Roots

private theorem sum_of_pth_powers_nonzero {K ι : Type} [Field K] [Fintype ι] (p g : ℕ) [Fact p.Prime]
    [CharP K p] (B w Q : ι → K) (G : K) (hG : G ≠ 0) (hbz : ∑ f, B f * w f ^ g = G ^ g)
    (analyticity_hyp_2 : ∀ f f', w f' ^ (p * g) * Q f = w f ^ (p * g) * Q f') (f₀ : ι) (hf₀ : Q f₀ ≠ 0) :
    ∑ f, B f ^ p * Q f ≠ 0 := by
  intro hsum
  have key : (∑ f, B f ^ p * Q f) * w f₀ ^ (p * g) = (G ^ g) ^ p * Q f₀ := by
    rw [← hbz, sum_pow_char, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [mul_assoc, mul_comm (Q f), analyticity_hyp_2 f f₀]
    ring
  rw [hsum, zero_mul] at key
  exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hG)) hf₀ key.symm

theorem nonvanishing_under_factorization_gaussian_theta_transformations_2 : nonvanishing_under_factorization_gaussian_theta_transformations_3 := by
  intro 𝒞 d₀ d' g e b a a' a₀ α
  refine ⟨0, fun p _ _ _ P hP R hR x ρ h_aeval_eq_zero hunit hsplit hP0 => ?_⟩
  classical
  have hu := isUnit_iff_ne_zero.mp hunit
  simp only [discriminant_element, map_mul, Fintype.prod_bool, aeval_X, WittVector.mul_coeff_zero,
    mul_ne_zero_iff] at hu
  obtain ⟨⟨⟨⟨⟨⟨h_df_2, h_df⟩, h_destruct⟩, ⟨⟨_, hA⟩, hG⟩, _⟩, norm_eq_a⟩, h_scale_2⟩, _⟩ := hu
  have hu₁ : IsUnit (x (den true)) := WittVector.isUnit_of_coeff_zero_ne_zero _ h_df_2
  have hu₂ : IsUnit (x (den false)) := WittVector.isUnit_of_coeff_zero_ne_zero _ h_df
  have hu₃ : IsUnit (x inject_unit) := WittVector.isUnit_of_coeff_zero_ne_zero _ h_destruct
  have aeval_gen_zero : ∀ i, aeval x (lift_element_gaussian_theta_transformations (gen_family_A (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g true i))
      = 0 := fun i => h_aeval_eq_zero (Sum.inl (true, i))
  obtain ⟨-, -, h_remaining_20⟩ := hR
  rw [h_remaining_20 (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) x ρ aeval_gen_zero (isUnit_iff_ne_zero.mpr h_df_2) hsplit]
  have h_nat_degree_bound_3 : ((monic_polynomial_degree_dprime (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true).map (eval_ring_hom_to_witt x)).Monic := by
    rw [hsplit]
    exact Polynomial.monic_prod_of_monic _ _ fun σ _ => Polynomial.monic_X_sub_C _
  have total_coeff_degree : ((monic_polynomial_degree_dprime (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true).map (eval_ring_hom_to_witt x)).natDegree = d' := by
    rw [hsplit, Polynomial.natDegree_prod_of_monic _ _ fun σ _ => Polynomial.monic_X_sub_C _]
    simp
  have bounded_integral_power_and_root : ∀ σ, ((monic_polynomial_degree_dprime (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true).map (eval_ring_hom_to_witt x)).eval (ρ σ)
      = 0 := fun σ => by
    rw [hsplit, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ σ) (by simp)
  refine mul_ne_zero (pow_ne_zero _ h_df_2) (Finset.prod_ne_zero_iff.mpr fun σ _ => ?_)
  have moller_character_formula : 0 < d' := Fin.pos σ
  have nz := fun H hN => constant_coeff_nonzero_transfer x hu₁ hu₂ hu₃ (ρ σ) h_nat_degree_bound_3 total_coeff_degree moller_character_formula (bounded_integral_power_and_root σ) H hN
  have embed_residue_class := fun F hF => vanishing_under_aeval_hypothesis x hu₁ hu₂ hu₃ (ρ σ) h_nat_degree_bound_3 total_coeff_degree moller_character_formula (bounded_integral_power_and_root σ) F hF
  have h_nonzero := nz _ hA
  rw [Polynomial.map_comp, Polynomial.eval_comp] at h_nonzero
  have eval_coeff_zero_ne : (mapped_evaluation true x (ρ σ) (Sum.inl a₀)).coeff 0 ≠ 0 := nz _ norm_eq_a
  have hrel : ∀ G ∈ 𝒞.noetherian_basis, aeval (mapped_evaluation true x (ρ σ)) G = 0 := fun G hG => by
    have := embed_residue_class _ fun k => h_aeval_eq_zero (Sum.inl (true, Sum.inr (Sum.inl (⟨G, hG⟩, k))))
    rwa [map_aeval_eval_identity] at this
  have existence_special_eigenvector : 𝒞.cone_good_point (mapped_evaluation true x (ρ σ)) := by
    refine ⟨fun G hG => ?_, α, isUnit_iff_ne_zero.mpr ?_⟩
    · have h_deformation : Ideal.span (𝒞.noetherian_basis : Set (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)) = 𝒞.I :=
        Classical.choose_spec (IsNoetherian.noetherian 𝒞.I)
      have hle : Ideal.span (𝒞.noetherian_basis : Set (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)) ≤
          RingHom.ker (aeval (mapped_evaluation true x (ρ σ))) :=
        Ideal.span_le.mpr fun G' hG' => RingHom.mem_ker.mpr (hrel G' hG')
      exact RingHom.mem_ker.mp (hle (by rw [h_deformation]; exact hG))
    · have := nz _ h_scale_2
      rwa [map_aeval_eval_identity] at this
  have hbz := embed_residue_class _ fun k => h_aeval_eq_zero (Sum.inl (true, Sum.inr (Sum.inr k)))
  simp only [Polynomial.map_sub, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.eval_sub, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_pow,
    map_aeval_eval_identity] at hbz
  have h_const_coeff_eq := congrArg WittVector.constantCoeff hbz
  simp only [map_sub, map_sum, map_mul, map_pow, map_zero, sub_eq_zero] at h_const_coeff_eq
  have hG₀ := nz _ hG
  obtain ⟨f₀, hf₀⟩ := hP0 σ
  have analyticity_hyp_2 := (hP.2 (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (mapped_evaluation true x (ρ σ)) existence_special_eigenvector).1
  refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ h_nonzero) (pow_ne_zero _ ?_)) (pow_ne_zero _ eval_coeff_zero_ne)
  exact sum_of_pth_powers_nonzero p g _
    (fun f => (aeval (mapped_evaluation true x (ρ σ)) (𝒞.W f)).coeff 0) _ _ hG₀ h_const_coeff_eq analyticity_hyp_2 f₀ hf₀

end bounded_height_framework.gaussian_theta_transformations
