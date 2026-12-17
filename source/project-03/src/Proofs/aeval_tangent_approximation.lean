module
public import Proofs.tangent_approximation_bounds
public import Proofs.tangent_approximation_mod_p
public import Proofs.equiv_determinant_bound
public import Proofs.valuation_subring_bound
public import Proofs.linear_form_nonvanishing

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data.tangent_approximation_valuation_bounds

open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding Matrix Finset

section Transfer

variable {ι K S : Type} [Field K] [CommRing S] {w : ι → K} {x : ι → S}

theorem aeval_congruence_transfer_tangent_approximation_valuation_bounds (hx : val_in_adjoin w x) {G H : MvPolynomial ι ℤ} (h : aeval w G = aeval w H) :
    aeval x G = aeval x H := by
  have := hx (G - H) (by rw [map_sub, h, sub_self])
  rwa [map_sub, sub_eq_zero] at this

theorem subring_closure_surjection_by_aeval {a : K} (h : a ∈ Subring.closure (Set.range w)) :
    ∃ q : MvPolynomial ι ℤ, aeval w q = a := by
  have h' : a ∈ Algebra.adjoin ℤ (Set.range w) := by rw [Algebra.adjoin_int]; exact h
  rw [Algebra.adjoin_range_eq_range_aeval] at h'
  obtain ⟨q, hq⟩ := h'
  exact ⟨q, hq⟩

theorem invertible_element_has_polynomial_inverse {F : MvPolynomial ι ℤ} (h : unit_in_subring_closure_admissible_structure_main_existence w (aeval w F)) :
    ∃ q : MvPolynomial ι ℤ, ∀ {S : Type} [CommRing S] (x : ι → S), val_in_adjoin w x → aeval x F * aeval x q = 1 := by
  obtain ⟨q, hq⟩ := subring_closure_surjection_by_aeval h.2
  refine ⟨q, fun x hx => ?_⟩
  have := aeval_congruence_transfer_tangent_approximation_valuation_bounds hx (G := F * q) (H := 1) (by rw [map_mul, hq, map_one, mul_inv_cancel₀ h.1])
  simpa using this

end Transfer

theorem det_aeval_commute {ι R S n : Type} [CommRing R] [CommRing S] [Algebra R S] [Fintype n] [DecidableEq n]
    (x : ι → S) (M : n → n → MvPolynomial ι R) :
    aeval x (Matrix.of M).det = (Matrix.of fun i j => aeval x (M i j)).det := by
  rw [AlgHom.map_det]; rfl

theorem finset_sum_reindex_by_map_tangent_approximation_valuation_bounds {E S : Type} [Fintype E] [DecidableEq E] [CommRing S] {g : ℕ} (fr : Fin g → E) (a : Fin g → S)
    (F : E → S) : ∑ e, (∑ j, if fr j = e then a j else 0) * F e = ∑ j, a j * F (fr j) := by
  simp only [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

theorem linear_independence_preserved_by_matrix_transform {K L : Type} [Field K] {g r k : ℕ} (σ : Fin r ⊕ Fin k ≃ Fin g)
    (v : Fin g → L → K) (boolean_component_weight : LinearIndependent K v) (M : Fin r → Fin g → K)
    (hM : ∀ i i', M i (σ (.inl i')) = if i = i' then 1 else 0) (c : K) (hc : c ≠ 0) :
    LinearIndependent K fun i l => c * ∑ j, M i j * v j l := by
  rw [Fintype.linearIndependent_iff] at boolean_component_weight ⊢
  intro a ha i'
  have hsum : ∀ l, ∑ j, (c * ∑ i, a i * M i j) * v j l = ∑ i, a i * (c * ∑ j, M i j * v j l) := fun l => by
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have h1 : ∑ j, (c * ∑ i, a i * M i j) • v j = 0 := by
    funext l
    have := congr_fun ha l
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this ⊢
    rw [hsum l, this]
  have h2 := boolean_component_weight _ h1 (σ (.inl i'))
  simp only [hM, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h2
  exact (mul_eq_zero.1 h2).resolve_left hc

section lambda_data

variable {𝒞 : Cone} {g r k : ℕ} {𝓗 : cone_polynomial_data 𝒞 g} {σ : Fin r ⊕ Fin k ≃ Fin g} {ι K τ : Type} [Field K]
  [DecidableEq τ] {w : ι → K} (Λ : cone_lift_data 𝓗 σ w τ) {S : Type} [CommRing S] {x : ι → S}

include Λ in
theorem aeval_vanishes_on_ideal_at_point (hx : val_in_adjoin w x) : ∀ G ∈ 𝒞.I, aeval (x ∘ Λ.point) G = 0 := fun G hG => by
  rw [← aeval_rename]
  exact hx _ (by rw [aeval_rename]; exact Λ.relations G hG)

theorem tangent_direction_preserved (hx : val_in_adjoin w x) (t : τ) : cone_polynomial_data.busemann_retraction_structure 𝒞 (x ∘ Λ.point) (x ∘ Λ.tangent t) := by
  intro G hG
  have := aeval_congruence_transfer_tangent_approximation_valuation_bounds hx (G := ∑ l, X (Λ.tangent t l) * rename Λ.point (pderiv l G)) (H := 0)
    (by simpa [aeval_rename] using Λ.isTangent t G hG)
  simpa [aeval_rename] using this

theorem vanishing_sum_transfer (hx : val_in_adjoin w x) {a : 𝒞.θ}
    (existence_of_differentiable_determinant_function : ∀ i t e, ∑ j, w (Λ.ν i j) * 𝓗.swap_properties (w ∘ Λ.point) a (w ∘ Λ.tangent t) (Λ.frame j) e = 0)
    (i : Fin r) (t : τ) (e : 𝓗.E) :
    ∑ j, x (Λ.ν i j) * 𝓗.swap_properties (x ∘ Λ.point) a (x ∘ Λ.tangent t) (Λ.frame j) e = 0 := by
  have := aeval_congruence_transfer_tangent_approximation_valuation_bounds hx (G := ∑ j, X (Λ.ν i j) * ∑ c, rename Λ.point (𝓗.R a (Λ.frame j) e c) * X (Λ.tangent t (.inl c)))
    (H := 0) (by simpa [aeval_rename, cone_polynomial_data.swap_properties] using existence_of_differentiable_determinant_function i t e)
  simpa [aeval_rename, cone_polynomial_data.swap_properties] using this

theorem integer_value_preserved (hx : val_in_adjoin w x) {i : ι} {n : ℤ} (h : w i = n) : x i = n := by
  simpa using aeval_congruence_transfer_tangent_approximation_valuation_bounds hx (G := X i) (H := C n) (by simpa using h)

theorem nu_orthogonality (hx : val_in_adjoin w x) (i i' : Fin r) : x (Λ.ν i (σ (.inl i'))) = if i = i' then 1 else 0 := by
  have h := Λ.split i i'
  split_ifs at h ⊢
  · exact_mod_cast integer_value_preserved hx (n := 1) (by simpa using h)
  · exact_mod_cast integer_value_preserved hx (n := 0) (by simpa using h)

theorem target_aeval_identity (hx : val_in_adjoin w x) (q : (Fin g → 𝓗.E) × 𝒞.Φ) :
    x (Λ.target q) = aeval (x ∘ Λ.point) (𝓗.D q.1 * 𝒞.W q.2 ^ r) := by
  rw [← aeval_rename]
  simpa using aeval_congruence_transfer_tangent_approximation_valuation_bounds hx (G := X (Λ.target q)) (H := rename Λ.point (𝓗.D q.1 * 𝒞.W q.2 ^ r))
    (by simpa [aeval_rename] using Λ.target_eq q)

theorem frame_determinant_identity (hx : val_in_adjoin w x) (I : Fin k → 𝓗.E) :
    aeval (x ∘ Λ.point) (𝓗.D Λ.frame) ^ k * x (Λ.u I) = aeval (x ∘ Λ.point) (𝓗.D Λ.frame) *
      (Matrix.of fun i j => Sum.elim (fun i => x ∘ Λ.ν i)
        (fun i => 𝓗.embed_option_sigma (x ∘ Λ.point) Λ.frame (I i)) i (σ j)).det := by
  have key : ∀ {S : Type} [CommRing S] (y : ι → S), aeval y ((rename Λ.point (𝓗.D Λ.frame)) ^ k * X (Λ.u I)) =
      aeval (y ∘ Λ.point) (𝓗.D Λ.frame) ^ k * y (Λ.u I) ∧
      aeval y (rename Λ.point (𝓗.D Λ.frame) * (Matrix.of fun i j => Sum.elim (fun i j => X (Λ.ν i j))
        (fun i j => rename Λ.point (𝓗.D (Function.update Λ.frame j (I i)))) i (σ j)).det) =
      aeval (y ∘ Λ.point) (𝓗.D Λ.frame) * (Matrix.of fun i j => Sum.elim (fun i => y ∘ Λ.ν i)
        (fun i => 𝓗.embed_option_sigma (y ∘ Λ.point) Λ.frame (I i)) i (σ j)).det := by
    intro S _ y
    refine ⟨by simp [aeval_rename], ?_⟩
    rw [map_mul, det_aeval_commute, aeval_rename]
    congr 2
    ext i j
    rcases i with i | i <;> simp [aeval_rename, cone_polynomial_data.embed_option_sigma]
  rw [← (key x).1, ← (key x).2]
  exact aeval_congruence_transfer_tangent_approximation_valuation_bounds hx (by rw [(key w).1, (key w).2]; exact Λ.u_eq I)

end lambda_data

section matrix_data_bundle

variable {𝒞 : Cone} {g r k : ℕ} {𝓗 : cone_polynomial_data 𝒞 g} {σ : Fin r ⊕ Fin k ≃ Fin g} {ι K τ : Type} [Field K]
  [DecidableEq τ] [Fintype τ] {w : ι → K} (Λ : cone_lift_data 𝓗 σ w τ) {p : ℕ} [Fact p.Prime]

theorem frame_discriminant_determinant [CharZero K] (hL : 𝓗.entropy_admissibility) (hopen : 𝓗.is_open_point (w ∘ Λ.point)) {S : Type} [CommRing S] {x : ι → S}
    (hx : val_in_adjoin w x) (E : Fin g → 𝓗.E) :
    aeval (x ∘ Λ.point) (𝓗.D Λ.frame) ^ g * aeval (x ∘ Λ.point) (𝓗.D E) = aeval (x ∘ Λ.point) (𝓗.D Λ.frame) *
      (Matrix.of fun i j => 𝓗.embed_option_sigma (x ∘ Λ.point) Λ.frame (E i) j).det := by
  have key : ∀ {S : Type} [CommRing S] (y : ι → S),
      aeval y (rename Λ.point (𝓗.D Λ.frame) ^ g * rename Λ.point (𝓗.D E)) =
        aeval (y ∘ Λ.point) (𝓗.D Λ.frame) ^ g * aeval (y ∘ Λ.point) (𝓗.D E) ∧
      aeval y (rename Λ.point (𝓗.D Λ.frame) *
        (Matrix.of fun i j => rename Λ.point (𝓗.D (Function.update Λ.frame j (E i)))).det) =
        aeval (y ∘ Λ.point) (𝓗.D Λ.frame) * (Matrix.of fun i j => 𝓗.embed_option_sigma (y ∘ Λ.point) Λ.frame (E i) j).det := by
    intro S _ y
    refine ⟨by simp [aeval_rename], ?_⟩
    rw [map_mul, det_aeval_commute, aeval_rename]
    simp [aeval_rename, cone_polynomial_data.embed_option_sigma]
  rw [← (key x).1, ← (key x).2]
  exact aeval_congruence_transfer_tangent_approximation_valuation_bounds hx (by rw [(key w).1, (key w).2]; exact (hL K _ hopen).1 Λ.frame E)

theorem ideal_membership_transfer_tangent_approximation_valuation_bounds {S : Type} [Field S] {x : ι → S} {δ : MvPolynomial ι ℤ → S}
    (hδ : is_good_delta p (bounded_integral_presentation.kernel_eval_hom w) x δ) :
    is_good_delta p 𝒞.I (x ∘ Λ.point) fun G => δ (rename Λ.point G) := by
  refine ⟨?_, fun G hG => hδ.2 _ ?_⟩
  · have h := hδ.1.comp (rename Λ.point : MvPolynomial _ ℤ →ₐ[ℤ] MvPolynomial ι ℤ).toRingHom
    have e : (aeval (x ∘ Λ.point) : MvPolynomial _ ℤ →ₐ[ℤ] S).toRingHom =
        (aeval x : MvPolynomial ι ℤ →ₐ[ℤ] S).toRingHom.comp (rename Λ.point).toRingHom :=
      RingHom.ext fun G => by simp [aeval_rename]
    rw [e]
    exact h
  · show aeval w (rename Λ.point G) = 0
    rw [aeval_rename]
    exact Λ.relations G hG

def row (P : 𝓗.labeling_data (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (ξ : 𝒞.θ → MvPolynomial ι ℤ) (w_poly : MvPolynomial ι ℤ) (f₀ : 𝒞.Φ)
    (l : P.Label) (i : Fin r) : MvPolynomial ι (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) :=
  MvPolynomial.map (algebraMap ℤ _) w_poly ^ p * ∑ j, X (Λ.ν i j) ^ p * (rename Λ.point (P.const l f₀ (Λ.frame j)) +
    ∑ c, rename Λ.point (P.lin l f₀ (Λ.frame j) c) * MvPolynomial.map (algebraMap ℤ _) (ξ c))

theorem row_aeval_evaluation (P : 𝓗.labeling_data (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (ξ : 𝒞.θ → MvPolynomial ι ℤ) (w_poly : MvPolynomial ι ℤ)
    (f₀ : 𝒞.Φ) (l : P.Label) (i : Fin r) {S : Type} [CommRing S] [Algebra (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S] (x : ι → S) :
    aeval x (row Λ P ξ w_poly f₀ l i) = aeval x w_poly ^ p *
      ∑ j, x (Λ.ν i j) ^ p * P.branch_scalar (x ∘ Λ.point) (fun c => aeval x (ξ c)) l f₀ (Λ.frame j) := by
  simp [row, cone_polynomial_data.labeling_data.branch_scalar, aeval_rename, aeval_map_algebraMap]

theorem row_sum_substitution (P : 𝓗.labeling_data (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (ξ : 𝒞.θ → MvPolynomial ι ℤ) (f₀ : 𝒞.Φ) {a₀ : 𝒞.θ}
    (existence_of_differentiable_determinant_function : ∀ i t e, ∑ j, w (Λ.ν i j) * 𝓗.swap_properties (w ∘ Λ.point) a₀ (w ∘ Λ.tangent t) (Λ.frame j) e = 0)
    {S : Type} [Field S] [Algebra (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S] {x : ι → S} {δ : MvPolynomial ι ℤ → S}
    (hx : val_in_adjoin w x) (analyticity_hyp_2 : P.labeling_properties p (x ∘ Λ.point))
    (hu : IsUnit (x (Λ.point (.inl a₀)) * aeval (x ∘ Λ.point) (𝒞.W f₀ * 𝓗.D Λ.frame)))
    (hξ : ∀ c, δ (X (Λ.point (.inl c))) =
      aeval x (ξ c) + ∑ t, δ (X (Λ.point (.inl (Λ.free t)))) * x (Λ.tangent t (.inl c)) ^ p)
    (l : P.Label) (i : Fin r) :
    ∑ j, x (Λ.ν i j) ^ p * P.branch_scalar (x ∘ Λ.point) (fun c => aeval x (ξ c)) l f₀ (Λ.frame j) =
      ∑ j, x (Λ.ν i j) ^ p * P.branch_scalar (x ∘ Λ.point) (fun c => δ (X (Λ.point (.inl c)))) l f₀ (Λ.frame j) := by
  haveI : CharP S p := charP_of_injective_algebraMap (algebraMap (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S).injective p
  have homogeneous_lift_valuation_coefficient_matrix_encoding : ∀ t, ∑ j, x (Λ.ν i j) ^ p *
      ∑ c, aeval (x ∘ Λ.point) (P.lin l f₀ (Λ.frame j) c) * x (Λ.tangent t (.inl c)) ^ p = 0 := by
    intro t
    have h := analyticity_hyp_2.flat (x ∘ Λ.tangent t) (tangent_direction_preserved Λ hx t) a₀ f₀ Λ.frame hu
      (fun e => ∑ j, if Λ.frame j = e then x (Λ.ν i j) else 0)
      (fun e' => by rw [finset_sum_reindex_by_map_tangent_approximation_valuation_bounds]; exact vanishing_sum_transfer Λ hx existence_of_differentiable_determinant_function i t e') l
    have hz : ∀ e, (∑ j, if Λ.frame j = e then x (Λ.ν i j) else 0) ^ p =
        ∑ j, if Λ.frame j = e then x (Λ.ν i j) ^ p else 0 := fun e => by
      rw [sum_pow_char]
      exact Finset.sum_congr rfl fun j _ => by
        split_ifs
        · rfl
        · exact zero_pow (Fact.out : p.Prime).ne_zero
    simp only [hz, mul_assoc, ← Finset.mul_sum] at h
    rw [finset_sum_reindex_by_map_tangent_approximation_valuation_bounds] at h
    exact h
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∑ j, x (Λ.ν i j) ^ p * ∑ c, aeval (x ∘ Λ.point) (P.lin l f₀ (Λ.frame j) c) *
      ∑ t, δ (X (Λ.point (.inl (Λ.free t)))) * x (Λ.tangent t (.inl c)) ^ p = 0 := by
    have e : ∀ j, x (Λ.ν i j) ^ p * ∑ c, aeval (x ∘ Λ.point) (P.lin l f₀ (Λ.frame j) c) *
        ∑ t, δ (X (Λ.point (.inl (Λ.free t)))) * x (Λ.tangent t (.inl c)) ^ p =
        ∑ t, δ (X (Λ.point (.inl (Λ.free t)))) * (x (Λ.ν i j) ^ p *
          ∑ c, aeval (x ∘ Λ.point) (P.lin l f₀ (Λ.frame j) c) * x (Λ.tangent t (.inl c)) ^ p) := fun j => by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    simp only [e]
    rw [Finset.sum_comm]
    simp [← Finset.mul_sum, homogeneous_lift_valuation_coefficient_matrix_encoding]
  rw [show (fun c => δ (X (Λ.point (.inl c)))) = fun c => aeval x (ξ c) +
      ∑ t, δ (X (Λ.point (.inl (Λ.free t)))) * x (Λ.tangent t (.inl c)) ^ p from funext hξ]
  simp only [cone_polynomial_data.labeling_data.branch_scalar, mul_add, Finset.sum_add_distrib]
  rw [house_zero_eq_zero_house_function_and_theta_polynomials, add_zero]

end matrix_data_bundle

theorem valuation_determinant_bound_tangent_approximation_valuation_bounds_2 (hB : equiv_extension_determinant_factorization) {S : Type} [Field S] (O : ValuationSubring S) {r k g : ℕ}
    (σ : Fin r ⊕ Fin k ≃ Fin g) {sum_type_with_bool_pair search_witness : Type} (p : ℕ) [Fact p.Prime] [CharP S p] (V canonical_lift : sum_type_with_bool_pair → search_witness → S)
    (fr E : Fin g → search_witness) (nu : Fin r → Fin g → S) (coord : search_witness → Fin g → S) (U : (Fin k → search_witness) → S)
    (W₀ def_bounded_approximation_arrays_2 source_index_type D₀ h_source h_triple_4 T β : S) (col : Fin r → sum_type_with_bool_pair) (quadratic_fourier_condition : Fin r → Fin r → S)
    (hW : W₀ * source_index_type = 1) (hD : D₀ * h_source = 1) (h_shift_degree_eq : ∀ l e, def_bounded_approximation_arrays_2 ^ p * V l e = W₀ ^ p * canonical_lift l e)
    (hR : ∀ i i', quadratic_fourier_condition i i' = source_index_type ^ p * ∑ j, nu i j ^ p * V (col i') (fr j))
    (h_indep_16 : ∀ l e, D₀ ^ p * canonical_lift l e = ∑ j, coord e j ^ p * canonical_lift l (fr j))
    (homogeneous_poly_eval_bound_galois_valuation_analytic_structure : ∀ l e, O.valuation (canonical_lift l e) ≤ O.valuation β)
    (analyticity_hyp_2 : D₀ ^ g * h_triple_4 = D₀ * (Matrix.of fun i j => coord (E i) j).det)
    (hu : ∀ I, D₀ ^ k * U I = D₀ * (Matrix.of fun i j => Sum.elim nu (fun i => coord (I i)) i (σ j)).det)
    (hT : T = h_triple_4 * def_bounded_approximation_arrays_2 ^ r) :
    ∃ I : Fin k → search_witness, O.valuation ((Matrix.of quadratic_fourier_condition).det * T ^ p) ≤ O.valuation (U I ^ p * β ^ r) := by
  have hWp : (W₀ * source_index_type) ^ p = 1 := by rw [hW, one_pow]
  have h_prime_2 : (D₀ * h_source) ^ p = 1 := by rw [hD, one_pow]
  have h_valuation_bound_6 : (D₀ * h_source) ^ g = 1 := by rw [hD, one_pow]
  have mul_ineq : (D₀ * h_source) ^ k = 1 := by rw [hD, one_pow]
  have h_basis_ext : ∀ l e, source_index_type ^ p * def_bounded_approximation_arrays_2 ^ p * V l e = canonical_lift l e := fun l e => by
    linear_combination source_index_type ^ p * h_shift_degree_eq l e + canonical_lift l e * hWp
  have frob : ∀ {n : Type} [Fintype n] [DecidableEq n] (M : n → n → S),
      (Matrix.of fun i j => M i j ^ p).det = (Matrix.of M).det ^ p := fun M => by
    calc (Matrix.of fun i j => M i j ^ p).det = ((frobenius S p).mapMatrix (Matrix.of M)).det := by
          congr 1
      _ = frobenius S p (Matrix.of M).det := (RingHom.map_det _ _).symm
      _ = _ := frobenius_def _ _
  let A : Fin r → Fin g → S := fun i j => canonical_lift (col i) (fr j)
  let ν' : Fin r → Fin g → S := fun i j => nu i j ^ p
  let h : Fin g → Fin g → S := fun j' j => (h_source * coord (E j') j) ^ p
  have h_remaining_9 : ∀ i e, A i ⬝ᵥ h e = canonical_lift (col i) (E e) := by
    intro i e
    simp only [A, h, dotProduct, mul_pow]
    have := h_indep_16 (col i) (E e)
    calc ∑ j, canonical_lift (col i) (fr j) * (h_source ^ p * coord (E e) j ^ p) =
          h_source ^ p * ∑ j, coord (E e) j ^ p * canonical_lift (col i) (fr j) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = canonical_lift (col i) (E e) := by rw [← this]; linear_combination canonical_lift (col i) (E e) * h_prime_2
  obtain ⟨E₂, h_prob_indep_bound⟩ := hB S O r k g σ ν' A h β fun i e => by rw [h_remaining_9]; exact homogeneous_poly_eval_bound_galois_valuation_analytic_structure _ _
  refine ⟨E ∘ E₂, ?_⟩
  have h_det_eq_product : (Matrix.of h).det = (h_source * h_triple_4) ^ p := by
    rw [show Matrix.of h = Matrix.of fun j' j => (h_source * coord (E j') j) ^ p from rfl, frob]
    congr 1
    have := det_mul_column (fun _ : Fin g => h_source) (Matrix.of fun i j => coord (E i) j)
    simp only [of_apply] at this
    rw [this, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    linear_combination (-h_source ^ (g + 1)) * analyticity_hyp_2 - h_source ^ g * (Matrix.of fun i j => coord (E i) j).det * hD +
      h_source * h_triple_4 * h_valuation_bound_6
  have det_elim_matrix : (Matrix.of fun i j => Sum.elim ν' (h ∘ E₂) i (σ j)).det = (h_source * U (E ∘ E₂)) ^ p := by
    have e1 : (Matrix.of fun i j => Sum.elim ν' (h ∘ E₂) i (σ j)) = Matrix.of fun i j =>
        (Sum.elim (fun _ => (1 : S)) (fun _ => h_source) i *
          Sum.elim nu (fun i => coord ((E ∘ E₂) i)) i (σ j)) ^ p := by
      ext i j; rcases i with i | i <;> simp [ν', h]
    rw [e1, frob]
    congr 1
    have := det_mul_column (Sum.elim (fun _ => (1 : S)) (fun _ : Fin k => h_source))
      (Matrix.of fun i j => Sum.elim nu (fun i => coord ((E ∘ E₂) i)) i (σ j))
    simp only [of_apply] at this
    rw [this, Fintype.prod_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, Finset.prod_const_one, one_mul, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    linear_combination (-h_source ^ (k + 1)) * hu (E ∘ E₂) -
      h_source ^ k * (Matrix.of fun i j => Sum.elim nu (fun i => coord ((E ∘ E₂) i)) i (σ j)).det * hD +
      h_source * U (E ∘ E₂) * mul_ineq
  have hN : (def_bounded_approximation_arrays_2 ^ p) ^ r * (Matrix.of quadratic_fourier_condition).det = (Matrix.of fun i i' => A i ⬝ᵥ ν' i').det := by
    rw [← det_transpose (Matrix.of fun i i' => A i ⬝ᵥ ν' i')]
    have := det_mul_column (fun _ : Fin r => def_bounded_approximation_arrays_2 ^ p) (Matrix.of quadratic_fourier_condition)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this
    rw [← this]
    congr 1
    ext i i'
    simp only [of_apply, transpose_apply, hR, A, ν', dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [← h_basis_ext]; ring
  have lhs : (Matrix.of quadratic_fourier_condition).det * T ^ p =
      D₀ ^ p * ((Matrix.of h).det * (Matrix.of fun i i' => A i ⬝ᵥ ν' i').det) := by
    rw [h_det_eq_product, ← hN, hT]
    linear_combination (-((def_bounded_approximation_arrays_2 ^ p) ^ r * (Matrix.of quadratic_fourier_condition).det * h_triple_4 ^ p)) * h_prime_2
  have rhs : U (E ∘ E₂) ^ p * β ^ r =
      D₀ ^ p * (β ^ r * (Matrix.of fun i j => Sum.elim ν' (h ∘ E₂) i (σ j)).det) := by
    rw [det_elim_matrix]
    linear_combination (-(U (E ∘ E₂) ^ p * β ^ r)) * h_prime_2
  rw [lhs, rhs, map_mul, map_mul]
  exact mul_le_mul' le_rfl h_prob_indep_bound

theorem main_result_internal (hA : theta_spanning_condition) (hB : equiv_extension_determinant_factorization) (hK : p_adic_valuation_bound_tangent_approximation_valuation_bounds) (hC : valuation_subring_evaluation)
    (hM : padic_norm_integrality) (hN : linear_independent_column_existence) : implies_cone_lift_height_bound := by
  intro left_kernel_of_one_minus_eps 𝒞 g r k b s 𝓗 σ ι K τ _ _ _ _ w Λ hL hcol p _ hp d z hz
  obtain ⟨P, hwt, h_closed_bound, hrank⟩ := hcol p hp
  obtain ⟨ξ, hξ⟩ := hA left_kernel_of_one_minus_eps 𝒞 g r k 𝓗 σ ι K τ w Λ p
  obtain ⟨a₀, ha₀, existence_of_differentiable_determinant_function⟩ := Λ.kernel
  obtain ⟨α, f₀, hunit⟩ := Λ.units
  rw [← aeval_rename] at hunit
  obtain ⟨q, hq⟩ := invertible_element_has_polynomial_inverse hunit
  have hq' : ∀ {S : Type} [CommRing S] (x : ι → S), val_in_adjoin w x →
      aeval (x ∘ Λ.point) (𝓗.U α) * aeval (x ∘ Λ.point) (𝒞.W f₀) * aeval (x ∘ Λ.point) (𝓗.D Λ.frame) *
        aeval x q = 1 := by
    intro S _ x hx
    have h := hq x hx
    simp only [map_mul, aeval_rename] at h
    exact h
  obtain ⟨w_poly, hW⟩ : ∃ artin_schreier_polynomial_weighted_homogeneity_frobenius_approximation : MvPolynomial ι ℤ, ∀ {S : Type} [CommRing S] (x : ι → S), val_in_adjoin w x →
      aeval (x ∘ Λ.point) (𝒞.W f₀) * aeval x artin_schreier_polynomial_weighted_homogeneity_frobenius_approximation = 1 :=
    ⟨rename Λ.point (𝓗.U α * 𝓗.D Λ.frame) * q, by
      intro S _ x hx; simp only [map_mul, aeval_rename]; linear_combination hq' x hx⟩
  obtain ⟨h_derivation, hD⟩ : ∃ derivation_structure_standard_etale_charts : MvPolynomial ι ℤ, ∀ {S : Type} [CommRing S] (x : ι → S), val_in_adjoin w x →
      aeval (x ∘ Λ.point) (𝓗.D Λ.frame) * aeval x derivation_structure_standard_etale_charts = 1 :=
    ⟨rename Λ.point (𝓗.U α * 𝒞.W f₀) * q, by
      intro S _ x hx; simp only [map_mul, aeval_rename]; linear_combination hq' x hx⟩
  have hopen : ∀ {S : Type} [CommRing S] (x : ι → S), val_in_adjoin w x → 𝓗.is_open_point (x ∘ Λ.point) := by
    intro S _ x hx
    exact ⟨aeval_vanishes_on_ideal_at_point Λ hx, α, IsUnit.of_mul_eq_one
      (aeval (x ∘ Λ.point) (𝒞.W f₀) * aeval (x ∘ Λ.point) (𝓗.D Λ.frame) * aeval x q)
      (by linear_combination hq' x hx)⟩
  have is_open_point_2 : 𝓗.is_open_point (w ∘ Λ.point) := hopen w fun _ h => h
  have kernel_nonzero : ∀ j, aeval (z j ∘ Λ.point) (𝒞.W f₀ * 𝓗.D Λ.frame) ≠ 0 := by
    intro j h0
    have h1 := hq' (z j) (hz j)
    rw [map_mul] at h0
    have h2 : aeval (z j ∘ Λ.point) (𝓗.U α) * aeval (z j ∘ Λ.point) (𝒞.W f₀) * aeval (z j ∘ Λ.point) (𝓗.D Λ.frame) *
        aeval (z j) q = 0 := by
      linear_combination (aeval (z j ∘ Λ.point) (𝓗.U α) * aeval (z j) q) * h0
    exact one_ne_zero (h1.symm.trans h2)
  have hli : ∀ j, LinearIndependent (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun i l => aeval (z j) (row Λ P ξ w_poly f₀ l i) := by
    intro j
    have h := linear_independence_preserved_by_matrix_transform σ _
      (hrank (z j ∘ Λ.point) (hopen _ (hz j)) f₀ Λ.frame (kernel_nonzero j) fun c => aeval (z j) (ξ c))
      (fun i j' => z j (Λ.ν i j') ^ p)
      (fun i i' => by
        simp only [nu_orthogonality Λ (hz j)]
        split_ifs <;> simp [(Fact.out : p.Prime).ne_zero])
      (aeval (z j) w_poly ^ p) (pow_ne_zero _ (right_ne_zero_of_mul_eq_one (hW (z j) (hz j))))
    convert h using 1
    funext i l
    exact row_aeval_evaluation Λ P ξ w_poly f₀ l i (z j)
  choose col hcol using fun j => hN _ _ r _ (hli j)
  have heval : ∀ j (F : MvPolynomial ι (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)), eval (z j) F = aeval (z j) F := fun j F => rfl
  obtain ⟨lam, is_homogeneous_3⟩ := hM _ ι d (fun j => (Matrix.of fun i i' => row Λ P ξ w_poly f₀ (col j i') i).det) z
    fun j => by rw [heval, det_aeval_commute]; exact hcol j
  refine ⟨∑ j', C (lam j') * (Matrix.of fun i i' => row Λ P ξ w_poly f₀ (col j' i') i).det,
    fun j => by rw [← heval]; exact is_homogeneous_3 j, ?_⟩
  intro S _ _ O x δ a hx hδ hint diagonal_torus_element_root_group_frobenius
  obtain ⟨E, f⟩ := diagonal_torus_element_root_group_frobenius
  haveI : CharP S p := charP_of_injective_algebraMap (algebraMap (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S).injective p
  have h_sum_eq_9 := ideal_membership_transfer_tangent_approximation_valuation_bounds Λ hδ
  have analyticity_hyp_2 := h_closed_bound S (x ∘ Λ.point) (hopen x hx)
  have h_equiv_condition := hξ S x δ (CharP.cast_eq_zero S p) hx hδ
  have hu : IsUnit (x (Λ.point (.inl a₀)) * aeval (x ∘ Λ.point) (𝒞.W f₀ * 𝓗.D Λ.frame)) := by
    rw [integer_value_preserved hx (n := 1) (by simpa using ha₀)]
    refine IsUnit.of_mul_eq_one (aeval (x ∘ Λ.point) (𝓗.U α) * aeval x q) ?_
    simp only [map_mul, Int.cast_one, one_mul]
    linear_combination hq' x hx
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure := hC 𝒞 g 𝓗 b p P hwt S O (x ∘ Λ.point) (fun c => δ (X (Λ.point (.inl c)))) a (aeval_vanishes_on_ideal_at_point Λ hx)
    analyticity_hyp_2.euler hint
  have key : ∀ j, ∃ I : Fin k → 𝓗.E, O.valuation
      ((Matrix.of fun i i' => aeval x (row Λ P ξ w_poly f₀ (col j i') i)).det * x (Λ.target (E, f)) ^ p) ≤
      O.valuation (x (Λ.u I) ^ p * (x (Λ.point (.inl a)) ^ (p * (𝒞.k₁ + 1) + b)) ^ r) := fun j =>
    valuation_determinant_bound_tangent_approximation_valuation_bounds_2 hB O σ p
      (fun l e => P.branch_scalar (x ∘ Λ.point) (fun c => δ (X (Λ.point (.inl c)))) l f₀ e)
      (fun l e => P.branch_scalar (x ∘ Λ.point) (fun c => δ (X (Λ.point (.inl c)))) l f e)
      Λ.frame E (fun i j => x (Λ.ν i j)) (𝓗.embed_option_sigma (x ∘ Λ.point) Λ.frame) (fun I => x (Λ.u I))
      (aeval (x ∘ Λ.point) (𝒞.W f₀)) (aeval (x ∘ Λ.point) (𝒞.W f)) (aeval x w_poly)
      (aeval (x ∘ Λ.point) (𝓗.D Λ.frame)) (aeval x h_derivation) (aeval (x ∘ Λ.point) (𝓗.D E)) (x (Λ.target (E, f)))
      (x (Λ.point (.inl a)) ^ (p * (𝒞.k₁ + 1) + b)) (col j)
      (fun i i' => aeval x (row Λ P ξ w_poly f₀ (col j i') i)) (hW x hx) (hD x hx)
      (fun l e => by simpa only [rename_X] using analyticity_hyp_2.cross _ h_sum_eq_9 l f₀ f e)
      (fun i i' => by rw [row_aeval_evaluation, row_sum_substitution Λ P ξ f₀ existence_of_differentiable_determinant_function hx analyticity_hyp_2 hu h_equiv_condition])
      (fun l e => analyticity_hyp_2.cramer _ l f e Λ.frame) (fun l e => homogeneous_poly_eval_bound_galois_valuation_analytic_structure l f e) (frame_discriminant_determinant Λ hL is_open_point_2 hx E)
      (frame_determinant_identity Λ hx) (by rw [target_aeval_identity Λ hx]; simp)
  choose I hI using key
  have hβ : (x (Λ.point (.inl a)) ^ (p * (𝒞.k₁ + 1) + b)) ^ r =
      x (Λ.point (.inl a)) ^ (p * (r * (𝒞.k₁ + 1)) + r * b) := by
    rw [← pow_mul]; congr 1; ring
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    exact ⟨Λ.frame ∘ σ ∘ .inr, by simp⟩
  · obtain ⟨j₀, -, sieve_bound⟩ := Finset.exists_max_image Finset.univ
      (fun j => O.valuation (x (Λ.u (I j)) ^ p * (x (Λ.point (.inl a)) ^ (p * (𝒞.k₁ + 1) + b)) ^ r))
      ⟨⟨0, hd⟩, Finset.mem_univ _⟩
    refine ⟨I j₀, ?_⟩
    simp only [Function.comp_apply, ← hβ]
    rw [map_sum, Finset.sum_mul]
    refine Valuation.map_sum_le _ fun j _ => ?_
    rw [map_mul (aeval x), aeval_C, mul_assoc, Valuation.map_mul, det_aeval_commute]
    calc _ ≤ 1 * O.valuation (x (Λ.u (I j)) ^ p * (x (Λ.point (.inl a)) ^ (p * (𝒞.k₁ + 1) + b)) ^ r) :=
          mul_le_mul' (hK p S O (lam j)) (hI j)
      _ ≤ _ := by rw [one_mul]; exact sieve_bound j (Finset.mem_univ _)

end bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data.tangent_approximation_valuation_bounds

namespace bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data

public theorem main_public_theorem : implies_cone_lift_height_bound :=
  tangent_approximation_valuation_bounds.main_result_internal tangent_approximation_valuation_bounds.tangent_approximation_property_main tangent_approximation_valuation_bounds.valuation_determinant_bound_main tangent_approximation_valuation_bounds.p_adic_valuation_bound_theorem
    tangent_approximation_valuation_bounds.weighted_homogeneous_valuation_bound_theorem tangent_approximation_valuation_bounds.multivariate_polynomial_negative_sum_product tangent_approximation_valuation_bounds.linear_independent_column_existence_alias

end bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data
