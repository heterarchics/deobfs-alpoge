module
public import Proofs.modified_derivative_jacobian
public import Proofs.polynomial_split_coefficients

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.four_distinct_indices
open MvPolynomial NumberField diophantine_approximation_height_bounds bounded_height_framework.V.algebraic_independence_bounding
open bounded_height_framework.V.height_bound_framework_2.recursive_height_bound_chain (subst extension_field_existence)

namespace polynomial_eval_vanishing_transfer

theorem eval_subst_aeval_commute {γ ι S : Type} [CommRing S] [Algebra ℚ S] (c : γ → ℚ) (t : ι → S)
    (f : MvPolynomial (γ ⊕ ι) ℤ) : eval_at_derivation (algebraMap ℚ S ∘ c) t f = aeval t (subst c f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [eval_at_derivation, subst]
  | add p q hp hq => simp only [subst, map_add] at *; rw [hp, hq]
  | mul_X p k hp =>
    rcases k with k | k <;> simp [eval_at_derivation, subst] at hp ⊢ <;> rw [hp]

theorem eval_vanishes_transfer {γ ι K S : Type} [Field K] [Algebra ℚ K] [CommRing S] [Algebra ℚ S] (c : γ → ℚ)
    {T : ι → K} (hT : AlgebraicIndependent ℚ T) (t : ι → S) {f : MvPolynomial (γ ⊕ ι) ℤ}
    (hf : eval_at_derivation (algebraMap ℚ K ∘ c) T f = 0) : eval_at_derivation (algebraMap ℚ S ∘ c) t f = 0 := by
  rw [eval_subst_aeval_commute] at hf ⊢
  rw [hT.eq_zero_of_aeval_eq_zero _ hf, map_zero]

theorem poly_eval_vanishes_from_coeffs {γ ι S : Type} [CommRing S] (c : γ → S) (t : ι → S) (θ : S)
    (P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) (h : ∀ k, eval_at_derivation c t (P.coeff k) = 0) : poly_eval_via_split_hom c t θ P = 0 := by
  rw [poly_eval_via_split_hom, Polynomial.eval₂_eq_sum_range]
  exact Finset.sum_eq_zero fun k _ => by rw [h k, zero_mul]

theorem poly_eval_divisibility_transfer {γ ι K S : Type} [Field K] [Algebra ℚ K] [CommRing S] [Algebra ℚ S] (c : γ → ℚ)
    {T : ι → K} {ϑ : K} {W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)} (hT : AlgebraicIndependent ℚ T) (hW : W.Monic)
    (exists_orthogonal_nilpotent_element : bounded_height_framework.V.integral_over_ideal.separable_polynomial_condition (algebraMap ℚ K ∘ c) T ϑ W) (h_w_nonneg : poly_eval_via_split_hom (algebraMap ℚ K ∘ c) T ϑ W = 0)
    {P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)} (hP : poly_eval_via_split_hom (algebraMap ℚ K ∘ c) T ϑ P = 0) (t : ι → S) (θ : S)
    (hθ : poly_eval_via_split_hom (algebraMap ℚ S ∘ c) t θ W = 0) : poly_eval_via_split_hom (algebraMap ℚ S ∘ c) t θ P = 0 := by
  have hsplit := Polynomial.modByMonic_add_div P W
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ {R : Type} [CommRing R] (c' : γ → R) (t' : ι → R) (θ' : R), poly_eval_via_split_hom c' t' θ' W = 0 →
      poly_eval_via_split_hom c' t' θ' P = poly_eval_via_split_hom c' t' θ' (P %ₘ W) := by
    intro R _ c' t' θ' h0
    conv_lhs => rw [← hsplit]
    simp only [poly_eval_via_split_hom, Polynomial.eval₂_add, Polynomial.eval₂_mul] at h0 ⊢
    rw [h0, zero_mul, add_zero]
  have hR := exists_orthogonal_nilpotent_element (P %ₘ W) (Polynomial.degree_modByMonic_lt _ hW) (by rw [← homogeneous_form_eval_diophantine_approximation_main_2 _ _ _ h_w_nonneg]; exact hP)
  rw [homogeneous_form_eval_diophantine_approximation_main_2 _ _ _ hθ]
  exact poly_eval_vanishes_from_coeffs _ _ _ _ fun k => eval_vanishes_transfer c hT t (hR k)

theorem subst_total_degree_bound {γ ι F : Type} [CommRing F] (c : γ → F) (q : MvPolynomial (γ ⊕ ι) ℤ) :
    (subst c q).totalDegree ≤ q.totalDegree := by
  have hf : ∀ i, (Sum.elim (fun k => C (c k)) X i : MvPolynomial ι F).totalDegree ≤ 1 := by
    rintro (k | k)
    · simp
    · exact (totalDegree_monomial_le _ _).trans (by simp)
  unfold subst
  conv_lhs => rw [q.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  rw [aeval_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [show (algebraMap ℤ (MvPolynomial ι F)) (q.coeff m) = C ((q.coeff m : F)) by simp, totalDegree_C, zero_add,
    Finsupp.prod]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc ∑ i ∈ m.support, (Sum.elim (fun k => C (c k)) X i ^ m i : MvPolynomial ι F).totalDegree
      ≤ ∑ i ∈ m.support, m i := Finset.sum_le_sum fun i _ =>
        (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (m i) (hf i))
    _ = m.degree := rfl
    _ ≤ q.totalDegree := le_totalDegree hm

open bounded_height_framework.V.height_bound_framework_2.recursive_height_bound_chain.polynomial_coefficient_bounds_2 in
theorem height_bound_from_vanishing_polynomial_eval_vanishing_transfer {γ K : Type} {s : ℕ} [Fintype γ] [Field K] [Algebra ℚ K] {G : ℕ → ℕ} (hQ : height_bound_from_witness G)
    (c : γ → ℚ) {T : Fin s → K} {q : MvPolynomial (γ ⊕ Fin s) ℤ} {N : ℕ} (hq : main_estimates_and_descent N q)
    (hgen : eval_at_derivation (algebraMap ℚ K ∘ c) T q ≠ 0) {t : Fin s → ℚ} (hz : eval_at_derivation c t q = 0) :
    height_bound_exists_diophantine_approximation_framework_2 N (G N * (1 + ∑ k, ht (c k))) t := by
  refine ⟨subst c q, fun h => hgen ?_, (subst_total_degree_bound c q).trans hq.1, fun α => ?_, ?_⟩
  · rw [eval_subst_aeval_commute, h, map_zero]
  · rw [subst_coeff_eq_aeval_coeff_height_degree_bounds_2]
    refine hQ N ℚ γ c _ ⟨_, 1, split_coeff_preserves hq α, ?_, by simp, by simp⟩
    exact ⟨by simp, by simp; exact Nat.one_le_two_pow⟩
  · have := eval_subst_aeval_commute (S := ℚ) c t q
    rw [← hz, ← MvPolynomial.coe_aeval_eq_eval]
    exact this.symm

def polynomial_of_mvar_eval {γ ι : Type} {s : ℕ} (B : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ))
    (A : ι → Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) (f : MvPolynomial ι ℤ) :
    Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ) :=
  ∑ α ∈ f.support, Polynomial.C (MvPolynomial.C (f.coeff α)) * (∏ l ∈ α.support, A l ^ α l) *
    B ^ (f.totalDegree - α.degree)

theorem eval_auxiliary_polynomial_identity {γ ι S : Type} {s : ℕ} [Field S] (c : γ → S) (t : Fin s → S) (θ : S)
    (B : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) (A : ι → Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ))
    (f : MvPolynomial ι ℤ) (hB : poly_eval_via_split_hom c t θ B ≠ 0) :
    poly_eval_via_split_hom c t θ (polynomial_of_mvar_eval B A f) =
      poly_eval_via_split_hom c t θ B ^ f.totalDegree * aeval (fun l => poly_eval_via_split_hom c t θ (A l) / poly_eval_via_split_hom c t θ B) f := by
  simp only [polynomial_of_mvar_eval, poly_eval_via_split_hom, Polynomial.eval₂_finsetSum, aeval_def, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  have hle : α.degree ≤ f.totalDegree := le_totalDegree hα
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_finsetProd,
    div_pow, Finset.prod_div_distrib]
  simp only [poly_eval_via_split_hom] at hB
  rw [pow_sub₀ _ hB hle]
  simp only [eval_at_derivation, coe_eval₂Hom, eval₂_C]
  simp only [algebraMap_int_eq, eq_intCast]
  field_simp
  rw [Finset.prod_pow_eq_pow_sum]
  change _ = _ / _ ^ α.degree
  ring

theorem main_vanishing_result_polynomial_eval_vanishing_transfer {γ σ K : Type} [Fintype σ] [DecidableEq σ] {s r : ℕ} [Field K] [Algebra ℚ K]
    (𝒮 : structure_quotient_projection_lift γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (c : γ → ℚ) (e : Fin s ↪ σ)
    (x' : σ ⊕ Fin r → K) (threshold_val : K) (hT : AlgebraicIndependent ℚ fun j => x' (.inl (e j)))
    (exists_orthogonal_nilpotent_element : bounded_height_framework.V.integral_over_ideal.separable_polynomial_condition (algebraMap ℚ K ∘ c) (fun j => x' (.inl (e j))) threshold_val 𝒮.W)
    (h_w_nonneg : poly_eval_via_split_hom (algebraMap ℚ K ∘ c) (fun j => x' (.inl (e j))) threshold_val 𝒮.W = 0)
    (hB : poly_eval_via_split_hom (algebraMap ℚ K ∘ c) (fun j => x' (.inl (e j))) threshold_val 𝒮.B ≠ 0)
    (hA : ∀ l, poly_eval_via_split_hom (algebraMap ℚ K ∘ c) (fun j => x' (.inl (e j))) threshold_val 𝒮.B * x' l =
      poly_eval_via_split_hom (algebraMap ℚ K ∘ c) (fun j => x' (.inl (e j))) threshold_val (𝒮.A l))
    (hρ : ∀ i, aeval x' (ρ i) = 0) : 𝒮.is_basis_x ρ c e := by
  intro S' _ _ t ϑ hreg
  obtain ⟨hW, -, kernel_nonzero⟩ := hreg
  have hBs : ∀ l, poly_eval_via_split_hom (algebraMap ℚ S' ∘ c) t ϑ 𝒮.B ≠ 0 := fun l h =>
    kernel_nonzero l (by rw [structure_quotient_projection_lift.submodule_finite_support_basis, h, div_zero])
  have hx' : (fun l => poly_eval_via_split_hom (algebraMap ℚ K ∘ c) (fun j => x' (.inl (e j))) threshold_val (𝒮.A l) /
      poly_eval_via_split_hom (algebraMap ℚ K ∘ c) (fun j => x' (.inl (e j))) threshold_val 𝒮.B) = x' := by
    funext l; rw [← hA l, mul_div_cancel_left₀ _ hB]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · have hgen : poly_eval_via_split_hom (algebraMap ℚ K ∘ c) (fun j => x' (.inl (e j))) threshold_val (polynomial_of_mvar_eval 𝒮.B 𝒮.A (ρ i)) = 0 := by
      rw [eval_auxiliary_polynomial_identity _ _ _ _ _ _ hB, hx', hρ i, mul_zero]
    have h := poly_eval_divisibility_transfer c hT 𝒮.monic exists_orthogonal_nilpotent_element h_w_nonneg hgen t ϑ hW
    rw [eval_auxiliary_polynomial_identity _ _ _ _ _ _ (hBs (.inr i))] at h
    exact (mul_eq_zero.1 h).resolve_left (pow_ne_zero _ (hBs (.inr i)))
  · have hgen : poly_eval_via_split_hom (algebraMap ℚ K ∘ c) (fun j => x' (.inl (e j))) threshold_val
        (𝒮.A (.inl (e j)) - 𝒮.B * Polynomial.C (X (.inr j))) = 0 := by
      simp only [poly_eval_via_split_hom, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C] at hA ⊢
      rw [← hA]; simp [eval_at_derivation]
    have h := poly_eval_divisibility_transfer c hT 𝒮.monic exists_orthogonal_nilpotent_element h_w_nonneg hgen t ϑ hW
    simp only [poly_eval_via_split_hom, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C] at h
    rw [structure_quotient_projection_lift.submodule_finite_support_basis, div_eq_iff (hBs (.inl (e j))), poly_eval_via_split_hom, poly_eval_via_split_hom, sub_eq_zero.1 h]
    simp [eval_at_derivation, mul_comm]

theorem aeval_map_eval {γ ι R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (c : γ → R) (t : ι → R)
    (P : MvPolynomial (γ ⊕ ι) ℤ) : f (eval_at_derivation c t P) = eval_at_derivation (f ∘ c) (f ∘ t) P := by
  have h : f.comp (eval_at_derivation c t) = eval_at_derivation (f ∘ c) (f ∘ t) :=
    MvPolynomial.ringHom_ext (fun a => by simp [eval_at_derivation]) (by rintro (k | k) <;> simp [eval_at_derivation])
  exact congrArg (fun φ : MvPolynomial (γ ⊕ ι) ℤ →+* S => φ P) h

theorem map_aeval_poly_commutes {γ ι R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (c : γ → R) (t : ι → R) (θ : R)
    (P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : f (poly_eval_via_split_hom c t θ P) = poly_eval_via_split_hom (f ∘ c) (f ∘ t) (f θ) P := by
  rw [poly_eval_via_split_hom, poly_eval_via_split_hom, Polynomial.hom_eval₂]
  congr 1
  exact RingHom.ext fun P => aeval_map_eval f c t P

theorem subst_commutes_with_pderiv_polynomial_eval_vanishing_transfer {γ ι F : Type} [CommRing F] (c : γ → F) (l : ι) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    subst c (pderiv (.inr l) P) = pderiv l (subst c P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add p q hp hq => simp only [map_add, subst] at *; rw [hp, hq]
  | mul_X p k hp =>
    simp only [subst] at hp
    rcases k with k | k
    · simp [subst, Derivation.leibniz, hp, mul_comm]
    · simp only [subst] at *
      simp only [map_mul, Derivation.leibniz, pderiv_X, smul_eq_mul, aeval_X, Sum.elim_inr]
      by_cases h : k = l
      · subst h; simpa [mul_comm] using hp
      · simpa [h, Ne.symm h, mul_comm] using hp


theorem solution_transfer_across_rings {γ ι K : Type} [Fintype ι] [DecidableEq ι] [Field K] [Algebra ℚ K] (A : Subring K)
    (φ : A →+* ℚ) (c : γ → ℚ) (combined_param : γ → A) (hermitian_matrix_eq : ∀ k, (combined_param k : K) = algebraMap ℚ K (c k)) (hφc : ∀ k, φ (combined_param k) = c k)
    (T : Finset ι) (ρ : ι → MvPolynomial (γ ⊕ ι) ℤ) (xA : ι → A) (x : ι → ℚ) (h_phi_eval_eq : ∀ l, φ (xA l) = x l)
    (house_zero_eq_zero_house_function_and_theta_polynomials : ∀ i ∉ T, aeval (fun l => (xA l : K)) (subst c (ρ i)) = 0)
    (hx : jacobian_nondegeneracy_algebraic_independence_bounding T (fun i => subst c (ρ i)) x) : jacobian_nondegeneracy_algebraic_independence_bounding T (fun i => subst c (ρ i)) fun l => (xA l : K) := by
  classical
  let J : {i // i ∉ T} → {i // i ∉ T} → A := fun i l => eval_at_derivation combined_param xA (pderiv (.inr l.1) (ρ i.1))
  have complex_sign_to_zmod2 : ∀ {S : Type} [Field S] [Algebra ℚ S] (y : ι → S) (i l : ι),
      aeval y (pderiv l (subst c (ρ i))) = eval_at_derivation (algebraMap ℚ S ∘ c) y (pderiv (.inr l) (ρ i)) := by
    intro S _ _ y i l; rw [eval_subst_aeval_commute, subst_commutes_with_pderiv_polynomial_eval_vanishing_transfer]
  have hK : ∀ i l, (A.subtype (J i l) : K) = aeval (fun l => (xA l : K)) (pderiv l.1 (subst c (ρ i.1))) := by
    intro i l
    simp only [J]; rw [complex_sign_to_zmod2, aeval_map_eval]
    have e1 : (A.subtype ∘ combined_param) = algebraMap ℚ K ∘ c := funext hermitian_matrix_eq
    rw [e1]; rfl
  have hQ : ∀ i l, φ (J i l) = aeval x (pderiv l.1 (subst c (ρ i.1))) := by
    intro i l
    simp only [J]; rw [complex_sign_to_zmod2, aeval_map_eval]
    have e1 : (φ ∘ combined_param) = algebraMap ℚ ℚ ∘ c := funext fun k => by simp [hφc k]
    have e2 : (φ ∘ xA) = x := funext h_phi_eval_eq
    rw [e1, e2]
  have hsum : ∀ (v : {i // i ∉ T} → ℚ) (a : ι → ℚ),
      ∑ l, (if h : l ∈ T then 0 else v ⟨l, h⟩) * a l = ∑ l : {i // i ∉ T}, v l * a l := by
    intro v a
    rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ T)]
    rw [Finset.sum_eq_zero (fun i _ => by rw [dite_eq_left i.2, zero_mul]), zero_add]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [dite_eq_right l.2]
  have h_vanishing_implies : ∀ (v : ι → K) (a : ι → K), (∀ l ∈ T, v l = 0) →
      ∑ l, v l * a l = ∑ l : {i // i ∉ T}, v l * a l := by
    intro v a h_intro_88
    rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ T)]
    rw [Finset.sum_eq_zero (fun i _ => by rw [h_intro_88 i i.2, zero_mul]), zero_add]
  have differentiability_of_matrix_determinant : (Matrix.of fun i l => φ (J i l)).det ≠ 0 := by
    intro h0
    obtain ⟨v, boolean_component_weight, h_index_set_def⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    have cons_le_sum_pairs := hx.2 (fun l => if h : l ∈ T then 0 else v ⟨l, h⟩) (fun l hl => by simp [hl]) (fun i hi => by
      rw [hsum]
      have h1 := congrFun h_index_set_def ⟨i, hi⟩
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, hQ, Pi.zero_apply] at h1
      rw [← h1]; exact Finset.sum_congr rfl fun l _ => mul_comm _ _)
    apply boolean_component_weight; funext l
    simpa [dite_eq_right l.2] using congrFun cons_le_sum_pairs l.1
  have det_ne_zero_3 : (Matrix.of fun i l => (J i l : K)).det ≠ 0 := by
    have e : (Matrix.of fun i l => (J i l : K)).det = A.subtype (Matrix.of J).det := by
      rw [RingHom.map_det]; rfl
    have e' : φ (Matrix.of J).det = (Matrix.of fun i l => φ (J i l)).det := by
      rw [RingHom.map_det]; rfl
    rw [e]; intro h0; apply differentiability_of_matrix_determinant; rw [← e']
    have : (Matrix.of J).det = 0 := Subtype.ext (by simpa using h0)
    rw [this, map_zero]
  refine ⟨house_zero_eq_zero_house_function_and_theta_polynomials, fun v h_intro_88 boolean_component_weight => ?_⟩
  have hw := Matrix.eq_zero_of_mulVec_eq_zero det_ne_zero_3 (v := fun l : {i // i ∉ T} => v l) (funext fun i => by
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
    have h1 := boolean_component_weight i.1 i.2
    rw [h_vanishing_implies v _ h_intro_88] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mul_comm, ← hK]; rfl)
  funext l
  by_cases hl : l ∈ T
  · exact h_intro_88 l hl
  · exact congrFun hw ⟨l, hl⟩

end polynomial_eval_vanishing_transfer
end bounded_height_framework.V.four_distinct_indices
