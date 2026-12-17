module
public import Proofs.derivation_extension_schinzel

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.sub_equiv_mapped_inductive.option_equiv_substitution.partial_derivative_expansion
open MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.four_distinct_indices
open Fintype (card)

section Linear
variable {γ σ S : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] [Field S] {s r : ℕ} (𝒮 : structure_quotient_projection_lift γ s (σ ⊕ Fin r))
  (c : γ → S) (t : Fin s → S) (ϑ : S)

omit [Fintype σ] [DecidableEq σ] in
theorem linear_in_finite_part (l : σ ⊕ Fin r) :
    ∃ β : γ ⊕ Fin s → S, ∀ z, 𝒮.partial_derivative_log_ratio c t ϑ z l = ∑ m, z m * β m := by
  let e := fun (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) m =>
    poly_eval_via_split_hom c t ϑ (h.sum fun n b => Polynomial.monomial n (pderiv m b))
  let w := poly_eval_via_split_hom c t ϑ (Polynomial.derivative 𝒮.W)
  refine ⟨fun m => (e (𝒮.A l) m - poly_eval_via_split_hom c t ϑ (Polynomial.derivative (𝒮.A l)) * e 𝒮.W m / w) /
      poly_eval_via_split_hom c t ϑ (𝒮.A l) - (e 𝒮.B m - poly_eval_via_split_hom c t ϑ (Polynomial.derivative 𝒮.B) * e 𝒮.W m / w) /
      poly_eval_via_split_hom c t ϑ 𝒮.B, fun z => ?_⟩
  simp only [structure_quotient_projection_lift.partial_derivative_log_ratio, structure_quotient_projection_lift.sc_bound_coefficient, Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [e, w]
  ring

omit [Fintype σ] [DecidableEq σ] in
theorem difference_in_finite_part (z : γ → S) (y y' : Fin s → S) (l : σ ⊕ Fin r) :
    𝒮.partial_derivative_log_ratio c t ϑ (Sum.elim z y) l - 𝒮.partial_derivative_log_ratio c t ϑ (Sum.elim z y') l =
      ∑ j, (y j - y' j) * 𝒮.partial_derivative_log_ratio c t ϑ (Sum.elim 0 (Pi.single j 1)) l := by
  obtain ⟨β, hβ⟩ := linear_in_finite_part 𝒮 c t ϑ l
  simp only [hβ, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_mul,
    Finset.sum_const_zero, zero_add]
  rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single j (fun i _ hij => by simp [hij]) (by simp)]
  simp only [Pi.single_eq_same, one_mul]
  ring

omit [Fintype σ] [DecidableEq σ] in
theorem determinant_expansion_step (I : Fin s → σ ⊕ Fin r) (z : γ → S) (y y' : Fin s → S) (l : σ ⊕ Fin r) :
    𝒮.partial_derivative_log_ratio c t ϑ (Sum.elim z y) l * 𝒮.next_lead_determinant c t ϑ I -
        ∑ i, 𝒮.partial_derivative_log_ratio c t ϑ (Sum.elim z y) (I i) * 𝒮.next_lead_determinant c t ϑ (Function.update I i l) =
      𝒮.partial_derivative_log_ratio c t ϑ (Sum.elim z y') l * 𝒮.next_lead_determinant c t ϑ I -
        ∑ i, 𝒮.partial_derivative_log_ratio c t ϑ (Sum.elim z y') (I i) * 𝒮.next_lead_determinant c t ϑ (Function.update I i l) := by
  classical
  set T : Fin s → σ ⊕ Fin r → S := fun j l => 𝒮.partial_derivative_log_ratio c t ϑ (Sum.elim 0 (Pi.single j 1)) l with hT
  set M : Matrix (Fin s) (Fin s) S := Matrix.of fun j i => T j (I i) with hM
  have h_det_formula : 𝒮.next_lead_determinant c t ϑ I = M.det := rfl
  have h_update_col : ∀ i, 𝒮.next_lead_determinant c t ϑ (Function.update I i l) = (M.updateCol i fun j => T j l).det := by
    intro i
    unfold structure_quotient_projection_lift.next_lead_determinant
    congr 1
    ext j i'
    by_cases h : i' = i
    · subst h; simp [M, T]
    · simp [M, T, h, Function.update_apply]
  have h_basis_ext : ∀ j, ∑ i, M j i * (M.updateCol i fun j => T j l).det = T j l * M.det := by
    intro j
    have := congr_fun (Matrix.mulVec_cramer M fun j => T j l) j
    simp only [Matrix.mulVec, dotProduct, Matrix.cramer_apply, Pi.smul_apply, smul_eq_mul] at this
    rw [this, mul_comm]
  have hd : ∀ l', 𝒮.partial_derivative_log_ratio c t ϑ (Sum.elim z y) l' =
      𝒮.partial_derivative_log_ratio c t ϑ (Sum.elim z y') l' + ∑ j, (y j - y' j) * T j l' := by
    intro l'
    rw [← difference_in_finite_part 𝒮 c t ϑ z y y' l']
    ring
  simp_rw [h_update_col, h_det_formula, hd]
  have hsum : ∑ i, (∑ j, (y j - y' j) * T j (I i)) * (M.updateCol i fun j => T j l).det =
      ∑ j, (y j - y' j) * (T j l * M.det) := by
    simp_rw [← h_basis_ext, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    simp only [M, Matrix.of_apply]
    ring
  simp_rw [add_mul, Finset.sum_add_distrib, hsum, Finset.sum_mul]
  simp_rw [mul_assoc]
  ring

omit [Fintype σ] [DecidableEq σ] in
theorem determinant_vanishing_simplification (I : Fin s → σ ⊕ Fin r) (z : γ → S) (y y' : Fin s → S)
    (boolean_component_weight : ∀ j, 𝒮.partial_derivative_log_ratio c t ϑ (Sum.elim z y) (I j) = 0) (l : σ ⊕ Fin r) :
    𝒮.partial_derivative_log_ratio c t ϑ (Sum.elim z y) l * 𝒮.next_lead_determinant c t ϑ I =
      𝒮.partial_derivative_log_ratio c t ϑ (Sum.elim z y') l * 𝒮.next_lead_determinant c t ϑ I -
        ∑ i, 𝒮.partial_derivative_log_ratio c t ϑ (Sum.elim z y') (I i) * 𝒮.next_lead_determinant c t ϑ (Function.update I i l) := by
  rw [← determinant_expansion_step 𝒮 c t ϑ I z y y' l]
  simp [boolean_component_weight]

end Linear

section polynomial_characterization_integral_covering_and_lifting
variable {γ σ k : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] [Field k] {s r : ℕ} (𝒮 : structure_quotient_projection_lift γ s (σ ⊕ Fin r))
  (matrix_map_K_to_C : γ → k)

def subst (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) : MvPolynomial (Option (Fin s)) k :=
  h.eval₂ (eval₂Hom (Int.castRingHom _) (Sum.elim (fun g => C (matrix_map_K_to_C g)) (fun i => X (some i)))) (X none)

def pointwise_algebraic_independence_and_height_bound {S : Type} (t : Fin s → S) (ϑ : S) : Option (Fin s) → S := fun o => Option.elim o ϑ t

omit [Fintype γ] in
theorem eval_polynomial_mvar_subst {S : Type} [Field S] [Algebra k S] (t : Fin s → S) (ϑ : S)
    (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    poly_eval_via_split_hom (algebraMap k S ∘ matrix_map_K_to_C) t ϑ h = aeval (pointwise_algebraic_independence_and_height_bound t ϑ) (subst matrix_map_K_to_C h) := by
  unfold poly_eval_via_split_hom pointwise_algebraic_independence_and_height_bound subst
  rw [← AlgHom.coe_toRingHom, Polynomial.hom_eval₂]
  congr 1
  · apply MvPolynomial.ringHom_ext
    · intro n; simp [eval_at_derivation]
    · intro i; cases i <;> simp [eval_at_derivation]
  · simp

def partial_derivative_sum (ζ : γ ⊕ Fin s → k) (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) : MvPolynomial (Option (Fin s)) k :=
  ∑ m, C (ζ m) * subst matrix_map_K_to_C (h.sum fun n b => Polynomial.monomial n (pderiv m b))

def quotient_rule_numerator (ζ : γ ⊕ Fin s → k) (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) : MvPolynomial (Option (Fin s)) k :=
  partial_derivative_sum matrix_map_K_to_C ζ h * subst matrix_map_K_to_C (Polynomial.derivative 𝒮.W) - subst matrix_map_K_to_C (Polynomial.derivative h) * partial_derivative_sum matrix_map_K_to_C ζ 𝒮.W

theorem partial_derivative_sum_eval {S : Type} [Field S] [Algebra k S] (t : Fin s → S) (ϑ : S)
    (ζ : γ ⊕ Fin s → k) (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    ∑ m, (algebraMap k S ∘ ζ) m * poly_eval_via_split_hom (algebraMap k S ∘ matrix_map_K_to_C) t ϑ
        (h.sum fun n b => Polynomial.monomial n (pderiv m b)) = aeval (pointwise_algebraic_independence_and_height_bound t ϑ) (partial_derivative_sum matrix_map_K_to_C ζ h) := by
  simp [partial_derivative_sum, map_sum, eval_polynomial_mvar_subst]

omit [Fintype σ] [DecidableEq σ] in
theorem quotient_rule_eval {S : Type} [Field S] [Algebra k S] (t : Fin s → S) (ϑ : S) (ζ : γ ⊕ Fin s → k)
    (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ))
    (hW : aeval (pointwise_algebraic_independence_and_height_bound t ϑ) (subst matrix_map_K_to_C (Polynomial.derivative 𝒮.W)) ≠ 0) :
    𝒮.sc_bound_coefficient (algebraMap k S ∘ matrix_map_K_to_C) t ϑ (algebraMap k S ∘ ζ) h *
        aeval (pointwise_algebraic_independence_and_height_bound t ϑ) (subst matrix_map_K_to_C (Polynomial.derivative 𝒮.W)) = aeval (pointwise_algebraic_independence_and_height_bound t ϑ) (quotient_rule_numerator 𝒮 matrix_map_K_to_C ζ h) := by
  have e := partial_derivative_sum_eval matrix_map_K_to_C t ϑ ζ
  simp only [structure_quotient_projection_lift.sc_bound_coefficient, eval_polynomial_mvar_subst] at *
  rw [e, e, quotient_rule_numerator, map_sub, map_mul, map_mul]
  field_simp

def discriminant_denominator : MvPolynomial (Option (Fin s)) k :=
  subst matrix_map_K_to_C (Polynomial.derivative 𝒮.W) * subst matrix_map_K_to_C 𝒮.B * ∏ l, subst matrix_map_K_to_C (𝒮.A l)

def wronskian_style_cross_term (ζ : γ ⊕ Fin s → k) (l : σ ⊕ Fin r) : MvPolynomial (Option (Fin s)) k :=
  (quotient_rule_numerator 𝒮 matrix_map_K_to_C ζ (𝒮.A l) * subst matrix_map_K_to_C 𝒮.B - quotient_rule_numerator 𝒮 matrix_map_K_to_C ζ 𝒮.B * subst matrix_map_K_to_C (𝒮.A l)) *
    ∏ l' ∈ Finset.univ.erase l, subst matrix_map_K_to_C (𝒮.A l')

theorem implicit_partial_eval {S : Type} [Field S] [Algebra k S] (t : Fin s → S) (ϑ : S) (ζ : γ ⊕ Fin s → k)
    (hP : aeval (pointwise_algebraic_independence_and_height_bound t ϑ) (discriminant_denominator 𝒮 matrix_map_K_to_C) ≠ 0) (l : σ ⊕ Fin r) :
    𝒮.partial_derivative_log_ratio (algebraMap k S ∘ matrix_map_K_to_C) t ϑ (algebraMap k S ∘ ζ) l * aeval (pointwise_algebraic_independence_and_height_bound t ϑ) (discriminant_denominator 𝒮 matrix_map_K_to_C) =
      aeval (pointwise_algebraic_independence_and_height_bound t ϑ) (wronskian_style_cross_term 𝒮 matrix_map_K_to_C ζ l) := by
  have H_product_rule := Finset.mul_prod_erase Finset.univ (fun l => aeval (pointwise_algebraic_independence_and_height_bound t ϑ) (subst matrix_map_K_to_C (𝒮.A l)))
    (Finset.mem_univ l)
  simp only [discriminant_denominator, map_mul, map_prod] at hP
  rw [← H_product_rule] at hP
  have hw : aeval (pointwise_algebraic_independence_and_height_bound t ϑ) (subst matrix_map_K_to_C (Polynomial.derivative 𝒮.W)) ≠ 0 := by
    intro h; apply hP; simp [h]
  have hb : aeval (pointwise_algebraic_independence_and_height_bound t ϑ) (subst matrix_map_K_to_C 𝒮.B) ≠ 0 := by
    intro h; apply hP; simp [h]
  have ha : aeval (pointwise_algebraic_independence_and_height_bound t ϑ) (subst matrix_map_K_to_C (𝒮.A l)) ≠ 0 := by
    intro h; apply hP; simp [h]
  have hA := quotient_rule_eval 𝒮 matrix_map_K_to_C t ϑ ζ (𝒮.A l) hw
  have hB := quotient_rule_eval 𝒮 matrix_map_K_to_C t ϑ ζ 𝒮.B hw
  simp only [structure_quotient_projection_lift.partial_derivative_log_ratio, discriminant_denominator, wronskian_style_cross_term, eval_polynomial_mvar_subst, map_mul, map_sub, map_prod]
  rw [← H_product_rule, ← hA, ← hB]
  field_simp

def jacobian_determinant_partial_derivative_expansion (I : Fin s → σ ⊕ Fin r) : MvPolynomial (Option (Fin s)) k :=
  (Matrix.of fun j i => wronskian_style_cross_term 𝒮 matrix_map_K_to_C (Sum.elim 0 (Pi.single j 1)) (I i)).det

theorem jacobian_determinant_eval {S : Type} [Field S] [Algebra k S] (t : Fin s → S) (ϑ : S)
    (hP : aeval (pointwise_algebraic_independence_and_height_bound t ϑ) (discriminant_denominator 𝒮 matrix_map_K_to_C) ≠ 0) (I : Fin s → σ ⊕ Fin r) :
    𝒮.next_lead_determinant (algebraMap k S ∘ matrix_map_K_to_C) t ϑ I * aeval (pointwise_algebraic_independence_and_height_bound t ϑ) (discriminant_denominator 𝒮 matrix_map_K_to_C) ^ s =
      aeval (pointwise_algebraic_independence_and_height_bound t ϑ) (jacobian_determinant_partial_derivative_expansion 𝒮 matrix_map_K_to_C I) := by
  have hz : ∀ j : Fin s, (Sum.elim 0 (Pi.single j 1) : γ ⊕ Fin s → S) =
      algebraMap k S ∘ (Sum.elim 0 (Pi.single j 1) : γ ⊕ Fin s → k) := by
    intro j; funext x
    cases x with
    | inl g => simp
    | inr i => by_cases h : i = j <;> simp [h]
  have hs : (aeval (pointwise_algebraic_independence_and_height_bound t ϑ)) (discriminant_denominator 𝒮 matrix_map_K_to_C) ^ s = (aeval (pointwise_algebraic_independence_and_height_bound t ϑ)) (discriminant_denominator 𝒮 matrix_map_K_to_C) ^ card (Fin s) := by
    rw [Fintype.card_fin]
  rw [structure_quotient_projection_lift.next_lead_determinant, jacobian_determinant_partial_derivative_expansion, AlgHom.map_det, mul_comm, hs, ← Matrix.det_smul]
  congr 1
  ext j i
  simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, AlgHom.mapMatrix_apply, Matrix.map_apply]
  rw [hz j, mul_comm, implicit_partial_eval 𝒮 matrix_map_K_to_C t ϑ _ hP]

def cofactor_expansion_partial_derivative_expansion (seminorm_vanishes_on_j : γ → k) (I : Fin s → σ ⊕ Fin r) (l : σ ⊕ Fin r) : MvPolynomial (Option (Fin s)) k :=
  wronskian_style_cross_term 𝒮 matrix_map_K_to_C (Sum.elim seminorm_vanishes_on_j 0) l * jacobian_determinant_partial_derivative_expansion 𝒮 matrix_map_K_to_C I -
    ∑ i, wronskian_style_cross_term 𝒮 matrix_map_K_to_C (Sum.elim seminorm_vanishes_on_j 0) (I i) * jacobian_determinant_partial_derivative_expansion 𝒮 matrix_map_K_to_C (Function.update I i l)

theorem cofactor_expansion_eval {S : Type} [Field S] [Algebra k S] (t : Fin s → S) (ϑ : S) (seminorm_vanishes_on_j : γ → k)
    (hP : aeval (pointwise_algebraic_independence_and_height_bound t ϑ) (discriminant_denominator 𝒮 matrix_map_K_to_C) ≠ 0) (I : Fin s → σ ⊕ Fin r) (y : Fin s → S)
    (boolean_component_weight : ∀ j, 𝒮.partial_derivative_log_ratio (algebraMap k S ∘ matrix_map_K_to_C) t ϑ (Sum.elim (algebraMap k S ∘ seminorm_vanishes_on_j) y) (I j) = 0)
    (l : σ ⊕ Fin r) :
    𝒮.partial_derivative_log_ratio (algebraMap k S ∘ matrix_map_K_to_C) t ϑ (Sum.elim (algebraMap k S ∘ seminorm_vanishes_on_j) y) l *
        aeval (pointwise_algebraic_independence_and_height_bound t ϑ) (discriminant_denominator 𝒮 matrix_map_K_to_C * jacobian_determinant_partial_derivative_expansion 𝒮 matrix_map_K_to_C I) =
      aeval (pointwise_algebraic_independence_and_height_bound t ϑ) (cofactor_expansion_partial_derivative_expansion 𝒮 matrix_map_K_to_C seminorm_vanishes_on_j I l) := by
  have hw0 : (Sum.elim (algebraMap k S ∘ seminorm_vanishes_on_j) 0 : γ ⊕ Fin s → S) = algebraMap k S ∘ Sum.elim seminorm_vanishes_on_j 0 := by
    funext x; cases x <;> simp
  have hC := determinant_vanishing_simplification 𝒮 (algebraMap k S ∘ matrix_map_K_to_C) t ϑ I (algebraMap k S ∘ seminorm_vanishes_on_j) y 0 boolean_component_weight l
  rw [hw0] at hC
  have hm := jacobian_determinant_eval 𝒮 matrix_map_K_to_C t ϑ hP
  have hn := implicit_partial_eval 𝒮 matrix_map_K_to_C t ϑ (Sum.elim seminorm_vanishes_on_j 0) hP
  have hsum : ∑ i, aeval (pointwise_algebraic_independence_and_height_bound t ϑ) (wronskian_style_cross_term 𝒮 matrix_map_K_to_C (Sum.elim seminorm_vanishes_on_j 0) (I i)) *
      aeval (pointwise_algebraic_independence_and_height_bound t ϑ) (jacobian_determinant_partial_derivative_expansion 𝒮 matrix_map_K_to_C (Function.update I i l)) =
      (aeval (pointwise_algebraic_independence_and_height_bound t ϑ) (discriminant_denominator 𝒮 matrix_map_K_to_C) ^ s * aeval (pointwise_algebraic_independence_and_height_bound t ϑ) (discriminant_denominator 𝒮 matrix_map_K_to_C)) *
        ∑ i, 𝒮.partial_derivative_log_ratio (algebraMap k S ∘ matrix_map_K_to_C) t ϑ (algebraMap k S ∘ Sum.elim seminorm_vanishes_on_j 0) (I i) *
          𝒮.next_lead_determinant (algebraMap k S ∘ matrix_map_K_to_C) t ϑ (Function.update I i l) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hn, ← hm]
    ring
  simp only [cofactor_expansion_partial_derivative_expansion, map_mul, map_sub, map_sum]
  rw [hsum, ← hn, ← hm]
  linear_combination (aeval (pointwise_algebraic_independence_and_height_bound t ϑ) (discriminant_denominator 𝒮 matrix_map_K_to_C) ^ s * aeval (pointwise_algebraic_independence_and_height_bound t ϑ) (discriminant_denominator 𝒮 matrix_map_K_to_C)) * hC

end polynomial_characterization_integral_covering_and_lifting

section Clear
variable {k R S ι : Type} [Field k] [CommRing R] [Algebra k R] [Field S] [Algebra k S]

def of_constant_weight (M : ℕ) (p : MvPolynomial ι k) (u : ι → R) (d : R) : R :=
  ∑ m ∈ p.support, algebraMap k R (p.coeff m) * m.prod (fun i e => u i ^ e) * d ^ (M - m.degree)

def polynomial_of_mvar_eval (Q : Polynomial (MvPolynomial ι k)) (N M : ℕ) (num : Option ι → R) (d : R) : R :=
  ∑ n ∈ Finset.range (N + 1), of_constant_weight M (Q.coeff n) (num ∘ some) d * num none ^ n * d ^ (N - n)

theorem weighted_eval_homomorphism (φ : R →ₐ[k] S) (M : ℕ) (p : MvPolynomial ι k) (hp : p.totalDegree ≤ M) (u : ι → R) (d : R)
    (hd : φ d ≠ 0) : φ (of_constant_weight M p u d) = φ d ^ M * aeval (fun i => φ (u i) / φ d) p := by
  rw [of_constant_weight, map_sum, aeval_def, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have total_coeff_degree : m.degree ≤ M := (le_totalDegree hm).trans hp
  have H_product_rule : ∏ i ∈ m.support, (φ (u i) / φ d) ^ m i =
      (∏ i ∈ m.support, φ (u i) ^ m i) / φ d ^ m.degree := by
    simp_rw [div_pow]
    rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]
    rfl
  rw [H_product_rule, map_mul, map_mul, map_pow, AlgHom.commutes, Finsupp.prod, map_prod]
  simp_rw [map_pow]
  rw [← Nat.sub_add_cancel total_coeff_degree, pow_add, Nat.add_sub_cancel]
  field_simp

theorem eval_homogeneous_dehomogenization_identity (φ : R →ₐ[k] S) (Q : Polynomial (MvPolynomial ι k)) (N M : ℕ) (hN : Q.natDegree ≤ N)
    (hM : ∀ n, (Q.coeff n).totalDegree ≤ M) (num : Option ι → R) (d : R) (hd : φ d ≠ 0) :
    φ (polynomial_of_mvar_eval Q N M num d) = φ d ^ (M + N) *
      Q.eval₂ (aeval fun i => φ (num (some i)) / φ d).toRingHom (φ (num none) / φ d) := by
  rw [Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hN), polynomial_of_mvar_eval, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn' : n ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
  rw [map_mul, map_mul, map_pow, map_pow, weighted_eval_homomorphism φ M _ (hM n) _ d hd]
  simp only [Function.comp, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [← Nat.sub_add_cancel hn', pow_add (φ d) M, pow_add, Nat.add_sub_cancel, div_pow]
  field_simp

theorem total_degree_mul_bound_partial_derivative_expansion {p q : Polynomial (MvPolynomial ι k)} {a b : ℕ}
    (hp : ∀ n, (p.coeff n).totalDegree ≤ a) (hq : ∀ n, (q.coeff n).totalDegree ≤ b) (n : ℕ) :
    ((p * q).coeff n).totalDegree ≤ a + b := by
  rw [Polynomial.coeff_mul]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun x _ => ?_)
  exact (totalDegree_mul _ _).trans (add_le_add (hp _) (hq _))

theorem total_degree_finset_prod_bound_partial_derivative_expansion {α : Type} (s : Finset α) (f : α → Polynomial (MvPolynomial ι k)) (b : α → ℕ)
    (hf : ∀ j ∈ s, ∀ n, ((f j).coeff n).totalDegree ≤ b j) (n : ℕ) :
    ((∏ j ∈ s, f j).coeff n).totalDegree ≤ ∑ j ∈ s, b j := by
  classical
  induction s using Finset.induction_on generalizing n with
  | empty =>
    rw [Finset.prod_empty, Polynomial.coeff_one]
    split_ifs <;> simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact total_degree_mul_bound_partial_derivative_expansion (hf j (Finset.mem_insert_self j s))
      (ih fun j' hj' => hf j' (Finset.mem_insert_of_mem hj')) n

theorem total_degree_mul_X_pow_bound {p : Polynomial (MvPolynomial ι k)} {a : ℕ}
    (hp : ∀ n, (p.coeff n).totalDegree ≤ a) (m n : ℕ) : ((p * Polynomial.X ^ m).coeff n).totalDegree ≤ a := by
  rw [Polynomial.coeff_mul_X_pow']
  split_ifs
  · exact hp _
  · simp

theorem monic_pad_to_degree {Q : Polynomial (MvPolynomial ι k)} {N : ℕ} (hQ : Q.Monic) (hN : Q.natDegree ≤ N) :
    (Q * Polynomial.X ^ (N - Q.natDegree)).Monic ∧ (Q * Polynomial.X ^ (N - Q.natDegree)).natDegree = N := by
  refine ⟨hQ.mul (Polynomial.monic_X_pow _), ?_⟩
  rw [hQ.natDegree_mul (Polynomial.monic_X_pow _), Polynomial.natDegree_X_pow]
  omega

omit [Algebra k S] in
theorem monic_eval_expansion (f : MvPolynomial ι k →+* S) {Q : Polynomial (MvPolynomial ι k)} {N : ℕ}
    (hQ : Q.Monic) (hN : Q.natDegree = N) (x : S) :
    Q.eval₂ f x = x ^ N + ∑ j : Fin N, f (Q.coeff j) * x ^ (j : ℕ) := by
  rw [Polynomial.eval₂_eq_sum_range' f (n := N + 1) (by omega), Finset.sum_range_succ,
    Fin.sum_univ_eq_sum_range (fun j => f (Q.coeff j) * x ^ j)]
  have h1 : Q.coeff N = 1 := by rw [← hN]; exact hQ.coeff_natDegree
  rw [h1, map_one, one_mul, add_comm]
end Clear
end bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.sub_equiv_mapped_inductive.option_equiv_substitution.partial_derivative_expansion
