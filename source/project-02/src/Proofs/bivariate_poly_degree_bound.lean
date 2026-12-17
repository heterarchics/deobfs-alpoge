import Proofs.homogenized_bivariate_polynomial
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.FieldTheory.Separable

noncomputable section
namespace bounded_height_framework.height_bound_transcendence
open NumberField Polynomial IntermediateField Module D

section Helpers

variable {S : Type*} [CommRing S]

private lemma coeff_swap_bivariate (G : MvPolynomial (Fin 2) S) (j k : ℕ) :
    ((mv_to_univariate_eval_height_bound_transcendence G).coeff j).coeff k = G.coeff (Finsupp.single 0 k + Finsupp.single 1 j) := by
  refine MvPolynomial.induction_on' G (fun s c => ?_) (fun p q hp hq => ?_)
  · have hs : mv_to_univariate_eval_height_bound_transcendence (MvPolynomial.monomial s c) = C (C c * X ^ s 0) * X ^ s 1 := by
      simp [mv_to_univariate_eval_height_bound_transcendence, MvPolynomial.eval₂_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
        Fin.prod_univ_two, C_mul, C_pow, mul_assoc]
    have key : s = Finsupp.single 0 k + Finsupp.single 1 j ↔ j = s 1 ∧ k = s 0 := by
      constructor
      · rintro rfl
        simp
      · rintro ⟨h1, h0⟩
        ext i
        fin_cases i <;> simp [h0, h1]
    rw [hs, coeff_C_mul_X_pow, MvPolynomial.coeff_monomial]
    by_cases h : j = s 1 ∧ k = s 0
    · rw [ite_eq_left h.1, coeff_C_mul_X_pow, ite_eq_left h.2, ite_eq_left (key.mpr h)]
    · rw [ite_eq_right (mt key.mp h)]
      by_cases h1 : j = s 1
      · rw [ite_eq_left h1, coeff_C_mul_X_pow, ite_eq_right (fun h0 => h ⟨h1, h0⟩)]
      · rw [ite_eq_right h1, coeff_zero]
  · rw [show mv_to_univariate_eval_height_bound_transcendence (p + q) = mv_to_univariate_eval_height_bound_transcendence p + mv_to_univariate_eval_height_bound_transcendence q from MvPolynomial.eval₂_add _ _, coeff_add, coeff_add, hp, hq]
    simp

private lemma mv_poly_coeff_degree_bound (G : MvPolynomial (Fin 2) S) {j k : ℕ}
    (h : ((mv_to_univariate_eval_height_bound_transcendence G).coeff j).coeff k ≠ 0) : k + j ≤ G.totalDegree := by
  rw [coeff_swap_bivariate] at h
  have := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr h)
  simpa [Finsupp.sum_add_index', Finsupp.sum_single_index] using this

private lemma univariate_coeff_natDegree_bound (G : MvPolynomial (Fin 2) S) (j : ℕ) :
    ((mv_to_univariate_eval_height_bound_transcendence G).coeff j).natDegree ≤ G.totalDegree := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k hk
  by_contra h
  have := mv_poly_coeff_degree_bound G h
  omega

private lemma mv_poly_univ_nat_degree_bound (G : MvPolynomial (Fin 2) S) :
    (mv_to_univariate_eval_height_bound_transcendence G).natDegree ≤ G.totalDegree := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro j hj
  ext k
  by_contra h
  have := mv_poly_coeff_degree_bound G h
  omega

private lemma mv_poly_univ_map_commutes {T : Type*} [CommRing T] (f : S →+* T) (G : MvPolynomial (Fin 2) S) :
    mv_to_univariate_eval_height_bound_transcendence (MvPolynomial.map f G) = (mv_to_univariate_eval_height_bound_transcendence G).map (mapRingHom f) := by
  ext j k
  simp [coeff_swap_bivariate, Polynomial.coeff_map, MvPolynomial.coeff_map]

private def iterated_poly_ring_equiv : MvPolynomial (Fin 2) S ≃+* S[X][X] :=
  RingEquiv.ofRingHom
    (MvPolynomial.eval₂Hom ((C : S[X] →+* S[X][X]).comp (C : S →+* S[X])) ![C X, X])
    (eval₂RingHom (eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)) (MvPolynomial.X 1))
    (by
      refine ringHom_ext' (ringHom_ext' ?_ ?_) ?_
      · ext r
        simp
      · simp
      · simp)
    (by
      refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
      · simp
      · fin_cases i <;> simp)

private lemma det_natDegree_bound_height_bound_transcendence {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n S[X]) (d : ℕ)
    (h : ∀ i j, (A i j).natDegree ≤ d) : A.det.natDegree ≤ Fintype.card n * d := by
  rw [Matrix.det_apply]
  refine natDegree_sum_le_of_forall_le _ _ (fun σ _ => ?_)
  rw [Units.smul_def]
  refine (natDegree_smul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
  calc ∑ i, (A (σ i) i).natDegree ≤ ∑ _i : n, d := Finset.sum_le_sum (fun i _ => h _ _)
    _ = Fintype.card n * d := by simp

private lemma resultant_natDegree_bound_height_bound_transcendence (f g : S[X][X]) (m n d : ℕ) (hf : ∀ k, (f.coeff k).natDegree ≤ d)
    (hg : ∀ k, (g.coeff k).natDegree ≤ d) : (resultant f g m n).natDegree ≤ (m + n) * d := by
  rw [resultant]
  refine (det_natDegree_bound_height_bound_transcendence _ d (fun i j => ?_)).trans (by simp)
  induction j using Fin.addCases <;> simp only [sylvester, Matrix.of_apply, Fin.addCases_left,
    Fin.addCases_right] <;> split_ifs <;> simp [hf, hg]

end Helpers

variable {K : Type} [Field K] [NumberField K]

theorem existence_specialization_separable (G₀ : MvPolynomial (Fin 2) (𝓞 K)) (i : K →+* algebraic_closure_Q_galois_stabilizer_arithmetic) (δ : ℕ) (hδ : G₀.totalDegree ≤ δ)
    (hirr : Irreducible (MvPolynomial.map (i.comp (algebraMap (𝓞 K) K)) G₀)) (hy : 0 < (mv_to_univariate_eval_height_bound_transcendence G₀).natDegree) :
    ∃ e : ℕ, e ≤ 2 * δ ^ 2 + δ ∧ (mv_to_univariate_eval_height_bound_transcendence G₀).leadingCoeff.eval (e : 𝓞 K) ≠ 0 ∧
      (((mv_to_univariate_eval_height_bound_transcendence G₀).map (evalRingHom (e : 𝓞 K))).map (algebraMap (𝓞 K) K)).Separable := by
  classical
  set A := mv_to_univariate_eval_height_bound_transcendence G₀ with hA
  set φ : 𝓞 K →+* algebraic_closure_Q_galois_stabilizer_arithmetic := i.comp (algebraMap (𝓞 K) K) with phi_def
  have hφ : Function.Injective φ := i.injective.comp (FaithfulSMul.algebraMap_injective (𝓞 K) K)
  have h_lin_indep_smul : Function.Injective (mapRingHom φ) := map_injective φ hφ
  obtain ⟨B, hB⟩ : ∃ B : algebraic_closure_Q_galois_stabilizer_arithmetic[X][X], B = A.map (mapRingHom φ) := ⟨_, rfl⟩
  have h_choice_3 : B.natDegree = A.natDegree := by rw [hB]; exact natDegree_map_eq_of_injective h_lin_indep_smul A
  have h_irreducible_5 : Irreducible B := by
    have := (MulEquiv.irreducible_iff (iterated_poly_ring_equiv (S := algebraic_closure_Q_galois_stabilizer_arithmetic))).mpr hirr
    rwa [show iterated_poly_ring_equiv (MvPolynomial.map φ G₀) = B from hB ▸ mv_poly_univ_map_commutes φ G₀] at this
  have hprim : B.IsPrimitive := h_irreducible_5.isPrimitive (by omega)
  have h_separable_5 : (B.map (algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic[X] (FractionRing algebraic_closure_Q_galois_stabilizer_arithmetic[X]))).Separable :=
    ((hprim.irreducible_iff_irreducible_map_fraction_map (K := FractionRing algebraic_closure_Q_galois_stabilizer_arithmetic[X])).mp h_irreducible_5).separable
  have hψ : Function.Injective (algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic[X] (FractionRing algebraic_closure_Q_galois_stabilizer_arithmetic[X])) := IsFractionRing.injective _ _
  have h_result_15 : resultant B (derivative B) ≠ 0 := by
    intro h0
    have h1 : resultant (B.map (algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic[X] (FractionRing algebraic_closure_Q_galois_stabilizer_arithmetic[X])))
        (derivative (B.map (algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic[X] (FractionRing algebraic_closure_Q_galois_stabilizer_arithmetic[X])))) =
        algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic[X] (FractionRing algebraic_closure_Q_galois_stabilizer_arithmetic[X]) (resultant B (derivative B)) := by
      rw [derivative_map, natDegree_map_eq_of_injective hψ, natDegree_map_eq_of_injective hψ,
        resultant_map_map]
    exact resultant_ne_zero _ _ h_separable_5 (by rw [h1, h0, map_zero])
  obtain ⟨P, Q, -, -, hPQ⟩ := exists_mul_add_mul_eq_C_resultant B (derivative B) le_rfl le_rfl
    (Or.inl (by omega))
  have coeff_nat_deg_le : ∀ k, (A.coeff k).natDegree ≤ δ := fun k => (univariate_coeff_natDegree_bound G₀ k).trans hδ
  have h_power_bound_2 : A.natDegree ≤ δ := (mv_poly_univ_nat_degree_bound G₀).trans hδ
  have coeff_nat_degree_le : ∀ k, (B.coeff k).natDegree ≤ δ := fun k => by
    rw [hB, coeff_map, coe_mapRingHom]
    exact natDegree_map_le.trans (coeff_nat_deg_le k)
  have h_deriv_coeff_degree_bound : ∀ k, ((derivative B).coeff k).natDegree ≤ δ := fun k => by
    rw [coeff_derivative]
    have : ((k : algebraic_closure_Q_galois_stabilizer_arithmetic[X]) + 1).natDegree = 0 := by rw [← Nat.cast_succ, natDegree_natCast]
    exact natDegree_mul_le.trans (by rw [this, add_zero]; exact coeff_nat_degree_le (k + 1))
  have h_resultant_degree : (resultant B (derivative B)).natDegree ≤ (A.natDegree + (A.natDegree - 1)) * δ := by
    refine (resultant_natDegree_bound_height_bound_transcendence B (derivative B) _ _ δ coeff_nat_degree_le h_deriv_coeff_degree_bound).trans ?_
    have := natDegree_derivative_le B
    exact Nat.mul_le_mul_right _ (by omega)
  have hB0 : B ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by omega)
  have h_leading_coeff_ne_zero : B.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hB0
  have h_nat_degree_le_2 : B.leadingCoeff.natDegree ≤ δ := coeff_nat_degree_le _
  have lead_coeff_map : B.leadingCoeff = A.leadingCoeff.map φ := by
    rw [hB, leadingCoeff_map_of_injective h_lin_indep_smul, coe_mapRingHom]
  have h_lift_9 : B.leadingCoeff * resultant B (derivative B) ≠ 0 := mul_ne_zero h_leading_coeff_ne_zero h_result_15
  have h_nat_degree_bound_4 : (B.leadingCoeff * resultant B (derivative B)).natDegree ≤ 2 * δ ^ 2 := by
    refine natDegree_mul_le.trans ?_
    have h2 : (A.natDegree + (A.natDegree - 1)) * δ + δ = 2 * A.natDegree * δ := by
      have : A.natDegree + (A.natDegree - 1) + 1 = 2 * A.natDegree := by omega
      rw [← this]
      ring
    have h3 : 2 * A.natDegree * δ ≤ 2 * δ ^ 2 := by
      rw [sq, mul_assoc]
      exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right δ h_power_bound_2)
    linarith
  obtain ⟨e, he, homogeneous_form_eval_diophantine_approximation_main_2⟩ : ∃ e ∈ Finset.range (2 * δ ^ 2 + δ + 1),
      (B.leadingCoeff * resultant B (derivative B)).eval (e : algebraic_closure_Q_galois_stabilizer_arithmetic) ≠ 0 := by
    by_contra! h
    have hsub : (Finset.range (2 * δ ^ 2 + δ + 1)).image (Nat.cast : ℕ → algebraic_closure_Q_galois_stabilizer_arithmetic) ⊆
        (B.leadingCoeff * resultant B (derivative B)).roots.toFinset := by
      intro x hx
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
      rw [Multiset.mem_toFinset, mem_roots h_lift_9]
      exact h e he
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range] at h1
    have h2 := (Multiset.toFinset_card_le _).trans (card_roots' (B.leadingCoeff * resultant B (derivative B)))
    linarith
  rw [eval_mul, mul_ne_zero_iff] at homogeneous_form_eval_diophantine_approximation_main_2
  obtain ⟨h_main_result_20, h_approx_result⟩ := homogeneous_form_eval_diophantine_approximation_main_2
  refine ⟨e, Nat.lt_succ_iff.mp (Finset.mem_range.mp he), fun h0 => h_main_result_20 ?_, ?_⟩
  · rw [lead_coeff_map, eval_map, ← map_natCast φ e, eval₂_at_apply, h0, map_zero]
  ·
    rw [← separable_map i, Polynomial.map_map, Polynomial.map_map]
    have hcomp : (i.comp (algebraMap (𝓞 K) K)).comp (evalRingHom (e : 𝓞 K)) =
        (evalRingHom (e : algebraic_closure_Q_galois_stabilizer_arithmetic)).comp (mapRingHom φ) := by
      refine RingHom.ext fun q => ?_
      simp only [RingHom.comp_apply, coe_evalRingHom, coe_mapRingHom]
      rw [eval_map, ← map_natCast φ e, eval₂_at_apply]
      rfl
    rw [hcomp, ← Polynomial.map_map, ← hB]
    have is_unit_preserved_under_ring_map := congrArg (Polynomial.map (evalRingHom (e : algebraic_closure_Q_galois_stabilizer_arithmetic))) hPQ
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, coe_evalRingHom] at is_unit_preserved_under_ring_map
    rw [← derivative_map] at is_unit_preserved_under_ring_map
    refine ⟨C ((resultant B (derivative B)).eval (e : algebraic_closure_Q_galois_stabilizer_arithmetic))⁻¹ * P.map (evalRingHom (e : algebraic_closure_Q_galois_stabilizer_arithmetic)),
      C ((resultant B (derivative B)).eval (e : algebraic_closure_Q_galois_stabilizer_arithmetic))⁻¹ * Q.map (evalRingHom (e : algebraic_closure_Q_galois_stabilizer_arithmetic)), ?_⟩
    have hc : C ((resultant B (derivative B)).eval (e : algebraic_closure_Q_galois_stabilizer_arithmetic))⁻¹ * C ((resultant B (derivative B)).eval (e : algebraic_closure_Q_galois_stabilizer_arithmetic)) =
        (1 : algebraic_closure_Q_galois_stabilizer_arithmetic[X]) := by
      rw [← C_mul, inv_mul_cancel₀ h_approx_result, C_1]
    linear_combination C ((resultant B (derivative B)).eval (e : algebraic_closure_Q_galois_stabilizer_arithmetic))⁻¹ * is_unit_preserved_under_ring_map + hc

end bounded_height_framework.height_bound_transcendence
