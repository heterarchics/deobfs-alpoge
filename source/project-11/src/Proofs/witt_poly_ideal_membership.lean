import Proofs.witt_vector_jacobian_3
import Proofs.mixed_weight_ideal

section

noncomputable section
namespace multivariate_polynomial_homogeneous.witt_vector_height_assembly.step_finite_decomposition
open bounded_height_framework bounded_height_framework.V MvPolynomial valuation_weight_filtration entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework.V.algebraic_independence_bounding
open witt_vector_height_assembly.step_finite_decomposition.mixed_weight_ideal_2

variable {p : ℕ} [Fact p.Prime] {m : ℕ}

omit [Fact p.Prime] in
private theorem membership_iff_condition {κ S : Type} [CommRing S] {t : ℕ} {P : computable_with_exp_bound S fun _ : κ => m + 1} :
    P ∈ single_weight_ideal p m κ S t ↔ weighted_homogeneous_support_condition p m t P :=
  Iff.rfl

omit [Fact p.Prime] in
private theorem witt_frobenius_rename_constant {μ ν Ω : Type} [Field Ω] (q : computable_with_exp_bound Ω fun _ : μ => m + 1) :
    aeval_right_weight_polynomial p m μ ν Ω (rename (embed_left_mpoly (m := m) (ν := ν)) q) =
      Polynomial.C (rename (embed_left_mpoly (m := m) (ν := ν)) q) := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [aeval_right_weight_polynomial]
  | add q r hq hr => simp only [map_add, hq, hr]
  | mul_X q v hq =>
    rw [map_mul, map_mul, hq, rename_X, map_mul]
    congr 1
    rw [aeval_right_weight_polynomial, aeval_X]
    simp [embed_left_mpoly]

private theorem witt_teichmuller_inr_decomposition {μ ν Ω : Type} [Field Ω] (k : ν) :
    WittVector.map (aeval_right_weight_polynomial p m μ ν Ω).toRingHom
        (entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.teichm_ller_lift p (fun _ : μ ⊕ ν => m + 1) Ω (.inr k)) =
      WittVector.teichmuller p Polynomial.X *
        WittVector.map Polynomial.C
          (entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.teichm_ller_lift p (fun _ : μ ⊕ ν => m + 1) Ω (.inr k)) := by
  ext n
  rw [valuation_weight_filtration.teichmuller_times_witt_coeff, WittVector.map_coeff, WittVector.map_coeff]
  simp only [entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.teichm_ller_lift, WittVector.coeff_mk]
  split_ifs with h
  · simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_right_weight_polynomial]
    erw [aeval_X]
    rfl
  · simp

private theorem witt_vector_map_comp {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (f : A →+* B)
    (g : B →+* C) :
    (WittVector.map (p := p) g).comp (WittVector.map f) = WittVector.map (g.comp f) := by
  ext w n
  simp [WittVector.map_coeff]

private theorem witt_vector_eval_map_commutes {K ι A B : Type} [Field K] [CommRing A] [CommRing B] [Algebra K A]
    [Algebra K B] (φ : A →+* B) (hφ : φ.comp (algebraMap K A) = algebraMap K B) (z : witt_vector_family p ι A)
    (f : MvPolynomial ι (WittVector p K)) :
    WittVector.map φ (number_field_height_closure.witt_eval_hom_number_field_height_closure p K z f) = number_field_height_closure.witt_eval_hom_number_field_height_closure p K
        (fun l => WittVector.map φ (z l)) f := by
  simp only [number_field_height_closure.witt_eval_hom_number_field_height_closure, coe_eval₂Hom]
  rw [eval₂_comp_left, witt_vector_map_comp, hφ]
  rfl

omit [Fact p.Prime] in
private theorem witt_frobenius_monomial {μ ν Ω : Type} [Field Ω] (b : grid_index_type fun _ : μ ⊕ ν => m + 1)
    (c : Ω) :
    aeval_right_weight_polynomial p m μ ν Ω (monomial b c) = Polynomial.monomial (weight_on_right_component p m b) (monomial b c) := by
  classical
  rw [aeval_right_weight_polynomial, aeval_monomial, monomial_eq, weight_on_right_component, Finsupp.weight_apply]
  simp only [Finsupp.prod, Finsupp.sum, mul_pow, Finset.prod_mul_distrib, ← pow_mul,
    Finset.prod_pow_eq_pow_sum, smul_eq_mul]
  rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_prod]
  simp only [map_pow, Polynomial.algebraMap_apply, algebraMap_eq]
  rw [Finset.sum_congr rfl fun i _ => mul_comm _ _]
  ring

omit [Fact p.Prime] in
private theorem coeff_coeff_of_witt_poly {μ ν Ω : Type} [Field Ω] (P : computable_with_exp_bound Ω fun _ : μ ⊕ ν => m + 1)
    (k : ℕ)
    (a : grid_index_type fun _ : μ ⊕ ν => m + 1) :
    ((aeval_right_weight_polynomial p m μ ν Ω P).coeff k).coeff a = if weight_on_right_component p m a = k then P.coeff a else 0 := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial b c =>
    rw [witt_frobenius_monomial, Polynomial.coeff_monomial, coeff_monomial]
    by_cases hab : b = a
    · subst hab
      by_cases hk : weight_on_right_component p m b = k <;> simp [hk]
    · split_ifs <;> simp_all
  | add P P' hP hP' =>
    simp only [map_add, Polynomial.coeff_add] at hP hP' ⊢
    split_ifs with hk <;> simp_all

private theorem coeff_membership_in_ideal {K μ ν ι Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [Fintype ν]
    (f : MvPolynomial ι (WittVector p K)) (x₀ : witt_vector_family p ι (computable_with_exp_bound Ω fun _ : μ => m + 1)) (c' : ι → ν → Ω)
    (t j : ℕ) (hj : j ≤ m) (hx₀ : ∀ r ≤ m, weighted_homogeneous_support_condition p m t ((number_field_height_closure.witt_eval_hom_number_field_height_closure p K x₀ f).coeff r)) :
    (number_field_height_closure.witt_eval_hom_number_field_height_closure p K
        (fun l => WittVector.map (rename (embed_left_mpoly (m := m) (ν := ν))).toRingHom (x₀ l) +
      ∑ k : ν, WittVector.teichmuller p (C (c' l k)) *
        teichm_ller_lift p (fun _ : μ ⊕ ν => m + 1) Ω (.inr k)) f).coeff j ∈
      mixed_weight_ideal p m μ ν Ω t (p ^ j) := by
  classical
  set R := computable_with_exp_bound Ω fun _ : μ ⊕ ν => m + 1
  set multi_poly_index_map : (computable_with_exp_bound Ω fun _ : μ => m + 1) →ₐ[Ω] R := rename (embed_left_mpoly (m := m) (ν := ν))
  set x₁ : witt_vector_family p ι R := fun l => WittVector.map multi_poly_index_map.toRingHom (x₀ l) with hx₁
  set y : witt_vector_family p ι R := fun l => ∑ k : ν, WittVector.teichmuller p (C (c' l k)) *
    teichm_ller_lift p (fun _ : μ ⊕ ν => m + 1) Ω (.inr k) with hy
  have h_aux_in_k : (aeval_right_weight_polynomial p m μ ν Ω).toRingHom.comp (algebraMap K R) =
      algebraMap K (Polynomial R) := by
    refine RingHom.ext fun a => ?_
    change aeval_right_weight_polynomial p m μ ν Ω (algebraMap K R a) = _
    rw [IsScalarTower.algebraMap_apply K Ω R, AlgHom.commutes, ← IsScalarTower.algebraMap_apply]
  have hCK : (Polynomial.C : R →+* Polynomial R).comp (algebraMap K R) =
      algebraMap K (Polynomial R) := by
    ext a
    simp [Polynomial.algebraMap_apply]
  have hRK : multi_poly_index_map.toRingHom.comp (algebraMap K (computable_with_exp_bound Ω fun _ : μ => m + 1)) = algebraMap K R := by
    ext a
    simp [multi_poly_index_map, IsScalarTower.algebraMap_apply K Ω R]
  have existence_special_eigenvector : (fun l => WittVector.map (aeval_right_weight_polynomial p m μ ν Ω).toRingHom (x₁ l + y l)) =
      (fun l => WittVector.map Polynomial.C (x₁ l)) +
        fun l => WittVector.teichmuller p Polynomial.X * WittVector.map Polynomial.C (y l) := by
    funext l
    rw [map_add, Pi.add_apply]
    congr 1
    · refine WittVector.ext fun n => ?_
      simp only [x₁, WittVector.map_coeff, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      exact witt_frobenius_rename_constant _
    · simp only [y, map_sum, map_mul, WittVector.map_teichmuller, witt_teichmuller_inr_decomposition,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hc : (aeval_right_weight_polynomial p m μ ν Ω).toRingHom (C (c' l k)) = Polynomial.C (C (c' l k)) := by
        simp [aeval_right_weight_polynomial, Polynomial.algebraMap_apply]
      rw [hc, mul_left_comm]
  set A : WittVector p (Polynomial R) :=
    eval₂ (WittVector.map (algebraMap K (Polynomial R)))
      (fun l => WittVector.map Polynomial.C (x₁ l)) f
  set B : WittVector p (Polynomial R) :=
    WittVector.map (aeval_right_weight_polynomial p m μ ν Ω).toRingHom (number_field_height_closure.witt_eval_hom_number_field_height_closure p K (x₁ + y) f)
  have hB : B = eval₂ (WittVector.map (algebraMap K (Polynomial R)))
      ((fun l => WittVector.map Polynomial.C (x₁ l)) +
        fun l => WittVector.teichmuller p Polynomial.X * WittVector.map Polynomial.C (y l)) f := by
    simp only [B]
    rw [witt_vector_eval_map_commutes _ h_aux_in_k, ← existence_special_eigenvector]
    rfl
  have hdiff : B - A ∈ Ideal.span {WittVector.teichmuller p (Polynomial.X : Polynomial R)} := by
    rw [hB]
    exact eval2_perturbation_in_ideal_mixed_weight_ideal _ _ _ _
      (fun l => Ideal.mem_span_singleton'.2 ⟨_, mul_comm _ _⟩) f
  obtain ⟨g, hg⟩ := Ideal.mem_span_singleton'.1 hdiff
  have hA : A = WittVector.map Polynomial.C
      (WittVector.map multi_poly_index_map.toRingHom (number_field_height_closure.witt_eval_hom_number_field_height_closure p K x₀ f)) := by
    rw [witt_vector_eval_map_commutes _ hRK, witt_vector_eval_map_commutes _ hCK]
    rfl
  set I := Ideal.map (Polynomial.C : R →+* Polynomial R) (single_weight_ideal p m (μ ⊕ ν) Ω t)
  have h_a_le_bound : ∀ r ≤ j, (WittVector.map (Ideal.Quotient.mk I) A).coeff r = 0 := by
    intro r hr
    rw [hA, WittVector.map_coeff, WittVector.map_coeff, WittVector.map_coeff,
      Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_map_of_mem _ (membership_iff_condition.2 (witt_poly_rename_preserves (hx₀ r (hr.trans hj))))
  have h_b_ne_zero : Ideal.Quotient.mk I (B.coeff j) =
      Ideal.Quotient.mk I (Polynomial.X ^ p ^ j * g.coeff j) := by
    have hBA : B = A + WittVector.teichmuller p Polynomial.X * g := by
      rw [mul_comm, hg]; ring
    rw [← WittVector.map_coeff, hBA, map_add, witt_vector_add_zero_prefix _ _ _ h_a_le_bound,
      WittVector.map_coeff, valuation_weight_filtration.teichmuller_times_witt_coeff]
  have hmem : B.coeff j - Polynomial.X ^ p ^ j * g.coeff j ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, h_b_ne_zero, sub_self]
  have h_matrix_action : B.coeff j = aeval_right_weight_polynomial p m μ ν Ω ((number_field_height_closure.witt_eval_hom_number_field_height_closure p K (x₁ + y) f).coeff j) := by
    simp only [B, WittVector.map_coeff]
    rfl
  rw [mixed_weight_ideal_mem_iff]
  intro a ha
  rcases le_or_gt (p ^ j) (weight_on_right_component p m a) with hle | hlt
  · exact Or.inl hle
  right
  have hc := coeff_coeff_of_witt_poly (p := p) ((number_field_height_closure.witt_eval_hom_number_field_height_closure p K (x₁ + y) f).coeff j) (weight_on_right_component
      p m a) a
  simp only [ite_true] at hc
  have hk : (aeval_right_weight_polynomial p m μ ν Ω ((number_field_height_closure.witt_eval_hom_number_field_height_closure p K (x₁ + y) f).coeff j)).coeff (weight_on_right_component p m
      a) =
      (B.coeff j - Polynomial.X ^ p ^ j * g.coeff j).coeff (weight_on_right_component p m a) := by
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow_mul', h_matrix_action]
    simp [not_le.2 hlt]
  have hab : weighted_homogeneous_support_condition p m t ((B.coeff j - Polynomial.X ^ p ^ j * g.coeff j).coeff (weight_on_right_component p m a)) :=
    membership_iff_condition.1 (Ideal.mem_map_C_iff.1 hmem _)
  refine hab a ?_
  rw [mem_support_iff, ← hk, hc]
  exact mem_support_iff.1 ha

private theorem constant_coeff_of_evaluation {K Ω ι : Type} [Field K] [Field Ω] [Algebra K Ω]
    (x : witt_vector_family p ι Ω) (P : MvPolynomial ι (WittVector p K)) :
    aeval (fun l => (x l).coeff 0)
        ((P.map (WittVector.map (algebraMap K Ω))).map WittVector.constantCoeff) =
      (number_field_height_closure.witt_eval_hom_number_field_height_closure p K x P).coeff 0 := by
  rw [aeval_def, eval₂_map, eval₂_map, ← WittVector.constantCoeff_apply, number_field_height_closure.witt_eval_hom_number_field_height_closure,
      coe_eval₂Hom,
    eval₂_comp_left, Algebra.algebraMap_self, RingHom.id_comp]
  rfl

private theorem nonvanishing_constant_coefficient {K Ω σ ν : Type} [Field K] [Field Ω] [Algebra K Ω] [Fintype σ]
    [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
    (x : witt_vector_family p (σ ⊕ ν) Ω) (h0 : ∀ i, (number_field_height_closure.witt_eval_hom_number_field_height_closure p K x (ρ i)).coeff 0 = 0)
    (left_kernel_of_one_minus_eps : (number_field_height_closure.witt_eval_hom_number_field_height_closure p K x (jacobian_matrix_outside_set ρ)).coeff 0 ≠ 0) :
    jacobian_nondegeneracy_algebraic_independence_bounding (Finset.univ.map Function.Embedding.inl)
      (fun i => (extend_rho_to_omega (Ω := Ω) ρ i).map WittVector.constantCoeff) fun l => (x l).coeff 0 := by
  refine ⟨fun i hi => ?_, fun v boolean_component_weight hsum => ?_⟩
  · cases i with
    | inl s => exact absurd (by simp) hi
    | inr i => simpa [extend_rho_to_omega, constant_coeff_of_evaluation] using h0 i
  · let φ : MvPolynomial (σ ⊕ ν) (WittVector p K) →+* Ω :=
      WittVector.constantCoeff.comp (number_field_height_closure.witt_eval_hom_number_field_height_closure p K x)
    let N : Matrix ν ν Ω := Matrix.of fun i j => φ (pderiv (.inr j) (ρ i))
    have det_bound_divisibility : N.det ≠ 0 := by
      have h1 : φ (jacobian_matrix_outside_set ρ) = N.det := by
        rw [jacobian_matrix_outside_set, RingHom.map_det]
        rfl
      rw [← h1]
      simpa [φ, WittVector.constantCoeff_apply] using left_kernel_of_one_minus_eps
    have hN : N.mulVec (fun j => v (.inr j)) = 0 := by
      funext i
      have h := hsum (.inr i) (by simp)
      simp only [extend_rho_to_omega, Sum.elim_inr, pderiv_map, Fintype.sum_sum_type,
        constant_coeff_of_evaluation] at h
      have hl : ∀ s, v (.inl s) = 0 := fun s => boolean_component_weight _ (by simp)
      simp only [hl, zero_mul, Finset.sum_const_zero, zero_add] at h
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, N, φ, RingHom.coe_comp,
        Function.comp_apply, WittVector.constantCoeff_apply, Pi.zero_apply]
      rw [← h]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    have hz := Matrix.eq_zero_of_mulVec_eq_zero det_bound_divisibility hN
    funext l
    cases l with
    | inl s => exact boolean_component_weight _ (by simp)
    | inr j => exact congrFun hz j

private theorem weight_of_unit_is_at_least_one {μ ν : Type} (v : tree_node_tree_pullback_submodule fun _ : μ ⊕ ν => m + 1) :
    1 ≤ weight_of_element p m v.1.2 := by
  have h2 : v.1.2 < m + 1 := v.2
  have hp := (Fact.out : p.Prime).pos
  unfold weight_of_element
  exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (pow_pos hp _).ne' (by omega))

private theorem finsupp_weight_of_nonzero_is_at_least_one {μ ν : Type} {b : grid_index_type fun _ : μ ⊕ ν => m + 1}
    (hb : b ≠ 0) :
    1 ≤ Finsupp.weight (fun v : tree_node_tree_pullback_submodule fun _ : μ ⊕ ν => m + 1 => weight_of_element p m v.1.2) b := by
  obtain ⟨v, boolean_component_weight⟩ := Finsupp.ne_iff.mp hb
  have cons_le_sum_pairs : b v ≠ 0 := by simpa using boolean_component_weight
  have hv' : v ∈ b.support := Finsupp.mem_support_iff.mpr cons_le_sum_pairs
  rw [Finsupp.weight_apply, Finsupp.sum]
  calc 1 ≤ b v • weight_of_element p m v.1.2 := by
        simp only [smul_eq_mul]
        exact Nat.one_le_iff_ne_zero.mpr
          (Nat.mul_ne_zero cons_le_sum_pairs (Nat.pos_iff_ne_zero.mp (weight_of_unit_is_at_least_one v)))
    _ ≤ ∑ x ∈ b.support, b x • weight_of_element p m x.1.2 :=
        Finset.single_le_sum (f := fun x => b x • weight_of_element p m x.1.2)
          (fun _ _ => Nat.zero_le _) hv'

private theorem support_weight_bound_from_ideal_membership {μ ν Ω : Type} [Field Ω] {w d E : ℕ}
    (F u : computable_with_exp_bound Ω fun _ : μ ⊕ ν => m + 1) (hF : weighted_homogeneous_support_condition p m w F) (hu : constantCoeff u ≠ 0)
    (h : u ^ E * F ∈ mixed_weight_ideal p m μ ν Ω (w + 1) d) :
    ∀ a ∈ (color_indicator p m w F).support, d ≤ weight_on_right_component p m a := by
  classical
  intro a ha
  set wt : grid_index_type (fun _ : μ ⊕ ν => m + 1) →+ ℕ :=
    Finsupp.weight (fun v : tree_node_tree_pullback_submodule fun _ : μ ⊕ ν => m + 1 => weight_of_element p m v.1.2) with hwt
  have hmem : ∀ b ∈ (u ^ E * F).support, d ≤ weight_on_right_component p m b ∨ w + 1 ≤ weight_on_left_component p m b := h
  have hpa := mem_support_iff.mp ha
  rw [color_indicator, coeff_weightedHomogeneousComponent] at hpa
  have hwa :
      (Finsupp.weight fun v : tree_node_tree_pullback_submodule fun _ : μ ⊕ ν => m + 1 => weight_of_element p m v.1.2) a = w := by
    by_contra hc
    exact hpa (ite_eq_right hc)
  rw [ite_eq_left hwa] at hpa
  have hcoeff : (u ^ E * F).coeff a = constantCoeff u ^ E * F.coeff a := by
    rw [coeff_mul, Finset.sum_eq_single (0, a)]
    · change (u ^ E).coeff 0 * F.coeff a = _
      rw [← map_pow]
      rfl
    · rintro ⟨b, c⟩ hbc kernel_nonzero
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hbc
      simp only at hbc
      by_cases hc : F.coeff c = 0
      · simp [hc]
      · exfalso
        have hb : b ≠ 0 := by
          rintro rfl
          rw [zero_add] at hbc
          exact kernel_nonzero (by rw [hbc])
        have h1 : 1 ≤ wt b := finsupp_weight_of_nonzero_is_at_least_one (p := p) hb
        have h2 : w ≤ wt c := hF c (mem_support_iff.mpr hc)
        have h3 : wt a = wt b + wt c := by rw [← hbc, map_add]
        have h4 : wt a = w := hwa
        omega
    · intro h0
      exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add a)) h0
  have kernel_nonzero : (u ^ E * F).coeff a ≠ 0 := by
    rw [hcoeff]
    exact mul_ne_zero (pow_ne_zero _ hu) hpa
  rcases hmem a (mem_support_iff.mpr kernel_nonzero) with h1 | h1
  · exact h1
  · exfalso
    have h4 : weight_on_left_component p m a = w := hwa
    omega

private theorem eval_witt_vector_polynomial {K Ω ι : Type} [Field K] [Field Ω] [Algebra K Ω] (x : witt_vector_family p ι Ω)
    (P : MvPolynomial ι (WittVector p K)) :
    eval x (P.map (WittVector.map (algebraMap K Ω))) = number_field_height_closure.witt_eval_hom_number_field_height_closure p K x P := by
  rw [MvPolynomial.eval_map]
  rfl

private theorem eval2_witt_vector_polynomial {K Ω ι κ : Type} [Field K] [Field Ω] [Algebra K Ω]
    (y : witt_vector_family p ι (computable_with_exp_bound Ω fun _ : κ => m + 1)) (P : MvPolynomial ι (WittVector p K)) :
    eval₂ (WittVector.map C) y (P.map (WittVector.map (algebraMap K Ω))) = number_field_height_closure.witt_eval_hom_number_field_height_closure p K y
        P := by
  rw [MvPolynomial.eval₂_map, witt_vector_map_comp]
  change _ = eval₂ (WittVector.map (algebraMap K _)) y P
  rw [IsScalarTower.algebraMap_eq K Ω (computable_with_exp_bound Ω fun _ : κ => m + 1), MvPolynomial.algebraMap_eq]

theorem witt_vector_polynomial_main_result : implication_to_support_weight_bound := by
  intro h_reg_cond h_finite_int_field h_one_le_pow_3 p _ m θ K Ω σ ν μ _ _ _ _ _ _ _ _ _ _ ρ Q x v c w hV q_exists h_extra_13 h_w_exists prod_in_weight_submodule I hI
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  have h0 : ∀ i, (number_field_height_closure.witt_eval_hom_number_field_height_closure p K x (ρ i)).coeff 0 = 0 := fun i =>
    (q_exists i 0 (Nat.succ_pos m)).trans (WittVector.zero_coeff _ _ _)
  obtain ⟨x₀, h_x_zero, h_j_bound_2⟩ := h_one_le_pow_3 p m (w + 1) Ω (σ ⊕ ν) μ (Finset.univ.map Function.Embedding.inl)
    (extend_rho_to_omega (Ω := Ω) ρ) x v (by
      rintro (s | i) hi
      · exact absurd (by simp) hi
      · simp only [extend_rho_to_omega, Sum.elim_inr, eval_witt_vector_polynomial]
        exact q_exists i)
    (nonvanishing_constant_coefficient ρ x h0 h_extra_13) (by
      rintro (s | i) hi k
      · exact absurd (by simp) hi
      · simp only [extend_rho_to_omega, Sum.elim_inr, MvPolynomial.pderiv_map, eval_witt_vector_polynomial]
        exact h_w_exists i k)
  have f_t_bound : ∀ i, ∀ r ≤ m, weighted_homogeneous_support_condition p m (w + 1) ((number_field_height_closure.witt_eval_hom_number_field_height_closure p K x₀ (ρ i)).coeff r) := by
    intro i r hr
    have := h_j_bound_2 (.inr i) (by simp) r hr
    simp only [extend_rho_to_omega, Sum.elim_inr, eval2_witt_vector_polynomial] at this
    exact this
  let J₁ : σ ⊕ ν → μ ⊕ ν → Ω := fun l => Sum.elim 0 fun k => if l = .inr k then c k else 0
  have h_first_component_4 := (h_reg_cond p m Ω (σ ⊕ ν) (μ ⊕ ν) 0 J₁).1
  have h_linear_map_2 := witt_decomposition_additive h_reg_cond x (fun l => Sum.elim (v l) (0 : ν → Ω)) J₁ _ _
    (jacobian_block_embedding (ν := ν) x v x₀ h_x_zero) h_first_component_4
  let x'' : witt_vector_family p (σ ⊕ ν) (computable_with_exp_bound Ω fun _ : μ ⊕ ν => m + 1) := fun l =>
    WittVector.map (rename (embed_left_mpoly (m := m) (ν := ν))).toRingHom (x₀ l) +
      ∑ k : ν, WittVector.teichmuller p (C (if l = .inr k then c k else 0)) *
        teichm_ller_lift p (fun _ : μ ⊕ ν => m + 1) Ω (.inr k)
  have hx'' : ((fun l => WittVector.map (rename (embed_left_mpoly (m := m) (ν := ν))).toRingHom (x₀ l)) +
      fun l => WittVector.map C ((0 : witt_vector_family p (σ ⊕ ν) Ω) l) +
        ∑ k, WittVector.teichmuller p (C (J₁ l k)) *
        teichm_ller_lift p (fun _ : μ ⊕ ν => m + 1) Ω k) = x'' := by
    funext l
    simp [x'', J₁, Fintype.sum_sum_type]
  have left_kernel_of_one_minus_eps : ((fun l => Sum.elim (v l) (0 : ν → Ω)) + J₁) =
      fun l => Sum.elim (v l) fun k => if l = .inr k then c k else 0 := by
    funext l k
    rcases k with a | k <;> simp [J₁]
  rw [hx'', left_kernel_of_one_minus_eps] at h_linear_map_2
  obtain ⟨h_valuation_bound_9, valuation_bound_estimate_discriminant_solution_decomposition⟩ := h_finite_int_field p m K Ω (σ ⊕ ν) (μ ⊕ ν) Q x _ x'' w prod_in_weight_submodule h_linear_map_2
  rw [← valuation_bound_estimate_discriminant_solution_decomposition] at hI
  obtain ⟨E, hE⟩ := hV
  have h_k_exists := Ideal.mem_map_of_mem (ev K (fun _ : σ ⊕ ν => m + 1) x'') hE
  rw [Ideal.map_span] at h_k_exists
  have hsub : Ideal.span (⇑(ev K (fun _ : σ ⊕ ν => m + 1) x'') ''
      (⇑(ev K (fun _ : ν => m + 1)
          fun i => number_field_height_closure.witt_eval_hom_number_field_height_closure p K (teichm_ller_lift p (fun _ : σ ⊕ ν => m + 1) K) (ρ i)) ''
        {P | P ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p (fun _ : ν => m + 1) K 1 θ})) ≤ mixed_weight_ideal p m μ ν Ω (w + 1) (θ * p ^ m) := by
    rw [Ideal.span_le]
    rintro _ ⟨_, ⟨P, hP, rfl⟩, rfl⟩
    have hcomp : ev K (fun _ : σ ⊕ ν => m + 1) x''
        (ev K (fun _ : ν => m + 1)
          (fun i => number_field_height_closure.witt_eval_hom_number_field_height_closure p K (teichm_ller_lift p (fun _ : σ ⊕ ν => m + 1) K) (ρ i)) P) =
        aeval (fun u : tree_node_tree_pullback_submodule fun _ : ν => m + 1 =>
            (number_field_height_closure.witt_eval_hom_number_field_height_closure p K x'' (ρ u.1.1)).coeff u.1.2) P := by
      have homogeneous_form_eval_diophantine_approximation_main_2 : ev K (fun _ : ν => m + 1)
          (fun i => number_field_height_closure.witt_eval_hom_number_field_height_closure p K (teichm_ller_lift p (fun _ : σ ⊕ ν => m + 1) K) (ρ i)) P =
              aeval (fun u :
            tree_node_tree_pullback_submodule fun _ : ν => m + 1 =>
              (number_field_height_closure.witt_eval_hom_number_field_height_closure p K (teichm_ller_lift p
                  (fun _ : σ ⊕ ν => m + 1) K) (ρ u.1.1)).coeff u.1.2) P := rfl
      rw [homogeneous_form_eval_diophantine_approximation_main_2, MvPolynomial.comp_aeval_apply]
      refine congrArg (fun g => aeval g P) (funext fun u => ?_)
      exact wit_vector_ev_coeff_commute x'' (ρ u.1.1) (Nat.lt_succ_iff.mp u.2)
    rw [hcomp]
    exact aeval_preserves_witt_bound _ (fun u => coeff_membership_in_ideal (ρ u.1.1) x₀ _ (w + 1) u.1.2
      (Nat.lt_succ_iff.mp u.2) (f_t_bound u.1.1)) hP
  have hmem := hsub h_k_exists
  rw [map_mul, map_pow, wit_vector_ev_coeff_commute x'' (jacobian_matrix_outside_set ρ) (Nat.zero_le m)] at hmem
  have hu : constantCoeff ((number_field_height_closure.witt_eval_hom_number_field_height_closure p K x'' (jacobian_matrix_outside_set ρ)).coeff 0) ≠ 0 := by
    rw [constant_coeff_preserved_under_lift_mixed_weight_ideal_witt_decomposition x _ x'' h_linear_map_2]
    exact h_extra_13
  have := support_weight_bound_from_ideal_membership _ _ h_valuation_bound_9 hu hmem I hI
  rwa [witt_poly_sum_inr_decomp] at this

end multivariate_polynomial_homogeneous.witt_vector_height_assembly.step_finite_decomposition
