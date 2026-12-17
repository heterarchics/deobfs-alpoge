module
public import Proofs.discriminant_linear_polynomial

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open MvPolynomial

variable {ι : Type} [DecidableEq ι]

omit [DecidableEq ι] in
private lemma mv_poly_univariate_decomposition {S : Set ι} {w : ι} (f : MvPolynomial ι ℤ)
    (hf : f ∈ supported ℤ (insert w S)) :
    ∃ p : Polynomial (supported ℤ S), Polynomial.aeval (X w) p = f := by
  rw [supported_eq_adjoin_X] at hf
  have hle : Algebra.adjoin ℤ (X '' insert w S) ≤
      ((Polynomial.aeval (R := supported ℤ S) (X w : MvPolynomial ι ℤ)).range.restrictScalars
        ℤ) := by
    rw [Algebra.adjoin_le_iff]
    rintro _ ⟨v, boolean_component_weight, rfl⟩
    rcases boolean_component_weight with rfl | boolean_component_weight
    · exact ⟨Polynomial.X, Polynomial.aeval_X _⟩
    · exact ⟨Polynomial.C ⟨X v, (X_mem_supported).2 boolean_component_weight⟩, by simp⟩
  exact hle hf

omit [DecidableEq ι] in
private lemma aeval_poly_in_supported {S : Set ι} {w : ι} (p : Polynomial (supported ℤ S)) :
    Polynomial.aeval (X w : MvPolynomial ι ℤ) p ∈ supported ℤ (insert w S) := by
  rw [Polynomial.aeval_eq_sum_range]
  refine Subalgebra.sum_mem _ fun i _ => ?_
  rw [Algebra.smul_def]
  refine Subalgebra.mul_mem _ ?_ (Subalgebra.pow_mem _ ((X_mem_supported).2 (Set.mem_insert w S)) _)
  exact supported_mono (Set.subset_insert w S) (p.coeff i).2

omit [DecidableEq ι] in
private lemma derivative_commutes_with_univariate_eval {S : Set ι} {w : ι} (hw : w ∉ S) (p : Polynomial (supported ℤ S)) :
    pderiv w (Polynomial.aeval (X w : MvPolynomial ι ℤ) p) =
      Polynomial.aeval (X w : MvPolynomial ι ℤ) (Polynomial.derivative p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial n a =>
    have ha : pderiv w (a : MvPolynomial ι ℤ) = 0 := by
      apply pderiv_eq_zero_of_notMem_vars
      intro hmem
      exact hw ((mem_supported.mp a.2) hmem)
    have hC : ∀ (b : supported ℤ S) (m : ℕ), Polynomial.aeval (X w : MvPolynomial ι ℤ)
        (Polynomial.C b * Polynomial.X ^ m) = (b : MvPolynomial ι ℤ) * X w ^ m := by
      intro b m
      rw [map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
      rfl
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.derivative_C_mul_X_pow, hC, hC,
      Derivation.leibniz, Derivation.leibniz_pow, pderiv_X_self, ha, smul_zero, add_zero,
      smul_eq_mul, smul_eq_mul, mul_one]
    push_cast
    ring

omit [DecidableEq ι] in
private lemma ideal_coefficient_membership_gaussian_theta_transformations {S : Set ι} {w : ι} (P : Ideal (MvPolynomial ι ℤ)) (N : ℕ)
    (exists_orthogonal_nilpotent_element : ∀ q : Polynomial (supported ℤ S), Polynomial.aeval (X w : MvPolynomial ι ℤ) q ∈ P →
      q.natDegree < N → (q.leadingCoeff : MvPolynomial ι ℤ) ∈ P)
    (p : Polynomial (supported ℤ S)) (hp : Polynomial.aeval (X w : MvPolynomial ι ℤ) p ∈ P)
    (hN : p.natDegree < N) (a : ℕ) : (p.coeff a : MvPolynomial ι ℤ) ∈ P := by
  suffices H : ∀ n, ∀ p : Polynomial (supported ℤ S), p.natDegree = n →
      Polynomial.aeval (X w : MvPolynomial ι ℤ) p ∈ P → p.natDegree < N →
      ∀ a, (p.coeff a : MvPolynomial ι ℤ) ∈ P from H _ p rfl hp hN a
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro p hpn hp hN a
  have hlc : (p.leadingCoeff : MvPolynomial ι ℤ) ∈ P := exists_orthogonal_nilpotent_element p hp hN
  have hsplit := Polynomial.eraseLead_add_C_mul_X_pow p
  have log_height_bound_2 : Polynomial.aeval (X w : MvPolynomial ι ℤ)
      (Polynomial.C p.leadingCoeff * Polynomial.X ^ p.natDegree) ∈ P := by
    rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
    exact P.mul_mem_right _ hlc
  have h_prod_bound_2 : Polynomial.aeval (X w : MvPolynomial ι ℤ) p.eraseLead ∈ P := by
    have h1 := congrArg (Polynomial.aeval (X w : MvPolynomial ι ℤ)) hsplit
    rw [map_add] at h1
    have h2 : Polynomial.aeval (X w : MvPolynomial ι ℤ) p.eraseLead =
        Polynomial.aeval (X w : MvPolynomial ι ℤ) p - Polynomial.aeval (X w : MvPolynomial ι ℤ)
          (Polynomial.C p.leadingCoeff * Polynomial.X ^ p.natDegree) := by
      rw [← h1]; ring
    rw [h2]
    exact P.sub_mem hp log_height_bound_2
  by_cases ha : a = p.natDegree
  · subst ha
    exact hlc
  · have hc : p.coeff a = p.eraseLead.coeff a := (Polynomial.eraseLead_coeff_of_ne a ha).symm
    rw [hc]
    rcases Polynomial.eraseLead_natDegree_lt_or_eraseLead_eq_zero p with hlt | h0
    · exact ih _ (hpn ▸ hlt) _ rfl h_prod_bound_2 (lt_trans hlt hN) a
    · rw [h0, Polynomial.coeff_zero]
      simp

private lemma division_by_polynomial_in_ball {A : Type*} [CommRing A] (g p : Polynomial A)
    (hg : 0 < g.natDegree) : ∃ (n : ℕ) (q r : Polynomial A),
      Polynomial.C (g.leadingCoeff ^ n) * p = q * g + r ∧ r.natDegree < g.natDegree := by
  induction h : p.natDegree using Nat.strong_induction_on generalizing p with
  | _ m ih =>
  by_cases hlt : p.natDegree < g.natDegree
  · exact ⟨0, 0, p, by simp, hlt⟩
  push Not at hlt
  set k := p.natDegree - g.natDegree with hk
  set p' := Polynomial.C g.leadingCoeff * p -
    Polynomial.C p.leadingCoeff * Polynomial.X ^ k * g with hp'
  have hm : 0 < m := h ▸ lt_of_lt_of_le hg hlt
  have hle : p'.natDegree ≤ m := by
    refine (Polynomial.natDegree_sub_le_of_le (m := m) (n := m) ?_ ?_).trans (by simp)
    · exact (Polynomial.natDegree_C_mul_le _ _).trans h.le
    · refine (Polynomial.natDegree_mul_le).trans ?_
      have := Polynomial.natDegree_C_mul_X_pow_le p.leadingCoeff k
      omega
  have hcoeff : p'.coeff m = 0 := by
    rw [hp', Polynomial.coeff_sub, Polynomial.coeff_C_mul, mul_assoc, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow_mul', ← h]
    have hkp : k ≤ p.natDegree := by omega
    have : p.natDegree - k = g.natDegree := by omega
    simp only [hkp, ↓reduceIte, this, Polynomial.coeff_natDegree]
    ring
  have total_coeff_degree : p'.natDegree < m := by
    refine lt_of_le_of_ne hle fun heq => ?_
    have h0 : p'.leadingCoeff = 0 := by rw [Polynomial.leadingCoeff, heq, hcoeff]
    rw [Polynomial.leadingCoeff_eq_zero] at h0
    rw [h0, Polynomial.natDegree_zero] at heq
    omega
  obtain ⟨n, q, r, hqr, hr⟩ := ih _ total_coeff_degree p' rfl
  refine ⟨n + 1, q + Polynomial.C (g.leadingCoeff ^ n * p.leadingCoeff) * Polynomial.X ^ k, r,
    ?_, hr⟩
  rw [hp'] at hqr
  simp only [map_pow, map_mul] at hqr ⊢
  linear_combination hqr

private lemma triangular_system_existence (V : implicit_function_data_gaussian_theta_transformations ι) (r : ι → ℕ)
    (hr : Set.InjOn r (V.dependent : Set ι))
    (h : ∀ i : V.dependent, ∀ v ∈ (V.eqn i).vars, v ∈ V.dependent → r v ≤ r i) :
    V.triangular_system := by
  let : LinearOrder V.dependent := LinearOrder.lift' (fun x : V.dependent => r x.1)
    (fun a b hab => Subtype.ext (hr a.2 b.2 hab))
  let o : Fin V.dependent.card ≃o V.dependent :=
    monoEquivOfFin V.dependent (Fintype.card_coe V.dependent)
  refine ⟨o.toEquiv, fun i v boolean_component_weight => ?_⟩
  by_cases h_denominator_one : v ∈ V.dependent
  · right
    refine ⟨o.symm ⟨v, h_denominator_one⟩, ?_, by simp⟩
    rw [← o.le_iff_le, o.apply_symm_apply]
    exact h _ v boolean_component_weight h_denominator_one
  · exact Or.inl h_denominator_one

private lemma jacobian_determinant_diagonal (D : Finset ι) (G : ι → MvPolynomial ι ℤ) (r : ι → ℕ)
    (hr : Function.Injective r) (h : ∀ v ∈ D, G v ∈ supported ℤ {u | r u ≤ r v}) :
    (Matrix.of fun i j : D => pderiv (j : ι) (G i)).det = ∏ i : D, pderiv (i : ι) (G i) := by
  let : LinearOrder D := LinearOrder.lift' (fun x : D => r x.1)
    (fun a b hab => Subtype.ext (hr hab))
  refine (Matrix.det_of_isLowerTriangular _ ?_).trans (by simp)
  intro i j hij
  have hij' : r i.1 < r j.1 := OrderDual.toDual_lt_toDual.1 hij
  simp only [Matrix.of_apply]
  apply pderiv_eq_zero_of_notMem_vars
  intro hj
  have := (mem_supported.1 (h i.1 i.2)) hj
  simp only [Set.mem_ofPred_eq] at this
  omega

variable [Fintype ι]

private def first_k_variables (e : ι ≃ Fin (Fintype.card ι)) (k : ℕ) : Set ι := {v | (e v : ℕ) < k}

omit [DecidableEq ι] [Fintype ι] in
private lemma prime_ideal_coefficient_clearing {S : Set ι} {w : ι} (P : Ideal (MvPolynomial ι ℤ)) [P.IsPrime]
    (J : Ideal (MvPolynomial ι ℤ)) (p : Polynomial (supported ℤ S))
    (hc : ∀ a, ∃ h ∉ P, h * (p.coeff a : MvPolynomial ι ℤ) ∈ J) :
    ∃ h ∉ P, h * Polynomial.aeval (X w : MvPolynomial ι ℤ) p ∈ J := by
  classical
  choose hh h_bound_3 h_choose_7 using hc
  refine ⟨∏ a ∈ p.support, hh a, ?_, ?_⟩
  · intro hmem
    obtain ⟨a, -, ha⟩ := Ideal.IsPrime.prod_mem_iff.1 hmem
    exact h_bound_3 a ha
  · rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum, Finset.mul_sum]
    refine J.sum_mem fun a ha => ?_
    rw [← Finset.prod_erase_mul _ _ ha]
    have : (algebraMap (supported ℤ S) (MvPolynomial ι ℤ)) (p.coeff a) =
        (p.coeff a : MvPolynomial ι ℤ) := rfl
    rw [this, mul_assoc, ← mul_assoc (hh a)]
    exact J.mul_mem_left _ (J.mul_mem_right _ (h_choose_7 a))

omit [DecidableEq ι] in
private lemma prime_ideal_triangular_generation (P : Ideal (MvPolynomial ι ℤ)) [P.IsPrime]
    (hP : ∀ c : ℤ, (c : MvPolynomial ι ℤ) ∈ P → c = 0) (e : ι ≃ Fin (Fintype.card ι)) :
    ∀ k ≤ Fintype.card ι, ∃ (D : Finset ι) (G : ι → MvPolynomial ι ℤ),
      (∀ v ∈ D, (e v : ℕ) < k) ∧
      (∀ v ∈ D, G v ∈ P ∧ G v ∈ supported ℤ {u | (e u : ℕ) ≤ e v} ∧ pderiv v (G v) ∉ P) ∧
      ∀ f ∈ P, f ∈ supported ℤ (first_k_variables e k) → ∃ h ∉ P, h * f ∈ Ideal.span (G '' D) := by
  classical
  have house_one_le_one_house_function_and_theta_polynomials : (1 : MvPolynomial ι ℤ) ∉ P :=
    (Ideal.ne_top_iff_one P).1 (Ideal.IsPrime.ne_top inferInstance)
  intro k hk
  induction k with
  | zero =>
    refine ⟨∅, fun _ => 0, by simp, by simp, ?_⟩
    intro f hf bilinear_form_sub_left
    have h0 : first_k_variables e 0 = ∅ := by ext v; simp [first_k_variables]
    rw [h0, supported_empty] at bilinear_form_sub_left
    obtain ⟨c, rfl⟩ := Algebra.mem_bot.1 bilinear_form_sub_left
    have hc : c = 0 := hP c (by simpa using hf)
    exact ⟨1, house_one_le_one_house_function_and_theta_polynomials, by simp [hc]⟩
  | succ k ih =>
    obtain ⟨D, G, hD, hG, h_main_bound_3⟩ := ih (by omega)
    set w : ι := e.symm ⟨k, by omega⟩ with hw
    have e_x_times_x_minus_one : (e w : ℕ) = k := by simp [hw]
    have h_algebraic_indep : first_k_variables e (k + 1) = insert w (first_k_variables e k) := by
      ext v
      simp only [first_k_variables, Set.mem_ofPred_eq, Set.mem_insert_iff]
      constructor
      · intro h
        rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | h
        · exact Or.inr h
        · left
          apply e.injective
          ext
          simp [hw, h]
      · rintro (rfl | h) <;> omega
    have w_in_s : w ∉ first_k_variables e k := by simp [first_k_variables, e_x_times_x_minus_one]
    have h_witness_60 : w ∉ D := fun h => by have := hD w h; omega
    have hcoe : ∀ a : supported ℤ (first_k_variables e k),
        (algebraMap (supported ℤ (first_k_variables e k)) (MvPolynomial ι ℤ)) a =
          (a : MvPolynomial ι ℤ) := fun a => rfl
    by_cases not_indep_x : ∃ m, ∃ q : Polynomial (supported ℤ (first_k_variables e k)),
        Polynomial.aeval (X w : MvPolynomial ι ℤ) q ∈ P ∧
          (q.leadingCoeff : MvPolynomial ι ℤ) ∉ P ∧ q.natDegree = m
    · obtain ⟨g, integer_primitive, h_find_spec_3, hgd⟩ := Nat.find_spec not_indep_x
      have exists_orthogonal_nilpotent_element : ∀ q : Polynomial (supported ℤ (first_k_variables e k)),
          Polynomial.aeval (X w : MvPolynomial ι ℤ) q ∈ P → q.natDegree < g.natDegree →
            (q.leadingCoeff : MvPolynomial ι ℤ) ∈ P := by
        intro q hq h_fourth_component_3
        by_contra hlc
        exact Nat.find_min not_indep_x (hgd ▸ h_fourth_component_3) ⟨q, hq, hlc, rfl⟩
      have hd : 0 < g.natDegree := by
        rw [Nat.pos_iff_ne_zero]
        intro h0
        apply h_find_spec_3
        rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.aeval_C, hcoe] at integer_primitive
        simpa [Polynomial.leadingCoeff, h0] using integer_primitive
      refine ⟨insert w D, Function.update G w (Polynomial.aeval (X w : MvPolynomial ι ℤ) g),
        ?_, ?_, ?_⟩
      · intro v boolean_component_weight
        rcases Finset.mem_insert.1 boolean_component_weight with rfl | boolean_component_weight
        · omega
        · have := hD v boolean_component_weight; omega
      · intro v boolean_component_weight
        rcases Finset.mem_insert.1 boolean_component_weight with rfl | boolean_component_weight
        · simp only [Function.update_self]
          refine ⟨integer_primitive, ?_, ?_⟩
          · refine supported_mono ?_ (aeval_poly_in_supported g)
            intro u hu
            simp only [Set.mem_insert_iff, first_k_variables, Set.mem_ofPred_eq] at hu ⊢
            rcases hu with rfl | hu <;> omega
          · rw [derivative_commutes_with_univariate_eval w_in_s]
            intro homogeneous_poly_deriv_at_zero
            have hlt : (Polynomial.derivative g).natDegree < g.natDegree :=
              Polynomial.natDegree_derivative_lt hd.ne'
            have co_intertwining := ideal_coefficient_membership_gaussian_theta_transformations P g.natDegree exists_orthogonal_nilpotent_element _ homogeneous_poly_deriv_at_zero hlt (g.natDegree - 1)
            rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hd] at co_intertwining
            have hcast : (((g.natDegree - 1 : ℕ) : supported ℤ (first_k_variables e k)) + 1 :
                supported ℤ (first_k_variables e k)) =
                  ((g.natDegree : ℕ) : supported ℤ (first_k_variables e k)) := by
              rw [← Nat.cast_add_one, Nat.sub_add_cancel hd]
            rw [hcast, Subalgebra.coe_mul] at co_intertwining
            rcases (inferInstance : P.IsPrime).mem_or_mem co_intertwining with h1 | h1
            · exact h_find_spec_3 h1
            · have h2 : ((g.natDegree : ℤ) : MvPolynomial ι ℤ) ∈ P := by
                rw [Int.cast_natCast]; exact h1
              have := hP _ h2
              omega
        · have hvw : v ≠ w := fun h => h_witness_60 (h ▸ boolean_component_weight)
          simp only [Function.update_of_ne hvw]
          exact hG v boolean_component_weight
      · intro f hf bilinear_form_sub_left
        rw [h_algebraic_indep] at bilinear_form_sub_left
        obtain ⟨p, rfl⟩ := mv_poly_univariate_decomposition f bilinear_form_sub_left
        obtain ⟨n, Q, r, log_height_division_bound, hr⟩ := division_by_polynomial_in_ball g p hd
        have homogeneous_form_eval_diophantine_approximation_main_2 := congrArg (Polynomial.aeval (X w : MvPolynomial ι ℤ)) log_height_division_bound
        simp only [map_mul, map_add, Polynomial.aeval_C, hcoe, SubmonoidClass.coe_pow] at homogeneous_form_eval_diophantine_approximation_main_2
        have h_aeval_in_p_2 : Polynomial.aeval (X w : MvPolynomial ι ℤ) r ∈ P := by
          have : Polynomial.aeval (X w : MvPolynomial ι ℤ) r =
              (g.leadingCoeff : MvPolynomial ι ℤ) ^ n * Polynomial.aeval (X w) p -
                Polynomial.aeval (X w) Q * Polynomial.aeval (X w) g := by
            rw [homogeneous_form_eval_diophantine_approximation_main_2]; ring
          rw [this]
          exact P.sub_mem (P.mul_mem_left _ hf) (P.mul_mem_left _ integer_primitive)
        have hrc : ∀ a, ∃ h ∉ P, h * (r.coeff a : MvPolynomial ι ℤ) ∈ Ideal.span (G '' D) :=
          fun a => h_main_bound_3 _ (ideal_coefficient_membership_gaussian_theta_transformations P g.natDegree exists_orthogonal_nilpotent_element r h_aeval_in_p_2 hr a) (r.coeff a).2
        obtain ⟨h', h_coeff_clearing, h_prime_clearing⟩ := prime_ideal_coefficient_clearing (w := w) P _ r hrc
        have hsub : Ideal.span (G '' D) ≤ Ideal.span (Function.update G w
            (Polynomial.aeval (X w : MvPolynomial ι ℤ) g) '' ↑(insert w D)) := by
          apply Ideal.span_mono
          rintro _ ⟨v, boolean_component_weight, rfl⟩
          have hvw : v ≠ w := fun h => h_witness_60 (h ▸ boolean_component_weight)
          exact ⟨v, by simp [boolean_component_weight], by simp [Function.update_of_ne hvw]⟩
        refine ⟨h' * (g.leadingCoeff : MvPolynomial ι ℤ) ^ n, ?_, ?_⟩
        · intro hm
          rcases (inferInstance : P.IsPrime).mem_or_mem hm with h1 | h1
          · exact h_coeff_clearing h1
          · exact h_find_spec_3 ((inferInstance : P.IsPrime).mem_of_pow_mem _ h1)
        · rw [mul_assoc, homogeneous_form_eval_diophantine_approximation_main_2, mul_add]
          refine Ideal.add_mem _ ?_ (hsub h_prime_clearing)
          refine Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (Ideal.subset_span ?_))
          exact ⟨w, by simp, by simp⟩
    · push Not at not_indep_x
      have exists_orthogonal_nilpotent_element : ∀ q : Polynomial (supported ℤ (first_k_variables e k)),
          Polynomial.aeval (X w : MvPolynomial ι ℤ) q ∈ P →
            (q.leadingCoeff : MvPolynomial ι ℤ) ∈ P := by
        intro q hq
        by_contra hlc
        exact not_indep_x q.natDegree q hq hlc rfl
      refine ⟨D, G, fun v boolean_component_weight => by have := hD v boolean_component_weight; omega, hG, ?_⟩
      intro f hf bilinear_form_sub_left
      rw [h_algebraic_indep] at bilinear_form_sub_left
      obtain ⟨p, rfl⟩ := mv_poly_univariate_decomposition f bilinear_form_sub_left
      have hpc : ∀ a, ∃ h ∉ P, h * (p.coeff a : MvPolynomial ι ℤ) ∈ Ideal.span (G '' D) :=
        fun a => h_main_bound_3 _ (ideal_coefficient_membership_gaussian_theta_transformations P (p.natDegree + 1)
          (fun q hq _ => exists_orthogonal_nilpotent_element q hq) p hf (Nat.lt_succ_self _) a) (p.coeff a).2
      exact prime_ideal_coefficient_clearing P _ p hpc

omit [Fintype ι] in
private lemma prime_ideal_specialization_exists [Finite ι] (P : Ideal (MvPolynomial ι ℤ)) [P.IsPrime]
    (hP : ∀ c : ℤ, (c : MvPolynomial ι ℤ) ∈ P → c = 0) :
    ∃ V : implicit_function_data_gaussian_theta_transformations ι, V.triangular_system ∧ (∀ i, V.eqn i ∈ P) ∧ V.Δ ∉ P ∧
      ∀ f ∈ P, V.Δ * f ∈ Ideal.span (Set.range V.eqn) := by
  classical
  have := Fintype.ofFinite ι
  set e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  obtain ⟨D, G, -, hG, hmul⟩ := prime_ideal_triangular_generation P hP e (Fintype.card ι) le_rfl
  have ideal_restriction_norm_bound : first_k_variables e (Fintype.card ι) = Set.univ := by
    ext v
    simp [first_k_variables]
  have cubic_diophantine_bound_for_helper_fn : ∀ f ∈ P, ∃ h ∉ P, h * f ∈ Ideal.span (G '' D) := fun f hf =>
    hmul f hf (by rw [ideal_restriction_norm_bound, supported_univ]; trivial)
  obtain ⟨T, hT⟩ := (IsNoetherian.noetherian P : P.FG)
  have key : ∀ t : T, ∃ h ∉ P, h * t ∈ Ideal.span (G '' D) := fun t =>
    cubic_diophantine_bound_for_helper_fn t (hT ▸ Submodule.subset_span t.2)
  choose H hH h_bound_76 using key
  have hr : Function.Injective fun v : ι => ((e v : Fin _) : ℕ) :=
    fun a b hab => e.injective (Fin.ext hab)
  let V : implicit_function_data_gaussian_theta_transformations ι :=
    { dependent := D
      eqn := fun i => G i
      Δ := (Matrix.of fun i j : D => pderiv (j : ι) (G i)).det * ∏ t : T, H t
      det_divides_delta := dvd_mul_right _ _ }
  have hrange : Set.range V.eqn = G '' D := by
    ext y
    simp [V]
  refine ⟨V, ?_, fun i => (hG i i.2).1, ?_, ?_⟩
  · refine triangular_system_existence V (fun v => ((e v : Fin _) : ℕ)) hr.injOn ?_
    intro i v boolean_component_weight _
    exact (mem_supported.1 (hG i i.2).2.1) boolean_component_weight
  · change _ * _ ∉ P
    rw [jacobian_determinant_diagonal D G _ hr fun v boolean_component_weight => (hG v boolean_component_weight).2.1]
    intro hmem
    rcases (Ideal.IsPrime.mul_mem_iff_mem_or_mem inferInstance).1 hmem with h | h
    · obtain ⟨i, -, hi⟩ := Ideal.IsPrime.prod_mem_iff.1 h
      exact (hG i i.2).2.2 hi
    · obtain ⟨t, -, ht⟩ := Ideal.IsPrime.prod_mem_iff.1 h
      exact hH t ht
  · intro f hf
    rw [hrange]
    rw [← hT] at hf
    induction hf using Submodule.span_induction with
    | mem x hx =>
      have H_product_rule : ∏ t : T, H t = (∏ t ∈ Finset.univ.erase ⟨x, hx⟩, H t) * H ⟨x, hx⟩ :=
        (Finset.prod_erase_mul _ _ (Finset.mem_univ _)).symm
      change _ * _ * x ∈ _
      rw [H_product_rule, mul_assoc, mul_assoc]
      exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (h_bound_76 ⟨x, hx⟩))
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add]; exact Ideal.add_mem _ hx hy
    | smul a x _ hx => rw [smul_eq_mul, mul_left_comm]; exact Ideal.mul_mem_left _ _ hx

omit [DecidableEq ι] [Fintype ι] in
private lemma aeval_vanishes_on_ideal_join {K : Type} [Field K] (x : ι → K)
    (I : Ideal (MvPolynomial ι ℤ)) (a : MvPolynomial ι ℤ) (hI : ∀ f ∈ I, aeval x f = 0)
    (ha : aeval x a = 0) : ∀ f ∈ I ⊔ Ideal.span {a}, aeval x f = 0 := by
  intro f hf
  have h : I ⊔ Ideal.span {a} ≤ RingHom.ker (aeval x : MvPolynomial ι ℤ →ₐ[ℤ] K).toRingHom :=
    sup_le (fun g hg => (RingHom.mem_ker).2 (hI g hg))
      ((Ideal.span_singleton_le_iff_mem _).2 ((RingHom.mem_ker).2 ha))
  exact (RingHom.mem_ker).1 (h hf)

omit [Fintype ι] in
private lemma finite_specialization_list_exists [Finite ι] (I : Ideal (MvPolynomial ι ℤ)) :
    ∃ L : List (implicit_function_data_gaussian_theta_transformations ι), (∀ V ∈ L, V.triangular_system ∧
      ∀ f ∈ I, V.Δ * f ∈ Ideal.span (Set.range V.eqn)) ∧
      ∀ (K : Type) [Field K] [CharZero K] (x : ι → K), (∀ f ∈ I, aeval x f = 0) →
        ∃ V ∈ L, (∀ i, aeval x (V.eqn i) = 0) ∧ aeval x V.Δ ≠ 0 := by
  induction I using IsNoetherian.induction
  rename_i I ih
  by_cases htop : I = ⊤
  · refine ⟨[], by simp, fun K _ _ x hx => ?_⟩
    exfalso
    have h1 := hx 1 (htop ▸ Submodule.mem_top)
    simp at h1
  by_cases hprime : Ideal.IsPrime I
  · by_cases hint : ∃ c : ℤ, c ≠ 0 ∧ (c : MvPolynomial ι ℤ) ∈ I
    · obtain ⟨c, hc, h_is_integral_27⟩ := hint
      refine ⟨[], by simp, fun K _ _ x hx => ?_⟩
      exfalso
      have h1 := hx _ h_is_integral_27
      simp [hc] at h1
    · have hP : ∀ c : ℤ, (c : MvPolynomial ι ℤ) ∈ I → c = 0 := fun c hc => by
        by_contra h
        exact hint ⟨c, h, hc⟩
      have := hprime
      obtain ⟨V, h_good_limit_2, prime_spec, h_prime_ideal_spec_2, h_prime_ideal_spec⟩ := prime_ideal_specialization_exists I hP
      have hlt : I < I ⊔ Ideal.span {V.Δ} := lt_of_le_of_ne le_sup_left fun h =>
        h_prime_ideal_spec_2 (h ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
      obtain ⟨L, hL, hcov⟩ := ih _ hlt
      refine ⟨V :: L, fun W hW => ?_, fun K _ _ x hx => ?_⟩
      · rcases List.mem_cons.1 hW with rfl | hW
        · exact ⟨h_good_limit_2, h_prime_ideal_spec⟩
        · exact ⟨(hL W hW).1, fun f hf => (hL W hW).2 f (Ideal.mem_sup_left hf)⟩
      · by_cases hΔ : aeval x V.Δ = 0
        · obtain ⟨W, hW, h⟩ := hcov K x (aeval_vanishes_on_ideal_join x I V.Δ hx hΔ)
          exact ⟨W, List.mem_cons_of_mem _ hW, h⟩
        · exact ⟨V, List.mem_cons_self, fun i => hx _ (prime_spec i), hΔ⟩
  · obtain ⟨a, b, hab, ha, hb⟩ : ∃ a b, a * b ∈ I ∧ a ∉ I ∧ b ∉ I := by
      rw [Ideal.isPrime_iff] at hprime
      push Not at hprime
      exact hprime htop
    have h_ideal_strict_lt : I < I ⊔ Ideal.span {a} := lt_of_le_of_ne le_sup_left fun h =>
      ha (h ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
    have ideal_strict_lt : I < I ⊔ Ideal.span {b} := lt_of_le_of_ne le_sup_left fun h =>
      hb (h ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
    obtain ⟨integer_lattice_vanishing_ideal_cone_geometry, h_analytic_on_ball, ih_result_3⟩ := ih _ h_ideal_strict_lt
    obtain ⟨sum_type_with_bool_pair, h_good_structure_bound, good_structure_prop⟩ := ih _ ideal_strict_lt
    refine ⟨integer_lattice_vanishing_ideal_cone_geometry ++ sum_type_with_bool_pair, fun W hW => ?_, fun K _ _ x hx => ?_⟩
    · rcases List.mem_append.1 hW with hW | hW
      · exact ⟨(h_analytic_on_ball W hW).1, fun f hf => (h_analytic_on_ball W hW).2 f (Ideal.mem_sup_left hf)⟩
      · exact ⟨(h_good_structure_bound W hW).1, fun f hf => (h_good_structure_bound W hW).2 f (Ideal.mem_sup_left hf)⟩
    · have h0 : aeval x a * aeval x b = 0 := by rw [← map_mul]; exact hx _ hab
      rcases mul_eq_zero.1 h0 with h | h
      · obtain ⟨W, hW, hW'⟩ := ih_result_3 K x (aeval_vanishes_on_ideal_join x I a hx h)
        exact ⟨W, List.mem_append_left _ hW, hW'⟩
      · obtain ⟨W, hW, hW'⟩ := good_structure_prop K x (aeval_vanishes_on_ideal_join x I b hx h)
        exact ⟨W, List.mem_append_right _ hW, hW'⟩

public theorem effective_nullstellensatz_main_gaussian_theta_transformations : effective_nullstellensatz_gaussian_theta_transformations_3 := by
  intro ι κ _ _ _ ρ
  obtain ⟨L, hL, hcov⟩ := finite_specialization_list_exists (Ideal.span (Set.range ρ))
  have hmem : ∀ s : Fin L.length, L.get s ∈ L := fun s => List.get_mem L s
  refine ⟨L.length, fun s => L.get s, fun s => (hL _ (hmem s)).1,
    fun s j => (hL _ (hmem s)).2 _ (Ideal.subset_span ⟨j, rfl⟩), fun K _ _ x hx => ?_⟩
  have hI : ∀ f ∈ Ideal.span (Set.range ρ), aeval x f = 0 := by
    intro f hf
    have h : Ideal.span (Set.range ρ) ≤
        RingHom.ker (aeval x : MvPolynomial ι ℤ →ₐ[ℤ] K).toRingHom :=
      Ideal.span_le.2 (by rintro _ ⟨j, rfl⟩; exact (RingHom.mem_ker).2 (hx j))
    exact (RingHom.mem_ker).1 (h hf)
  obtain ⟨V, hV, h⟩ := hcov K x hI
  obtain ⟨s, rfl⟩ := List.mem_iff_get.1 hV
  exact ⟨s, h⟩

end bounded_height_framework.gaussian_theta_transformations
