module
public import Proofs.diophantine_approx_bound_3
public import Proofs.multiplicative_height_bounds
public import Proofs.derivation_transcendence_basis

@[expose] public section

noncomputable section
open NumberField Height IsDedekindDomain Module MvPolynomial

namespace bounded_height_framework.V.homogeneous_aeval_and_localization

theorem algebraic_dependence_polynomial_relation {K : Type} [Field K] [Algebra ℚ K] {n : ℕ} {t : Fin n → K}
    (ht : AlgebraicIndependent ℚ t) {y : K}
    (hy : ¬ AlgebraicIndependent ℚ (Fin.cons y t : Fin (n + 1) → K)) :
    ∃ (L : ℕ) (Q : Fin (L + 1) → MvPolynomial (Fin n) ℚ),
      ∑ l, aeval t (Q l) * y ^ (l : ℕ) = 0 ∧ aeval t (Q (Fin.last L)) ≠ 0 := by
  rw [algebraicIndependent_iff] at hy
  push Not at hy
  obtain ⟨R, r_nonneg, hR⟩ := hy
  set p := finSuccEquiv ℚ n R with hp
  have hp0 : p ≠ 0 := fun h => hR ((finSuccEquiv ℚ n).injective (h.trans (map_zero _).symm))
  have key : (Polynomial.eval₂RingHom (aeval t).toRingHom y).toRatAlgHom.comp (finSuccEquiv ℚ n).toAlgHom =
      aeval (Fin.cons y t : Fin (n + 1) → K) := by
    refine MvPolynomial.algHom_ext fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [finSuccEquiv_X_zero]
    · simp [finSuccEquiv_X_succ]
  have h1 : aeval (Fin.cons y t : Fin (n + 1) → K) R = Polynomial.eval₂ (aeval t).toRingHom y p := by
    rw [← key]
    rfl
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range (fun i => (aeval t).toRingHom (p.coeff i) * y ^ i)] at h1
  refine ⟨p.natDegree, fun l => p.coeff l, ?_, ?_⟩
  · rw [← r_nonneg, h1]
    rfl
  · intro h
    have h2 : (aeval t) p.leadingCoeff = 0 := by simpa using h
    exact (Polynomial.leadingCoeff_ne_zero.2 hp0) (algebraicIndependent_iff.1 ht _ h2)

section Points

variable {K F : Type} [Field K] [Algebra ℚ K] [Field F] [CharZero F] [AdmissibleAbsValues F] {n : ℕ}

theorem slope_valuation_properties (f : Fin (n + 1) → K) (rational_in_zmultiples_implies_zero : f 0 ≠ 0) (A : Subalgebra ℚ K) (hf : ∀ i, f i ∈ A)
    (hinv : (f 0)⁻¹ ∈ A) (φ : A →ₐ[ℚ] F) :
    φ ⟨f 0, hf 0⟩ ≠ 0 ∧ φ ⟨(f 0)⁻¹, hinv⟩ = (φ ⟨f 0, hf 0⟩)⁻¹ ∧
      logHeight (Fin.cons 1 (fun j => φ ⟨f j.succ, hf j.succ⟩ * (φ ⟨f 0, hf 0⟩)⁻¹) : Fin (n + 1) → F) =
        logHeight (fun i => φ ⟨f i, hf i⟩) := by
  have h1 : φ ⟨f 0, hf 0⟩ * φ ⟨(f 0)⁻¹, hinv⟩ = 1 := by
    rw [← map_mul, ← map_one φ]
    congr 1
    exact Subtype.ext (mul_inv_cancel₀ rational_in_zmultiples_implies_zero)
  have hw0 : φ ⟨f 0, hf 0⟩ ≠ 0 := left_ne_zero_of_mul_eq_one h1
  refine ⟨hw0, eq_inv_of_mul_eq_one_right h1, ?_⟩
  have : (Fin.cons 1 (fun j => φ ⟨f j.succ, hf j.succ⟩ * (φ ⟨f 0, hf 0⟩)⁻¹) : Fin (n + 1) → F) =
      (φ ⟨f 0, hf 0⟩)⁻¹ • fun i => φ ⟨f i, hf i⟩ := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [hw0]
    · simp [mul_comm]
  rw [this, logHeight_smul_eq_logHeight _ (inv_ne_zero hw0)]

theorem log_height_bound_via_polynomial_relations {M : ℕ} (f : Fin (n + 1) → K) (rational_in_zmultiples_implies_zero : f 0 ≠ 0) (x : Fin (M + 1) → K)
    {L : Fin (M + 1) → ℕ} (Q : ∀ b, Fin (L b + 1) → MvPolynomial (Fin n) ℚ)
    (hQ : ∀ b, ∑ l, aeval (fun j => f j.succ / f 0) (Q b l) * x b ^ (l : ℕ) = 0)
    (hlead : ∀ b, aeval (fun j => f j.succ / f 0) (Q b (Fin.last (L b))) ≠ 0) :
    ∃ (E C : ℝ), 0 ≤ E ∧ ∀ (A : Subalgebra ℚ K) (hx : ∀ b, x b ∈ A) (hf : ∀ i, f i ∈ A) (_ : (f 0)⁻¹ ∈ A)
      (_ : ∀ b, (aeval (fun j => f j.succ / f 0) (Q b (Fin.last (L b))))⁻¹ ∈ A) (φ : A →ₐ[ℚ] F),
      logHeight (fun b => φ ⟨x b, hx b⟩) ≤ E * logHeight (fun i => φ ⟨f i, hf i⟩) + C := by
  choose e C coefficients_realizable_as_mvpolynomials using fun b => multivar_poly_eval_logHeight_bound (K := F) (Q b)
  refine ⟨∑ b, (e b : ℝ), ∑ b, (Multiset.card (AdmissibleAbsValues.archAbsVal (K := F)) *
    Real.log (L b + 1) + C b), Finset.sum_nonneg fun b _ => Nat.cast_nonneg _, ?_⟩
  intro A hx hf hinv hl φ
  obtain ⟨hw0, h_log_height_4, hcons⟩ := slope_valuation_properties f rational_in_zmultiples_implies_zero A hf hinv φ
  set w : Fin (n + 1) → F := fun i => φ ⟨f i, hf i⟩ with hw
  set t : Fin n → K := fun j => f j.succ / f 0 with ht
  have htA : ∀ j, t j ∈ A := fun j => by
    simp only [t, div_eq_mul_inv]
    exact A.mul_mem (hf _) hinv
  set exponential_map_definition : Fin n → A := fun j => ⟨t j, htA j⟩ with exp_map_def_eq
  set z : Fin n → F := fun j => φ ⟨f j.succ, hf j.succ⟩ * (φ ⟨f 0, hf 0⟩)⁻¹ with hz
  have hφt : ∀ j, φ (exponential_map_definition j) = z j := fun j => by
    have : exponential_map_definition j = ⟨f j.succ, hf j.succ⟩ * ⟨(f 0)⁻¹, hinv⟩ := Subtype.ext (div_eq_mul_inv _ _)
    rw [this, map_mul, h_log_height_4]
  have hcoe : ∀ q : MvPolynomial (Fin n) ℚ, ((aeval exponential_map_definition q : A) : K) = aeval t q := fun q => by
    have := comp_aeval_apply (f := exponential_map_definition) A.val q
    exact this
  have hφa : ∀ q : MvPolynomial (Fin n) ℚ, φ (aeval exponential_map_definition q) = aeval z q := fun q => by
    rw [comp_aeval_apply]
    exact congrArg (fun g => aeval g q) (funext hφt)
  have hbound : ∀ b, logHeight₁ (φ ⟨x b, hx b⟩) ≤
      e b * logHeight w + (Multiset.card (AdmissibleAbsValues.archAbsVal (K := F)) * Real.log (L b + 1) + C b) := by
    intro b
    have hrel : (∑ l, aeval exponential_map_definition (Q b l) * (⟨x b, hx b⟩ : A) ^ (l : ℕ)) = 0 := by
      apply Subtype.val_injective
      have h := hQ b
      simp only [← hcoe] at h
      simpa using h
    have hu : (aeval exponential_map_definition (Q b (Fin.last (L b)))) * ⟨_, hl b⟩ = 1 :=
      Subtype.ext (by simp only [Subalgebra.coe_mul, hcoe, Subalgebra.coe_one]; exact mul_inv_cancel₀ (hlead b))
    have hu0 : aeval z (Q b (Fin.last (L b))) ≠ 0 := by
      rw [← hφa]
      exact left_ne_zero_of_mul_eq_one (by rw [← map_mul, hu, map_one])
    have h_sum_eval_zero : ∑ l, aeval z (Q b l) * (φ ⟨x b, hx b⟩) ^ (l : ℕ) = 0 := by
      have := congrArg φ hrel
      simp only [map_sum, map_mul, map_pow, hφa, map_zero] at this
      exact this
    have hr := logHeight_one_root_bound (fun l => aeval z (Q b l)) hu0 _ h_sum_eval_zero
    have hp := coefficients_realizable_as_mvpolynomials b z
    rw [hcons] at hp
    linarith
  calc logHeight (fun b => φ ⟨x b, hx b⟩) ≤ ∑ b, logHeight₁ (φ ⟨x b, hx b⟩) := log_height_le_sum_log_height_one_height_bounds_valuations _
    _ ≤ ∑ b, (e b * logHeight w + (Multiset.card (AdmissibleAbsValues.archAbsVal (K := F)) *
          Real.log (L b + 1) + C b)) := Finset.sum_le_sum fun b _ => hbound b
    _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_mul]

end Points

end bounded_height_framework.V.homogeneous_aeval_and_localization

namespace diophantine_approximation_height_bounds
open bounded_height_framework.V.homogeneous_aeval_and_localization

theorem main_implication_diophantine_approximation_height_bounds : uniform_linear_growth_bound → algebraic_independent_lower_bound := by
  intro hV P m f hn nonvanishing_log_representation hind F _ _ B
  classical
  set t : Fin P.n → P.K := fun j => f j.succ / f 0 with ht
  have rational_in_zmultiples_implies_zero : f 0 ≠ 0 := by
    intro h0
    have h := hind.transcendental ⟨0, hn⟩
    simp only [t, h0, div_zero] at h
    exact absurd isAlgebraic_zero h
  have not_indep_x := fun y => algebraic_dependence_polynomial_relation hind (derivations_bound_algebraic_independence P.shift_deriv (Fin.cons y t))
  choose L Q hQ hlead using fun b => not_indep_x (P.x b)
  obtain ⟨E, C1, hE, hcomp⟩ := log_height_bound_via_polynomial_relations (F := F) f rational_in_zmultiples_implies_zero P.x Q hQ hlead
  have finrank_pos_2 : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  set ε : ℝ := 1 / (2 * (E + 1)) with hε
  have h_eps_pos : 0 < ε := by positivity
  have h_eps_bound_3 : ε * E ≤ 1 / 2 := by
    have e : ε * E = E / (2 * (E + 1)) := by rw [hε]; ring
    rw [e, div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨U, C, hU⟩ := hV P m 0 (P.n + 1) f nonvanishing_log_representation (Module.finrank ℚ F) ε h_eps_pos
  set H0 : ℝ := 2 * ((Module.finrank ℚ F : ℝ) * (m * B) + ε * C1 +
    (Module.finrank ℚ F : ℝ) * (C * (1 + Real.log |(discr F : ℝ)|))) with h_alg_indep_apply
  have hfin := Northcott.finite_le (h := (logHeight₁ : F → ℝ)) H0
  set S := hfin.toFinset with hS
  set ring_int_embedding : Fin P.n := ⟨0, hn⟩ with hj0
  set g : P.K := ∏ a ∈ S, Polynomial.aeval (t ring_int_embedding) (minpoly ℚ a) with hg
  have hg0 : g ≠ 0 := Finset.prod_ne_zero_iff.2 fun a _ h =>
    (hind.transcendental ring_int_embedding) ⟨minpoly ℚ a, minpoly.ne_zero (Algebra.IsIntegral.isIntegral (R := ℚ) a), h⟩
  set E' : Finset P.K := insert (f 0)⁻¹ (insert g⁻¹
    (Finset.univ.image fun b => (aeval t (Q b (Fin.last (L b))))⁻¹)) with h_k_exists
  set A' : Subalgebra ℚ P.K := U.A ⊔ Algebra.adjoin ℚ (E' : Set P.K) with hA'
  have hsub : ∀ a ∈ E', a ∈ A' := fun a ha =>
    (le_sup_right : Algebra.adjoin ℚ (E' : Set P.K) ≤ A') (Algebra.subset_adjoin ha)
  have hxA : ∀ b, P.x b ∈ A' := fun b => (le_sup_left : U.A ≤ A') (U.x_map_in_span_singleton b)
  have hfA : ∀ i, f i ∈ A' := fun i => (le_sup_left : U.A ≤ A') (U.curve_coeff_in_ring i)
  have h_inv_f_in_a : (f 0)⁻¹ ∈ A' := hsub _ (Finset.mem_insert_self _ _)
  have hgA : g⁻¹ ∈ A' := hsub _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have inverse_in_a_prime : ∀ b, (aeval t (Q b (Fin.last (L b))))⁻¹ ∈ A' := fun b =>
    hsub _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ b))))
  have htA : ∀ j, t j ∈ A' := fun j => by
    simp only [t, div_eq_mul_inv]
    exact A'.mul_mem (hfA _) h_inv_f_in_a
  refine ⟨⟨A', U.fg.sup (Subalgebra.fg_adjoin_finset E'), hxA, hfA⟩, fun φ => ?_⟩
  by_contra hT
  push Not at hT
  have iterated_tower_bounds_2 : P.height_from_valuations (fun i => φ ⟨P.x i, hxA i⟩) ≤ B := hT
  have h1 := hU F rfl (φ.comp (Subalgebra.inclusion (le_sup_left : U.A ≤ A')))
  have e1 : (fun i => (φ.comp (Subalgebra.inclusion (le_sup_left : U.A ≤ A'))) ⟨f i, U.curve_coeff_in_ring i⟩) =
      fun i => φ ⟨f i, hfA i⟩ := rfl
  have e2 : (fun i => (φ.comp (Subalgebra.inclusion (le_sup_left : U.A ≤ A'))) ⟨P.x i, U.x_map_in_span_singleton i⟩) =
      fun i => φ ⟨P.x i, hxA i⟩ := rfl
  rw [e1, e2] at h1
  have h2 := hcomp A' hxA hfA h_inv_f_in_a inverse_in_a_prime φ
  obtain ⟨-, h_log_height_4, hcons⟩ := slope_valuation_properties f rational_in_zmultiples_implies_zero A' hfA h_inv_f_in_a φ
  have h3 : logHeight₁ (φ ⟨t ring_int_embedding, htA ring_int_embedding⟩) ≤ logHeight (fun i => φ ⟨f i, hfA i⟩) := by
    have e : (⟨t ring_int_embedding, htA ring_int_embedding⟩ : A') = ⟨f ring_int_embedding.succ, hfA _⟩ * ⟨(f 0)⁻¹, h_inv_f_in_a⟩ := Subtype.ext (div_eq_mul_inv _ _)
    rw [e, map_mul, h_log_height_4, ← hcons]
    exact logHeight_one_le_cons_height (fun j => φ ⟨f j.succ, hfA j.succ⟩ * (φ ⟨f 0, hfA 0⟩)⁻¹) ring_int_embedding
  set partial_sum_of_derivative_norms := logHeight (fun i => φ ⟨f i, hfA i⟩) with h_def_x
  set Hx := logHeight (fun i => φ ⟨P.x i, hxA i⟩) with h_remaining_5
  have h_partial_sum_nonneg : 0 ≤ partial_sum_of_derivative_norms := logHeight_nonneg _
  rw [div_le_iff₀ finrank_pos_2] at h1
  have h_coeff_eq_8 : partial_sum_of_derivative_norms ≤ (Module.finrank ℚ F : ℝ) * (m * P.height_from_valuations (fun i => φ ⟨P.x i, hxA i⟩)) + ε * Hx +
      (Module.finrank ℚ F : ℝ) * (C * (1 + Real.log |(discr F : ℝ)|)) := by
    refine h1.trans (le_of_eq ?_)
    calc _ = (Module.finrank ℚ F : ℝ) * (m * P.height_from_valuations (fun i => φ ⟨P.x i, hxA i⟩)) +
          ε * (Hx / (Module.finrank ℚ F : ℝ) * (Module.finrank ℚ F : ℝ)) +
          (Module.finrank ℚ F : ℝ) * (C * (1 + Real.log |(discr F : ℝ)|)) := by push_cast; ring
      _ = _ := by rw [div_mul_cancel₀ _ finrank_pos_2.ne']
  have hT' : (Module.finrank ℚ F : ℝ) * (m * P.height_from_valuations (fun i => φ ⟨P.x i, hxA i⟩)) ≤
      (Module.finrank ℚ F : ℝ) * (m * B) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left iterated_tower_bounds_2 (Nat.cast_nonneg m)) finrank_pos_2.le
  have eps_bound_sum : ε * Hx ≤ ε * (E * partial_sum_of_derivative_norms) + ε * C1 := by
    calc ε * Hx ≤ ε * (E * partial_sum_of_derivative_norms + C1) := mul_le_mul_of_nonneg_left h2 h_eps_pos.le
      _ = _ := by ring
  have h_eps_bound : ε * (E * partial_sum_of_derivative_norms) ≤ partial_sum_of_derivative_norms / 2 := by
    calc ε * (E * partial_sum_of_derivative_norms) = (ε * E) * partial_sum_of_derivative_norms := by ring
      _ ≤ (1 / 2) * partial_sum_of_derivative_norms := mul_le_mul_of_nonneg_right h_eps_bound_3 h_partial_sum_nonneg
      _ = partial_sum_of_derivative_norms / 2 := by ring
  have h_partial_sum_le : partial_sum_of_derivative_norms ≤ H0 := by rw [h_alg_indep_apply]; linarith
  have hmem : φ ⟨t ring_int_embedding, htA ring_int_embedding⟩ ∈ S := by
    rw [hS, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    linarith
  set a_prime : A' := ⟨t ring_int_embedding, htA ring_int_embedding⟩ with h_def_a_prime
  set bound_q_P : A' := ∏ a ∈ S, Polynomial.aeval a_prime (minpoly ℚ a) with h_bound_def
  have val_bound_eq_g : A'.val bound_q_P = g := by
    rw [h_bound_def, map_prod]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [← Polynomial.aeval_algHom_apply]
    rfl
  have house_one_le_one_house_function_and_theta_polynomials : bound_q_P * ⟨g⁻¹, hgA⟩ = 1 := Subtype.ext (by
    simp only [Subalgebra.coe_mul, Subalgebra.coe_one]
    rw [show (bound_q_P : P.K) = g from val_bound_eq_g]
    exact mul_inv_cancel₀ hg0)
  have hφg : φ bound_q_P = 0 := by
    rw [h_bound_def, map_prod]
    exact Finset.prod_eq_zero hmem (by rw [← Polynomial.aeval_algHom_apply]; exact minpoly.aeval ℚ _)
  have := congrArg φ house_one_le_one_house_function_and_theta_polynomials
  rw [map_mul, hφg, zero_mul, map_one] at this
  exact zero_ne_one this

end diophantine_approximation_height_bounds
