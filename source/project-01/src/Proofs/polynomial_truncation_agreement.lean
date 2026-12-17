import Proofs.integral_trace_approximation
import Proofs.division_approximation_transfer

noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski
open NumberField Module MvPolynomial

section combinatorial_structure_probabilistic_independence_bounds_2
variable {R : Type} [CommRing R] {r : ℕ}

private lemma degree_lt_two_multiset_classification {μ : Fin r →₀ ℕ} (h : μ.degree < 2) :
    μ = 0 ∨ ∃ j, μ = Finsupp.single j 1 := by
  rcases eq_or_ne μ 0 with h0 | h0
  · exact Or.inl h0
  right
  obtain ⟨j, hj⟩ := Finsupp.ne_iff.1 h0
  rw [Finsupp.degree_eq_sum] at h
  refine ⟨j, Finsupp.ext fun i => ?_⟩
  have hj1 : μ j ≤ ∑ k, μ k :=
    Finset.single_le_sum (f := fun k => μ k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  rcases eq_or_ne i j with rfl | hij
  · simp only [Finsupp.single_eq_same]
    simp only [Finsupp.coe_zero, Pi.zero_apply] at hj
    omega
  · have := Finset.add_le_sum (f := fun k => μ k) (s := Finset.univ) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i) (Finset.mem_univ j) hij
    simp only [Finsupp.coe_zero, Pi.zero_apply] at hj
    rw [Finsupp.single_eq_of_ne hij]
    omega

private lemma coeff_degree_le_one_implies {A B : MvPolynomial (Fin r) R} (h0 : A.coeff 0 = B.coeff 0)
    (h1 : ∀ j, A.coeff (Finsupp.single j 1) = B.coeff (Finsupp.single j 1)) : polynomial_truncation_agreement 2 A B := by
  intro μ hμ
  rcases degree_lt_two_multiset_classification hμ with rfl | ⟨j, rfl⟩
  · exact h0
  · exact h1 j

private lemma polynomial_truncation_agreement.poly_radius_coeff_zero {A B : MvPolynomial (Fin r) R} (h : polynomial_truncation_agreement 2 A B) :
    A.coeff 0 = B.coeff 0 :=
  h 0 (by simp)

private lemma polynomial_truncation_agreement.implies_linear_coeff_eq {A B : MvPolynomial (Fin r) R} (h : polynomial_truncation_agreement 2 A B) (j : Fin r) :
    A.coeff (Finsupp.single j 1) = B.coeff (Finsupp.single j 1) :=
  h _ (by simp [Finsupp.degree_single])

private lemma X_coeff_single_j_one (i j : Fin r) :
    (X i : MvPolynomial (Fin r) R).coeff (Finsupp.single j 1) = (Pi.single i 1 : Fin r → R) j := by
  rw [coeff_X]
  rcases eq_or_ne j i with rfl | h
  · simp
  · simp [h, Finsupp.single_left_inj one_ne_zero, Ne.symm h]

end combinatorial_structure_probabilistic_independence_bounds_2

section Taylor
variable {F : Type} [Field F] {r : ℕ} (s : Fin r → 𝓞 F)

private lemma eval_map_zero_coeff (P : MvPolynomial (Fin r) ℤ) :
    (polynomial_evaluation_shift s P).coeff 0 = aeval s P := by
  change constantCoeff (polynomial_evaluation_shift s P) = _
  induction P using MvPolynomial.induction_on with
  | C a => simp [polynomial_evaluation_shift]
  | add p q hp hq => simp only [polynomial_evaluation_shift, map_add] at *; rw [hp, hq]
  | mul_X p i hp => simp only [polynomial_evaluation_shift, map_mul, aeval_X] at *; rw [hp]; simp

private lemma eval_map_commutes_with_pderiv (j : Fin r) (P : MvPolynomial (Fin r) ℤ) :
    pderiv j (polynomial_evaluation_shift s P) = polynomial_evaluation_shift s (pderiv j P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp [polynomial_evaluation_shift]
  | add p q hp hq => simp only [polynomial_evaluation_shift, map_add] at *; rw [hp, hq]
  | mul_X p i hp =>
    simp only [polynomial_evaluation_shift, map_mul, aeval_X, Derivation.leibniz, map_add, smul_eq_mul] at *
    rw [hp]
    rcases eq_or_ne j i with rfl | h
    · simp [pderiv_X]
    · simp [pderiv_X, Ne.symm h]

private lemma eval_map_coeff_single_eq_aeval_pderiv (j : Fin r) (P : MvPolynomial (Fin r) ℤ) :
    (polynomial_evaluation_shift s P).coeff (Finsupp.single j 1) = aeval s (pderiv j P) := by
  have h := coeff_pderiv (i := j) (polynomial_evaluation_shift s P) 0
  rw [eval_map_commutes_with_pderiv, eval_map_zero_coeff] at h
  simpa using h.symm

private lemma aeval_surjective_of_var_map_surjective (hs : Function.Surjective (pullback_section_to_ring s)) :
    Function.Surjective (aeval s : MvPolynomial (Fin r) ℤ → 𝓞 F) := by
  intro x
  obtain ⟨c, rfl⟩ := hs x
  refine ⟨∑ J, C (c J) * ∏ i ∈ J, X i, ?_⟩
  simp [pullback_section_to_ring, subset_product_x]

private def braid_vector (P : MvPolynomial (Fin r) ℤ) : Fin r → 𝓞 F := fun j => aeval s (pderiv j P)

private lemma gradient_eval_apply (P : MvPolynomial (Fin r) ℤ) (j : Fin r) :
    braid_vector s P j = aeval s (pderiv j P) := rfl

private lemma gradient_eval_add (P Q : MvPolynomial (Fin r) ℤ) : braid_vector s (P + Q) = braid_vector s P + braid_vector s Q := by
  ext j; simp [braid_vector]

private lemma gradient_eval_sub (P Q : MvPolynomial (Fin r) ℤ) : braid_vector s (P - Q) = braid_vector s P - braid_vector s Q := by
  ext j; simp [braid_vector]

private lemma gradient_eval_mul (P Q : MvPolynomial (Fin r) ℤ) :
    braid_vector s (P * Q) = aeval s P • braid_vector s Q + aeval s Q • braid_vector s P := by
  ext j; simp [braid_vector, Derivation.leibniz]

private lemma gradient_eval_pow (P : MvPolynomial (Fin r) ℤ) (n : ℕ) :
    braid_vector s (P ^ n) = ((n : 𝓞 F) * aeval s P ^ (n - 1)) • braid_vector s P := by
  ext j; simp [braid_vector]; ring

private lemma gradient_eval_X (i : Fin r) : braid_vector s (X i) = Pi.single i 1 := by
  classical
  ext j
  rcases eq_or_ne j i with rfl | h
  · simp [braid_vector, pderiv_X]
  · simp [braid_vector, pderiv_X, h, Ne.symm h]

private lemma gradient_eval_X_sub_C (i : Fin r) (v : ℤ) : braid_vector s (X i - C v) = Pi.single i 1 := by
  rw [gradient_eval_sub, ← gradient_eval_X s i]
  ext j; simp [braid_vector]

private def vanishing_gradient_submodule : Submodule (𝓞 F) (Fin r → 𝓞 F) :=
  Submodule.span (𝓞 F) {g | ∃ P, aeval s P = 0 ∧ braid_vector s P = g}

private lemma vanishing_gradient_submodule_mem
    (hs : Function.Surjective (aeval s : MvPolynomial (Fin r) ℤ → 𝓞 F))
    {g : Fin r → 𝓞 F} (hg : g ∈ vanishing_gradient_submodule s) : ∃ P, aeval s P = 0 ∧ braid_vector s P = g := by
  induction hg using Submodule.span_induction with
  | mem x hx => exact hx
  | zero => exact ⟨0, by simp, by ext; simp [braid_vector]⟩
  | add x y _ _ hx hy =>
    obtain ⟨P, hP, rfl⟩ := hx
    obtain ⟨Q, hQ, rfl⟩ := hy
    exact ⟨P + Q, by simp [hP, hQ], gradient_eval_add s P Q⟩
  | smul a x _ hx =>
    obtain ⟨P, hP, rfl⟩ := hx
    obtain ⟨Q, rfl⟩ := hs a
    exact ⟨Q * P, by simp [hP], by rw [gradient_eval_mul, hP, zero_smul, add_zero]⟩

end Taylor

section Modules
variable {A : Type} [CommRing A]

private lemma expand_as_basis_sum {r : ℕ} (x : Fin r → A) : x = ∑ i, x i • Pi.single i 1 := by
  classical
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

private lemma submodule_containing_all_singles_is_top {r : ℕ} {L : Submodule A (Fin r → A)} (h : ∀ i, Pi.single i 1 ∈ L) :
    ⊤ ≤ L := by
  intro x _
  rw [expand_as_basis_sum x]
  exact L.sum_mem fun i _ => L.smul_mem _ (h i)

private lemma ideal_product_annihilator_bound {M : Type} [AddCommGroup M] [Module A M] {K : Submodule A M}
    {I J : Ideal A} (hI : ⊤ ≤ K ⊔ I • ⊤) (left_kernel_of_one_minus_eps : ⊤ ≤ K ⊔ J • ⊤) : ⊤ ≤ K ⊔ (I * J) • ⊤ :=
  calc ⊤ ≤ K ⊔ I • ⊤ := hI
    _ ≤ K ⊔ I • (K ⊔ J • ⊤) := sup_le_sup_left (Submodule.smul_mono le_rfl left_kernel_of_one_minus_eps) _
    _ = K ⊔ (I • K ⊔ (I * J) • ⊤) := by rw [Submodule.smul_sup, Submodule.mul_smul]
    _ ≤ K ⊔ (I * J) • ⊤ :=
      sup_le le_sup_left (sup_le (Submodule.smul_le_right.trans le_sup_left) le_sup_right)

end Modules

section Local
variable {F : Type} [Field F] [NumberField F]

private lemma maximal_ideal_element_span_bound {P : Ideal (𝓞 F)} [p_eq_maximal_ideal : P.IsMaximal] (hP : P ≠ ⊥) {θ : 𝓞 F}
    (h_ae_choice : θ ∈ P) (h_theta_bound_4 : θ ∉ P ^ 2) : P ≤ Ideal.span {θ} ⊔ P ^ 2 := by
  have hprime : Prime P := Ideal.prime_of_isPrime hP p_eq_maximal_ideal.isPrime
  have hdvd : Ideal.span {θ} ⊔ P ^ 2 ∣ P ^ 2 := Ideal.dvd_iff_le.2 le_sup_right
  obtain ⟨i, hi, h_final_property⟩ := (dvd_prime_pow hprime 2).1 hdvd
  rw [associated_iff_eq] at h_final_property
  have hmem : θ ∈ Ideal.span {θ} ⊔ P ^ 2 := Ideal.mem_sup_left (Ideal.mem_span_singleton_self θ)
  interval_cases i
  · exfalso
    have hle : Ideal.span {θ} ⊔ P ^ 2 ≤ P :=
      sup_le ((Ideal.span_singleton_le_iff_mem _).2 h_ae_choice) (Ideal.pow_le_self two_ne_zero)
    rw [h_final_property, pow_zero, Ideal.one_eq_top, top_le_iff] at hle
    exact p_eq_maximal_ideal.ne_top hle
  · rw [h_final_property, pow_one]
  · rw [h_final_property] at hmem
    exact absurd hmem h_theta_bound_4

variable {r : ℕ} (s : Fin r → 𝓞 F)

private lemma surjective_eval_module_generation
    (hs : Function.Surjective (aeval s : MvPolynomial (Fin r) ℤ → 𝓞 F)) {i₁ : Fin r} {θ : 𝓞 F}
    {v : ℤ} (hθ : s i₁ = θ + v) {P : Ideal (𝓞 F)} [p_eq_maximal_ideal : P.IsMaximal] (hP : P ≠ ⊥) (h_ae_choice : θ ∈ P)
    (h_theta_bound_4 : θ ∉ P ^ 2) :
    ⊤ ≤ ((𝓞 F) ∙ (Pi.single i₁ 1 : Fin r → 𝓞 F) ⊔ vanishing_gradient_submodule s) ⊔ P • ⊤ := by
  set K' := ((𝓞 F) ∙ (Pi.single i₁ 1 : Fin r → 𝓞 F) ⊔ vanishing_gradient_submodule s) ⊔ P • ⊤ with hK'
  have aeval_scaling_homogeneous_norm_and_integral_dependence : ∀ a ∈ P, ∀ g : Fin r → 𝓞 F, a • g ∈ K' := fun a ha g =>
    Submodule.mem_sup_right (Submodule.smul_mem_smul ha Submodule.mem_top)
  have inv : ∀ Q Q', aeval s Q = aeval s Q' → braid_vector s Q' ∈ K' → braid_vector s Q ∈ K' := by
    intro Q Q' h h'
    have hd : braid_vector s Q - braid_vector s Q' ∈ K' := by
      rw [← gradient_eval_sub]
      exact Submodule.mem_sup_left (Submodule.mem_sup_right
        (Submodule.subset_span ⟨Q - Q', by simp [h], rfl⟩))
    simpa using K'.add_mem hd h'
  have hsq : ∀ y ∈ P ^ 2, ∀ Q, aeval s Q = y → braid_vector s Q ∈ K' := by
    intro y hy
    rw [pow_two] at hy
    refine Submodule.mul_induction_on (C := fun y => ∀ Q, aeval s Q = y → braid_vector s Q ∈ K') hy
      ?_ ?_
    · intro a ha b hb Q hQ
      obtain ⟨A, rfl⟩ := hs a
      obtain ⟨B, rfl⟩ := hs b
      refine inv Q (A * B) (by rw [hQ, map_mul]) ?_
      rw [gradient_eval_mul]
      exact K'.add_mem (aeval_scaling_homogeneous_norm_and_integral_dependence _ ha _) (aeval_scaling_homogeneous_norm_and_integral_dependence _ hb _)
    · intro x y hx hy Q hQ
      obtain ⟨A, rfl⟩ := hs x
      obtain ⟨B, rfl⟩ := hs y
      refine inv Q (A + B) (by rw [hQ, map_add]) ?_
      rw [gradient_eval_add]
      exact K'.add_mem (hx A rfl) (hy B rfl)
  have aeval_eq_theta : aeval s (X i₁ - C v) = θ := by simp [hθ]
  have hP1 : ∀ y ∈ P, ∀ Q, aeval s Q = y → braid_vector s Q ∈ K' := by
    intro y hy Q hQ
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 (maximal_ideal_element_span_bound hP h_ae_choice h_theta_bound_4 hy)
    obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    obtain ⟨Z, rfl⟩ := hs z
    obtain ⟨B, rfl⟩ := hs b
    refine inv Q (Z * (X i₁ - C v) + B) (by rw [hQ, ← hab, map_add, map_mul, aeval_eq_theta]) ?_
    rw [gradient_eval_add, gradient_eval_mul, gradient_eval_X_sub_C, aeval_eq_theta]
    refine K'.add_mem (K'.add_mem ?_ (aeval_scaling_homogeneous_norm_and_integral_dependence _ h_ae_choice _)) (hsq _ hb B rfl)
    exact Submodule.mem_sup_left (Submodule.mem_sup_left
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))
  have := Ring.HasFiniteQuotients.finiteQuotient hP
  let := Fintype.ofFinite (𝓞 F ⧸ P)
  let : Field (𝓞 F ⧸ P) := Ideal.Quotient.field P
  have hq : ((Fintype.card (𝓞 F ⧸ P) : ℕ) : 𝓞 F) ∈ P := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
    exact FiniteField.cast_card_eq_zero _
  have house_pow_le_pow_house : ∀ x : 𝓞 F, x - x ^ Fintype.card (𝓞 F ⧸ P) ∈ P := by
    intro x
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, FiniteField.pow_card, sub_self]
  have cubic_diophantine_bound_for_helper_fn : ∀ Q, braid_vector s Q ∈ K' := by
    intro Q
    have hsplit : braid_vector s Q =
        braid_vector s (Q - Q ^ Fintype.card (𝓞 F ⧸ P)) + braid_vector s (Q ^ Fintype.card (𝓞 F ⧸ P)) := by
      rw [gradient_eval_sub, sub_add_cancel]
    rw [hsplit, gradient_eval_pow]
    exact K'.add_mem (hP1 _ (house_pow_le_pow_house (aeval s Q)) _ (by simp)) (aeval_scaling_homogeneous_norm_and_integral_dependence _ (P.mul_mem_right _ hq) _)
  exact submodule_containing_all_singles_is_top fun i => gradient_eval_X s i ▸ cubic_diophantine_bound_for_helper_fn (X i)

private lemma nonzero_delta_module_generation
    (hs : Function.Surjective (aeval s : MvPolynomial (Fin r) ℤ → 𝓞 F)) {i₁ : Fin r} {θ δ : 𝓞 F}
    {v : ℤ} (hθ : s i₁ = θ + v) (h_delta_nonneg_2 : δ ≠ 0)
    (h_delta_in_prime : ∀ P : Ideal (𝓞 F), P.IsMaximal → δ ∈ P → θ ∈ P ∧ θ ∉ P ^ 2)
    (hδ : ∀ i, δ • (Pi.single i 1 : Fin r → 𝓞 F) ∈ vanishing_gradient_submodule s) :
    ⊤ ≤ (𝓞 F) ∙ (Pi.single i₁ 1 : Fin r → 𝓞 F) ⊔ vanishing_gradient_submodule s := by
  set K := (𝓞 F) ∙ (Pi.single i₁ 1 : Fin r → 𝓞 F) ⊔ vanishing_gradient_submodule s with hK
  have key : ∀ I : Ideal (𝓞 F), Ideal.span {δ} ≤ I → ⊤ ≤ K ⊔ I • ⊤ := by
    intro I
    refine UniqueFactorizationMonoid.induction_on_prime I ?_ ?_ ?_
    · intro h
      exfalso
      have : δ ∈ (0 : Ideal (𝓞 F)) := h (Ideal.mem_span_singleton_self δ)
      exact h_delta_nonneg_2 (by simpa using this)
    · intro x hx _
      rw [Ideal.isUnit_iff.1 hx, Submodule.top_smul]
      exact le_sup_right
    · intro a p _ hp ih h
      have hpb : p ≠ ⊥ := hp.ne_zero
      have : p.IsMaximal := (Ideal.isPrime_of_prime hp).isMaximal hpb
      have h_delta_in_p_2 : δ ∈ p := (h.trans Ideal.mul_le_left) (Ideal.mem_span_singleton_self δ)
      obtain ⟨h1, h2⟩ := h_delta_in_prime p inferInstance h_delta_in_p_2
      exact ideal_product_annihilator_bound (surjective_eval_module_generation s hs hθ hpb h1 h2) (ih (h.trans Ideal.mul_le_right))
  have h_delta_lower_bound : Ideal.span {δ} • (⊤ : Submodule (𝓞 F) (Fin r → 𝓞 F)) ≤ K := by
    refine Submodule.smul_le.2 fun c hc x _ => ?_
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hc
    refine Submodule.mem_sup_right ?_
    rw [mul_smul]
    refine Submodule.smul_mem _ _ ?_
    rw [expand_as_basis_sum x, Finset.smul_sum]
    exact Submodule.sum_mem _ fun i _ => by rw [smul_comm]; exact Submodule.smul_mem _ _ (hδ i)
  exact (key _ le_rfl).trans (sup_le le_rfl h_delta_lower_bound)

private lemma infinitePlace_le_house (w : InfinitePlace F) (x : F) : w x ≤ house x := by
  rw [← InfinitePlace.mk_embedding w, InfinitePlace.apply]
  exact norm_embedding_le_house _ _

private lemma house_le_uniform_bound_algebraic_number_theory_minkowski_3 (x : F) {B : ℝ} (h : ∀ w : InfinitePlace F, w x ≤ B) :
    house x ≤ B := by
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
  have hB : 0 ≤ B := (apply_nonneg w x).trans (h w)
  rw [house, pi_norm_le_iff_of_nonneg hB]
  intro φ
  rw [canonicalEmbedding.apply_at]
  exact h (InfinitePlace.mk φ)

private lemma exists_theta_with_house_bound (δ : 𝓞 F) (hδ : δ ≠ 0) :
    ∃ θ : 𝓞 F, house (θ : F) ≤ approximation_constant F * house (δ : F) ^ 2 ∧
      ∀ P : Ideal (𝓞 F), P.IsMaximal → δ ∈ P → θ ∈ P ∧ θ ∉ P ^ 2 := by
  classical
  have h_deformation : Ideal.span {δ} ≠ ⊥ := by simpa [Ideal.span_singleton_eq_bot] using hδ
  set S := (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {δ})).toFinset with hS
  have hmem : ∀ P : Ideal (𝓞 F), P ∈ S ↔ P.IsPrime ∧ Ideal.span {δ} ≤ P := fun P => by
    rw [hS, Multiset.mem_toFinset, Ideal.mem_normalizedFactors_iff h_deformation]
  have kernel_nonzero : ∀ P ∈ S, P ≠ ⊥ := fun P hP h => h_deformation (le_bot_iff.1 (h ▸ ((hmem P).1 hP).2))
  have hx : ∀ P : S, ∃ t, t ∈ (P : Ideal (𝓞 F)) ∧ t ∉ (P : Ideal (𝓞 F)) ^ 2 := by
    intro ⟨P, hP⟩
    have := ((hmem P).1 hP).1
    have hlt := Ideal.pow_succ_lt_pow (kernel_nonzero P hP) 1
    rw [pow_one] at hlt
    exact SetLike.exists_of_lt hlt
  choose x hxP hx2 using hx
  obtain ⟨y, hy⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := S) id (fun _ => 2)
    (fun P hP => Ideal.prime_of_isPrime (kernel_nonzero P hP) ((hmem P).1 hP).1) (fun _ _ _ _ h => h) x
  obtain ⟨c, hc⟩ := division_approximation_from_opaque F y (δ ^ 2) (pow_ne_zero 2 hδ)
  refine ⟨y - c * δ ^ 2, ?_, fun P p_eq_maximal_ideal h_p_bound_2 => ?_⟩
  · have hμ : 0 ≤ approximation_constant F := by unfold approximation_constant; positivity
    have h := house_le_uniform_bound_algebraic_number_theory_minkowski_3 ((y          - c * δ ^ 2 : 𝓞 F) : F) fun w =>
      (hc w).trans (mul_le_mul_of_nonneg_left (infinitePlace_le_house w _) hμ)
    simpa [house_pow] using h
  · have h_weighted_homog_sum : P ∈ S := (hmem P).2 ⟨p_eq_maximal_ideal.isPrime, (Ideal.span_singleton_le_iff_mem _).2 h_p_bound_2⟩
    have h1 : y - x ⟨P, h_weighted_homog_sum⟩ ∈ P ^ 2 := hy P h_weighted_homog_sum
    have modular_difference_expression_derivative : c * δ ^ 2 ∈ P ^ 2 := Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow h_p_bound_2 2)
    have hdiff : (y - c * δ ^ 2) - x ⟨P, h_weighted_homog_sum⟩ ∈ P ^ 2 := by
      have := Ideal.sub_mem _ h1 modular_difference_expression_derivative
      convert this using 1
      ring
    constructor
    · have := P.add_mem (Ideal.pow_le_self two_ne_zero hdiff) (hxP ⟨P, h_weighted_homog_sum⟩)
      simpa using this
    · intro hθ
      exact hx2 ⟨P, h_weighted_homog_sum⟩ (by simpa using Ideal.sub_mem _ hθ hdiff)

end Local

theorem auxiliary_element_construction_variant_one : auxiliary_element_construction_algebraic_number_theory_minkowski := by
  intro F _ _ δ hδ
  obtain ⟨θ, integral_generator, hθ⟩ := exists_theta_with_house_bound δ hδ
  refine ⟨θ, integral_generator, fun r s i₁ v hs hsurj h_sum_eq_6 i => ?_⟩
  have h_kernel_lattice := aeval_surjective_of_var_map_surjective s hsurj
  have hN : ∀ i, δ • (Pi.single i 1 : Fin r → 𝓞 F) ∈ vanishing_gradient_submodule s := by
    intro i
    obtain ⟨P, hP⟩ := h_sum_eq_6 i
    refine Submodule.subset_span ⟨P, ?_, ?_⟩
    · have h := hP.poly_radius_coeff_zero
      rw [eval_map_zero_coeff] at h
      simpa using h
    · ext j
      have h := hP.implies_linear_coeff_eq j
      rw [eval_map_coeff_single_eq_aeval_pderiv] at h
      rw [gradient_eval_apply, h, coeff_C_mul, X_coeff_single_j_one]
      simp
  have hi : (Pi.single i 1 : Fin r → 𝓞 F) ∈ (𝓞 F) ∙ (Pi.single i₁ 1 : Fin r → 𝓞 F) ⊔ vanishing_gradient_submodule s :=
    nonzero_delta_module_generation s h_kernel_lattice hs hδ hθ hN Submodule.mem_top
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 hi
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hy
  obtain ⟨P, hP0, rfl⟩ := vanishing_gradient_submodule_mem s h_kernel_lattice hz
  refine ⟨a, P, coeff_degree_le_one_implies ?_ fun j => ?_⟩
  · rw [eval_map_zero_coeff, hP0]
    simp
  · rw [eval_map_coeff_single_eq_aeval_pderiv, coeff_sub, coeff_C_mul, X_coeff_single_j_one, X_coeff_single_j_one,
      ← gradient_eval_apply]
    have h := congrFun hyz j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h
    linear_combination h

theorem auxiliary_element_construction_variant_two : auxiliary_element_construction_algebraic_number_theory_minkowski := auxiliary_element_construction_variant_one

end bounded_height_framework_2.algebraic_number_theory_minkowski
