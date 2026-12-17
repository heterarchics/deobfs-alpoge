module
public import Proofs.gaussian_theta_ideals

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open MvPolynomial MeasureTheory Cardinal

private lemma number_field_countable_gaussian_theta_transformations_3 (L : Type) [Field L] [NumberField L] : #L ≤ ℵ₀ := by
  have hinj : Function.Injective (Module.finBasis ℚ L).equivFun :=
    (Module.finBasis ℚ L).equivFun.injective
  have : Countable L := hinj.countable
  exact Cardinal.mk_le_aleph0

private lemma alg_closed_iso_extension {L K₁ K₂ : Type} [Field L] [Field K₁] [Field K₂]
    [IsAlgClosed K₁] [IsAlgClosed K₂] (hL : #L ≤ ℵ₀) (hK : ℵ₀ < #K₁) (card_eq_2 : #K₁ = #K₂)
    (f : L →+* K₁) (g : L →+* K₂) : ∃ φ : K₁ ≃+* K₂, ∀ x, φ (f x) = g x := by
  let : Algebra L K₁ := f.toAlgebra
  let : Algebra L K₂ := g.toAlgebra
  have : FaithfulSMul L K₁ := (faithfulSMul_iff_algebraMap_injective L K₁).mpr f.injective
  have : FaithfulSMul L K₂ := (faithfulSMul_iff_algebraMap_injective L K₂).mpr g.injective
  obtain ⟨t₁, ht₁⟩ := exists_isTranscendenceBasis L K₁
  obtain ⟨t₂, ht₂⟩ := exists_isTranscendenceBasis L K₂
  have c₁ := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ ht₁ hL hK
  have c₂ := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ ht₂ hL
    (card_eq_2 ▸ hK)
  obtain ⟨e⟩ : Nonempty (t₁ ≃ t₂) := Cardinal.eq.mp (c₁.symm.trans (card_eq_2.trans c₂))
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis _ ht₁
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis _ ht₂
  let E : Algebra.adjoin L (Set.range ((↑) : t₁ → K₁)) ≃ₐ[L]
      Algebra.adjoin L (Set.range ((↑) : t₂ → K₂)) :=
    (ht₁.1.aevalEquiv.symm.trans (MvPolynomial.renameEquiv L e)).trans ht₂.1.aevalEquiv
  refine ⟨IsAlgClosure.equivOfEquiv K₁ K₂ E.toRingEquiv, fun x => ?_⟩
  have h₁ : f x = algebraMap (Algebra.adjoin L (Set.range ((↑) : t₁ → K₁))) K₁
      (algebraMap L _ x) := rfl
  have h₂ : g x = algebraMap (Algebra.adjoin L (Set.range ((↑) : t₂ → K₂))) K₂
      (algebraMap L _ x) := rfl
  rw [h₁, IsAlgClosure.equivOfEquiv_algebraMap, h₂]
  simp

private lemma exists_ring_equiv_extending_embedding (L : Type) [Field L] [NumberField L]
    (i s : L →+* ℂ) : ∃ φ : ℂ ≃+* ℂ, ∀ x, φ (i x) = s x :=
  alg_closed_iso_extension (number_field_countable_gaussian_theta_transformations_3 L)
    (by rw [Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum) rfl i s


private lemma algebraic_independence_preserved_under_ring_equiv_gaussian_theta_transformations {ι : Type} (φ : ℂ ≃+* ℂ) (J : Ideal (MvPolynomial ι ℂ))
    {k : ℕ} (h : ∀ v : Fin k → MvPolynomial ι ℂ ⧸ J, ¬ AlgebraicIndependent ℂ v) :
    ∀ v : Fin k → MvPolynomial ι ℂ ⧸ J.map (MvPolynomial.map (φ : ℂ →+* ℂ)),
      ¬ AlgebraicIndependent ℂ v := by
  intro v ratio_le_sum_cross
  have hcoe : ((MvPolynomial.mapEquiv ι φ : MvPolynomial ι ℂ ≃+* MvPolynomial ι ℂ) :
      MvPolynomial ι ℂ →+* MvPolynomial ι ℂ) = MvPolynomial.map (φ : ℂ →+* ℂ) :=
    RingHom.ext fun _ => rfl
  let Ψ := Ideal.quotientEquiv J (J.map (MvPolynomial.map (φ : ℂ →+* ℂ)))
    (MvPolynomial.mapEquiv ι φ) (by rw [hcoe])
  have hΨ : ∀ p, Ψ (Ideal.Quotient.mk J p) =
      Ideal.Quotient.mk _ (MvPolynomial.map (φ : ℂ →+* ℂ) p) := fun p => by
    simp only [Ψ, Ideal.quotientEquiv_mk]
    rfl
  have key : ∀ p : MvPolynomial (Fin k) ℂ,
      Ψ (aeval (fun n => Ψ.symm (v n)) p) = aeval v (MvPolynomial.map (φ : ℂ →+* ℂ) p) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a =>
      rw [aeval_C, map_C, aeval_C]
      show Ψ (Ideal.Quotient.mk J (C a)) = Ideal.Quotient.mk _ (C (φ a))
      rw [hΨ, map_C]
      rfl
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p n hp => simp only [map_mul, hp, aeval_X, map_X, RingEquiv.apply_symm_apply]
  refine h (fun n => Ψ.symm (v n)) ?_
  rw [algebraicIndependent_iff]
  intro p hp
  have h1 := key p
  rw [hp, map_zero] at h1
  have h2 := (algebraicIndependent_iff.mp ratio_le_sum_cross) _ h1.symm
  exact MvPolynomial.map_injective _ φ.injective (by rw [h2, map_zero])

variable {g M : ℕ}

private lemma eval2_hom_eq_eval2 {L ι : Type} [Field L] (s : L →+* ℂ)
    (f : ι → (Fin g → ℂ) → ℂ) (p : MvPolynomial ι L) (z : Fin g → ℂ) :
    eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp s) f p z = eval₂ s (fun c => f c z) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, Pi.add_apply, hp, hq, eval₂_add]
  | mul_X p n hp => rw [map_mul, Pi.mul_apply, hp, eval₂Hom_X', eval₂_mul, eval₂_X]

private lemma mem_ideal_iff_vanishes_on_all_points {L : Type} [Field L] (s : L →+* ℂ)
    (τ' : Matrix (Fin g) (Fin g) ℂ) (σ : derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M)
    (ε : derivation_rank_kernel_structure g M → ℂ) (p : MvPolynomial (derivation_rank_kernel_structure g M) L) :
    p ∈ evaluation_ideal_gaussian_theta_transformations_4 L s τ' M σ ε ↔ ∀ z, twisted_polynomial_eval s τ' σ ε p z = 0 := by
  rw [evaluation_ideal_gaussian_theta_transformations_4, RingHom.mem_ker, funext_iff]
  simp only [eval2_hom_eq_eval2, twisted_polynomial_eval, Pi.zero_apply]

private lemma associated_function_is_analytic (hA : extended_ideal_properties) {L : Type} [Field L]
    (s : L →+* ℂ) {τ' : Matrix (Fin g) (Fin g) ℂ} (hτ' : symmetric_positive_definite_complex_matrix τ')
    (σ : derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M) (ε : derivation_rank_kernel_structure g M → ℂ)
    (p : MvPolynomial (derivation_rank_kernel_structure g M) L) :
    AnalyticOnNhd ℂ (twisted_polynomial_eval s τ' σ ε p) Set.univ := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    convert (analyticOnNhd_const (v := s a) : AnalyticOnNhd ℂ (fun _ : Fin g → ℂ => s a) _)
      using 1
    funext z
    simp [twisted_polynomial_eval]
  | add p q hp hq =>
    convert hp.add hq using 1
    funext z
    simp [twisted_polynomial_eval]
  | mul_X p n hp =>
    convert hp.mul ((analyticOnNhd_const (v := ε n)).mul (hA g M τ' hτ' (σ n))) using 1
    funext z
    simp [twisted_polynomial_eval]

private lemma ratio_of_algebra_hom_values_is_fraction {L : Type} [Field L] {F : Type} [Field F] [Algebra L F]
    (ρ : MvPolynomial (derivation_rank_kernel_structure g M) L →ₐ[L] F) (A B : MvPolynomial (derivation_rank_kernel_structure g M) L) :
    ∃ PQ : MvPolynomial (derivation_rank_kernel_structure g M) L × MvPolynomial (derivation_rank_kernel_structure g M) L,
      ρ PQ.2 ≠ 0 ∧ ρ A / ρ B = ρ PQ.1 / ρ PQ.2 := by
  by_cases hB : ρ B = 0
  · exact ⟨(0, 1), by simp, by simp [hB]⟩
  · exact ⟨(A, B), hB, rfl⟩

private lemma Lp_has_measurable_rep {L : Type} [Field L] (hM : 0 < M) {F : Type} [Field F] [Algebra L F]
    (ρ : MvPolynomial (derivation_rank_kernel_structure g M) L →ₐ[L] F) (k : F)
    (hk : k ∈ intermediate_field_from_ratio hM ρ) :
    ∃ PQ : MvPolynomial (derivation_rank_kernel_structure g M) L × MvPolynomial (derivation_rank_kernel_structure g M) L,
      ρ PQ.2 ≠ 0 ∧ k = ρ PQ.1 / ρ PQ.2 := by
  unfold intermediate_field_from_ratio at hk
  induction hk using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨c, rfl⟩ := hx
    exact ratio_of_algebra_hom_values_is_fraction ρ _ _
  | algebraMap x =>
    refine ⟨(C x, 1), by simp, ?_⟩
    rw [map_one, div_one, ← MvPolynomial.algebraMap_eq, ρ.commutes]
  | add x y hx hy ihx ihy =>
    obtain ⟨⟨P, Q⟩, hQ, rfl⟩ := ihx
    obtain ⟨⟨P', Q'⟩, hQ', rfl⟩ := ihy
    dsimp only at hQ hQ' ⊢
    refine ⟨(P * Q' + P' * Q, Q * Q'), by simpa using mul_ne_zero hQ hQ', ?_⟩
    simp only [map_add, map_mul]
    rw [div_add_div _ _ hQ hQ']
    ring
  | inv x hx ih =>
    obtain ⟨⟨P, Q⟩, hQ, rfl⟩ := ih
    rw [inv_div]
    exact ratio_of_algebra_hom_values_is_fraction ρ _ _
  | mul x y hx hy ihx ihy =>
    obtain ⟨⟨P, Q⟩, hQ, rfl⟩ := ihx
    obtain ⟨⟨P', Q'⟩, hQ', rfl⟩ := ihy
    dsimp only at hQ hQ' ⊢
    refine ⟨(P * P', Q * Q'), by simpa using mul_ne_zero hQ hQ', ?_⟩
    simp only [map_mul]
    rw [div_mul_div_comm]

private def map_coeffs_linear_gaussian_theta_transformations {K E ι : Type} [Field K] [Field E] [Algebra K E] (π : E →ₗ[K] K)
    (f : MvPolynomial ι E) : MvPolynomial ι K :=
  AddMonoidAlgebra.ofCoeff (Finsupp.mapRange π π.map_zero (AddMonoidAlgebra.coeff f))

private lemma map_coeffs_linear_coeff {K E ι : Type} [Field K] [Field E] [Algebra K E]
    (π : E →ₗ[K] K) (f : MvPolynomial ι E) (m : ι →₀ ℕ) :
    (map_coeffs_linear_gaussian_theta_transformations π f).coeff m = π (f.coeff m) :=
  Finsupp.mapRange_apply (hf := π.map_zero) ..

private def map_coeffs_linear_add_monoid_hom {K E ι : Type} [Field K] [Field E] [Algebra K E] (π : E →ₗ[K] K) :
    MvPolynomial ι E →+ MvPolynomial ι K where
  toFun := map_coeffs_linear_gaussian_theta_transformations π
  map_zero' := by ext m; simp [map_coeffs_linear_coeff]
  map_add' f f' := by ext m; simp [map_coeffs_linear_coeff]

private lemma map_coeffs_linear_add_monoid_hom_coeff {K E ι : Type} [Field K] [Field E] [Algebra K E]
    (π : E →ₗ[K] K) (f : MvPolynomial ι E) (m : ι →₀ ℕ) :
    (map_coeffs_linear_add_monoid_hom π f).coeff m = π (f.coeff m) :=
  map_coeffs_linear_coeff π f m

private lemma map_coeffs_linear_mul_X {K E ι : Type} [Field K] [Field E] [Algebra K E]
    (π : E →ₗ[K] K) (f : MvPolynomial ι E) (n : ι) :
    map_coeffs_linear_add_monoid_hom π (f * X n) = map_coeffs_linear_add_monoid_hom π f * X n := by
  classical
  ext m
  rw [map_coeffs_linear_add_monoid_hom_coeff, MvPolynomial.coeff_mul_X', MvPolynomial.coeff_mul_X']
  split_ifs <;> simp [map_coeffs_linear_add_monoid_hom_coeff]

private lemma map_coeffs_linear_mul_map {K E ι : Type} [Field K] [Field E] [Algebra K E]
    (π : E →ₗ[K] K) (f : MvPolynomial ι E) (p : MvPolynomial ι K) :
    map_coeffs_linear_add_monoid_hom π (f * MvPolynomial.map (algebraMap K E) p) = map_coeffs_linear_add_monoid_hom π f * p := by
  induction p using MvPolynomial.induction_on generalizing f with
  | C a =>
    rw [map_C, mul_comm f, mul_comm _ (C a)]
    ext m
    rw [map_coeffs_linear_add_monoid_hom_coeff, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul,
      map_coeffs_linear_add_monoid_hom_coeff, ← Algebra.smul_def, map_smul, smul_eq_mul]
  | add p q hp hq =>
    rw [(MvPolynomial.map (algebraMap K E)).map_add, mul_add, (map_coeffs_linear_add_monoid_hom π).map_add, hp, hq,
      mul_add]
  | mul_X p n hp =>
    rw [show f * MvPolynomial.map (algebraMap K E) (p * X n) =
      (f * X n) * MvPolynomial.map (algebraMap K E) p by simp; ring, hp, map_coeffs_linear_mul_X]
    ring

private lemma map_coeffs_linear_C_mul_map {K E ι : Type} [Field K] [Field E] [Algebra K E]
    (π : E →ₗ[K] K) (a : E) (p : MvPolynomial ι K) :
    map_coeffs_linear_add_monoid_hom π (C a * MvPolynomial.map (algebraMap K E) p) = C (π a) * p := by
  classical
  rw [map_coeffs_linear_mul_map]
  congr 1
  ext m
  rw [map_coeffs_linear_add_monoid_hom_coeff, MvPolynomial.coeff_C, MvPolynomial.coeff_C]
  split_ifs <;> simp

private lemma map_coeffs_linear_mem_ideal_of_map_mem {K E ι : Type} [Field K] [Field E] [Algebra K E]
    (π : E →ₗ[K] K) (P : Ideal (MvPolynomial ι K)) {G : MvPolynomial ι E}
    (hG : G ∈ P.map (MvPolynomial.map (algebraMap K E))) : map_coeffs_linear_add_monoid_hom π G ∈ P := by
  have key : ∀ f, map_coeffs_linear_add_monoid_hom π (f * G) ∈ P := by
    have hG' : G ∈ Ideal.span (MvPolynomial.map (algebraMap K E) '' (P : Set _)) := hG
    clear hG
    induction hG' using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨p, hp, rfl⟩ := hx
      intro f
      rw [map_coeffs_linear_mul_map]
      exact P.mul_mem_left _ hp
    | zero => intro f; simp
    | add x y _ _ hx hy =>
      intro f
      rw [mul_add, map_add]
      exact P.add_mem (hx f) (hy f)
    | smul a x _ hx =>
      intro f
      rw [smul_eq_mul, ← mul_assoc]
      exact hx _
  simpa using key 1

private lemma ideal_map_s_eq_target_ideal (h_applied_lemma : prime_ideal_condition)
    (h_nontrivial_2 : transcendence_degree_exact) (prime_ideal_preserved : prime_ideal_preserved_under_embedding_gaussian_theta_transformations_2) (q_exists : prime_ideal_equality_from_independence_gaussian_theta_transformations_2)
    {g M : ℕ} (hg : 1 ≤ g) (hM2 : 2 ≤ M) (h_extra_55 : 2 ∣ M) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : symmetric_positive_definite_complex_matrix τ) {L : Type} [Field L] [NumberField L] (i : L →+* ℂ)
    (h_hypothesis : ideal_base_change_property L i τ M) (s : L →+* ℂ) {τ' : Matrix (Fin g) (Fin g) ℂ}
    (hτ' : symmetric_positive_definite_complex_matrix τ') (σ : derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M)
    (ε : derivation_rank_kernel_structure g M → ℂ) (hε : ∀ c, ‖ε c‖ = 1)
    (h_intro_var_17 : evaluation_ideal_gaussian_theta_transformations_4 L s τ' M σ ε = extended_vanishing_ideal L i τ M) :
    Ideal.map (MvPolynomial.map s) (extended_vanishing_ideal L i τ M) =
      evaluation_ideal_gaussian_theta_transformations_4 ℂ (RingHom.id ℂ) τ' M σ ε := by
  have h_transpose_commute : extended_vanishing_ideal ℂ (RingHom.id ℂ) τ M =
      evaluation_ideal_gaussian_theta_transformations_4 ℂ (RingHom.id ℂ) τ M (Equiv.refl _) 1 := by
    simp [extended_vanishing_ideal, evaluation_ideal_gaussian_theta_transformations_4]
  have h_ideal_map_eq_2 : Ideal.map (MvPolynomial.map i) (extended_vanishing_ideal L i τ M) =
      extended_vanishing_ideal ℂ (RingHom.id ℂ) τ M := h_hypothesis
  have hε0 : ∀ c, ε c ≠ 0 := fun c h => by simpa [h] using hε c
  have hPi : (Ideal.map (MvPolynomial.map i) (extended_vanishing_ideal L i τ M)).IsPrime := by
    rw [h_ideal_map_eq_2, h_transpose_commute]
    exact h_applied_lemma g M τ _ _ hτ
  have hPs := prime_ideal_preserved L _ (extended_vanishing_ideal L i τ M) i s hPi
  have hle : Ideal.map (MvPolynomial.map s) (extended_vanishing_ideal L i τ M) ≤
      evaluation_ideal_gaussian_theta_transformations_4 ℂ (RingHom.id ℂ) τ' M σ ε := by
    rw [Ideal.map_le_iff_le_comap, ← h_intro_var_17]
    intro p hp
    rw [Ideal.mem_comap, mem_ideal_iff_vanishes_on_all_points]
    rw [mem_ideal_iff_vanishes_on_all_points] at hp
    intro z
    simpa [twisted_polynomial_eval, eval₂_map] using hp z
  obtain ⟨φ, hφ⟩ := exists_ring_equiv_extending_embedding L i s
  have hcomp : (MvPolynomial.map (φ : ℂ →+* ℂ)).comp (MvPolynomial.map i) =
      (MvPolynomial.map s : MvPolynomial (derivation_rank_kernel_structure g M) L →+*
        MvPolynomial (derivation_rank_kernel_structure g M) ℂ) := by
    have h_phi_2 : (φ : ℂ →+* ℂ).comp i = s := RingHom.ext hφ
    refine RingHom.ext fun p => ?_
    rw [RingHom.comp_apply, MvPolynomial.map_map, h_phi_2]
  have hs_mem : Ideal.map (MvPolynomial.map s) (extended_vanishing_ideal L i τ M) =
      (Ideal.map (MvPolynomial.map i) (extended_vanishing_ideal L i τ M)).map
        (MvPolynomial.map (φ : ℂ →+* ℂ)) := by
    rw [Ideal.map_map, hcomp]
  have is_open_n : ∀ v : Fin (g + 1 + 1) → MvPolynomial (derivation_rank_kernel_structure g M) ℂ ⧸
      Ideal.map (MvPolynomial.map s) (extended_vanishing_ideal L i τ M), ¬ AlgebraicIndependent ℂ v := by
    rw [hs_mem]
    apply algebraic_independence_preserved_under_ring_equiv_gaussian_theta_transformations
    rw [h_ideal_map_eq_2, h_transpose_commute]
    exact (h_nontrivial_2 g M τ _ _ hg hM2 h_extra_55 hτ fun _ => one_ne_zero).2
  exact q_exists _ _ _ (g + 1) hPs (h_applied_lemma g M τ' σ ε hτ') hle
    (h_nontrivial_2 g M τ' σ ε hg hM2 h_extra_55 hτ' hε0).1 is_open_n

theorem theorem_a_implies_main_theorem_on_algebraic_independence : main_theorem_gaussian_theta_transformations_8 := by
  intro hAn h_zero_monomial h_applied_lemma h_nontrivial_2 prime_ideal_preserved q_exists g M hM hg hM2 h_extra_55 τ hτ L _ _ i y _ h_hypothesis F _ _ ρ hcone
    s τ' σ ε hτ' hε existence_of_differentiable_determinant_function n r c hc hae
  classical
  have h_ker_eq_4 : RingHom.ker ρ = extended_vanishing_ideal L i τ M := hcone
  have h_intro_var_17 : evaluation_ideal_gaussian_theta_transformations_4 L s τ' M σ ε = extended_vanishing_ideal L i τ M := existence_of_differentiable_determinant_function.symm.trans h_ker_eq_4
  have h_ideal_map_eq := ideal_map_s_eq_target_ideal h_applied_lemma h_nontrivial_2 prime_ideal_preserved q_exists hg hM2 h_extra_55 hτ i h_hypothesis s hτ' σ ε hε h_intro_var_17
  have hrep : ∀ j, ∃ PQ : MvPolynomial (derivation_rank_kernel_structure g M) L × MvPolynomial (derivation_rank_kernel_structure g M) L,
      ρ PQ.2 ≠ 0 ∧ ((r j : intermediate_field_from_ratio hM ρ) : F) = ρ PQ.1 / ρ PQ.2 :=
    fun j => Lp_has_measurable_rep hM ρ _ (r j).2
  obtain ⟨PQ, hPQ, pq_membership, finrank_eq_3⟩ : ∃ PQ : Fin n → MvPolynomial (derivation_rank_kernel_structure g M) L ×
      MvPolynomial (derivation_rank_kernel_structure g M) L, (∀ j, ρ (PQ j).2 ≠ 0) ∧
      (∀ j, ((r j : intermediate_field_from_ratio hM ρ) : F) = ρ (PQ j).1 / ρ (PQ j).2) ∧
      ∀ j z, twisted_rational_eval s τ' σ ε ρ ((r j : intermediate_field_from_ratio hM ρ) : F) z =
        twisted_polynomial_eval s τ' σ ε (PQ j).1 z / twisted_polynomial_eval s τ' σ ε (PQ j).2 z :=
    ⟨fun j => (hrep j).choose, fun j => (hrep j).choose_spec.1, fun j => (hrep j).choose_spec.2,
      fun j z => by rw [twisted_rational_eval, dif_pos (hrep j)]⟩
  have h_prime_ideal_spec : ∀ p q z, twisted_polynomial_eval s τ' σ ε (p * q) z =
      twisted_polynomial_eval s τ' σ ε p z * twisted_polynomial_eval s τ' σ ε q z := fun p q z => by
    simp [twisted_polynomial_eval]
  have h_finset_bound : ∀ (S : Finset (Fin n)) (f : Fin n → MvPolynomial (derivation_rank_kernel_structure g M) L) z,
      twisted_polynomial_eval s τ' σ ε (∏ j ∈ S, f j) z = ∏ j ∈ S, twisted_polynomial_eval s τ' σ ε (f j) z :=
    fun S f z => map_prod (eval₂Hom s fun c => ε c * theta_series_with_shift_gaussian_theta_transformations_3 M τ' z (σ c)) f S
  obtain ⟨Q, q_zero_eq⟩ : ∃ Q, Q = ∏ j, (PQ j).2 := ⟨_, rfl⟩
  obtain ⟨A, ha_def_2⟩ : ∃ A : Fin n → MvPolynomial (derivation_rank_kernel_structure g M) L,
      A = fun j => (PQ j).1 * ∏ k ∈ Finset.univ.erase j, (PQ k).2 := ⟨_, rfl⟩
  have h_ratio_2 : ρ Q ≠ 0 := by
    rw [q_zero_eq, map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun j _ => hPQ j
  have pair_second_component : Q ∉ evaluation_ideal_gaussian_theta_transformations_4 L s τ' M σ ε := by
    rw [← existence_of_differentiable_determinant_function, RingHom.mem_ker]
    exact h_ratio_2
  have hQz : ∃ z, twisted_polynomial_eval s τ' σ ε Q z ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact pair_second_component ((mem_ideal_iff_vanishes_on_all_points s τ' σ ε Q).mpr hcon)
  have one_minus_eps_commutes : ∀ᵐ z, twisted_polynomial_eval s τ' σ ε Q z ≠ 0 := by
    have h0 := h_zero_monomial g _ (associated_function_is_analytic hAn s hτ' σ ε Q) hQz
    rw [ae_iff]
    simpa using h0
  obtain ⟨G, h_zero⟩ : ∃ G : MvPolynomial (derivation_rank_kernel_structure g M) ℂ,
      G = ∑ j, C (c j) * MvPolynomial.map s (A j) := ⟨_, rfl⟩
  have hG : ∀ z, twisted_polynomial_eval (RingHom.id ℂ) τ' σ ε G z =
      ∑ j, c j * twisted_polynomial_eval s τ' σ ε (A j) z := by
    intro z
    simp [h_zero, twisted_polynomial_eval, eval₂_map]
  have h_group_property : ∀ᵐ z, twisted_polynomial_eval (RingHom.id ℂ) τ' σ ε G z = 0 := by
    filter_upwards [one_minus_eps_commutes, hae] with z coordinate_satisfies_H hz2
    have h_good_pair : ∀ j, twisted_polynomial_eval s τ' σ ε (PQ j).2 z ≠ 0 := by
      intro j hj
      apply coordinate_satisfies_H
      rw [q_zero_eq, h_finset_bound]
      exact Finset.prod_eq_zero (Finset.mem_univ j) hj
    have log_height_bound_2 : ∀ j, c j * twisted_polynomial_eval s τ' σ ε (A j) z =
        twisted_polynomial_eval s τ' σ ε Q z *
          (c j * twisted_rational_eval s τ' σ ε ρ ((r j : intermediate_field_from_ratio hM ρ) : F) z) := by
      intro j
      simp only [finrank_eq_3, ha_def_2, q_zero_eq, h_prime_ideal_spec, h_finset_bound]
      rw [← Finset.mul_prod_erase Finset.univ (fun k => twisted_polynomial_eval s τ' σ ε (PQ k).2 z)
        (Finset.mem_univ j)]
      field_simp [h_good_pair j]
    rw [hG, Finset.sum_congr rfl fun j _ => log_height_bound_2 j, ← Finset.mul_sum, hz2, mul_zero]
  have poly_eval_zero_2 : ∀ z, twisted_polynomial_eval (RingHom.id ℂ) τ' σ ε G z = 0 := by
    by_contra hcon
    push Not at hcon
    have h0 := h_zero_monomial g _ (associated_function_is_analytic hAn (RingHom.id ℂ) hτ' σ ε G) hcon
    have hN : ∀ᵐ z, twisted_polynomial_eval (RingHom.id ℂ) τ' σ ε G z ≠ 0 := by
      rw [ae_iff]
      simpa using h0
    obtain ⟨z, coordinate_satisfies_H, hz2⟩ := (h_group_property.and hN).exists
    exact hz2 coordinate_satisfies_H
  have subordinate_pair_2 : G ∈ Ideal.map (MvPolynomial.map s) (extended_vanishing_ideal L i τ M) := by
    rw [h_ideal_map_eq]
    exact (mem_ideal_iff_vanishes_on_all_points _ τ' σ ε G).mpr poly_eval_zero_2
  obtain ⟨j₀, sieve_bound⟩ : ∃ j, c j ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hc (funext hcon)
  let : Algebra L ℂ := s.toAlgebra
  obtain ⟨π, hπ⟩ : ∃ π : ℂ →ₗ[L] L, π (c j₀) ≠ 0 := by
    let b := Module.Basis.ofVectorSpace L ℂ
    have hb : b.repr (c j₀) ≠ 0 := (LinearEquiv.map_ne_zero_iff b.repr).mpr sieve_bound
    obtain ⟨k, hk⟩ := Finsupp.ne_iff.mp hb
    exact ⟨b.coord k, by simpa using hk⟩
  have h_vf_bound := map_coeffs_linear_mem_ideal_of_map_mem π (extended_vanishing_ideal L i τ M) (G := G) subordinate_pair_2
  have h_map_coeffs_sum : map_coeffs_linear_add_monoid_hom π G = ∑ j, C (π (c j)) * A j := by
    rw [h_zero, map_sum]
    exact Finset.sum_congr rfl fun j _ => map_coeffs_linear_C_mul_map π (c j) (A j)
  rw [h_map_coeffs_sum, ← h_ker_eq_4, RingHom.mem_ker, map_sum] at h_vf_bound
  have coeff_tsum_eq : ∀ j, ρ (A j) = ((r j : intermediate_field_from_ratio hM ρ) : F) * ρ Q := by
    intro j
    simp only [ha_def_2, q_zero_eq, map_mul, map_prod]
    rw [pq_membership j, ← Finset.mul_prod_erase Finset.univ (fun k => ρ (PQ k).2) (Finset.mem_univ j)]
    field_simp [hPQ j]
  have hF : ∑ j, algebraMap L F (π (c j)) * ((r j : intermediate_field_from_ratio hM ρ) : F) = 0 := by
    have h1 : ρ Q * ∑ j, algebraMap L F (π (c j)) * ((r j : intermediate_field_from_ratio hM ρ) : F) = 0 := by
      rw [Finset.mul_sum, ← h_vf_bound]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, coeff_tsum_eq, ← MvPolynomial.algebraMap_eq, ρ.commutes]
      ring
    exact (mul_eq_zero.mp h1).resolve_left h_ratio_2
  refine ⟨fun j => algebraMap L (intermediate_field_from_ratio hM ρ) (π (c j)),
    fun j => isAlgebraic_algebraMap _, ?_, ?_⟩
  · intro h
    exact hπ ((map_eq_zero_iff _ (algebraMap L (intermediate_field_from_ratio hM ρ)).injective).mp
      (congrFun h j₀))
  · apply Subtype.ext
    simpa using hF

end bounded_height_framework_2.gaussian_theta_transformations
