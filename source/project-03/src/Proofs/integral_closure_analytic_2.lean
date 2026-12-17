module
public import Proofs.complex_poly_evaluation

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open MvPolynomial MeasureTheory Filter complex_poly_evaluation

private lemma element_in_subalgebra_local_criterion {L K : Type*} [Field L] [Field K] [Algebra L K]
    (R : Subalgebra L K) (r : K)
    (h : ∀ 𝔪 : Ideal R, 𝔪.IsMaximal → ∃ t : R, t ∉ 𝔪 ∧ r * (t : K) ∈ R) : r ∈ R := by
  let I : Ideal R :=
    { carrier := {t | r * (t : K) ∈ R}
      add_mem' := by
        intro a b ha hb
        simpa [mul_add] using R.add_mem ha hb
      zero_mem' := by simp
      smul_mem' := by
        intro c x hx
        simp only [Set.mem_ofPred_eq, smul_eq_mul, Subalgebra.coe_mul] at hx ⊢
        rw [mul_left_comm]
        exact R.mul_mem c.2 hx }
  by_contra hr
  have hI : I ≠ ⊤ := by
    intro htop
    have h1 : (1 : R) ∈ I := htop ▸ Submodule.mem_top
    exact hr (by simpa [I] using h1)
  obtain ⟨𝔪, h_ne_top_2, hle⟩ := Ideal.exists_le_maximal I hI
  obtain ⟨t, ht, monic_root_height_bound⟩ := h 𝔪 h_ne_top_2
  exact ht (hle monic_root_height_bound)

private lemma aeq_const_implies_equal {g : ℕ} {f : (Fin g → ℂ) → ℂ} {a b : ℂ}
    (ha : ∀ᵐ z, f z = a) (hb : ∀ᵐ z, f z = b) : a = b := by
  obtain ⟨z, h1, h2⟩ := (ha.and hb).exists
  exact h1.symm.trans h2

variable {g M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {L : Type} [Field L] {i : L →+* ℂ}
  {F : Type} [Field F] [Algebra L F] {ρ : MvPolynomial (derivation_rank_kernel_structure g M) L →ₐ[L] F}
  {hM : 0 < M}

private lemma mv_polynomial_analytic_on_univ
    (hθ : ∀ c : derivation_rank_kernel_structure g M, AnalyticOnNhd ℂ (fun z => theta_series_with_shift_gaussian_theta_transformations_3 M τ z c) Set.univ)
    (P : MvPolynomial (derivation_rank_kernel_structure g M) L) : AnalyticOnNhd ℂ (poly_eval_complex i τ P) Set.univ := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have : poly_eval_complex i τ (MvPolynomial.C a : MvPolynomial (derivation_rank_kernel_structure g M) L) =
        fun _ => i a :=
      funext fun z => by simp [twisted_polynomial_eval]
    rw [this]
    exact analyticOnNhd_const
  | add p q hp hq =>
    have : poly_eval_complex i τ (p + q) = fun z => poly_eval_complex i τ p z + poly_eval_complex i τ q z :=
      funext fun z => poly_eval_add p q z
    rw [this]
    exact hp.add hq
  | mul_X p c hp =>
    have : poly_eval_complex i τ (p * MvPolynomial.X c) =
        fun z => poly_eval_complex i τ p z * theta_series_with_shift_gaussian_theta_transformations_3 M τ z c := by
      funext z
      rw [poly_eval_mul]
      simp [poly_eval_complex, twisted_polynomial_eval]
    rw [this]
    exact hp.mul (hθ c)

private lemma aeval_commutes_with_eval_ae (hS : graded_ring_data i τ ρ) (a : intermediate_field_from_ratio hM ρ) (p : Polynomial L) :
    ∀ᶠ z in cozero_open_filter g,
      field_elem_eval i τ (Polynomial.aeval a p) z = (p.map i).eval (field_elem_eval i τ a z) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    filter_upwards [hp, hq, field_elem_eval_add hS (Polynomial.aeval a p) (Polynomial.aeval a q)]
      with z h1 h2 h3
    rw [map_add, h3, h1, h2, Polynomial.map_add, Polynomial.eval_add]
  | monomial n c =>
    filter_upwards [field_elem_eval_mul hS (algebraMap L _ c) (a ^ n),
      field_elem_eval_algebra_map (hM := hM) hS c, eval_pow_complex_poly_evaluation hS a n] with z h1 h2 h3
    rw [Polynomial.aeval_monomial, h1, h2, h3, Polynomial.map_monomial, Polynomial.eval_monomial]

private lemma exists_constant_value_ae_algebraic (hS : graded_ring_data i τ ρ)
    (hθ : ∀ c : derivation_rank_kernel_structure g M, AnalyticOnNhd ℂ (fun z => theta_series_with_shift_gaussian_theta_transformations_3 M τ z c) Set.univ)
    (h_zero_monomial : zero_set_of_analytic_nonzero_fn_is_null) {k : intermediate_field_from_ratio hM ρ} (hk : IsAlgebraic L k) :
    ∃ w : ℂ, ∀ᵐ z, field_elem_eval i τ k z = w := by
  classical
  obtain ⟨p, hp0, hpk⟩ := hk
  obtain ⟨P, Q, hQ, hPQ⟩ := field_element_as_fraction k
  have bounded_integral_power_and_root : ∀ᶠ z in cozero_open_filter g, field_elem_eval i τ k z ∈ (p.map i).roots.toFinset := by
    filter_upwards [aeval_commutes_with_eval_ae hS k p, field_elem_eval_algebra_map (hM := hM) hS 0] with z h1 h2
    rw [hpk] at h1
    rw [map_zero, map_zero] at h2
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (Polynomial.map_ne_zero hp0),
      Polynomial.IsRoot, ← h1, h2]
  let f : ℂ → (Fin g → ℂ) → ℂ := fun w z => poly_eval_complex i τ P z - w * poly_eval_complex i τ Q z
  have hf : ∀ w, AnalyticOnNhd ℂ (f w) Set.univ := fun w =>
    (mv_polynomial_analytic_on_univ hθ P).sub (analyticOnNhd_const.mul (mv_polynomial_analytic_on_univ hθ Q))
  have log_height_division_bound := rational_function_eval_eq hS hQ hPQ
  by_cases hex : ∃ w ∈ (p.map i).roots.toFinset, ∀ z, f w z = 0
  · obtain ⟨w, -, hw⟩ := hex
    refine ⟨w, cozero_filter_ae ?_⟩
    filter_upwards [log_height_division_bound] with z hz
    have e : field_elem_eval i τ k z = poly_eval_complex i τ P z / poly_eval_complex i τ Q z := hz.2
    rw [e, div_eq_iff hz.1]
    exact sub_eq_zero.1 (hw z)
  · push Not at hex
    have hae : ∀ w ∈ (p.map i).roots.toFinset, ∀ᵐ z, f w z ≠ 0 := fun w hw => by
      rw [ae_iff]
      simp only [ne_eq, not_not]
      exact h_zero_monomial g (f w) (hf w) (hex w hw)
    have cubic_diophantine_bound_for_helper_fn := (eventually_all_finset _).2 hae
    obtain ⟨z, coordinate_satisfies_H, hz2, hz3⟩ :=
      (cubic_diophantine_bound_for_helper_fn.and ((cozero_filter_ae bounded_integral_power_and_root).and (cozero_filter_ae log_height_division_bound))).exists
    refine absurd ?_ (coordinate_satisfies_H _ hz2)
    have e : field_elem_eval i τ k z = poly_eval_complex i τ P z / poly_eval_complex i τ Q z := hz3.2
    simp only [f]
    rw [e, div_mul_cancel₀ _ hz3.1, sub_self]

private lemma integral_closure_finite_type (b : derivation_rank_kernel_structure g M) :
    Algebra.FiniteType (integralClosure L (adjoin_algebraic_and_ratios hM ρ b)) (adjoin_algebraic_and_ratios hM ρ b) := by
  classical
  let gen : derivation_rank_kernel_structure g M → adjoin_algebraic_and_ratios hM ρ b := fun c =>
    ⟨normalized_evaluation hM ρ c / normalized_evaluation hM ρ b, Algebra.subset_adjoin (Or.inr ⟨c, rfl⟩)⟩
  have key : ∀ (x : intermediate_field_from_ratio hM ρ) (hx : x ∈ adjoin_algebraic_and_ratios hM ρ b),
      (⟨x, hx⟩ : adjoin_algebraic_and_ratios hM ρ b) ∈
        Algebra.adjoin (integralClosure L (adjoin_algebraic_and_ratios hM ρ b)) (Set.range gen) := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x h =>
      rcases h with h | ⟨c, rfl⟩
      · exact Subalgebra.algebraMap_mem _
          (⟨⟨x, Algebra.subset_adjoin (Or.inl h)⟩, (isIntegral_algHom_iff
            (adjoin_algebraic_and_ratios hM ρ b).val Subtype.val_injective).1 (isAlgebraic_iff_isIntegral.1 h)⟩ :
            integralClosure L (adjoin_algebraic_and_ratios hM ρ b))
      · exact Algebra.subset_adjoin ⟨c, rfl⟩
    | algebraMap a =>
      exact Subalgebra.algebraMap_mem _
        (algebraMap L (integralClosure L (adjoin_algebraic_and_ratios hM ρ b)) a)
    | add x y hx hy ihx ihy => exact Subalgebra.add_mem _ ihx ihy
    | mul x y hx hy ihx ihy => exact Subalgebra.mul_mem _ ihx ihy
  have htop : Algebra.adjoin (integralClosure L (adjoin_algebraic_and_ratios hM ρ b)) (Set.range gen) = ⊤ :=
    eq_top_iff.2 fun x _ => key x.1 x.2
  exact ⟨⟨(Set.finite_range gen).toFinset, by rw [Set.Finite.coe_toFinset, htop]⟩⟩

private lemma exists_ring_hom_extending_sigma_mod_maximal {C R : Type} [CommRing C] [IsDomain C] [CommRing R]
    [Algebra C R] [IsJacobsonRing C] [Algebra.FiniteType C R]
    (hinv : ∀ c : C, c ≠ 0 → ∃ d : C, c * d = 1) (σ : C →+* ℂ) (𝔪 : Ideal R)
    (h_ne_top_2 : 𝔪.IsMaximal) :
    ∃ φ : R →+* ℂ, (∀ c, φ (algebraMap C R c) = σ c) ∧ ∀ t, φ t = 0 ↔ t ∈ 𝔪 := by
  have h_trivial_ns : Function.Injective σ := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    by_contra hc0
    obtain ⟨d, hd⟩ := hinv c hc0
    have h := congrArg σ hd
    rw [map_mul, hc, zero_mul, map_one] at h
    exact zero_ne_one h
  let : Field (R ⧸ 𝔪) := Ideal.Quotient.field 𝔪
  let : Algebra C ℂ := σ.toAlgebra
  let q : R →ₐ[C] R ⧸ 𝔪 := Ideal.Quotient.mkₐ C 𝔪
  have : Algebra.FiniteType C (R ⧸ 𝔪) :=
    Algebra.FiniteType.of_surjective q (Ideal.Quotient.mkₐ_surjective C 𝔪)
  have : Module.Finite C (R ⧸ 𝔪) := finite_of_finite_type_of_isJacobsonRing C (R ⧸ 𝔪)
  have : Algebra.IsAlgebraic C (R ⧸ 𝔪) := Algebra.IsIntegral.isAlgebraic
  have hq : ∀ c : C, algebraMap C (R ⧸ 𝔪) c = Ideal.Quotient.mk 𝔪 (algebraMap C R c) :=
    fun c => (q.commutes c).symm
  have h_injective_17 : Function.Injective (algebraMap C (R ⧸ 𝔪)) := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    by_contra hc0
    obtain ⟨d, hd⟩ := hinv c hc0
    rw [hq, Ideal.Quotient.eq_zero_iff_mem] at hc
    apply h_ne_top_2.ne_top
    rw [Ideal.eq_top_iff_one]
    have h := 𝔪.mul_mem_right (algebraMap C R d) hc
    rwa [← map_mul, hd, map_one] at h
  have : Module.IsTorsionFree C (R ⧸ 𝔪) := Module.isTorsionFree_iff_algebraMap_injective.2 h_injective_17
  have : Module.IsTorsionFree C ℂ := Module.isTorsionFree_iff_algebraMap_injective.2 h_trivial_ns
  let ψ : (R ⧸ 𝔪) →ₐ[C] ℂ := IsAlgClosed.lift
  refine ⟨(ψ : (R ⧸ 𝔪) →+* ℂ).comp (Ideal.Quotient.mk 𝔪), fun c => ?_, fun t => ?_⟩
  · rw [RingHom.comp_apply, ← hq]
    exact ψ.commutes c
  · rw [RingHom.comp_apply, map_eq_zero_iff _ (ψ : (R ⧸ 𝔪) →+* ℂ).injective,
      Ideal.Quotient.eq_zero_iff_mem]

private lemma exists_ring_hom_with_ae_agreement (hS : graded_ring_data i τ ρ)
    (hθ : ∀ c : derivation_rank_kernel_structure g M, AnalyticOnNhd ℂ (fun z => theta_series_with_shift_gaussian_theta_transformations_3 M τ z c) Set.univ)
    (h_zero_monomial : zero_set_of_analytic_nonzero_fn_is_null) (b : derivation_rank_kernel_structure g M) (𝔪 : Ideal (adjoin_algebraic_and_ratios hM ρ b))
    (h_ne_top_2 : 𝔪.IsMaximal) :
    ∃ φ : adjoin_algebraic_and_ratios hM ρ b →+* ℂ, (∀ a : L, φ (algebraMap L (adjoin_algebraic_and_ratios hM ρ b) a) = i a) ∧
      (∀ k : adjoin_algebraic_and_ratios hM ρ b, IsAlgebraic L (k : intermediate_field_from_ratio hM ρ) →
        ∀ᵐ z, field_elem_eval i τ (k : intermediate_field_from_ratio hM ρ) z = φ k) ∧
      ∀ t, φ t = 0 ↔ t ∈ 𝔪 := by
  classical
  have h_integral_closure_prop : ∀ c : integralClosure L (adjoin_algebraic_and_ratios hM ρ b),
      IsAlgebraic L ((c : adjoin_algebraic_and_ratios hM ρ b) : intermediate_field_from_ratio hM ρ) := fun c =>
    (IsIntegral.map (adjoin_algebraic_and_ratios hM ρ b).val c.2).isAlgebraic
  have h_is_algebraic_4 : ∀ k : adjoin_algebraic_and_ratios hM ρ b, IsAlgebraic L (k : intermediate_field_from_ratio hM ρ) →
      IsIntegral L k :=
    fun k hk => (isIntegral_algHom_iff (adjoin_algebraic_and_ratios hM ρ b).val Subtype.val_injective).1
      (isAlgebraic_iff_isIntegral.1 hk)
  have hinv : ∀ c : integralClosure L (adjoin_algebraic_and_ratios hM ρ b), c ≠ 0 → ∃ d, c * d = 1 := by
    intro c hc
    have hc' : ((c : adjoin_algebraic_and_ratios hM ρ b) : intermediate_field_from_ratio hM ρ) ≠ 0 := fun h =>
      hc (Subtype.ext (Subtype.ext h))
    have halg : IsAlgebraic L ((c : adjoin_algebraic_and_ratios hM ρ b) : intermediate_field_from_ratio hM ρ)⁻¹ :=
      IsAlgebraic.inv_iff.2 (h_integral_closure_prop c)
    let d₀ : adjoin_algebraic_and_ratios hM ρ b := ⟨_, Algebra.subset_adjoin (Or.inl halg)⟩
    refine ⟨⟨d₀, h_is_algebraic_4 d₀ halg⟩, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    exact mul_inv_cancel₀ hc'
  have hconst : ∀ c : integralClosure L (adjoin_algebraic_and_ratios hM ρ b), ∃ w : ℂ,
      ∀ᵐ z, field_elem_eval i τ ((c : adjoin_algebraic_and_ratios hM ρ b) : intermediate_field_from_ratio hM ρ) z = w :=
    fun c => exists_constant_value_ae_algebraic hS hθ h_zero_monomial (h_integral_closure_prop c)
  choose σf h_threshold_2 using hconst
  have h_sigma_f_alg_map : ∀ a : L, σf (algebraMap L (integralClosure L (adjoin_algebraic_and_ratios hM ρ b)) a) = i a :=
    fun a => aeq_const_implies_equal (h_threshold_2 _) (cozero_filter_ae (field_elem_eval_algebra_map (hM := hM) hS a))
  let σ : integralClosure L (adjoin_algebraic_and_ratios hM ρ b) →+* ℂ :=
    { toFun := σf
      map_one' := by simpa using h_sigma_f_alg_map 1
      map_mul' := fun x y => aeq_const_implies_equal (h_threshold_2 (x * y)) (by
        filter_upwards [h_threshold_2 x, h_threshold_2 y, cozero_filter_ae (field_elem_eval_mul hS
          ((x : adjoin_algebraic_and_ratios hM ρ b) : intermediate_field_from_ratio hM ρ)
          ((y : adjoin_algebraic_and_ratios hM ρ b) : intermediate_field_from_ratio hM ρ))] with z h1 h2 h3
        rw [← h1, ← h2, ← h3]
        rfl)
      map_zero' := by simpa using h_sigma_f_alg_map 0
      map_add' := fun x y => aeq_const_implies_equal (h_threshold_2 (x + y)) (by
        filter_upwards [h_threshold_2 x, h_threshold_2 y, cozero_filter_ae (field_elem_eval_add hS
          ((x : adjoin_algebraic_and_ratios hM ρ b) : intermediate_field_from_ratio hM ρ)
          ((y : adjoin_algebraic_and_ratios hM ρ b) : intermediate_field_from_ratio hM ρ))] with z h1 h2 h3
        rw [← h1, ← h2, ← h3]
        rfl) }
  have : IsJacobsonRing (integralClosure L (adjoin_algebraic_and_ratios hM ρ b)) :=
    isJacobsonRing_of_isIntegral (R := L)
  have : Algebra.FiniteType (integralClosure L (adjoin_algebraic_and_ratios hM ρ b)) (adjoin_algebraic_and_ratios hM ρ b) :=
    integral_closure_finite_type b
  obtain ⟨φ, phi_eq_f, existence_of_differentiable_determinant_function⟩ := exists_ring_hom_extending_sigma_mod_maximal hinv σ 𝔪 h_ne_top_2
  refine ⟨φ, fun a => ?_, fun k hk => ?_, existence_of_differentiable_determinant_function⟩
  · rw [IsScalarTower.algebraMap_apply L (integralClosure L (adjoin_algebraic_and_ratios hM ρ b))
      (adjoin_algebraic_and_ratios hM ρ b) a]
    exact (phi_eq_f _).trans (h_sigma_f_alg_map a)
  · filter_upwards [h_threshold_2 ⟨k, h_is_algebraic_4 k hk⟩] with z hz
    exact hz.trans (phi_eq_f ⟨k, h_is_algebraic_4 k hk⟩).symm

theorem main_theorem_chain_to_local_and_global_adjoin : chain_to_local_and_global_adjoin := by
  intro hAn h_zero_monomial h_aeval_nonzero h_intro_25 h_local_analytic_frac g
  obtain ⟨M₁, hM₁, hP⟩ := h_intro_25 g
  obtain ⟨M₂, hM₂, hL⟩ := h_local_analytic_frac g
  refine ⟨M₁ * M₂, Nat.mul_pos hM₁ hM₂, ?_⟩
  intro M hM hdvd τ hτ L _ _ i y hy F _ _ ρ hρ b r ⟨H, hH, h_prop_7⟩
  have hd₁ : M₁ ∣ M := (Nat.dvd_mul_right M₁ M₂).trans hdvd
  have hd₂ : M₂ ∣ M := (Nat.dvd_mul_left M₂ M₁).trans hdvd
  have hθ : ∀ c : derivation_rank_kernel_structure g M, AnalyticOnNhd ℂ (fun z => theta_series_with_shift_gaussian_theta_transformations_3 M τ z c) Set.univ :=
    hAn g M τ hτ
  have hS : graded_ring_data i τ ρ :=
    ⟨hρ, fun c => differentiableOn_univ.1 (hθ c).differentiableOn, h_aeval_nonzero g M τ hτ L i⟩
  refine element_in_subalgebra_local_criterion (adjoin_algebraic_and_ratios hM ρ b) (r : intermediate_field_from_ratio hM ρ) fun 𝔪 h_ne_top_2 => ?_
  obtain ⟨φ, h_phi_eq_i, h_agreement_2, existence_of_differentiable_determinant_function⟩ := exists_ring_hom_with_ae_agreement hS hθ h_zero_monomial b 𝔪 h_ne_top_2
  obtain ⟨z₀, hz₀, obtain_conclusion⟩ := hP M hM hd₁ τ hτ L i y hy F ρ hρ b φ h_phi_eq_i h_agreement_2
  have hU : IsOpen {z : Fin g → ℂ | theta_series_with_shift_gaussian_theta_transformations_3 M τ z b ≠ 0} :=
    isOpen_ne_fun (continuousOn_univ.1 (hθ b).continuousOn) continuous_const
  obtain ⟨s, t, hφt, monic_root_height_bound⟩ := hL M hM hd₂ τ hτ L i y hy F ρ hρ b φ z₀ h_phi_eq_i h_agreement_2 hz₀ obtain_conclusion r
    ⟨H, _, hU, hz₀, hH, ae_restrict_of_ae h_prop_7⟩
  refine ⟨t, fun ht => hφt ((existence_of_differentiable_determinant_function t).2 ht), ?_⟩
  rw [monic_root_height_bound]
  exact s.2

end bounded_height_framework.gaussian_theta_transformations
