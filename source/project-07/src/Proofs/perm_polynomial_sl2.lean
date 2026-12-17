module
public import Proofs.weber_function_lattice
public import Proofs.lattice_equiv_j_invariant

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

private noncomputable def perm_polynomial_product_valuation_height_bounds_5_2 {M ι : Type} [CommRing M] [Fintype ι] (E : Finset (Equiv.Perm ι))
    (z : ι → M) : MvPolynomial (Option ι) M :=
  ∏ σ ∈ E, (MvPolynomial.X none - ∑ a, MvPolynomial.X (some a) * MvPolynomial.C (z (σ a)))

private theorem perm_polynomial_map_compat {M M' ι : Type} [CommRing M] [CommRing M'] [Fintype ι] (f : M →+* M')
    (E : Finset (Equiv.Perm ι)) (z : ι → M) :
    MvPolynomial.map f (perm_polynomial_product_valuation_height_bounds_5_2 E z) = perm_polynomial_product_valuation_height_bounds_5_2 E (fun a => f (z a)) := by
  simp [perm_polynomial_product_valuation_height_bounds_5_2, map_prod, map_sub, map_sum, map_mul]

private theorem perm_symm_valuation_coeff_bound {M ι Γ₀ : Type} [Field M] [LinearOrderedCommGroupWithZero Γ₀]
    [Fintype ι] [DecidableEq ι] (v : Valuation M Γ₀) (E : Finset (Equiv.Perm ι)) (hE : 1 ∈ E)
    (z : ι → M) (hz : ∀ m, v ((perm_polynomial_product_valuation_height_bounds_5_2 E z).coeff m) ≤ 1) (a : ι) : v (z a) ≤ 1 := by
  let s : Option ι → Polynomial M := fun o => Option.elim o Polynomial.X (fun b => if b = a then 1 else 0)
  have hQ : MvPolynomial.aeval s (perm_polynomial_product_valuation_height_bounds_5_2 E z) = ∏ σ ∈ E, (Polynomial.X - Polynomial.C (z (σ a))) := by
    simp [s, perm_polynomial_product_valuation_height_bounds_5_2, map_prod, Finset.sum_ite_eq']
  have hlift : MvPolynomial.aeval s (perm_polynomial_product_valuation_height_bounds_5_2 E z) ∈ Polynomial.lifts (algebraMap v.integer M) := by
    rw [(perm_polynomial_product_valuation_height_bounds_5_2 E z).as_sum, map_sum]
    refine Subsemiring.sum_mem _ fun m _ => ?_
    rw [MvPolynomial.aeval_monomial]
    refine Subsemiring.mul_mem _ ?_ ?_
    · have h := Polynomial.C_mem_lifts (algebraMap v.integer M) ⟨_, hz m⟩
      exact h
    · refine Subsemiring.prod_mem _ fun o _ => Subsemiring.pow_mem _ ?_ _
      cases o with
      | none => exact Polynomial.X_mem_lifts _
      | some b =>
        by_cases hb : b = a
        · simp [s, hb]
        · simp [s, hb]
  have h_nat_degree_bound : (MvPolynomial.aeval s (perm_polynomial_product_valuation_height_bounds_5_2 E z)).Monic := by
    rw [hQ]
    exact Polynomial.monic_prod_of_monic _ _ fun σ _ => Polynomial.monic_X_sub_C _
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_degree_eq_and_monic hlift h_nat_degree_bound
  have hint : IsIntegral v.integer (z a) := by
    refine ⟨q, hqm, ?_⟩
    rw [Polynomial.eval₂_eq_eval_map, hq, hQ, Polynomial.eval_prod]
    exact Finset.prod_eq_zero hE (by simp)
  exact (Valuation.integer.integers v).mem_of_integral hint

private theorem perm_symm_valuation_close_pair {M ι Γ₀ : Type} [Field M] [LinearOrderedCommGroupWithZero Γ₀]
    [Fintype ι] [DecidableEq ι] (v : Valuation M Γ₀) (E : Finset (Equiv.Perm ι)) (hE : 1 ∈ E)
    (x y : ι → M) (hx : ∀ a, v (x a) ≤ 1) (hy : ∀ a, v (y a) ≤ 1)
    (hxy : ∀ m, v ((perm_polynomial_product_valuation_height_bounds_5_2 E x).coeff m - (perm_polynomial_product_valuation_height_bounds_5_2 E y).coeff m) < 1) :
    ∃ σ ∈ E, ∀ a, v (x a - y (σ a)) < 1 := by
  let O := v.valuationSubring
  have hlt : ∀ c : O, c ∈ IsLocalRing.maximalIdeal O ↔ v c < 1 := fun c => by
    rw [ValuationSubring.valuation_lt_one_iff]
    exact (v.isEquiv_valuation_valuationSubring.lt_one_iff_lt_one).symm
  let x' : ι → O := fun a => ⟨x a, hx a⟩
  let y' : ι → O := fun a => ⟨y a, hy a⟩
  let r := IsLocalRing.residue O
  have hr : MvPolynomial.map r (perm_polynomial_product_valuation_height_bounds_5_2 E x') = MvPolynomial.map r (perm_polynomial_product_valuation_height_bounds_5_2 E y') := by
    ext m
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_map]
    refine Ideal.Quotient.eq.2 ((hlt _).2 ?_)
    have h1 := congrArg (fun P : MvPolynomial (Option ι) M => P.coeff m) (perm_polynomial_map_compat O.subtype E x')
    have h2 := congrArg (fun P : MvPolynomial (Option ι) M => P.coeff m) (perm_polynomial_map_compat O.subtype E y')
    rw [MvPolynomial.coeff_map] at h1 h2
    have h := hxy m
    simp only [x', y', ValuationSubring.coe_subtype] at h1 h2
    rw [← h1, ← h2] at h
    simpa using h
  let θ := MvPolynomial.aeval (R := IsLocalRing.ResidueField O) (fun o : Option ι =>
    Option.elim o (∑ a, MvPolynomial.X (some a) * MvPolynomial.C (r (x' a))) (fun a => MvPolynomial.X (some a)))
  have h0 : θ (MvPolynomial.map r (perm_polynomial_product_valuation_height_bounds_5_2 E x')) = 0 := by
    rw [perm_polynomial_map_compat, perm_polynomial_product_valuation_height_bounds_5_2, map_prod]
    exact Finset.prod_eq_zero hE (by simp [θ])
  have h1 := congrArg θ hr
  rw [h0, perm_polynomial_map_compat, perm_polynomial_product_valuation_height_bounds_5_2, map_prod, eq_comm, Finset.prod_eq_zero_iff] at h1
  obtain ⟨σ, hσ, hz⟩ := h1
  refine ⟨σ, hσ, fun a => ?_⟩
  have hc := congrArg (fun P : MvPolynomial (Option ι) (IsLocalRing.ResidueField O) => P.coeff (Finsupp.single (some a) 1)) hz
  simp [θ, MvPolynomial.coeff_X_mul'] at hc
  have : x' a - y' (σ a) ∈ IsLocalRing.maximalIdeal O := Ideal.Quotient.eq.1 (sub_eq_zero.1 hc)
  simpa using (hlt _).1 this

@[instance_reducible]
private noncomputable def sl2zmodp_mul_action (p : ℕ) : MulAction SL(2, ℤ) (Fin 3 × (Fin 2 → ZMod p)) where
  smul g b := (b.1, (g.1.map ((↑) : ℤ → ZMod p)).mulVec b.2)
  one_smul b := by
    show (b.1, ((1 : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p)).mulVec b.2) = b
    simp
  mul_smul g h b := by
    show (b.1, ((g * h).1.map ((↑) : ℤ → ZMod p)).mulVec b.2) =
      (b.1, (g.1.map ((↑) : ℤ → ZMod p)).mulVec ((h.1.map ((↑) : ℤ → ZMod p)).mulVec b.2))
    rw [Matrix.mulVec_mulVec, Matrix.SpecialLinearGroup.coe_mul]
    exact congrArg (fun N => (b.1, N *ᵥ b.2)) (Matrix.map_mul (f := Int.castRingHom (ZMod p)))

private theorem sl2zmodp_mulVec_nonzero {p : ℕ} (g : SL(2, ℤ)) {b : Fin 2 → ZMod p} (hb : b ≠ 0) :
    (g.1.map ((↑) : ℤ → ZMod p)).mulVec b ≠ 0 := by
  intro h
  have det_bound_divisibility : (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
    rw [show g.1.map ((↑) : ℤ → ZMod p) = (Int.castRingHom (ZMod p)).mapMatrix g.1 from rfl,
      ← RingHom.map_det, Matrix.SpecialLinearGroup.det_coe, map_one]
  apply hb
  have := congrArg (Matrix.mulVec (g.1.map ((↑) : ℤ → ZMod p)).adjugate) h
  rwa [Matrix.mulVec_mulVec, Matrix.adjugate_mul, det_bound_divisibility, one_smul, Matrix.one_mulVec,
    Matrix.mulVec_zero] at this

private noncomputable def modular_form_eval_at_tau (p : ℕ) (b : Fin 3 × (Fin 2 → ZMod p)) (τ : ℍ) : ℂ :=
  if b.2 = 0 then 0 else power_of_twelve_p b.1 p * scaled_weierstrass_triple b.1 p b.2 τ

private theorem exists_beta_in_set_with_property (hE : existence_of_beta_sequence_valuation_height_bounds_5) (p : ℕ) [Fact p.Prime]
    (b : Fin 3 × (Fin 2 → ZMod p)) :
    ∃ β : ℕ → ℂ, (∀ n, β n ∈ cyclotomic_subring p) ∧ qparam_expansion_property p p (modular_form_eval_at_tau p b) β := by
  by_cases h : b.2 = 0
  · refine ⟨0, fun n => zero_mem _, ?_⟩
    have hf : modular_form_eval_at_tau p b = fun _ => 0 := funext fun τ => by simp [modular_form_eval_at_tau, h]
    rw [hf]
    exact ⟨mdifferentiable_const, fun τ => by simp⟩
  · obtain ⟨β, hβ, hf⟩ := hE b.1 p b.2 h
    refine ⟨β, hβ, ?_⟩
    have hf' : modular_form_eval_at_tau p b = fun τ => (power_of_twelve_p b.1 p : ℂ) * scaled_weierstrass_triple b.1 p b.2 τ :=
      funext fun τ => by simp [modular_form_eval_at_tau, h]
    rwa [hf']

private theorem modular_j_invariance (hL : theta_modular_covariance) (p : ℕ) [Fact p.Prime] (g : SL(2, ℤ))
    (b : Fin 3 × (Fin 2 → ZMod p)) (τ : ℍ) :
    modular_form_eval_at_tau p (b.1, (g.1.map ((↑) : ℤ → ZMod p)).mulVec b.2) (g • τ) = modular_form_eval_at_tau p b τ := by
  by_cases h : b.2 = 0
  · simp [modular_form_eval_at_tau, h]
  · simp only [modular_form_eval_at_tau, h, sl2zmodp_mulVec_nonzero g h, ite_false]
    rw [hL b.1 p g b.2 τ]

private theorem cyclotomic_lifting_valuation {M Γ₀ : Type} [Field M] [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation M Γ₀) (ιM : M →+* ℂ) (p : ℕ) [Fact p.Prime] (hζ : ∃ z : M, ιM z = std_add_char_zmod p)
    {c : ℂ} (hc : c ∈ cyclotomic_subring p) : ∃ m : M, v m ≤ 1 ∧ ιM m = c := by
  obtain ⟨z, hz⟩ := hζ
  have hp : (p : ℕ) ≠ 0 := (Fact.out : p.Prime).ne_zero
  have bounded_integral_power_and_root : std_add_char_zmod p ^ p = 1 := by
    rw [std_add_char_zmod, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self,
      AddChar.map_zero_eq_one]
  have h_z_pow_eq : z ^ p = 1 := ιM.injective (by rw [map_pow, hz, bounded_integral_power_and_root, map_one])
  have evaluation_degree_bound_weighted_homogeneity_evaluation_integral : v z ≤ 1 := (pow_le_one_iff hp).1 (by rw [← map_pow, h_z_pow_eq, map_one])
  refine Subring.closure_induction (p := fun c _ => ∃ m : M, v m ≤ 1 ∧ ιM m = c) ?_ ?_ ?_ ?_ ?_ ?_ hc
  · intro x hx
    rw [Set.mem_singleton_iff] at hx
    exact ⟨z, evaluation_degree_bound_weighted_homogeneity_evaluation_integral, hz.trans hx.symm⟩
  · exact ⟨0, by simp, map_zero ιM⟩
  · exact ⟨1, by simp, map_one ιM⟩
  · rintro x y - - ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a + b, v.map_add_le ha hb, map_add ιM a b⟩
  · rintro x - ⟨a, ha, rfl⟩
    exact ⟨-a, by rwa [Valuation.map_neg], map_neg ιM a⟩
  · rintro x y - - ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a * b, by rw [map_mul]; exact mul_le_one' ha hb, map_mul ιM a b⟩

private theorem polynomial_coeff_lifting {M Γ₀ : Type} [Field M] [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation M Γ₀) (ιM : M →+* ℂ) (p : ℕ) [Fact p.Prime] (hζ : ∃ z : M, ιM z = std_add_char_zmod p)
    (c : Polynomial (cyclotomic_subring p)) : ∃ d : ℕ → M, (∀ i, v (d i) ≤ 1) ∧ ∀ t : M,
      ιM (∑ i ∈ c.support, d i * t ^ i) = Polynomial.eval₂ (cyclotomic_subring p).subtype (ιM t) c := by
  choose d moller_column_decomposition modular_difference_expression_derivative using fun i => cyclotomic_lifting_valuation v ιM p hζ (c.coeff i).2
  refine ⟨d, moller_column_decomposition, fun t => ?_⟩
  rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_pow, modular_difference_expression_derivative]
  rfl

private theorem poly_eval_valuation_bound {M Γ₀ : Type} [Field M] [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation M Γ₀) (s : Finset ℕ) (d : ℕ → M) (hd : ∀ i, v (d i) ≤ 1) {a : M} (ha : v a ≤ 1) :
    v (∑ i ∈ s, d i * a ^ i) ≤ 1 :=
  v.map_sum_le fun i _ => by rw [map_mul, map_pow]; exact mul_le_one' (hd i) (pow_le_one' ha i)

private theorem poly_eval_close_preservation {M Γ₀ : Type} [Field M] [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation M Γ₀) (s : Finset ℕ) (d : ℕ → M) (hd : ∀ i, v (d i) ≤ 1) {a b : M}
    (ha : v a ≤ 1) (hb : v b ≤ 1) (hab : v (a - b) < 1) :
    v (∑ i ∈ s, d i * a ^ i - ∑ i ∈ s, d i * b ^ i) < 1 := by
  rw [← Finset.sum_sub_distrib]
  refine v.map_sum_lt one_ne_zero fun i _ => ?_
  rw [← mul_sub, ← geom_sum₂_mul, map_mul, map_mul]
  refine mul_lt_of_le_one_of_lt (hd i) (mul_lt_of_le_one_of_lt ?_ hab)
  refine v.map_sum_le fun k _ => ?_
  rw [map_mul, map_pow, map_pow]
  exact mul_le_one' (pow_le_one' ha _) (pow_le_one' hb _)

open Classical in
theorem height_one_spectrum_main_valuation_height_bounds_5_2 (hT : axiom_bundle_for_modular_invariant_program) {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] (ι : L →+* ℂ) (p : ℕ) [Fact p.Prime]
    (W : WeierstrassCurve K) (e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point)
    (he : Function.Injective e ∧ ∀ T, p • T = 0 → T ∈ e.range) (τ : ℍ)
    (hτ : ∃ Λ : PeriodPair, period_pair_matches_invariants (W.map (ι.comp (algebraMap K L))) Λ ∧
      (τ : ℂ) = Λ.ω₁ / Λ.ω₂ ∧ ∀ v : Fin 2 → ZMod p, v ≠ 0 →
        ι ((e v).xRep 0) = Λ.weierstrassP (((v 0).val * Λ.ω₂ - (v 1).val * Λ.ω₁) / p) -
          ι (algebraMap K L W.b₂) / 12) (hΔ : W.Δ ≠ 0) (l : ℕ) (hl : l.Prime) (h_norm_bound_5 : 5 ≤ l) (ring_equiv_mul_div_identity : l ≠ p) {M : Type} [Field M] [NumberField M] [Algebra L M] (ιM : M →+* ℂ)
    (incl_mem : ιM.comp (algebraMap L M) = ι) (hζ : ∃ z : M, ιM z = std_add_char_zmod p)
    (preservation : ∀ (τ₀ : ℍ) (A : Matrix (Fin 2) (Fin 2) ℤ), A.det = l → perm_preserves_agreement_sets A τ₀ τ₀ →
      ∀ (k : Fin 3) (v : Fin 2 → ZMod p), v ≠ 0 → ∃ x : M, ιM x = power_of_twelve_p k p * scaled_weierstrass_triple k p v τ₀)
    (q : HeightOneSpectrum (𝓞 K)) (hq : Ideal.absNorm q.asIdeal = l)
    (w : HeightOneSpectrum (𝓞 L)) (hw : w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = q.asIdeal)
    (w' : HeightOneSpectrum (𝓞 M)) (hw' : w'.asIdeal.comap (algebraMap (𝓞 L) (𝓞 M)) = w.asIdeal) (h_j_in_q : q.valuation K (j_invariant_variant W) ≤ 1) (τ₀ : ℍ) (A : Matrix (Fin 2) (Fin 2) ℤ)
    (hA : A.det = l) (h_tau_pos : perm_preserves_agreement_sets A τ₀ τ₀) (j₀ : M) (sieve_bound : ιM j₀ = modular_j_invariant_ratio τ₀)
    (h_approx_bound_6 : w'.valuation M (algebraMap L M (algebraMap K L (j_invariant_variant W)) - j₀) < 1) :
    ∃ g : SL(2, ℤ), ∀ (k : Fin 3) (v : Fin 2 → ZMod p), v ≠ 0 → ∃ x : M,
      ιM x = power_of_twelve_p k p * scaled_weierstrass_triple k p v (g • τ₀) ∧
      w'.valuation M (algebraMap L M (weber_function_value k p W (e v)) - x) < 1 := by
  classical
  obtain ⟨Λ, hΛ, lattice_bound, -⟩ := id hτ
  set V := w'.valuation M
  set left_comp_is_lie_hom := algebraMap L M (algebraMap K L (j_invariant_variant W)) with h_left_comp_lie_hom
  have iota_m_ne_zero : ιM left_comp_is_lie_hom = modular_j_invariant_ratio τ := by
    have h1 : ιM left_comp_is_lie_hom = ι (algebraMap K L (j_invariant_variant W)) := RingHom.congr_fun incl_mem _
    have delta_ne_zero_4 : (W.map (ι.comp (algebraMap K L))).Δ ≠ 0 := by
      rw [WeierstrassCurve.map_Δ]
      exact (map_ne_zero _).2 hΔ
    rw [h1, j_invariant_equality_for_weierstrass_curve hT.j_invariant_ratio _ delta_ne_zero_4 Λ hΛ τ lattice_bound]
    simp [j_invariant_variant, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ]
  have h_mem_p : V left_comp_is_lie_hom ≤ 1 := by
    have : w.asIdeal.LiesOver q.asIdeal := ⟨hw.symm⟩
    have : w'.asIdeal.LiesOver w.asIdeal := ⟨hw'.symm⟩
    rw [h_left_comp_lie_hom, ← HeightOneSpectrum.valuation_liesOver M w w',
      ← HeightOneSpectrum.valuation_liesOver L q w]
    exact pow_le_one' (pow_le_one' h_j_in_q _) _
  have hj0 : V j₀ ≤ 1 := by
    rw [show j₀ = left_comp_is_lie_hom - (left_comp_is_lie_hom - j₀) by ring]
    exact V.map_sub_le h_mem_p h_approx_bound_6.le
  let _ := sl2zmodp_mul_action p
  obtain ⟨H, hH⟩ := hT.symmetric (cyclotomic_subring p) (Fin 3 × (Fin 2 → ZMod p)) p p (modular_form_eval_at_tau p)
    (Fact.out : p.Prime).pos (exists_beta_in_set_with_property hT.beta_seq_height_bound_5 p)
    (fun g b τ => modular_j_invariance hT.theta_covariance p g b τ)
  set E := Finset.univ.filter
    (fun σ : Equiv.Perm (Fin 3 × (Fin 2 → ZMod p)) => ∃ g : SL(2, ℤ), ∀ a, g • a = σ a) with h_e_def_2
  have h_pow_identity : 1 ∈ E := Finset.mem_filter.2 ⟨Finset.mem_univ _, 1, fun a => one_smul _ a⟩
  let a2_2 : Fin 3 × (Fin 2 → ZMod p) → M := fun b =>
    if b.2 = 0 then 0 else algebraMap L M (weber_function_value b.1 p W (e b.2))
  have hxv : ∀ b, ιM (a2_2 b) = modular_form_eval_at_tau p b τ := by
    intro b
    by_cases h : b.2 = 0
    · simp [a2_2, modular_form_eval_at_tau, h]
    · simp only [a2_2, modular_form_eval_at_tau, h, ite_false]
      rw [← weber_function_analytic_identity ι p W e he τ hτ hΔ b.1 b.2 h]
      exact RingHom.congr_fun incl_mem _
  have hy : ∀ b : Fin 3 × (Fin 2 → ZMod p), ∃ y : M, ιM y = modular_form_eval_at_tau p b τ₀ := by
    intro b
    by_cases h : b.2 = 0
    · exact ⟨0, by simp [modular_form_eval_at_tau, h]⟩
    · obtain ⟨y, hy⟩ := preservation τ₀ A hA h_tau_pos b.1 b.2 h
      exact ⟨y, by simp [modular_form_eval_at_tau, h, hy]⟩
  choose evaluate_y_over_D hyv using hy
  have map_sigma_eq : ∀ (z : Fin 3 × (Fin 2 → ZMod p) → M) (t : ℍ), (∀ b, ιM (z b) = modular_form_eval_at_tau p b t) →
      MvPolynomial.map ιM (perm_polynomial_product_valuation_height_bounds_5_2 E z) =
        MvPolynomial.map (Polynomial.eval₂RingHom (cyclotomic_subring p).subtype (modular_j_invariant_ratio t)) H := by
    intro z t hz
    rw [perm_polynomial_map_compat]
    simp only [hz, perm_polynomial_product_valuation_height_bounds_5_2]
    convert hH t
  have hcoeff : ∀ m, ∃ d : ℕ → M, (∀ i, V (d i) ≤ 1) ∧
      (perm_polynomial_product_valuation_height_bounds_5_2 E a2_2).coeff m = ∑ i ∈ (H.coeff m).support, d i * left_comp_is_lie_hom ^ i ∧
      (perm_polynomial_product_valuation_height_bounds_5_2 E evaluate_y_over_D).coeff m = ∑ i ∈ (H.coeff m).support, d i * j₀ ^ i := by
    intro m
    obtain ⟨d, hd, hdt⟩ := polynomial_coeff_lifting V ιM p hζ (H.coeff m)
    refine ⟨d, hd, ιM.injective ?_, ιM.injective ?_⟩
    · rw [hdt, iota_m_ne_zero, ← MvPolynomial.coeff_map, map_sigma_eq a2_2 τ hxv, MvPolynomial.coeff_map]
      rfl
    · rw [hdt, sieve_bound, ← MvPolynomial.coeff_map, map_sigma_eq evaluate_y_over_D τ₀ hyv, MvPolynomial.coeff_map]
      rfl
  have h_is_integral_4 := perm_symm_valuation_coeff_bound V E h_pow_identity a2_2 fun m => by
    obtain ⟨d, hd, h1, -⟩ := hcoeff m
    rw [h1]
    exact poly_eval_valuation_bound V _ d hd h_mem_p
  have h_decomp_2 := perm_symm_valuation_coeff_bound V E h_pow_identity evaluate_y_over_D fun m => by
    obtain ⟨d, hd, -, h2⟩ := hcoeff m
    rw [h2]
    exact poly_eval_valuation_bound V _ d hd hj0
  obtain ⟨σ, hσ, h_perm_symm_close⟩ := perm_symm_valuation_close_pair V E h_pow_identity a2_2 evaluate_y_over_D h_is_integral_4 h_decomp_2 fun m => by
    obtain ⟨d, hd, h1, h2⟩ := hcoeff m
    rw [h1, h2]
    exact poly_eval_close_preservation V _ d hd h_mem_p hj0 h_approx_bound_6
  obtain ⟨g, hg⟩ := (Finset.mem_filter.1 hσ).2
  refine ⟨g⁻¹, fun k v boolean_component_weight => ⟨evaluate_y_over_D (σ (k, v)), ?_, ?_⟩⟩
  · rw [hyv, ← hg, ← modular_j_invariance hT.theta_covariance p g⁻¹ (g • (k, v)) τ₀]
    have h2 : (((g • (k, v)).1, ((g⁻¹).1.map ((↑) : ℤ → ZMod p)).mulVec (g • (k, v)).2) :
        Fin 3 × (Fin 2 → ZMod p)) = (k, v) := inv_smul_smul g (k, v)
    rw [h2]
    simp [modular_form_eval_at_tau, boolean_component_weight]
  · simpa [a2_2, boolean_component_weight] using h_perm_symm_close (k, v)

end valuation_height_bounds_4
