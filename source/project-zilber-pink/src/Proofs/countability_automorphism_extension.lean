import Proofs.integral_coeff_homogeneity
import Proofs.valuation_schanuel_definitions

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.W.countability_and_automorphisms
open MvPolynomial MeasureTheory
open matrix_quadratic_form_bounds.F (algebraic_closure_Q_in_C)

theorem box_theta_transform : Countable algebraic_closure_Q_in_C := by
  exact ((Algebraic.countable ℚ ℂ).mono (s₁ := (algebraic_closure_Q_in_C : Set ℂ)) fun x hx => IsIntegral.isAlgebraic hx).to_subtype
theorem countable_mv_polynomial (σ R : Type) [Countable σ] [CommRing R] [Countable R] : Countable (MvPolynomial σ R) := by
  exact (basisMonomials σ R).repr.injective.countable
theorem countable_polynomial (R : Type) [CommRing R] [Countable R] : Countable (Polynomial R) := by
  exact (Polynomial.basisMonomials R).repr.injective.countable

theorem pad_index_with_zeros (aut : matrix_quadratic_form_bounds.F.structural_axioms) {A : Type} [CommRing A] [IsDomain A] [Countable A] (f g : A →+* ℂ) (hf : Function.Injective f)
    (hg : Function.Injective g) : ∃ φ : ℂ ≃+* ℂ, ∀ a, φ (f a) = g a := by
  have : Countable (FractionRing A) := Function.Surjective.countable
    (f := fun p : A × A => algebraMap A (FractionRing A) p.1 / algebraMap A (FractionRing A) p.2) fun z => by
      obtain ⟨x, y, -, h⟩ := IsFractionRing.div_surjective A z
      exact ⟨(x, y), h⟩
  let f' : FractionRing A →+* ℂ := IsFractionRing.lift hf
  obtain ⟨φ, h⟩ := (aut f'.fieldRange f'.rangeRestrictFieldEquiv.surjective.countable).1
    ((IsFractionRing.lift hg : FractionRing A →+* ℂ).comp f'.rangeRestrictFieldEquiv.symm.toRingHom)
  refine ⟨φ, fun a => ?_⟩
  have h1 := h (f'.rangeRestrictFieldEquiv (algebraMap A _ a))
  rw [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, RingEquiv.symm_apply_apply,
    IsFractionRing.lift_algebraMap] at h1
  rw [← h1, ← IsFractionRing.lift_algebraMap (K := FractionRing A) hf a]
  rfl

theorem conj (aut : matrix_quadratic_form_bounds.F.structural_axioms) {R : Type} [CommRing R] [IsDomain R] [Countable R] {P : Polynomial R} (hm : P.Monic) (hp : Prime P)
    (f g : R →+* ℂ) (hf : Function.Injective f) (hg : Function.Injective g) {β τ : ℂ} (h1 : P.eval₂ f β = 0)
    (h2 : P.eval₂ g τ = 0) : ∃ φ : ℂ ≃+* ℂ, (∀ a, φ (f a) = g a) ∧ φ β = τ := by
  have := AdjoinRoot.isDomain_of_prime hp
  have := hm.finite_adjoinRoot
  have := countable_polynomial R
  have : Countable (AdjoinRoot P) := AdjoinRoot.mk_surjective.countable
  have inj : ∀ (f : R →+* ℂ) x (h : P.eval₂ f x = 0), Function.Injective f → Function.Injective (AdjoinRoot.lift f x h) :=
    fun f x h hf => (RingHom.injective_iff_ker_eq_bot _).2 (Ideal.eq_bot_of_under_eq_bot (R := R) (eq_bot_iff.2 fun a ha =>
      hf (((AdjoinRoot.lift_of h).symm.trans ha).trans (map_zero f).symm)))
  obtain ⟨φ, h⟩ := pad_index_with_zeros aut _ _ (inj f β h1 hf) (inj g τ h2 hg)
  exact ⟨φ, fun a => by simpa using h (AdjoinRoot.of P a), by simpa using h (AdjoinRoot.root P)⟩

theorem lift {κ : Type} (S : Subring ℂ) (p : MvPolynomial κ ℂ) (h : ∀ μ, p.coeff μ ∈ S) : ∃ q, map S.subtype q = p := by
  rw [p.as_sum]
  exact sum_mem (S := (map S.subtype).range) fun μ _ => ⟨monomial μ ⟨_, h μ⟩, map_monomial _ _ _⟩

theorem homogeneous_scaling_identity {σ R : Type} [CommRing R] (φ : R →+* ℂ) {P : Polynomial (MvPolynomial σ R)} {k : ℕ}
    (h : ∀ m, (P.coeff m).IsHomogeneous ((P.natDegree - m) * k)) (l τ : ℂ) (x : σ → ℂ) :
    P.eval₂ (eval₂Hom φ fun i => l * x i) (l ^ k * τ) = l ^ (P.natDegree * k) * P.eval₂ (eval₂Hom φ x) τ := by
  rw [Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hm))
  rw [coe_eval₂Hom, coe_eval₂Hom, scaled_power_adjoin_integral.linear_bound_by_E φ (h m), hd, Nat.add_sub_cancel_left]
  ring

theorem iterate_R_ge_two {σ K : Type} [Field K] [CharZero K] (p : MvPolynomial σ K) (d : ℕ)
    (h : eval₂ C (fun i => C 2 * X i) p = p * C 2 ^ d) : p.IsHomogeneous d := by
  classical
  have h1 : ∀ (p : MvPolynomial σ K) μ, (eval₂ C (fun i => C 2 * X i) p : MvPolynomial σ K).coeff μ = 2 ^ μ.degree * p.coeff μ := by
    intro p μ
    induction p using MvPolynomial.induction_on' with
    | monomial ν c =>
      rw [scaled_power_adjoin_integral.linear_bound_by_E C (isHomogeneous_monomial c rfl), eval₂_eta, ← map_pow, coeff_C_mul, coeff_monomial]
      split_ifs with h <;> simp [h]
    | add p q hp hq => rw [eval₂_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, hp, hq, mul_add]
  intro μ hμ
  have h2 := h1 p μ
  rw [h, mul_comm p, ← map_pow, coeff_C_mul] at h2
  have h3 : 2 ^ d = 2 ^ μ.degree := by exact_mod_cast mul_right_cancel₀ hμ h2
  rw [Nat.pow_right_injective le_rfl h3, Finsupp.degree_eq_weight_one]
  rfl

variable {e : ℕ}
theorem coeff_vanishes_under_specialized_map (t : Fin e → ℂ) (u : ℂ) (h : AlgebraicIndependent algebraic_closure_Q_in_C fun o : Option (Fin e) => o.elim u t) :
    Function.Injective (eval₂Hom algebraic_closure_Q_in_C.subtype fun i => u * (Fin.cons 1 t : Fin (e + 1) → ℂ) i) := by
  refine (injective_iff_map_eq_zero _).2 fun p hp => ?_
  let θ : Fin (e + 1) → MvPolynomial (Option (Fin e)) algebraic_closure_Q_in_C := fun i => X none * (Fin.cons 1 (fun j => X (some j)) : Fin (e + 1) → _) i
  have h1 : aeval θ p = 0 := algebraicIndependent_iff.1 h _ (by
    rw [comp_aeval_apply]
    refine Eq.trans (congrArg (fun f => aeval f p) (funext fun i => ?_)) hp
    cases i using Fin.cases <;> simp [θ])
  refine (mul_eq_zero.1 (MvPolynomial.funext (p := X 0 * p) (q := 0) fun y => ?_)).resolve_left (X_ne_zero 0)
  rw [map_mul, eval_X, map_zero]
  by_cases y0_in_domain_X : y 0 = 0
  · rw [y0_in_domain_X, zero_mul]
  · have h2 := congrArg (aeval fun o : Option (Fin e) => o.elim (y 0) fun j => y j.succ / y 0) h1
    rw [comp_aeval_apply, map_zero] at h2
    refine mul_eq_zero_of_right _ (Eq.trans (congrArg (fun f => aeval f p) (funext fun i => ?_)) h2)
    cases i using Fin.cases <;> simp [θ, mul_div_cancel₀, y0_in_domain_X]

theorem exists_monic_homogeneous_family_for_integrality (aut : matrix_quadratic_form_bounds.F.structural_axioms) (t : Fin e → ℂ) (ht : AlgebraicIndependent algebraic_closure_Q_in_C t) (k : ℕ) (a : ℂ)
    (hi : Int (Set.univ : Set Unit) algebraic_closure_Q_in_C k (fun _ => a) fun _ => (Fin.cons 1 t : Fin (e + 1) → ℂ)) :
    ∃ (n : ℕ) (P : ℕ → Polynomial (MvPolynomial (Fin (e + 1)) algebraic_closure_Q_in_C)), ∀ N, (P N).Monic ∧ (P N).natDegree ≤ n ∧
      (∀ m, ((P N).coeff m).IsHomogeneous (((P N).natDegree - m) * (k * N))) ∧ P 1 ∣ Polynomial.expand _ N (P N) ∧
      (P N).eval₂ (eval₂Hom algebraic_closure_Q_in_C.subtype (Fin.cons 1 t)) (a ^ N) = 0 ∧ ∀ τ, (P N).eval₂ (eval₂Hom algebraic_closure_Q_in_C.subtype (Fin.cons 1 t)) τ = 0 →
        ∃ ψ : ℂ ≃+* ℂ, (∀ c ∈ algebraic_closure_Q_in_C, ψ c = c) ∧ (∀ i, ψ (t i) = t i) ∧ ψ a ^ N = τ := by
  have := box_theta_transform
  have := countable_mv_polynomial (Option (Fin e)) algebraic_closure_Q_in_C
  have := countable_mv_polynomial (Fin (e + 1)) algebraic_closure_Q_in_C
  let A := (aeval (fun o : Option (Fin e) => o.elim a t) : MvPolynomial _ algebraic_closure_Q_in_C →ₐ[algebraic_closure_Q_in_C] ℂ).range
  have : Countable A := (AlgHom.rangeRestrict_surjective _).countable
  have := countable_polynomial A
  have commuting_subalgebra_def : ∀ i, t i ∈ A := fun i => ⟨X (some i), aeval_X _ _⟩
  obtain ⟨u, hu⟩ : ∃ u : ℂ, Transcendental A u := by
    by_contra hn
    exact not_countable_complex ((Algebraic.countable A ℂ).mono fun x _ => by_contra fun h => hn ⟨x, h⟩)
  have u0 : u ≠ 0 := fun h => hu (h ▸ isAlgebraic_zero)
  have inj := coeff_vanishes_under_specialized_map t u (AlgebraicIndependent.option_iff.2 ⟨ht, hu.of_tower_top_of_subalgebra_le
    (Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact commuting_subalgebra_def i))⟩)
  have hu2 : Transcendental A (2 * u) := fun h => hu (by
    have := (isAlgebraic_algebraMap (A := ℂ) (algebraMap algebraic_closure_Q_in_C A 2⁻¹)).mul h
    rwa [← IsScalarTower.algebraMap_apply, map_inv₀, map_ofNat, inv_mul_cancel_left₀ two_ne_zero] at this)
  obtain ⟨ρ, hρ⟩ := pad_index_with_zeros aut (Polynomial.aeval u : Polynomial A →ₐ[A] ℂ).toRingHom (Polynomial.aeval (2 * u)).toRingHom
    (transcendental_iff_injective.1 hu) (transcendental_iff_injective.1 hu2)
  have sympl_alg_hom : ∀ x ∈ A, ρ x = x := fun x hx => by simpa using hρ (Polynomial.C ⟨x, hx⟩)
  have h_rho_eq : ρ u = 2 * u := by simpa using hρ Polynomial.X
  set χ := eval₂Hom algebraic_closure_Q_in_C.subtype fun i => u * (Fin.cons 1 t : Fin (e + 1) → ℂ) i with hχ
  let _ := χ.toAlgebra
  have : FaithfulSMul (MvPolynomial (Fin (e + 1)) algebraic_closure_Q_in_C) ℂ := (faithfulSMul_iff_algebraMap_injective _ _).2 inj
  have i_two_ge_one : IsIntegral (MvPolynomial (Fin (e + 1)) algebraic_closure_Q_in_C) (u ^ k * a) := by
    obtain ⟨P, p1, p2, two_pow_le_ack_three⟩ := hi
    obtain ⟨q, rfl, q_bracket_bound, pm_identity⟩ := Polynomial.lifts_and_natDegree_eq_and_monic ((Polynomial.lifts_iff_coeff_lifts
      (f := map (σ := Fin (e + 1)) algebraic_closure_Q_in_C.subtype) P).2 fun m => lift algebraic_closure_Q_in_C.toSubring _ (p2 m).2) p1
    have h := homogeneous_scaling_identity (RingHom.id ℂ) (fun m => (p2 m).1) u a (Fin.cons 1 t)
    rw [show Polynomial.eval₂ (eval₂Hom (RingHom.id ℂ) (Fin.cons 1 t)) a _ = 0 from two_pow_le_ack_three () trivial, mul_zero,
      Polynomial.eval₂_map] at h
    refine ⟨q, pm_identity, Eq.trans ?_ h⟩
    exact congrArg (fun f => q.eval₂ f _) (RingHom.ext fun p => (eval₂_map algebraic_closure_Q_in_C.subtype _ (RingHom.id ℂ) p).symm)
  have iN := i_two_ge_one.pow
  have fin : Module.Finite (MvPolynomial (Fin (e + 1)) algebraic_closure_Q_in_C) (Algebra.adjoin (MvPolynomial (Fin (e + 1)) algebraic_closure_Q_in_C) {u ^ k * a}) :=
    Algebra.finite_adjoin_simple_of_isIntegral i_two_ge_one
  have hom : ∀ N m, ((minpoly (MvPolynomial (Fin (e + 1)) algebraic_closure_Q_in_C) ((u ^ k * a) ^ N)).coeff m).IsHomogeneous
      (((minpoly (MvPolynomial (Fin (e + 1)) algebraic_closure_Q_in_C) ((u ^ k * a) ^ N)).natDegree - m) * (k * N)) := fun N m => by
    let r : MvPolynomial (Fin (e + 1)) algebraic_closure_Q_in_C := C 2 ^ (k * N)
    let η : MvPolynomial (Fin (e + 1)) algebraic_closure_Q_in_C →+* MvPolynomial (Fin (e + 1)) algebraic_closure_Q_in_C := eval₂Hom C fun i => C 2 * X i
    have e1 : ρ.toRingHom.comp χ = χ.comp η := ringHom_ext (fun c => by simpa [hχ, η] using sympl_alg_hom c (A.algebraMap_mem c)) fun i => by
      have h_radius_2 : ρ ((Fin.cons 1 t : Fin (e + 1) → ℂ) i) = (Fin.cons 1 t : Fin (e + 1) → ℂ) i := by
        cases i using Fin.cases
        exacts [map_one ρ, sympl_alg_hom _ (commuting_subalgebra_def _)]
      simp only [RingHom.comp_apply, hχ, η, eval₂Hom_X', map_mul, eval₂Hom_C]
      show ρ u * ρ _ = 2 * _
      rw [h_rho_eq, h_radius_2, mul_assoc]
    have e2 : ρ ((u ^ k * a) ^ N) = r • (u ^ k * a) ^ N := by
      have : algebraMap _ ℂ r = 2 ^ (k * N) := by
        show χ _ = _
        rw [map_pow, hχ, eval₂Hom_C]; rfl
      rw [map_pow, map_mul, map_pow, h_rho_eq, sympl_alg_hom a ⟨X none, aeval_X _ _⟩, Algebra.smul_def, this]
      ring
    have m1 := minpoly.monic (iN N)
    have d1 := minpoly.isIntegrallyClosed_dvd ((iN N).smul r) (p := (minpoly _ ((u ^ k * a) ^ N)).map η) (by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map, ← e2]
      refine Eq.trans (congrArg (fun f => Polynomial.eval₂ f _ _) e1.symm) ((Polynomial.hom_eval₂ _ χ ρ.toRingHom _).symm.trans ?_)
      exact (congrArg ρ (minpoly.aeval _ _)).trans (map_zero ρ))
    rw [IsIntegrallyClosed.minpoly_smul (pow_ne_zero _ (C_ne_zero.2 two_ne_zero)) (iN N)] at d1
    have d2 := congrArg (·.coeff m) (Polynomial.eq_of_monic_of_dvd_of_natDegree_le ((Polynomial.monic_scaleRoots_iff _).2 m1)
      (m1.map η) d1 (by rw [Polynomial.natDegree_scaleRoots]; exact Polynomial.natDegree_map_le))
    simp only [Polynomial.coeff_map, Polynomial.coeff_scaleRoots, ← pow_mul] at d2
    exact iterate_R_ge_two _ _ (by rw [mul_comm (_ - _)]; exact d2)
  refine ⟨(⊤ : Submodule (MvPolynomial (Fin (e + 1)) algebraic_closure_Q_in_C)
    (Algebra.adjoin (MvPolynomial (Fin (e + 1)) algebraic_closure_Q_in_C) {u ^ k * a})).spanFinrank, fun N => minpoly _ ((u ^ k * a) ^ N), fun N =>
    ⟨minpoly.monic (iN N), ?_, hom N, minpoly.isIntegrallyClosed_dvd (iN 1) ?_, ?_, fun τ hτ => ?_⟩⟩
  · refine le_of_eq_of_le ?_ (minpoly.natDegree_le_spanFinrank _ (⟨_, Algebra.self_mem_adjoin_singleton _ _⟩ ^ N))
    rw [← minpoly.algHom_eq (Subalgebra.val _) Subtype.val_injective]
    rfl
  · rw [Polynomial.expand_aeval, pow_one, minpoly.aeval]
  · have h := homogeneous_scaling_identity algebraic_closure_Q_in_C.subtype (hom N) u (a ^ N) (Fin.cons 1 t)
    rw [pow_mul u k, ← mul_pow] at h
    exact (mul_eq_zero.1 (h.symm.trans (minpoly.aeval _ _))).resolve_left (pow_ne_zero _ u0)
  · have h := homogeneous_scaling_identity algebraic_closure_Q_in_C.subtype (hom N) u τ (Fin.cons 1 t)
    rw [hτ, mul_zero] at h
    obtain ⟨ψ, h1, h2⟩ := conj aut (minpoly.monic (iN N)) (minpoly.prime_of_isIntegrallyClosed (iN N)) χ χ inj inj
      (minpoly.aeval _ _) h
    have h3 : ψ u = u := by simpa [hχ] using h1 (X 0)
    refine ⟨ψ, fun c hc => by simpa [hχ] using h1 (C ⟨c, hc⟩), fun i => by simpa [hχ, h3, u0] using h1 (X i.succ), ?_⟩
    rw [map_pow, map_mul, map_pow, h3, mul_pow, ← pow_mul] at h2
    exact mul_left_cancel₀ (pow_ne_zero _ u0) h2

theorem main_theorem_direct (t : Fin e → ℂ) (ht : AlgebraicIndependent algebraic_closure_Q_in_C t) (c : algebraic_closure_Q_in_C) (h : ∀ O, matrix_determinant_diophantine_approximation.is_p_adic_valuation_cond t O → (c : ℂ) ∈ O) :
    IsIntegral ℤ (c : ℂ) := by
  classical
  by_contra hn
  obtain ⟨V, -, hV⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn (x := c) (R := (integralClosure ℤ algebraic_closure_Q_in_C).toSubring)
    fun hc => hn (IsIntegral.map algebraic_closure_Q_in_C.subtype.toIntAlgHom hc)
  let f : MvPolynomial (Fin e) V →+* ℂ := eval₂Hom (algebraic_closure_Q_in_C.subtype.comp V.subtype) t
  have algebraic_extension_formally_etale : ∀ p, f p = aeval t (map V.subtype p) := fun p => (eval₂_map V.subtype t algebraic_closure_Q_in_C.subtype p).symm
  let π := map (σ := Fin e) (IsLocalRing.residue V)
  have := RingHom.ker_isPrime π
  have triple_y_one_one_y_inv : ∀ y : (RingHom.ker π).primeCompl, IsUnit (f y) := fun y => Ne.isUnit fun h0 => y.2 (by
    rw [algebraic_extension_formally_etale] at h0
    rw [map_injective V.subtype Subtype.val_injective ((algebraicIndependent_iff.1 ht _ h0).trans (map_zero _).symm)]
    exact zero_mem _)
  obtain ⟨O, one_le_I_one, one_le_two_pow_nat⟩ := IsLocalRing.exists_factor_valuationRing
    (IsLocalization.lift (S := Localization.AtPrime (RingHom.ker π)) triple_y_one_one_y_inv)
  have mv_poly_int_to_complex_reindex : ∀ p, f p ∈ O := fun p => by simpa using one_le_I_one (algebraMap _ _ p)
  have un : ∀ p, f p ≠ 0 ∧ (f p)⁻¹ ∈ O ↔ π p ≠ 0 := fun p => by
    refine Iff.trans ?_ (IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime (RingHom.ker π)) (RingHom.ker π) p)
    rw [← isUnit_map_iff ((IsLocalization.lift (S := Localization.AtPrime (RingHom.ker π)) triple_y_one_one_y_inv).codRestrict O.toSubring one_le_I_one),
      Submonoid.isUnit_iff_and]
    simp
  have algebraic_dependence_scaling_algebraic_dependence_bounds : ∀ x : algebraic_closure_Q_in_C, (x : ℂ) ∈ O ↔ x ∈ V := fun x => ⟨fun hx => by_contra fun hx' => by
    have x0 : x ≠ 0 := fun h => hx' (h ▸ zero_mem V)
    have h1 := (un (C ⟨x⁻¹, (V.mem_or_inv_mem x).resolve_left hx'⟩)).1 (by simpa [f, x0] using hx)
    rw [map_C, C_ne_zero, IsLocalRing.residue_ne_zero_iff_isUnit, Submonoid.isUnit_iff_and] at h1
    exact hx' (by simpa using h1.2), fun hx => by simpa [f] using mv_poly_int_to_complex_reindex (C ⟨x, hx⟩)⟩
  have p_lifts_to_ring : ∀ q : MvPolynomial (Fin e) algebraic_closure_Q_in_C, (∀ μ, q.coeff μ ∈ V) → ∃ p, map V.subtype p = q := fun q hq => by
    rw [q.as_sum]
    exact sum_mem (S := (map V.subtype).range) fun μ _ => ⟨monomial μ ⟨_, hq μ⟩, map_monomial _ _ _⟩
  refine hV ((algebraic_dependence_scaling_algebraic_dependence_bounds c).1 (h O fun p hp ρ => ?_))
  obtain ⟨q, rfl⟩ : ∃ q, map algebraic_closure_Q_in_C.subtype q = p := lift algebraic_closure_Q_in_C.toSubring p hp
  rw [eval_map, show eval₂ algebraic_closure_Q_in_C.subtype t q = aeval t q from rfl]
  simp only [coeff_map, Subfield.coe_subtype]
  by_cases q0 : q = 0
  · simp [q0]
  obtain ⟨ν, n1, shift_two⟩ := q.support.exists_max_image (fun μ => V.valuation (q.coeff μ)) (support_nonempty.2 q0)
  have c0 := mem_support_iff.1 n1
  have dvd_map : ∀ μ, (C (q.coeff ν)⁻¹ * q).coeff μ ∈ V := fun μ => by
    rw [coeff_C_mul, ← V.valuation_le_one_iff, map_mul, map_inv₀, inv_mul_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 c0))]
    by_cases hμ : μ ∈ q.support
    · exact shift_two μ hμ
    · simp [notMem_support_iff.1 hμ]
  obtain ⟨p, hp⟩ := p_lifts_to_ring _ dvd_map
  have p1 : p.coeff ν = 1 := Subtype.ext (by
    have := congrArg (·.coeff ν) hp
    simpa [coeff_map, c0] using this)
  obtain ⟨u1, double_submodule_via_product⟩ := (un p).2 fun h0 => by simpa [π, coeff_map, p1] using congrArg (·.coeff ν) h0
  have e1 : aeval t q = (q.coeff ν : ℂ) * f p := by
    rw [algebraic_extension_formally_etale, hp, map_mul, aeval_C, map_inv₀]
    exact (mul_inv_cancel_left₀ ((map_ne_zero (algebraMap algebraic_closure_Q_in_C ℂ)).2 c0) _).symm
  rw [e1, ← mul_assoc]
  refine ⟨fun hq μ => ?_, fun hq => mul_mem (hq ν) (mv_poly_int_to_complex_reindex p)⟩
  have := mul_mem (mul_mem hq double_submodule_via_product) ((algebraic_dependence_scaling_algebraic_dependence_bounds _).2 (dvd_map μ))
  rwa [mul_inv_cancel_right₀ u1, coeff_C_mul, mul_assoc, ← MulMemClass.coe_mul, mul_inv_cancel_left₀ c0] at this

theorem valuation_subring_comap_invariant {t : Fin e → ℂ} {O : ValuationSubring ℂ} (h : matrix_determinant_diophantine_approximation.is_p_adic_valuation_cond t O) (ψ : ℂ ≃+* ℂ) (h1 : ∀ c ∈ algebraic_closure_Q_in_C, ψ c = c)
    (h2 : ∀ i, ψ (t i) = t i) : matrix_determinant_diophantine_approximation.is_p_adic_valuation_cond t (O.comap ψ.toRingHom) := by
  intro p hp ρ
  have : ψ (eval t p) = eval t p := by simp only [eval_eq, map_sum, map_mul, map_prod, map_pow, h2, h1 _ (hp _)]
  simpa [ValuationSubring.mem_comap, this, h1 _ (hp _)] using h p hp (ψ ρ)

theorem null (tb : zero_set_measure_bound) (σ : algebraic_closure_Q_in_C →+* ℂ) :
    volume {x : Fin e → ℂ | ‖x‖ ≤ 1 ∧ ¬Function.Injective (eval₂Hom σ x)} = 0 := by
  have := box_theta_transform
  have := countable_mv_polynomial (Fin e) algebraic_closure_Q_in_C
  refine measure_mono_null (t := ⋃ p : {p : MvPolynomial (Fin e) algebraic_closure_Q_in_C // p ≠ 0}, {x | ‖x‖ ≤ 1 ∧ eval x (map σ p.1) = 0})
    (fun x hx => ?_) (measure_iUnion_null fun p => ?_)
  · have h := hx.2
    rw [injective_iff_map_eq_zero] at h
    push Not at h
    obtain ⟨p, p1, p2⟩ := h
    exact Set.mem_iUnion.2 ⟨⟨p, p2⟩, hx.1, (eval_map _ _ _).trans p1⟩
  · have p0 : map σ p.1 ≠ 0 := (map_ne_zero_iff _ (map_injective σ σ.injective)).2 p.2
    rcases e with _ | e
    · rw [Set.eq_empty_of_forall_notMem (s := {x | _}) fun x hx => p0 (MvPolynomial.funext fun y => by
        rw [Subsingleton.elim y x, hx.2, map_zero]), measure_empty]
    · refine le_zero_iff.1 (le_trans (measure_mono fun x hx => ?_) ((tb _ _ 0 0 p0).trans (by simp)))
      exact ⟨hx.1, 0, by simp, by simpa using hx.2⟩

end almost_complex_lattice_automorphic.W.countability_and_automorphisms
