import Proofs.iterated_p_div_subring

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.weight_decomposition_data
open Filter PowerSeries Matrix Nat TensorProduct nonZeroDivisors
variable {R S A n : Type} [CommRing R] [CommRing S] [CommRing A] [Fintype n] [DecidableEq n] {m p : ℕ} {η : R →+* S} {h : R}

theorem etale_implies_algebraic_and_integrally_closed [IsDomain A] [IsIntegrallyClosed A] [IsDomain S] [Algebra A S] [Algebra.Etale A S] :
    Algebra.IsAlgebraic A S ∧ IsIntegrallyClosed S := by
  have : FaithfulSMul A S := inferInstance
  have : Module.Finite (FractionRing A) (FractionRing A ⊗[A] S) := Algebra.FormallyUnramified.finite_of_free _ _
  have : Algebra.IsAlgebraic A S := ⟨fun s => (isAlgebraic_algHom_iff
    (Algebra.TensorProduct.includeRight (R := A) (A := FractionRing A) (B := S))
    (Algebra.TensorProduct.includeRight_injective (IsFractionRing.injective A (FractionRing A)))).1
      ((IsFractionRing.isAlgebraic_iff A (FractionRing A) _).2 (.of_finite _ _))⟩
  refine ⟨this, (IsLocalization.algEquiv (Algebra.algebraMapSubmonoid S A⁰) (S ⊗[A] FractionRing A)
    (FractionRing S)).isIntegrallyClosedIn.1 (isIntegrallyClosedIn_iff.2 ⟨Algebra.TensorProduct.includeLeft_injective
      (S := S) (IsFractionRing.injective A _), fun {z} i => ?_⟩)⟩
  obtain ⟨y, hy⟩ := (toIntegralClosure_bijective_of_smooth (R := A) (S := S) (B := FractionRing A)).2 ⟨z, i⟩
  obtain ⟨s, rfl⟩ := Algebra.TensorProduct.includeLeft_surjective (S := S) (T := integralClosure A (FractionRing A)) S
    (fun a => (IsIntegrallyClosed.algebraMap_eq_of_integral a.2).imp fun _ => Subtype.ext) y
  exact ⟨s, congrArg Subtype.val hy⟩
theorem discrete_valuation_ring_factorization {π : R} [IsHausdorff (Ideal.span {π}) R] : (∀ r : R, (∀ k, π ^ k ∣ r) → r = 0) ∧
    ∀ r : R, r ≠ 0 → ∃ k v, r = π ^ k * v ∧ ¬ π ∣ v :=
  have hs : ∀ r : R, (∀ k, π ^ k ∣ r) → r = 0 := fun r t => eq_zero_of_mem_all_powers (I := .span {π}) fun k => by
    rw [Ideal.span_singleton_pow]; exact Ideal.mem_span_singleton.2 (t k)
  ⟨hs, fun r c => ⟨_, (FiniteMultiplicity.not_iff_forall.not_right.2 (mt (hs _) c)).exists_eq_pow_mul_and_not_dvd⟩⟩
theorem bounded_root_growth_condition {π : R} (P : Prime π) (g : IsRegular π) [IsHausdorff (Ideal.span {π}) R] : IsDomain R := by
  have : NoZeroDivisors R := ⟨fun {a b} e => by_contra fun c => by
    obtain ⟨k, v, rfl, a2⟩ := (discrete_valuation_ring_factorization (π := π)).2 a (mt .inl c)
    obtain ⟨l, w, rfl, k_leq_R_bound⟩ := (discrete_valuation_ring_factorization (π := π)).2 b (mt .inr c)
    exact (P.dvd_or_dvd (show π ∣ v * w from ⟨0, (g.pow (k + l)).1 (by linear_combination e)⟩)).elim a2 k_leq_R_bound⟩
  have := nontrivial_of_ne _ _ P.1
  exact NoZeroDivisors.to_isDomain R
theorem prime_regular_adic_complete_implies_domain_integrally_closed {π : R} (P : Prime π) (g : IsRegular π) [IsAdicComplete (Ideal.span {π}) R] [IsDomain (R ⧸ Ideal.span {π})]
    [IsNoetherianRing (R ⧸ Ideal.span {π})] [IsIntegrallyClosed (R ⧸ Ideal.span {π})] : IsDomain R ∧ IsIntegrallyClosed R := by
  obtain ⟨hs, f⟩ := discrete_valuation_ring_factorization (π := π)
  have := bounded_root_growth_condition P g
  refine ⟨this, (isIntegrallyClosed_iff (FractionRing R)).2 fun {x} i => ?_⟩
  obtain ⟨a, b, index_three, rfl⟩ := IsFractionRing.div_surjective (A := R) x
  obtain ⟨d, d0, hd⟩ := i.isAlmostIntegral
  have bound_iterated := (map_ne_zero_iff _ (IsFractionRing.injective R (FractionRing R))).2 (nonZeroDivisors.ne_zero index_three)
  suffices b ∣ a from this.imp fun c e => by rw [e, map_mul, mul_div_cancel_left₀ _ bound_iterated]
  replace hd : ∀ k, b ^ k ∣ d * a ^ k := fun k => (hd k).imp fun c e => IsFractionRing.injective R (FractionRing R) (by
    rw [map_mul, map_mul, e, Algebra.smul_def, div_pow, mul_left_comm, map_pow, map_pow, mul_div_cancel₀ _ (pow_ne_zero k bound_iterated)])
  obtain ⟨k, b, rfl, k_leq_R_bound⟩ := f b (nonZeroDivisors.ne_zero index_three)
  obtain ⟨l, d, rfl, d2⟩ := f d (nonZeroDivisors.ne_zero d0)
  have cn : ∀ k j (z : R), b ^ k ∣ π ^ j * z → b ^ k ∣ z := fun k j z ⟨w, e⟩ => by
    obtain ⟨w, rfl⟩ := P.pow_dvd_of_dvd_mul_left j (mt P.dvd_of_dvd_pow k_leq_R_bound) ⟨z, e.symm⟩
    exact ⟨w, (g.pow j).1 (by linear_combination e)⟩
  obtain ⟨a, rfl⟩ : π ^ k ∣ a := by_contra fun c => by
    obtain ⟨j, v, rfl, a2⟩ := f a fun e => c (e ▸ dvd_zero _)
    obtain ⟨w, e⟩ := hd (l + 1)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt (not_le.1 fun t => c ((pow_dvd_pow π t).mul_right v))
    exact (P.dvd_or_dvd ⟨(π ^ k * b) ^ (l + 1) * w, (g.pow (l + j * (l + 1))).1 (by linear_combination e)⟩).elim d2
      (mt (P.dvd_of_dvd_pow (n := l + 1)) a2)
  refine mul_dvd_mul_left _ ?_
  have st : ∀ a : {a : R // ∀ k, b ^ k ∣ d * a ^ k}, ∃ c, ∃ a' : {a : R // ∀ k, b ^ k ∣ d * a ^ k}, a.1 = b * c + π * a'.1 := by
    rintro ⟨a, t⟩
    have z : ∀ r, ¬ π ∣ r → Ideal.Quotient.mk (.span {π}) r ≠ 0 := fun r => mt (Ideal.Quotient.eq_zero_iff_dvd _ _).1
    have bound_iterated := (map_ne_zero_iff _ (IsFractionRing.injective _ (FractionRing (R ⧸ Ideal.span {π})))).2 (z b k_leq_R_bound)
    obtain ⟨c, e⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (IsAlmostIntegral.isIntegral (R := R ⧸ Ideal.span {π})
      (s := algebraMap _ (FractionRing (R ⧸ Ideal.span {π})) (Ideal.Quotient.mk (.span {π}) a) /
        algebraMap _ _ (Ideal.Quotient.mk (.span {π}) b)) ⟨_, mem_nonZeroDivisors_of_ne_zero (z d d2), fun k => (t k).elim
          fun w e => ⟨Ideal.Quotient.mk _ w, by
            rw [Algebra.smul_def, div_pow, ← mul_div_assoc, eq_div_iff (pow_ne_zero k bound_iterated)]
            simp only [← map_pow, ← map_mul, e, mul_comm]⟩⟩)
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
    rw [eq_div_iff bound_iterated, ← map_mul, ← map_mul] at e
    obtain ⟨w, e⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 (IsFractionRing.injective _ _ e).symm)
    refine ⟨c, ⟨w, fun k => cn k k _ ?_⟩, by linear_combination e⟩
    rw [mul_left_comm, ← mul_pow, ← e, sub_eq_add_neg, add_pow, Finset.mul_sum]
    refine Finset.dvd_sum fun j s => ?_
    rw [← mul_assoc, ← mul_assoc, ← neg_mul, ← pow_mul_pow_sub b (Finset.mem_range_succ_iff.1 s)]
    exact (mul_dvd_mul (t j) (pow_dvd_pow_of_dvd (dvd_mul_left _ _) _)).mul_right _
  choose c iterate_99 e using st
  let a₀ : {a : R // ∀ k, b ^ k ∣ d * a ^ k} := ⟨a, fun j => cn j l _ ((hd j).imp fun w e => (g.pow (k * j)).1 (by
    linear_combination e))⟩
  have s : ∀ N, a = b * ∑ j ∈ Finset.range N, π ^ j * c (iterate_99^[j] a₀) + π ^ N * (iterate_99^[N] a₀).1 := fun N => by
    induction N with
    | zero => simp [a₀]
    | succ N ih => rw [Finset.sum_range_succ, Function.iterate_succ_apply']; linear_combination ih + π ^ N * e (iterate_99^[N] a₀)
  have t : ∀ k j, k ≤ j → π ^ j * c (iterate_99^[j] a₀) ∈ Ideal.span {π} ^ k := fun k j l =>
    Ideal.mul_mem_right _ _ (Ideal.pow_le_pow_right l (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self π) j))
  obtain ⟨z, hz⟩ := cauchySeq_hasSum_of_precomplete (I := .span {π}) fun k => cofinite_eq_atTop ▸ (eventually_ge_atTop k).mono (t k)
  refine ⟨z, sub_eq_zero.1 (hs _ fun N => ?_)⟩
  obtain ⟨w, u⟩ := Ideal.mem_span_singleton.1 (Ideal.span_singleton_pow π N ▸ hz.lift_zero_mem (k := N) le_rfl (s := .range N)
    fun j l => t N j (by simpa using l))
  exact ⟨(iterate_99^[N] a₀).1 - b * w, by linear_combination s N - b * u⟩
theorem span_le_comap_span (η : R →+* S) : Ideal.span {(p : R)} ≤ (Ideal.span {(p : S)}).comap η :=
  (Ideal.span_singleton_le_iff_mem _).2 (by simp)
theorem quotient_map_injective_and_localization (u : IsUnit (η h)) (sat : ∀ r, (p : S) ∣ η r → (p : R) ∣ r) (den : ∀ s, ∃ (k : ℕ) (r : R), (p : S) ∣ η h ^ k * s - η r) :
    Function.Injective (Ideal.quotientMap _ η (span_le_comap_span (p := p) η)) ∧ @IsLocalization.Away _ _ (Ideal.Quotient.mk _ h) _ _
      (Ideal.quotientMap _ η (span_le_comap_span (p := p) η)).toAlgebra := by
  have i := Ideal.quotientMap_injective' (H := span_le_comap_span (p := p) η) fun r t =>
    Ideal.mem_span_singleton.2 (sat r (Ideal.mem_span_singleton.1 t))
  let _ := (Ideal.quotientMap _ η (span_le_comap_span (p := p) η)).toAlgebra
  refine ⟨i, .mk _ (u.map (Ideal.Quotient.mk _)) (fun s => ?_) fun a b e => ⟨0, by rw [i e]⟩⟩
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective s
  obtain ⟨k, r, e⟩ := den s
  exact ⟨k, Ideal.Quotient.mk _ r, (mul_comm _ _).trans (Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 e))⟩

theorem divisibility_data.inj (T : divisibility_data p A) : Function.Injective (rescale (p : A)) := fun f g e => PowerSeries.ext fun j =>
  ((T.list_to_fin_function _ T.p0).pow j).1 (by simpa only [coeff_rescale] using congrArg (coeff j) e)
theorem divisibility_data.rescale_surjective_on_subring (T : divisibility_data p A) {x : R →+* A⟦X⟧} (t : ∀ f, x f ∈ lifting_data_pade_approximation_main p) : ∃ τ : R →+* A⟦X⟧, ∀ f, rescale (p : A) (τ f) = x f := by
  choose τ e using t
  exact ⟨⟨⟨⟨τ, T.inj (by simp [e])⟩, fun _ _ => T.inj (by simp [e])⟩, T.inj (by simp [e]), fun _ _ => T.inj (by simp [e])⟩, e⟩
variable (T : divisibility_data p R) (T' : divisibility_data p S) (c : differential_matrix_data R n m) (c' : differential_matrix_data S n m) {t : Fin m → R} (e : frame_structure_pade_approximation_main p t) (e' : frame_structure_pade_approximation_main p (η ∘ t))
  (dt : ∀ i j, c.d i (t j) = if i = j then 1 else 0) (hd : ∀ i f, c'.d i (η f) = η (c.d i f)) (hB : ∀ i, c'.B i = (c.B i).map η)
include dt hd hB in
theorem lift_zmod_equidistribution_approximation (F : polynomial_function_family A) (x : S →+* A) (u : Fin m → A) :
    c.transfer_relation_c F (x.comp η) u = (c'.transfer_relation_c F x u).comp η ∧ c.Y F (x.comp η) u = c'.Y F x u := by
  have x_calc_value : ∀ i j, c'.d i (η (t j)) = if i = j then 1 else 0 := fun i j => by simp [hd, dt, apply_ite η]
  simpa using c'.lift_compat_map_eq c η (fun k => η (t k)) (by simp [x_calc_value, hd]) (Γ := 1) (fun i => by
    rw [show (1 : Matrix n n S).map (c'.d i) = 0 by ext a b; by_cases l : a = b <;> simp [l]]; simp [x_calc_value, hB])
    (c'.dual_basis_action F x u x_calc_value)
include T T' e e' dt hd hB in
theorem restricted_submatrix_determinant {ψ : R →+* R} (l : ∀ f, (p : R) ∣ ψ f - f ^ p) (k : ∀ i f, c.d i (ψ f) = ∑ k, c.d i (ψ (t k)) * ψ (c.d k f))
    {G : Matrix n n S} (fl : ∀ i, G.map (c'.d i) + G * c'.B i = (∑ k, c'.d i (η (ψ (t k))) • (c.B k).map (η.comp ψ)) * G)
    (gamma_existence_2 : ∀ E, 0 < E → ∀ k, c.abs_val_le_pow p k (8 * E + k / E)) (N : Fin m → ℕ) : ∃ (τ : R →+* R⟦X⟧) (τ' : S →+* S⟦X⟧),
      (∀ f, τ' (η f) = (τ f).map η) ∧ (∀ f, coeff 0 (τ' f) = f) ∧ (∀ i, τ (t i) = C (t i) + X ^ (N i + 1)) ∧ ∀ E, 0 < E → ∀ j r s,
        ∃ w : n → n → R, p ^ (32 * E + j / E) * coeff j (τ' (G r s)) = ∑ a, ∑ b, η (w a b) * G a b := by
  have project_onto_lie_g : T.closure_transfer_across_spans.π ∈ lifting_data_pade_approximation_main p := ⟨X, rescale_X _⟩
  obtain ⟨u, hu⟩ : ∃ u : Fin m → R⟦X⟧, ∀ i, u i = T.closure_transfer_across_spans.π ^ N i := ⟨_, fun _ => rfl⟩
  have u1 : ∀ i, u i ∈ lifting_data_pade_approximation_main p := fun i => hu i ▸ pow_mem project_onto_lie_g _
  have multiplicative_theta_operator_algebra : ∀ f : R⟦X⟧, rescale (p : S) (f.map η) = (rescale (p : R) f).map η := fun f => by ext; simp [coeff_rescale]
  have a1 := T.comp_coeff_in_ideal c e dt (.id R) u1
  obtain ⟨τ, bound_iterated⟩ := T.rescale_surjective_on_subring a1
  obtain ⟨τ', k_leq_R_bound⟩ := T'.rescale_surjective_on_subring (T'.comp_coeff_in_ideal c' e' (fun i j => by simp [hd, dt, apply_ite η]) (.id S)
    (u := PowerSeries.map η ∘ u) fun i => (u1 i).elim fun z s => ⟨_, (multiplicative_theta_operator_algebra z).trans (congrArg _ s)⟩)
  have mp := fun x u => c.ideal_relation_map (x := x) (u := u) _ (T.definable_x T' η)
  have cc : ∀ x : R →+* R, (PowerSeries.map η).comp ((C.comp (.id R)).comp x) = (C.comp (.id S)).comp (η.comp x) :=
    fun x => RingHom.ext fun f => map_C _ _
  obtain ⟨r1, r2⟩ := lift_zmod_equidistribution_approximation c c' dt hd hB T'.closure_transfer_across_spans (C.comp (.id S)) (PowerSeries.map η ∘ u)
  obtain ⟨m1, double_poly_map⟩ := mp (C.comp (.id R)) u
  rw [show (PowerSeries.map η).comp (C.comp (.id R)) = (C.comp (.id S)).comp η from cc (.id R)] at m1 double_poly_map
  replace r1 := DFunLike.congr_fun (m1.trans r1)
  refine ⟨τ, τ', fun f => T'.inj (by rw [k_leq_R_bound, multiplicative_theta_operator_algebra, bound_iterated]; exact (r1 f).symm), fun f => ?_, fun i => T.inj (by
    rw [bound_iterated, c.dual_basis_action _ _ _ dt, hu, ← _root_.pow_succ', map_add, map_pow, rescale_C_eq_C, rescale_X]; rfl), fun E mu_prime_at_base j r s => ?_⟩
  · obtain ⟨z, hz⟩ := (c'.pi_divides_Y_and T'.closure_transfer_across_spans (C.comp (.id S)) (PowerSeries.map η ∘ u)).1 f
    rw [← k_leq_R_bound] at hz
    simpa [coeff_rescale, divisibility_data.closure_transfer_across_spans, sub_eq_zero, -coeff_zero_eq_constantCoeff, coeff_zero_mul_X, mul_right_comm]
      using congrArg (coeff 0) hz
  obtain ⟨v, boolean_component_weight⟩ := T.main_conclusion_under_induction c e dt (.id R) u1 l
  have y := (c'.lift_compat_map_eq c (η.comp ψ) (fun k => η (ψ (t k))) (fun i f => by simp [hd, k i f]) fl (F := T'.closure_transfer_across_spans) (x := C.comp (.id S))
    (u := PowerSeries.map η ∘ u) (v := PowerSeries.map η ∘ v) fun k => (r1 _).symm.trans (by
      rw [RingHom.comp_apply, (boolean_component_weight k).1]; simp [divisibility_data.closure_transfer_across_spans])).2
  have i := mul_eq_one_comm.1 ((c.cocycle_property (F := T.closure_transfer_across_spans) (x := C.comp (.id R)) (u := u) dt (-u)).2.symm.trans (by
    rw [add_neg_cancel, differential_matrix_data.transition_matrix_zero_u]))
  rw [← cc, ← (mp _ v).2, ← r2, ← double_poly_map] at y
  replace y := congrArg (fun M => coeff j ((M * (c.Y T.closure_transfer_across_spans (c.transfer_relation_c T.closure_transfer_across_spans (C.comp (.id R)) u) (-u)).map (PowerSeries.map η)) r s)) y
  have q : ∀ l ≤ j, c.abs_val_le_pow p l (16 * E + j / (2 * E) + (0 * l - j)) := fun l s => (gamma_existence_2 (2 * E) (by omega) l).mono (by
    have := Nat.div_le_div_right (c := 2 * E) s
    omega)
  choose w hw using fun a b => T.dvd_map (((T.matrix_Y_divisibility c (x := (C.comp (.id R)).comp ψ) (fun _ => C_mem_p_divisible_subring _)
    (fun k => ⟨(boolean_component_weight k).2.1, by simp⟩) q r a).mul (T.matrix_Y_divisibility c (u := -u) a1 (fun k => ⟨mul_mem project_onto_lie_g (neg_mem (u1 k)), by simp⟩) q b s))
      j le_rfl) (show _ + j ≤ 32 * E + j / E + j by rw [mul_comm 2 E, ← Nat.div_div_eq_div_mul]; omega)
  simp only [mul_assoc (G.map _), ← Matrix.map_mul, i, Matrix.map_one _ (map_zero _) (map_one _), mul_one] at y
  refine ⟨w, ((T'.list_to_fin_function _ T'.p0).pow j).1 ?_⟩
  beta_reduce
  rw [map_apply] at y
  rw [mul_left_comm, ← coeff_rescale, k_leq_R_bound, ← y, Finset.sum_comm]
  simp only [mul_apply, map_apply, Finset.sum_mul, map_sum, Finset.mul_sum, RingHom.comp_apply, RingHom.id_apply,
    mul_right_comm _ (C _), coeff_mul_C, ← map_mul, coeff_map, ← mul_assoc, ← map_natCast η, ← map_pow, hw]
theorem nz [Fact p.Prime] [IsDomain A] [CharP A⟦X⟧ p] (y : Fin m → A) {Q : MvPolynomial (Fin m) ℤ}
    (q : Q.map (Int.castRingHom (ZMod p)) ≠ 0) : ∃ N : Fin m → ℕ, MvPolynomial.aeval (fun i => C (y i) + X ^ (N i + 1)) Q ≠ 0 := by
  by_contra! c
  refine q (MvPolynomial.map_injective _ (ZMod.castHom_injective A⟦X⟧) (MvPolynomial.funext_set
    (fun i => Set.range fun N : ℕ => C (y i) + X ^ (N + 1)) (fun i => Set.infinite_range_of_injective fun N M s => ?_)
    fun x s => ?_))
  · simpa [coeff_X_pow] using congrArg (coeff (N + 1)) (add_left_cancel s)
  · choose N hN using fun i => s i trivial
    rw [MvPolynomial.map_map, map_zero, map_zero, ← c N, MvPolynomial.eval_map, MvPolynomial.aeval_def, funext hN]
    congr 1; exact Subsingleton.elim _ _
theorem approximation_by_tau [Fact p.Prime] [IsDomain A] [CharP A p] (H1 : ∀ x : FractionRing A, (∀ (P : Ideal A) [P.IsPrime],
      IsDiscreteValuationRing (Localization.AtPrime P) → ∃ t ∉ P, t • x ∈ (1 : Submodule A (FractionRing A))) →
      x ∈ (1 : Submodule A (FractionRing A))) (ρ : R →+* A) (κ : S →+* FractionRing A) (k : ∀ r, κ (η r) = algebraMap _ _ (ρ r))
    {g : S} {a b : R} (ad_orthogonality : (p : S) ∣ η b * g - η a) {Q : MvPolynomial (Fin m) ℤ} (q : Q.map (Int.castRingHom (ZMod p)) ≠ 0)
    (trace_of_triple_product : MvPolynomial.aeval t Q ∈ Ideal.span {b, (p : R)}) (h0 : ρ h ≠ 0) (H : ∀ N : Fin m → ℕ, ∃ (τ : R →+* R⟦X⟧) (τ' : S →+* S⟦X⟧),
      (∀ f, τ' (η f) = (τ f).map η) ∧ coeff 0 (τ' g) = g ∧ (∀ i, τ (t i) = C (t i) + X ^ (N i + 1)) ∧ ∀ E, 0 < E → ∃ c, ∀ j,
        ∃ r, (p : S) ∣ η h ^ (c + j / E) * coeff j (τ' g) - η r) : κ g ∈ (algebraMap A (FractionRing A)).range := by
  refine Submodule.mem_one.1 (H1 _ fun P _ _ => ?_)
  have z : ∀ {B : Type} [CommRing B] (f : S →+* B) {s s' : S}, (p : B) = 0 → (p : S) ∣ s - s' → f s = f s' := fun f _ _ o ⟨w, e⟩ => by
    rw [← sub_eq_zero, ← map_sub, e, map_mul, map_natCast, o, zero_mul]
  have : CharP (A ⧸ P)⟦X⟧ p := CharP.of_ringHom_of_ne_zero (C.comp (Ideal.Quotient.mk P)) p (Fact.out (p := p.Prime)).ne_zero
  obtain ⟨N, c0_prime_bound⟩ := nz (fun i => Ideal.Quotient.mk P (ρ (t i))) q
  obtain ⟨τ, τ', t1, t2, sum_bounded_by_next_growth, opaque_implication_3⟩ := H N
  obtain ⟨r, hr⟩ : ∃ r, ρ (coeff r (τ b)) ∉ P := by
    by_contra! c
    obtain ⟨u, v, s⟩ := Ideal.mem_span_pair.1 trace_of_triple_product
    have := congrArg ((PowerSeries.map ((Ideal.Quotient.mk P).comp ρ)).comp τ) s
    rw [map_add, map_mul, map_mul, map_natCast, CharP.cast_eq_zero, RingHom.comp_apply _ _ b, 
      show (τ b).map ((Ideal.Quotient.mk P).comp ρ) = 0 from
      PowerSeries.ext fun j => Ideal.Quotient.eq_zero_iff_mem.2 (c j), MvPolynomial.map_aeval] at this
    refine c0_prime_bound (Eq.trans ?_ (this.symm.trans (by simp)))
    exact MvPolynomial.eval₂Hom_congr (Subsingleton.elim _ _) (funext fun i => by simp [sum_bounded_by_next_growth]) rfl
  have i := IsLocalization.injective (Localization.AtPrime P) P.primeCompl_le_nonZeroDivisors
  have := charP_of_injective_algebraMap i p
  have o : (p : FractionRing A) = 0 := by rw [← map_natCast (algebraMap A _), CharP.cast_eq_zero, map_zero]
  have k' := fun r => (IsScalarTower.algebraMap_apply A (Localization.AtPrime P) (FractionRing A) (ρ r)).symm.trans (k r).symm
  have mm : ∀ f, ((τ f).map ((algebraMap A (Localization.AtPrime P)).comp ρ)).map (algebraMap _ _) = (τ' (η f)).map κ :=
    fun f => PowerSeries.ext fun j => by rw [t1]; exact k' _
  obtain ⟨y, hy⟩ := exists_valuation (p := p) (F := (τ b).map ((algebraMap A (Localization.AtPrime P)).comp ρ)) (G := (τ' g).map κ) (r := r)
    (E := (τ a).map ((algebraMap A (Localization.AtPrime P)).comp ρ))
    (IsLocalization.map_units _ (⟨_, hr⟩ : P.primeCompl)) (by
      rw [mm, mm, ← map_mul, ← map_mul]
      exact z ((PowerSeries.map κ).comp τ') (by rw [← map_natCast C, o, map_zero]) ad_orthogonality)
    ((map_ne_zero_iff _ i).2 h0) fun E mu_prime_at_base => (opaque_implication_3 E mu_prime_at_base).imp fun c s j => (s j).elim fun r d =>
      ⟨_, (k' r).trans ((z κ o d).symm.trans (by rw [map_mul, map_pow, k', coeff_map]))⟩
  obtain ⟨⟨u, s⟩, e⟩ := IsLocalization.surj P.primeCompl y
  refine ⟨s, s.2, Submodule.mem_one.2 ⟨u, ?_⟩⟩
  rw [← t2, ← coeff_map, ← hy, Algebra.smul_def, IsScalarTower.algebraMap_apply A (Localization.AtPrime P), ← e, map_mul,
    mul_comm, ← IsScalarTower.algebraMap_apply]

end almost_complex_lattice_automorphic.weight_decomposition_data
