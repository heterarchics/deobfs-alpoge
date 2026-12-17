import Mathlib
import Proofs.fin_prefix_degree_bounds

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.style.haveILetI false

namespace elliptic_torsion_conjecture.E.cardinality_bounds_and_index_symmetry

open MvPolynomial

theorem alg_hom_extension_integral_univariate_substitution_integral_lifting {R S M : Type*} [CommRing R] [CommRing S] [IsDomain S] [Algebra R S]
    [Algebra.IsIntegral R S] [Field M] [IsAlgClosed M]
    (hinj : Function.Injective (algebraMap R S)) (φ : R →+* M) :
    ∃ ev : S →+* M, ∀ r, ev (algebraMap R S r) = φ r := by
  classical
  set p := RingHom.ker φ with hp
  haveI : p.IsPrime := RingHom.ker_isPrime φ
  obtain ⟨Q, -, hQ, hQp⟩ := Ideal.exists_ideal_over_prime_of_isIntegral p (⊥ : Ideal S) (by
    intro r hr
    rw [Ideal.mem_comap, Ideal.mem_bot, ← map_zero (algebraMap R S)] at hr
    rw [hinj hr]; exact p.zero_mem)
  haveI := hQ
  haveI : Q.LiesOver p := ⟨hQp.symm⟩
  letI : Algebra (R ⧸ p) M := (RingHom.kerLift φ).toAlgebra
  haveI : FaithfulSMul (R ⧸ p) M :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (RingHom.kerLift_injective φ)
  haveI : Module.IsTorsionFree (R ⧸ p) M := FaithfulSMul.to_isTorsionFree _ _
  haveI : Module.IsTorsionFree (R ⧸ p) (S ⧸ Q) := FaithfulSMul.to_isTorsionFree _ _
  haveI : Algebra.IsAlgebraic (R ⧸ p) (S ⧸ Q) := Algebra.IsIntegral.isAlgebraic
  let f : (S ⧸ Q) →ₐ[R ⧸ p] M := IsAlgClosed.lift
  refine ⟨f.toRingHom.comp (Ideal.Quotient.mk Q), fun r => ?_⟩
  have h1 : Ideal.Quotient.mk Q (algebraMap R S r) =
      algebraMap (R ⧸ p) (S ⧸ Q) (Ideal.Quotient.mk p r) :=
    rfl
  rw [RingHom.comp_apply, h1]
  change f (algebraMap (R ⧸ p) (S ⧸ Q) _) = _
  rw [AlgHom.commutes]
  exact RingHom.kerLift_mk φ r

theorem root_lifting_integral_closure_tower_bounds_and_valuations {R Ω M : Type*} [CommRing R] [Field Ω] [IsAlgClosed Ω] [Algebra R Ω]
    [Field M] (ev : integralClosure R Ω →+* M) (q : Polynomial (integralClosure R Ω))
    (hq : IsUnit q.leadingCoeff) (t : M) (ht : (q.map ev).eval t = 0) :
    ∃ r, q.eval r = 0 ∧ ev r = t := by
  classical
  set q_mapped_value := q.map (algebraMap (integralClosure R Ω) Ω) with h_mem_omega
  have h_splits_3 : q_mapped_value.Splits := IsAlgClosed.splits q_mapped_value
  obtain ⟨u, hu⟩ := hq
  have h_nat_degree_bound_3 : (Polynomial.C (↑u⁻¹ : integralClosure R Ω) * q).Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, ← hu]
    exact u.inv_mul
  have hmem : ∀ r ∈ q_mapped_value.roots, r ∈ integralClosure R Ω := by
    intro r hr
    have hr0 : Polynomial.eval₂ (algebraMap (integralClosure R Ω) Ω) r (Polynomial.C (↑u⁻¹ : integralClosure R Ω) * q) = 0 := by
      rw [Polynomial.eval₂_mul, Polynomial.eval₂_C]
      have : Polynomial.eval₂ (algebraMap (integralClosure R Ω) Ω) r q = 0 := by
        rw [← Polynomial.eval_map]; exact (Polynomial.mem_roots'.1 hr).2
      rw [this, mul_zero]
    have hint : IsIntegral (integralClosure R Ω) r := ⟨_, h_nat_degree_bound_3, hr0⟩
    exact (mem_integralClosure_iff R Ω).2 (isIntegral_trans (R := R) r hint)
  let real_span_lie : Multiset (integralClosure R Ω) := q_mapped_value.roots.attach.map fun r => ⟨r.1, hmem r.1 r.2⟩
  have hrs : real_span_lie.map (algebraMap (integralClosure R Ω) Ω) = q_mapped_value.roots := by
    simp only [real_span_lie, Multiset.map_map]
    conv_rhs => rw [← Multiset.attach_map_val q_mapped_value.roots]
    rfl
  have hfac : q = Polynomial.C q.leadingCoeff * (real_span_lie.map fun s => Polynomial.X - Polynomial.C s).prod := by
    apply Polynomial.map_injective (algebraMap (integralClosure R Ω) Ω) Subtype.val_injective
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_multiset_prod, Multiset.map_map]
    have hlc : algebraMap (integralClosure R Ω) Ω q.leadingCoeff = q_mapped_value.leadingCoeff := by
      rw [h_mem_omega, Polynomial.leadingCoeff_map_of_injective Subtype.val_injective]
    rw [hlc]
    conv_lhs => rw [← h_mem_omega, h_splits_3.eq_prod_roots]
    congr 2
    rw [← hrs, Multiset.map_map]
    congr 1
    funext s
    simp
  have aeval_homogeneous_scaling_independence_valuation : (q.map ev).eval t = ev q.leadingCoeff * (real_span_lie.map fun s => t - ev s).prod := by
    conv_lhs => rw [hfac]
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_multiset_prod, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_multiset_prod, Multiset.map_map, Multiset.map_map]
    congr 2
    exact Multiset.map_congr rfl (fun s _ => by simp)
  rw [aeval_homogeneous_scaling_independence_valuation] at ht
  have kernel_nonzero : ev q.leadingCoeff ≠ 0 := by
    rw [← hu]; exact (u.isUnit.map ev).ne_zero
  have H_product_rule : (real_span_lie.map fun s => t - ev s).prod = 0 := (mul_eq_zero.1 ht).resolve_left kernel_nonzero
  obtain ⟨y, hy, hy0⟩ := Multiset.mem_map.1 (Multiset.prod_eq_zero_iff.1 H_product_rule)
  refine ⟨y, ?_, (sub_eq_zero.1 hy0).symm⟩
  have hyr : algebraMap (integralClosure R Ω) Ω y ∈ q_mapped_value.roots := by
    rw [← hrs]; exact Multiset.mem_map_of_mem _ hy
  have h2 := (Polynomial.mem_roots'.1 hyr).2
  rw [h_mem_omega, Polynomial.IsRoot, Polynomial.eval_map, Polynomial.eval₂_hom] at h2
  exact Subtype.val_injective (by simpa using h2)

section is_orthonormal_triangular
variable {n : ℕ} {A : Type*} [CommRing A]

noncomputable def teichm_ller_lift (j : Fin n) (g : Fin n → A) (m : MvPolynomial (Fin n) ℤ) : Polynomial A :=
  aeval (fun i => if i = j then Polynomial.X else Polynomial.C (g i)) m

theorem univariate_substitution_map_compat {B : Type*} [CommRing B] (j : Fin n) (g : Fin n → A)
    (m : MvPolynomial (Fin n) ℤ) (ψ : A →+* B) (t : B) :
    ((teichm_ller_lift j g m).map ψ).eval t = aeval (fun i => if i = j then t else ψ (g i)) m := by
  rw [Polynomial.eval_map, ← Polynomial.coe_eval₂RingHom]
  have key := DFunLike.congr_fun (MvPolynomial.comp_aeval
    (f := fun i => if i = j then Polynomial.X else Polynomial.C (g i))
    (Polynomial.eval₂RingHom ψ t).toIntAlgHom) m
  rw [AlgHom.comp_apply] at key
  change (Polynomial.eval₂RingHom ψ t).toIntAlgHom (teichm_ller_lift j g m) = _
  unfold teichm_ller_lift
  refine key.trans (congrArg (fun f => (aeval f) m) (funext fun i => ?_))
  split_ifs <;> simp

theorem univariate_substitution_eval (j : Fin n) (g : Fin n → A) (m : MvPolynomial (Fin n) ℤ) (t : A) :
    (teichm_ller_lift j g m).eval t = aeval (Function.update g j t) m := by
  have h := univariate_substitution_map_compat j g m (RingHom.id A) t
  rw [Polynomial.map_id] at h
  rw [h]
  refine congrArg (fun f => (aeval f) m) (funext fun i => ?_)
  by_cases hi : i = j <;> simp [hi]

theorem monomial_univariate_factorization (j : Fin n) (g : Fin n → A) (d : Fin n →₀ ℕ) :
    ∃ a : A, aeval (fun i => if i = j then Polynomial.X else Polynomial.C (g i))
      (monomial d (1 : ℤ)) = Polynomial.C a * Polynomial.X ^ (d j) := by
  refine Finsupp.induction d ⟨1, by simp⟩ ?_
  intro i k d _ _ ih
  obtain ⟨a, ha⟩ := ih
  rw [← one_mul (1 : ℤ), ← monomial_mul, map_mul, ha, aeval_monomial]
  by_cases hij : i = j
  · subst hij
    refine ⟨a, ?_⟩
    simp [pow_add]
    ring
  · refine ⟨g i ^ k * a, ?_⟩
    simp [hij, Finsupp.single_eq_of_ne, Ne.symm hij]
    ring

theorem finsupp_single_forced (j : Fin n) (D : ℕ) (d : Fin n →₀ ℕ) (hj : D ≤ d j)
    (hs : (d.sum fun _ e => e) ≤ D) : d = Finsupp.single j D := by
  classical
  have hsum : (d.sum fun _ e => e) = ∑ i, d i := by
    rw [← Finsupp.degree_eq_sum]; rfl
  rw [hsum, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at hs
  have h0 : ∑ i ∈ Finset.univ.erase j, d i = 0 := by omega
  rw [Finset.sum_eq_zero_iff] at h0
  ext i
  by_cases hi : i = j
  · subst hi; simp; omega
  · simp only [Finsupp.single_apply, Ne.symm hi, if_false]
    exact h0 i (Finset.mem_erase.2 ⟨hi, Finset.mem_univ i⟩)

theorem support_degree_bound_univariate_substitution_integral_lifting (j : Fin n) (m : MvPolynomial (Fin n) ℤ) (d : Fin n →₀ ℕ)
    (hd : d ∈ m.support) : d j ≤ m.totalDegree := by
  classical
  refine le_trans ?_ (le_totalDegree hd)
  have hsum : (d.sum fun _ e => e) = ∑ i, d i := by
    rw [← Finsupp.degree_eq_sum]; rfl
  rw [hsum]
  exact Finset.single_le_sum (fun i _ => Nat.zero_le _) (Finset.mem_univ j)

theorem witt_polynomial_coeff (j : Fin n) (g : Fin n → A) (m : MvPolynomial (Fin n) ℤ) :
    (teichm_ller_lift j g m).coeff m.totalDegree =
      ((m.coeff (Finsupp.single j m.totalDegree) : ℤ) : A) ∧
    ∀ k, m.totalDegree < k → (teichm_ller_lift j g m).coeff k = 0 := by
  classical
  choose a ha using monomial_univariate_factorization j g (A := A)
  have hsum : teichm_ller_lift j g m = ∑ d ∈ m.support,
      (m.coeff d) • (Polynomial.C (a d) * Polynomial.X ^ (d j)) := by
    unfold teichm_ller_lift
    conv_lhs => rw [m.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← ha d, ← map_zsmul, smul_monomial, smul_eq_mul, mul_one]
  have house_one_le_one_house_function_and_theta_polynomials : a (Finsupp.single j m.totalDegree) = 1 := by
    have h := ha (Finsupp.single j m.totalDegree)
    rw [aeval_monomial, Finsupp.prod_single_index (by simp)] at h
    simp only [if_true, map_one, one_mul, Finsupp.single_eq_same] at h
    have h2 := congrArg (fun p => Polynomial.coeff p m.totalDegree) h
    simpa using h2.symm
  constructor
  · rw [hsum, Polynomial.finsetSum_coeff]
    rw [Finset.sum_eq_single (Finsupp.single j m.totalDegree)]
    · rw [Polynomial.coeff_smul, Polynomial.coeff_C_mul_X_pow, Finsupp.single_eq_same, if_pos rfl,
        house_one_le_one_house_function_and_theta_polynomials, zsmul_eq_mul, mul_one]
    · intro d hd kernel_nonzero
      rw [Polynomial.coeff_smul, Polynomial.coeff_C_mul_X_pow]
      split_ifs with h
      · exact absurd (finsupp_single_forced j _ d h.le (le_totalDegree hd)) kernel_nonzero
      · exact smul_zero _
    · intro h
      simp [MvPolynomial.notMem_support_iff.1 h]
  · intro k hk
    rw [hsum, Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun d hd => ?_
    rw [Polynomial.coeff_smul, Polynomial.coeff_C_mul_X_pow, if_neg, smul_zero]
    have := support_degree_bound_univariate_substitution_integral_lifting j m d hd
    omega

end is_orthonormal_triangular

section Integral

theorem aeval_vars_agree {B : Type*} [CommRing B] (f g : Fin 10 → B) (p : MvPolynomial (Fin 10) ℤ)
    (h : ∀ i ∈ p.vars, f i = g i) : aeval f p = aeval g p := by
  rw [aeval_eq_eval₂Hom, aeval_eq_eval₂Hom]
  exact eval₂Hom_congr' rfl (fun i hi _ => h i hi) rfl

theorem ring_hom_commutes_with_aeval_gaussian_theta_transformations {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) (g : Fin 10 → A)
    (p : MvPolynomial (Fin 10) ℤ) : φ (aeval g p) = aeval (fun i => φ (g i)) p := by
  have key := DFunLike.congr_fun (MvPolynomial.comp_aeval (f := g) φ.toIntAlgHom) p
  rw [AlgHom.comp_apply] at key
  exact key

theorem variable_index_strict_ordering {j i : Fin 10} {p : MvPolynomial (Fin 10) ℤ} (ratio_le_sum_cross : p.vars ⊆ elliptic_torsion_conjecture.E.fin_le_prefix j)
    (hi : i ∈ p.vars) (kernel_nonzero : i ≠ j) : i.val < j.val := by
  have h := ratio_le_sum_cross hi
  simp only [elliptic_torsion_conjecture.E.fin_le_prefix, Finset.mem_filter, Finset.mem_univ, true_and] at h
  exact lt_of_le_of_ne (Fin.le_iff_val_le_val.1 h) (fun e => kernel_nonzero (Fin.ext e))

theorem int_cast_isUnit_in_alg_ext {Q A : Type*} [CommRing Q] [Algebra ℚ Q] [CommRing A] [Algebra Q A]
    (c : ℤ) (hc : c ≠ 0) : IsUnit ((c : A)) := by
  have h : ((c : ℚ) : ℚ) ≠ 0 := Int.cast_ne_zero.2 hc
  have e : (c : A) = algebraMap Q A (algebraMap ℚ Q (c : ℚ)) := by
    rw [map_intCast, map_intCast]
  rw [e]
  exact ((isUnit_iff_ne_zero.2 h).map _).map _

theorem vars_bounded_by_index {j i : Fin 10} {p : MvPolynomial (Fin 10) ℤ} (ratio_le_sum_cross : p.vars ⊆ elliptic_torsion_conjecture.E.fin_le_prefix j)
    (hi : i ∈ p.vars) : i.val ≤ j.val := by
  have h := ratio_le_sum_cross hi
  simp only [elliptic_torsion_conjecture.E.fin_le_prefix, Finset.mem_filter, Finset.mem_univ, true_and] at h
  exact Fin.le_iff_val_le_val.1 h

theorem eval_preserves_degree_and_leading_coeff {A : Type*} [CommRing A] [Nontrivial A] (j : Fin 10) (g : Fin 10 → A)
    (m : MvPolynomial (Fin 10) ℤ) (hunit : ∀ c : ℤ, c ≠ 0 → IsUnit (c : A)) (hL : elliptic_torsion_conjecture.E.is_leading_term_filtered_submodule_leading_term_transcendence j m) :
    (teichm_ller_lift j g m).natDegree = m.totalDegree ∧ IsUnit (teichm_ller_lift j g m).leadingCoeff := by
  obtain ⟨⟨-, hc⟩, -⟩ := hL
  obtain ⟨h_entropy_bound_8, h_coeff_eq_6⟩ := witt_polynomial_coeff j g m
  have hu := hunit _ hc
  have logHeight_nat_bound : (teichm_ller_lift j g m).natDegree = m.totalDegree :=
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
      (Polynomial.natDegree_le_iff_coeff_eq_zero.2 h_coeff_eq_6) (h_entropy_bound_8 ▸ hu.ne_zero)
  refine ⟨logHeight_nat_bound, ?_⟩
  rw [Polynomial.leadingCoeff, logHeight_nat_bound, h_entropy_bound_8]
  exact hu

theorem eval_preserves_degree_with_rational_algebra {A : Type*} [CommRing A] [Nontrivial A] [Algebra ℚ A] (j : Fin 10) (g : Fin 10 → A)
    (m : MvPolynomial (Fin 10) ℤ) (hL : elliptic_torsion_conjecture.E.is_leading_term_filtered_submodule_leading_term_transcendence j m) :
    (teichm_ller_lift j g m).natDegree = m.totalDegree ∧ IsUnit (teichm_ller_lift j g m).leadingCoeff := by
  obtain ⟨⟨-, hc⟩, -⟩ := hL
  obtain ⟨h_entropy_bound_8, h_coeff_eq_6⟩ := witt_polynomial_coeff j g m
  have hu : IsUnit ((m.coeff (Finsupp.single j m.totalDegree) : ℤ) : A) :=
    int_cast_isUnit_in_alg_ext (Q := ℚ) _ hc
  have logHeight_nat_bound : (teichm_ller_lift j g m).natDegree = m.totalDegree :=
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
      (Polynomial.natDegree_le_iff_coeff_eq_zero.2 h_coeff_eq_6) (h_entropy_bound_8 ▸ hu.ne_zero)
  refine ⟨logHeight_nat_bound, ?_⟩
  rw [Polynomial.leadingCoeff, logHeight_nat_bound, h_entropy_bound_8]
  exact hu

theorem integral_from_unit_leading_coeff_root {B A : Type*} [CommRing B] [CommRing A] [Algebra B A] (q : Polynomial B)
    (hq : IsUnit q.leadingCoeff) (x : A) (hx : (q.map (algebraMap B A)).eval x = 0) :
    IsIntegral B x := by
  obtain ⟨u, hu⟩ := hq
  have h_nat_degree_bound_3 : (Polynomial.C (↑u⁻¹ : B) * q).Monic :=
    Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one (by rw [← hu]; exact u.inv_mul)
  exact ⟨_, h_nat_degree_bound_3, by rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, ← Polynomial.eval_map, hx, mul_zero]⟩

theorem elements_are_integral_univariate_substitution_integral_lifting {slash_automatic_continuation_factor : Type*} [Field slash_automatic_continuation_factor] [CharZero slash_automatic_continuation_factor] (z : ℕ) (η : Fin 10 → slash_automatic_continuation_factor)
    (m : Fin 10 → MvPolynomial (Fin 10) ℤ) (hL : ∀ j : Fin 10, z ≤ j.val → elliptic_torsion_conjecture.E.is_leading_term_filtered_submodule_leading_term_transcendence j (m j))
    (h0 : ∀ j : Fin 10, z ≤ j.val → aeval η (m j) = 0) :
    ∀ i, IsIntegral (elliptic_torsion_conjecture.E.adjoin_subalgebra_field_extension_existence_3 z η) (η i) := by
  classical
  suffices H : ∀ k : ℕ, ∀ i : Fin 10, i.val < k → IsIntegral (elliptic_torsion_conjecture.E.adjoin_subalgebra_field_extension_existence_3 z η) (η i) from
    fun i => H _ i (Nat.lt_succ_self _)
  intro k
  induction k with
  | zero => intro i hi; exact absurd hi (Nat.not_lt_zero _)
  | succ k ih =>
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
    · exact ih i h
    by_cases hz : i.val < z
    · have hm : η i ∈ elliptic_torsion_conjecture.E.adjoin_subalgebra_field_extension_existence_3 z η := Algebra.subset_adjoin ⟨i, hz, rfl⟩
      exact isIntegral_algebraMap (x := (⟨η i, hm⟩ : elliptic_torsion_conjecture.E.adjoin_subalgebra_field_extension_existence_3 z η))
    · let A := integralClosure (elliptic_torsion_conjecture.E.adjoin_subalgebra_field_extension_existence_3 z η) slash_automatic_continuation_factor
      let g : Fin 10 → A := fun i' => if h' : i'.val < k then
        ⟨η i', (mem_integralClosure_iff _ slash_automatic_continuation_factor).2 (ih i' h')⟩ else 0
      have h_one_le_pow_10 := hL i (by omega)
      obtain ⟨-, hlc⟩ := eval_preserves_degree_with_rational_algebra i g (m i) h_one_le_pow_10
      have bounded_integral_power_and_root : ((teichm_ller_lift i g (m i)).map (algebraMap A slash_automatic_continuation_factor)).eval (η i) = 0 := by
        rw [univariate_substitution_map_compat, ← h0 i (by omega)]
        apply aeval_vars_agree
        intro i' hi'
        by_cases e : i' = i
        · simp [e]
        · have hlt : i'.val < k := h ▸ variable_index_strict_ordering h_one_le_pow_10.1.1 hi' e
          simp [e, g, hlt]
      exact isIntegral_trans (R := elliptic_torsion_conjecture.E.adjoin_subalgebra_field_extension_existence_3 z η) _ (integral_from_unit_leading_coeff_root _ hlc _ bounded_integral_power_and_root)

end Integral

section Degree

open IntermediateField in
theorem finite_dimensional_bound {slash_automatic_continuation_factor : Type*} [Field slash_automatic_continuation_factor] [CharZero slash_automatic_continuation_factor] (z δ : ℕ) (hδ : 1 ≤ δ)
    (η : Fin 10 → slash_automatic_continuation_factor) (m : Fin 10 → MvPolynomial (Fin 10) ℤ)
    (htop : IntermediateField.adjoin ℚ (Set.range η) = ⊤)
    (hL : ∀ j : Fin 10, z ≤ j.val → elliptic_torsion_conjecture.E.is_leading_term_filtered_submodule_leading_term_transcendence j (m j))
    (hD : ∀ j : Fin 10, z ≤ j.val → (m j).totalDegree ≤ δ)
    (h0 : ∀ j : Fin 10, z ≤ j.val → aeval η (m j) = 0) :
    FiniteDimensional (elliptic_torsion_conjecture.E.adjoin_intermediate_field_field_extension_existence_3 z η) slash_automatic_continuation_factor ∧ Module.finrank (elliptic_torsion_conjecture.E.adjoin_intermediate_field_field_extension_existence_3 z η) slash_automatic_continuation_factor ≤ δ ^ 10 := by
  classical
  let F : ℕ → IntermediateField ℚ slash_automatic_continuation_factor := fun k => adjoin ℚ (η '' {i : Fin 10 | i.val < k})
  have hmono : ∀ a b, a ≤ b → F a ≤ F b := fun a b hab =>
    adjoin.mono ℚ _ _ (Set.image_mono fun i (hi : i.val < a) => (lt_of_lt_of_le hi hab : i.val < b))
  have hz : elliptic_torsion_conjecture.E.adjoin_intermediate_field_field_extension_existence_3 z η = F z := rfl
  have step : ∀ k, z ≤ k → (hk : k < 10) →
      0 < relfinrank (F k) (F (k + 1)) ∧ relfinrank (F k) (F (k + 1)) ≤ δ := by
    intro k null_space_span_bound_bounded_integral_element hk
    let j : Fin 10 := ⟨k, hk⟩
    have hle : F k ≤ adjoin ℚ (η '' {i : Fin 10 | i.val < k + 1}) := hmono k (k + 1) (Nat.le_succ k)
    have group_morphism_eq_of_hom_eq : extendScalars hle = adjoin (F k) {η j} := by
      rw [extendScalars_adjoin]
      refine le_antisymm ?_ (adjoin.mono _ _ _ (Set.singleton_subset_iff.2 ⟨j, Nat.lt_succ_self k, rfl⟩))
      rw [adjoin_le_iff]
      rintro _ ⟨i, hi, rfl⟩
      by_cases e : i = j
      · rw [e]; exact subset_adjoin _ _ (Set.mem_singleton _)
      · have hik : i.val < k := by
          have : i.val ≠ k := fun h => e (Fin.ext h)
          simp only [Set.mem_ofPred_eq] at hi
          omega
        have hm : η i ∈ F k := subset_adjoin ℚ _ ⟨i, hik, rfl⟩
        exact (adjoin (F k) {η j}).algebraMap_mem (⟨η i, hm⟩ : F k)
    let g : Fin 10 → F k := fun i => if h : i.val < k then ⟨η i, subset_adjoin ℚ _ ⟨i, h, rfl⟩⟩ else 0
    have h_null_space_bound := hL j null_space_span_bound_bounded_integral_element
    obtain ⟨logHeight_nat_bound, hlc⟩ := eval_preserves_degree_with_rational_algebra j g (m j) h_null_space_bound
    have bounded_integral_power_and_root : ((teichm_ller_lift j g (m j)).map (algebraMap (F k) slash_automatic_continuation_factor)).eval (η j) = 0 := by
      rw [univariate_substitution_map_compat, ← h0 j null_space_span_bound_bounded_integral_element]
      apply aeval_vars_agree
      intro i' hi' 
      by_cases e : i' = j
      · simp [e]
      · have hlt : i'.val < k := variable_index_strict_ordering h_null_space_bound.1.1 hi' e
        simp [e, g, hlt]
    have hint : IsIntegral (F k) (η j) := integral_from_unit_leading_coeff_root _ hlc _ bounded_integral_power_and_root
    have hpne : teichm_ller_lift j g (m j) ≠ 0 := fun h => by
      rw [h, Polynomial.leadingCoeff_zero] at hlc; exact not_isUnit_zero hlc
    have hfr : relfinrank (F k) (F (k + 1)) = (minpoly (F k) (η j)).natDegree := by
      rw [relfinrank_eq_finrank_of_le hle, group_morphism_eq_of_hom_eq, adjoin.finrank hint]
    rw [hfr]
    refine ⟨minpoly.natDegree_pos hint, ?_⟩
    have total_coeff_degree := minpoly.degree_le_of_ne_zero (F k) (η j) hpne (by
      rw [Polynomial.aeval_def, ← Polynomial.eval_map]; exact bounded_integral_power_and_root)
    have := Polynomial.natDegree_le_natDegree total_coeff_degree
    rw [logHeight_nat_bound] at this
    exact this.trans (hD j null_space_span_bound_bounded_integral_element)
  have hind : ∀ k, z ≤ k → k ≤ 10 →
      0 < relfinrank (F z) (F k) ∧ relfinrank (F z) (F k) ≤ δ ^ (k - z) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => intro _; rw [relfinrank_self]; simp
    | succ k null_space_span_bound_bounded_integral_element ih =>
      intro h_intro_65
      obtain ⟨h1, h2⟩ := ih (by omega)
      obtain ⟨h3, h4⟩ := step k null_space_span_bound_bounded_integral_element (by omega)
      rw [← relfinrank_mul_relfinrank (hmono z k null_space_span_bound_bounded_integral_element) (hmono k (k + 1) (Nat.le_succ k))]
      refine ⟨Nat.mul_pos h1 h3, ?_⟩
      rw [show k + 1 - z = (k - z) + 1 by omega, pow_succ]
      exact Nat.mul_le_mul h2 h4
  by_cases h_z_le_10 : z ≤ 10
  · obtain ⟨h1, h2⟩ := hind 10 h_z_le_10 le_rfl
    have f_ten_is_top : F 10 = ⊤ := by
      rw [← htop]
      show adjoin ℚ _ = adjoin ℚ _
      congr 1
      ext x
      simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_range]
      exact ⟨fun ⟨i, _, h⟩ => ⟨i, h⟩, fun ⟨i, h⟩ => ⟨i, i.isLt, h⟩⟩
    rw [f_ten_is_top, relfinrank_top_right, ← hz] at h1 h2
    exact ⟨Module.finite_of_finrank_pos h1, h2.trans (Nat.pow_le_pow_right hδ (by omega))⟩
  · have log_height_upper_bound_height_bounds_and_monotonicity : elliptic_torsion_conjecture.E.adjoin_intermediate_field_field_extension_existence_3 z η = ⊤ := by
      rw [← htop]
      show adjoin ℚ _ = adjoin ℚ _
      congr 1
      ext x
      simp only [Set.mem_image, elliptic_torsion_conjecture.E.fin_lt_set_10, Set.mem_ofPred_eq, Set.mem_range]
      exact ⟨fun ⟨i, _, h⟩ => ⟨i, h⟩, fun ⟨i, h⟩ => ⟨i, by omega, h⟩⟩
    rw [log_height_upper_bound_height_bounds_and_monotonicity]
    have h1 : Module.finrank (⊤ : IntermediateField ℚ slash_automatic_continuation_factor) slash_automatic_continuation_factor = 1 := IntermediateField.finrank_top
    exact ⟨Module.finite_of_finrank_pos (by rw [h1]; norm_num), by rw [h1]; exact Nat.one_le_pow _ _ hδ⟩

end Degree

section Construction

theorem lift_solution_to_integral_closure {R Ω M : Type*} [CommRing R] [Field Ω] [IsAlgClosed Ω] [Algebra R Ω] [Field M]
    (ev : integralClosure R Ω →+* M)
    (hunit : ∀ c : ℤ, c ≠ 0 → IsUnit ((c : integralClosure R Ω)))
    (z : ℕ) (base : Fin 10 → integralClosure R Ω) (h_fin_map : Fin 10 → M)
    (hbase : ∀ i : Fin 10, i.val < z → ev (base i) = h_fin_map i)
    (m : Fin 10 → MvPolynomial (Fin 10) ℤ) (hL : ∀ j : Fin 10, z ≤ j.val → elliptic_torsion_conjecture.E.is_leading_term_filtered_submodule_leading_term_transcendence j (m j))
    (house_zero_eq_zero_house_function_and_theta_polynomials : ∀ j : Fin 10, z ≤ j.val → aeval h_fin_map (m j) = 0) :
    ∃ η : Fin 10 → integralClosure R Ω, (∀ i : Fin 10, i.val < z → η i = base i) ∧
      (∀ i, ev (η i) = h_fin_map i) ∧ (∀ j : Fin 10, z ≤ j.val → aeval η (m j) = 0) := by
  classical
  suffices H : ∀ k, k ≤ 10 → ∃ η : Fin 10 → integralClosure R Ω,
      (∀ i : Fin 10, i.val < z → η i = base i) ∧ (∀ i : Fin 10, i.val < k → ev (η i) = h_fin_map i) ∧
      (∀ j : Fin 10, z ≤ j.val → j.val < k → aeval η (m j) = 0) by
    obtain ⟨η, h1, h2, h3⟩ := H 10 le_rfl
    exact ⟨η, h1, fun i => h2 i i.isLt, fun j hj => h3 j hj j.isLt⟩
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨base, fun _ _ => rfl, fun i hi => absurd hi (Nat.not_lt_zero _),
      fun j _ hj => absurd hj (Nat.not_lt_zero _)⟩
  | succ k ih =>
    intro hk
    obtain ⟨η, h1, h2, h3⟩ := ih (by omega)
    let j : Fin 10 := ⟨k, by omega⟩
    by_cases h_k_lt_z : k < z
    · refine ⟨η, h1, fun i hi => ?_, fun j' hz hj' => h3 j' hz (by omega)⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
      · exact h2 i h
      · rw [h1 i (by omega)]; exact hbase i (by omega)
    · have null_space_span_bound_bounded_integral_element : z ≤ k := by omega
      have h_null_space_bound := hL j null_space_span_bound_bounded_integral_element
      obtain ⟨-, hlc⟩ := eval_preserves_degree_and_leading_coeff  j η (m j) hunit h_null_space_bound
      have ht : ((teichm_ller_lift j η (m j)).map ev).eval (h_fin_map j) = 0 := by
        rw [univariate_substitution_map_compat, ← house_zero_eq_zero_house_function_and_theta_polynomials    j null_space_span_bound_bounded_integral_element]
        apply aeval_vars_agree
        intro i hi
        by_cases e : i = j
        · simp [e]
        · have hlt : i.val < k    := variable_index_strict_ordering h_null_space_bound.1.1 hi e
          simp [e, h2 i hlt]
      obtain ⟨r, hr, aeval_homogeneous_scaling_independence_valuation⟩ := root_lifting_integral_closure_tower_bounds_and_valuations ev _ hlc _ ht
      refine ⟨Function.update     η j r, fun i hi => ?_, fun i hi => ?_, fun j' hz hj' => ?_⟩
      · have kernel_nonzero : i ≠ j := fun e => h_k_lt_z (by rw [e] at hi; exact hi)
        rw [Function.update_of_ne kernel_nonzero]; exact h1 i hi
      · by_cases e : i = j
        · rw [e, Function.update_self]; exact aeval_homogeneous_scaling_independence_valuation
        · rw [Function.update_of_ne e]
          have : i.val ≠ k :=     fun h => e (Fin.ext h)
          exact h2 i (by omega)
      · by_cases e : j' = j
        · rw [e, ← univariate_substitution_eval];      exact hr
        · have j_val_lt_k : j'.val < k := by
            have : j'.val ≠ k     := fun h => e (Fin.ext h)
            omega
          rw [aeval_vars_agree             (Function.update η j r) η (m j') (fun i hi => Function.update_of_ne
            (fun e' => by
              have := vars_bounded_by_index     (hL j' hz).1.1 hi
              rw [e'] at this
              exact absurd this   (by simp [j]; omega)) _ _)]
          exact h3 j' hz j_val_lt_k

end Construction

section gl_final_implication

theorem adjoin_range_is_top_univariate_substitution_integral_lifting {Ω : Type*} [Field Ω] [Algebra ℚ Ω] {ι : Type*} (f : ι → Ω) :
    IntermediateField.adjoin ℚ (Set.range (fun i => (⟨f i, IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩ :
      IntermediateField.adjoin ℚ (Set.range f)))) = ⊤ := by
  set E := IntermediateField.adjoin ℚ (Set.range f)
  set T := IntermediateField.adjoin ℚ (Set.range (fun i => (⟨f i, IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩ : E)))
  have hle : E ≤ T.map (algebraMap E Ω).toRatAlgHom := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact ⟨⟨f i, IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩,
      IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩, rfl⟩
  rw [eq_top_iff]
  intro x _
  obtain ⟨y, hy, hyx⟩ := hle x.2
  have : y = x := Subtype.val_injective hyx
  rw [← this]; exact hy

theorem existence_of_field_extension_via : elliptic_torsion_conjecture.E.existence_of_field_extension_field_extension_existence_3 := by
  intro F _ _ x z δ ξ lam mu m hδ hS
  classical
  obtain ⟨-, -, -, hs_component, hm0⟩ := hS
  let σ := {i : Fin 10 // i.val < z}
  let cross_ratio_field := MvPolynomial σ ℚ
  let Ω := AlgebraicClosure (FractionRing cross_ratio_field)
  let finite_cover_structure := AlgebraicClosure F
  let S := integralClosure cross_ratio_field Ω
  have algebra_map_injective : Function.Injective (algebraMap cross_ratio_field Ω) := by
    rw [IsScalarTower.algebraMap_eq cross_ratio_field (FractionRing cross_ratio_field) Ω]
    exact (algebraMap (FractionRing cross_ratio_field) Ω).injective.comp (IsFractionRing.injective cross_ratio_field (FractionRing cross_ratio_field))
  have hinj : Function.Injective (algebraMap cross_ratio_field S) := fun a b h => algebra_map_injective (congrArg Subtype.val h)
  let phi_is_nonzero : cross_ratio_field →+* finite_cover_structure := (MvPolynomial.aeval (fun i : σ => algebraMap F finite_cover_structure (ξ i.1))).toRingHom
  obtain ⟨ev, aeval_homogeneous_scaling_independence_valuation⟩ := alg_hom_extension_integral_univariate_substitution_integral_lifting hinj phi_is_nonzero
  let base : Fin 10 → S := fun i => if h : i.val < z then algebraMap cross_ratio_field S (X ⟨i, h⟩) else 0
  have hunit : ∀ c : ℤ, c ≠ 0 → IsUnit (c : S) := fun c hc => by
    have := (int_cast_isUnit_in_alg_ext (Q := ℚ) (A := cross_ratio_field) c hc).map (algebraMap cross_ratio_field S)
    rwa [map_intCast] at this
  have hbase : ∀ i : Fin 10, i.val < z → ev (base i) = algebraMap F finite_cover_structure (ξ i) := by
    intro i hi
    simp only [base, dif_pos hi, aeval_homogeneous_scaling_independence_valuation, phi_is_nonzero, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    exact MvPolynomial.aeval_X (R := ℚ) _ _
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ j : Fin 10, z ≤ j.val → aeval (fun i => algebraMap F finite_cover_structure (ξ i)) (m j) = 0 := by
    intro j hj
    have h := ring_hom_commutes_with_aeval_gaussian_theta_transformations (algebraMap F finite_cover_structure) ξ (m j)
    rw [(hm0 j hj).1, map_zero] at h
    exact h.symm
  obtain ⟨η, eta_le_one_2, h_lift_solution, h_fourth_component_6⟩ := lift_solution_to_integral_closure ev hunit z base _ hbase m (fun j hj => (hs_component j hj).1) house_zero_eq_zero_house_function_and_theta_polynomials
  let eta_as_omega : Fin 10 → Ω := fun i => (η i : Ω)
  let E := IntermediateField.adjoin ℚ (Set.range eta_as_omega)
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap ℚ E).injective
  let η' : Fin 10 → E := fun i => ⟨eta_as_omega i, IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩
  refine ⟨E, inferInstance, inferInstance, η', ?_⟩
  have hm' : ∀ j : Fin 10, z ≤ j.val → aeval η' (m j) = 0 := by
    intro j hj
    apply (algebraMap E Ω).injective
    rw [ring_hom_commutes_with_aeval_gaussian_theta_transformations, map_zero]
    have h2 := ring_hom_commutes_with_aeval_gaussian_theta_transformations (algebraMap S Ω) η (m j)
    rw [h_fourth_component_6 j hj, map_zero] at h2
    exact h2.symm
  have htop : IntermediateField.adjoin ℚ (Set.range η') = ⊤ := adjoin_range_is_top_univariate_substitution_integral_lifting eta_as_omega
  have hind : AlgebraicIndependent ℚ (fun i : {i : Fin 10 // i.val < z} => η' i.1) := by
    apply AlgebraicIndependent.of_comp (algebraMap E Ω).toRatAlgHom
    have e : ((algebraMap E Ω).toRatAlgHom ∘ fun i : σ => η' i.1) = (algebraMap cross_ratio_field Ω).toRatAlgHom ∘ MvPolynomial.X := by
      funext i
      simp only [Function.comp_apply, η', eta_as_omega, eta_le_one_2 i.1 i.2, base, dif_pos i.2]
      rfl
    rw [e]
    exact (MvPolynomial.algebraicIndependent_X σ ℚ).map' algebra_map_injective
  obtain ⟨hfin, hrank⟩ := finite_dimensional_bound z δ (by omega) η' m htop (fun j hj => (hs_component j hj).1)
    (fun j hj => (hs_component j hj).2.1) hm'
  refine ⟨htop, hind, elements_are_integral_univariate_substitution_integral_lifting z η' m (fun j hj => (hs_component j hj).1) hm', hm', hfin, hrank, ?_⟩
  intro G hG
  let ψ : MvPolynomial (Fin 10) ℚ →+* S := eval₂Hom ((algebraMap cross_ratio_field S).comp MvPolynomial.C) η
  have h1 : (algebraMap S Ω).comp ψ = (algebraMap E Ω).comp (aeval η').toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      exact RingHom.congr_fun (Subsingleton.elim (((algebraMap S Ω).comp ψ).comp C)
        (((algebraMap E Ω).comp (aeval η').toRingHom).comp C)) r
    · intro i
      simp [ψ, η', eta_as_omega]
  have h2 : ev.comp ψ = (algebraMap F finite_cover_structure).comp (aeval ξ).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      exact RingHom.congr_fun (Subsingleton.elim ((ev.comp ψ).comp C)
        (((algebraMap F finite_cover_structure).comp (aeval ξ).toRingHom).comp C)) r
    · intro i
      simp [ψ, h_lift_solution]
  have hψ : ψ G = 0 := by
    apply (Subtype.val_injective : Function.Injective (algebraMap S Ω))
    have := RingHom.congr_fun h1 G
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at this
    change algebraMap S Ω (ψ G) = algebraMap S Ω 0
    rw [this, hG, map_zero, map_zero]
  have := RingHom.congr_fun h2 G
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hψ, map_zero] at this
  exact (algebraMap F finite_cover_structure).injective (by rw [← this, map_zero])

end gl_final_implication

section valuation_pullback_relations

variable {slash_automatic_continuation_factor : Type*} [Field slash_automatic_continuation_factor] [CharZero slash_automatic_continuation_factor]

omit [CharZero slash_automatic_continuation_factor] in
theorem aeval_column_op_eval (η : Fin 10 → slash_automatic_continuation_factor) (j : Fin 10) (c : Fin 10 → ℕ) (i : Fin 10) :
    aeval η (elliptic_torsion_conjecture.E.minus_endomorphism j c i) = if i < j then η i - (c i : slash_automatic_continuation_factor) * η j else η i := by
  unfold elliptic_torsion_conjecture.E.minus_endomorphism
  split_ifs <;> simp

omit [CharZero slash_automatic_continuation_factor] in
theorem substitution_composition_identity (η : Fin 10 → slash_automatic_continuation_factor) (j : Fin 10) (c : Fin 10 → ℕ) (i : Fin 10) :
    aeval (fun k => aeval η (elliptic_torsion_conjecture.E.minus_endomorphism j c k)) (elliptic_torsion_conjecture.E.shear_map j c i) = η i := by
  unfold elliptic_torsion_conjecture.E.shear_map
  split_ifs with h
  · simp only [map_add, map_mul, aeval_X, aeval_C, aeval_column_op_eval, if_pos h, lt_irrefl, if_false]
    simp
  · simp [aeval_column_op_eval, h]

theorem adjoin_invariant_under_substitution (z : ℕ) (η : Fin 10 → slash_automatic_continuation_factor) (j : Fin 10) (c : Fin 10 → ℕ) (hj : j.val < z) :
    elliptic_torsion_conjecture.E.adjoin_subalgebra_field_extension_existence_3 z (fun i => aeval η (elliptic_torsion_conjecture.E.minus_endomorphism j c i)) = elliptic_torsion_conjecture.E.adjoin_subalgebra_field_extension_existence_3 z η := by
  have hjm : η j ∈ elliptic_torsion_conjecture.E.adjoin_subalgebra_field_extension_existence_3 z η := Algebra.subset_adjoin ⟨j, hj, rfl⟩
  apply le_antisymm
  · rw [elliptic_torsion_conjecture.E.adjoin_subalgebra_field_extension_existence_3, Algebra.adjoin_le_iff]
    rintro _ ⟨i, hi, rfl⟩
    have hasFDeriv_im_of_hasDerivAt : η i ∈ elliptic_torsion_conjecture.E.adjoin_subalgebra_field_extension_existence_3 z η := Algebra.subset_adjoin ⟨i, hi, rfl⟩
    simp only [aeval_column_op_eval]
    split_ifs
    · exact sub_mem hasFDeriv_im_of_hasDerivAt (mul_mem (natCast_mem _ _) hjm)
    · exact hasFDeriv_im_of_hasDerivAt
  · rw [elliptic_torsion_conjecture.E.adjoin_subalgebra_field_extension_existence_3, Algebra.adjoin_le_iff]
    rintro _ ⟨i, hi, rfl⟩
    set η' := fun i => aeval η (elliptic_torsion_conjecture.E.minus_endomorphism j c i)
    have h' : ∀ k : Fin 10, k.val < z → η' k ∈ elliptic_torsion_conjecture.E.adjoin_subalgebra_field_extension_existence_3 z η' := fun k hk =>
      Algebra.subset_adjoin ⟨k, hk, rfl⟩
    have e : η i = if i < j then η' i + (c i : slash_automatic_continuation_factor) * η' j else η' i := by
      simp only [η', aeval_column_op_eval, lt_irrefl, if_false]
      split_ifs <;> ring
    show η i ∈ elliptic_torsion_conjecture.E.adjoin_subalgebra_field_extension_existence_3 z η'
    rw [e]
    split_ifs
    · exact add_mem (h' i hi) (mul_mem (natCast_mem _ _) (h' j hj))
    · exact h' i hi

theorem field_invariant_under_substitution (z : ℕ) (η : Fin 10 → slash_automatic_continuation_factor) (j : Fin 10) (c : Fin 10 → ℕ) (hj : j.val < z) :
    elliptic_torsion_conjecture.E.adjoin_intermediate_field_field_extension_existence_3 z (fun i => aeval η (elliptic_torsion_conjecture.E.minus_endomorphism j c i)) = elliptic_torsion_conjecture.E.adjoin_intermediate_field_field_extension_existence_3 z η := by
  have hjm : η j ∈ elliptic_torsion_conjecture.E.adjoin_intermediate_field_field_extension_existence_3 z η := IntermediateField.subset_adjoin ℚ _ ⟨j, hj, rfl⟩
  apply le_antisymm
  · rw [elliptic_torsion_conjecture.E.adjoin_intermediate_field_field_extension_existence_3, IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, hi, rfl⟩
    have hasFDeriv_im_of_hasDerivAt : η i ∈ elliptic_torsion_conjecture.E.adjoin_intermediate_field_field_extension_existence_3 z η := IntermediateField.subset_adjoin ℚ _ ⟨i, hi, rfl⟩
    simp only [aeval_column_op_eval]
    split_ifs
    · exact sub_mem hasFDeriv_im_of_hasDerivAt (mul_mem (natCast_mem _ _) hjm)
    · exact hasFDeriv_im_of_hasDerivAt
  · rw [elliptic_torsion_conjecture.E.adjoin_intermediate_field_field_extension_existence_3, IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, hi, rfl⟩
    set η' := fun i => aeval η (elliptic_torsion_conjecture.E.minus_endomorphism j c i)
    have h' : ∀ k : Fin 10, k.val < z → η' k ∈ elliptic_torsion_conjecture.E.adjoin_intermediate_field_field_extension_existence_3 z η' := fun k hk =>
      IntermediateField.subset_adjoin ℚ _ ⟨k, hk, rfl⟩
    have e : η i = if i < j then η' i + (c i : slash_automatic_continuation_factor) * η' j else η' i := by
      simp only [η', aeval_column_op_eval, lt_irrefl, if_false]
      split_ifs <;> ring
    show η i ∈ elliptic_torsion_conjecture.E.adjoin_intermediate_field_field_extension_existence_3 z η'
    rw [e]
    split_ifs
    · exact add_mem (h' i hi) (mul_mem (natCast_mem _ _) (h' j hj))
    · exact h' i hi

noncomputable def linear_substitution_poly_univariate_substitution_integral_lifting (j : Fin 10) (c : Fin 10 → ℕ) : Fin 10 → MvPolynomial (Fin 10) ℚ :=
  fun i => if i < j then X i - C (c i : ℚ) * X j else X i

theorem aeval_matches_integer_version {F : Type*} [Field F] [CharZero F] (ξ : Fin 10 → F) (j : Fin 10)
    (c : Fin 10 → ℕ) (i : Fin 10) :
    aeval ξ (linear_substitution_poly_univariate_substitution_integral_lifting j c i) = aeval ξ (elliptic_torsion_conjecture.E.minus_endomorphism j c i) := by
  rw [aeval_column_op_eval]
  unfold linear_substitution_poly_univariate_substitution_integral_lifting
  split_ifs <;> simp

end valuation_pullback_relations

section stability_under_substitution_field_extension_existence_3_2

theorem eval_substitution_preserves_relation (F : Type) [Field F] [CharZero F] (slash_automatic_continuation_factor : Type) [Field slash_automatic_continuation_factor] [CharZero slash_automatic_continuation_factor] (z δ : ℕ)
    (ξ : Fin 10 → F) (m : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → slash_automatic_continuation_factor)
    (j : Fin 10) (c : Fin 10 → ℕ) (hj : j.val < z) (hG : elliptic_torsion_conjecture.E.global_witt_condition z δ ξ m η) :
    elliptic_torsion_conjecture.E.global_witt_condition z δ (fun i => aeval ξ (elliptic_torsion_conjecture.E.minus_endomorphism j c i)) (fun i => bind₁ (elliptic_torsion_conjecture.E.shear_map j c) (m i))
      (fun i => aeval η (elliptic_torsion_conjecture.E.minus_endomorphism j c i)) := by
  classical
  obtain ⟨htop, hind, hint, hm, hfin, hrank, hspec⟩ := hG
  set η' : Fin 10 → slash_automatic_continuation_factor := fun i => aeval η (elliptic_torsion_conjecture.E.minus_endomorphism j c i) with eta_bound
  have h_rk_apply : ∀ i, aeval (fun k => η' k) (elliptic_torsion_conjecture.E.shear_map j c i) = η i :=
    substitution_composition_identity η j c
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    rw [eq_top_iff, ← htop, IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    rw [← h_rk_apply i]
    have hmem : ∀ k, η' k ∈ IntermediateField.adjoin ℚ (Set.range η') := fun k =>
      IntermediateField.subset_adjoin ℚ _ ⟨k, rfl⟩
    unfold elliptic_torsion_conjecture.E.shear_map
    split_ifs
    · simp only [map_add, map_mul, aeval_X, aeval_C]
      exact add_mem (hmem i) (mul_mem (by simp) (hmem j))
    · simp only [aeval_X]; exact hmem i
  ·
    let σ := {i : Fin 10 // i.val < z}
    let w_2 : σ := ⟨j, hj⟩
    let τ : σ → MvPolynomial σ ℚ := fun i => if i.1 < j then X i + C (c i.1 : ℚ) * X w_2 else X i
    let τ' : σ → MvPolynomial σ ℚ := fun i => if i.1 < j then X i - C (c i.1 : ℚ) * X w_2 else X i
    have g_nonzero_tau : (bind₁ τ).comp (bind₁ τ') = AlgHom.id ℚ _ := by
      apply MvPolynomial.algHom_ext
      intro i
      simp only [AlgHom.comp_apply, bind₁_X_right, AlgHom.id_apply, τ']
      split_ifs with h
      · simp [τ, w_2, h]
      · simp [τ, h]
    have hτ : ∀ p, bind₁ τ (bind₁ τ' p) = p := fun p => DFunLike.congr_fun g_nonzero_tau p
    rw [algebraicIndependent_iff_injective_aeval] at hind ⊢
    intro p q hpq
    have e : ∀ r : MvPolynomial σ ℚ, aeval (fun i : σ => η' i.1) r = aeval (fun i : σ => η i.1) (bind₁ τ' r) := by
      intro r
      rw [aeval_bind₁]
      refine congrArg (fun f => aeval f r) (funext fun i => ?_)
      simp only [τ', η', aeval_column_op_eval]
      split_ifs <;> simp [w_2]
    rw [e, e] at hpq
    have := hind hpq
    rw [← hτ p, ← hτ q, this]
  ·
    intro i
    rw [adjoin_invariant_under_substitution z η j c hj]
    simp only [η', aeval_column_op_eval]
    split_ifs
    · have hc : IsIntegral (elliptic_torsion_conjecture.E.adjoin_subalgebra_field_extension_existence_3 z η) ((c i : ℕ) : slash_automatic_continuation_factor) := by
        have := isIntegral_algebraMap (R := elliptic_torsion_conjecture.E.adjoin_subalgebra_field_extension_existence_3 z η) (A := slash_automatic_continuation_factor) (x := ((c i : ℕ) : elliptic_torsion_conjecture.E.adjoin_subalgebra_field_extension_existence_3 z η))
        rwa [map_natCast] at this
      exact (hint i).sub (hc.mul (hint j))
    · exact hint i
  ·
    intro i hi
    rw [aeval_bind₁]
    have : (fun k => aeval η' (elliptic_torsion_conjecture.E.shear_map j c k)) = η := funext h_rk_apply
    rw [this]; exact hm i hi
  · rw [field_invariant_under_substitution z η j c hj]; exact hfin
  · rw [field_invariant_under_substitution z η j c hj]; exact hrank
  · intro G h_min_spec
    have e1 : aeval η' G = aeval η (bind₁ (linear_substitution_poly_univariate_substitution_integral_lifting j c) G) := by
      rw [aeval_bind₁]
      exact congrArg (fun f => aeval f G) (funext fun i => (aeval_matches_integer_version η j c i).symm)
    have e2 : aeval (fun i => aeval ξ (elliptic_torsion_conjecture.E.minus_endomorphism j c i)) G = aeval ξ (bind₁ (linear_substitution_poly_univariate_substitution_integral_lifting j c) G) := by
      rw [aeval_bind₁]
      exact congrArg (fun f => aeval f G) (funext fun i => (aeval_matches_integer_version ξ j c i).symm)
    rw [e2]; rw [e1] at h_min_spec; exact hspec _ h_min_spec

end stability_under_substitution_field_extension_existence_3_2

end elliptic_torsion_conjecture.E.cardinality_bounds_and_index_symmetry

namespace elliptic_torsion_conjecture.E

theorem existence_of_field_extension_direct : elliptic_torsion_conjecture.E.existence_of_field_extension_field_extension_existence_3 := elliptic_torsion_conjecture.E.cardinality_bounds_and_index_symmetry.existence_of_field_extension_via

theorem stability_under_substitution_field_extension_existence_3_3 : elliptic_torsion_conjecture.E.stability_under_substitution_field_extension_existence_3_2 := by
  intro F _ _ slash_automatic_continuation_factor _ _ z δ ξ m η j c hj hG
  exact elliptic_torsion_conjecture.E.cardinality_bounds_and_index_symmetry.eval_substitution_preserves_relation F slash_automatic_continuation_factor z δ ξ m η j c hj hG

end elliptic_torsion_conjecture.E
