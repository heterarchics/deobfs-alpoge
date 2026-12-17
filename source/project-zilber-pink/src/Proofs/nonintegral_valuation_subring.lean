import Proofs.descent_approximation_framework
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.descent_approximation_framework.nonintegral_valuation
open MvPolynomial nonZeroDivisors

theorem approximation_by_tau {R L : Type} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R] [Field L] [Algebra R L] [FaithfulSMul R L]
    {ψ : L} (al : IsAlgebraic R ψ) (h : ¬ IsIntegral R ψ) : ∃ (π : R) (V : ValuationSubring L), Prime π ∧ ψ ∉ V ∧
      (∀ r, algebraMap R L r ∈ V) ∧ (∀ r, ¬ π ∣ r → (algebraMap R L r)⁻¹ ∈ V) ∧ ∀ x, IsIntegral R x → x ∈ V := by
  classical
  let F := FractionRing R
  letI : Algebra F L := FractionRing.liftAlgebra R L
  haveI : IsScalarTower R F L := FractionRing.isScalarTower_liftAlgebra R L
  have residue_field_alg_inst : IsIntegral F ψ := ((IsFractionRing.isAlgebraic_iff R F L).1 al).isIntegral
  obtain ⟨k, hk⟩ : ∃ k, (minpoly F ψ).coeff k ∉ Set.range (algebraMap R F) := by
    by_contra! c
    obtain ⟨q, e, -, m⟩ := Polynomial.lifts_and_degree_eq_and_monic ((Polynomial.lifts_iff_coeff_lifts _).2 c) (minpoly.monic residue_field_alg_inst)
    exact h ⟨q, m, by rw [← Polynomial.aeval_def, ← Polynomial.aeval_map_algebraMap F, e, minpoly.aeval]⟩
  obtain ⟨a, b, cp, e⟩ := IsFractionRing.exists_reduced_fraction R ((minpoly F ψ).coeff k)
  have nu : ¬ IsUnit (b : R) := fun u => hk ⟨a * ↑u.unit⁻¹, by
    rw [← e, IsLocalization.eq_mk'_iff_mul_eq, ← map_mul, mul_assoc, u.val_inv_mul, mul_one]⟩
  obtain ⟨π, pi, pb⟩ := WfDvdMonoid.exists_irreducible_factor nu (nonZeroDivisors.coe_ne_zero b)
  have pp := pi.prime
  haveI : (Ideal.span {π}).IsPrime := (Ideal.span_singleton_prime pp.ne_zero).2 pp
  have le := (Ideal.span {π}).primeCompl_le_nonZeroDivisors
  let A := Localization.subalgebra F (Ideal.span {π}).primeCompl le
  haveI : IsIntegrallyClosed A := isIntegrallyClosed_of_isLocalization A _ le
  have upper_triangular_forces_zero_column : ψ ∉ (integralClosure A L).toSubring := fun i => by
    have := minpoly.isIntegrallyClosed_eq_field_fractions' F (show IsIntegral A ψ from i)
    obtain ⟨a', s, hs, e'⟩ := ((minpoly A ψ).coeff k).2
    rw [this, Polynomial.coeff_map, show algebraMap A F _ = _ from e', IsLocalization.mk'_eq_iff_eq] at e
    have := IsFractionRing.injective R F e
    exact (pp.dvd_or_dvd (this ▸ pb.mul_right a')).elim (fun d => hs (Ideal.mem_span_singleton.2 d))
      fun d => pp.not_unit (cp d pb)
  obtain ⟨V, v1, v2⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn upper_triangular_forces_zero_column
  have i : ∀ x, IsIntegral R x → x ∈ V := fun x hx => v1 (hx.tower_top (A := A))
  refine ⟨π, V, pp, v2, fun r => i _ isIntegral_algebraMap, fun r hr => v1 ?_, i⟩
  have s : r ∈ (Ideal.span {π}).primeCompl := fun d => hr (Ideal.mem_span_singleton.1 d)
  have := isIntegral_algebraMap (R := A) (A := L) (x := ⟨_, 1, r, s, rfl⟩)
  change IsIntegral A (algebraMap F L (IsLocalization.mk' F 1 ⟨r, le s⟩)) at this
  rwa [IsFractionRing.mk'_eq_div, map_one, one_div, map_inv₀, ← IsScalarTower.algebraMap_apply] at this

theorem divisibility_lift_from_elements {R L : Type} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R] [Field L] [Algebra R L] [FaithfulSMul R L]
    {ψ : L} {δ : ℕ} {b : Fin (δ + 1) → R} (index_three : b ≠ 0) (hb : ∑ i, algebraMap R L (b i) * ψ⁻¹ ^ (i : ℕ) = 0) (h : ¬ IsIntegral R ψ) :
    ∃ π : R, Prime π ∧ ∀ a w, IsIntegral R (algebraMap R L w * ψ ^ (δ * a)) → π ^ a ∣ w := by
  classical
  have left_cancel_J_mul_Jprime := FaithfulSMul.algebraMap_injective R L
  have al : IsAlgebraic R ψ := IsAlgebraic.inv_iff.1 ⟨Polynomial.ofFn _ b, fun c => index_three (Polynomial.injective_ofFn _ (by
    rw [c, map_zero])), by rw [Polynomial.ofFn_eq_sum_monomial, map_sum, ← hb]; simp [Polynomial.aeval_monomial]⟩
  obtain ⟨π, V, pp, v0, v1, v2, v3⟩ := approximation_by_tau al h
  set v := V.valuation
  have le : ∀ r, v (algebraMap R L r) ≤ 1 := fun r => (V.valuation_le_one_iff _).2 (v1 r)
  have un : ∀ r, ¬ π ∣ r → v (algebraMap R L r) = 1 := fun r hr => le_antisymm (le r) (by
    have := (V.valuation_le_one_iff _).2 (v2 r hr)
    rwa [map_inv₀, inv_le_one₀ (v.pos_iff.2 ((map_ne_zero_iff _ left_cancel_J_mul_Jprime).2 fun c : r = 0 => hr (c ▸ dvd_zero π)))] at this)
  have g1 : 1 < v ψ := lt_of_not_ge fun c => v0 ((V.valuation_le_one_iff _).1 c)
  have t0 : 0 < v ψ⁻¹ := by rw [map_inv₀]; exact inv_pos.2 (one_pos.trans g1)
  have t1 : v ψ⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ g1
  have p0 : algebraMap R L π ≠ 0 := (map_ne_zero_iff _ left_cancel_J_mul_Jprime).2 pp.ne_zero
  obtain ⟨c, ⟨i₁, c1⟩, hc⟩ : ∃ c : Fin (δ + 1) → R, (∃ i, ¬ π ∣ c i) ∧ ∑ i, algebraMap R L (c i) * ψ⁻¹ ^ (i : ℕ) = 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 index_three
    obtain ⟨n, hn⟩ := FiniteMultiplicity.of_prime_left pp hi
    generalize n + 1 = n at hn
    clear hi index_three
    induction n generalizing b with
    | zero => simp at hn
    | succ n ih =>
      by_cases q : ∃ i, ¬ π ∣ b i
      · exact ⟨b, q, hb⟩
      push Not at q
      choose c hc using q
      refine ih (b := c) (mul_left_cancel₀ p0 ?_) fun d => hn (by rw [hc i, pow_succ']; exact mul_dvd_mul_left _ d)
      rw [mul_zero, Finset.mul_sum, ← hb]
      exact Finset.sum_congr rfl fun i _ => by rw [hc i, map_mul, mul_assoc]
  have key : ∀ (c : Fin (δ + 1) → L) (i₀ : Fin (δ + 1)), ∑ i, c i * ψ⁻¹ ^ (i : ℕ) = 0 → v (c i₀) = 1 →
      (∀ i, i₀ < i → v (c i) ≤ 1) → ¬ ∀ i, i < i₀ → v (c i) < v ψ⁻¹ ^ δ := fun c i₀ e a1 a2 a3 => by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at e
    have : v (∑ i ∈ Finset.univ.erase i₀, c i * ψ⁻¹ ^ (i : ℕ)) < v ψ⁻¹ ^ (i₀ : ℕ) := v.map_sum_lt (pow_pos t0 _).ne' fun i hi => by
      rw [map_mul, map_pow]
      rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hi) with l | l
      · exact (mul_le_of_le_one_right' (pow_le_one' t1.le _)).trans_lt
          ((a3 i l).trans_le (pow_le_pow_right_of_le_one' t1.le i₀.is_le))
      · exact (mul_le_of_le_one_left' (a2 i l)).trans_lt (pow_lt_pow_right_of_lt_one₀ t0 t1 l)
    rw [eq_neg_of_add_eq_zero_right e, v.map_neg, map_mul, a1, one_mul, map_pow] at this
    exact lt_irrefl _ this
  have matrix_right_inverse : v ψ⁻¹ ^ δ ≤ v (algebraMap R L π) := by
    obtain ⟨i₀, m0, m1⟩ := Finset.exists_min_image (Finset.univ.filter fun i => ¬ π ∣ c i) id ⟨i₁, by simpa using c1⟩
    refine le_of_not_gt fun l => key _ i₀ hc (un _ (by simpa using m0)) (fun i _ => le _) fun i li => ?_
    obtain ⟨d, e⟩ : π ∣ c i := by_contra fun q => (m1 i (by simpa using q)).not_gt li
    rw [e, map_mul, map_mul]
    exact (mul_le_of_le_one_right' (le d)).trans_lt l
  have matrix_left_inverse : v (algebraMap R L π) < 1 := lt_of_le_of_ne (le π) fun e => by
    obtain ⟨i₀, m0, m1⟩ := Finset.exists_min_image (Finset.univ.filter fun i => c i ≠ 0) id
      ⟨i₁, by simpa using fun q : c i₁ = 0 => c1 (q ▸ dvd_zero π)⟩
    refine key _ i₀ hc ?_ (fun i _ => le _) fun i li => ?_
    · obtain ⟨n, d, q, e'⟩ := WfDvdMonoid.max_power_factor (show c i₀ ≠ 0 by simpa using m0) pp.irreducible
      rw [e', map_mul, map_pow, map_mul, map_pow, e, un d q, one_pow, one_mul]
    · have : c i = 0 := by_contra fun q => (m1 i (by simpa using q)).not_gt li
      rw [this, map_zero, map_zero]
      exact pow_pos t0 _
  refine ⟨π, pp, fun a w hw => ?_⟩
  by_cases w_is_grade_zero : w = 0
  · exact w_is_grade_zero ▸ dvd_zero _
  obtain ⟨n, d, q, rfl⟩ := WfDvdMonoid.max_power_factor w_is_grade_zero pp.irreducible
  refine (pow_dvd_pow _ (le_of_not_gt fun l => ?_)).mul_right _
  have := (V.valuation_le_one_iff _).2 (v3 _ hw)
  change v _ ≤ 1 at this
  rw [map_mul, map_mul, map_mul, map_pow, map_pow, un d q, mul_one, map_pow, ← le_div_iff₀ (pow_pos (one_pos.trans g1) _),
    one_div, ← inv_pow, ← map_inv₀, pow_mul] at this
  exact (this.trans (pow_le_pow_left' matrix_right_inverse a)).not_gt (pow_lt_pow_right_of_lt_one₀ (v.pos_iff.2 p0) matrix_left_inverse l)

theorem gamma_power_minus_one : integral_element_criterion_descent_approximation_framework := by
  intro e L _ j ψ δ a K I left_cancel_J_mul_Jprime ⟨b, index_three, hb⟩ hI lt h
  classical
  letI := j.toAlgebra
  haveI := (faithfulSMul_iff_algebraMap_injective (MvPolynomial (Fin (e + 1)) ℂ) L).2 left_cancel_J_mul_Jprime
  by_contra upper_triangular_forces_zero_column
  obtain ⟨π, pp, hπ⟩ := divisibility_lift_from_elements index_three hb upper_triangular_forces_zero_column
  let m : MonomialOrder (Fin (e + 1)) := MonomialOrder.lex
  obtain ⟨i, hi⟩ : ∃ i, m.degree π i ≠ 0 := Finsupp.ne_iff.1 fun c : m.degree π = 0 => pp.not_unit (by
    rw [m.degree_eq_zero_iff.1 c]; exact (IsUnit.mk0 _ (m.leadingCoeff_ne_zero_iff.2 pp.ne_zero)).map C)
  let s := (Finset.univ : Finset (Fin (e + 1))).finsuppAntidiag (K - a)
  let φ : I →ₗ[ℂ] s → ℂ := LinearMap.pi fun μ => (lcoeff ℂ (μ.1 + Finsupp.single i a)).domRestrict I
  have : Function.Injective φ := (injective_iff_map_eq_zero φ).2 fun P z => Subtype.ext (by_contra fun P0 => by
    obtain ⟨Q, hQ⟩ := hπ a P (h P P.2)
    have d := m.degree_mul (left_ne_zero_of_mul (hQ ▸ P0)) (right_ne_zero_of_mul (hQ ▸ P0))
    rw [← hQ, m.degree_pow] at d
    have l : Finsupp.single i a ≤ m.degree P.1 := Finsupp.single_le_iff.2 (by
      rw [d, Finsupp.add_apply, Finsupp.smul_apply]
      exact (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hi)).trans (Nat.le_add_right _ _))
    have n := m.leadingCoeff_ne_zero_iff.2 P0
    obtain ⟨μ, hμ⟩ := exists_add_of_le l
    have g : (m.degree P.1).degree = K := by_contra fun c => n (IsHomogeneous.coeff_eq_zero (hI P.2) c)
    rw [hμ, map_add, Finsupp.degree_single, Finsupp.degree_eq_sum] at g
    refine n ?_
    rw [MonomialOrder.leadingCoeff, hμ, add_comm _ μ]
    exact congrFun z ⟨μ, Finset.mem_finsuppAntidiag.2 ⟨Nat.eq_sub_of_add_eq' g, Finset.subset_univ _⟩⟩)
  have := LinearMap.finrank_le_finrank_of_injective this
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, Finset.card_finsuppAntidiag_nat_eq_choose, Finset.card_univ,
    Fintype.card_fin, show e + 1 + (K - a) - 1 = K - a + e by omega, Nat.choose_symm_add] at this
  omega
end almost_complex_lattice_automorphic.descent_approximation_framework.nonintegral_valuation
