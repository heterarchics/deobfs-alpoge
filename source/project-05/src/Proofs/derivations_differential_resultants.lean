module

public import Proofs.bivariate_poly_bijection

@[expose] public section

noncomputable section
namespace bounded_height_framework.valid_construction.bivariate_transcendence_valuation
open Polynomial IntermediateField

namespace finite_shifts_chain

def differential_resultant_numerator (g f : lie_adjoint_and_bilinear_forms) : lie_adjoint_and_bilinear_forms := polynomial_derivative g * derivative f - derivative g * polynomial_derivative f

def differential_resultant (f A₀ A₁ : lie_adjoint_and_bilinear_forms) : lie_adjoint_and_bilinear_forms := A₀ * differential_resultant_numerator A₁ f - A₁ * differential_resultant_numerator A₀ f

abbrev poly_to_E_ring_hom : ℚ[X] →+* E := (algebraMap lie_adjoint_and_bilinear_forms E).comp C

theorem coeff_derivative_commute (G : lie_adjoint_and_bilinear_forms) (n : ℕ) : (polynomial_derivative G).coeff n = derivative (G.coeff n) := by
  classical
  simp only [polynomial_derivative, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq', mem_support_iff]
  split_ifs with h
  · rfl
  · simp [not_not.mp h]

theorem derivative_of_constant_polynomial (c : ℚ[X]) : polynomial_derivative (C c) = C (derivative c) := by
  ext1 n
  rw [coeff_derivative_commute, coeff_C, coeff_C]
  split_ifs <;> simp

theorem derivation_vanishes_on_rationals_derivations_and_differential_resultants {K : Type*} [Field K] [CharZero K] (δ : Derivation ℤ K K) (q : ℚ) :
    δ (q : K) = 0 := by
  have hd : (q.den : K) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have h1 : (q : K) * q.den = q.num := by exact_mod_cast Rat.mul_den_eq_num q
  have h2 := congrArg δ h1
  have hn : δ (q.num : K) = 0 := by simp
  have hd' : δ (q.den : K) = 0 := by simp
  rw [δ.leibniz, hn, hd', smul_zero, zero_add, smul_eq_mul] at h2
  exact (mul_eq_zero.mp h2).resolve_left hd

def extend_derivation_to_rat_derivations_and_differential_resultants {K : Type*} [Field K] [CharZero K] (δ : Derivation ℤ K K) : Derivation ℚ K K :=
  Derivation.mk'
    { toFun := δ
      map_add' := δ.map_add
      map_smul' := fun q z => by
        simp only [Rat.smul_def, δ.leibniz, derivation_vanishes_on_rationals_derivations_and_differential_resultants, RingHom.id_apply, smul_eq_mul, mul_zero,
          add_zero] }
    (fun a b => δ.leibniz a b)

theorem rat_derivation_restricts_to_int {K : Type} [Field K] {alg : Algebra ℚ K} {m : Module ℚ K}
    (D : @Derivation ℚ K K _ _ _ alg _ m) : ∃ δ : Derivation ℤ K K, ∀ z, δ z = D z :=
  ⟨{  toFun := D
      map_add' := D.map_add
      map_smul' := fun n z => by simp
      map_one_eq_zero' := D.map_one_eq_zero
      leibniz' := D.leibniz }, fun _ => rfl⟩

theorem derivation_vanishes_on_algebraic_derivations_and_differential_resultants {K : Type*} [Field K] [CharZero K] (δ : Derivation ℤ K K)
    {r : K} (hr : IsAlgebraic ℚ r) : δ r = 0 := by
  have hi := hr.isIntegral
  have hs : (minpoly ℚ r).Separable := (minpoly.irreducible hi).separable
  have h := (extend_derivation_to_rat_derivations_and_differential_resultants δ).map_aeval (minpoly ℚ r) r
  rw [minpoly.aeval, map_zero, smul_eq_mul] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (hs.aeval_derivative_ne_zero (minpoly.aeval ℚ r))

theorem transcendence_criterion_wronskian {K : Type} [Field K] [CharZero K] (δ : Derivation ℤ K K) (x ρ : K)
    (f A₀ A₁ : lie_adjoint_and_bilinear_forms) (a : ℚ) (hf : aevalAeval x ρ f = a)
    (hchain : ∀ g : lie_adjoint_and_bilinear_forms, δ (aevalAeval x ρ g) =
      aevalAeval x ρ (polynomial_derivative g) + aevalAeval x ρ (derivative g) * δ ρ)
    (hW : aevalAeval x ρ (differential_resultant f A₀ A₁) ≠ 0) :
    Transcendental ℚ (aevalAeval x ρ A₁ / aevalAeval x ρ A₀) := by
  intro halg
  have h0 := derivation_vanishes_on_algebraic_derivations_and_differential_resultants δ halg
  have hfd : aevalAeval x ρ (polynomial_derivative f) + aevalAeval x ρ (derivative f) * δ ρ = 0 := by
    rw [← hchain, hf, derivation_vanishes_on_rationals_derivations_and_differential_resultants]
  have v_le_bound_expr : aevalAeval x ρ A₀ * δ (aevalAeval x ρ A₁) -
      aevalAeval x ρ A₁ * δ (aevalAeval x ρ A₀) = 0 := by
    by_cases boolean_component_weight : aevalAeval x ρ A₀ = 0
    · simp [boolean_component_weight]
    · rw [δ.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul] at h0
      exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero 2 (inv_ne_zero boolean_component_weight))
  rw [hchain A₁, hchain A₀] at v_le_bound_expr
  apply hW
  simp only [differential_resultant, differential_resultant_numerator, map_mul, map_sub]
  linear_combination aevalAeval x ρ (derivative f) * v_le_bound_expr -
    (aevalAeval x ρ A₀ * aevalAeval x ρ (derivative A₁) -
      aevalAeval x ρ A₁ * aevalAeval x ρ (derivative A₀)) * hfd

theorem aeval_C_polynomial_compat {K : Type} [Field K] [CharZero K] [Algebra E K] (c : ℚ[X]) :
    aeval (algebraMap E K (ι (C X))) c = algebraMap E K (ι (C c)) := by
  induction c using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, hp, hq]
    simp only [ι, map_add]
  | monomial n q =>
    rw [← C_mul_X_pow_eq_monomial]
    simp only [ι, map_mul, map_pow, aeval_X, aeval_C]
    congr 1
    exact (eq_ratCast ((algebraMap E K).comp ((algebraMap lie_adjoint_and_bilinear_forms E).comp (C.comp C))) q).symm

theorem aevalAeval_as_aeval_map {K : Type} [Field K] [CharZero K] [Algebra E K] (ρ : K) (g : lie_adjoint_and_bilinear_forms) :
    aevalAeval (algebraMap E K (ι (C X))) ρ g = aeval ρ (g.map poly_to_E_ring_hom) := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, Polynomial.map_add, hp, hq]
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial]
    simp only [map_mul, map_pow, aevalAeval_C, aevalAeval_Y, Polynomial.map_mul,
      Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X, aeval_C, aeval_X, aeval_C_polynomial_compat]
    rfl

theorem chain_property {K : Type} [Field K] [CharZero K] [Algebra E K] [Differential E] [Differential K]
    [DifferentialAlgebra E K]
    (hD : ∀ c : ℚ[X], Differential.deriv (ι (C c)) = ι (C (derivative c))) (ρ : K) (g : lie_adjoint_and_bilinear_forms) :
    Differential.deriv (aevalAeval (algebraMap E K (ι (C X))) ρ g) =
      aevalAeval (algebraMap E K (ι (C X))) ρ (polynomial_derivative g) +
        aevalAeval (algebraMap E K (ι (C X))) ρ (derivative g) * Differential.deriv ρ := by
  have hm : Differential.mapCoeffs (g.map poly_to_E_ring_hom) = (polynomial_derivative g).map poly_to_E_ring_hom := by
    ext1 n
    rw [Differential.coeff_mapCoeffs, coeff_map, coeff_map, coeff_derivative_commute]
    exact hD _
  rw [aevalAeval_as_aeval_map, aevalAeval_as_aeval_map, aevalAeval_as_aeval_map, Differential.deriv_aeval_eq, hm, derivative_map]

theorem wronskian_nonvanishing (f : lie_adjoint_and_bilinear_forms) (A : Fin 2 → lie_adjoint_and_bilinear_forms) (hd : 1 ≤ f.natDegree)
    (hA : LinearIndependent ℚ⟮ι f⟯ (fun i => ι (A i))) (D : Derivation ℚ E E)
    (h_valuation_bound_3 : ∀ g, D (ι g) * ι (derivative f) = ι (polynomial_derivative g * derivative f - derivative g * polynomial_derivative f))
    (mul_ineq : ∀ z, D z = 0 ↔ z ∈ ℚ⟮ι f⟯) : differential_resultant f (A 0) (A 1) ≠ 0 := by
  intro hW
  have hy : derivative f ≠ 0 := fun h => by
    have := derivative_eq_zero.mp h
    omega
  have hfy : ι (derivative f) ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective lie_adjoint_and_bilinear_forms E)).mpr hy
  have h0 : ι (A 0) ≠ 0 := hA.ne_zero 0
  have h' : (ι (A 0) * D (ι (A 1)) - ι (A 1) * D (ι (A 0))) * ι (derivative f) = 0 := by
    have h := congrArg ι hW
    have h1 := h_valuation_bound_3 (A 0)
    have h2 := h_valuation_bound_3 (A 1)
    simp only [differential_resultant, differential_resultant_numerator, ι, map_mul, map_sub, map_zero] at h h1 h2 ⊢
    linear_combination algebraMap lie_adjoint_and_bilinear_forms E (A 0) * h2 - algebraMap lie_adjoint_and_bilinear_forms E (A 1) * h1 + h
  have boolean_component_weight := (mul_eq_zero.mp h').resolve_right hfy
  have hD : D (ι (A 1) / ι (A 0)) = 0 := by
    rw [D.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul, boolean_component_weight, mul_zero]
  have hk := (mul_ineq _).mp hD
  have := Fintype.linearIndependent_iff.mp hA ![⟨_, hk⟩, -1] (by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, neg_smul, one_smul]
    rw [IntermediateField.smul_def]
    simp [div_mul_cancel₀ _ h0])
  simpa using this 1

theorem finite_bad_rationals (f Q : lie_adjoint_and_bilinear_forms) (hQ : Q ≠ 0) :
    {a : ℚ | ∃ p : E[X], Irreducible p ∧ p ∣ (f - C (C a)).map poly_to_E_ring_hom ∧
      p ∣ Q.map poly_to_E_ring_hom}.Finite := by
  classical
  have hinj : Function.Injective poly_to_E_ring_hom := (IsFractionRing.injective lie_adjoint_and_bilinear_forms E).comp C_injective
  have hQ' : Q.map poly_to_E_ring_hom ≠ 0 := (Polynomial.map_ne_zero_iff hinj).mpr hQ
  refine (((UniqueFactorizationMonoid.factors (Q.map poly_to_E_ring_hom)).toFinset.finite_toSet.biUnion
    (t := fun q => {a : ℚ | q ∣ (f - C (C a)).map poly_to_E_ring_hom}) fun q hq => ?_)).subset ?_
  · refine Set.Subsingleton.finite fun a ha b hb => ?_
    by_contra hab
    have hirr : Irreducible q :=
      UniqueFactorizationMonoid.irreducible_of_factor q (Multiset.mem_toFinset.mp hq)
    have hc : poly_to_E_ring_hom (C (b - a)) ≠ 0 :=
      (map_ne_zero_iff _ hinj).mpr (C_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm hab)))
    have hdvd : q ∣ C (poly_to_E_ring_hom (C (b - a))) := by
      have := dvd_sub ha hb
      convert this using 1
      simp only [Polynomial.map_sub, Polynomial.map_C, map_sub]
      ring
    exact hirr.not_isUnit (isUnit_of_dvd_unit hdvd (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc)))
  · rintro a ⟨p, hp, hpa, hpQ⟩
    obtain ⟨q, hq, hpq⟩ := UniqueFactorizationMonoid.exists_mem_factors_of_dvd hQ' hp hpQ
    exact Set.mem_biUnion (Multiset.mem_toFinset.mpr hq) (hpq.symm.dvd.trans hpa)

theorem aeval_mod_eq_aeval_when_root {K : Type} [Field K] [CharZero K] (x ρ : K) (g A : lie_adjoint_and_bilinear_forms)
    (h : aevalAeval x ρ g = 0) : aevalAeval x ρ (A %ₘ g) = aevalAeval x ρ A := by
  conv_rhs => rw [← modByMonic_add_div A g]
  rw [map_add, map_mul, h, zero_mul, add_zero]

end finite_shifts_chain

open finite_shifts_chain in
theorem aeval_mod_eq_aeval_when_root_bundle : finite_shifts_chain := by
  intro h_finite_dim h_intro_28 _ q_spec f A hm hd hc hA normalized_cross_term
  obtain ⟨D, -, h_valuation_bound_3, mul_ineq⟩ := h_finite_dim f hd hc
  have hW := wronskian_nonvanishing f A hd hA D h_valuation_bound_3 mul_ineq
  refine ((h_intro_28 f).union ((q_spec f (A 0) hm hd (normalized_cross_term 0)).union ((q_spec f (A 1) hm hd (normalized_cross_term 1)).union
    (finite_bad_rationals f _ hW)))).subset ?_
  intro a ha
  by_contra hn
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not, not_exists, not_and] at hn
  obtain ⟨hs, h0, h1, hp⟩ := hn
  apply ha
  have hgm : (f - C (C a)).Monic :=
    hm.sub_of_left ((degree_C_le).trans_lt (natDegree_pos_iff_degree_pos.mp (by omega)))
  have hgd : 0 < ((f - C (C a)).map poly_to_E_ring_hom).natDegree := by
    rw [hgm.natDegree_map, natDegree_sub_C]
    omega
  obtain ⟨p, pm_intertwining_2, hpi, hpd⟩ := exists_monic_irreducible_factor _ (not_isUnit_of_natDegree_pos _ hgd)
  have : Fact (Irreducible p) := ⟨hpi⟩
  have : Fact p.Monic := ⟨pm_intertwining_2⟩
  obtain ⟨δ, hδ⟩ := rat_derivation_restricts_to_int D
  let : Differential E := ⟨δ⟩
  have : CharZero (AdjoinRoot p) := charZero_of_injective_algebraMap (algebraMap E _).injective
  have hD : ∀ c : ℚ[X], Differential.deriv (ι (C c)) = ι (C (derivative c)) := by
    intro c
    change δ (ι (C c)) = _
    rw [hδ]
    have hy : derivative f ≠ 0 := fun h => by
      have := derivative_eq_zero.mp h
      omega
    have hfy : ι (derivative f) ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective lie_adjoint_and_bilinear_forms E)).mpr hy
    have h := h_valuation_bound_3 (C c)
    rw [derivative_of_constant_polynomial, derivative_C, zero_mul, sub_zero] at h
    simp only [ι, map_mul] at h hfy ⊢
    exact mul_right_cancel₀ hfy h
  have bounded_integral_power_and_root : ∀ g : lie_adjoint_and_bilinear_forms, aevalAeval (algebraMap E (AdjoinRoot p) (ι (C X))) (AdjoinRoot.root p) g =
      AdjoinRoot.mk p (g.map poly_to_E_ring_hom) := fun g => by rw [aevalAeval_as_aeval_map, AdjoinRoot.aeval_eq]
  have hg0 : aevalAeval (algebraMap E (AdjoinRoot p) (ι (C X))) (AdjoinRoot.root p)
      (f - C (C a)) = 0 := by
    rw [bounded_integral_power_and_root, AdjoinRoot.mk_eq_zero]
    exact hpd
  have bilinear_form_add_left_pointwise_product_bilinear_shift : aevalAeval (algebraMap E (AdjoinRoot p) (ι (C X))) (AdjoinRoot.root p) f = a := by
    rw [map_sub, sub_eq_zero, aevalAeval_C, aeval_C] at hg0
    rw [hg0]
    exact eq_ratCast _ a
  refine ⟨hs, _, _, h0, h1, AdjoinRoot p, inferInstance, inferInstance,
    algebraMap E (AdjoinRoot p) (ι (C X)), AdjoinRoot.root p, bilinear_form_add_left_pointwise_product_bilinear_shift, ?_⟩
  rw [aeval_mod_eq_aeval_when_root _ _ _ _ hg0, aeval_mod_eq_aeval_when_root _ _ _ _ hg0]
  refine transcendence_criterion_wronskian Differential.deriv _ _ f (A 0) (A 1) a bilinear_form_add_left_pointwise_product_bilinear_shift (chain_property hD _) ?_
  rw [bounded_integral_power_and_root, Ne, AdjoinRoot.mk_eq_zero]
  exact hp p hpi hpd

end bounded_height_framework.valid_construction.bivariate_transcendence_valuation
