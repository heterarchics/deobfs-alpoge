import Proofs.derivation_independence_valuation
import Proofs.valuation_integral_membership

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.derivations_valuations_frobenius.centralizing_element
open Polynomial IsLocalRing Matrix almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift almost_complex_lattice_automorphic.cell_lifting_data.T

theorem index_type_constructor {P A κ N : Type} [CommRing P] [CommRing A] [Field κ] [CommRing N] [IsDomain N] [IsIntegrallyClosed N]
    (ψ : P →+* A) (r : A →+* κ) (ρ : P →+* N) (l : N →+* κ) (hρ : Function.Surjective ρ) (hl : Function.Injective l)
    (e : l.comp ρ = r.comp ψ) (int : ψ.IsIntegral) (θ : A) (Q : P[X]) (map_int_poly_to_rat : Q.Monic) (q0 : Q.eval₂ ψ θ = 0)
    (d0 : r (Q.derivative.eval₂ ψ θ) ≠ 0) (gen : ∀ L : Subfield κ, (∀ U : P[X], r (U.eval₂ ψ θ) ∈ L) → ∀ y, y ∈ L)
    (b : κ) (hb : r.IsIntegralElem b) : ∃ c, r (Q.derivative.eval₂ ψ θ) * b = r c := by
  letI := l.toAlgebra
  have ae : ∀ (U : P[X]) (y : κ), aeval y (U.map ρ) = U.eval₂ (r.comp ψ) y := fun U y => by
    rw [aeval_def, eval₂_map, ← e]; rfl
  have ev : ∀ U : P[X], aeval (r θ) (U.map ρ) = r (U.eval₂ ψ θ) := fun U => by rw [ae, hom_eval₂]
  have ib : IsIntegral N b := by
    letI := ψ.toAlgebra
    letI := r.toAlgebra
    letI := (r.comp ψ).toAlgebra
    haveI : IsScalarTower P A κ := IsScalarTower.of_algebraMap_eq' rfl
    haveI : Algebra.IsIntegral P A := ⟨int⟩
    obtain ⟨U, a, k⟩ : IsIntegral P b := isIntegral_trans (A := A) b hb
    exact ⟨U.map ρ, a.map ρ, (ae U b).trans k⟩
  have k := separable_derivative_clears_integral_element hl (r θ) (Q.map ρ) (map_int_poly_to_rat.map ρ) (by rw [ev, q0, map_zero]) (by rwa [derivative_map, ev]) (fun y => by
    obtain ⟨u, hu, v, boolean_component_weight, k⟩ := Subfield.mem_closure_iff.1 (gen (Subfield.closure (Algebra.adjoin N {r θ} : Set κ))
      (fun U => Subfield.subset_closure (ev U ▸ aeval_mem_adjoin_singleton N (r θ))) y)
    have cl : Subring.closure (Algebra.adjoin N {r θ} : Set κ) ≤ (Algebra.adjoin N {r θ}).toSubring :=
      Subring.closure_le.2 fun _ => id
    by_cases v0 : v = 0
    · exact ⟨0, zero_mem _, 1, one_mem _, one_ne_zero, by rw [← k, v0, div_zero, zero_mul]⟩
    · exact ⟨u, cl hu, v, cl boolean_component_weight, v0, by rw [← k, div_mul_cancel₀ _ v0]⟩) b ib
  rw [Algebra.adjoin_singleton_eq_range_aeval, derivative_map, ev] at k
  obtain ⟨U, k⟩ := k
  obtain ⟨U, rfl⟩ := map_surjective ρ hρ U
  exact ⟨_, k.symm.trans (ev U)⟩

attribute [local instance] MvPolynomial.algebraMvPolynomial in
theorem p_adic_norm_formula {F R σ : Type} [Field F] [CommRing R] (O : ValuationSubring F) (φ : MvPolynomial σ F →+* R)
    (inj : Function.Injective φ) (G : MvPolynomial σ F) (h : (φ.comp (MvPolynomial.map O.subtype)).IsIntegralElem (φ G)) :
    ∃ G', MvPolynomial.map O.subtype G' = G := by
  obtain ⟨U, a, k⟩ := h
  rw [← hom_eval₂, map_eq_zero_iff _ inj] at k
  have i : IsIntegral (MvPolynomial σ O) G := ⟨U, a, k⟩
  rw [G.as_sum]
  refine sum_mem (S := (MvPolynomial.map O.subtype).range) fun n _ => ?_
  obtain ⟨c, e⟩ := IsIntegrallyClosed.isIntegral_iff.1 (MvPolynomial.isIntegral_iff_isIntegral_coeff.1 i n)
  exact ⟨MvPolynomial.monomial n c, by rw [MvPolynomial.map_monomial, ← e]; rfl⟩

variable {T : structure_equiv_lift}
theorem vanishing_sum {ι : Type} {j : ℕ} (t : Finset ι) (f : ι → T.R) (h : ∀ i ∈ t, T.cyclic_vector_property_cartan_subalgebra_spectral j (f i)) : T.cyclic_vector_property_cartan_subalgebra_spectral j (∑ i ∈ t, f i) :=
  fun s x => by simp only [map_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun i k => h i k s x
theorem int_cast_is_poly_of_degree_le (a : ℤ) {f : T.R} (h : T.cyclic_vector_property_cartan_subalgebra_spectral 1 f) : T.cyclic_vector_property_cartan_subalgebra_spectral 1 (a * f) := by
  simpa using mul_reverses_order (graded_component_zero_of_algebra_map (T := T) (a : algebraic_closure_Q_in_C)) h

theorem hom {σ : Type} (x : σ → T.R) (hx : ∀ i, T.cyclic_vector_property_cartan_subalgebra_spectral 1 (x i)) (θ : T.R) (hθ : T.cyclic_vector_property_cartan_subalgebra_spectral 1 θ)
    [IsIntegrallyClosed (Algebra.adjoin algebraic_closure_Q_in_C (Set.range x))] (i : IsIntegral (Algebra.adjoin algebraic_closure_Q_in_C (Set.range x)) θ) :
    T.cyclic_vector_property_cartan_subalgebra_spectral ((minpoly (Algebra.adjoin algebraic_closure_Q_in_C (Set.range x)) θ).natDegree - 1)
      (aeval θ (minpoly (Algebra.adjoin algebraic_closure_Q_in_C (Set.range x)) θ).derivative) := by
  have co : ∀ q ∈ Algebra.adjoin algebraic_closure_Q_in_C (Set.range x), ∀ j, (T.indicator_nnreal_module_map_teichmuller q).coeff j ∈ Algebra.adjoin algebraic_closure_Q_in_C (Set.range x) := fun q k => by
    induction k using Algebra.adjoin_induction with
    | mem y k =>
      obtain ⟨i, rfl⟩ := k
      intro j
      rw [graded_map_of_graded_component (hx i), coeff_monomial]
      split_ifs
      exacts [Algebra.subset_adjoin ⟨i, rfl⟩, zero_mem _]
    | algebraMap c =>
      intro j
      rw [graded_map_of_graded_component (graded_component_zero_of_algebra_map c), coeff_monomial]
      split_ifs
      exacts [Subalgebra.algebraMap_mem _ c, zero_mem _]
    | add a b _ _ ha hb => intro j; rw [map_add, coeff_add]; exact add_mem (ha j) (hb j)
    | mul a b _ _ ha hb => intro j; rw [map_mul, coeff_mul]; exact sum_mem fun n _ => mul_mem (ha _) (hb _)
  generalize Algebra.adjoin algebraic_closure_Q_in_C (Set.range x) = B at *
  have map_int_poly_to_rat := minpoly.monic i
  have q0 := minpoly.aeval B θ
  have basis_product := fun U => minpoly.IsIntegrallyClosed.degree_le_of_ne_zero (R := B) (s := θ) (p := U)
  generalize minpoly B θ = Q at *
  have nat_poly_bound_growth_bound_predicates : ∀ n, T.cyclic_vector_property_cartan_subalgebra_spectral n (θ ^ n) := fun n => by simpa using trace_power_mul_index hθ n
  let q : ℕ → B := fun n => ⟨_, co _ (Q.coeff n).2 (Q.natDegree - n)⟩
  rw [aeval_eq_sum_range, Finset.sum_range_succ, map_int_poly_to_rat.coeff_natDegree, one_smul] at q0
  have q_bracket_bound : ∑ n ∈ Finset.range Q.natDegree, q n • θ ^ n + θ ^ Q.natDegree = 0 := by
    have := congrArg (fun f => (T.indicator_nnreal_module_map_teichmuller f).coeff Q.natDegree) q0
    simp only [map_add, map_sum, coeff_add, finset_sum_coeff, map_zero, coeff_zero] at this
    rw [graded_map_of_graded_component (nat_poly_bound_growth_bound_predicates _), coeff_monomial, if_pos rfl] at this
    rw [← this]
    congr 1
    refine Finset.sum_congr rfl fun n k => ?_
    rw [Subalgebra.smul_def, Subalgebra.smul_def, smul_eq_mul, smul_eq_mul, map_mul, graded_map_of_graded_component (nat_poly_bound_growth_bound_predicates n)]
    conv_rhs => rw [← Nat.sub_add_cancel (Finset.mem_range.1 k).le, coeff_mul_monomial]
  have u0 : ∑ n ∈ Finset.range Q.natDegree, monomial n (Q.coeff n - q n) = 0 := by
    by_contra n0
    refine (basis_product _ n0 ?_).not_gt ?_
    · simp only [map_sum, aeval_monomial, ← Algebra.smul_def, sub_smul, Finset.sum_sub_distrib]
      rw [eq_neg_of_add_eq_zero_left q0, eq_neg_of_add_eq_zero_left q_bracket_bound, sub_self]
    · rw [degree_eq_natDegree map_int_poly_to_rat.ne_zero]
      refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun n k => ?_)
      exact (degree_monomial_le _ _).trans_lt (by exact_mod_cast Finset.mem_range.1 k)
  have dq : ∀ n, T.cyclic_vector_property_cartan_subalgebra_spectral (Q.natDegree - n) (Q.coeff n).1 := fun n => by
    rcases lt_trichotomy n Q.natDegree with k | k | k
    · have := congrArg (coeff · n) u0
      simp only [finset_sum_coeff, coeff_monomial, Finset.sum_ite_eq', Finset.mem_range, k, if_true, coeff_zero] at this
      rw [sub_eq_zero.1 this]
      exact graded_map_coeff_is_graded _ _
    · rw [k, map_int_poly_to_rat.coeff_natDegree, Nat.sub_self]; exact valuation_one_derivations_valuations_frobenius T
    · rw [coeff_eq_zero_of_natDegree_lt k]; exact zero_is_independent_derivations_valuations_frobenius T _
  rw [aeval_eq_sum_range]
  refine vanishing_sum _ _ fun n k => ?_
  have matrix_right_inverse := natDegree_derivative_le Q
  have matrix_left_inverse := Finset.mem_range.1 k
  have := mul_reverses_order (mul_reverses_order (dq (n + 1)) (graded_component_zero_of_algebra_map (T := T) ((n : algebraic_closure_Q_in_C) + 1))) (nat_poly_bound_growth_bound_predicates n)
  rw [show Q.natDegree - (n + 1) + 0 + n = Q.natDegree - 1 by omega] at this
  simpa [coeff_derivative, Subalgebra.smul_def] using this

theorem topology_transfer_across_embedding {m : T.main_structure_graded_algebra_evaluation_complex} {V : ValuationSubring ℂ} {a : m.A V ⊤} (h : a ∈ m.closure_transfer_across_spans V ⊤) :
    ∃ c ∈ maximalIdeal (V.comap (algebraMap algebraic_closure_Q_in_C ℂ)), ∃ b ∈ m.A V ⊤, a.1 = algebraMap algebraic_closure_Q_in_C T.R c.1 * b := by
  induction h using Submodule.span_induction with
  | mem a k =>
    obtain ⟨c, k, e⟩ := k
    exact ⟨⟨c, (V.valuation_le_one_iff _).1 k.le⟩, (ValuationSubring.valuation_lt_one_iff _ _).2 ((valuation_lt_one_iff_comap_valuation_lt_one V _ c).2 k), 1,
      one_mem _, by rw [e, mul_one]⟩
  | zero => exact ⟨0, zero_mem _, 0, zero_mem _, by simp⟩
  | add a a' _ _ ha ha' =>
    obtain ⟨c, k, b, hb, e⟩ := ha
    obtain ⟨c', k', b', hb', e'⟩ := ha'
    rcases ValuationRing.dvd_total c c' with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · exact ⟨c, k, b + algebraMap algebraic_closure_Q_in_C T.R t.1 * b', add_mem hb (mul_mem (m.coeq_mem_span t.2) hb'), by
        rw [Subring.coe_add, e, e', MulMemClass.coe_mul, map_mul]; ring⟩
    · exact ⟨c', k', algebraMap algebraic_closure_Q_in_C T.R t.1 * b + b', add_mem (mul_mem (m.coeq_mem_span t.2) hb) hb', by
        rw [Subring.coe_add, e, e', MulMemClass.coe_mul, map_mul]; ring⟩
  | smul t a _ ha =>
    obtain ⟨c, k, b, hb, e⟩ := ha
    exact ⟨c, k, t.1 * b, mul_mem t.2 hb, by rw [smul_eq_mul, Subring.coe_mul, e]; ring⟩

theorem box_sum_over_finite_set {m : T.main_structure_graded_algebra_evaluation_complex} {V : ValuationSubring ℂ} {σ : Type} [Finite σ] (x : σ → T.R) (xA : ∀ i, x i ∈ m.A V ⊤) (θ : m.A V ⊤)
    (inverse_map_roundtrip : AlgebraicIndependent algebraic_closure_Q_in_C x) [IsIntegrallyClosed (Algebra.adjoin algebraic_closure_Q_in_C (Set.range x))] (A₀ : Subring T.R)
    (le : ∀ S : Subring T.R, (∀ c : algebraic_closure_Q_in_C, (c : ℂ) ∈ V → algebraMap algebraic_closure_Q_in_C T.R c ∈ S) → (∀ i, x i ∈ S) → A₀ ≤ S)
    (gamma_in_level3_implies : ∀ i, IsIntegral A₀ (m.z i)) (integral_theta : IsIntegral A₀ θ.1) (hD : ∀ D : m.A V ⊤, D.1 = aeval θ.1 (minpoly A₀ θ.1).derivative →
      D ∉ m.closure_transfer_across_spans V ⊤ ∧ ∀ i, D.1 * m.z i ∈ Algebra.adjoin A₀ {θ.1}) {κ : Type} [Field κ] (r : m.A V ⊤ →+* κ) (hr : divisibility_structure r) :
    ∃ D' : m.A V ⊤, D'.1 = aeval θ.1 (minpoly (Algebra.adjoin algebraic_closure_Q_in_C (Set.range x)) θ.1).derivative ∧ r D' ≠ 0 ∧
      ∀ b, r.IsIntegralElem b → ∃ c : m.A V ⊤, r D' * b = r c := by
  let O := V.comap (algebraMap algebraic_closure_Q_in_C ℂ)
  let φ : MvPolynomial σ algebraic_closure_Q_in_C →+* T.R := (MvPolynomial.aeval x : MvPolynomial σ algebraic_closure_Q_in_C →ₐ[algebraic_closure_Q_in_C] T.R)
  have h_quotient_injective_2 : Function.Injective φ := inverse_map_roundtrip
  let φ' : MvPolynomial σ O →+* T.R := φ.comp (MvPolynomial.map O.subtype)
  have phi_succ_le_max : ∀ c : O, φ' (.C c) = algebraMap algebraic_closure_Q_in_C T.R c.1 := fun c => by simp [φ', φ]
  have h_phi_maps_x : ∀ i, φ' (.X i) = x i := fun i => by simp [φ', φ]
  have algebra_map_2 : ∀ G, φ' G ∈ m.A V ⊤ := fun G => by
    induction G using MvPolynomial.induction_on with
    | C c => exact phi_succ_le_max c ▸ m.coeq_mem_span c.2
    | add a b ha hb => exact map_add φ' a b ▸ add_mem ha hb
    | mul_X a i ha => rw [map_mul, h_phi_maps_x]; exact mul_mem ha (xA i)
  let ψ : MvPolynomial σ O →+* m.A V ⊤ := φ'.codRestrict _ algebra_map_2
  have alg_equiv_2 : ∀ U : (MvPolynomial σ O)[X], ∀ a : m.A V ⊤, (U.eval₂ ψ a).1 = U.eval₂ φ' a.1 := fun U a =>
    hom_eval₂ U ψ (m.A V ⊤).subtype a
  have l1 : A₀ ≤ φ'.range := le _ (fun c k => ⟨.C ⟨c, k⟩, phi_succ_le_max _⟩) fun i => ⟨_, h_phi_maps_x i⟩
  have p_lifts_to_ring : ∀ U : T.R[X], U.Monic → (∀ n, U.coeff n ∈ φ'.range) → ∃ U' : (MvPolynomial σ O)[X], U'.map φ' = U ∧ U'.Monic :=
    fun U a k => let ⟨U', e, _, b⟩ := lifts_and_natDegree_eq_and_monic ((lifts_iff_coeff_lifts (f := φ') U).2 k) a; ⟨U', e, b⟩
  have up : ∀ f, IsIntegral A₀ f → φ'.IsIntegralElem f := fun f ⟨U, a, k⟩ => by
    obtain ⟨U', e, b⟩ := p_lifts_to_ring (U.map A₀.subtype) (a.map _) fun n => by rw [coeff_map]; exact l1 (U.coeff n).2
    exact ⟨U', b, by rw [eval₂_eq_eval_map, e, eval_map]; exact k⟩
  have iA : ∀ f ∈ m.A V ⊤, φ'.IsIntegralElem f := by
    letI := φ'.toAlgebra
    exact m.infl_bound_via_A (S := (integralClosure (MvPolynomial σ O) T.R).toSubring)
      (fun c k => phi_succ_le_max ⟨c, k⟩ ▸ (isIntegral_algebraMap (x := (.C ⟨c, k⟩ : MvPolynomial σ O)))) fun i => up _ (gamma_in_level3_implies i)
  have psi_fintype : ψ.IsIntegral := fun a => let ⟨U, b, k⟩ := iA a.1 a.2; ⟨U, b, Subtype.ext ((alg_equiv_2 U a).trans k)⟩
  have t_is_divisible_by_p : ∀ f ∈ Algebra.adjoin algebraic_closure_Q_in_C (Set.range x), φ'.IsIntegralElem f → f ∈ φ'.range := fun f k i => by
    rw [Algebra.adjoin_range_eq_range_aeval] at k
    obtain ⟨G, rfl⟩ := k
    obtain ⟨G', rfl⟩ := p_adic_norm_formula O φ h_quotient_injective_2 G i
    exact ⟨G', rfl⟩
  have choice_q_H_pi_bound : A₀ ≤ (Algebra.adjoin algebraic_closure_Q_in_C (Set.range x)).toSubring :=
    le _ (fun c _ => Subalgebra.algebraMap_mem _ c) fun i => Algebra.subset_adjoin ⟨i, rfl⟩
  generalize Algebra.adjoin algebraic_closure_Q_in_C (Set.range x) = B at *
  let j : A₀ →+* B := A₀.subtype.codRestrict B fun a => choice_q_H_pi_bound a.2
  have j_sigma_mul_epsilon_sigma : (algebraMap B T.R).comp j = algebraMap A₀ T.R := rfl
  have theta_integral : IsIntegral B θ.1 := integral_theta.map_of_comp_eq j (.id _) rfl
  obtain ⟨H, hH⟩ := minpoly.isIntegrallyClosed_dvd theta_integral (p := (minpoly A₀ θ.1).map j)
    (by rw [aeval_def, eval₂_map, j_sigma_mul_epsilon_sigma]; exact minpoly.aeval A₀ θ.1)
  have map_int_poly_to_rat := minpoly.monic theta_integral
  have q0 := minpoly.aeval B θ.1
  have mp := minpoly.monic integral_theta
  generalize minpoly B θ.1 = Q at *
  generalize minpoly A₀ θ.1 = P at *
  have mul_height_exp_bound_algebraic_dependence_transfer_3 : H.Monic := map_int_poly_to_rat.of_mul_monic_left (hH ▸ mp.map j)
  have e1 : P.map (algebraMap A₀ T.R) = Q.map (algebraMap B T.R) * H.map (algebraMap B T.R) := by
    rw [← Polynomial.map_mul, ← hH, Polynomial.map_map, j_sigma_mul_epsilon_sigma]
  have lq : ∀ U : B[X], U.Monic → U.map (algebraMap B T.R) ∣ P.map (algebraMap A₀ T.R) →
      ∃ U' : (MvPolynomial σ O)[X], U'.map φ' = U.map (algebraMap B T.R) ∧ U'.Monic := fun U a k =>
    p_lifts_to_ring _ (a.map _) fun n => t_is_divisible_by_p _ (by rw [coeff_map]; exact (U.coeff n).2) (up _ (isIntegral_coeff_of_dvd P _ mp (a.map _) k n))
  obtain ⟨Q', eq, term_zxfnvj⟩ := lq Q map_int_poly_to_rat ⟨_, e1⟩
  obtain ⟨H', paired_weight_bracket_h_e_o, -⟩ := lq H mul_height_exp_bound_algebraic_dependence_transfer_3 ⟨_, e1.trans (mul_comm _ _)⟩
  have ae : ∀ {S : Type} [CommRing S] [Algebra S T.R] (U : S[X]), aeval θ.1 U = (U.map (algebraMap S T.R)).eval θ.1 :=
    fun U => by rw [aeval_def, eval_map]
  rw [ae] at q0
  obtain ⟨d0, mk_derivative_from_leibniz⟩ := hD ((Q'.derivative * H').eval₂ ψ θ) (by
    rw [alg_equiv_2, ae, eval₂_eq_eval_map, ← derivative_map, e1, Polynomial.map_mul, ← derivative_map, eq, paired_weight_bracket_h_e_o, derivative_mul, eval_add,
      eval_mul (p := Q.map _), q0, zero_mul, add_zero])
  have d1 : r ((Q'.derivative * H').eval₂ ψ θ) ≠ 0 := mt (hr.1 _).1 d0
  have d2 : r (Q'.derivative.eval₂ ψ θ) ≠ 0 := fun k => d1 (by rw [eval₂_mul, map_mul, k, zero_mul])
  let l₀ : ResidueField O →+* κ := Ideal.Quotient.lift _ (r.comp (ψ.comp MvPolynomial.C)) fun c k =>
    (hr.1 _).2 (main_structure_graded_algebra_evaluation_complex.valuation_lt_one_membership_valuation_integral_closure_galois ((valuation_lt_one_iff_comap_valuation_lt_one V _ c.1).1 ((O.valuation_lt_one_iff c).1 k)) _ (phi_succ_le_max c))
  let l : MvPolynomial σ (ResidueField O) →+* κ := MvPolynomial.eval₂Hom l₀ fun i => r (ψ (.X i))
  have poly_ring := MvPolynomial.map_surjective (σ := σ) (residue O) residue_surjective
  have e : l.comp (MvPolynomial.map (residue O)) = r.comp ψ := MvPolynomial.ringHom_ext
    (fun c => by simp only [l, RingHom.comp_apply, MvPolynomial.map_C, MvPolynomial.eval₂Hom_C]; rfl)
    fun i => by simp only [l, RingHom.comp_apply, MvPolynomial.map_X, MvPolynomial.eval₂Hom_X']
  have inverse_right_mul_eq_one := MvPolynomial.map_injective (σ := σ) O.subtype Subtype.val_injective
  have li : Function.Injective l := (injective_iff_map_eq_zero l).2 fun G k => by
    obtain ⟨G, rfl⟩ := poly_ring G
    obtain ⟨c, hc, b, hb, matrix_right_inverse⟩ := topology_transfer_across_embedding ((hr.1 (ψ G)).1 ((RingHom.congr_fun e G).symm.trans k))
    replace matrix_right_inverse : φ' G = algebraMap algebraic_closure_Q_in_C T.R c.1 * b := matrix_right_inverse
    by_cases c0 : c.1 = 0
    · have : G = 0 := (h_quotient_injective_2.comp inverse_right_mul_eq_one) (show φ' G = φ' 0 by rw [matrix_right_inverse, c0, map_zero, map_zero, zero_mul])
      rw [this, map_zero]
    have matrix_left_inverse : φ (.C c.1⁻¹ * MvPolynomial.map O.subtype G) = b := by
      rw [map_mul, show φ (MvPolynomial.map O.subtype G) = _ from matrix_right_inverse, show φ (.C c.1⁻¹) = algebraMap algebraic_closure_Q_in_C T.R c.1⁻¹ by simp [φ],
        ← mul_assoc, ← map_mul, inv_mul_cancel₀ c0, map_one, one_mul]
    obtain ⟨G', unit_shift_lemma⟩ := p_adic_norm_formula O φ h_quotient_injective_2 _ (matrix_left_inverse ▸ iA b hb)
    have : G = .C c * G' := (h_quotient_injective_2.comp inverse_right_mul_eq_one) (show φ' G = φ' _ by
      rw [map_mul, phi_succ_le_max, matrix_right_inverse, ← matrix_left_inverse, ← unit_shift_lemma]; rfl)
    rw [this, map_mul, MvPolynomial.map_C, (residue_eq_zero_iff c).2 hc, map_zero, zero_mul]
  refine ⟨Q'.derivative.eval₂ ψ θ, by rw [alg_equiv_2, ae, eval₂_eq_eval_map, ← derivative_map, ← derivative_map, eq], d2,
    index_type_constructor ψ r _ l poly_ring li e psi_fintype θ Q' term_zxfnvj (Subtype.ext (by rw [alg_equiv_2, eval₂_eq_eval_map, eq]; exact q0)) d2 fun L hL y => ?_⟩
  have s1 : ∀ f ∈ Algebra.adjoin A₀ {θ.1}, f ∈ (eval₂RingHom φ' θ.1).range := fun f k => by
    induction k using Algebra.adjoin_induction with
    | mem y k => exact ⟨X, (eval₂_X _ _).trans k.symm⟩
    | algebraMap c => exact let ⟨G, k⟩ := l1 c.2; ⟨C G, (eval₂_C _ _).trans k⟩
    | add a b _ _ ha hb => exact add_mem ha hb
    | mul a b _ _ ha hb => exact mul_mem ha hb
  have s2 : m.A V ⊤ ≤ (L.toSubring.comap r).map (m.A V ⊤).subtype := by
    refine m.infl_bound_via_A (fun c k => ⟨_, hL (C (.C ⟨c, k⟩)), (alg_equiv_2 _ _).trans ((eval₂_C _ _).trans (phi_succ_le_max _))⟩) fun i => ⟨one_point_measure_def m V i, ?_, rfl⟩
    obtain ⟨U, k⟩ := s1 _ (mk_derivative_from_leibniz i)
    have matrix_right_inverse : U.eval₂ ψ θ = (Q'.derivative * H').eval₂ ψ θ * one_point_measure_def m V i := Subtype.ext ((alg_equiv_2 _ _).trans k)
    have matrix_left_inverse := div_mem (hL U) (hL (Q'.derivative * H'))
    rwa [matrix_right_inverse, map_mul, mul_div_cancel_left₀ _ d1] at matrix_left_inverse
  have cancellation_mod_three : ∀ a, r a ∈ L := fun a => by
    obtain ⟨a', k, e⟩ := s2 a.2
    exact (Subtype.ext e : a' = a) ▸ k
  obtain ⟨a, a', rfl⟩ := hr.2 y
  exact div_mem (cancellation_mod_three a) (cancellation_mod_three a')

theorem valuation_lift_property_holds : valuation_lift_property := by
  intro T m K π s _
  by_cases h : ∃ K' V p, m.good_function_structure_probabilistic_independence_bounds V K' π s p
  swap
  · exact ⟨0, 0, zero_is_independent_derivations_valuations_frobenius T 0, fun K' V p _ _ g => (h ⟨K', V, p, g⟩).elim⟩
  obtain ⟨K₁, V₁, p₁, g₁⟩ := h
  let x := π.map (Int.cast : ℤ → T.R) *ᵥ m.z
  have inverse_map_roundtrip : AlgebraicIndependent algebraic_closure_Q_in_C x := g₁.partial_in_weierstrass.1
  haveI : IsIntegrallyClosed (Algebra.adjoin algebraic_closure_Q_in_C (Set.range x)) := IsIntegrallyClosed.of_equiv inverse_map_roundtrip.aevalEquiv.toRingEquiv
  have le : ∀ V K' (S : Subring T.R), (∀ c : algebraic_closure_Q_in_C, (c : ℂ) ∈ V → algebraMap algebraic_closure_Q_in_C T.R c ∈ S) → (∀ i, x i ∈ S) →
      Subring.closure ((T.ring_hom_agreement_on_vanishing_elements V K' : Set T.R) ∪ Set.range x) ≤ S := fun V K' S c z =>
    Subring.closure_le.2 (by rintro _ (⟨b, a, rfl⟩ | ⟨i, rfl⟩); exacts [c b a.1, z i])
  have integral_theta : ∀ S : Subring T.R, (∀ i, IsIntegral S (m.z i)) → IsIntegral S (∑ i, s i • m.z i) := fun S k =>
    sum_mem (S := integralClosure S T.R) fun i _ => zsmul_mem (k i) _
  refine ⟨_, _, hom x (fun i => vanishing_sum _ _ fun j _ => int_cast_is_poly_of_degree_le (π i j) (m.integer_matrix_one j)) (∑ i, s i • m.z i)
    (vanishing_sum _ _ fun j _ => zsmul_eq_mul (m.z j) (s j) ▸ int_cast_is_poly_of_degree_le (s j) (m.integer_matrix_one j)) ?_, fun K' V p _ _ g κ _ r hr => ?_⟩
  · have l := le V₁ K₁ (Algebra.adjoin algebraic_closure_Q_in_C (Set.range x)).toSubring (fun c _ => Subalgebra.algebraMap_mem _ c)
      fun i => Algebra.subset_adjoin ⟨i, rfl⟩
    exact (integral_theta _ g₁.partial_in_weierstrass.2.1).map_of_comp_eq ((Subring.subtype _).codRestrict _ fun a => l a.2) (.id _) rfl
  · exact box_sum_over_finite_set x (fun i => sum_mem fun j _ => mul_mem (intCast_mem _ (π i j)) (m.z_in_A_V_K V j))
      ⟨_, sum_mem fun i _ => zsmul_mem (m.z_in_A_V_K V i) (s i)⟩ inverse_map_roundtrip _ (le V K') g.partial_in_weierstrass.2.1 (integral_theta _ g.partial_in_weierstrass.2.1) g.partial_in_weierstrass.2.2 r hr

theorem computable_cond : bounded_degree_integrality := valuation_lift_implies_main valuation_lift_property_holds

end almost_complex_lattice_automorphic.derivations_valuations_frobenius.centralizing_element
