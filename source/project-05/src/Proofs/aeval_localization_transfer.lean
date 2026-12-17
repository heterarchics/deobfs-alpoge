module
public import Proofs.bivariate_poly_bijection

@[expose] public section

noncomputable section
namespace bounded_height_framework.valid_construction.bivariate_transcendence_valuation
open Polynomial

namespace integral_unital_tuple
universe u

theorem ring_hom_commutes_with_aeval_aeval_ring_hom_localization {B : Type*} [CommRing B] [Algebra ℚ B] (φ : lie_adjoint_and_bilinear_forms →+* B) (h : lie_adjoint_and_bilinear_forms) :
    φ h = aevalAeval (φ (C X)) (φ X) h := by
  have : φ.toRatAlgHom = aevalAeval (φ (C X)) (φ X) := by
    rw [← (aevalAevalEquiv ℚ B).apply_symm_apply φ.toRatAlgHom]
    rfl
  exact congrArg (fun g : lie_adjoint_and_bilinear_forms →ₐ[ℚ] B => g h) this

theorem aeval_alg_hom_compat {B B' : Type*} [CommRing B] [CommRing B'] [Algebra ℚ B] [Algebra ℚ B']
    (φ : B →+* B') (v c : B) (Φ : lie_adjoint_and_bilinear_forms) : φ (aevalAeval v c Φ) = aevalAeval (φ v) (φ c) Φ := by
  have := ring_hom_commutes_with_aeval_aeval_ring_hom_localization (φ.comp (aevalAeval v c : lie_adjoint_and_bilinear_forms →ₐ[ℚ] B).toRingHom) Φ
  simpa [aevalAeval_X] using this

theorem module_end_int_poly_commute {B B' : Type*} [CommRing B] [CommRing B'] [Algebra ℚ B] [Algebra ℚ B']
    (φ : B →+* B') (v : B) (p : ℚ[X]) : φ (aeval v p) = aeval (φ v) p := by
  simpa [aevalAeval_C] using aeval_alg_hom_compat φ v 0 (C p)

theorem aevalAeval_as_aeval_map (h : lie_adjoint_and_bilinear_forms) (z : ℚ × ℚ) : ev h z = aevalAeval z.1 z.2 h := by
  rw [coe_aevalAeval_eq_evalEval]; rfl

theorem transcendental_mobius_transform {L : Type*} [Field L] [Algebra ℚ L] {w : L} (hw : Transcendental ℚ w)
    {a b : ℚ} (hab : a ≠ b) : Transcendental ℚ ((w - a) / (w - b)) := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ L).injective
  have hq : ∀ q : ℚ, IsAlgebraic ℚ (q : L) := fun q => by
    simpa using isAlgebraic_algebraMap (R := ℚ) (A := L) q
  have hb : w - b ≠ 0 := fun h => hw (by rw [sub_eq_zero.1 h]; exact hq b)
  intro hu
  have hu1 : (w - a) / (w - b) - 1 ≠ 0 := by
    rw [div_sub_one hb, div_ne_zero_iff]
    exact ⟨by rw [sub_sub_sub_cancel_left, sub_ne_zero, Ne, Rat.cast_inj]; exact hab.symm, hb⟩
  have key : w = (b * ((w - a) / (w - b)) - a) / ((w - a) / (w - b) - 1) := by
    rw [eq_div_iff hu1]; field_simp; ring
  rw [← mem_algebraicClosure_iff] at hu
  apply hw
  rw [key, ← mem_algebraicClosure_iff]
  have hqm : ∀ q : ℚ, (q : L) ∈ algebraicClosure ℚ L := fun q => mem_algebraicClosure_iff.2 (hq q)
  exact div_mem (sub_mem (mul_mem (hqm b) hu) (hqm a)) (sub_mem hu (one_mem _))

theorem localization_away_lift_inverse {D F : Type*} [CommRing D] [Field F] (s : D) (g : D →+* F)
    (hg : IsUnit (g s)) :
    IsLocalization.Away.lift (S := Localization.Away s) s hg (IsLocalization.Away.invSelf s) =
      (g s)⁻¹ := by
  have := congrArg (IsLocalization.Away.lift (S := Localization.Away s) s hg)
    (IsLocalization.Away.mul_invSelf (S := Localization.Away s) s)
  rw [map_mul, map_one, IsLocalization.Away.lift_eq] at this
  exact eq_inv_of_mul_eq_one_right this

theorem existence_of_compatible_localization {D K : Type u} [CommRing D] [Algebra ℚ D] [Field K]
    (ι : D →+* K) (hι : Function.Injective ι) (e : D →+* ℚ) (s : D) (hs : e s ≠ 0) :
    ∃ (O : Type u) (_ : CommRing O) (_ : Algebra ℚ O) (j : O →+* K) (ε : O →+* ℚ) (g : D →+* O)
      (σ : O), Function.Injective j ∧ (∀ r, j (g r) = ι r) ∧ (∀ r, ε (g r) = e r) ∧
      j σ = (ι s)⁻¹ ∧ ε σ = (e s)⁻¹ := by
  have hs0 : s ≠ 0 := fun h => hs (by rw [h, map_zero])
  have iota_sum_eq_j_pow : IsUnit (ι s) := (map_ne_zero_iff ι hι |>.2 hs0).isUnit
  let j := IsLocalization.Away.lift (S := Localization.Away s) s iota_sum_eq_j_pow
  let ε := IsLocalization.Away.lift (S := Localization.Away s) s hs.isUnit
  refine ⟨Localization.Away s, inferInstance, inferInstance, j, ε, algebraMap D _,
    IsLocalization.Away.invSelf s, ?_, IsLocalization.Away.lift_eq s iota_sum_eq_j_pow,
    IsLocalization.Away.lift_eq s hs.isUnit, localization_away_lift_inverse s ι iota_sum_eq_j_pow,
    localization_away_lift_inverse s e hs.isUnit⟩
  refine (IsLocalization.lift_injective_iff _).2 fun r r' => ⟨fun h => ?_, fun h => ?_⟩
  · simpa [j, IsLocalization.Away.lift_eq] using congrArg j h
  · rw [hι h]

theorem factor_out_Xi_power (Φ : lie_adjoint_and_bilinear_forms) (hΦ : Φ ≠ 0) :
    ∃ (k : ℕ) (Ψ : lie_adjoint_and_bilinear_forms), Φ = C (X ^ k) * Ψ ∧ Ψ.map (evalRingHom 0) ≠ 0 := by
  obtain ⟨r, hr, hrX⟩ := Φ.content.exists_eq_pow_rootMultiplicity_mul_and_not_dvd
    (by rwa [Ne, content_eq_zero_iff]) 0
  refine ⟨rootMultiplicity 0 Φ.content, C r * Φ.primPart, ?_, ?_⟩
  · conv_lhs => rw [Φ.eq_C_content_mul_primPart, hr]
    simp [mul_assoc]
  · intro h0
    have hr0 : r.eval 0 ≠ 0 := by
      rwa [map_zero, sub_zero, X_dvd_iff, coeff_zero_eq_eval_zero] at hrX
    have h1 : Φ.primPart.map (evalRingHom 0) = 0 := by
      rw [Polynomial.map_mul, map_C, mul_eq_zero] at h0
      simpa [hr0] using h0
    have hdvd : C X ∣ Φ.primPart := (C_dvd_iff_dvd_coeff _ _).2 fun i => by
      rw [X_dvd_iff, coeff_zero_eq_eval_zero]
      simpa using congrArg (coeff · i) h1
    exact not_isUnit_X (Φ.isPrimitive_primPart _ hdvd)

theorem algebraic_element_satisfies_monic_poly {L : Type*} [Field L] [Algebra ℚ L] (u θ : L) (Φ : lie_adjoint_and_bilinear_forms) (hΦ : Φ ≠ 0)
    (h : aevalAeval u θ Φ = 0) : ∃ d : ℚ[X], d ≠ 0 ∧ ∃ R : lie_adjoint_and_bilinear_forms, R.Monic ∧ Irreducible R ∧
      1 ≤ R.natDegree ∧ aevalAeval u (θ * aeval u d) R = 0 ∧
      (R.natDegree = 1 → ∃ n : ℚ[X], θ * aeval u d = aeval u n) := by
  let _ : Algebra ℚ[X] L := (aeval u).toRingHom.toAlgebra
  have is_unit_preserved_under_ring_map : ∀ p : ℚ[X], algebraMap ℚ[X] L p = aeval u p := fun _ => rfl
  have heval : ∀ (t : L) (Ψ : lie_adjoint_and_bilinear_forms), aevalAeval u t Ψ = Polynomial.aeval t Ψ := by
    intro t Ψ
    induction Ψ using Polynomial.induction_on with
    | C p => simp [is_unit_preserved_under_ring_map]
    | add p q hp hq => rw [map_add, map_add, hp, hq]
    | monomial n p ih => simp [is_unit_preserved_under_ring_map, pow_succ]
  have halg : IsAlgebraic ℚ[X] θ := ⟨Φ, hΦ, (heval θ Φ) ▸ h⟩
  obtain ⟨d, hd, hint⟩ := halg.exists_integral_multiple
  have hθ : d • θ = θ * aeval u d := by rw [Algebra.smul_def, is_unit_preserved_under_ring_map, mul_comm]
  rw [hθ] at hint
  refine ⟨d, hd, minpoly ℚ[X] _, minpoly.monic hint, minpoly.irreducible hint,
    minpoly.natDegree_pos hint, by rw [heval]; exact minpoly.aeval _ _, fun h1 => ?_⟩
  have := minpoly.aeval ℚ[X] (θ * aeval u d)
  rw [(minpoly.monic hint).eq_X_add_C h1] at this
  refine ⟨-(minpoly ℚ[X] (θ * aeval u d)).coeff 0, ?_⟩
  simp only [map_add, aeval_X, aeval_C, is_unit_preserved_under_ring_map, map_neg] at this ⊢
  linear_combination this

theorem aeval_equiv_mvpolynomial_symm {L : Type*} [CommRing L] [Algebra ℚ L] (v c : L)
    (M : MvPolynomial (Fin 2) ℚ) :
    aevalAeval v c ((Bivariate.equivMvPolynomial ℚ).symm M) = MvPolynomial.aeval ![v, c] M := by
  have : (aevalAeval v c).comp
      ((Bivariate.equivMvPolynomial ℚ).symm : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] lie_adjoint_and_bilinear_forms)
      = MvPolynomial.aeval ![v, c] := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp
  exact congrArg (fun g : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] L => g M) this

theorem nonzero_aeval_implies_not_alg_indep {L : Type*} [CommRing L] [Algebra ℚ L] (v c : L) (Φ : lie_adjoint_and_bilinear_forms)
    (hΦ : Φ ≠ 0) (h : aevalAeval v c Φ = 0) : ¬ AlgebraicIndependent ℚ ![v, c] := by
  intro hind
  rw [algebraicIndependent_iff] at hind
  have := hind (Bivariate.equivMvPolynomial ℚ Φ)
    (by rw [← aeval_equiv_mvpolynomial_symm, AlgEquiv.symm_apply_apply, h])
  exact hΦ (by simpa using this)

theorem algebraic_element_satisfies_polynomial {L : Type*} [Field L] [Algebra ℚ L] (x y : L) (G : lie_adjoint_and_bilinear_forms) (hG : G ≠ 0)
    (hxy : aevalAeval x y G = 0)
    (hgen : ∀ k : L, ∃ p q : lie_adjoint_and_bilinear_forms, aevalAeval x y q ≠ 0 ∧ k * aevalAeval x y q = aevalAeval x y p)
    (v c : L) : ∃ Φ : lie_adjoint_and_bilinear_forms, Φ ≠ 0 ∧ aevalAeval v c Φ = 0 := by
  classical
  set S := Algebra.adjoin ℚ ({x, y} : Set L)
  have hmem : ∀ q : lie_adjoint_and_bilinear_forms, aevalAeval x y q ∈ S := fun q => by
    have hx : x ∈ S := Algebra.subset_adjoin (by simp)
    have hy : y ∈ S := Algebra.subset_adjoin (by simp)
    have : aevalAeval x y q = (S.val : S →+* L) (aevalAeval ⟨x, hx⟩ ⟨y, hy⟩ q) :=
      (aeval_alg_hom_compat (S.val : S →+* L) ⟨x, hx⟩ ⟨y, hy⟩ q).symm
    rw [this]
    exact Subtype.prop _
  have : Algebra.IsAlgebraic S L := ⟨fun k => by
    obtain ⟨p, q, hq, hk⟩ := hgen k
    refine ⟨C ⟨_, hmem q⟩ * X - C ⟨_, hmem p⟩, fun h0 => hq ?_, ?_⟩
    · have := congrArg (coeff · 1) h0
      simpa using congrArg Subtype.val this
    · rw [map_sub, map_mul, aeval_C, aeval_C, aeval_X]
      change aevalAeval x y q * k - aevalAeval x y p = 0
      rw [← hk, mul_comm, sub_self]⟩
  have : FaithfulSMul ℚ L :=
    (faithfulSMul_iff_algebraMap_injective ℚ L).mpr (algebraMap ℚ L).injective
  obtain ⟨t, height_one_spectrum_of_maximal, ht⟩ := exists_isTranscendenceBasis_subset (R := ℚ) ({x, y} : Set L)
  by_contra kernel_nonzero
  push Not at kernel_nonzero
  have hind : AlgebraicIndependent ℚ ![v, c] := by
    rw [algebraicIndependent_iff]
    intro M hM
    by_contra omega1_relation
    exact kernel_nonzero _ (fun h => omega1_relation ((Bivariate.equivMvPolynomial ℚ).symm.injective
      (h.trans (map_zero _).symm))) (by rw [aeval_equiv_mvpolynomial_symm, hM])
  have h2 : (2 : Cardinal) ≤ Cardinal.mk t := by
    have := hind.lift_cardinalMk_le_trdeg
    rw [ht.cardinalMk_eq_trdeg]
    simpa using this
  obtain ⟨a, b, hab⟩ := Cardinal.two_le_iff.1 h2
  have alg_indep_pair : AlgebraicIndependent ℚ ![a.1, b.1] := by
    have := ht.1.comp ![a, b] (by
      intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [eq_comm])
    convert this using 1
    ext i; fin_cases i <;> rfl
  have ha := height_one_spectrum_of_maximal a.2
  have hb := height_one_spectrum_of_maximal b.2
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact hab (Subtype.ext (ha.trans hb.symm))
  · rw [ha, hb] at alg_indep_pair
    exact nonzero_aeval_implies_not_alg_indep x y G hG hxy alg_indep_pair
  · rw [ha, hb] at alg_indep_pair
    refine nonzero_aeval_implies_not_alg_indep y x (Bivariate.swap G) (by simpa using hG) ?_ alg_indep_pair
    rw [Bivariate.aevalAeval_swap, hxy]
  · exact hab (Subtype.ext (ha.trans hb.symm))

theorem ev_sub_const (h : lie_adjoint_and_bilinear_forms) (q : ℚ) (z : ℚ × ℚ) : ev (h - C (C q)) z = ev h z - q := by
  simp [ev]

theorem eval_eval_map_eval_ring_hom (x t : ℚ) (Ψ : lie_adjoint_and_bilinear_forms) :
    Ψ.evalEval x t = (Ψ.map (evalRingHom x)).eval t := by
  induction Ψ using Polynomial.induction_on with
  | C p => simp [evalEval_C]
  | add p q hp hq => simp [hp, hq]
  | monomial n p ih => simp [evalEval_C, pow_succ]

end integral_unital_tuple

open integral_unital_tuple in
theorem primitive_element_existence_statement : integral_unital_tuple := by
  intro f G a b hG hab
  classical
  have : IsDomain (AdjoinRoot G) := AdjoinRoot.isDomain_of_prime hG.prime
  let A := AdjoinRoot G
  let K := FractionRing A
  let ι : lie_adjoint_and_bilinear_forms →+* K := (algebraMap A K).comp (AdjoinRoot.mk G)
  have hAK : Function.Injective (algebraMap A K) := IsFractionRing.injective A K
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  set x : K := ι (C X) with hx
  set y : K := ι X with hy
  set w : K := ι f with hw
  have hι : ∀ h, ι h = aevalAeval x y h := fun h => ring_hom_commutes_with_aeval_aeval_ring_hom_localization ι h
  have iota_inverse_cancel : ∀ q : ℚ, ι (C (C q)) = q := fun q => by
    rw [hι]; simp
  have hT : ∀ v c : K, ∃ Φ : lie_adjoint_and_bilinear_forms, Φ ≠ 0 ∧ aevalAeval v c Φ = 0 := by
    refine algebraic_element_satisfies_polynomial x y G hG.ne_zero ?_ ?_
    · rw [← hι]
      change algebraMap A K (AdjoinRoot.mk G G) = 0
      rw [AdjoinRoot.mk_self, map_zero]
    · intro k
      obtain ⟨⟨a', s', hs'⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors A) k
      obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective a'
      obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective s'
      refine ⟨p, q, ?_, ?_⟩
      · rw [← hι]; exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hs'
      · rw [← hι, ← hι]; exact IsLocalization.mk'_spec K _ _
  by_cases hwa : IsAlgebraic ℚ w
  · left
    obtain ⟨p, hp, h_submodule_pow_le⟩ := hwa
    refine (Polynomial.finite_setOfPred_isRoot hp).subset ?_
    rintro _ ⟨z, hz, rfl⟩
    have h1 : aeval (AdjoinRoot.mk G f) p = 0 :=
      hAK (by rw [map_zero, module_end_int_poly_commute]; exact h_submodule_pow_le)
    have h2 := congrArg (AdjoinRoot.evalEval (show G.evalEval z.1 z.2 = 0 from hz)) h1
    rw [module_end_int_poly_commute, AdjoinRoot.evalEval_mk, map_zero] at h2
    simpa [ev] using h2
  have h_w_mem_t : Transcendental ℚ w := hwa
  set u : K := (w - a) / (w - b) with hu
  have hu_basis : Transcendental ℚ u := transcendental_mobius_transform h_w_mem_t hab
  have transfer : ∀ z : ℚ × ℚ, ev G z = 0 → ∀ (p s g : lie_adjoint_and_bilinear_forms) (d : ℚ[X]) (R : lie_adjoint_and_bilinear_forms), ev s z ≠ 0 →
      aevalAeval (ι p / ι s) (ι g * aeval (ι p / ι s) d) R = 0 →
      aevalAeval (ev p z / ev s z) (ev g z * aeval (ev p z / ev s z) d) R = 0 := by
    intro z hz p s g d R hs h
    let e := AdjoinRoot.evalEval (show G.evalEval z.1 z.2 = 0 from hz)
    have he : ∀ h, e (AdjoinRoot.mk G h) = ev h z := fun h => AdjoinRoot.evalEval_mk _ h
    obtain ⟨O, _, _, j, ε, g', σ, hj, h_partition_prop, inv_g_le_eps, h_sigma_prop_2, h_eps_le_sigma⟩ :=
      existence_of_compatible_localization (algebraMap A K) hAK e (AdjoinRoot.mk G s) (by rwa [he])
    have h_mem_p : j (g' (AdjoinRoot.mk G p)) * j σ = ι p / ι s := by
      simp [h_partition_prop, h_sigma_prop_2, div_eq_mul_inv, ι]
    have h_epsilon_bound_3 : ε (g' (AdjoinRoot.mk G p)) * ε σ = ev p z / ev s z := by
      simp [inv_g_le_eps, h_eps_le_sigma, he, div_eq_mul_inv]
    have h0 : aevalAeval (g' (AdjoinRoot.mk G p) * σ)
        (g' (AdjoinRoot.mk G g) * aeval (g' (AdjoinRoot.mk G p) * σ) d) R = 0 :=
      hj (by simp only [aeval_alg_hom_compat, map_zero, map_mul, module_end_int_poly_commute]; rw [h_mem_p, h_partition_prop]; exact h)
    have := congrArg ε h0
    simp only [aeval_alg_hom_compat, map_zero, map_mul, module_end_int_poly_commute] at this
    rwa [h_epsilon_bound_3, inv_g_le_eps, he] at this
  have case3 : ∀ (g : lie_adjoint_and_bilinear_forms) (d : ℚ[X]) (R : lie_adjoint_and_bilinear_forms), aevalAeval u (ι g * aeval u d) R = 0 →
      {z : ℚ × ℚ | ev G z = 0 ∧ ∀ θ, R.evalEval ((ev f z - a) / (ev f z - b)) θ ≠ 0} ⊆
        {z | ev G z = 0 ∧ ev f z = b} := by
    rintro g d R hR z ⟨hz, hθ⟩
    refine ⟨hz, by_contra fun hb => ?_⟩
    have := transfer z hz (f - C (C a)) (f - C (C b)) g d R
      (by rw [ev_sub_const]; exact sub_ne_zero.2 hb) (by rw [map_sub, map_sub, iota_inverse_cancel, iota_inverse_cancel]; exact hR)
    rw [ev_sub_const, ev_sub_const, coe_aevalAeval_eq_evalEval] at this
    exact hθ _ this
  have hfin : {z : ℚ × ℚ | ev G z = 0 ∧ ev f z = b}.Finite := by
    have h_intro_63 : Transcendental ℚ ((w - b) / (w - a)) := transcendental_mobius_transform h_w_mem_t hab.symm
    have cons_le_sum_pairs : (w - b) / (w - a) ≠ 0 := fun h => h_intro_63 (by rw [h]; exact isAlgebraic_zero)
    have key : ∀ g : lie_adjoint_and_bilinear_forms, ∃ S : Set ℚ, S.Finite ∧ ∀ z, ev G z = 0 → ev f z = b → ev g z ∈ S := by
      intro g
      obtain ⟨Φ, hΦ, orthogonality_sum⟩ := hT ((w - b) / (w - a)) (ι g)
      obtain ⟨k, Ψ, rfl, hΨ⟩ := factor_out_Xi_power Φ hΦ
      refine ⟨{t | IsRoot (Ψ.map (evalRingHom 0)) t}, finite_setOfPred_isRoot hΨ,
        fun z hz hfz => ?_⟩
      rw [map_mul, aevalAeval_C, map_pow, aeval_X, mul_eq_zero] at orthogonality_sum
      have h_aeval_psi_eq_ev := orthogonality_sum.resolve_left (pow_ne_zero _ cons_le_sum_pairs)
      have := transfer z hz (f - C (C b)) (f - C (C a)) g 1 Ψ
        (by rw [ev_sub_const, hfz]; exact sub_ne_zero.2 hab.symm)
        (by rw [map_sub, map_sub, iota_inverse_cancel, iota_inverse_cancel, map_one, mul_one]; exact h_aeval_psi_eq_ev)
      rw [ev_sub_const, ev_sub_const, hfz, sub_self, zero_div, map_one, mul_one,
        coe_aevalAeval_eq_evalEval, eval_eval_map_eval_ring_hom] at this
      exact this
    obtain ⟨S₁, hS₁, h₁⟩ := key (C X)
    obtain ⟨S₂, hS₂, h₂⟩ := key X
    refine (hS₁.prod hS₂).subset fun z ⟨hz, hfz⟩ => ⟨?_, ?_⟩
    · simpa [ev, evalEval_C] using h₁ z hz hfz
    · simpa [ev] using h₂ z hz hfz
  obtain ⟨power_series_var, h_diff_at, ht_witness_2⟩ := hT u x
  obtain ⟨standard_derivative_on_ratfunc, hdx, Rx, h_annihilator_property, annihilator_cond, h_annihilator_witness, h_config_exists, h_annihilator_exists⟩ := algebraic_element_satisfies_monic_poly u x power_series_var h_diff_at ht_witness_2
  obtain ⟨power_series_y, phi_x_none_eq, ht_witness_3⟩ := hT u y
  obtain ⟨vanishing_on_invertible_R_matrices, hdy, sign_stabilization_ackermann_bounds, hankel_det_nonzero, annihilator_witness, monic_annihilator_exists, r_eq_aeval_ratio, h_last_component_15⟩ := algebraic_element_satisfies_monic_poly u y power_series_y phi_x_none_eq ht_witness_3
  by_cases h_d2_x_zero : 2 ≤ Rx.natDegree
  · exact Or.inr (Or.inr ⟨Rx, h_annihilator_property, annihilator_cond, h_d2_x_zero, hfin.subset (case3 (C X) standard_derivative_on_ratfunc Rx h_config_exists)⟩)
  by_cases h_two_y_is_unit : 2 ≤ sign_stabilization_ackermann_bounds.natDegree
  · exact Or.inr (Or.inr ⟨sign_stabilization_ackermann_bounds, hankel_det_nonzero, annihilator_witness, h_two_y_is_unit, hfin.subset (case3 X vanishing_on_invertible_R_matrices sign_stabilization_ackermann_bounds r_eq_aeval_ratio)⟩)
  obtain ⟨iterate_99, hnx⟩ := h_annihilator_exists (by omega)
  obtain ⟨ny, hny⟩ := h_last_component_15 (by omega)
  right; left
  have hinj : Function.Injective (aeval u : ℚ[X] →ₐ[ℚ] K) := transcendental_iff_injective.1 hu_basis
  have kernel_nonzero : ∀ p : ℚ[X], p ≠ 0 → aeval u p ≠ 0 :=
    fun p hp h => hp (hinj (h.trans (map_zero _).symm))
  have hwb : w - b ≠ 0 := fun h => h_w_mem_t (by
    rw [sub_eq_zero.1 h]; simpa using isAlgebraic_algebraMap (R := ℚ) (A := K) b)
  have hu1 : u - 1 ≠ 0 := by
    rw [hu, div_sub_one hwb, div_ne_zero_iff]
    exact ⟨by rw [sub_sub_sub_cancel_left, sub_ne_zero, Ne, Rat.cast_inj]; exact hab.symm, hwb⟩
  have hwu : w * (u - 1) = u * b - a := by
    have key : u * (w - b) = w - a := div_mul_cancel₀ _ hwb
    linear_combination key
  have embed_extended_into_augmented : ∀ t : ℚ, standard_derivative_on_ratfunc.eval t ≠ 0 → vanishing_on_invertible_R_matrices.eval t ≠ 0 → t ≠ 1 →
      ∃ z : ℚ × ℚ, ev G z = 0 ∧ ev f z * (t - 1) = t * b - a := by
    intro t hxt specialization_transfer_preservation_polynomial_evaluation_and_n height_eq_one_when_in_ring
    obtain ⟨O, _, _, j, ε, g', σ, hj, h_partition_prop, inv_g_le_eps, h_sigma_prop_2, h_eps_le_sigma⟩ :=
      existence_of_compatible_localization (aeval u : ℚ[X] →ₐ[ℚ] K).toRingHom
      hinj (evalRingHom t) (standard_derivative_on_ratfunc * vanishing_on_invertible_R_matrices * (X - 1)) (by simp [hxt, specialization_transfer_preservation_polynomial_evaluation_and_n, sub_ne_zero.2 height_eq_one_when_in_ring])
    have j_eq_x : j (g' (iterate_99 * vanishing_on_invertible_R_matrices * (X - 1)) * σ) = x := by
      rw [map_mul, h_sigma_prop_2, h_partition_prop]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, map_sub, aeval_X, map_one,
        ← hnx]
      rw [show x * aeval u standard_derivative_on_ratfunc * aeval u vanishing_on_invertible_R_matrices * (u - 1) = x * (aeval u standard_derivative_on_ratfunc * aeval u vanishing_on_invertible_R_matrices * (u - 1))
        by ring]
      exact mul_inv_cancel_right₀ (mul_ne_zero (mul_ne_zero (kernel_nonzero standard_derivative_on_ratfunc hdx) (kernel_nonzero vanishing_on_invertible_R_matrices hdy)) hu1) x
    have h_im_le_flatness : j (g' (ny * standard_derivative_on_ratfunc * (X - 1)) * σ) = y := by
      rw [map_mul, h_sigma_prop_2, h_partition_prop]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, map_sub, aeval_X, map_one,
        ← hny]
      rw [show y * aeval u vanishing_on_invertible_R_matrices * aeval u standard_derivative_on_ratfunc * (u - 1) = y * (aeval u standard_derivative_on_ratfunc * aeval u vanishing_on_invertible_R_matrices * (u - 1))
        by ring]
      exact mul_inv_cancel_right₀ (mul_ne_zero (mul_ne_zero (kernel_nonzero standard_derivative_on_ratfunc hdx) (kernel_nonzero vanishing_on_invertible_R_matrices hdy)) hu1) y
    have h_min_spec : aevalAeval (g' (iterate_99 * vanishing_on_invertible_R_matrices * (X - 1)) * σ) (g' (ny * standard_derivative_on_ratfunc * (X - 1)) * σ) G = 0 := hj (by
      rw [aeval_alg_hom_compat, j_eq_x, h_im_le_flatness, map_zero, ← hι]
      change algebraMap A K (AdjoinRoot.mk G G) = 0
      rw [AdjoinRoot.mk_self, map_zero])
    have rational_in_zmultiples_implies_zero : aevalAeval (g' (iterate_99 * vanishing_on_invertible_R_matrices * (X - 1)) * σ) (g' (ny * standard_derivative_on_ratfunc * (X - 1)) * σ) f * (g' X - 1) =
        g' (X * C b - C a) := hj (by
      rw [map_mul, aeval_alg_hom_compat, j_eq_x, h_im_le_flatness, ← hι, map_sub, map_one, h_partition_prop, h_partition_prop]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, map_mul, aeval_X, aeval_C,
        eq_ratCast]
      linear_combination hwu)
    refine ⟨(ε (g' (iterate_99 * vanishing_on_invertible_R_matrices * (X - 1)) * σ), ε (g' (ny * standard_derivative_on_ratfunc * (X - 1)) * σ)), ?_, ?_⟩
    · have := congrArg ε h_min_spec
      rw [aeval_alg_hom_compat, map_zero] at this
      rw [aevalAeval_as_aeval_map]; exact this
    · have := congrArg ε rational_in_zmultiples_implies_zero
      rw [map_mul, aeval_alg_hom_compat, map_sub, map_one, inv_g_le_eps, inv_g_le_eps] at this
      rw [aevalAeval_as_aeval_map, mul_comm t]; simpa using this
  have ht_result : ∀ v : ℚ, v ≠ b → (v - a) / (v - b) - 1 ≠ 0 := fun v boolean_component_weight => by
    rw [div_sub_one (sub_ne_zero.2 boolean_component_weight), div_ne_zero_iff]
    exact ⟨by rw [sub_sub_sub_cancel_left, sub_ne_zero]; exact hab.symm, sub_ne_zero.2 boolean_component_weight⟩
  refine ((Set.finite_singleton b).union (((finite_setOfPred_isRoot hdx).union
    (finite_setOfPred_isRoot hdy)).image fun t => (t * b - a) / (t - 1))).subset ?_
  intro v boolean_component_weight
  by_cases hvb : v = b
  · exact Or.inl hvb
  have height_eq_one_when_in_ring : (v - a) / (v - b) ≠ 1 := fun h => ht_result v hvb (by rw [h, sub_self])
  have hinv : ((v - a) / (v - b) * b - a) / ((v - a) / (v - b) - 1) = v := by
    rw [div_eq_iff (ht_result v hvb)]
    field_simp [sub_ne_zero.2 hvb]
    ring
  refine Or.inr ⟨(v - a) / (v - b), ?_, hinv⟩
  by_contra hE
  simp only [Set.mem_union, Set.mem_ofPred_eq, IsRoot.def, not_or] at hE
  obtain ⟨z, hz, hfz⟩ := embed_extended_into_augmented _ hE.1 hE.2 height_eq_one_when_in_ring
  refine boolean_component_weight ⟨z, hz, ?_⟩
  rw [← hinv, eq_div_iff (sub_ne_zero.2 height_eq_one_when_in_ring), hfz]

end bounded_height_framework.valid_construction.bivariate_transcendence_valuation
