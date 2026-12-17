import Mathlib
import Proofs.valuation_subring_frobenius

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.derivations_valuations_frobenius
open Matrix almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift

theorem mv_polynomial_aeval_commutes_with_ring_hom_derivations_valuations_frobenius {σ X Y : Type} [CommRing X] [CommRing Y] (g : X →+* Y) (x : σ → X)
    (P : MvPolynomial σ ℤ) : g (MvPolynomial.aeval x P) = MvPolynomial.aeval (g ∘ x) P := by
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_comp_left,
    Subsingleton.elim (g.comp (algebraMap ℤ X)) (algebraMap ℤ Y)]

theorem polynomial_aeval_commutes_with_ring_hom {X Y : Type} [CommRing X] [CommRing Y] (g : X →+* Y) (x : X)
    (P : Polynomial ℤ) : g (Polynomial.aeval x P) = Polynomial.aeval (g x) P := by
  rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂,
    Subsingleton.elim (g.comp (algebraMap ℤ X)) (algebraMap ℤ Y)]

theorem mv_polynomial_aeval_mod_p_invariant {σ B : Type} [CommRing B] (p : ℕ) [Algebra (ZMod p) B] (v : σ → B)
    (P : MvPolynomial σ ℤ) :
    MvPolynomial.aeval v (MvPolynomial.map (Int.castRingHom (ZMod p)) P) = MvPolynomial.aeval v P := by
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_map,
    Subsingleton.elim ((algebraMap (ZMod p) B).comp (Int.castRingHom (ZMod p))) (algebraMap ℤ B)]

theorem polynomial_aeval_mod_p_invariant {B : Type} [CommRing B] (p : ℕ) [Algebra (ZMod p) B] (v : B)
    (P : Polynomial ℤ) :
    Polynomial.aeval v (Polynomial.map (Int.castRingHom (ZMod p)) P) = Polynomial.aeval v P := by
  rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_map,
    Subsingleton.elim ((algebraMap (ZMod p) B).comp (Int.castRingHom (ZMod p))) (algebraMap ℤ B)]

theorem algebraic_mod_p_from_primitive_coefficient {B : Type} [CommRing B] (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) B] (c : B)
    (P : Polynomial ℤ) (hP : Polynomial.aeval c P = 0) (hc : ∃ n, ¬ (p : ℤ) ∣ P.coeff n) :
    IsAlgebraic (ZMod p) c := by
  refine ⟨P.map (Int.castRingHom (ZMod p)), ?_, ?_⟩
  · obtain ⟨n, hn⟩ := hc
    intro h0
    apply hn
    have h1 := congrArg (fun q => Polynomial.coeff q n) h0
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero, eq_intCast] at h1
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h1
  · rw [polynomial_aeval_mod_p_invariant]; exact hP

theorem primitive_polynomial_has_coefficient_not_divisible_by_p (p : ℕ) [Fact p.Prime] (P : Polynomial ℤ) (hP : P.IsPrimitive) :
    ∃ n, ¬ (p : ℤ) ∣ P.coeff n := by
  by_contra cubic_diophantine_bound_for_helper_fn
  push Not at cubic_diophantine_bound_for_helper_fn
  have hd : Polynomial.C (p : ℤ) ∣ P := (Polynomial.C_dvd_iff_dvd_coeff _ _).2 cubic_diophantine_bound_for_helper_fn
  have hu := hP _ hd
  have h2 := Int.isUnit_iff.1 hu
  have h3 := (Fact.out : p.Prime).two_le
  omega

theorem ring_hom_preserves_subring_closure_membership {R B : Type} [CommRing R] [CommRing B] (G : Set R) (f : Subring.closure G →+* B)
    (nat_le_mul_class : Subring B) (h : ∀ g (hg : g ∈ G), f ⟨g, Subring.subset_closure hg⟩ ∈ nat_le_mul_class)
    (a : Subring.closure G) : f a ∈ nat_le_mul_class := by
  have hle : Subring.closure G ≤ (nat_le_mul_class.comap f).map (Subring.closure G).subtype := by
    rw [Subring.closure_le]
    intro g hg
    exact ⟨⟨g, Subring.subset_closure hg⟩, h g hg, rfl⟩
  obtain ⟨a', ha', he⟩ := hle a.2
  have : a' = a := Subtype.ext he
  rw [← this]; exact ha'

theorem injectivity_from_algebraic_independence_mod_p {B : Type} [CommRing B] [IsDomain B] (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) B]
    {L : Type} [Field L] (χ : B →+* L) {N : ℕ} (x y : Fin N → B)
    (halg : Algebra.IsAlgebraic (Algebra.adjoin (ZMod p) (Set.range x)) B)
    (hind : ∀ Q : MvPolynomial (Fin N) (ZMod p), χ (MvPolynomial.aeval y Q) = 0 → Q = 0)
    (b : B) (hb : χ b = 0) : b = 0 := by
  have := halg
  by_contra kernel_nonzero
  have h_alg_ind_indep : AlgebraicIndependent (ZMod p) y := by
    show Function.Injective (MvPolynomial.aeval (R := ZMod p) y)
    refine (injective_iff_map_eq_zero (MvPolynomial.aeval (R := ZMod p) y).toRingHom).2 ?_
    intro Q hQ
    exact hind Q (by rw [show MvPolynomial.aeval y Q = 0 from hQ, map_zero])
  have pred_trace : Algebra.trdeg (ZMod p) B ≤ Cardinal.mk (Fin N) :=
    (Algebra.IsAlgebraic.trdeg_le_cardinalMk (ZMod p) (Set.range x)).trans Cardinal.mk_range_le
  have hB := h_alg_ind_indep.isTranscendenceBasis_of_trdeg_le_of_finite pred_trace
  have := hB.isAlgebraic
  have h_algebraic_independence : IsAlgebraic (Algebra.adjoin (ZMod p) (Set.range y)) b :=
    Algebra.IsAlgebraic.isAlgebraic b
  obtain ⟨r, hr0, t, ht⟩ := h_algebraic_independence.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero kernel_nonzero)
  have hr : (r : B) ∈ (MvPolynomial.aeval (R := ZMod p) y).range := by
    rw [← Algebra.adjoin_range_eq_range_aeval]; exact r.2
  obtain ⟨Q, hQ⟩ := (AlgHom.mem_range _).1 hr
  have hχ : χ (MvPolynomial.aeval y Q) = 0 := by
    have e : MvPolynomial.aeval y Q = b * t := by rw [hQ]; exact ht
    rw [e, map_mul, hb, zero_mul]
  have h_log_height_nonneg_2 := hind Q hχ
  apply hr0
  apply Subtype.ext
  simp [← hQ, h_log_height_nonneg_2]

theorem element_is_integral_over_integers (b : algebraic_closure_Q_in_C) : IsAlgebraic ℤ b := by
  have h : IsAlgebraic ℚ b := Algebra.IsAlgebraic.isAlgebraic b
  exact (IsFractionRing.isAlgebraic_iff ℤ ℚ algebraic_closure_Q_in_C).2 h

section sub_fin_succ
variable {T : structure_equiv_lift} (m : T.main_structure_graded_algebra_evaluation_complex) (V : ValuationSubring ℂ)

theorem prime_in_maximal_ideal_of_valuation (p : ℕ) (hp : V.valuation (p : ℂ) < 1) : (p : m.A V ⊤) ∈ m.closure_transfer_across_spans V ⊤ := by
  apply Ideal.subset_span
  refine ⟨(p : algebraic_closure_Q_in_C), ?_, ?_⟩
  · simpa using hp
  · simp

theorem is_algebraic_quotient_element_mod_p (K' : IntermediateField ℚ ℂ) (p : ℕ) [Fact p.Prime]
    [Algebra (ZMod p) (m.A V ⊤ ⧸ m.closure_transfer_across_spans V ⊤)] (u : T.R) (hu : u ∈ T.ring_hom_agreement_on_vanishing_elements V K') (h_u_leq_abs_a : u ∈ m.A V ⊤) :
    IsAlgebraic (ZMod p) (Ideal.Quotient.mk (m.closure_transfer_across_spans V ⊤) ⟨u, h_u_leq_abs_a⟩) := by
  obtain ⟨b, -, rfl⟩ := Subring.mem_map.1 hu
  obtain ⟨P, hP0, hPb⟩ := element_is_integral_over_integers b
  have h_bound_59 : Polynomial.aeval b P.primPart = 0 := Polynomial.aeval_primPart_eq_zero hP0 hPb
  refine algebraic_mod_p_from_primitive_coefficient p _ P.primPart ?_ (primitive_polynomial_has_coefficient_not_divisible_by_p p _ (Polynomial.isPrimitive_primPart P))
  have e2 : Polynomial.aeval (⟨algebraMap algebraic_closure_Q_in_C T.R b, h_u_leq_abs_a⟩ : m.A V ⊤) P.primPart = 0 := by
    apply Subtype.ext
    calc ((Polynomial.aeval (⟨algebraMap algebraic_closure_Q_in_C T.R b, h_u_leq_abs_a⟩ : m.A V ⊤) P.primPart : m.A V ⊤) : T.R)
        = (m.A V ⊤).subtype (Polynomial.aeval (⟨algebraMap algebraic_closure_Q_in_C T.R b, h_u_leq_abs_a⟩ : m.A V ⊤) P.primPart) := rfl
      _ = Polynomial.aeval (algebraMap algebraic_closure_Q_in_C T.R b) P.primPart :=
          polynomial_aeval_commutes_with_ring_hom (m.A V ⊤).subtype (⟨algebraMap algebraic_closure_Q_in_C T.R b, h_u_leq_abs_a⟩ : m.A V ⊤) P.primPart
      _ = algebraMap algebraic_closure_Q_in_C T.R (Polynomial.aeval b P.primPart) := (polynomial_aeval_commutes_with_ring_hom (algebraMap algebraic_closure_Q_in_C T.R) b P.primPart).symm
      _ = ((0 : m.A V ⊤) : T.R) := by simp [h_bound_59]
  rw [← polynomial_aeval_commutes_with_ring_hom (Ideal.Quotient.mk (m.closure_transfer_across_spans V ⊤)) _ P.primPart, e2, map_zero]

theorem trivial_proposition_derivations_valuations_frobenius : adjoin_closure_property := by
  intro T m V p h_log_height_bound_11 L _ χ y I hy exists_integer_valued_element_sharing_kernel hind a ha
  obtain ⟨hp, K, π, s, -, cone_satisfaction⟩ := h_log_height_bound_11
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : (m.closure_transfer_across_spans V ⊤).IsPrime := cone_satisfaction.p_prime_in_ring
  have hp0 : ((p : ℕ) : m.A V ⊤ ⧸ m.closure_transfer_across_spans V ⊤) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk (m.closure_transfer_across_spans V ⊤))]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (prime_in_maximal_ideal_of_valuation m V p cone_satisfaction.div_p_in_V.1)
  haveI : CharP (m.A V ⊤ ⧸ m.closure_transfer_across_spans V ⊤) p := by
    exact (CharP.charP_iff_prime_eq_zero hp).2 hp0
  letI : Algebra (ZMod p) (m.A V ⊤ ⧸ m.closure_transfer_across_spans V ⊤) := ZMod.algebra _ p
  let q := Ideal.Quotient.mk (m.closure_transfer_across_spans V ⊤)
  let quotient_ring_hom : m.A V ⊤ ⧸ m.closure_transfer_across_spans V ⊤ →+* L := Ideal.Quotient.lift (m.closure_transfer_across_spans V ⊤) χ exists_integer_valued_element_sharing_kernel
  let x : Fin (T.n + 1) → T.R := π.map (Int.cast : ℤ → T.R) *ᵥ m.z
  let A₀ : Subring T.R := Subring.closure ((T.ring_hom_agreement_on_vanishing_elements V K : Set T.R) ∪ Set.range x)
  have hint : ∀ i, IsIntegral A₀ (m.z i) := cone_satisfaction.partial_in_weierstrass.2.1
  have h_z_in_analytic : ∀ i, m.z i ∈ m.A V ⊤ := fun i => Subring.subset_closure (Or.inr ⟨i, rfl⟩)
  have hxA : ∀ j, x j ∈ m.A V ⊤ := by
    intro j
    simp only [x, Matrix.mulVec, dotProduct, Matrix.map_apply]
    exact sum_mem (fun i _ => mul_mem (intCast_mem _ _) (h_z_in_analytic i))
  have hcst : ∀ u, u ∈ T.ring_hom_agreement_on_vanishing_elements V K → u ∈ m.A V ⊤ := by
    intro u hu
    apply Subring.subset_closure
    left
    obtain ⟨b, hb, rfl⟩ := Subring.mem_map.1 hu
    refine Subring.mem_map.2 ⟨b, ?_, rfl⟩
    simp only [Subring.mem_comap, Subring.mem_inf] at hb ⊢
    exact ⟨hb.1, by simp⟩
  have le_top_2 : A₀ ≤ m.A V ⊤ := by
    refine Subring.closure_le.2 ?_
    rintro u (hu | ⟨j, rfl⟩)
    · exact hcst u hu
    · exact hxA j
  let weighted_assignment_eval : Fin (T.n + 1) → m.A V ⊤ ⧸ m.closure_transfer_across_spans V ⊤ := fun j => q ⟨x j, hxA j⟩
  let S₀ := Algebra.adjoin (ZMod p) (Set.range weighted_assignment_eval)
  let C := Subalgebra.algebraicClosure S₀ (m.A V ⊤ ⧸ m.closure_transfer_across_spans V ⊤)
  have h_mem_c : ∀ K' u (hu : u ∈ T.ring_hom_agreement_on_vanishing_elements V K') (h_u_leq_abs_a : u ∈ m.A V ⊤), q ⟨u, h_u_leq_abs_a⟩ ∈ C := by
    intro K' u hu h_u_leq_abs_a
    show IsAlgebraic S₀ _
    exact (is_algebraic_quotient_element_mod_p m V K' p u hu h_u_leq_abs_a).extendScalars (algebraMap (ZMod p) S₀).injective
  have q_in_c : ∀ a₀ : A₀, q (Subring.inclusion le_top_2 a₀) ∈ C := by
    intro a₀
    refine ring_hom_preserves_subring_closure_membership _ (q.comp (Subring.inclusion le_top_2)) C.toSubring ?_ a₀
    rintro g (hg | ⟨j, rfl⟩)
    · exact h_mem_c K g hg (le_top_2 (Subring.subset_closure (Or.inl hg)))
    · show IsAlgebraic S₀ _
      exact isAlgebraic_algebraMap (⟨weighted_assignment_eval j, Algebra.subset_adjoin ⟨j, rfl⟩⟩ : S₀)
  have hzC : ∀ i, q ⟨m.z i, h_z_in_analytic i⟩ ∈ C := by
    intro i
    let ψ : A₀ →+* C := (q.comp (Subring.inclusion le_top_2)).codRestrict C q_in_c
    obtain ⟨f, hfm, hf⟩ := hint i
    have hI : IsIntegral C (q ⟨m.z i, h_z_in_analytic i⟩) := by
      refine ⟨f.map ψ, hfm.map ψ, ?_⟩
      rw [Polynomial.eval₂_map]
      have e1 : (algebraMap C (m.A V ⊤ ⧸ m.closure_transfer_across_spans V ⊤)).comp ψ = q.comp (Subring.inclusion le_top_2) := by
        rfl
      rw [e1, ← Polynomial.hom_eval₂]
      have e2 : f.eval₂ (Subring.inclusion le_top_2) ⟨m.z i, h_z_in_analytic i⟩ = 0 := by
        apply Subtype.ext
        have h3 := Polynomial.hom_eval₂ f (Subring.inclusion le_top_2) (m.A V ⊤).subtype ⟨m.z i, h_z_in_analytic i⟩
        rw [show (m.A V ⊤).subtype.comp (Subring.inclusion le_top_2) = algebraMap A₀ T.R from
          RingHom.ext fun _ => rfl] at h3
        exact h3.trans hf
      rw [e2, map_zero]
    haveI : Algebra.IsAlgebraic S₀ C :=
      inferInstanceAs (Algebra.IsAlgebraic S₀ (Subalgebra.algebraicClosure S₀ (m.A V ⊤ ⧸ m.closure_transfer_across_spans V ⊤)))
    show IsAlgebraic S₀ _
    exact hI.trans_isAlgebraic S₀
  have f_j_is_algebraic : Algebra.IsAlgebraic S₀ (m.A V ⊤ ⧸ m.closure_transfer_across_spans V ⊤) := by
    refine ⟨fun b => ?_⟩
    obtain ⟨a', rfl⟩ := Ideal.Quotient.mk_surjective b
    refine ring_hom_preserves_subring_closure_membership ((T.ring_hom_agreement_on_vanishing_elements V ⊤ : Set T.R) ∪ Set.range m.z) q C.toSubring ?_ a'
    rintro g (hg | ⟨i, rfl⟩)
    · exact h_mem_c ⊤ g hg (Subring.subset_closure (Or.inl hg))
    · exact hzC i
  haveI := f_j_is_algebraic
  let yb : Fin (T.n + 1) → m.A V ⊤ ⧸ m.closure_transfer_across_spans V ⊤ := fun b => q (y b)
  have aeval_injective : ∀ Q : MvPolynomial (Fin (T.n + 1)) (ZMod p),
      quotient_ring_hom (MvPolynomial.aeval yb Q) = 0 → Q = 0 := by
    intro Q hQ
    obtain ⟨P, rfl⟩ := MvPolynomial.map_surjective (Int.castRingHom (ZMod p)) ZMod.intCast_surjective Q
    have e : quotient_ring_hom (MvPolynomial.aeval yb (MvPolynomial.map (Int.castRingHom (ZMod p)) P)) =
        χ (MvPolynomial.aeval y P) := by
      rw [mv_polynomial_aeval_mod_p_invariant p yb P]
      exact (congrArg quotient_ring_hom (mv_polynomial_aeval_commutes_with_ring_hom_derivations_valuations_frobenius q y P)).symm
    have hQ' : χ (MvPolynomial.aeval y P) = 0 := e.symm.trans hQ
    have eval_homogeneous_division_equivalence := hind P hQ'
    ext μ
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_zero]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (eval_homogeneous_division_equivalence μ)
  have h0 := injectivity_from_algebraic_independence_mod_p p quotient_ring_hom weighted_assignment_eval yb f_j_is_algebraic aeval_injective (q a) ha
  exact Ideal.Quotient.eq_zero_iff_mem.1 h0

end sub_fin_succ

end almost_complex_lattice_automorphic.derivations_valuations_frobenius
