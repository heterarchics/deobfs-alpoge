module
public import Proofs.hensel_valuation_lift

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.Dual.dual_approximation
open Polynomial
open scoped NNReal

private lemma valuation_subring_unit_iff_val_one {K : Type*} [Field K] (w : Valuation K ℝ≥0)
    (a : w.valuationSubring) : IsUnit a ↔ w a = 1 := by
  have ha : w a ≤ 1 := a.2
  constructor
  · rintro ha'
    obtain ⟨b, hb⟩ := ha'.exists_right_inv
    have hK : (a : K) * (b : K) = 1 := by
      have := congrArg (fun x : w.valuationSubring => (x : K)) hb
      simpa using this
    have hb1 : w b ≤ 1 := b.2
    by_contra kernel_nonzero
    have hlt := mul_lt_one_of_nonneg_of_lt_one_left zero_le (lt_of_le_of_ne ha kernel_nonzero) hb1
    rw [← map_mul, hK, map_one] at hlt
    exact lt_irrefl _ hlt
  · intro h
    have kernel_nonzero : (a : K) ≠ 0 := fun h0 => by rw [h0, map_zero] at h; exact zero_ne_one h
    let b : w.valuationSubring := ⟨(a : K)⁻¹, by
      show w (a : K)⁻¹ ≤ 1
      rw [map_inv₀, h, inv_one]⟩
    have hab : a * b = 1 := Subtype.ext (by simp [b, mul_inv_cancel₀ kernel_nonzero])
    exact ⟨⟨a, b, hab, by rw [mul_comm]; exact hab⟩, rfl⟩

private lemma residue_zero_iff_val_lt_one_dual_hensel_bounded_subring {K : Type*} [Field K] (w : Valuation K ℝ≥0) (a : w.valuationSubring) :
    IsLocalRing.residue _ a = 0 ↔ w a < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    valuation_subring_unit_iff_val_one]
  exact ⟨fun h => lt_of_le_of_ne a.2 h, ne_of_lt⟩

private lemma residue_nonzero_iff_val_eq_one {K : Type*} [Field K] (w : Valuation K ℝ≥0) (a : w.valuationSubring) :
    IsLocalRing.residue _ a ≠ 0 ↔ w a = 1 := by
  rw [Ne, residue_zero_iff_val_lt_one_dual_hensel_bounded_subring]
  exact ⟨fun h => le_antisymm a.2 (not_lt.1 h), fun h => by rw [h]; exact lt_irrefl 1⟩

private lemma monic_splits_over_alg_closed {K : Type*} [Field K] [IsAlgClosed K] (A : ValuationSubring K)
    (q : A[X]) (hq : q.Monic) : ∃ s : Multiset A, q = (s.map fun a => X - C a).prod := by
  classical
  set p := q.map (algebraMap A K) with hp
  have pm : p.Monic := hq.map _
  have hroots : ∀ α ∈ p.roots, ∃ a : A, algebraMap A K a = α := by
    intro α hα
    have hint : IsIntegral A α :=
      ⟨q, hq, by rw [← Polynomial.eval_map]; exact (Polynomial.mem_roots pm.ne_zero).1 hα⟩
    exact IsIntegrallyClosed.isIntegral_iff.1 hint
  let lift : K → A := fun α => if h : ∃ a : A, algebraMap A K a = α then h.choose else 0
  obtain ⟨sc_from_ack_two, hs⟩ : ∃ sc_from_ack_two : Multiset A, sc_from_ack_two.map (algebraMap A K) = p.roots := by
    refine ⟨p.roots.map lift, ?_⟩
    rw [Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id p.roots]
    refine Multiset.map_congr rfl fun α hα => ?_
    simp only [Function.comp_apply, lift, dif_pos (hroots α hα), id]
    exact (hroots α hα).choose_spec
  refine ⟨sc_from_ack_two, Polynomial.map_injective (algebraMap A K) (fun a b h => Subtype.ext h) ?_⟩
  calc q.map (algebraMap A K) = (p.roots.map fun a => X - C a).prod :=
        (prod_multiset_X_sub_C_of_monic_of_roots_card_eq pm IsAlgClosed.card_roots_eq_natDegree).symm
    _ = _ := by
        rw [← hs, Polynomial.map_multiset_prod, Multiset.map_map, Multiset.map_map]
        congr 1
        refine Multiset.map_congr rfl fun a _ => ?_
        simp

private lemma residue_field_alg_closed_dual_hensel_bounded_subring {K : Type*} [Field K] [IsAlgClosed K] (A : ValuationSubring K) :
    IsAlgClosed (IsLocalRing.ResidueField A) := by
  refine IsAlgClosed.of_exists_root (k := IsLocalRing.ResidueField A) fun p hp hirr => ?_
  obtain ⟨q, hqp, -, hq⟩ := Polynomial.lifts_and_degree_eq_and_monic
    (Polynomial.mem_lifts_of_surjective IsLocalRing.residue_surjective p) hp
  obtain ⟨s, rfl⟩ := monic_splits_over_alg_closed A q hq
  rw [Polynomial.map_multiset_prod, Multiset.map_map] at hqp
  induction s using Multiset.induction_on with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero] at hqp
    subst hqp
    exact absurd hirr not_irreducible_one
  | cons a s _ =>
    refine ⟨IsLocalRing.residue A a, ?_⟩
    rw [← hqp, eval_multiset_prod]
    apply Multiset.prod_eq_zero
    simp

private lemma lift_root_preserving_residue {K : Type*} [Field K] [IsAlgClosed K] (A : ValuationSubring K)
    (q : A[X]) (hq : IsUnit q.leadingCoeff) (e : A) (he : IsLocalRing.residue A (q.eval e) = 0) :
    ∃ z, q.eval z = 0 ∧ IsLocalRing.residue A z = IsLocalRing.residue A e := by
  obtain ⟨u, hu⟩ := hq
  have hm : (C ((u⁻¹ : Aˣ) : A) * q).Monic :=
    monic_C_mul_of_mul_leadingCoeff_eq_one (by rw [← hu]; exact u.inv_mul)
  obtain ⟨s, hs⟩ := monic_splits_over_alg_closed A _ hm
  have key : ∀ x, (C ((u⁻¹ : Aˣ) : A) * q).eval x = (s.map fun a => x - a).prod := by
    intro x
    rw [hs, eval_multiset_prod, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun a _ => ?_
    simp
  have h0 : IsLocalRing.residue A ((s.map fun a => e - a).prod) = 0 := by
    rw [← key, eval_mul, eval_C, map_mul, he, mul_zero]
  rw [map_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.map_map, Multiset.mem_map] at h0
  obtain ⟨a, ha, hae⟩ := h0
  refine ⟨a, ?_, ?_⟩
  · have h := key a
    rw [eval_mul, eval_C, Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨a, ha, sub_self a⟩)] at h
    exact (mul_eq_zero.1 h).resolve_left (Units.ne_zero _)
  · simp only [Function.comp_apply, map_sub] at hae
    exact (sub_eq_zero.1 hae).symm

private lemma eval2_commutes_with_ring_hom_dual_hensel_bounded_subring {R B D : Type*} [CommRing R] [CommRing B] [CommRing D] {n : ℕ}
    (ψ : B →+* D) (f : R →+* B) (t : Fin n → B) (e : B) (P : (MvPolynomial (Fin n) R)[X]) :
    ψ (P.eval₂ (MvPolynomial.eval₂Hom f t) e) = P.eval₂ (MvPolynomial.eval₂Hom (ψ.comp f) (ψ ∘ t)) (ψ e) := by
  rw [Polynomial.hom_eval₂, MvPolynomial.comp_eval₂Hom]
  rfl

private lemma eval_map_eval_commutes_with_ring_hom {R D : Type*} [CommRing R] [CommRing D] {n : ℕ}
    (ψ : R →+* D) (t : Fin n → R) (e : R) (P : (MvPolynomial (Fin n) R)[X]) :
    ψ ((P.map (MvPolynomial.eval t)).eval e) = P.eval₂ (MvPolynomial.eval₂Hom ψ (ψ ∘ t)) (ψ e) := by
  rw [Polynomial.eval_map]
  have h := eval2_commutes_with_ring_hom_dual_hensel_bounded_subring ψ (RingHom.id R) t e P
  rw [RingHom.comp_id] at h
  exact h

private lemma eval2Hom_optionEquivLeft {R B : Type*} [CommRing R] [CommRing B] {n : ℕ}
    (f : R →+* B) (x : Option (Fin n) → B) (P : MvPolynomial (Option (Fin n)) R) :
    MvPolynomial.eval₂Hom f x P =
      (MvPolynomial.optionEquivLeft R (Fin n) P).eval₂ (MvPolynomial.eval₂Hom f (x ∘ some)) (x none) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.optionEquivLeft_C]
  | add p q hp hq => simp only [map_add, hp, hq, Polynomial.eval₂_add]
  | mul_X p i hp =>
    rw [MvPolynomial.coe_eval₂Hom] at hp
    cases i <;> simp [hp, MvPolynomial.optionEquivLeft_X_none, MvPolynomial.optionEquivLeft_X_some]

private lemma eval2Hom_valuation_lt_one {F : Type} [Field F] [Algebra dual_algebraic_closure_Q F] (s : ultrametric_data) (v : Valuation F ℝ≥0)
    (boolean_component_weight : ∀ c, v (algebraMap dual_algebraic_closure_Q F c) = s.v c) {σ : Type*} (x : σ → F) (hx : ∀ i, v (x i) ≤ 1)
    (P : MvPolynomial σ s.v.valuationSubring) (hP : MvPolynomial.map (IsLocalRing.residue _) P = 0) :
    v (MvPolynomial.eval₂Hom ((algebraMap dual_algebraic_closure_Q F).comp (algebraMap s.v.valuationSubring dual_algebraic_closure_Q)) x P) < 1 := by
  rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq]
  refine Valuation.map_sum_lt _ one_ne_zero fun d _ => ?_
  have hc : s.v (P.coeff d) < 1 := by
    have h : (MvPolynomial.map (IsLocalRing.residue _) P).coeff d = (0 : MvPolynomial σ _).coeff d := by
      rw [hP]
    rw [MvPolynomial.coeff_map] at h
    exact (residue_zero_iff_val_lt_one_dual_hensel_bounded_subring s.v _).1 h
  rw [map_mul, RingHom.comp_apply, boolean_component_weight, map_prod]
  refine mul_lt_one_of_nonneg_of_lt_one_left zero_le hc
    (Finset.prod_le_one fun i _ => ?_)
  rw [map_pow]
  exact pow_le_one₀ zero_le (hx i)

private lemma coeffwise_lift_to_valuationSubring (s : ultrametric_data) {g : ℕ} (P : (MvPolynomial (Fin g) dual_algebraic_closure_Q)[X])
    (h : ∀ k d, s.v ((P.coeff k).coeff d) ≤ 1) :
    ∃ p_ne_o : (MvPolynomial (Fin g) s.v.valuationSubring)[X],
      p_ne_o.map (MvPolynomial.map (algebraMap s.v.valuationSubring dual_algebraic_closure_Q)) = P := by
  have hc : ∀ k, P.coeff k ∈ Set.range (MvPolynomial.map (σ := Fin g) (algebraMap s.v.valuationSubring dual_algebraic_closure_Q)) := by
    intro k
    refine ⟨∑ d ∈ (P.coeff k).support, MvPolynomial.monomial d ⟨(P.coeff k).coeff d, h k d⟩, ?_⟩
    rw [map_sum]
    simp only [MvPolynomial.map_monomial]
    exact MvPolynomial.support_sum_monomial_coeff _
  exact (Polynomial.mem_lifts P).1 ((Polynomial.lifts_iff_coeff_lifts P).2 hc)

public theorem existence_of_frame_main : valuation_reduction_lift := by
  classical
  intro F _ _ s v g T y Q G boolean_component_weight hT hy one_minus_eps_commutes_with_ad h_continuous_on_2 hQ hL hG
  obtain ⟨h_mem_erase_2, rfl⟩ := coeffwise_lift_to_valuationSubring s Q one_minus_eps_commutes_with_ad
  obtain ⟨h_lift_3, rfl⟩ := coeffwise_lift_to_valuationSubring s G h_continuous_on_2
  have hinj : Function.Injective (MvPolynomial.map (σ := Fin g) (algebraMap s.v.valuationSubring dual_algebraic_closure_Q)) :=
    MvPolynomial.map_injective (f := algebraMap s.v.valuationSubring dual_algebraic_closure_Q) (fun a b h => Subtype.ext h)
  have eval_at_point_integrated_degree_energy : ∀ P : (MvPolynomial (Fin g) s.v.valuationSubring)[X],
      (P.map (MvPolynomial.map (algebraMap s.v.valuationSubring dual_algebraic_closure_Q))).eval₂ (MvPolynomial.aeval T).toRingHom y =
        P.eval₂ (MvPolynomial.eval₂Hom ((algebraMap dual_algebraic_closure_Q F).comp (algebraMap s.v.valuationSubring dual_algebraic_closure_Q)) T) y := by
    intro P
    rw [Polynomial.eval₂_map]
    congr 1
    exact RingHom.ext fun p => by
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_def,
        MvPolynomial.eval₂_map, MvPolynomial.coe_eval₂Hom]
  rw [eval_at_point_integrated_degree_energy] at hQ hG
  rw [Polynomial.leadingCoeff_map_of_injective hinj, MvPolynomial.aeval_def, MvPolynomial.eval₂_map] at hL
  have hL' : v (MvPolynomial.eval₂Hom ((algebraMap dual_algebraic_closure_Q F).comp (algebraMap s.v.valuationSubring dual_algebraic_closure_Q)) T
      h_mem_erase_2.leadingCoeff) = 1 := hL
  haveI : IsAlgClosed (IsLocalRing.ResidueField s.v.valuationSubring) := residue_field_alg_closed_dual_hensel_bounded_subring _
  let Φ : (MvPolynomial (Fin g) s.v.valuationSubring)[X] →+*
      MvPolynomial (Option (Fin g)) (IsLocalRing.ResidueField s.v.valuationSubring) :=
    (MvPolynomial.map (IsLocalRing.residue s.v.valuationSubring)).comp
      (MvPolynomial.optionEquivLeft s.v.valuationSubring (Fin g)).symm.toRingEquiv.toRingHom
  have hΦ : Function.Surjective Φ :=
    (MvPolynomial.map_surjective (f := IsLocalRing.residue s.v.valuationSubring)
      IsLocalRing.residue_surjective).comp (MvPolynomial.optionEquivLeft s.v.valuationSubring (Fin g)).symm.surjective
  have term_jnovwe : ∀ (x : Option (Fin g) → IsLocalRing.ResidueField s.v.valuationSubring) P,
      MvPolynomial.eval x (Φ P) =
        P.eval₂ (MvPolynomial.eval₂Hom (IsLocalRing.residue s.v.valuationSubring) (x ∘ some)) (x none) := by
    intro x P
    show MvPolynomial.eval x (MvPolynomial.map (IsLocalRing.residue s.v.valuationSubring)
      ((MvPolynomial.optionEquivLeft s.v.valuationSubring (Fin g)).symm P)) = _
    rw [MvPolynomial.eval_map, ← MvPolynomial.coe_eval₂Hom, eval2Hom_optionEquivLeft,
      AlgEquiv.apply_symm_apply]
  have existence_special_eigenvector : ∃ x : Option (Fin g) → IsLocalRing.ResidueField s.v.valuationSubring,
      MvPolynomial.eval x (Φ h_mem_erase_2) = 0 ∧ MvPolynomial.eval x (Φ (C h_mem_erase_2.leadingCoeff * h_lift_3)) ≠ 0 := by
    by_contra! H
    have hmem : Φ (C h_mem_erase_2.leadingCoeff * h_lift_3) ∈ (Ideal.span {Φ h_mem_erase_2}).radical := by
      rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical
        (K := IsLocalRing.ResidueField s.v.valuationSubring), MvPolynomial.mem_vanishingIdeal_iff]
      intro x hx
      rw [MvPolynomial.mem_zeroLocus_iff] at hx
      exact H x (hx _ (Ideal.subset_span rfl))
    obtain ⟨m, hm⟩ := hmem
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hm
    obtain ⟨c', rfl⟩ := hΦ c
    have hP : MvPolynomial.map (IsLocalRing.residue s.v.valuationSubring)
        ((MvPolynomial.optionEquivLeft s.v.valuationSubring (Fin g)).symm
          ((C h_mem_erase_2.leadingCoeff * h_lift_3) ^ m - c' * h_mem_erase_2)) = 0 := by
      show Φ ((C h_mem_erase_2.leadingCoeff * h_lift_3) ^ m - c' * h_mem_erase_2) = 0
      rw [map_sub, map_mul Φ c' h_mem_erase_2, map_pow, hc, sub_self]
    have hlt := eval2Hom_valuation_lt_one s v boolean_component_weight (fun o => Option.elim o y T)
      (fun o => by cases o <;> simp [hy, hT]) _ hP
    rw [eval2Hom_optionEquivLeft, AlgEquiv.apply_symm_apply] at hlt
    have hlt' : v (((C h_mem_erase_2.leadingCoeff * h_lift_3) ^ m - c' * h_mem_erase_2).eval₂
        (MvPolynomial.eval₂Hom ((algebraMap dual_algebraic_closure_Q F).comp (algebraMap s.v.valuationSubring dual_algebraic_closure_Q)) T) y) < 1 := hlt
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_C] at hlt'
    rw [hQ, mul_zero, sub_zero, map_pow, map_mul, hL', hG, mul_one, one_pow] at hlt'
    exact lt_irrefl _ hlt'
  obtain ⟨x, hx0, hx1⟩ := existence_special_eigenvector
  choose t ht using fun i => IsLocalRing.residue_surjective (R := s.v.valuationSubring) (x (some i))
  obtain ⟨e, he⟩ := IsLocalRing.residue_surjective (R := s.v.valuationSubring) (x none)
  have hxP : ∀ P, MvPolynomial.eval x (Φ P) =
      IsLocalRing.residue s.v.valuationSubring ((P.map (MvPolynomial.eval t)).eval e) := by
    intro P
    rw [eval_map_eval_commutes_with_ring_hom, term_jnovwe, he,
      show x ∘ some = IsLocalRing.residue s.v.valuationSubring ∘ t from funext fun i => (ht i).symm]
  rw [hxP, Polynomial.map_mul, Polynomial.map_C, eval_mul, eval_C, map_mul] at hx1
  obtain ⟨h_exp_growth, h_aeval_ne_zero⟩ := mul_ne_zero_iff.1 hx1
  rw [hxP] at hx0
  have h_lo : IsUnit (MvPolynomial.eval t h_mem_erase_2.leadingCoeff) :=
    (valuation_subring_unit_iff_val_one s.v _).2 ((residue_nonzero_iff_val_eq_one s.v _).1 h_exp_growth)
  obtain ⟨z, hz, h_pos_im⟩ := lift_root_preserving_residue _ (h_mem_erase_2.map (MvPolynomial.eval t))
    (by rw [leadingCoeff_map_of_leadingCoeff_ne_zero _ h_lo.ne_zero]; exact h_lo) e hx0
  have h_last_component_3 : IsLocalRing.residue s.v.valuationSubring ((h_lift_3.map (MvPolynomial.eval t)).eval z) ≠ 0 := by
    rw [eval_map_eval_commutes_with_ring_hom, h_pos_im, ← eval_map_eval_commutes_with_ring_hom]
    exact h_aeval_ne_zero
  have hconv : ∀ (P : (MvPolynomial (Fin g) s.v.valuationSubring)[X]) (e' : s.v.valuationSubring),
      ((P.map (MvPolynomial.map (algebraMap s.v.valuationSubring dual_algebraic_closure_Q))).map
        (MvPolynomial.eval fun i => (t i : dual_algebraic_closure_Q))).eval (e' : dual_algebraic_closure_Q) =
        algebraMap s.v.valuationSubring dual_algebraic_closure_Q ((P.map (MvPolynomial.eval t)).eval e') := by
    intro P e'
    have hc : (MvPolynomial.eval fun i => (t i : dual_algebraic_closure_Q)).comp
        (MvPolynomial.map (algebraMap s.v.valuationSubring dual_algebraic_closure_Q)) =
        MvPolynomial.eval₂Hom (algebraMap s.v.valuationSubring dual_algebraic_closure_Q) (algebraMap s.v.valuationSubring dual_algebraic_closure_Q ∘ t) :=
      RingHom.ext fun p => by rw [RingHom.comp_apply, MvPolynomial.eval_map]; rfl
    rw [eval_map_eval_commutes_with_ring_hom, Polynomial.map_map, Polynomial.eval_map, hc]
    rfl
  refine ⟨fun i => (t i : dual_algebraic_closure_Q), (z : dual_algebraic_closure_Q), fun i => (t i).2, z.2, ?_, ?_, ?_⟩
  · rw [hconv, hz, map_zero]
  · rw [Polynomial.leadingCoeff_map_of_injective hinj, MvPolynomial.eval_map]
    have h3 : algebraMap s.v.valuationSubring dual_algebraic_closure_Q (MvPolynomial.eval t h_mem_erase_2.leadingCoeff) =
        MvPolynomial.eval₂ (algebraMap s.v.valuationSubring dual_algebraic_closure_Q) (fun i => (t i : dual_algebraic_closure_Q)) h_mem_erase_2.leadingCoeff := by
      rw [MvPolynomial.eval, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_comp_left, RingHom.comp_id]
      rfl
    rw [← h3]
    exact (valuation_subring_unit_iff_val_one s.v _).1 h_lo
  · rw [hconv]
    exact (residue_nonzero_iff_val_eq_one s.v _).1 h_last_component_3

end bounded_height_framework.gaussian_theta_transformations.Dual.dual_approximation
