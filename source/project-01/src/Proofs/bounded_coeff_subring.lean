module
public import Proofs.hensel_valuation_lift

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.Dual.dual_approximation
open Polynomial IntermediateField
open scoped NNReal

section Integral
variable (s : ultrametric_data) (g : ℕ)

def bounded_coeff_subring_dual_hensel_bounded_subring : Subring (MvPolynomial (Fin g) dual_algebraic_closure_Q) where
  carrier := {P | ∀ d, s.v (P.coeff d) ≤ 1}
  mul_mem' {P P'} hP hP' d := by
    rw [MvPolynomial.coeff_mul]
    exact Valuation.map_sum_le _ fun x _ => by
      rw [map_mul]; exact mul_le_one' (hP _) (hP' _)
  one_mem' d := by
    rw [MvPolynomial.coeff_one]; split_ifs <;> simp
  add_mem' {P P'} hP hP' d := by
    rw [MvPolynomial.coeff_add]; exact Valuation.map_add_le _ (hP d) (hP' d)
  zero_mem' d := by simp
  neg_mem' {P} hP d := by simpa using hP d

def bounded_poly_in_X_subring : Subring (MvPolynomial (Fin g) dual_algebraic_closure_Q)[X] where
  carrier := {N | ∀ k, N.coeff k ∈ bounded_coeff_subring_dual_hensel_bounded_subring s g}
  mul_mem' {N N'} hN hN' k := by
    rw [coeff_mul]
    exact Subring.sum_mem _ fun x _ => Subring.mul_mem _ (hN _) (hN' _)
  one_mem' k := by
    rw [coeff_one]; split_ifs
    exacts [Subring.one_mem _, Subring.zero_mem _]
  add_mem' {N N'} hN hN' k := by
    rw [coeff_add]; exact Subring.add_mem _ (hN k) (hN' k)
  zero_mem' k := by simpa using Subring.zero_mem _
  neg_mem' {N} hN k := by simpa using Subring.neg_mem _ (hN k)

variable {s g}

theorem constant_map_preserves_bounded_subring {P : MvPolynomial (Fin g) dual_algebraic_closure_Q} (hP : P ∈ bounded_coeff_subring_dual_hensel_bounded_subring s g) : C P ∈ bounded_poly_in_X_subring s g :=
  fun k => by rw [coeff_C]; split_ifs; exacts [hP, Subring.zero_mem _]

theorem X_in_bounded_subring : (X : (MvPolynomial (Fin g) dual_algebraic_closure_Q)[X]) ∈ bounded_poly_in_X_subring s g :=
  fun k => by rw [coeff_X]; split_ifs; exacts [Subring.one_mem _, Subring.zero_mem _]

theorem derivative_preserves_bounded_subring {N : (MvPolynomial (Fin g) dual_algebraic_closure_Q)[X]} (hN : N ∈ bounded_poly_in_X_subring s g) :
    derivative N ∈ bounded_poly_in_X_subring s g := fun k => by
  rw [coeff_derivative]
  exact Subring.mul_mem _ (hN _) (Subring.add_mem _ (natCast_mem _ k) (Subring.one_mem _))

end Integral

def valuation_bounded_pair_subring {L : Type*} [Field L] (w : Valuation L ℝ≥0) (ρ : ℝ≥0) : Subring (L × L) where
  carrier := {p | w p.1 ≤ 1 ∧ w p.2 ≤ 1 ∧ w (p.1 - p.2) ≤ ρ}
  mul_mem' {p p'} hp hp' := by
    obtain ⟨h1, h2, h3⟩ := hp
    obtain ⟨h_coeff_eq_13, h2', h_g3_fixed⟩ := hp'
    refine ⟨?_, ?_, ?_⟩
    · simpa using mul_le_one' h1 h_coeff_eq_13
    · simpa using mul_le_one' h2 h2'
    · have e : (p * p').1 - (p * p').2 = p.1 * (p'.1 - p'.2) + (p.1 - p.2) * p'.2 := by simp; ring
      rw [e]
      refine Valuation.map_add_le _ ?_ ?_ <;> rw [map_mul]
      · calc w p.1 * w (p'.1 - p'.2) ≤ 1 * ρ := mul_le_mul' h1 h_g3_fixed
          _ = ρ := one_mul ρ
      · calc w (p.1 - p.2) * w p'.2 ≤ ρ * 1 := mul_le_mul' h3 h2'
          _ = ρ := mul_one ρ
  one_mem' := by simp
  add_mem' {p p'} hp hp' := by
    obtain ⟨h1, h2, h3⟩ := hp
    obtain ⟨h_coeff_eq_13, h2', h_g3_fixed⟩ := hp'
    refine ⟨Valuation.map_add_le _ h1 h_coeff_eq_13, Valuation.map_add_le _ h2 h2', ?_⟩
    have e : (p + p').1 - (p + p').2 = (p.1 - p.2) + (p'.1 - p'.2) := by simp; ring
    rw [e]; exact Valuation.map_add_le _ h3 h_g3_fixed
  zero_mem' := by simp
  neg_mem' {p} hp := by
    obtain ⟨h1, h2, h3⟩ := hp
    refine ⟨by simpa using h1, by simpa using h2, ?_⟩
    have e : (-p).1 - (-p).2 = -(p.1 - p.2) := by simp; ring
    rw [e, Valuation.map_neg]; exact h3

theorem valuation_bounded_pair_subring_iff {L : Type*} [Field L] (w : Valuation L ℝ≥0) (ρ : ℝ≥0) {p : L × L} :
    p ∈ valuation_bounded_pair_subring w ρ ↔ w p.1 ≤ 1 ∧ w p.2 ≤ 1 ∧ w (p.1 - p.2) ≤ ρ := Iff.rfl

theorem eval_bounded_triple_inequality (s : ultrametric_data) {g : ℕ} {L : Type*} [Field L] (w : Valuation L ℝ≥0) (ρ : ℝ≥0) (ι : dual_algebraic_closure_Q →+* L)
    (hι : ∀ a, w (ι a) = s.v a) (X : Fin g → L) (t : Fin g → dual_algebraic_closure_Q) (hX : ∀ i, w (X i) ≤ 1)
    (ht : ∀ i, s.v (t i) ≤ 1) (fderiv_input : ∀ i, w (X i - ι (t i)) ≤ ρ) (z : L) (e : dual_algebraic_closure_Q) (hz : w z ≤ 1)
    (he : s.v e ≤ 1) (h_pos_im : w (z - ι e) ≤ ρ) {N : (MvPolynomial (Fin g) dual_algebraic_closure_Q)[X]} (hN : N ∈ bounded_poly_in_X_subring s g) :
    w (N.eval₂ (MvPolynomial.eval₂Hom ι X) z) ≤ 1 ∧ s.v ((N.map (MvPolynomial.eval t)).eval e) ≤ 1 ∧
      w (N.eval₂ (MvPolynomial.eval₂Hom ι X) z - ι ((N.map (MvPolynomial.eval t)).eval e)) ≤ ρ := by
  set Φ : MvPolynomial (Fin g) dual_algebraic_closure_Q →+* L × L := MvPolynomial.eval₂Hom (ι.prod ι) fun i => (X i, ι (t i))
  have hmem : N.eval₂ Φ (z, ι e) ∈ valuation_bounded_pair_subring w ρ := by
    rw [eval₂_eq_sum_range]
    refine Subring.sum_mem _ fun k _ => Subring.mul_mem _ ?_
      (Subring.pow_mem _ ((valuation_bounded_pair_subring_iff w ρ).2 ⟨hz, by simpa [hι] using he, h_pos_im⟩) _)
    refine MvPolynomial.eval₂_mem (fun d _ => ?_) (fun i => (valuation_bounded_pair_subring_iff w ρ).2 ⟨hX i, by simpa [hι] using ht i, fderiv_input i⟩)
    exact (valuation_bounded_pair_subring_iff w ρ).2 ⟨by simpa [hι] using hN k d, by simpa [hι] using hN k d, by simp⟩
  have h1 : (N.eval₂ Φ (z, ι e)).1 = N.eval₂ (MvPolynomial.eval₂Hom ι X) z := by
    have hc : (RingHom.fst L L).comp Φ = MvPolynomial.eval₂Hom ι X :=
      MvPolynomial.ringHom_ext (fun a => by simp [Φ]) (fun i => by simp [Φ])
    have := Polynomial.hom_eval₂ N Φ (RingHom.fst L L) (z, ι e)
    rw [hc] at this; simpa using this
  have h2 : (N.eval₂ Φ (z, ι e)).2 = ι ((N.map (MvPolynomial.eval t)).eval e) := by
    have hc : (RingHom.snd L L).comp Φ = ι.comp (MvPolynomial.eval t) :=
      MvPolynomial.ringHom_ext (fun a => by simp [Φ]) (fun i => by simp [Φ])
    have := Polynomial.hom_eval₂ N Φ (RingHom.snd L L) (z, ι e)
    rw [hc] at this
    rw [eval_map, Polynomial.hom_eval₂]; simpa using this
  obtain ⟨m1, rho_inv_mul_eq_one, implication_chain_14⟩ := (valuation_bounded_pair_subring_iff w ρ).1 hmem
  rw [h1, h2, hι] at *
  exact ⟨m1, rho_inv_mul_eq_one, implication_chain_14⟩

theorem root_valuation_bound_for_monic_poly {L : Type*} [Field L] (w : Valuation L ℝ≥0) {p : L[X]} (hp : p.Monic)
    (hc : ∀ i, w (p.coeff i) ≤ 1) {x : L} (hx : p.eval x = 0) : w x ≤ 1 := by
  by_contra h
  push_neg at h
  have hx0 : x ≠ 0 := by rintro rfl; simp at h
  have hlt : w (∑ i ∈ Finset.range p.natDegree, p.coeff i * x ^ i) < w (x ^ p.natDegree) := by
    refine Valuation.map_sum_lt _ (by simp [hx0]) fun i hi => ?_
    rw [map_mul, map_pow, map_pow]
    calc w (p.coeff i) * w x ^ i ≤ 1 * w x ^ i := mul_le_mul_of_nonneg_right (hc i) (by positivity)
      _ = w x ^ i := one_mul _
      _ < w x ^ p.natDegree := pow_lt_pow_right₀ h (Finset.mem_range.1 hi)
  have heval : p.eval x = x ^ p.natDegree + ∑ i ∈ Finset.range p.natDegree, p.coeff i * x ^ i := by
    rw [eval_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree, one_mul, add_comm]
  have := Valuation.map_add_eq_of_lt_left w hlt
  rw [← heval, hx, map_zero] at this
  exact pow_ne_zero _ ((w.ne_zero_iff).2 hx0) (by rw [map_pow] at this; exact this.symm)

section Clear
variable {s : ultrametric_data} {g : ℕ} {E : Type*} [Field E] [Algebra dual_algebraic_closure_Q E] (u : Valuation E ℝ≥0) (T : Fin g → E)

def division_property (s : ultrametric_data) : Prop := ∀ x, u x ≤ 1 → ∃ A B : MvPolynomial (Fin g) dual_algebraic_closure_Q,
  (∀ d, s.v (A.coeff d) ≤ 1 ∧ s.v (B.coeff d) ≤ 1) ∧ u (MvPolynomial.aeval T B) = 1 ∧
    x * MvPolynomial.aeval T B = MvPolynomial.aeval T A

variable {u T}

theorem lattice_bound (fraction_surj : division_property u T s) (p : E[X]) (hp : ∀ i, u (p.coeff i) ≤ 1) :
    ∃ D ∈ bounded_coeff_subring_dual_hensel_bounded_subring s g, u (MvPolynomial.aeval T D) = 1 ∧ ∃ N ∈ bounded_poly_in_X_subring s g,
      N.map (MvPolynomial.aeval T).toRingHom = C (MvPolynomial.aeval T D) * p := by
  classical
  suffices h : ∀ I : Finset ℕ, ∃ D ∈ bounded_coeff_subring_dual_hensel_bounded_subring s g, u (MvPolynomial.aeval T D) = 1 ∧ ∃ N ∈ bounded_poly_in_X_subring s g,
      N.map (MvPolynomial.aeval T).toRingHom = C (MvPolynomial.aeval T D) * ∑ i ∈ I, monomial i (p.coeff i) by
    obtain ⟨D, hD, hu, N, hN, h⟩ := h p.support
    exact ⟨D, hD, hu, N, hN, by rw [h, ← p.as_sum_support]⟩
  intro I
  induction I using Finset.induction_on with
  | empty => exact ⟨1, Subring.one_mem _, by simp, 0, Subring.zero_mem _, by simp⟩
  | insert i I hi ih =>
    obtain ⟨D, hD, hu, N, hN, h⟩ := ih
    obtain ⟨A, B, hAB, hB, hx⟩ := fraction_surj _ (hp i)
    refine ⟨D * B, Subring.mul_mem _ hD fun d => (hAB d).2, by rw [map_mul, map_mul, hu, hB, one_mul],
      C B * N + C (D * A) * X ^ i, ?_, ?_⟩
    · exact Subring.add_mem _ (Subring.mul_mem _ (constant_map_preserves_bounded_subring fun d => (hAB d).2) hN)
        (Subring.mul_mem _ (constant_map_preserves_bounded_subring (Subring.mul_mem _ hD fun d => (hAB d).1))
          (Subring.pow_mem _ X_in_bounded_subring _))
    · rw [Finset.sum_insert hi, ← C_mul_X_pow_eq_monomial]
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, map_C, map_X, h]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, ← hx, C_mul]
      ring

theorem division_property_finite_set (fraction_surj : division_property u T s) (Ps : Finset E[X])
    (hPs : ∀ p ∈ Ps, ∀ i, u (p.coeff i) ≤ 1) :
    ∃ D ∈ bounded_coeff_subring_dual_hensel_bounded_subring s g, u (MvPolynomial.aeval T D) = 1 ∧ ∀ p ∈ Ps, ∃ N ∈ bounded_poly_in_X_subring s g,
      N.map (MvPolynomial.aeval T).toRingHom = C (MvPolynomial.aeval T D) * p := by
  classical
  induction Ps using Finset.induction_on with
  | empty => exact ⟨1, Subring.one_mem _, by simp, by simp⟩
  | insert p Ps hp ih =>
    obtain ⟨D, hD, hu, h⟩ := ih fun q hq => hPs q (Finset.mem_insert_of_mem hq)
    obtain ⟨D', hD', hu', N', hN', h'⟩ := lattice_bound fraction_surj p (hPs p (Finset.mem_insert_self _ _))
    refine ⟨D * D', Subring.mul_mem _ hD hD', by rw [map_mul, map_mul, hu, hu', one_mul], fun q hq => ?_⟩
    rcases Finset.mem_insert.1 hq with rfl | hq
    · refine ⟨C D * N', Subring.mul_mem _ (constant_map_preserves_bounded_subring hD) hN', ?_⟩
      rw [Polynomial.map_mul, h', map_C]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, C_mul]; ring
    · obtain ⟨N, hN, h_log_le_transfer⟩ := h q hq
      refine ⟨C D' * N, Subring.mul_mem _ (constant_map_preserves_bounded_subring hD') hN, ?_⟩
      rw [Polynomial.map_mul, h_log_le_transfer, map_C]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, C_mul]; ring

end Clear

theorem adjoin_range_eq_top_dual_hensel_bounded_subring {F : Type*} [Field F] [Algebra dual_algebraic_closure_Q F] {g : ℕ} (T : Fin g → F) :
    adjoin dual_algebraic_closure_Q (Set.range fun i => (⟨T i, subset_adjoin dual_algebraic_closure_Q _ ⟨i, rfl⟩⟩ : adjoin dual_algebraic_closure_Q (Set.range T))) = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  have hle : adjoin dual_algebraic_closure_Q (Set.range T) ≤ (adjoin dual_algebraic_closure_Q (Set.range fun i =>
      (⟨T i, subset_adjoin dual_algebraic_closure_Q _ ⟨i, rfl⟩⟩ : adjoin dual_algebraic_closure_Q (Set.range T)))).map (adjoin dual_algebraic_closure_Q (Set.range T)).val := by
    rw [adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact ⟨_, subset_adjoin dual_algebraic_closure_Q _ ⟨i, rfl⟩, rfl⟩
  obtain ⟨m, hm, h_deriv_on_ratfunc⟩ := hle x.2
  rwa [show m = x from Subtype.ext h_deriv_on_ratfunc] at hm

set_option maxHeartbeats 1000000 in
theorem opaque_main_result_3 (hP : valuation_reduction_lift) (hR : hensel_lemma_root_existence) : dual_prop_o_dual_space_heights_2 := by
  intro _ h_norm_bound_20 hGE h_intro_15 all_evals_vanish h_conjugation hEF F _ _ s v g T S c hch hS hc0 hc1
  classical
  obtain ⟨y, hy⟩ := hch.etale
  set K := adjoin dual_algebraic_closure_Q (Set.range T) with hK
  set h_kronecker_mem : Fin g → K := fun i => ⟨T i, subset_adjoin dual_algebraic_closure_Q _ ⟨i, rfl⟩⟩ with h_subset_def
  have h_adjoin_eq_top_4 : adjoin dual_algebraic_closure_Q (Set.range h_kronecker_mem) = ⊤ := adjoin_range_eq_top_dual_hensel_bounded_subring T
  have aeval_map_eq_2 : ∀ P : MvPolynomial (Fin g) dual_algebraic_closure_Q, algebraMap K F (MvPolynomial.aeval h_kronecker_mem P) = MvPolynomial.aeval T P := fun P => by
    induction P using MvPolynomial.induction_on with
    | C a => rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C, ← IsScalarTower.algebraMap_apply]
    | add P P' h h' => simp only [map_add, h, h']
    | mul_X P i h => simp only [map_mul, h, MvPolynomial.aeval_X]; rfl
  have hinj : Function.Injective (MvPolynomial.aeval (R := dual_algebraic_closure_Q) h_kronecker_mem) := by
    have h' : AlgebraicIndependent dual_algebraic_closure_Q (IsScalarTower.toAlgHom dual_algebraic_closure_Q K F ∘ h_kronecker_mem) := hch.frame.basis.1
    exact algebraicIndependent_iff_injective_aeval.1 (h'.of_comp _)
  set u := v.comap (algebraMap K F) with hu
  have subring_condition : kahler_metric_condition s.v u h_kronecker_mem := fun P => by
    rw [hu, Valuation.comap_apply, aeval_map_eq_2]; exact hch.gauss_norm P
  obtain ⟨h_alg_closure, fraction_surj⟩ := all_evals_vanish dual_algebraic_closure_Q K g h_kronecker_mem s s.v u (h_intro_15 s).1 h_adjoin_eq_top_4 subring_condition
  obtain ⟨-, hrep⟩ := h_conjugation K F s v y h_alg_closure hy
  choose! a b hab using fun r (hr : r ∈ S) => hrep r (hS r hr)
  set q := minpoly K y with hq
  set Ps : Finset K[X] := insert q (S.image a ∪ S.image b) with ps_def_eq
  have mem_insert_self_2 : q ∈ Ps := Finset.mem_insert_self _ _
  have h_maps_to_ps_2 : ∀ r ∈ S, a r ∈ Ps := fun r hr =>
    Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hr))
  have h_maps_to_ps : ∀ r ∈ S, b r ∈ Ps := fun r hr =>
    Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hr))
  have hPs : ∀ p ∈ Ps, ∀ i, u (p.coeff i) ≤ 1 := by
    intro p hp i
    rcases Finset.mem_insert.1 hp with rfl | hp
    · exact hy.2.2.1 i
    · rcases Finset.mem_union.1 hp with hp | hp <;> obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hp
      exacts [((hab r hr).1 i).1, ((hab r hr).1 i).2]
  obtain ⟨D, hD, h_dual_deriv_2, hN⟩ := division_property_finite_set (s := s) fraction_surj Ps hPs
  choose! N h_is_integral_21 h_12 using hN
  set d := MvPolynomial.aeval h_kronecker_mem D with hd
  have h_etale_chart_2 : v (algebraMap K F d) = 1 := h_dual_deriv_2
  have eval_eq_3 : ∀ M : (MvPolynomial (Fin g) dual_algebraic_closure_Q)[X], M.eval₂ (MvPolynomial.aeval T).toRingHom y =
      aeval y (M.map (MvPolynomial.aeval h_kronecker_mem).toRingHom) := fun M => by
    rw [aeval_def, eval₂_map, show (algebraMap K F).comp (MvPolynomial.aeval h_kronecker_mem).toRingHom =
      (MvPolynomial.aeval T).toRingHom from RingHom.ext fun P => aeval_map_eq_2 P]
  set Q := N q with q_zero_eq
  set G := derivative Q * (∏ r ∈ S, N (b r)) * C D with h_zero
  have map_q_eq_eg : Q.map (MvPolynomial.aeval h_kronecker_mem).toRingHom = C d * q := h_12 q mem_insert_self_2
  have hlc : Q.leadingCoeff = D := hinj (by
    have := congrArg leadingCoeff map_q_eq_eg
    rwa [leadingCoeff_map_of_injective (f := (MvPolynomial.aeval h_kronecker_mem).toRingHom) hinj, leadingCoeff_mul,
      leadingCoeff_C, (minpoly.monic hy.1).leadingCoeff, mul_one] at this)
  have hvy : v y ≤ 1 := root_valuation_bound_for_monic_poly v ((minpoly.monic hy.1).map _)
    (fun i => by rw [coeff_map]; exact hy.2.2.1 i) (by rw [eval_map, ← aeval_def, minpoly.aeval])
  have h_integrable_on_3 : G ∈ bounded_poly_in_X_subring s g := Subring.mul_mem _ (Subring.mul_mem _
    (derivative_preserves_bounded_subring (h_is_integral_21 q mem_insert_self_2)) (Subring.prod_mem _ fun r hr => h_is_integral_21 _ (h_maps_to_ps r hr)))
    (constant_map_preserves_bounded_subring hD)
  have h_log_height_nonneg_2 : Q.eval₂ (MvPolynomial.aeval T).toRingHom y = 0 := by
    rw [eval_eq_3, map_q_eq_eg, map_mul, aeval_C, minpoly.aeval, mul_zero]
  have h_aeval_leading_coeff : v (MvPolynomial.aeval T Q.leadingCoeff) = 1 := by rw [hlc, ← aeval_map_eq_2]; exact h_etale_chart_2
  have hb : ∀ r ∈ S, v (aeval y ((N (b r)).map (MvPolynomial.aeval h_kronecker_mem).toRingHom)) = 1 := fun r hr => by
    rw [h_12 _ (h_maps_to_ps r hr), map_mul, aeval_C, map_mul, h_etale_chart_2, one_mul]; exact (hab r hr).2.1
  have h_unipotent_radical_subgroup : v (G.eval₂ (MvPolynomial.aeval T).toRingHom y) = 1 := by
    rw [eval_eq_3]
    have e1 : G.map (MvPolynomial.aeval h_kronecker_mem).toRingHom = C d * derivative q *
        (∏ r ∈ S, (N (b r)).map (MvPolynomial.aeval h_kronecker_mem).toRingHom) * C d := by
      rw [h_zero, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_prod, map_C, ← derivative_map, map_q_eq_eg,
        derivative_C_mul]; rfl
    rw [e1, map_mul, map_mul, map_mul, aeval_C, map_prod, map_mul, map_mul, map_mul, map_prod, h_etale_chart_2,
      Finset.prod_eq_one hb, hy.2.2.2, mul_one, mul_one, mul_one]
    all_goals (try rw [aeval_C]); all_goals (try exact h_etale_chart_2)
  obtain ⟨t, η, ht, hη, h_matrix_eq_5, h_diff_det, h_aeval_ne_zero⟩ := hP F s v g T y Q G hch.place.const hch.frame.mem hvy
    (fun k d => h_is_integral_21 q mem_insert_self_2 k d) (fun k d => h_integrable_on_3 k d) h_log_height_nonneg_2 h_aeval_leading_coeff h_unipotent_radical_subgroup
  rw [hlc] at h_diff_det
  set prime_valuation_condition_valuation_integrality_bounds_5 : Fin g → K := fun i => (h_kronecker_mem i - algebraMap dual_algebraic_closure_Q K (t i)) / algebraMap dual_algebraic_closure_Q K c with h_aux_def
  have h_alg_map_in_e : algebraMap dual_algebraic_closure_Q K c ≠ 0 := (_root_.map_ne_zero _).2 hc0
  have h_expr_eq : ∀ i, h_kronecker_mem i = algebraMap dual_algebraic_closure_Q K c * prime_valuation_condition_valuation_integrality_bounds_5 i + algebraMap dual_algebraic_closure_Q K (t i) := fun i => by
    simp only [h_aux_def]; rw [mul_comm, div_mul_cancel₀ _ h_alg_map_in_e, sub_add_cancel]
  have h_adjoin_eq_top_2 : adjoin dual_algebraic_closure_Q (Set.range prime_valuation_condition_valuation_integrality_bounds_5) = ⊤ := by
    rw [eq_top_iff, ← h_adjoin_eq_top_4, adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    rw [h_expr_eq i]
    exact add_mem (mul_mem (IntermediateField.algebraMap_mem _ _) (subset_adjoin _ _ ⟨i, rfl⟩))
      (IntermediateField.algebraMap_mem _ _)
  have h_alg_independent_3 : AlgebraicIndependent dual_algebraic_closure_Q prime_valuation_condition_valuation_integrality_bounds_5 := by
    rw [algebraicIndependent_iff_injective_aeval]
    let σ : MvPolynomial (Fin g) dual_algebraic_closure_Q →ₐ[dual_algebraic_closure_Q] MvPolynomial (Fin g) dual_algebraic_closure_Q :=
      MvPolynomial.aeval fun i => MvPolynomial.C c⁻¹ * (MvPolynomial.X i - MvPolynomial.C (t i))
    let τ : MvPolynomial (Fin g) dual_algebraic_closure_Q →ₐ[dual_algebraic_closure_Q] MvPolynomial (Fin g) dual_algebraic_closure_Q :=
      MvPolynomial.aeval fun i => MvPolynomial.C c * MvPolynomial.X i + MvPolynomial.C (t i)
    have h_tau_fixes_map : ∀ x, τ (σ x) = x := fun x => by
      have : τ.comp σ = AlgHom.id dual_algebraic_closure_Q _ := MvPolynomial.algHom_ext fun i => by
        simp only [σ, τ, AlgHom.comp_apply, MvPolynomial.aeval_X, map_mul, map_sub, MvPolynomial.aeval_C,
          MvPolynomial.algebraMap_eq, add_sub_cancel_right, ← mul_assoc, ← MvPolynomial.C_mul,
          inv_mul_cancel₀ hc0, MvPolynomial.C_1, one_mul, AlgHom.id_apply]
      exact congrArg (· x) this
    have hcomp : MvPolynomial.aeval prime_valuation_condition_valuation_integrality_bounds_5 = (MvPolynomial.aeval h_kronecker_mem).comp σ := MvPolynomial.algHom_ext fun i => by
      simp [σ, h_aux_def, div_eq_inv_mul]
    rw [hcomp, AlgHom.coe_comp]
    exact hinj.comp (Function.LeftInverse.injective h_tau_fixes_map)
  obtain ⟨kronecker_delta_index, hw0⟩ := hGE dual_algebraic_closure_Q K g prime_valuation_condition_valuation_integrality_bounds_5 s.v h_alg_independent_3 h_adjoin_eq_top_2
  obtain ⟨h_aux_elem, -⟩ := all_evals_vanish dual_algebraic_closure_Q K g prime_valuation_condition_valuation_integrality_bounds_5 s s.v kronecker_delta_index (h_intro_15 s).1 h_adjoin_eq_top_2 hw0
  have h_fiber_data : matrix_submodule_retraction kronecker_delta_index prime_valuation_condition_valuation_integrality_bounds_5 := hEF.2 K s kronecker_delta_index g prime_valuation_condition_valuation_integrality_bounds_5 h_adjoin_eq_top_2 hw0
  obtain ⟨w, hw⟩ := h_norm_bound_20 K (AlgebraicClosure K) kronecker_delta_index
  set ι : dual_algebraic_closure_Q →+* AlgebraicClosure K := (algebraMap K (AlgebraicClosure K)).comp (algebraMap dual_algebraic_closure_Q K) with h_renamed_2
  have hι : ∀ x, w (ι x) = s.v x := fun x => by rw [h_renamed_2, RingHom.comp_apply, hw, h_aux_elem.const]
  set is_admissible_parametrization : Fin g → AlgebraicClosure K := fun i => algebraMap K (AlgebraicClosure K) (h_kronecker_mem i) with h_admissible_param_def
  have h_phi_eq_i : (algebraMap K (AlgebraicClosure K)).comp (MvPolynomial.aeval h_kronecker_mem).toRingHom =
      MvPolynomial.eval₂Hom ι is_admissible_parametrization :=
    MvPolynomial.ringHom_ext (fun x => by simp [h_renamed_2]) (fun i => by simp [h_admissible_param_def])
  have deriv_integrable_2 : ∀ i, w (is_admissible_parametrization i) ≤ 1 ∧ w (is_admissible_parametrization i - ι (t i)) ≤ s.v c := fun i => by
    have h1 : w (is_admissible_parametrization i - ι (t i)) ≤ s.v c := by
      have e : is_admissible_parametrization i - ι (t i) = algebraMap K (AlgebraicClosure K) (algebraMap dual_algebraic_closure_Q K c * prime_valuation_condition_valuation_integrality_bounds_5 i) := by
        show algebraMap K _ (h_kronecker_mem i) - algebraMap K _ (algebraMap dual_algebraic_closure_Q K (t i)) = _
        rw [← map_sub, h_expr_eq i, add_sub_cancel_right]
      rw [e, hw, map_mul, h_aux_elem.const]
      calc s.v c * kronecker_delta_index (prime_valuation_condition_valuation_integrality_bounds_5 i) ≤ s.v c * 1 := mul_le_mul_of_nonneg_left (h_fiber_data.mem i) (by positivity)
        _ = s.v c := mul_one _
    refine ⟨?_, h1⟩
    have e : is_admissible_parametrization i = (is_admissible_parametrization i - ι (t i)) + ι (t i) := by ring
    rw [e]; exact Valuation.map_add_le _ (h1.trans hc1.le) (by rw [hι]; exact ht i)
  have hcong : ∀ {M : (MvPolynomial (Fin g) dual_algebraic_closure_Q)[X]}, M ∈ bounded_poly_in_X_subring s g → ∀ z : AlgebraicClosure K,
      w z ≤ 1 → w (z - ι η) ≤ s.v c → w (M.eval₂ (MvPolynomial.eval₂Hom ι is_admissible_parametrization) z) ≤ 1 ∧
        s.v ((M.map (MvPolynomial.eval t)).eval η) ≤ 1 ∧
        w (M.eval₂ (MvPolynomial.eval₂Hom ι is_admissible_parametrization) z - ι ((M.map (MvPolynomial.eval t)).eval η)) ≤ s.v c :=
    fun hM z hz h_pos_im => eval_bounded_triple_inequality s w (s.v c) ι hι is_admissible_parametrization t (fun i => (deriv_integrable_2 i).1) ht (fun i => (deriv_integrable_2 i).2) z η hz
      hη h_pos_im hM
  have t_inv_sq_le : w (ι η) ≤ 1 := by rw [hι]; exact hη
  have h_bounded_poly_map := fun {M : (MvPolynomial (Fin g) dual_algebraic_closure_Q)[X]} (hM : M ∈ bounded_poly_in_X_subring s g) =>
    hcong hM (ι η) t_inv_sq_le (by simp)
  have h_intro_28 : ∀ p ∈ Ps, ∀ z, (N p).eval₂ (MvPolynomial.eval₂Hom ι is_admissible_parametrization) z =
      algebraMap K (AlgebraicClosure K) d * (p.map (algebraMap K (AlgebraicClosure K))).eval z := fun p hp z => by
    rw [← eval_map, ← h_phi_eq_i, ← Polynomial.map_map, h_12 p hp, Polynomial.map_mul, map_C, eval_mul, eval_C]
  have h_deriv_eval : ∀ z, (derivative Q).eval₂ (MvPolynomial.eval₂Hom ι is_admissible_parametrization) z =
      algebraMap K (AlgebraicClosure K) d * (derivative (q.map (algebraMap K (AlgebraicClosure K)))).eval z :=
    fun z => by
      rw [← eval_map, ← derivative_map, ← h_phi_eq_i, ← Polynomial.map_map, map_q_eq_eg, Polynomial.map_mul, map_C,
        derivative_C_mul, eval_mul, eval_C]
  have h_phi_d_ne_zero : MvPolynomial.eval₂Hom ι is_admissible_parametrization D = algebraMap K (AlgebraicClosure K) d := by rw [← h_phi_eq_i]; rfl
  have hunit : ∀ x x' : ℝ≥0, x ≤ 1 → x' ≤ 1 → x * x' = 1 → x = 1 ∧ x' = 1 := fun x x' hx hx' h =>
    ⟨le_antisymm hx (by calc 1 = x * x' := h.symm
        _ ≤ x := mul_le_of_le_one_right (by positivity) hx'),
      le_antisymm hx' (by calc 1 = x * x' := h.symm
        _ ≤ x' := mul_le_of_le_one_left (by positivity) hx)⟩
  have h_val_derivative : s.v (((derivative Q).map (MvPolynomial.eval t)).eval η) *
      (∏ r ∈ S, s.v (((N (b r)).map (MvPolynomial.eval t)).eval η)) * s.v (MvPolynomial.eval t D) = 1 := by
    rw [← h_aeval_ne_zero, h_zero, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_prod, map_C, eval_mul, eval_mul,
      eval_prod, eval_C, map_mul, map_mul, map_prod]
  have H_product_rule : ∏ r ∈ S, s.v (((N (b r)).map (MvPolynomial.eval t)).eval η) ≤ 1 :=
    Finset.prod_le_one' fun r hr => (h_bounded_poly_map (h_is_integral_21 _ (h_maps_to_ps r hr))).2.1
  obtain ⟨h12, -⟩ := hunit _ _ (mul_le_one' (h_bounded_poly_map (derivative_preserves_bounded_subring (h_is_integral_21 q mem_insert_self_2))).2.1 H_product_rule)
    h_diff_det.le h_val_derivative
  obtain ⟨h_unit_2, hP1⟩ := hunit _ _ (h_bounded_poly_map (derivative_preserves_bounded_subring (h_is_integral_21 q mem_insert_self_2))).2.1 H_product_rule h12
  have hbt : ∀ r ∈ S, s.v (((N (b r)).map (MvPolynomial.eval t)).eval η) = 1 := fun r hr => by
    rw [← Finset.mul_prod_erase S _ hr] at hP1
    exact (hunit _ _ (h_bounded_poly_map (h_is_integral_21 _ (h_maps_to_ps r hr))).2.1
      (Finset.prod_le_one' fun r' hr' => (h_bounded_poly_map (h_is_integral_21 _ (h_maps_to_ps r' (Finset.mem_of_mem_erase hr')))).2.1) hP1).1
  have tower_degree_lower_bound : w (algebraMap K (AlgebraicClosure K) d) = 1 := by
    have h := (h_bounded_poly_map (constant_map_preserves_bounded_subring hD)).2.2
    rw [eval₂_C, map_C, eval_C, h_phi_d_ne_zero] at h
    have := Valuation.map_eq_of_sub_lt w (h.trans_lt (by rw [hι, h_diff_det]; exact hc1))
    rwa [hι, h_diff_det] at this
  have eval_le_sc : w ((q.map (algebraMap K (AlgebraicClosure K))).eval (ι η)) ≤ s.v c := by
    have h := (h_bounded_poly_map (h_is_integral_21 q mem_insert_self_2)).2.2
    rw [h_intro_28 q mem_insert_self_2, h_matrix_eq_5, map_zero, sub_zero, map_mul, tower_degree_lower_bound, one_mul] at h
    exact h
  have h_derivative_eval : w ((q.map (algebraMap K (AlgebraicClosure K))).derivative.eval (ι η)) = 1 := by
    have h := (h_bounded_poly_map (derivative_preserves_bounded_subring (h_is_integral_21 q mem_insert_self_2))).2.2
    rw [h_deriv_eval] at h
    have := Valuation.map_eq_of_sub_lt w (h.trans_lt (by rw [hι, h_unit_2]; exact hc1))
    rwa [map_mul, tower_degree_lower_bound, one_mul, hι, h_unit_2] at this
  have h_q_bound_9 : ∀ i, kronecker_delta_index (q.coeff i) ≤ 1 := fun i => by
    have h1 := (h_bounded_poly_map (constant_map_preserves_bounded_subring (h_is_integral_21 q mem_insert_self_2 i))).1
    rw [eval₂_C] at h1
    have e : MvPolynomial.eval₂Hom ι is_admissible_parametrization (Q.coeff i) =
        algebraMap K (AlgebraicClosure K) d * algebraMap K (AlgebraicClosure K) (q.coeff i) := by
      have hc := congrArg (·.coeff i) map_q_eq_eg
      simp only [coeff_map, coeff_C_mul] at hc
      rw [← map_mul, ← hc, ← h_phi_eq_i]; rfl
    rwa [e, map_mul, tower_degree_lower_bound, one_mul, hw] at h1
  obtain ⟨z, hz_3, h_exists_root, hz'⟩ := hR (AlgebraicClosure K) w (q.map (algebraMap K (AlgebraicClosure K))) (ι η)
    (s.v c) ((minpoly.monic hy.1).map _) (fun i => by rw [coeff_map, hw]; exact h_q_bound_9 i) t_inv_sq_le eval_le_sc hc1 h_derivative_eval
  have hzw : w z ≤ 1 := by
    have e : z = ι η - (ι η - z) := by ring
    rw [e]; exact Valuation.map_sub_le _ t_inv_sq_le (h_exists_root.trans hc1.le)
  have h_pos_im : w (z - ι η) ≤ s.v c := by rw [Valuation.map_sub_swap]; exact h_exists_root
  have h_root_3 : z ∈ (minpoly K y).aroots (AlgebraicClosure K) := by
    rw [mem_aroots]
    exact ⟨minpoly.ne_zero hy.1, by rw [aeval_def, ← eval_map]; exact hz_3⟩
  set ψ := (algHomAdjoinIntegralEquiv K hy.1).symm ⟨z, h_root_3⟩ with hψ
  set φ : F →ₐ[K] AlgebraicClosure K :=
    ψ.comp ((equivOfEq hy.2.1.symm).toAlgHom.comp topEquiv.symm.toAlgHom) with phi_def
  have cont_diff_at_two : φ y = z := by
    have e0 : topEquiv.symm y = (⟨y, trivial⟩ : (⊤ : IntermediateField K F)) := by
      apply topEquiv.injective; rw [AlgEquiv.apply_symm_apply]; rfl
    have e : (equivOfEq hy.2.1.symm) (topEquiv.symm y) = AdjoinSimple.gen K y := by rw [e0]; rfl
    have := algHomAdjoinIntegralEquiv_symm_apply_gen K hy.1 ⟨z, h_root_3⟩
    rw [← e] at this
    exact this
  have h_phi_le_s : ∀ x : K, φ (algebraMap K F x) = algebraMap K (AlgebraicClosure K) x := φ.commutes
  have phi_property_2 : ∀ x : dual_algebraic_closure_Q, φ (algebraMap dual_algebraic_closure_Q F x) = ι x := fun x => by
    rw [IsScalarTower.algebraMap_apply dual_algebraic_closure_Q K F, h_phi_le_s]; rfl
  have phi_aeval_commute : ∀ p : K[X], φ (aeval y p) = (p.map (algebraMap K (AlgebraicClosure K))).eval z := fun p => by
    rw [← Polynomial.aeval_algHom_apply, cont_diff_at_two, aeval_def, eval_map]
  set v' := w.comap (φ : F →+* AlgebraicClosure K) with hv'
  have v_eq_w_comp : ∀ x, v' x = w (φ x) := fun x => rfl
  have comap_eq_kronecker : v'.comap (algebraMap K F) = kronecker_delta_index := Valuation.ext fun x => by
    rw [Valuation.comap_apply, v_eq_w_comp, h_phi_le_s, hw]
  have h_jacobian_val_bounds : dual_integral_valuation_separable_condition K v' y := ⟨hy.1, hy.2.1, fun i => by rw [v_eq_w_comp, h_phi_le_s, hw]; exact h_q_bound_9 i, by
    rw [v_eq_w_comp, phi_aeval_commute, ← derivative_map]; exact hz'⟩
  have h_dual_compat_2 : dual_place_compatibility s (v'.comap (algebraMap K F)) := comap_eq_kronecker ▸ h_aux_elem
  obtain ⟨witness_2, -⟩ := h_conjugation K F s v' y h_dual_compat_2 h_jacobian_val_bounds
  have hframe := hEF.1 K F s v' y g prime_valuation_condition_valuation_integrality_bounds_5 h_dual_compat_2 h_jacobian_val_bounds (comap_eq_kronecker ▸ h_fiber_data)
  refine ⟨v', t, witness_2, ?_, ?_⟩
  · convert hframe using 1
    funext i
    simp only [Function.comp_apply, h_aux_def, map_div₀, map_sub, ← IsScalarTower.algebraMap_apply]
    rfl
  · intro r hr
    obtain ⟨-, -, h_hab_result⟩ := hab r hr
    obtain ⟨imaginary_part_inequality, main_implication_one_holds_number_theoretic_transfer, analytic_equiv_property_implication⟩ := hcong (h_is_integral_21 _ (h_maps_to_ps_2 r hr)) z hzw h_pos_im
    obtain ⟨hb1, -, h_growth_bound_12⟩ := hcong (h_is_integral_21 _ (h_maps_to_ps r hr)) z hzw h_pos_im
    rw [h_intro_28 _ (h_maps_to_ps_2 r hr)] at imaginary_part_inequality analytic_equiv_property_implication
    rw [h_intro_28 _ (h_maps_to_ps r hr)] at h_growth_bound_12
    set α := ((N (a r)).map (MvPolynomial.eval t)).eval η with hα
    set β := ((N (b r)).map (MvPolynomial.eval t)).eval η with h_degree_bound_39
    have hβ : s.v β = 1 := hbt r hr
    set bad_set := algebraMap K (AlgebraicClosure K) d * ((a r).map (algebraMap K (AlgebraicClosure K))).eval z
      with alpha_is_integral
    set lie_algebra_map_structure := algebraMap K (AlgebraicClosure K) d * ((b r).map (algebraMap K (AlgebraicClosure K))).eval z
      with h_sum_elim_comp
    have h_lie_map_eq_one : w lie_algebra_map_structure = 1 := by
      have := Valuation.map_eq_of_sub_lt w (h_growth_bound_12.trans_lt (by rw [hι, hβ]; exact hc1))
      rwa [hι, hβ] at this
    have hrel : φ r * lie_algebra_map_structure = bad_set := by
      have h := congrArg φ h_hab_result
      rw [map_mul, phi_aeval_commute, phi_aeval_commute] at h
      rw [alpha_is_integral, h_sum_elim_comp, ← h]; ring
    have hR1 : w (φ r) ≤ 1 := by
      have h := congrArg w hrel
      rw [map_mul, h_lie_map_eq_one, mul_one] at h
      rw [h]; exact imaginary_part_inequality
    have beta_ne_zero : ι β ≠ 0 := by
      intro h; have h' := hι β; rw [h, map_zero, hβ] at h'; exact zero_ne_one h'
    refine ⟨α / β, by rw [map_div₀, hβ, div_one]; exact main_implication_one_holds_number_theoretic_transfer, ?_⟩
    rw [v_eq_w_comp, map_sub, phi_property_2, map_div₀]
    have e : φ r - ι α / ι β = (φ r * (ι β - lie_algebra_map_structure) + (bad_set - ι α)) / ι β := by
      rw [eq_div_iff beta_ne_zero, sub_mul, div_mul_cancel₀ _ beta_ne_zero]
      linear_combination hrel
    rw [e, map_div₀, hι β, hβ, div_one]
    refine Valuation.map_add_le _ ?_ analytic_equiv_property_implication
    rw [map_mul]
    calc w (φ r) * w (ι β - lie_algebra_map_structure) ≤ 1 * s.v c :=
          mul_le_mul' hR1 (by rw [Valuation.map_sub_swap]; exact h_growth_bound_12)
      _ = s.v c := one_mul _

end bounded_height_framework_2.gaussian_theta_transformations.Dual.dual_approximation
