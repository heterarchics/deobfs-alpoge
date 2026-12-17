module
public import Proofs.witt_vector_coeff_transfer
import Proofs.weight_predicate_ideal

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.four_distinct_indices
open MvPolynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework.V.algebraic_independence_bounding
open bounded_height_framework.height_bound_implications.rational_point_def (local_chart_data_theta_series_lie_algebra witt_eval_hom_witt_vector_polynomial_idioms)

private theorem eval2_pderiv_nilpotent {R S σ : Type} [CommRing R] [CommRing S]
    [DecidableEq σ] (f : R →+* S) (x : σ → S) (l : σ) {d : S} (hd : d * d = 0)
    (F : MvPolynomial σ R) :
    eval₂ f (fun v => x v + if v = l then d else 0) F =
      eval₂ f x F + d * eval₂ f x (pderiv l F) := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add a b ha hb => simp only [eval₂_add, map_add, ha, hb]; ring
  | mul_X a v ha =>
    simp only [eval₂_mul, eval₂_X, ha, Derivation.leibniz, smul_eq_mul, eval₂_add, pderiv_X]
    by_cases h : v = l
    · subst h
      simp only [ite_true, Pi.single_eq_same, eval₂_one, mul_one]
      linear_combination (eval₂ f x (pderiv v a)) * hd
    · simp only [h, ite_false, Pi.single_apply, eval₂_zero, mul_zero, add_zero]
      ring

private theorem witt_verschiebung_additive {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
    (c e : WittVector p R) (j : ℕ) :
    WittVector.verschiebung^[j] (c + e) =
      WittVector.verschiebung^[j] c + WittVector.verschiebung^[j] e := by
  induction j with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply', ih, map_add]

private theorem witt_verschiebung_coeff {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
    (z w : WittVector p R) (j : ℕ) :
    (∀ k < j, (z + WittVector.verschiebung^[j] w).coeff k = z.coeff k) ∧
      (z + WittVector.verschiebung^[j] w).coeff j = z.coeff j + w.coeff 0 := by
  classical
  set a : WittVector p R := WittVector.mk p fun k => if k < j then z.coeff k else 0
  set b : WittVector p R := WittVector.mk p fun k => z.coeff (k + j)
  have hdis : ∀ c : WittVector p R, ∀ n,
      a.coeff n = 0 ∨ (WittVector.verschiebung^[j] c).coeff n = 0 := by
    intro c n
    by_cases hn : n < j
    · exact Or.inr (WittVector.iterate_verschiebung_coeff_eq_zero c hn)
    · left; simp [a, hn]
  have hcoeff : ∀ c : WittVector p R, ∀ n, (a + WittVector.verschiebung^[j] c).coeff n =
      a.coeff n + (WittVector.verschiebung^[j] c).coeff n :=
    fun c n => WittVector.coeff_add_of_disjoint n _ _ (hdis c)
  have hz : z = a + WittVector.verschiebung^[j] b := by
    ext n
    rw [hcoeff]
    by_cases hn : n < j
    · simp [a, hn, WittVector.iterate_verschiebung_coeff_eq_zero b hn]
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + j := ⟨n - j, by omega⟩
      rw [WittVector.iterate_verschiebung_coeff]
      simp [a, b, hn]
  have hsum : z + WittVector.verschiebung^[j] w = a + WittVector.verschiebung^[j] (b + w) := by
    rw [witt_verschiebung_additive, ← add_assoc, ← hz]
  refine ⟨fun k hk => ?_, ?_⟩
  · rw [hsum, hcoeff, WittVector.iterate_verschiebung_coeff_eq_zero _ hk]
    conv_rhs => rw [hz, hcoeff, WittVector.iterate_verschiebung_coeff_eq_zero _ hk]
  · rw [hsum, hcoeff]
    have h0 := WittVector.iterate_verschiebung_coeff (b + w) j 0
    rw [zero_add] at h0
    rw [h0, WittVector.add_coeff_zero]
    simp [a, b]

private theorem witt_eval_zero_coeff {p : ℕ} [Fact p.Prime] {K Ω ι : Type} [Field K] [Field Ω]
    [Algebra K Ω] (x : triplet_structure p ι Ω) (G : MvPolynomial ι (WittVector p K)) :
    (witt_eval_hom_witt_vector_polynomial_idioms p K x G).coeff 0 =
      aeval (fun l => (x l).coeff 0) (G.map WittVector.constantCoeff) := by
  have h1 : (witt_eval_hom_witt_vector_polynomial_idioms p K x G).coeff 0 = WittVector.constantCoeff (witt_eval_hom_witt_vector_polynomial_idioms p K x G) := rfl
  rw [h1, witt_eval_hom_witt_vector_polynomial_idioms, coe_eval₂Hom, eval₂_comp_left, aeval_def, eval₂_map]
  congr 1

theorem derivative_power_identity_witt_vectors : derivative_power_identity := by
  intro p _ m K Ω ι _ _ _ _ ρ x i l j hj
  classical
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  have : CharP (DualNumber Ω) p :=
    charP_of_injective_ringHom (f := TrivSqZeroExt.inlHom Ω Ω) TrivSqZeroExt.inl_injective p
  set h_coeff_5 : Ω →ₐ[K] DualNumber Ω := TrivSqZeroExt.inlAlgHom K Ω Ω with dual_alg_hom
  set F := ρ i with hF
  set v0 : tree_node_tree_pullback_submodule (fun _ : ι => m + 1) := ⟨(l, j), hj⟩ with cons_le_sum_pairs
  set P := witt_vector_coeff_extraction_number_field_approximation_and_witt_vectors (m := m) ρ i j with hP
  set b : tree_node_tree_pullback_submodule (fun _ : ι => m + 1) → Ω := fun v => (x v.1.1).coeff v.1.2 with hb
  set x' : triplet_structure p ι (DualNumber Ω) := fun l' => WittVector.map (h_coeff_5 : Ω →+* DualNumber Ω) (x l')
  set d : WittVector p (DualNumber Ω) :=
    WittVector.verschiebung^[j] (WittVector.teichmuller p DualNumber.eps) with hd
  set y : triplet_structure p ι (DualNumber Ω) := fun l' => x' l' + if l' = l then d else 0 with hy
  set y2 : triplet_structure p ι (DualNumber Ω) := fun l' => WittVector.mk p fun k =>
    h_coeff_5 ((x l').coeff k) + if l' = l ∧ k = j then DualNumber.eps else 0 with hy2
  have hι : ∀ Q : main_hypotheses_bundle_automorphic_transfer_framework_2 K (fun _ : ι => m + 1), aeval (fun v => h_coeff_5 (b v)) Q = h_coeff_5 (aeval b Q) := by
    intro Q
    rw [← AlgHom.comp_apply, comp_aeval]
  have h1 : ev K (fun _ : ι => m + 1) y2 P =
      h_coeff_5 (ev K (fun _ : ι => m + 1) x P) +
        DualNumber.eps * h_coeff_5 (ev K (fun _ : ι => m + 1) x (pderiv v0 P)) := by
    have existence_special_eigenvector : (fun v : tree_node_tree_pullback_submodule (fun _ : ι => m + 1) => (y2 v.1.1).coeff v.1.2) =
        fun v => h_coeff_5 (b v) + if v = v0 then DualNumber.eps else 0 := by
      funext v
      have hiff : v = v0 ↔ (v.1.1 = l ∧ v.1.2 = j) := by
        constructor
        · rintro rfl
          simp [cons_le_sum_pairs]
        · rintro ⟨e1, e2⟩
          exact Subtype.ext (Prod.ext e1 e2)
      simp only [hy2, WittVector.coeff_mk, hb]
      by_cases h : v.1.1 = l ∧ v.1.2 = j
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true (hiff.2 h))]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h),
          ite_eq_right_of_eq_false _ _ (eq_false (mt hiff.1 h))]
    have e1 : ev K (fun _ : ι => m + 1) y2 P =
        eval₂ (algebraMap K (DualNumber Ω)) (fun v => h_coeff_5 (b v) + if v = v0 then DualNumber.eps
          else 0) P := by
      rw [← existence_special_eigenvector]; rfl
    rw [e1, eval2_pderiv_nilpotent _ _ _ DualNumber.eps_mul_eps, ← aeval_def, ← aeval_def,
      hι, hι]
    rfl
  have h2 : ev K (fun _ : ι => m + 1) y2 P = (witt_eval_hom_witt_vector_polynomial_idioms p K y2 F).coeff j :=
    weight_predicate_ideal.ev_witt_map_coeff_commute y2 F hj
  have ht : ∀ l', WittVector.truncate (j + 1) (y2 l') = WittVector.truncate (j + 1) (y l') := by
    intro l'
    refine TruncatedWittVector.ext fun k => ?_
    simp only [WittVector.coeff_truncate, hy2, hy, WittVector.coeff_mk]
    by_cases hl : l' = l
    · subst hl
      have hc := witt_verschiebung_coeff (x' l') (WittVector.teichmuller p DualNumber.eps) j
      simp only [ite_true, true_and]
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 k.2) with hk | hk
      · rw [ite_eq_right_of_eq_false _ _ (eq_false (Nat.ne_of_lt hk)), add_zero, hc.1 _ hk]
        simp [x', WittVector.map_coeff]
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hk), hk, hc.2, WittVector.teichmuller_coeff_zero]
        simp [x', WittVector.map_coeff]
    · simp [hl, x', WittVector.map_coeff]
  have h3 : (witt_eval_hom_witt_vector_polynomial_idioms p K y2 F).coeff j = (witt_eval_hom_witt_vector_polynomial_idioms p K y F).coeff j := by
    have key : WittVector.truncate (j + 1) (witt_eval_hom_witt_vector_polynomial_idioms p K y2 F) =
        WittVector.truncate (j + 1) (witt_eval_hom_witt_vector_polynomial_idioms p K y F) := by
      simp only [witt_eval_hom_witt_vector_polynomial_idioms, coe_eval₂Hom]
      rw [eval₂_comp_left, eval₂_comp_left]
      congr 1
      funext l'
      exact ht l'
    have := congrArg (fun w => w.coeff (⟨j, Nat.lt_succ_self j⟩ : Fin (j + 1))) key
    simpa only [WittVector.coeff_truncate] using this
  have iterated_deriv_eq : d * d = 0 := by
    rw [hd, WittVector.iterate_verschiebung_mul, ← iterate_map_mul, ← map_mul,
      DualNumber.eps_mul_eps, WittVector.teichmuller_zero, iterate_map_zero, iterate_map_zero]
  have h4 : witt_eval_hom_witt_vector_polynomial_idioms p K y F = witt_eval_hom_witt_vector_polynomial_idioms p K x' F + d * witt_eval_hom_witt_vector_polynomial_idioms p K x' (pderiv l F) := by
    simp only [witt_eval_hom_witt_vector_polynomial_idioms, coe_eval₂Hom]
    exact eval2_pderiv_nilpotent _ x' l iterated_deriv_eq F
  have h5 : ∀ G, witt_eval_hom_witt_vector_polynomial_idioms p K x' G =
      WittVector.map (h_coeff_5 : Ω →+* DualNumber Ω) (witt_eval_hom_witt_vector_polynomial_idioms p K x G) := by
    intro G
    simp only [witt_eval_hom_witt_vector_polynomial_idioms, coe_eval₂Hom]
    rw [eval₂_comp_left]
    congr 1
  set vanishing_propagation := witt_eval_hom_witt_vector_polynomial_idioms p K x F
  set ax_schining_main := witt_eval_hom_witt_vector_polynomial_idioms p K x (pderiv l F)
  have reduction_coordinate_height_dichotomy : (witt_eval_hom_witt_vector_polynomial_idioms p K y F).coeff j =
      h_coeff_5 (vanishing_propagation.coeff j) + DualNumber.eps * h_coeff_5 (ax_schining_main.coeff 0 ^ p ^ j) := by
    rw [h4, h5, h5, hd, WittVector.iterate_verschiebung_mul_left,
      (witt_verschiebung_coeff _ _ j).2, WittVector.mul_coeff_zero,
      WittVector.teichmuller_coeff_zero, WittVector.iterate_frobenius_coeff,
      WittVector.map_coeff, WittVector.map_coeff, map_pow]
    rfl
  have h7 := congrArg TrivSqZeroExt.snd (h1.symm.trans (h2.trans (h3.trans reduction_coordinate_height_dichotomy)))
  simp only [dual_alg_hom, TrivSqZeroExt.inlAlgHom_apply, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl,
    TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inl, DualNumber.fst_eps,
    DualNumber.snd_eps] at h7
  simp only [smul_eq_mul, mul_zero, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, one_mul,
    zero_add, MulOpposite.op_pow, MulOpposite.unop_pow] at h7
  rw [pderiv_map, ← witt_eval_zero_coeff]
  exact h7

end bounded_height_framework.V.four_distinct_indices
