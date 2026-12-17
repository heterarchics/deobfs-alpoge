module
public import Proofs.graded_witt_derivations

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.graded_submonoid_weight_frobenius
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ}

section frobenius
variable {S : Type} [CommRing S]

theorem frobenius_coeff_char_p_graded_submonoid_weight_frobenius_3 (hp : (p : S) = 0) (x : WittVector p S) (k : ℕ) :
    (WittVector.frobenius x).coeff k = x.coeff k ^ p := by
  nontriviality S
  haveI := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2 hp
  exact WittVector.coeff_frobenius_charP p x k

theorem iterated_frobenius_coeff_char_p (hp : (p : S) = 0) (i : ℕ) (x : WittVector p S) (k : ℕ) :
    ((⇑(WittVector.frobenius (p := p) (R := S)))^[i] x).coeff k = x.coeff k ^ p ^ i := by
  induction i generalizing x with
  | zero => simp
  | succ i ih => rw [Function.iterate_succ_apply, ih, frobenius_coeff_char_p_graded_submonoid_weight_frobenius_3 hp, ← pow_mul, pow_succ']

theorem multi_frobenius_coeff_char_p (hp : (p : S) = 0) (i : ι → ℕ) (z : triplet_structure p ι S) (l : ι) (k : ℕ) :
    (triplet_structure.main_conclusion_under_induction i z l).coeff k = (z l).coeff k ^ p ^ i l :=
  iterated_frobenius_coeff_char_p hp (i l) (z l) k

theorem multi_frobenius_is_additive (i : ι → ℕ) (x y : triplet_structure p ι S) : triplet_structure.main_conclusion_under_induction i (x + y) = triplet_structure.main_conclusion_under_induction i x + triplet_structure.main_conclusion_under_induction i y := by
  funext l
  simp only [triplet_structure.main_conclusion_under_induction, Pi.add_apply, iterate_map_add]

omit [Fact p.Prime] in
theorem char_p_preserved_under_algebra_map {A : Type} [CommRing A] (hp : (p : A) = 0) (S : Type) [CommRing S]
    [Algebra A S] : (p : S) = 0 := by
  simpa using congrArg (algebraMap A S) hp

end frobenius

variable {A : Type} [CommRing A]

omit [Fact p.Prime] in
theorem coeff_of_ghost_component (v : tree_node_tree_pullback_submodule dep) : (teichm_ller_lift p dep A v.1.1).coeff v.1.2 = X v := by
  exact (congrFun (WittVector.coeff_mk p _) _).trans (dif_pos v.2)

theorem ev_frobenius_expand_commutes (hp : (p : A) = 0) {S : Type} [CommRing S] [Algebra A S] (z : triplet_structure p ι S)
    (Q : main_hypotheses_bundle_automorphic_transfer_framework_2 A dep) : ev A dep (triplet_structure.main_conclusion_under_induction (fun _ => 1) z) Q = ev A dep z (expand p Q) := by
  show _ = ((ev A dep z).comp (expand p)) Q
  congr 1
  refine algHom_ext fun v => ?_
  rw [AlgHom.comp_apply, expand_X, map_pow, ev_coeff, ev_coeff, multi_frobenius_coeff_char_p (char_p_preserved_under_algebra_map hp S), pow_one]

variable (p dep A) in
def bool_indexed_witt_polynomial (b : Bool) : triplet_structure p ι (MvPolynomial (Bool × tree_node_tree_pullback_submodule dep) A) :=
  triplet_structure.map ((rename (Prod.mk b) : main_hypotheses_bundle_automorphic_transfer_framework_2 A dep →ₐ[A] _) : main_hypotheses_bundle_automorphic_transfer_framework_2 A dep →+* MvPolynomial (Bool × tree_node_tree_pullback_submodule dep) A)
    (teichm_ller_lift p dep A)

theorem expand_map_bool_witt_eq_frobenius (hp : (p : A) = 0) (b : Bool) :
    triplet_structure.map ((expand p (σ := Bool × tree_node_tree_pullback_submodule dep) (R := A) :) : _ →+* _) (bool_indexed_witt_polynomial p dep A b) =
      triplet_structure.main_conclusion_under_induction (fun _ => 1) (bool_indexed_witt_polynomial p dep A b) := by
  funext l
  ext1 k
  rw [multi_frobenius_coeff_char_p (char_p_preserved_under_algebra_map hp _), pow_one]
  simp only [triplet_structure.map, bool_indexed_witt_polynomial, WittVector.map_coeff, teichm_ller_lift, WittVector.coeff_mk, RingHom.coe_coe]
  split_ifs
  · exact (congrArg (expand p) (rename_X _ _)).trans
      ((expand_X p _).trans (congrArg (· ^ p) (rename_X _ _).symm))
  · rw [map_zero, map_zero, zero_pow (Fact.out : p.Prime).ne_zero]

theorem additive_evaluation_implies_product {T : main_hypotheses_bundle_automorphic_transfer_framework_2 A dep}
    (h : ev A dep (bool_indexed_witt_polynomial p dep A false + bool_indexed_witt_polynomial p dep A true) T =
      ev A dep (bool_indexed_witt_polynomial p dep A false) T * ev A dep (bool_indexed_witt_polynomial p dep A true) T)
    (S : Type) [CommRing S] [Algebra A S] (x y : triplet_structure p ι S) :
    ev A dep (x + y) T = ev A dep x T * ev A dep y T := by
  let ψ : MvPolynomial (Bool × tree_node_tree_pullback_submodule dep) A →ₐ[A] S :=
    aeval fun q => ((bif q.1 then y else x) q.2.1.1).coeff q.2.1.2
  have ht : ∀ b l, WittVector.truncate (dep l) (triplet_structure.map (ψ : _ →+* S) (bool_indexed_witt_polynomial p dep A b) l) =
      WittVector.truncate (dep l) ((bif b then y else x) l) := fun b l => by
    ext k
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, triplet_structure.map, WittVector.map_coeff]
    change ψ (rename (Prod.mk b) ((teichm_ller_lift p dep A l).coeff k)) = _
    rw [coeff_of_ghost_component (⟨(l, k), k.2⟩ : tree_node_tree_pullback_submodule dep)]
    exact (congrArg ψ (rename_X _ _)).trans (aeval_X _ _)
  have h' := congrArg ψ h
  rwa [map_mul, ev_commutes_with_alg_hom_graded_ideal_witt_constructions, ev_commutes_with_alg_hom_graded_ideal_witt_constructions, ev_commutes_with_alg_hom_graded_ideal_witt_constructions, triplet_structure.map_add_graded_ideal_witt_constructions, eval_congr_on_vars (K := A) (ht false),
    eval_congr_on_vars (K := A) (ht true), eval_congr_on_vars (K := A) (z' := x + y) fun l => by
      simp only [Pi.add_apply, map_add, ht, cond_false, cond_true]] at h'

theorem vanishing_pderiv_implies_pth_powers {σ : Type} (hp : (p : A) = 0) {T : MvPolynomial σ A}
    (h : ∀ v, pderiv v T = 0) : ∃ T', expand p T' = T := by
  classical
  have hd : ∀ a ∈ T.support, ∀ v, p ∣ a v := by
    intro a ha v
    by_contra boolean_component_weight
    have h1 : 1 ≤ a v := Nat.one_le_iff_ne_zero.2 fun h0 => boolean_component_weight (h0 ▸ dvd_zero p)
    have e := coeff_pderiv (i := v) T (a - Finsupp.single v 1)
    rw [h v, tsub_add_cancel_of_le (Finsupp.single_le_iff.2 h1), Finsupp.tsub_apply,
      Finsupp.single_eq_same, ← Nat.cast_add_one, Nat.sub_add_cancel h1] at e
    have hc := Nat.Coprime.cast (R := A) ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 boolean_component_weight)
    rw [hp, isCoprime_zero_left] at hc
    exact mem_support_iff.1 ha (hc.mul_left_eq_zero.1 e.symm)
  refine ⟨∑ a ∈ T.support, monomial (a.mapRange (· / p) (Nat.zero_div p)) (T.coeff a), ?_⟩
  conv_rhs => rw [T.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [expand_monomial]
  congr 2
  ext v
  simp [Nat.mul_div_cancel' (hd a ha v)]

theorem separability_of_expansion (hp : (p : A) = 0) {T : main_hypotheses_bundle_automorphic_transfer_framework_2 A dep} (h : multiplicative_evaluation_structure_graded_ideal_witt_constructions_3 p (expand p T)) : multiplicative_evaluation_structure_graded_ideal_witt_constructions_3 p T where
  zero := by
    simpa only [constantCoeff_eq, coeff_expand_zero p (Fact.out : p.Prime).ne_zero] using h.zero
  add := by
    refine additive_evaluation_implies_product (expand_injective (Fact.out : p.Prime).pos ?_)
    rw [map_mul, ev_commutes_with_alg_hom_graded_ideal_witt_constructions, ev_commutes_with_alg_hom_graded_ideal_witt_constructions, ev_commutes_with_alg_hom_graded_ideal_witt_constructions, triplet_structure.map_add_graded_ideal_witt_constructions, expand_map_bool_witt_eq_frobenius hp, expand_map_bool_witt_eq_frobenius hp,
      ← multi_frobenius_is_additive, ev_frobenius_expand_commutes hp, ev_frobenius_expand_commutes hp, ev_frobenius_expand_commutes hp]
    exact h.add _ _ _

theorem witt_expand_preimage [Fintype ι] [DecidableEq ι] (hp : (p : A) = 0) {T : main_hypotheses_bundle_automorphic_transfer_framework_2 A dep}
    (h : multiplicative_evaluation_structure_graded_ideal_witt_constructions_3 p T) (h1 : ∀ v, T.coeff (Finsupp.single v 1) = 0) :
    ∃ T' : main_hypotheses_bundle_automorphic_transfer_framework_2 A dep, multiplicative_evaluation_structure_graded_ideal_witt_constructions_3 p T' ∧ expand p T' = T := by
  obtain ⟨T', rfl⟩ := vanishing_pderiv_implies_pth_powers hp fun v =>
    pderiv_vanishes_when_derivative_vanishes (p := p) (fun u _ => by rw [h.derivation_product_rule_on_fraction_ring, h1, C_0, zero_mul]) v rfl
  exact ⟨T', separability_of_expansion hp h, rfl⟩

end entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.graded_submonoid_weight_frobenius
