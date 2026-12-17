module

public import Proofs.witt_bounded_forms

@[expose] public section

noncomputable section
namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds.algebraic_independence_bounding
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial
open bounded_height_framework.height_bound_implications.shift_invariance_bounds (witt_mv_polynomial)

private theorem ev_map_commute {p : ℕ} [Fact p.Prime] {K L S S' : Type} [Field K] [CommRing S]
    [CommRing S'] [Algebra K S] [Algebra K S'] (g : S →ₐ[K] S') (z : tree_truncation_data p L S)
    (A : computable_with_exp_bound K fun _ : L => 2) :
    g (ev K _ z A) = ev K _ (fun l => WittVector.map (g : S →+* S') (z l)) A := by
  rw [ev, ← AlgHom.comp_apply, comp_aeval]
  simp [ev, WittVector.map_coeff]

private theorem ev_truncate_congruence {p : ℕ} [Fact p.Prime] {K L S : Type} [Field K] [CommRing S]
    [Algebra K S] {z w : tree_truncation_data p L S} (h : ∀ l, ∀ j < 2, (z l).coeff j = (w l).coeff j)
    (A : computable_with_exp_bound K fun _ : L => 2) : ev K _ z A = ev K _ w A := by
  unfold ev
  congr 2
  funext v
  exact h _ _ v.2

private theorem ev_coeff_at_X {p : ℕ} [Fact p.Prime] {K L S : Type} [Field K] [CommRing S] [Algebra K S]
    (z : tree_truncation_data p L S) (v : tree_node_tree_pullback_submodule fun _ : L => 2) : ev K _ z (X v) = (z v.1.1).coeff v.1.2 :=
  aeval_X _ _

private theorem aeval_coeff_zero_vanishing_ball_containment_transcendence {p : ℕ} [Fact p.Prime] {ι κ S : Type} [Fintype κ]
    [CommRing S] (z : tree_truncation_data p (ι ⊕ Option κ) S) (hz : ∀ i, (z (.inr (some i))).coeff 0 = 0)
    (f : MvPolynomial (ι ⊕ Option κ) ℤ)
    (hf : ∀ m ∈ f.support, 1 ≤ ∑ i, m (.inr (some i))) : (aeval z f).coeff 0 = 0 := by
  have h : (aeval z f).coeff 0 = aeval (fun l => (z l).coeff 0) f := by
    change (WittVector.constantCoeff (p := p) (R := S)).toIntAlgHom (aeval z f) = _
    rw [← AlgHom.comp_apply, comp_aeval]
    rfl
  rw [h, aeval_def, eval₂_eq]
  refine Finset.sum_eq_zero fun m hm => ?_
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.one_le_iff_ne_zero.1 (hf m hm))
  exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finsupp.mem_support_iff.2 hi)
    (by rw [hz, zero_pow hi]))

theorem value_condition_implies_evaluation_coefficient_identity : value_condition := by
  intro hC _ ι κ _ _ c p _ S K _ _ x hx A
  have complex_sign_to_zmod2 : ∀ (F : MvPolynomial ι ℤ) (j : ℕ), j < 2 →
      ev K _ x ((def_witt_eval_poly p K F).coeff j) = (aeval x F).coeff j :=
    fun F j hj => (hC p K ι F).2.2 K x j hj
  let χ : Polynomial (Polynomial (witt_mv_polynomial K 2 ι)) →ₐ[K] Polynomial (Polynomial K) :=
    Polynomial.mapAlgHom (Polynomial.mapAlgHom (ev K _ x))
  let Q : tree_truncation_data p (ι ⊕ Option κ) (Polynomial (Polynomial K)) :=
    fun l => WittVector.map (χ : _ →+* _) (S.lifted_witt_vector_map K l)
  have hy : ∀ i, (Q (.inr (some i))).coeff 0 = 0 := by
    intro i
    dsimp only [Q, main_structure_prop.lifted_witt_vector_map]
    rw [WittVector.map_teichmuller, WittVector.teichmuller_coeff_zero]
    have h0 : ev K _ x ((def_witt_eval_poly p K (S.ρ i)).coeff 0) = 0 := by
      rw [complex_sign_to_zmod2 _ 0 (by norm_num), hx.1 _ ⟨i, rfl⟩]
      simp
    simp [χ, h0]
  have hη : ∀ l, ev K _ Q ((def_witt_eval_poly p K (S.η l)).coeff 0) = 0 := fun l => by
    rw [(hC p K (ι ⊕ Option κ) (S.η l)).2.2 _ Q 0 (by norm_num)]
    exact aeval_coeff_zero_vanishing_ball_containment_transcendence Q hy _ fun m hm => (S.support l m hm).1
  have hF : χ (ev K _ (S.lifted_witt_vector_map K) (S.shift K A)) =
      Polynomial.C (Polynomial.C (ev K _ x A)) := by
    have implication_chain : Polynomial.C (Polynomial.C (ev K _ x A)) =
        Algebra.ofId K (Polynomial (Polynomial K)) (ev K _ x A) := by
      simp [Polynomial.algebraMap_apply]
    rw [ev_map_commute χ, main_structure_prop.shift, ev_map_commute (ev K _ Q), implication_chain, ev_map_commute]
    refine ev_truncate_congruence (fun l j hj => ?_) A
    rw [map_add, WittVector.map_teichmuller, RingHom.coe_coe, hη, WittVector.teichmuller_zero,
      add_zero]
    simp only [WittVector.map_coeff, teichm_ller_lift, WittVector.coeff_mk, hj, ↓reduceDIte, RingHom.coe_coe]
    refine (ev_coeff_at_X (K := K) _ _).trans ?_
    dsimp only [Q, main_structure_prop.lifted_witt_vector_map]
    simp only [WittVector.map_coeff, χ, Polynomial.coe_mapAlgHom, Polynomial.map_C, teichm_ller_lift,
      WittVector.coeff_mk, hj, ↓reduceDIte, RingHom.coe_coe, RingHom.comp_apply]
    simp only [Algebra.ofId_apply, Polynomial.algebraMap_apply, Algebra.algebraMap_self,
      RingHom.id_apply]
    exact congrArg (fun a => Polynomial.C (Polynomial.C a)) (ev_coeff_at_X (K := K) x _)
  have hdx : ev K _ x ((def_witt_eval_poly p K S.Δ).coeff 0) = (aeval x S.Δ).coeff 0 :=
    complex_sign_to_zmod2 _ 0 (by norm_num)
  have log_height_bound_2 : ∀ j, ev K _ x (Polynomial.eval ((def_witt_eval_poly p K S.Δ).coeff 0)
      (Polynomial.reflect (2 * p) ((ev K _ (S.lifted_witt_vector_map K) (S.shift K A)).coeff j))) =
      Polynomial.eval ((aeval x S.Δ).coeff 0) (Polynomial.reflect (2 * p)
        ((Polynomial.C (Polynomial.C (ev K _ x A))).coeff j)) := by
    intro j
    rw [← hF, ← hdx]
    have h := Polynomial.eval₂_at_apply (p := Polynomial.reflect (2 * p)
      ((ev K _ (S.lifted_witt_vector_map K) (S.shift K A)).coeff j))
      (ev K (fun _ : ι => 2) x : _ →+* K) ((def_witt_eval_poly p K S.Δ).coeff 0)
    rw [RingHom.coe_coe] at h
    rw [← h, ← Polynomial.eval_map, ← Polynomial.reflect_map]
    simp [χ, Polynomial.coeff_map]
  rw [main_structure_prop.frobenius_like_operator, map_sum, Finset.sum_congr rfl fun j _ => log_height_bound_2 j,
    Finset.sum_eq_single_of_mem 0 (Finset.mem_range.2 (Fact.out : p.Prime).pos)
      fun j _ hj => by simp [Polynomial.coeff_C, hj]]
  rw [Polynomial.coeff_C_zero, Polynomial.reflect_C, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, mul_comm]

end bounded_height_framework.linear_recurrence_and_polynomial_bounds.algebraic_independence_bounding
