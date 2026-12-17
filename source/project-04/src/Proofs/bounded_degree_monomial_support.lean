import Proofs.empty_module_15
import Proofs.ideal_valuation_degree_bounds
set_option autoImplicit false
open MvPolynomial reduction_valuation_roth E291425 bounded_ackermann_dependence_framework
open Fintype (card)
open scoped Classical
noncomputable section
namespace effective_complexity_bounds.K

namespace linear_constraints
variable {σ τ K : Type} [Field K] [Algebra dual_algebraic_closure_Q K] [Fintype τ] {g : ℕ} {M : τ → MvPolynomial σ dual_algebraic_closure_Q}
theorem valuation_finsum (h : ∀ i, ∃ ν, M i = monomial ν 1) (d : ∀ i, (M i).totalDegree ≤ g) (c : card τ < g) : monomial_product_eval_multilinear_expansion_and_weighted_bounds g (∑ i, M i) := by
  refine ⟨totalDegree_finsetSum_le fun i _ => d i, fun m => ?_⟩
  choose ν e using h
  simp only [coeff_sum, e, coeff_monomial, Finset.sum_boole]
  rw [← Int.cast_natCast]
  exact int_natAbs_lt_implies_valuation ((Finset.card_le_univ _).trans_lt c)
theorem linear_plus_one_in (h : 3 ≤ g) (i : σ) : monomial_product_eval_multilinear_expansion_and_weighted_bounds g (X i + 1 : MvPolynomial σ dual_algebraic_closure_Q) := by
  have := valuation_finsum (g := g) (M := fun b : Bool => cond b (X i) 1) (Bool.forall_bool.2 ⟨⟨0, rfl⟩, _, rfl⟩)
    (Bool.forall_bool.2 ⟨(one_polynomial_valuation_bound (by omega)).1, (mvpoly_variable_in_norm_set (by omega) i).1⟩) h
  rwa [Fintype.sum_bool] at this
variable [Fintype σ]
theorem ideal_subset_vanishing_set (arbitrary_element_extension : effective_transfer_property) {a : σ → K} (s : ideal_generated_by_bounded_degree_elements_effective_complexity_bounds g (witt_ideal dual_algebraic_closure_Q a)) (h : ∀ i, ∃ ν, M i = monomial ν 1) (d : ∀ i, (M i).totalDegree < g)
    (l : card τ + card σ < g) : set_closed_under_vanishing_equivalence (U 9 g) {c : τ → dual_algebraic_closure_Q | aeval a (∑ i, c i • M i) = 0} := fun c c' joint_filter m => by
  refine (RingHom.ker_isPrime (aeval a : MvPolynomial σ dual_algebraic_closure_Q →ₐ[dual_algebraic_closure_Q] K)).isRadical
    ((vanishingIdeal_zeroLocus_eq_radical (K := dual_algebraic_closure_Q) _).le fun z o => ?_)
  obtain ⟨w, u⟩ := (arbitrary_element_extension dual_algebraic_closure_Q τ σ g l.le inferInstance).1 dual_algebraic_closure_Q c' c z joint_filter.symm
  have e : ∀ (c : τ → dual_algebraic_closure_Q) (z : σ → dual_algebraic_closure_Q), aeval (Sum.elim c z) (∑ i, X (.inl i) * rename Sum.inr (M i)) = aeval z (∑ i, c i • M i) := fun c z => by
    simp only [map_sum, map_mul, map_smul, aeval_X, aeval_rename]
    rfl
  have p : monomial_product_eval_multilinear_expansion_and_weighted_bounds g (∑ i, X (.inl i) * rename Sum.inr (M i)) := valuation_finsum (fun i => (h i).elim fun ν e => ⟨_, by
    rw [e, rename_monomial, X, monomial_mul, mul_one]⟩) (fun i => (totalDegree_mul _ _).trans (by
      have := totalDegree_rename_le (Sum.inr : σ → τ ⊕ σ) (M i)
      have := d i
      rw [totalDegree_X]; omega)) (by omega)
  have v : witt_ideal dual_algebraic_closure_Q a ≤ witt_ideal dual_algebraic_closure_Q w := s.le fun P n q => (aeval_rename Sum.inr (Sum.elim c w) P).symm.trans
    ((u _ (q.multi_poly_index_map (by omega) Sum.inr_injective)).1 ((aeval_rename Sum.inr (Sum.elim c' z) P).trans (o P n)))
  exact (e c' z).symm.trans ((u _ p).2 ((e c w).trans (v m)))
theorem le_of_le_default (g : ℕ) : (g + 1) ^ g + (g + g + 9) ≤ U 1 g :=
  have x : ∀ j, hilbert_function_degree_bounds.Le j (hilbert_function_degree_bounds.T 0 (U 0 g)) g := fun _ => .le_of_le_R ((U_lower_bound 0 g).trans (hilbert_function_degree_bounds.shifted_iterate_le_self 0 _))
  bounded_le_U_succ 0 4 ((((x 0).add .le_of_le_default).pow (x 1)).add (((x 1).add (x 1)).add .le_of_le_default))
theorem support_function_set {P : MvPolynomial σ dual_algebraic_closure_Q} (h : P.totalDegree ≤ g) (l : card σ ≤ g) : card P.support ≤ (g + 1) ^ g :=
  (Fintype.card_le_of_injective (fun (m : P.support) (i : σ) => (⟨m.1 i, Nat.lt_succ_of_le ((monomial_le_degreeOf i m.2).trans
    ((degreeOf_le_totalDegree P i).trans h))⟩ : Fin (g + 1))) fun _ _ e => Subtype.ext (Finsupp.ext fun i => congrArg Fin.val (congrFun e i))).trans
    (by rw [Fintype.card_fun, Fintype.card_fin]; exact Nat.pow_le_pow_right g.succ_pos l)
end linear_constraints
open linear_constraints
theorem binary_form_height_or_resultant_main (vanishing_ideal : effective_vanishing_ideal) (arbitrary_element_extension : effective_transfer_property) : effective_linear_relations := fun K σ κ _ _ _ _ g l a => by
  have n := linear_constraints.le_of_le_default g
  have n' := U_lower_bound 9 (U 1 g)
  refine ⟨fun s c m => ?_, fun P d s => ?_⟩
  · have e : ∀ c : σ → dual_algebraic_closure_Q, c ∈ LinearMap.ker (Fintype.linearCombination dual_algebraic_closure_Q a) ↔ aeval a (∑ i, c i • (X i : MvPolynomial σ dual_algebraic_closure_Q)) = 0 := fun c => by
      simp only [map_sum, map_smul, aeval_X]
      rfl
    have f := ideal_subset_vanishing_set (M := X) arbitrary_element_extension (s.2.mono (U_lower_bound 1 g)) (fun i => ⟨_, rfl⟩) (fun i => by rw [totalDegree_X]; omega) (by omega)
    refine Submodule.span_mono ?_ (((vanishing_ideal dual_algebraic_closure_Q σ κ (U 9 (U 1 g)) (by omega) inferInstance).2 (LinearMap.ker (Fintype.linearCombination dual_algebraic_closure_Q a))
      fun z z' u v => (e z').2 (f z z' u ((e z).1 v))).le m)
    exact fun c' o => ⟨o.1, fun i => (o.2 i).mono (lie_ideal_dimension_bounds (lie_ideal_dimension_bounds (c := 10) le_rfl))⟩
  have sp := support_function_set d (by omega)
  have e : ∀ c : Option P.support → dual_algebraic_closure_Q, aeval (fun o : Option σ => o.elim (aeval a P) a) (∑ o, c o • (o.elim (X none)
      fun m => rename some (monomial m.1 1) : MvPolynomial (Option σ) dual_algebraic_closure_Q)) = c none • aeval a P + aeval a (∑ m : P.support, monomial m.1 (c (some m))) :=
    fun c => by
      rw [Fintype.sum_option, map_add, map_sum, map_sum, map_smul]
      refine congrArg₂ (· + ·) (congrArg _ (aeval_X _ _)) (Finset.sum_congr rfl fun m _ => ?_)
      rw [show monomial m.1 (c (some m)) = c (some m) • monomial m.1 (1 : dual_algebraic_closure_Q) by rw [smul_monomial, smul_eq_mul, mul_one], map_smul, map_smul]
      exact congrArg _ (aeval_rename _ _ _)
  have f := ideal_subset_vanishing_set (M := fun o : Option P.support => o.elim (X none) fun m => rename some (monomial m.1 1)) arbitrary_element_extension (s.2.mono (U_lower_bound 1 g))
    (Option.forall.2 ⟨⟨_, rfl⟩, fun m => ⟨_, rename_monomial _ _ _⟩⟩) (Option.forall.2 ⟨(totalDegree_X _).trans_lt (by omega), fun m =>
      ((totalDegree_rename_le _ _).trans ((totalDegree_monomial_le _ _).trans ((le_totalDegree m.2).trans d))).trans_lt (by omega)⟩)
    (by rw [Fintype.card_option, Fintype.card_option]; omega)
  obtain ⟨c, c1, c2⟩ := (arbitrary_element_extension dual_algebraic_closure_Q (Option P.support) κ (U 9 (U 1 g)) (by rw [Fintype.card_option]; omega) inferInstance).2.1
    fun o => o.elim (-1) fun m => P.coeff m.1
  have matrix_divisibility_implies_subspace_preservation := (c2 _ (linear_plus_one_in (by omega) none)).1 (by simp)
  have four_element_fin_vector := (e c).symm.trans (f _ c c2 ((e _).trans (by
    exact (congrArg₂ (· + ·) (neg_one_smul dual_algebraic_closure_Q (aeval a P)) (congrArg (aeval a)
      ((Finset.sum_coe_sort P.support fun m => monomial m (P.coeff m)).trans P.support_sum_monomial_coeff))).trans (neg_add_cancel _))))
  rw [map_add, aeval_X, map_one, add_eq_zero_iff_eq_neg] at matrix_divisibility_implies_subspace_preservation
  rw [matrix_divisibility_implies_subspace_preservation, neg_one_smul, neg_add_eq_zero] at four_element_fin_vector
  have cf : ∀ n, (∑ m : P.support, monomial m.1 (c (some m))).coeff n = if h : n ∈ P.support then c (some ⟨n, h⟩) else 0 := fun n => by
    simp only [coeff_sum, coeff_monomial]
    split_ifs with h
    exacts [Eq.trans (Fintype.sum_eq_single (⟨n, h⟩ : P.support) fun m u => if_neg fun v => u (Subtype.ext v)) (if_pos rfl),
      Finset.sum_eq_zero fun m _ => if_neg fun v : m.1 = n => h (v ▸ m.2)]
  have eval_sum_poly : (∑ m : P.support, monomial m.1 (c (some m))).support ⊆ P.support := fun n m =>
    by_contra fun h => mem_support_iff.1 m ((cf n).trans (dif_neg h))
  refine ⟨_, ⟨(totalDegree_le_of_support_subset eval_sum_poly).trans (d.trans (U_lower_bound _ _)), fun n => ?_⟩, eval_sum_poly, four_element_fin_vector.symm⟩
  rw [cf]
  split_ifs
  exacts [(c1 _).mono (lie_ideal_dimension_bounds (lie_ideal_dimension_bounds (c := 10) le_rfl)), zero_valuation_bound (le_trans (by omega) (U_succ_lower_bound 69 g))]
end effective_complexity_bounds.K
