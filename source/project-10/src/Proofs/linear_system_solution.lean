module
public import Proofs.algebraic_independence_bounding

@[expose] public section

namespace bounded_height_framework.V.algebraic_independence_bounding
open Matrix Submodule Module

private theorem monotone_in_degree_parameter_height_bound_implication_chain {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ}
    (h : g ≤ g') (hx : bounded_dependence_with_constant g y x) : bounded_dependence_with_constant g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, ⟨hb.1.trans h, hb.2.trans (Nat.pow_le_pow_right two_pos h)⟩, hz⟩

private theorem zero_satisfies_degree_condition {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ} (hg : 1 ≤ g) :
    bounded_dependence_with_constant g y 0 := by
  refine ⟨MvPolynomial.X none, MvPolynomial.X_ne_zero _, ⟨?_, ?_⟩, by simp⟩
  · simpa using hg
  · simpa [MvPolynomial.support_X] using Nat.one_le_two_pow

private theorem matrix_det_in_intermediate_field_algebraic_independence_bounding {K n : Type} [Field K] [CharZero K] [Fintype n] [DecidableEq n]
    (L : IntermediateField ℚ K) (M : Matrix n n K) (hM : ∀ i j, M i j ∈ L) : M.det ∈ L := by
  rw [det_apply]
  refine sum_mem fun σ _ => ?_
  rw [Units.smul_def]
  exact zsmul_mem (prod_mem fun i _ => hM _ _) _

private theorem finite_rank_factorization {K μ ι : Type} [Field K] [Finite ι] (A : μ → ι → K) :
    ∃ (r : ℕ) (a : Fin r → μ) (h : Fin r → ι), Function.Injective h ∧
      (of fun i k => A (a i) (h k)).det ≠ 0 ∧
      ∀ m, A m ∈ span K (Set.range fun i => A (a i)) := by
  classical
  let _ := Fintype.ofFinite ι
  obtain ⟨κ, a, -, h_deformation, hind⟩ := exists_linearIndependent' K A
  have : Finite κ := hind.finite
  let _ := Fintype.ofFinite κ
  let B : Matrix κ ι K := of fun i j => A (a i) j
  have hcols : span K (Set.range B.col) = ⊤ := by
    refine eq_top_of_finrank_eq ?_
    rw [← rank_eq_finrank_span_cols, rank_eq_finrank_span_row, show B.row = A ∘ a from rfl,
      finrank_span_eq_card hind,
      finrank_fintype_fun_eq_card]
  obtain ⟨κ', f, hf, homogeneous_submodule_as_span, hli⟩ := exists_linearIndependent' K B.col
  let e := (Basis.mk hli (by rw [homogeneous_submodule_as_span, hcols])).indexEquiv (Pi.basisFun K κ)
  let n := Fintype.equivFin κ
  let S : Matrix κ κ K := of fun i k => B i (f (e.symm k))
  have hS : S.det ≠ 0 := by
    refine (isUnit_iff_isUnit_det S).1 (linearIndependent_cols_iff_isUnit.1 ?_) |>.ne_zero
    exact hli.comp _ e.symm.injective
  refine ⟨Fintype.card κ, a ∘ n.symm, f ∘ e.symm ∘ n.symm,
    hf.comp (e.symm.injective.comp n.symm.injective), ?_, fun m => ?_⟩
  · rwa [show (of fun i k => A ((a ∘ n.symm) i) ((f ∘ e.symm ∘ n.symm) k)) =
      S.submatrix n.symm n.symm from rfl, det_submatrix_equiv_self]
  · rw [show (fun i => A ((a ∘ n.symm) i)) = (A ∘ a) ∘ n.symm from rfl,
      n.symm.surjective.range_comp, h_deformation]
    exact subset_span ⟨m, rfl⟩

private theorem linear_system_solution_formula {K μ ι : Type} [Field K] [Fintype ι] {r : ℕ} (A : μ → ι → K)
    (b : μ → K) (a : Fin r → μ) (h : Fin r → ι) (hh : Function.Injective h)
    (det_bound_divisibility : (of fun i k => A (a i) (h k)).det ≠ 0)
    (h_deformation : ∀ m, A m ∈ span K (Set.range fun i => A (a i)))
    (h_solution_exists : ∃ c : ι → K, ∀ m, ∑ j, A m j * c j = b m) (m : μ) :
    ∑ j, A m j * Function.extend h (fun k => (of fun i k => A (a i) (h k)).det⁻¹ *
      ((of fun i k => A (a i) (h k)).updateCol k (b ∘ a)).det) 0 j = b m := by
  obtain ⟨c₀, hc₀⟩ := h_solution_exists
  set M : Matrix (Fin r) (Fin r) K := of fun i k => A (a i) (h k)
  set c := Function.extend h (fun k => M.det⁻¹ * (M.updateCol k (b ∘ a)).det) 0
  have hsum (v : ι → K) : ∑ j, v j * c j = ∑ k, v (h k) * (M.det⁻¹ * (M.updateCol k (b ∘ a)).det) :=
    (Fintype.sum_of_injective h hh _ _ (fun j hj => by simp [c, Function.extend_apply' _ _ _ hj])
      fun k => by simp [c, hh.extend_apply]).symm
  have height_bound_bilinear (i : Fin r) : ∑ j, A (a i) j * c j = ∑ j, A (a i) j * c₀ j := by
    have := congrFun (mulVec_cramer M (b ∘ a)) i
    simp only [mulVec, dotProduct, cramer_apply, Pi.smul_apply, smul_eq_mul,
      Function.comp_apply] at this
    rw [hsum, hc₀, ← inv_mul_cancel_left₀ det_bound_divisibility (b (a i)), ← this, Finset.mul_sum]
    simp [M, mul_left_comm]
  have key : ∀ v ∈ span K (Set.range fun i => A (a i)), ∑ j, v j * c j = ∑ j, v j * c₀ j := by
    intro v boolean_component_weight
    induction boolean_component_weight using Submodule.span_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; exact height_bound_bilinear i
    | zero => simp
    | add x y _ _ hx hy => simp [add_mul, Finset.sum_add_distrib, hx, hy]
    | smul t x _ hx => simp [mul_assoc, ← Finset.mul_sum, hx]
  rw [key _ (h_deformation m), hc₀]

theorem size_bound_class.lift_preserves_prop_f_algebraic_independence_bounding : size_bound_class.lift_preserves_prop_f_bounded_complexity_framework_2 := by
  intro G G' hG h_extra_17 hR E g L μ ι _ A b hcard h_p_divides h_solution_exists
  classical
  obtain ⟨r, a, h, hh, det_bound_divisibility, h_deformation⟩ := finite_rank_factorization A
  set M : Matrix (Fin r) (Fin r) E.K := of fun i k => A (a i) (h k)
  refine ⟨Function.extend h (fun k => M.det⁻¹ * (M.updateCol k (b ∘ a)).det) 0, fun j => ?_,
    linear_system_solution_formula A b a h hh det_bound_divisibility h_deformation h_solution_exists⟩
  have hr : Fintype.card (Fin r) ≤ g := (Fintype.card_le_of_injective h hh).trans hcard
  have hlt (n : ℕ) : n < G n :=
    (Nat.lt_add_of_pos_right two_pos).trans_le ((Nat.le_self_pow (by omega) _).trans (hG.1.2 n))
  have hle : G^[3] g ≤ G' g :=
    (Function.monotone_iterate_of_id_le (fun n => (hlt n).le) (by norm_num : 3 ≤ 99) g).trans
      (hG.2 g)
  by_cases hj : ∃ k, h k = j
  · obtain ⟨k, rfl⟩ := hj
    rw [hh.extend_apply]
    have hM (i l : Fin r) : M i l ∈ L ∧ bounded_dependence_with_constant g E.y (M i l) := (h_p_divides (a i)).2 (h l)
    have hU (i l : Fin r) : M.updateCol k (b ∘ a) i l ∈ L ∧
        bounded_dependence_with_constant g E.y (M.updateCol k (b ∘ a) i l) := by
      rw [updateCol_apply]
      split_ifs
      exacts [(h_p_divides (a i)).1, hM i l]
    have h_sum_in_span := (hR E g (Fin r)).2 M hr fun i l => (hM i l).2
    have hdU := (hR E g (Fin r)).2 _ hr fun i l => (hU i l).2
    have hinv := (h_extra_17 E (G g) _ _ h_sum_in_span h_sum_in_span).2.2.2.1
    refine ⟨mul_mem (inv_mem (matrix_det_in_intermediate_field_algebraic_independence_bounding L M fun i l => (hM i l).1))
      (matrix_det_in_intermediate_field_algebraic_independence_bounding L _ fun i l => (hU i l).1), monotone_in_degree_parameter_height_bound_implication_chain hle ?_⟩
    simpa [Function.iterate_succ_apply'] using
      (h_extra_17 E (G (G g)) _ _ hinv (monotone_in_degree_parameter_height_bound_implication_chain (hlt _).le hdU)).2.1
  · rw [Function.extend_apply' _ _ _ fun ⟨k, hk⟩ => hj ⟨k, hk⟩, Pi.zero_apply]
    exact ⟨zero_mem L, zero_satisfies_degree_condition _
      (((Nat.zero_le _).trans_lt (hlt (G (G g)))).trans_le hle)⟩

end bounded_height_framework.V.algebraic_independence_bounding
