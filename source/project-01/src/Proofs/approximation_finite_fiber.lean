import Proofs.diophantine_implication_chains
import Proofs.lifted_eval_transfer

set_option autoImplicit false
open MvPolynomial ideal_saturation_main_theorems.D.least_value_vanishing

namespace ideal_saturation_main_theorems.D

theorem base_hypotheses_imply_approximation_finite_fiber : base_hypotheses_bundle → approximation_with_finite_fiber := by
  classical
  intro _ μ ι K _ _ _ s a ψ Γ T ⟨⟨e, he⟩, d, gt_implies_trivial_gt⟩ fg E _ _ p x τ top torus_section
  have eval2_vanishing_specialized : ∀ (L : Type) [Field L] [CharZero L] (y : ι → L) γ P, eval γ (G a y P) = aeval (eval_sum_elim_poly a γ y) P := fun L _ _ => ev a
  obtain ⟨q, u, w, u0, period_matrix_col0, period_matrix_col1, proper_subgroup_existence⟩ := torus_section K (insert 2⁻¹ T) fg
  by_cases st : ∀ P, aeval x P = 0 → G a x P = 0
  swap
  · obtain ⟨P, p0, n⟩ := not_forall₂.1 st
    obtain ⟨β, n⟩ := ne_zero_iff.1 n
    refine ⟨(nested_aeval_evaluation_map a P).coeff β, u, fun i => w (.inl i), by rw [map_mul, ← co]; exact mul_ne_zero n u0, period_matrix_col0,
      Set.finite_empty.subset fun v ⟨S, o, sl, y, m, h, _⟩ => h ?_⟩
    rw [map_mul, ← co, generic_fiber d (R := G a y P) fun γ k => (eval2_vanishing_specialized K y _ P).trans (sl _ ((o.1 y m).1 γ k) P p0)]
    exact zero_mul _
  refine ⟨1, u, fun i => w (.inl i), by rwa [one_mul], period_matrix_col0, (proper_subgroup_existence.image (· ∘ Sum.inl)).subset fun v ⟨S, o, sl, y, m, h, ratio_le_sum_cross⟩ =>
    ⟨fun i => aeval y (w i) / aeval y u, fun O t => ?_, (funext ratio_le_sum_cross).symm⟩⟩
  rw [one_mul] at h
  obtain ⟨y', m', g'⟩ := o.2 O fun c k => t c (Finset.mem_insert_of_mem k)
  obtain ⟨l, hl⟩ := g'.2
  have integral_operator_analytic : aeval x (ψ l) ≠ 0 := fun z => by
    rw [sl y' m' _ z, map_zero] at hl
    exact zero_ne_one hl
  obtain ⟨q', u', w', a0, a1, -, a2⟩ := torus_section E (insert 2⁻¹ ({aeval x (ψ l), (aeval x (ψ l))⁻¹} ∪ Finset.univ.image x))
    ⟨Finset.univ.image x, by rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, top]⟩
  have term_inv := fun i => low he top st (Set.forall_mem_range.2 fun b => ⟨w' (.inl b), u', a0, a1 b, fin he d a0 (a2.image (· (.inl b))) fun γ k n =>
    ⟨fun i => eval (Rat.cast ∘ γ) (G a x (w' i)) / eval (Rat.cast ∘ γ) (G a x u'), fun O t => by
      have sig_pair_from_fin3 : ∀ i, x i ∈ O := fun i => t _ (by simp)
      simp only [eval2_vanishing_specialized] at n ⊢
      refine ⟨_, fun P z => (eval2_vanishing_specialized E x _ P).symm.trans ((congrArg _ (st P z)).trans (map_zero _)), n, gt_implies_trivial_gt E O x (t _ (Finset.mem_insert_self _ _)) ⟨sig_pair_from_fin3, l, ?_⟩ γ k,
        fun i => (mul_div_cancel₀ _ n).symm⟩
      have box_power := (O.valuation_le_one_iff _).2 (t (aeval x (ψ l))⁻¹ (by simp))
      rw [map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 integral_operator_analytic))] at box_power
      exact ((O.valuation_le_one_iff _).2 (t _ (by simp))).antisymm box_power, rfl⟩⟩) u0 (period_matrix_col1 i)
  obtain ⟨γ₀, e₀⟩ := (o.1 y' m').2 y m
  obtain ⟨γ, k, n⟩ := not_forall₂.1 (mt (generic_fiber d (R := G a y' u)) fun z => h (by rw [e₀, ← eval2_vanishing_specialized, z, map_zero]))
  rw [eval2_vanishing_specialized] at n
  have m₂ := (o.1 y' m').1 γ k
  refine ⟨_, sl _ m₂, n, gt_implies_trivial_gt K O y' (t _ (Finset.mem_insert_self _ _)) g' γ k, fun i => ?_⟩
  obtain ⟨γ₁, e₁⟩ := (o.1 y m).2 _ m₂
  have := congrArg (eval γ₁) ((term_inv i).card_product_bound_T a (sl y m))
  rw [map_mul, map_mul, eval_C, eval_C, eval2_vanishing_specialized, eval2_vanishing_specialized, ← e₁] at this
  beta_reduce
  rw [← mul_div_assoc, eq_div_iff h, mul_comm, this, mul_comm]

end ideal_saturation_main_theorems.D
