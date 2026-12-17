module
public import Proofs.place_bound_existence

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.chart_data_matrix_quadratic_forms
open diophantine_approximation_height_bounds NumberField MvPolynomial bounded_height_framework.V.chart_data_matrix_quadratic_forms.weak_weight_structure

theorem specialization_height_bound_holds : specialization_height_bound_height_bound_specialization := by
  classical
  intro P m k N f hf C
  obtain ⟨i₀, hi₀⟩ : ∃ i, f i ≠ 0 := by
    by_contra h
    push_neg at h
    exact hf (funext h)
  obtain ⟨j₀, sieve_bound⟩ := P.proper
  obtain ⟨Lr, hLr⟩ := uniform_nat_bound_finite_family C.r
  obtain ⟨full_reduction_construction, hLc⟩ := uniform_nat_bound_finite_family fun q : Fin C.finsupp_from_box × Fin N × Fin C.eval_sum_or_single => C.c q.1 q.2.1 q.2.2
  let e := (Fintype.equivFin
    {q : Fin C.finsupp_from_box × Fin C.eval_sum_or_single × Fin m // P.determinant_ratio (C.u q.1 q.2.1 q.2.2) ≠ 0}).symm
  let gen : (Fin (P.M + 1) ⊕ Fin (P.M + 1)) ⊕ (Fin N ⊕ Bool) ⊕
      ((Fin C.finsupp_from_box × Fin C.eval_sum_or_single × Fin m) ⊕ (Fin C.finsupp_from_box × Fin C.eval_sum_or_single × Fin m)) ⊕
      ((Fin C.finsupp_from_box × Fin C.eval_sum_or_single × Fin m × Fin P.n) ⊕ (Fin C.finsupp_from_box × Fin C.eval_sum_or_single × Fin m × Fin P.n)) → P.K :=
    Sum.elim (Sum.elim P.x fun b => (P.x b)⁻¹) <|
      Sum.elim (Sum.elim f fun c => bif c then (f i₀)⁻¹ else (aeval P.x (P.g j₀))⁻¹) <|
        Sum.elim
          (Sum.elim (fun q => P.determinant_ratio (C.u q.1 q.2.1 q.2.2))
            fun q => (P.determinant_ratio (C.u q.1 q.2.1 q.2.2))⁻¹)
          (Sum.elim (fun q => C.u q.1 q.2.1 q.2.2.1 q.2.2.2) fun q => (C.u q.1 q.2.1 q.2.2.1 q.2.2.2)⁻¹)
  refine ⟨_, C.den * (C.finsupp_from_box * C.eval_sum_or_single * Lr * full_reduction_construction + 1), fun a => C.u (e a).1.1 (e a).1.2.1 (e a).1.2.2,
    Finset.univ.image gen, Nat.mul_pos C.den_pos (Nat.succ_pos _), fun a i => (C.unit _ _ _ i).1,
    fun a => (e a).2, ?_⟩
  intro F _ _ z hG
  have mem : ∀ q, gen q ∈ z.A := fun q => hG _ (Finset.mem_image_of_mem gen (Finset.mem_univ q))
  have hx : ∀ b, P.x b ∈ z.A := fun b => mem (.inl (.inl b))
  have hxi : ∀ b, (P.x b)⁻¹ ∈ z.A := fun b => mem (.inl (.inr b))
  have hf : ∀ i, f i ∈ z.A := fun i => mem (.inr (.inl (.inl i)))
  have hfi : (f i₀)⁻¹ ∈ z.A := mem (.inr (.inl (.inr true)))
  have hgi : (aeval P.x (P.g j₀))⁻¹ ∈ z.A := mem (.inr (.inl (.inr false)))
  have left_kernel_of_one_minus_eps : ∀ t a l, P.determinant_ratio (C.u t a l) ∈ z.A := fun t a l => mem (.inr (.inr (.inl (.inl (t, a, l)))))
  have hJi : ∀ t a l, (P.determinant_ratio (C.u t a l))⁻¹ ∈ z.A :=
    fun t a l => mem (.inr (.inr (.inl (.inr (t, a, l)))))
  have hu : ∀ t a l i, C.u t a l i ∈ z.A := fun t a l i => mem (.inr (.inr (.inr (.inl (t, a, l, i)))))
  have hui : ∀ t a l i, (C.u t a l i)⁻¹ ∈ z.A := fun t a l i => mem (.inr (.inr (.inr (.inr (t, a, l, i)))))
  have hy : z.val (f i₀) ≠ 0 := (val_inverse z (hf i₀) hfi hi₀).2
  choose q_parameter bound_A_by_F squared_polynomial_bound hbF huF using fun w : FinitePlace F =>
    finite_place_bound_existence P C z hx hxi hf left_kernel_of_one_minus_eps hu hui hy (R := C.den * (C.finsupp_from_box * C.eval_sum_or_single * Lr * full_reduction_construction + 1))
      (Dvd.intro _ rfl) w
  choose binary_op_e_definable aI h_sum_bound_7 h_b_in_ideal using fun w : InfinitePlace F =>
    infinite_place_bound_existence P C z hx hxi hf left_kernel_of_one_minus_eps hy (R := C.den * (C.finsupp_from_box * C.eval_sum_or_single * Lr * full_reduction_construction + 1)) w
      (fun t ξ hξ => hLr t F w ξ hξ) (fun t i a ξ hξ => hLc (t, i, a) F w ξ hξ)
      (le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_left _ C.den_pos))
  refine ⟨fun h => hy (congrFun h i₀), fun a => (val_inverse z (left_kernel_of_one_minus_eps _ _ _) (hJi _ _ _) (e a).2).2,
    fun a i => (val_inverse z (hu _ _ _ _) (hui _ _ _ _) (C.unit _ _ _ i).1).2, ⟨j₀, ?_⟩,
    fun l w => e.symm ⟨(binary_op_e_definable w, aI w, l), h_sum_bound_7 w l⟩, fun l w => e.symm ⟨(q_parameter w, bound_A_by_F w, l), squared_polynomial_bound w l⟩, ?_, ?_, ?_⟩
  · rw [← (valuation_commutes_with_aeval_algebraic_independence_derivations_2 z P.x hx (P.g j₀)).2]
    exact (val_inverse z (valuation_commutes_with_aeval_algebraic_independence_derivations_2 z P.x hx (P.g j₀)).1 hgi sieve_bound).2
  · intro w i
    simpa only [Equiv.apply_symm_apply] using h_b_in_ideal w i
  · intro w i
    simpa only [Equiv.apply_symm_apply] using hbF w i
  · intro w hR hM l i
    simpa only [Equiv.apply_symm_apply] using huF w hR hM l i

end bounded_height_framework.V.chart_data_matrix_quadratic_forms
