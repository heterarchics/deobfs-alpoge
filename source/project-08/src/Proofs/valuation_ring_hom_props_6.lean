module
public import Proofs.derivation_matrix_heights

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.heights_valuations_kahler
open NumberField Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding valuation_height_bounds_4.matrix_filtration_data

section Aux
variable {L F : Type} [Field L] [Field F]

private theorem val_mul_on_A_heights_valuations_kahler (z : valuation_data_diophantine_approximation_framework_2 L F) {x y : L} (hx : x ∈ z.A) (hy : y ∈ z.A) :
    z.val (x * y) = z.val x * z.val y := by
  simp only [valuation_data_diophantine_approximation_framework_2.val, hx, hy, z.A.mul_mem hx hy, ↓reduceDIte]
  rw [← map_mul]
  rfl

private theorem valuation_preserves_one_heights_valuations_kahler_4 (z : valuation_data_diophantine_approximation_framework_2 L F) : z.val 1 = 1 := by
  simp only [valuation_data_diophantine_approximation_framework_2.val, z.A.one_mem, ↓reduceDIte]
  rw [← map_one z.φ]
  rfl

private theorem valuation_preserves_division_heights_valuations_kahler (z : valuation_data_diophantine_approximation_framework_2 L F) {x u : L} (hx : x ∈ z.A) (hu : u ∈ z.A) (hu' : u⁻¹ ∈ z.A)
    (h0 : z.val u ≠ 0) : z.val (x / u) = z.val x / z.val u := by
  have kernel_nonzero : u ≠ 0 := by
    rintro rfl
    apply h0
    simp only [valuation_data_diophantine_approximation_framework_2.val, z.A.zero_mem, ↓reduceDIte]
    rw [← map_zero z.φ]
    rfl
  have hinv : z.val u⁻¹ = (z.val u)⁻¹ := by
    apply eq_inv_of_mul_eq_one_right
    rw [← val_mul_on_A_heights_valuations_kahler z hu hu', mul_inv_cancel₀ kernel_nonzero, valuation_preserves_one_heights_valuations_kahler_4]
  rw [div_eq_mul_inv, val_mul_on_A_heights_valuations_kahler z hx hu', hinv, div_eq_mul_inv]

end Aux

theorem derivation_matrix_implies_transfer_holds : derivation_matrix_implies_transfer := by
  intro hT k F L Z M ν _ _ _ _ _ _ _ _ _ D z 𝒰 co S Ξ c p v E h𝒰 hS distance_triangle_ineq h_stabilizer_3 h_j_bound_2 a b
    ha hb hunit
  have complex_sign_to_zmod2 : ∀ i, ∀ u ∈ Ξ i,
      z.val (D i u / u) = z.val (D i u) / z.val u ∧ z.val (D i u / u) ≠ 0 := by
    intro i u hu
    obtain ⟨witness_pair_2, h_second_2⟩ := h_stabilizer_3 i u hu
    obtain ⟨h_u_leq_abs_a, h_integrable_on_2, hu0, -, hDA⟩ := h𝒰 u witness_pair_2
    have hq := valuation_preserves_division_heights_valuations_kahler z (hDA i).1 h_u_leq_abs_a h_integrable_on_2 hu0
    refine ⟨hq, ?_⟩
    rw [hq]
    exact div_ne_zero (h𝒰 _ h_second_2).2.2.1 hu0
  have key : ∀ x : M → L, (∀ i, x i ∈ Ξ i) →
      cauchy_determinant p v (fun s => Sum.inr (co (x s))) = ∏ i, z.val (D i (x i) / x i) := by
    intro x hx
    have hA : ∀ i, x i ∈ z.A ∧ (x i)⁻¹ ∈ z.A ∧ ∀ s, D s (x i) ∈ z.A := fun i =>
      ⟨(h𝒰 _ (h_stabilizer_3 i _ (hx i)).1).1, (h𝒰 _ (h_stabilizer_3 i _ (hx i)).1).2.1,
        fun s => ((h𝒰 _ (h_stabilizer_3 i _ (hx i)).1).2.2.2.2 s).1⟩
    rw [← hT k L F M D Ξ z x distance_triangle_ineq hx hA]
    unfold cauchy_determinant
    congr 1
    ext s t
    simp only [Matrix.of_apply]
    rw [((h𝒰 _ (h_stabilizer_3 t _ (hx t)).1).2.2.2.2 s).2, (h𝒰 _ (h_stabilizer_3 t _ (hx t)).1).2.2.2.1]
  have kernel_nonzero : ∀ x : M → L, (∀ i, x i ∈ Ξ i) → ∏ i, z.val (D i (x i) / x i) ≠ 0 := fun x hx =>
    Finset.prod_ne_zero_iff.2 fun i _ => (complex_sign_to_zmod2 i _ (hx i)).2
  have h := h_j_bound_2 (fun w s => Sum.inr (co (a s w))) (fun w s => Sum.inr (co (b s w)))
    (fun w => by rw [key _ fun i => ha i w]; exact kernel_nonzero _ fun i => ha i w)
    (fun w => by rw [key _ fun i => hb i w]; exact kernel_nonzero _ fun i => hb i w)
  have hif : ∀ w : FinitePlace F,
      ¬ ((∀ j, c j ≠ 0 → w (c j) = 1) ∧ ∃ s, w (p (Sum.inr (co (b s w)))) ≠ 1) := by
    rintro w ⟨hc, s, hs⟩
    apply hs
    have h_u_mem := h𝒰 _ (h_stabilizer_3 s _ (hb s w)).1
    rw [h_u_mem.2.2.2.1]
    refine hunit w (fun e he => ?_) s
    obtain ⟨he0, j, hj⟩ := hS e he
    rw [← hj]
    exact hc j (hj ▸ he0)
  simp only [hif, ite_false, sub_zero] at h
  simp only [key _ fun i => ha i _, key _ fun i => hb i _, map_prod] at h
  have log_abs_norm_sum : ∀ w : InfinitePlace F, Real.log (∏ i, w (z.val (D i (a i w) / a i w))) =
      ∑ i, Real.log (w (z.val (D i (a i w) / a i w))) := fun w =>
    Real.log_prod fun i _ => (InfinitePlace.pos_iff.2 (complex_sign_to_zmod2 i _ (ha i w)).2).ne'
  have h_log_nonpos : ∀ w : FinitePlace F, Real.log (∏ i, w (z.val (D i (b i w) / b i w))) =
      ∑ i, Real.log (w (z.val (D i (b i w) / b i w))) := fun w =>
    Real.log_prod fun i _ => (FinitePlace.pos_iff.2 (complex_sign_to_zmod2 i _ (hb i w)).2).ne'
  simp only [log_abs_norm_sum, h_log_nonpos] at h
  have hfin : ∀ i ∈ (Finset.univ : Finset M),
      (fun w : FinitePlace F => Real.log (w (z.val (D i (b i w) / b i w)))).HasFiniteSupport := by
    intro i _
    refine ((Ξ i).finite_toSet.biUnion fun u hu =>
      FinitePlace.hasFiniteMulSupport (complex_sign_to_zmod2 i u hu).2).subset ?_
    intro w hw
    simp only [Function.mem_support] at hw
    simp only [Set.mem_iUnion]
    refine ⟨b i w, hb i w, ?_⟩
    intro h1
    simp only at h1
    exact hw (by rw [h1, Real.log_one])
  unfold normalized_log_sum_heights_valuations_kahler
  rw [← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  beta_reduce
  rw [Finset.sum_add_distrib, Finset.sum_comm, sum_finsum_comm _ _ hfin]
  simpa only [Finset.mul_sum] using h

end valuation_height_bounds_4.heights_valuations_kahler
