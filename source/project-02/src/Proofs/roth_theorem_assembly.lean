import Proofs.roth_theorem_height_bound

noncomputable section
namespace bounded_height_framework.V.height_bound_roth_theorem
open MvPolynomial NumberField Matrix bounded_height_framework.V.four_distinct_indices bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.height_bound_monomial_system
open Fintype (card)

namespace matrix_height_bound_criterion

variable {γ σ F : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] [Field F] {s r : ℕ}

theorem valuation_of_one_is_zero_valuation_height_bounds_9 (K : Type) [Field K] [NumberField K] : log_house (1 : 𝓞 K) = 0 := by
  have h := house_intCast (K := K) 1
  simp only [Int.cast_one, abs_one] at h
  unfold log_house
  simp [h]

omit [Fintype σ] [DecidableEq σ] in
theorem poly_eval_is_linear_in_z (𝒮 : structure_submodule_embedding_data γ s (σ ⊕ Fin r)) (c : γ → F) (t : Fin s → F) (ϑ : F)
    (f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    ∃ D : γ ⊕ Fin s → F, ∀ z, 𝒮.ratio_mod_p c t ϑ z f = ∑ k, z k * D k := by
  refine ⟨fun k => poly_eval_via_split_hom c t ϑ (f.sum fun n b => Polynomial.monomial n (pderiv k b)) -
    poly_eval_via_split_hom c t ϑ (Polynomial.derivative f) *
      poly_eval_via_split_hom c t ϑ (𝒮.W.sum fun n b => Polynomial.monomial n (pderiv k b)) /
      poly_eval_via_split_hom c t ϑ (Polynomial.derivative 𝒮.W), fun z => ?_⟩
  simp only [structure_submodule_embedding_data.ratio_mod_p, Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

omit [Fintype σ] [DecidableEq σ] in
theorem linear_in_finite_part (𝒮 : structure_submodule_embedding_data γ s (σ ⊕ Fin r)) (c : γ → F) (t : Fin s → F) (ϑ : F)
    (l : σ ⊕ Fin r) : ∃ L : γ ⊕ Fin s → F, ∀ z, 𝒮.mv_polynomial_log_derivative c t ϑ z l = ∑ k, z k * L k := by
  obtain ⟨D, hD⟩ := poly_eval_is_linear_in_z 𝒮 c t ϑ (𝒮.A l)
  obtain ⟨D', hD'⟩ := poly_eval_is_linear_in_z 𝒮 c t ϑ 𝒮.B
  refine ⟨fun k => D k / poly_eval_via_split_hom c t ϑ (𝒮.A l) - D' k / poly_eval_via_split_hom c t ϑ 𝒮.B, fun z => ?_⟩
  simp only [structure_submodule_embedding_data.mv_polynomial_log_derivative, hD, hD', Finset.sum_div, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

omit [Fintype σ] [DecidableEq σ] in
theorem eval_additive_in_y (𝒮 : structure_submodule_embedding_data γ s (σ ⊕ Fin r)) (c : γ → F) (t : Fin s → F) (ϑ : F) (z : γ → F)
    (y : Fin s → F) (l : σ ⊕ Fin r) : 𝒮.mv_polynomial_log_derivative c t ϑ (Sum.elim z y) l =
      𝒮.mv_polynomial_log_derivative c t ϑ (Sum.elim z 0) l + ∑ j, y j * 𝒮.mv_polynomial_log_derivative c t ϑ (Sum.elim 0 (Pi.single j 1)) l := by
  obtain ⟨L, hL⟩ := linear_in_finite_part 𝒮 c t ϑ l
  simp only [hL, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_mul,
    Finset.sum_const_zero, add_zero, zero_add, Pi.single_apply, ite_mul, one_mul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]

omit [Fintype σ] [DecidableEq σ] in
theorem eval_linear_combination_evaluation_linearity_and_eigen {ι : Type} [Fintype ι] (𝒮 : structure_submodule_embedding_data γ s (σ ⊕ Fin r)) (c : γ → F) (t : Fin s → F)
    (ϑ : F) (w : ι → F) (z : ι → γ → F) (l : σ ⊕ Fin r) :
    𝒮.mv_polynomial_log_derivative c t ϑ (Sum.elim (∑ b, w b • z b) 0) l =
      ∑ b, w b * 𝒮.mv_polynomial_log_derivative c t ϑ (Sum.elim (z b) 0) l := by
  obtain ⟨L, hL⟩ := linear_in_finite_part 𝒮 c t ϑ l
  simp only [hL, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_mul,
    Finset.sum_const_zero, add_zero, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

omit [Fintype γ] in
theorem jacobian_kernel_implies_eigen {ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ} {x : σ ⊕ Fin r → F}
    {V : Matrix σ (σ ⊕ Fin r) F} (hV : trivial_square_zero_spec ρ x V) (u : σ ⊕ Fin r → F)
    (hu : ∀ i, ∑ l, aeval x (pderiv l (ρ i)) * u l = 0) : (fun i => u (.inl i)) ᵥ* V = u := by
  set d : σ ⊕ Fin r → F := u - (fun i => u (.inl i)) ᵥ* V with hd
  have h_generic : ∀ i, d (.inl i) = 0 := by
    intro i
    simp only [hd, Pi.sub_apply, Matrix.vecMul, dotProduct, hV.2.2.1, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, sub_self]
  have existence_of_differentiable_determinant_function : ∀ i, ∑ l, aeval x (pderiv l (ρ i)) * d l = 0 := by
    intro i
    have hV' : ∑ l, aeval x (pderiv l (ρ i)) * ((fun j => u (.inl j)) ᵥ* V) l = 0 := by
      simp only [Matrix.vecMul, dotProduct, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun k _ => ?_
      have h := hV.2.2.2 k i
      calc ∑ l, aeval x (pderiv l (ρ i)) * (u (.inl k) * V k l)
          = u (.inl k) * ∑ l, V k l * aeval x (pderiv l (ρ i)) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        _ = 0 := by rw [h, mul_zero]
    simp only [hd, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, hu i, hV', sub_self]
  have not_indep_x : (fun j => d (.inr j)) = 0 := by
    refine Matrix.eq_zero_of_mulVec_eq_zero hV.2.1 ?_
    funext i
    have h := existence_of_differentiable_determinant_function i
    rw [Fintype.sum_sum_type] at h
    simp only [h_generic, mul_zero, Finset.sum_const_zero, zero_add] at h
    simpa [Matrix.mulVec, dotProduct] using h
  have house_zero_eq_zero_house_function_and_theta_polynomials : d = 0 := by
    funext l
    rcases l with i | j
    · exact h_generic i
    · exact congrFun not_indep_x j
  exact (sub_eq_zero.1 house_zero_eq_zero_house_function_and_theta_polynomials).symm

theorem wedge_product_as_determinant (𝒮 : structure_submodule_embedding_data γ s (σ ⊕ Fin r)) (c : γ → F) (t : Fin s → F) (ϑ : F) (x : σ ⊕ Fin r → F)
    (A : Matrix (Fin s) (σ ⊕ Fin r) F)
    (hA : ∀ i l, 𝒮.mv_polynomial_log_derivative c t ϑ (Sum.elim 0 (Pi.single i 1)) l = A i l / x l) (I : Fin s → σ ⊕ Fin r) :
    𝒮.reindexed_matrix_det c t ϑ I = (∏ i, (x (I i))⁻¹) * (A.submatrix id I).det := by
  rw [← Matrix.det_mul_row]
  simp only [structure_submodule_embedding_data.reindexed_matrix_det]
  congr 1
  ext j i
  simp [hA, Matrix.submatrix, div_eq_inv_mul]

end matrix_height_bound_criterion

open matrix_height_bound_criterion in
theorem main_result_assembly_height_bound_roth_theorem_2 : matrix_height_bound_criterion := by
  intro F γ σ _ _ _ _ _ s r e 𝒮 ρ c t ϑ z V A Λ
  dsimp only
  set x := 𝒮.mv_polynomial_var_image c t ϑ
  intro hΛ hx hV he hA h_deformation h_j_bound_5
  let Γ : Matrix (Fin (card σ)) σ F :=
    Matrix.of fun b i => x (.inl i) * 𝒮.mv_polynomial_log_derivative c t ϑ (Sum.elim (z b) 0) (.inl i)
  have subfield_membership : ∀ b l, (Γ * V) b l = x l * 𝒮.mv_polynomial_log_derivative c t ϑ (Sum.elim (z b) 0) l := by
    intro b l
    have h := jacobian_kernel_implies_eigen hV (fun l => x l * 𝒮.mv_polynomial_log_derivative c t ϑ (Sum.elim (z b) 0) l) (h_j_bound_5 b).1
    rw [← congrFun h l]
    simp [Γ, Matrix.mul_apply, Matrix.vecMul, dotProduct]
  have hAx : ∀ j l, A j l = x l * 𝒮.mv_polynomial_log_derivative c t ϑ (Sum.elim 0 (Pi.single j 1)) l := by
    intro j l
    rw [hA, mul_div_cancel₀ _ (hx l)]
  have hsplit : ∀ b (y : Fin s → F) l,
      ((Γ * V) b + y ᵥ* A) l = x l * 𝒮.mv_polynomial_log_derivative c t ϑ (Sum.elim (z b) y) l := by
    intro b y l
    rw [Pi.add_apply, subfield_membership, eval_additive_in_y 𝒮 c t ϑ (z b) y, mul_add]
    simp only [Matrix.vecMul, dotProduct, hAx, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  have hI₀ : 𝒮.reindexed_matrix_det c t ϑ (Sum.inl ∘ e) ≠ 0 := by
    rw [wedge_product_as_determinant 𝒮 c t ϑ x A hA, he, Matrix.det_one, mul_one]
    exact Finset.prod_ne_zero_iff.2 fun i _ => inv_ne_zero (hx _)
  have det_bound_divisibility : ∀ I, 𝒮.reindexed_matrix_det c t ϑ I ≠ 0 → (A.submatrix id I).det ≠ 0 := fun I hI hd =>
    hI (by rw [wedge_product_as_determinant 𝒮 c t ϑ x A hA, hd, mul_zero])
  have h_forall_b_y : ∀ b y (I : Fin s → σ ⊕ Fin r), (∀ j, ((Γ * V) b + y ᵥ* A) (I j) = 0) →
      ∀ j, 𝒮.mv_polynomial_log_derivative c t ϑ (Sum.elim (z b) y) (I j) = 0 := fun b y I h j => by
    have h' := h j
    rw [hsplit] at h'
    exact (mul_eq_zero.1 h').resolve_left (hx _)
  have hquot : ∀ b y l, ((Γ * V) b + y ᵥ* A) l / x l = 𝒮.mv_polynomial_log_derivative c t ϑ (Sum.elim (z b) y) l := fun b y l => by
    rw [hsplit, mul_div_cancel_left₀ _ (hx l)]
  have h1 : ((1 : 𝓞 F) : F) = 1 := rfl
  refine ⟨card σ, Γ, 1, fun v => ?_, one_ne_zero, by rw [valuation_of_one_is_zero_valuation_height_bounds_9]; exact hΛ, fun w => ?_, fun w => ?_⟩
  · obtain ⟨y, y', h_eval_pair⟩ := h_deformation fun i => v i / x (.inl i)
    refine ⟨y, y', funext fun i => ?_⟩
    have h := h_eval_pair i
    rw [eval_additive_in_y, eval_linear_combination_evaluation_linearity_and_eigen, div_eq_iff (hx _)] at h
    rw [h]
    simp only [Pi.add_apply, Matrix.vecMul, dotProduct, Matrix.submatrix_apply, id, Γ, Matrix.of_apply, hAx,
      add_mul, Finset.sum_mul]
    rw [add_comm]
    congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring
  · obtain ⟨I, -, h_max_valuation⟩ := Finset.exists_max_image Finset.univ (fun I => w (𝒮.reindexed_matrix_det c t ϑ I))
      ⟨_, Finset.mem_univ (Sum.inl ∘ e)⟩
    have hI : 𝒮.reindexed_matrix_det c t ϑ I ≠ 0 := by
      intro hz
      have h := h_max_valuation _ (Finset.mem_univ (Sum.inl ∘ e))
      rw [hz, map_zero] at h
      exact absurd (FinitePlace.pos_iff.2 hI₀) (not_lt.2 h)
    refine ⟨I, det_bound_divisibility I hI, fun b y house_zero_eq_zero_house_function_and_theta_polynomials l => ?_⟩
    beta_reduce
    rw [h1, one_mul, hquot]
    exact ((h_j_bound_5 b).2 I y hI (h_forall_b_y b y I house_zero_eq_zero_house_function_and_theta_polynomials) l).1 w fun I' => h_max_valuation I' (Finset.mem_univ _)
  · obtain ⟨I, -, h_max_valuation⟩ := Finset.exists_max_image Finset.univ (fun I => w (𝒮.reindexed_matrix_det c t ϑ I))
      ⟨_, Finset.mem_univ (Sum.inl ∘ e)⟩
    have hI : 𝒮.reindexed_matrix_det c t ϑ I ≠ 0 := by
      intro hz
      have h := h_max_valuation _ (Finset.mem_univ (Sum.inl ∘ e))
      rw [hz, map_zero] at h
      exact absurd (InfinitePlace.pos_iff.2 hI₀) (not_lt.2 h)
    refine ⟨I, det_bound_divisibility I hI, fun b y house_zero_eq_zero_house_function_and_theta_polynomials l => ?_⟩
    beta_reduce
    rw [hquot]
    exact ((h_j_bound_5 b).2 I y hI (h_forall_b_y b y I house_zero_eq_zero_house_function_and_theta_polynomials) l).2 w fun I' => h_max_valuation I' (Finset.mem_univ _)

end bounded_height_framework.V.height_bound_roth_theorem
