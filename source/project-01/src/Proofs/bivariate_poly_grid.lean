import Mathlib
import Proofs.bivariate_poly_degree
import Proofs.bivariate_swap_degree
import Proofs.twisted_linear_map_dim

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace height_comparison_framework

open Polynomial Height

namespace C.symmetric_positive_definite_complex_matrix

variable {L : Type} [Field L]

open Classical in
noncomputable def derivation_extension_transcendence_basis_wronskian_resultant_transcendence_invariance {κ : Type} (S : Finset κ) (c : S → L) : κ → L :=
  fun j => if h : j ∈ S then c ⟨j, h⟩ else 0

theorem dot_product_extend_by_zero {κ : Type} [Fintype κ] (S : Finset κ) (c : S → L) (r : κ → L) :
    r ⬝ᵥ derivation_extension_transcendence_basis_wronskian_resultant_transcendence_invariance S c = (fun j : S => r j) ⬝ᵥ c := by
  classical
  unfold dotProduct
  rw [← Finset.sum_subset (Finset.subset_univ S) (fun j _ hj => by simp [derivation_extension_transcendence_basis_wronskian_resultant_transcendence_invariance, hj]),
    ← Finset.sum_attach S, Finset.univ_eq_attach]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simp [derivation_extension_transcendence_basis_wronskian_resultant_transcendence_invariance, j.2]

theorem log_height_extend_by_zero [NumberField L] {κ : Type} [Fintype κ] (S : Finset κ) (c : S → L) :
    logHeight (derivation_extension_transcendence_basis_wronskian_resultant_transcendence_invariance S c) = logHeight c := by
  classical
  have h : derivation_extension_transcendence_basis_wronskian_resultant_transcendence_invariance S c ∘ Equiv.sumCompl (fun j => j ∈ S) = Sum.elim c (0 : {j // ¬ j ∈ S} → L) := by
    funext x
    cases x with
    | inl j => simp [derivation_extension_transcendence_basis_wronskian_resultant_transcendence_invariance, j.2]
    | inr j => simp [derivation_extension_transcendence_basis_wronskian_resultant_transcendence_invariance, j.2]
  rw [← logHeight_comp_equiv (Equiv.sumCompl (fun j => j ∈ S)) (derivation_extension_transcendence_basis_wronskian_resultant_transcendence_invariance S c), h,
    logHeight_sumElim_zero_eq]

theorem log_height_of_zero_one_minus_one [NumberField L] {ι : Type} [Finite ι] (x : ι → L)
    (hx : ∀ i, x i = 0 ∨ x i = -1 ∨ x i = 1) : logHeight x ≤ 0 := by
  classical
  let y : Fin 3 → L := ![0, -1, 1]
  let g : ι → Fin 3 := fun i => if x i = 0 then 0 else if x i = -1 then 1 else 2
  have hxy : x = y ∘ g := by
    funext i
    simp only [Function.comp_apply, g, y]
    rcases hx i with h | h | h <;> split_ifs <;> simp_all
  rw [hxy]
  refine (logHeight_comp_le g y).trans (le_of_eq ?_)
  show logHeight (Matrix.vecCons 0 ![-1, 1]) = 0
  rw [logHeight_cons_zero, ← logHeight₁_eq_logHeight, logHeight₁_neg, logHeight₁_one]

end C.symmetric_positive_definite_complex_matrix

theorem small_height_null_vector {L : Type} [Field L] [NumberField L] {ι κ : Type} [Fintype κ]
    (R : ι → κ → L) (J : ℝ) (left_kernel_of_one_minus_eps : 0 ≤ J) (hR : ∀ i, logHeight (R i) ≤ J)
    (existence_of_differentiable_determinant_function : ∃ v : κ → L, v ≠ 0 ∧ ∀ i, R i ⬝ᵥ v = 0) :
    ∃ v : κ → L, v ≠ 0 ∧ (∀ i, R i ⬝ᵥ v = 0) ∧
      logHeight v ≤ (Fintype.card κ : ℝ) * J +
        (Module.finrank ℚ L : ℝ) * Real.log ((Fintype.card κ).factorial : ℝ) := by
  classical
  let supp : (κ → L) → Finset κ := fun w => Finset.univ.filter (fun j => w j ≠ 0)
  have hP : ∃ n, ∃ w : κ → L, w ≠ 0 ∧ (∀ i, R i ⬝ᵥ w = 0) ∧ (supp w).card = n := by
    obtain ⟨w, hw, hwk⟩ := existence_of_differentiable_determinant_function
    exact ⟨_, w, hw, hwk, rfl⟩
  obtain ⟨v, ratio_le_sum_cross, h_val_lt_one_4, hvs⟩ := Nat.find_spec hP
  have exists_orthogonal_nilpotent_element : ∀ w : κ → L, w ≠ 0 → (∀ i, R i ⬝ᵥ w = 0) → (supp v).card ≤ (supp w).card := by
    intro w hw hwk
    rw [hvs]
    exact Nat.find_min' hP ⟨w, hw, hwk, rfl⟩
  set S := supp v with hS
  have image_in_v : ∀ j, j ∈ S ↔ v j ≠ 0 := fun j => by simp [hS, supp]
  obtain ⟨ring_int_embedding, hj0⟩ : ∃ ring_int_embedding, v ring_int_embedding ≠ 0 := by
    by_contra h
    push Not at h
    exact ratio_le_sum_cross (funext h)
  have h_mem_20 : ring_int_embedding ∈ S := (image_in_v ring_int_embedding).mpr hj0
  have has_deriv_at_smul_single : ∀ w : κ → L, (∀ i, R i ⬝ᵥ w = 0) → (∀ j, j ∉ S → w j = 0) →
      w = (w ring_int_embedding / v ring_int_embedding) • v := by
    intro w hwk w_in_s
    by_contra kernel_nonzero
    have hu : w - (w ring_int_embedding / v ring_int_embedding) • v ≠ 0 := sub_ne_zero.mpr kernel_nonzero
    have pow_le_t : ∀ i, R i ⬝ᵥ (w - (w ring_int_embedding / v ring_int_embedding) • v) = 0 := by
      intro i
      rw [dotProduct_sub, dotProduct_smul, hwk i, h_val_lt_one_4 i, smul_zero, sub_zero]
    have h1 := exists_orthogonal_nilpotent_element _ hu pow_le_t
    have h2 : supp (w - (w ring_int_embedding / v ring_int_embedding) • v) ⊆ S.erase ring_int_embedding := by
      intro j hj
      simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul] at hj
      rw [Finset.mem_erase]
      refine ⟨?_, ?_⟩
      · rintro rfl
        apply hj
        rw [div_mul_cancel₀ _ hj0, sub_self]
      · by_contra h_mem_filter_12
        apply hj
        have h_j_bound_2 : v j = 0 := by
          by_contra h'
          exact h_mem_filter_12 ((image_in_v j).mpr h')
        rw [w_in_s j h_mem_filter_12, h_j_bound_2, mul_zero, sub_zero]
    have h3 := Finset.card_le_card h2
    rw [Finset.card_erase_of_mem h_mem_20] at h3
    have h4 := Finset.card_pos.mpr ⟨ring_int_embedding, h_mem_20⟩
    omega
  let B : ι → (S → L) := fun i j => R i j
  let vS : S → L := fun j => v j
  have derivation_ext_eq_v : C.symmetric_positive_definite_complex_matrix.derivation_extension_transcendence_basis_wronskian_resultant_transcendence_invariance S vS = v := by
    funext j
    by_cases h : j ∈ S
    · simp [C.symmetric_positive_definite_complex_matrix.derivation_extension_transcendence_basis_wronskian_resultant_transcendence_invariance, h, vS]
    · have h_j_bound_2 : v j = 0 := by
        by_contra h'
        exact h ((image_in_v j).mpr h')
      simp [C.symmetric_positive_definite_complex_matrix.derivation_extension_transcendence_basis_wronskian_resultant_transcendence_invariance, h, h_j_bound_2]
  have h_wronskian_eq_2 : ∀ i (u : S → L), R i ⬝ᵥ C.symmetric_positive_definite_complex_matrix.derivation_extension_transcendence_basis_wronskian_resultant_transcendence_invariance S u = B i ⬝ᵥ u :=
    fun i u => C.symmetric_positive_definite_complex_matrix.dot_product_extend_by_zero S u (R i)
  let dual_basis_map : (S → L) → ((S → L) →ₗ[L] L) := fun c =>
    { toFun := fun u => u ⬝ᵥ c
      map_add' := fun u w => add_dotProduct u w c
      map_smul' := fun a u => by simp [smul_dotProduct] }
  obtain ⟨b, h_lin_ind_b, h_li, lin_indep_witness⟩ := exists_linearIndependent L (Set.range B)
  have b_finite : b.Finite := lin_indep_witness.setFinite
  have : Fintype b := b_finite.fintype
  set t := Fintype.card b with ht
  let e := Fintype.equivFin b
  let A : Fin t → (S → L) := fun k => ((e.symm k : b) : S → L)
  have hA : LinearIndependent L A := lin_indep_witness.comp _ e.symm.injective
  have range_eq_b : Set.range A = b := by
    ext u
    constructor
    · rintro ⟨k, rfl⟩
      exact (e.symm k).2
    · intro hu
      exact ⟨e ⟨u, hu⟩, by simp [A]⟩
  have h_deformation : Submodule.span L (Set.range A) = Submodule.span L (Set.range B) := by
    rw [range_eq_b, h_li]
  have hAB : ∀ k, ∃ i, B i = A k := fun k => h_lin_ind_b (e.symm k).2
  have orthogonal_implies : ∀ c : S → L, (∀ k, A k ⬝ᵥ c = 0) →
      ∀ u ∈ Submodule.span L (Set.range B), u ⬝ᵥ c = 0 := by
    intro c hc u hu
    rw [← h_deformation] at hu
    have hle : Submodule.span L (Set.range A) ≤ LinearMap.ker (dual_basis_map c) := by
      rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      exact (LinearMap.mem_ker.mpr (hc k) : A k ∈ LinearMap.ker (dual_basis_map c))
    exact LinearMap.mem_ker.mp (hle hu)
  have h_card_sum_3 : Fintype.card S = S.card := Fintype.card_coe S
  have finrank_eq_card_3 : Module.finrank L (S → L) = S.card := by
    rw [Module.finrank_fintype_fun_eq_card, h_card_sum_3]
  have hne_top : Submodule.span L (Set.range A) ≠ ⊤ := by
    intro htop
    have hmem : (Pi.single ⟨ring_int_embedding, h_mem_20⟩ 1 : S → L) ∈ Submodule.span L (Set.range B) := by
      rw [← h_deformation, htop]
      exact Submodule.mem_top
    have hz := orthogonal_implies vS (fun k => ?_) _ hmem
    · rw [single_dotProduct, one_mul] at hz
      exact hj0 hz
    · obtain ⟨i, hi⟩ := hAB k
      rw [← hi, ← h_wronskian_eq_2, derivation_ext_eq_v, h_val_lt_one_4 i]
  have htS : t < S.card := by
    have h1 := Submodule.finrank_lt hne_top
    rw [finrank_span_eq_card hA, Fintype.card_fin, finrank_eq_card_3] at h1
    exact h1
  let φ : (S → L) →ₗ[L] (Fin t → L) := Matrix.mulVecLin (Matrix.of A)
  have hφ : ∀ u k, φ u k = A k ⬝ᵥ u := fun u k => rfl
  have h_ker_eq : LinearMap.ker φ ≤ Submodule.span L {vS} := by
    intro u hu
    rw [LinearMap.mem_ker] at hu
    have lex_value_group : ∀ k, A k ⬝ᵥ u = 0 := fun k => by rw [← hφ]; exact congrFun hu k
    have h_bounded_6 : ∀ i, B i ⬝ᵥ u = 0 :=
      fun i => orthogonal_implies u lex_value_group (B i) (Submodule.subset_span ⟨i, rfl⟩)
    have hl := has_deriv_at_smul_single (C.symmetric_positive_definite_complex_matrix.derivation_extension_transcendence_basis_wronskian_resultant_transcendence_invariance S u) (fun i => by rw [h_wronskian_eq_2]; exact h_bounded_6 i)
      (fun j hj => by simp [C.symmetric_positive_definite_complex_matrix.derivation_extension_transcendence_basis_wronskian_resultant_transcendence_invariance, hj])
    rw [Submodule.mem_span_singleton]
    refine ⟨C.symmetric_positive_definite_complex_matrix.derivation_extension_transcendence_basis_wronskian_resultant_transcendence_invariance S u ring_int_embedding / v ring_int_embedding, ?_⟩
    funext j
    have h1 := congrFun hl j.1
    rw [Pi.smul_apply, smul_eq_mul] at h1
    have hj : C.symmetric_positive_definite_complex_matrix.derivation_extension_transcendence_basis_wronskian_resultant_transcendence_invariance S u j.1 = u j := by simp [C.symmetric_positive_definite_complex_matrix.derivation_extension_transcendence_basis_wronskian_resultant_transcendence_invariance, j.2]
    rw [hj] at h1
    rw [Pi.smul_apply, smul_eq_mul]
    exact h1.symm
  have h_mem_set_4 : vS ≠ 0 := by
    intro h
    apply hj0
    exact congrFun h ⟨ring_int_embedding, h_mem_20⟩
  have h_s_le_bound : S.card ≤ t + 1 := by
    have h1 := LinearMap.finrank_range_add_finrank_ker φ
    have h2 : Module.finrank L (LinearMap.range φ) ≤ t :=
      (Submodule.finrank_le _).trans (by simp)
    have h3 : Module.finrank L (LinearMap.ker φ) ≤ 1 :=
      (Submodule.finrank_mono h_ker_eq).trans (finrank_span_singleton h_mem_set_4).le
    rw [finrank_eq_card_3] at h1
    omega
  have hst : S.card = t + 1 := by omega
  have imag_lower_bound : Fintype.card S = t + 1 := by rw [h_card_sum_3, hst]
  let σ : Fin (t + 1) ≃ S := (Fintype.equivFinOfCardEq imag_lower_bound).symm
  let prime_valuation_condition_valuation_integrality_bounds_5 : Fin (t + 1) × Equiv.Perm (Fin t) → L :=
    fun x => ∏ k, A k (σ (x.1.succAbove (x.2 k)))
  let scalar_multiples_set : S × (Fin (t + 1) × Equiv.Perm (Fin t)) → L := fun p =>
    if σ p.2.1 = p.1 then (-1 : L) ^ (p.2.1 : ℕ) * ((Equiv.Perm.sign p.2.2 : ℤ) : L) else 0
  let c : S → L := fun j => ∑ x, scalar_multiples_set (j, x) * prime_valuation_condition_valuation_integrality_bounds_5 x
  let matrix_weighted_bound_property : (S → L) → Matrix (Fin (t + 1)) (Fin (t + 1)) L := fun u =>
    Matrix.of fun k l => (Fin.cons u A : Fin (t + 1) → S → L) k (σ l)
  have det_bound_divisibility : ∀ u : S → L, u ⬝ᵥ c = (matrix_weighted_bound_property u).det := by
    intro u
    rw [Matrix.det_succ_row_zero]
    simp only [dotProduct, c, Finset.mul_sum]
    rw [Finset.sum_comm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [← Matrix.det_transpose, Matrix.det_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun π _ => ?_)
    rw [Finset.sum_eq_single (σ l)]
    · simp [scalar_multiples_set, prime_valuation_condition_valuation_integrality_bounds_5, matrix_weighted_bound_property, Matrix.submatrix_apply, Units.smul_def]
      ring
    · intro j _ hj
      have kernel_nonzero : ¬ σ l = j := fun h => hj h.symm
      simp [scalar_multiples_set, kernel_nonzero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have h_chart_def : ∀ k, A k ⬝ᵥ c = 0 := by
    intro k
    rw [det_bound_divisibility]
    apply Matrix.det_zero_of_row_eq (Fin.succ_ne_zero k).symm
    funext l
    simp [matrix_weighted_bound_property]
  have hc : c ≠ 0 := by
    obtain ⟨u, hu⟩ : ∃ u : S → L, u ∉ Submodule.span L (Set.range A) := by
      by_contra h
      push Not at h
      exact hne_top (eq_top_iff.mpr (fun u _ => h u))
    have hli : LinearIndependent L (Fin.cons u A : Fin (t + 1) → S → L) :=
      linearIndependent_finCons.mpr ⟨hA, hu⟩
    let f := LinearEquiv.funCongrLeft L L σ
    have h_lin_indep_14 : LinearIndependent L (fun k => matrix_weighted_bound_property u k) := by
      have heq : (fun k => matrix_weighted_bound_property u k) = f.toLinearMap ∘ Fin.cons u A := by
        funext k l
        rfl
      rw [heq]
      exact hli.map' f.toLinearMap f.ker
    have hunit := Matrix.linearIndependent_rows_iff_isUnit.mp h_lin_indep_14
    have hd : (matrix_weighted_bound_property u).det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp hunit).ne_zero
    intro h0
    apply hd
    rw [← det_bound_divisibility, h0, dotProduct_zero]
  refine ⟨C.symmetric_positive_definite_complex_matrix.derivation_extension_transcendence_basis_wronskian_resultant_transcendence_invariance S c, ?_, ?_, ?_⟩
  · intro h0
    apply hc
    funext j
    have := congrFun h0 j.1
    simpa [C.symmetric_positive_definite_complex_matrix.derivation_extension_transcendence_basis_wronskian_resultant_transcendence_invariance, j.2] using this
  · intro i
    rw [h_wronskian_eq_2]
    exact orthogonal_implies c h_chart_def (B i) (Submodule.subset_span ⟨i, rfl⟩)
  · rw [C.symmetric_positive_definite_complex_matrix.log_height_extend_by_zero]
    have h1 : logHeight c ≤ (totalWeight L : ℝ) *
        Real.log (Nat.card (Fin (t + 1) × Equiv.Perm (Fin t))) + logHeight scalar_multiples_set + logHeight prime_valuation_condition_valuation_integrality_bounds_5 :=
      logHeight_linearMap_apply_le scalar_multiples_set prime_valuation_condition_valuation_integrality_bounds_5
    have h2 : logHeight scalar_multiples_set ≤ 0 := by
      refine C.symmetric_positive_definite_complex_matrix.log_height_of_zero_one_minus_one scalar_multiples_set (fun p => ?_)
      simp only [scalar_multiples_set]
      split_ifs
      · right
        rcases neg_one_pow_eq_or L (p.2.1 : ℕ) with h | h <;>
          rcases Int.units_eq_one_or (Equiv.Perm.sign p.2.2) with h' | h' <;> simp [h, h']
      · left
        rfl
    have h3 : logHeight prime_valuation_condition_valuation_integrality_bounds_5 ≤ logHeight (fun f : Fin t → S => ∏ k, A k (f k)) := by
      have := logHeight_comp_le (fun x : Fin (t + 1) × Equiv.Perm (Fin t) =>
        fun k => σ (x.1.succAbove (x.2 k))) (fun f : Fin t → S => ∏ k, A k (f k))
      exact this
    rw [logHeight_fun_prod_eq (x := A) (ι := fun _ => S) (fun k => hA.ne_zero k)] at h3
    have h4 : ∀ k, logHeight (A k) ≤ J := by
      intro k
      obtain ⟨i, hi⟩ := hAB k
      rw [← hi]
      exact (logHeight_comp_le Subtype.val (R i)).trans (hR i)
    have h5 : ∑ k, logHeight (A k) ≤ t * J := by
      calc ∑ k, logHeight (A k) ≤ ∑ _k : Fin t, J := Finset.sum_le_sum (fun k _ => h4 k)
        _ = t * J := by simp
    have h_intro_var_78 : S.card ≤ Fintype.card κ := Finset.card_le_univ S
    have reduction_coordinate_height_dichotomy : (Nat.card (Fin (t + 1) × Equiv.Perm (Fin t)) : ℝ) ≤
        ((Fintype.card κ).factorial : ℝ) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_perm,
        Fintype.card_fin, ← Nat.factorial_succ]
      exact_mod_cast Nat.factorial_le (by omega)
    have h7 : (t : ℝ) ≤ Fintype.card κ := by exact_mod_cast (by omega : t ≤ Fintype.card κ)
    have hpos : (0 : ℝ) < Nat.card (Fin (t + 1) × Equiv.Perm (Fin t)) := by
      exact_mod_cast Nat.card_pos
    have z_sub_x_ne_zero := Real.log_le_log hpos reduction_coordinate_height_dichotomy
    rw [NumberField.totalWeight_eq_finrank] at h1
    have h_sub_ne_zero : (0 : ℝ) ≤ Module.finrank ℚ L := Nat.cast_nonneg _
    have hA1 := mul_le_mul_of_nonneg_left z_sub_x_ne_zero h_sub_ne_zero
    have hA2 := mul_le_mul_of_nonneg_right h7 left_kernel_of_one_minus_eps
    linarith

namespace C.symmetric_positive_definite_complex_matrix

variable {L : Type} [Field L]

noncomputable def height_aeval_T (k local_pairing_log : ℕ) (c : Fin (k + 1) × Fin (local_pairing_log + 1) → L) : L[X][X] :=
  ∑ nat_log_eval, monomial (nat_log_eval.2 : ℕ) (monomial (nat_log_eval.1 : ℕ) (c nat_log_eval))

theorem bivariate_poly_in_box (k local_pairing_log : ℕ) (c : Fin (k + 1) × Fin (local_pairing_log + 1) → L) : height_aeval_T k local_pairing_log c ∈ box k local_pairing_log := by
  rw [← height_comparison_framework.C.box_submodule_mem_iff]
  refine Submodule.sum_mem _ (fun nat_log_eval _ => ?_)
  rw [height_comparison_framework.C.box_submodule_mem_iff]
  exact height_comparison_framework.C.monomial_monomial_in_box (Nat.lt_succ_iff.mp nat_log_eval.1.2) (Nat.lt_succ_iff.mp nat_log_eval.2.2) _

theorem eval_bivariate_poly_bivariate_transform_construction (k local_pairing_log : ℕ) (c : Fin (k + 1) × Fin (local_pairing_log + 1) → L) (x y : L) :
    evalEval x y (height_aeval_T k local_pairing_log c) = ∑ nat_log_eval, c nat_log_eval * (x ^ (nat_log_eval.1 : ℕ) * y ^ (nat_log_eval.2 : ℕ)) := by
  unfold height_aeval_T
  rw [evalEval_finsetSum]
  refine Finset.sum_congr rfl (fun nat_log_eval _ => ?_)
  simp [evalEval, eval_monomial]
  ring

theorem coeff_of_mvpoly_from_finsupp (k local_pairing_log : ℕ) (c : Fin (k + 1) × Fin (local_pairing_log + 1) → L) (i0 : Fin (k + 1))
    (ring_int_embedding : Fin (local_pairing_log + 1)) : ((height_aeval_T k local_pairing_log c).coeff ring_int_embedding).coeff i0 = c (i0, ring_int_embedding) := by
  simp only [height_aeval_T, finsetSum_coeff]
  rw [Finset.sum_eq_single (i0, ring_int_embedding)]
  · simp
  · rintro ⟨i, j⟩ _ hij
    by_cases hj : (j : ℕ) = ring_int_embedding
    · have hi : (i : ℕ) ≠ i0 := fun hi => hij (Prod.ext (Fin.ext hi) (Fin.ext hj))
      simp [coeff_monomial, hj, hi]
    · simp [coeff_monomial, hj]
  · simp

theorem bivariate_transform_injective {k local_pairing_log : ℕ} {c : Fin (k + 1) × Fin (local_pairing_log + 1) → L}
    (h : height_aeval_T k local_pairing_log c = 0) : c = 0 := by
  funext nat_log_eval
  rw [← coeff_of_mvpoly_from_finsupp k local_pairing_log c nat_log_eval.1 nat_log_eval.2, h]
  simp

theorem bivariate_transform_additive (k local_pairing_log : ℕ) (f g : Fin (k + 1) × Fin (local_pairing_log + 1) → L) :
    height_aeval_T k local_pairing_log (fun nat_log_eval => f nat_log_eval + g nat_log_eval) = height_aeval_T k local_pairing_log f + height_aeval_T k local_pairing_log g := by
  simp only [height_aeval_T, map_add, Finset.sum_add_distrib]

theorem bivariate_transform_smul (k local_pairing_log : ℕ) (a : L) (f : Fin (k + 1) × Fin (local_pairing_log + 1) → L) :
    height_aeval_T k local_pairing_log (fun nat_log_eval => a • f nat_log_eval) = a • height_aeval_T k local_pairing_log f := by
  simp only [height_aeval_T, Finset.smul_sum, smul_monomial]

noncomputable def poly_eval_linear_map (k local_pairing_log n : ℕ) : (Fin 2 × (Fin (k + 1) × Fin (local_pairing_log + 1)) → L) →ₗ[L] L[X][X] where
  toFun c := height_aeval_T k local_pairing_log (fun nat_log_eval => c (1, nat_log_eval)) * (X : L[X][X]) ^ n - height_aeval_T k local_pairing_log (fun nat_log_eval => c (0, nat_log_eval))
  map_add' c d := by
    simp only [Pi.add_apply, bivariate_transform_additive]
    ring
  map_smul' a c := by
    simp only [Pi.smul_apply, bivariate_transform_smul, RingHom.id_apply]
    rw [smul_sub, smul_mul_assoc]

theorem poly_eval_linear_map_apply (k local_pairing_log n : ℕ) (c : Fin 2 × (Fin (k + 1) × Fin (local_pairing_log + 1)) → L) :
    poly_eval_linear_map k local_pairing_log n c = height_aeval_T k local_pairing_log (fun nat_log_eval => c (1, nat_log_eval)) * (X : L[X][X]) ^ n -
      height_aeval_T k local_pairing_log (fun nat_log_eval => c (0, nat_log_eval)) := rfl

theorem pow_X_in_box (n : ℕ) : (X : L[X][X]) ^ n ∈ box 0 n := by
  refine ⟨?_, ?_⟩
  · show (Bivariate.swap ((X : L[X][X]) ^ n)).natDegree ≤ 0
    rw [map_pow, Bivariate.swap_Y, ← C_pow, natDegree_C]
  · show ((X : L[X][X]) ^ n).natDegree ≤ n
    rw [natDegree_X_pow]

theorem poly_eval_map_in_box (k local_pairing_log n : ℕ) (c : Fin 2 × (Fin (k + 1) × Fin (local_pairing_log + 1)) → L) :
    poly_eval_linear_map k local_pairing_log n c ∈ box k (n + local_pairing_log) := by
  rw [poly_eval_linear_map_apply, ← height_comparison_framework.C.box_submodule_mem_iff]
  refine Submodule.sub_mem _ ?_ ?_
  · have := height_comparison_framework.C.box_mul_mem (bivariate_poly_in_box k local_pairing_log (fun nat_log_eval => c (1, nat_log_eval))) (pow_X_in_box (L := L) n)
    exact height_comparison_framework.C.box_superset (by omega) (by omega) this
  · exact height_comparison_framework.C.box_superset le_rfl (by omega) (bivariate_poly_in_box k local_pairing_log _)

def evaluation_coefficient_vector (x y : L) (k local_pairing_log n : ℕ) : Fin 2 × (Fin (k + 1) × Fin (local_pairing_log + 1)) → L := fun p =>
  if p.1 = 0 then -(x ^ (p.2.1 : ℕ) * y ^ (p.2.2 : ℕ)) else x ^ (p.2.1 : ℕ) * y ^ (p.2.2 : ℕ) * y ^ n

theorem evaluation_vector_dot_product (x y : L) (k local_pairing_log n : ℕ) (c : Fin 2 × (Fin (k + 1) × Fin (local_pairing_log + 1)) → L) :
    evaluation_coefficient_vector x y k local_pairing_log n ⬝ᵥ c = evalEval x y (poly_eval_linear_map k local_pairing_log n c) := by
  rw [poly_eval_linear_map_apply, evalEval_sub, evalEval_mul, evalEval_pow, evalEval_X, eval_bivariate_poly_bivariate_transform_construction, eval_bivariate_poly_bivariate_transform_construction]
  unfold dotProduct
  rw [Fintype.sum_prod_type, Fin.sum_univ_two, Finset.sum_mul, sub_eq_neg_add,
    ← Finset.sum_neg_distrib]
  congr 1 <;> refine Finset.sum_congr rfl (fun nat_log_eval _ => ?_) <;> simp [evaluation_coefficient_vector] <;> ring

theorem prod_ite_eq_pow_bivariate_transform_construction (x : L) (p i : ℕ) (hi : i ≤ p) :
    ∏ a : Fin p, (if (a : ℕ) < i then x else 1) = x ^ i := by
  rw [Fin.prod_univ_eq_prod_range (fun a => if a < i then x else 1) p, Finset.prod_ite,
    Finset.prod_const_one, mul_one, Finset.prod_const]
  congr 1
  have : (Finset.range p).filter (fun a => a < i) = Finset.range i := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [this, Finset.card_range]

theorem log_height_of_product_bound [NumberField L] (x y : L) (p q : ℕ) :
    logHeight (fun nat_log_eval : Fin (p + 1) × Fin (q + 1) => x ^ (nat_log_eval.1 : ℕ) * y ^ (nat_log_eval.2 : ℕ)) ≤
      p * logHeight₁ x + q * logHeight₁ y := by
  classical
  let W : Fin p ⊕ Fin q → Fin 2 → L := fun a => Sum.elim (fun _ => ![x, 1]) (fun _ => ![y, 1]) a
  let g : Fin (p + 1) × Fin (q + 1) → (Fin p ⊕ Fin q → Fin 2) := fun nat_log_eval a =>
    Sum.elim (fun a : Fin p => if (a : ℕ) < nat_log_eval.1 then (0 : Fin 2) else 1)
      (fun b : Fin q => if (b : ℕ) < nat_log_eval.2 then (0 : Fin 2) else 1) a
  have hW : ∀ a, W a ≠ 0 := by
    intro a h
    have := congrFun h 1
    cases a <;> simp [W] at this
  have hcomp : (fun nat_log_eval : Fin (p + 1) × Fin (q + 1) => x ^ (nat_log_eval.1 : ℕ) * y ^ (nat_log_eval.2 : ℕ)) =
      (fun I : Fin p ⊕ Fin q → Fin 2 => ∏ a, W a (I a)) ∘ g := by
    funext nat_log_eval
    simp only [Function.comp_apply, Fintype.prod_sum_type, W, g, Sum.elim_inl, Sum.elim_inr]
    rw [← prod_ite_eq_pow_bivariate_transform_construction x p nat_log_eval.1 (Nat.lt_succ_iff.mp nat_log_eval.1.2),
      ← prod_ite_eq_pow_bivariate_transform_construction y q nat_log_eval.2 (Nat.lt_succ_iff.mp nat_log_eval.2.2)]
    congr 1 <;> refine Finset.prod_congr rfl (fun a _ => ?_) <;> split_ifs <;> simp
  rw [hcomp]
  refine (logHeight_comp_le g _).trans (le_of_eq ?_)
  rw [logHeight_fun_prod_eq (x := W) (ι := fun _ => Fin 2) hW, Fintype.sum_sum_type]
  simp [W, ← logHeight₁_eq_logHeight]

theorem logheight_evaluation_vector_bound [NumberField L] (x y : L) (k local_pairing_log n : ℕ) :
    logHeight (evaluation_coefficient_vector x y k local_pairing_log n) ≤ k * logHeight₁ x + ((n + local_pairing_log : ℕ) : ℝ) * logHeight₁ y := by
  classical
  let g : Fin 2 × (Fin (k + 1) × Fin (local_pairing_log + 1)) → Fin (k + 1) × Fin (n + local_pairing_log + 1) := fun p =>
    (p.2.1, if p.1 = 0 then ⟨p.2.2, by have := p.2.2.isLt; omega⟩
      else ⟨p.2.2 + n, by have := p.2.2.isLt; omega⟩)
  let sg : Fin 2 × (Fin (k + 1) × Fin (local_pairing_log + 1)) → L := fun p => if p.1 = 0 then -1 else 1
  have heq : evaluation_coefficient_vector x y k local_pairing_log n =
      sg * ((fun nat_log_eval : Fin (k + 1) × Fin (n + local_pairing_log + 1) => x ^ (nat_log_eval.1 : ℕ) * y ^ (nat_log_eval.2 : ℕ)) ∘ g) := by
    funext p
    by_cases h : p.1 = 0
    · simp [evaluation_coefficient_vector, sg, g, h]
    · simp [evaluation_coefficient_vector, sg, g, h, pow_add, mul_assoc]
  rw [heq]
  refine (logHeight_mul_le _ _).trans ?_
  have h1 : logHeight sg ≤ 0 := log_height_of_zero_one_minus_one sg (fun p => by
    by_cases h : p.1 = 0 <;> simp [sg, h])
  have h2 := (logHeight_comp_le g _).trans (log_height_of_product_bound x y k (n + local_pairing_log))
  linarith

theorem log_factorial_le_sq_bivariate_transform_construction (N : ℕ) : Real.log (N.factorial : ℝ) ≤ (N : ℝ) ^ 2 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have hpos : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : (N.factorial : ℝ) ≤ (N : ℝ) ^ N := by exact_mod_cast Nat.factorial_le_pow N
  have h2 := Real.log_le_log (by exact_mod_cast Nat.factorial_pos N) h1
  rw [Real.log_pow] at h2
  have h3 : Real.log (N : ℝ) ≤ N := (Real.log_le_sub_one_of_pos hpos).trans (by linarith)
  nlinarith

end C.symmetric_positive_definite_complex_matrix

theorem pigeonhole_height_bound_height_comparison_framework {L : Type} [Field L] [NumberField L] {m M : ℕ} {U : ℝ} {product_finite_type : L[X][X]}
    (h_transcendental_cond : transcendental_extension_class_derivation_conductor_valuation m product_finite_type) (hU : (Module.finrank ℚ L : ℝ) ≤ U)
    (variety_of_ideal : Finset (L × L)) (morphism_evaluation_at_points : ∀ z ∈ variety_of_ideal, z ∈ bivariate_zero_set product_finite_type)
    (hh : ∀ z ∈ variety_of_ideal, logHeight₁ z.1 ≤ 2 * U ∧ logHeight₁ z.2 ≤ 2 * U)
    (hcard : 3 * m ^ 3 * M < variety_of_ideal.card) :
    ∃ bounded_poly_property : Finset (L × L), bounded_poly_property.card ≤ 3 * m ^ 3 * M ∧ ∀ z ∈ bivariate_zero_set product_finite_type, z ∉ bounded_poly_property →
      (bivariate_nat_degree product_finite_type : ℝ) * ((M : ℝ) - 1) * logHeight₁ z.2 ≤
        (bivariate_swap_nat_degree product_finite_type : ℝ) * M * logHeight₁ z.1 + 44 * (m : ℝ) ^ 4 * (M : ℝ) ^ 2 * U := by
  classical
  obtain ⟨hirr, imaginary_part_inequality, ham, hb1, main_result_assembled_ultrametric_germ_davenport⟩ := h_transcendental_cond
  have transcendental_conductor : transcendental_extension_class_derivation_conductor_valuation m product_finite_type := ⟨hirr, imaginary_part_inequality, ham, hb1, main_result_assembled_ultrametric_germ_davenport⟩
  have h_ne_zero_11 : product_finite_type ≠ 0 := hirr.ne_zero
  have quadratic_form_real_part_nonnegativity : (0 : ℝ) < Module.finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have h_bound_54 : 0 < U := lt_of_lt_of_le quadratic_form_real_part_nonnegativity hU
  by_cases hM : M ≤ 1
  · refine ⟨∅, by simp, fun z _ _ => ?_⟩
    have hx := zero_le_logHeight₁ z.1
    have hy := zero_le_logHeight₁ z.2
    have hMr : (M : ℝ) ≤ 1 := by exact_mod_cast hM
    have hb : (0 : ℝ) ≤ bivariate_nat_degree product_finite_type := Nat.cast_nonneg _
    have h2 : 0 ≤ (bivariate_swap_nat_degree product_finite_type : ℝ) * M * logHeight₁ z.1 := by positivity
    have h3 : (0 : ℝ) ≤ 44 * (m : ℝ) ^ 4 * (M : ℝ) ^ 2 * U := by positivity
    nlinarith [mul_nonneg hb hy]
  have hM2 : 2 ≤ M := by omega
  obtain ⟨a, ha⟩ : ∃ a, bivariate_swap_nat_degree product_finite_type = a := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, bivariate_nat_degree product_finite_type = b := ⟨_, rfl⟩
  rw [ha] at imaginary_part_inequality ham
  rw [hb] at hb1 main_result_assembled_ultrametric_germ_davenport
  obtain ⟨local_pairing_log, rfl⟩ : ∃ local_pairing_log, b = local_pairing_log + 1 := ⟨b - 1, by omega⟩
  rw [ha, hb]
  obtain ⟨k, hk⟩ : ∃ k, k = a * M := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, n = (local_pairing_log + 1) * M := ⟨_, rfl⟩
  have hm1 : 1 ≤ m := le_trans imaginary_part_inequality ham
  have final_assembly_result : k ≤ m * M := by rw [hk]; exact Nat.mul_le_mul_right M ham
  have hnm : n ≤ m * M := by rw [hn]; exact Nat.mul_le_mul_right M main_result_assembled_ultrametric_germ_davenport
  have hak : a ≤ k := by rw [hk]; exact Nat.le_mul_of_pos_right a (by omega)
  have number_field_height_bound_main : local_pairing_log + 1 ≤ n := by rw [hn]; exact Nat.le_mul_of_pos_right _ (by omega)
  have hmM : m ≤ m * M := Nat.le_mul_of_pos_right m (by omega)
  let substitution_hom := C.symmetric_positive_definite_complex_matrix.poly_eval_linear_map (L := L) k local_pairing_log n
  have h_homogeneous_in_set : ∀ c, product_finite_type ∣ substitution_hom c → ∀ z ∈ bivariate_zero_set product_finite_type, evalEval z.1 z.2 (substitution_hom c) = 0 := by
    intro c hd z hz
    obtain ⟨r, hr⟩ := hd
    rw [hr, evalEval_mul, show evalEval z.1 z.2 product_finite_type = 0 from hz, zero_mul]
  have hW : (k + 1) * (n + local_pairing_log + 1) - (k + 1 - bivariate_swap_nat_degree product_finite_type) * (n + local_pairing_log + 1 - bivariate_nat_degree product_finite_type) <
      Module.finrank L (Fin 2 × (Fin (k + 1) × Fin (local_pairing_log + 1)) → L) := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, ha, hb]
    have e1 : n + local_pairing_log + 1 - (local_pairing_log + 1) = n := by omega
    rw [e1]
    obtain ⟨d, hd⟩ : ∃ d, k + 1 = d + a := ⟨k + 1 - a, by omega⟩
    rw [hd, Nat.add_sub_cancel]
    have e2 : (d + a) * (n + local_pairing_log + 1) = d * n + (a * n + (d + a) * (local_pairing_log + 1)) := by ring
    rw [e2, Nat.add_sub_cancel_left]
    have phi_preserves_sum_condition : a * n = k * (local_pairing_log + 1) := by rw [hn, hk]; ring
    have bounded_rational_projection_from_linear_map : (d + a) * (local_pairing_log + 1) = k * (local_pairing_log + 1) + (local_pairing_log + 1) := by rw [← hd]; ring
    rw [phi_preserves_sum_condition, bounded_rational_projection_from_linear_map]
    generalize k * (local_pairing_log + 1) = P
    omega
  obtain ⟨c0, hc0, spectrum_map_comp_2⟩ := zero_sum_existence h_ne_zero_11 (p := k) (q := n + local_pairing_log) (by rw [ha]; exact hak)
    (by rw [hb]; omega) substitution_hom (C.symmetric_positive_definite_complex_matrix.poly_eval_map_in_box k local_pairing_log n) hW
  let R : variety_of_ideal → (Fin 2 × (Fin (k + 1) × Fin (local_pairing_log + 1)) → L) :=
    fun z => C.symmetric_positive_definite_complex_matrix.evaluation_coefficient_vector z.1.1 z.1.2 k local_pairing_log n
  let J : ℝ := 2 * U * ((k : ℝ) + ((n + local_pairing_log : ℕ) : ℝ))
  have def_j_eq : J = 2 * U * ((k : ℝ) + ((n + local_pairing_log : ℕ) : ℝ)) := rfl
  have left_kernel_of_one_minus_eps : 0 ≤ J := by positivity
  have hR : ∀ z, logHeight (R z) ≤ J := by
    intro z
    obtain ⟨h1, h2⟩ := hh z.1 z.2
    have h0 := C.symmetric_positive_definite_complex_matrix.logheight_evaluation_vector_bound z.1.1 z.1.2 k local_pairing_log n
    have transition_matrix_existence : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    have h_nonneg_cast : (0 : ℝ) ≤ ((n + local_pairing_log : ℕ) : ℝ) := Nat.cast_nonneg _
    have e1 := mul_le_mul_of_nonneg_left h1 transition_matrix_existence
    have e2 := mul_le_mul_of_nonneg_left h2 h_nonneg_cast
    show logHeight (C.symmetric_positive_definite_complex_matrix.evaluation_coefficient_vector z.1.1 z.1.2 k local_pairing_log n) ≤ 2 * U * ((k : ℝ) + ((n + local_pairing_log : ℕ) : ℝ))
    nlinarith
  obtain ⟨c, hc, h_pair_elim, hch⟩ := small_height_null_vector R J left_kernel_of_one_minus_eps hR ⟨c0, hc0, fun z => by
    show C.symmetric_positive_definite_complex_matrix.evaluation_coefficient_vector z.1.1 z.1.2 k local_pairing_log n ⬝ᵥ c0 = 0
    rw [C.symmetric_positive_definite_complex_matrix.evaluation_vector_dot_product]
    exact h_homogeneous_in_set c0 spectrum_map_comp_2 z.1 (morphism_evaluation_at_points z.1 z.2)⟩
  have h_factorization_13 : m ^ 2 * (k + (n + local_pairing_log)) ≤ 3 * m ^ 3 * M := by
    have h1 : k + (n + local_pairing_log) ≤ 3 * (m * M) := by linarith
    calc m ^ 2 * (k + (n + local_pairing_log)) ≤ m ^ 2 * (3 * (m * M)) := Nat.mul_le_mul_left _ h1
      _ = 3 * m ^ 3 * M := by ring
  have hdvd : product_finite_type ∣ substitution_hom c := by
    by_contra hnd
    have h1 := main_rank_bound transcendental_conductor (C.symmetric_positive_definite_complex_matrix.poly_eval_map_in_box k local_pairing_log n c) hnd variety_of_ideal (fun z hz => ⟨morphism_evaluation_at_points z hz, by
      show evalEval z.1 z.2 (substitution_hom c) = 0
      rw [← C.symmetric_positive_definite_complex_matrix.evaluation_vector_dot_product]
      exact h_pair_elim ⟨z, hz⟩⟩)
    exact absurd (h1.trans h_factorization_13) (not_le.mpr hcard)
  have h_j_bound_4 : ∀ G ∈ box k local_pairing_log, product_finite_type ∣ G → G = 0 := by
    intro G hG hd
    by_contra h_min_spec
    obtain ⟨r, rfl⟩ := hd
    have hr : r ≠ 0 := right_ne_zero_of_mul h_min_spec
    have h1 := hG.2
    rw [height_comparison_framework.C.nat_deg_y_mul_eq h_ne_zero_11 hr, hb] at h1
    omega
  set poly_q := C.symmetric_positive_definite_complex_matrix.height_aeval_T k local_pairing_log (fun nat_log_eval => c (1, nat_log_eval)) with lift_finsupp_def
  set P0 := C.symmetric_positive_definite_complex_matrix.height_aeval_T k local_pairing_log (fun nat_log_eval => c (0, nat_log_eval)) with lift_finsupp_to_mvpolynomial
  have h_subst_eq : substitution_hom c = poly_q * (X : L[X][X]) ^ n - P0 := C.symmetric_positive_definite_complex_matrix.poly_eval_linear_map_apply k local_pairing_log n c
  have hP1 : poly_q ≠ 0 := by
    intro h0
    have moller_character_formula : product_finite_type ∣ P0 := by
      have h1 : substitution_hom c = -P0 := by rw [h_subst_eq, h0, zero_mul, zero_sub]
      rw [h1] at hdvd
      exact dvd_neg.mp hdvd
    have norm_nonneg_z := C.symmetric_positive_definite_complex_matrix.bivariate_transform_injective (h_j_bound_4 P0 (C.symmetric_positive_definite_complex_matrix.bivariate_poly_in_box k local_pairing_log _) moller_character_formula)
    have coordinate_satisfies_H := C.symmetric_positive_definite_complex_matrix.bivariate_transform_injective h0
    apply hc
    funext p
    obtain ⟨r, nat_log_eval⟩ := p
    fin_cases r
    · exact congrFun norm_nonneg_z nat_log_eval
    · exact congrFun coordinate_satisfies_H nat_log_eval
  have product_rule_arg : ¬ product_finite_type ∣ poly_q := fun hd => hP1 (h_j_bound_4 poly_q (C.symmetric_positive_definite_complex_matrix.bivariate_poly_in_box k local_pairing_log _) hd)
  have m_sq_bound : m ^ 2 * (k + local_pairing_log) ≤ 3 * m ^ 3 * M :=
    (Nat.mul_le_mul_left _ (by omega)).trans h_factorization_13
  have hfin : {z : L × L | z ∈ bivariate_zero_set product_finite_type ∧ z ∈ bivariate_zero_set poly_q}.Finite := by
    by_contra hinf
    obtain ⟨t, ht, htc⟩ := Set.Infinite.exists_subset_card_eq hinf (m ^ 2 * (k + local_pairing_log) + 1)
    have h1 := main_rank_bound transcendental_conductor (C.symmetric_positive_definite_complex_matrix.bivariate_poly_in_box k local_pairing_log _) product_rule_arg t
      (fun z hz => ht (Finset.mem_coe.mpr hz))
    rw [htc] at h1
    exact Nat.not_succ_le_self _ h1
  refine ⟨hfin.toFinset, ?_, fun z hz h_z_bounded => ?_⟩
  · exact (main_rank_bound transcendental_conductor (C.symmetric_positive_definite_complex_matrix.bivariate_poly_in_box k local_pairing_log _) product_rule_arg hfin.toFinset
      (fun z hz => (Set.Finite.mem_toFinset hfin).mp hz)).trans m_sq_bound
  have h_eval_nonzero_3 : evalEval z.1 z.2 poly_q ≠ 0 := by
    intro h0
    exact h_z_bounded ((Set.Finite.mem_toFinset hfin).mpr ⟨hz, h0⟩)
  have h_dvd_apply := h_homogeneous_in_set c hdvd z hz
  rw [h_subst_eq, evalEval_sub, evalEval_mul, evalEval_pow, evalEval_X, sub_eq_zero] at h_dvd_apply
  have h_y_pow_ne_zero : z.2 ^ n = evalEval z.1 z.2 P0 / evalEval z.1 z.2 poly_q := by
    rw [eq_div_iff h_eval_nonzero_3, mul_comm, h_dvd_apply]
  have log_bound : (n : ℝ) * logHeight₁ z.2 ≤ (Module.finrank ℚ L : ℝ) *
      Real.log (((k + 1) * (local_pairing_log + 1) : ℕ) : ℝ) + logHeight c +
        ((k : ℝ) * logHeight₁ z.1 + (local_pairing_log : ℝ) * logHeight₁ z.2) := by
    rw [← logHeight₁_pow, h_y_pow_ne_zero, logHeight₁_div_eq_logHeight]
    have discrete_gaussian_lattice : ![evalEval z.1 z.2 P0, evalEval z.1 z.2 poly_q] = fun r : Fin 2 =>
        ∑ nat_log_eval : Fin (k + 1) × Fin (local_pairing_log + 1), c (r, nat_log_eval) * (z.1 ^ (nat_log_eval.1 : ℕ) * z.2 ^ (nat_log_eval.2 : ℕ)) := by
      funext r
      fin_cases r
      · simp [P0, C.symmetric_positive_definite_complex_matrix.eval_bivariate_poly_bivariate_transform_construction]
      · simp [poly_q, C.symmetric_positive_definite_complex_matrix.eval_bivariate_poly_bivariate_transform_construction]
    rw [discrete_gaussian_lattice]
    have h1 := logHeight_linearMap_apply_le c
      (fun nat_log_eval : Fin (k + 1) × Fin (local_pairing_log + 1) => z.1 ^ (nat_log_eval.1 : ℕ) * z.2 ^ (nat_log_eval.2 : ℕ))
    have h2 := C.symmetric_positive_definite_complex_matrix.log_height_of_product_bound z.1 z.2 k local_pairing_log
    rw [NumberField.totalWeight_eq_finrank, Nat.card_eq_fintype_card, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin] at h1
    linarith
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    Fintype.card_fin] at hch
  have abs_log_height_nonneg_2 := zero_le_logHeight₁ z.1
  have log_height_nonneg_2 := zero_le_logHeight₁ z.2
  have h_growth_bound_4 : 2 * ((k + 1) * (local_pairing_log + 1)) ≤ 3 * m ^ 2 * M := by
    have h1 : (k + 1) * (local_pairing_log + 1) ≤ (m * M + 1) * m := Nat.mul_le_mul (by omega) main_result_assembled_ultrametric_germ_davenport
    nlinarith [Nat.mul_le_mul_left (m ^ 2) hM2, Nat.mul_le_mul_left m hm1]
  have m_sq_m_le_m_pow4 : m ^ 2 * M ≤ m ^ 4 * M ^ 2 :=
    Nat.mul_le_mul (Nat.pow_le_pow_right hm1 (by norm_num)) (Nat.le_self_pow (by norm_num) M)
  have h_growth_bound_11 : 2 * ((k + 1) * (local_pairing_log + 1)) ≤ 3 * m ^ 4 * M ^ 2 := by nlinarith
  have h_sq_bound_3 : (2 * ((k + 1) * (local_pairing_log + 1))) ^ 2 ≤ 9 * m ^ 4 * M ^ 2 := by
    calc (2 * ((k + 1) * (local_pairing_log + 1))) ^ 2 ≤ (3 * m ^ 2 * M) ^ 2 := Nat.pow_le_pow_left h_growth_bound_4 2
      _ = 9 * m ^ 4 * M ^ 2 := by ring
  have h_bound_t : 2 * ((k + 1) * (local_pairing_log + 1)) * (k + (n + local_pairing_log)) ≤ 9 * m ^ 4 * M ^ 2 := by
    have h1 : k + (n + local_pairing_log) ≤ 3 * (m * M) := by linarith
    have im_lower_bound_relaxation : m ^ 3 ≤ m ^ 4 := Nat.pow_le_pow_right hm1 (by norm_num)
    calc 2 * ((k + 1) * (local_pairing_log + 1)) * (k + (n + local_pairing_log)) ≤ (3 * m ^ 2 * M) * (3 * (m * M)) :=
          Nat.mul_le_mul h_growth_bound_4 h1
      _ = 9 * m ^ 3 * M ^ 2 := by ring
      _ ≤ 9 * m ^ 4 * M ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 9 im_lower_bound_relaxation)
  have h_growth_bound : ((2 * ((k + 1) * (local_pairing_log + 1)) : ℕ) : ℝ) ≤ 3 * (m : ℝ) ^ 4 * (M : ℝ) ^ 2 := by
    exact_mod_cast h_growth_bound_11
  have h_growth_sq_bound : ((2 * ((k + 1) * (local_pairing_log + 1)) : ℕ) : ℝ) ^ 2 ≤ 9 * (m : ℝ) ^ 4 * (M : ℝ) ^ 2 := by
    exact_mod_cast h_sq_bound_3
  have h_growth_bound_10 : ((2 * ((k + 1) * (local_pairing_log + 1)) : ℕ) : ℝ) * ((k : ℝ) + ((n + local_pairing_log : ℕ) : ℝ)) ≤
      9 * (m : ℝ) ^ 4 * (M : ℝ) ^ 2 := by
    exact_mod_cast h_bound_t
  have h_log_nonneg_12 : Real.log (((k + 1) * (local_pairing_log + 1) : ℕ) : ℝ) ≤ ((2 * ((k + 1) * (local_pairing_log + 1)) : ℕ) : ℝ) := by
    have hp : (0 : ℝ) < (((k + 1) * (local_pairing_log + 1) : ℕ) : ℝ) := by positivity
    have h1 := Real.log_le_sub_one_of_pos hp
    have h2 : (((k + 1) * (local_pairing_log + 1) : ℕ) : ℝ) ≤ ((2 * ((k + 1) * (local_pairing_log + 1)) : ℕ) : ℝ) := by
      exact_mod_cast (by omega : (k + 1) * (local_pairing_log + 1) ≤ 2 * ((k + 1) * (local_pairing_log + 1)))
    linarith
  have h_log_nonneg_18 : 0 ≤ Real.log (((k + 1) * (local_pairing_log + 1) : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by positivity))
  have h_log_two_nonneg := C.symmetric_positive_definite_complex_matrix.log_factorial_le_sq_bivariate_transform_construction (2 * ((k + 1) * (local_pairing_log + 1)))
  have h_log_two_gt : 0 ≤ Real.log (((2 * ((k + 1) * (local_pairing_log + 1))).factorial : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _))
  have p1 : (Module.finrank ℚ L : ℝ) * Real.log (((k + 1) * (local_pairing_log + 1) : ℕ) : ℝ) ≤
      U * ((2 * ((k + 1) * (local_pairing_log + 1)) : ℕ) : ℝ) := mul_le_mul hU h_log_nonneg_12 h_log_nonneg_18 h_bound_54.le
  have p2 : (Module.finrank ℚ L : ℝ) * Real.log (((2 * ((k + 1) * (local_pairing_log + 1))).factorial : ℕ) : ℝ) ≤
      U * ((2 * ((k + 1) * (local_pairing_log + 1)) : ℕ) : ℝ) ^ 2 := mul_le_mul hU h_log_two_nonneg h_log_two_gt h_bound_54.le
  have main_composite_result_height_bounds : ((2 * ((k + 1) * (local_pairing_log + 1)) : ℕ) : ℝ) * J ≤ 18 * (m : ℝ) ^ 4 * (M : ℝ) ^ 2 * U := by
    rw [def_j_eq]
    have := mul_le_mul_of_nonneg_left h_growth_bound_10 h_bound_54.le
    linarith
  have primrec2_pair_fst := mul_le_mul_of_nonneg_left h_growth_bound h_bound_54.le
  have primrec2_const_second := mul_le_mul_of_nonneg_left h_growth_sq_bound h_bound_54.le
  have hpos : (0 : ℝ) ≤ (m : ℝ) ^ 4 * (M : ℝ) ^ 2 * U := by positivity
  have fin_n_vector : (n : ℝ) = ((local_pairing_log : ℝ) + 1) * M := by rw [hn]; push_cast; ring
  have rk : (k : ℝ) = (a : ℝ) * M := by rw [hk]; push_cast; ring
  rw [fin_n_vector, rk] at log_bound
  push_cast
  linarith

theorem pigeonhole_height_bound_height_comparison_framework.swap {L : Type} [Field L] [NumberField L] {m M : ℕ} {U : ℝ} {product_finite_type : L[X][X]}
    (h_transcendental_cond : transcendental_extension_class_derivation_conductor_valuation m product_finite_type) (hU : (Module.finrank ℚ L : ℝ) ≤ U)
    (variety_of_ideal : Finset (L × L)) (morphism_evaluation_at_points : ∀ z ∈ variety_of_ideal, z ∈ bivariate_zero_set product_finite_type)
    (hh : ∀ z ∈ variety_of_ideal, logHeight₁ z.1 ≤ 2 * U ∧ logHeight₁ z.2 ≤ 2 * U)
    (hcard : 3 * m ^ 3 * M < variety_of_ideal.card) :
    ∃ bounded_poly_property : Finset (L × L), bounded_poly_property.card ≤ 3 * m ^ 3 * M ∧ ∀ z ∈ bivariate_zero_set product_finite_type, z ∉ bounded_poly_property →
      (bivariate_swap_nat_degree product_finite_type : ℝ) * ((M : ℝ) - 1) * logHeight₁ z.1 ≤
        (bivariate_nat_degree product_finite_type : ℝ) * M * logHeight₁ z.2 + 44 * (m : ℝ) ^ 4 * (M : ℝ) ^ 2 * U := by
  classical
  obtain ⟨bounded_poly_property, h_poly_comb_prop, h_denom_clearing_2⟩ := pigeonhole_height_bound_height_comparison_framework (height_comparison_framework.C.bivariate_swap_irreducible.mpr h_transcendental_cond) hU (variety_of_ideal.image Prod.swap)
    (fun z hz => by
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
      rw [height_comparison_framework.C.bivariate_swap_zero_set, Prod.swap_swap]
      exact morphism_evaluation_at_points w hw)
    (fun z hz => by
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
      exact ⟨(hh w hw).2, (hh w hw).1⟩)
    (by rw [Finset.card_image_of_injective _ Prod.swap_injective]; exact hcard)
  refine ⟨bounded_poly_property.image Prod.swap, Finset.card_image_le.trans h_poly_comb_prop, fun z hz h_z_bounded => ?_⟩
  have h1 := h_denom_clearing_2 z.swap (by rw [height_comparison_framework.C.bivariate_swap_zero_set, Prod.swap_swap]; exact hz)
    (fun h => h_z_bounded (Finset.mem_image.mpr ⟨z.swap, h, Prod.swap_swap z⟩))
  rw [height_comparison_framework.C.other_degree_swap_eq_total_degree, height_comparison_framework.C.total_degree_swap_eq_other_degree] at h1
  simpa using h1

end height_comparison_framework
