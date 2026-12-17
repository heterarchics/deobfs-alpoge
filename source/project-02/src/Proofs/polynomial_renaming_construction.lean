module
public import Proofs.height_bound_derivations

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.height_bound_roth_theorem
open MvPolynomial Matrix Height
open bounded_height_framework.height_bound_implications.algebraic_height_bounds_4 (MainHypothesis mv_polynomial_l1_norm_polynomial_l1_norm_height)
open Fintype (card)

namespace polynomial_renaming_construction

lemma rename_injective_height_transfer_and_size_bounds {σ τ : Type} {f : σ → τ} (hf : Function.Injective f) {X b : ℕ}
    {p : MvPolynomial σ ℤ} (h : MainHypothesis X b p) : MainHypothesis X b (rename f p) := by
  classical
  refine ⟨(totalDegree_rename_le f p).trans h.1, le_of_eq_of_le ?_ h.2⟩
  unfold mv_polynomial_l1_norm_polynomial_l1_norm_height
  rw [support_rename_of_injective hf,
    Finset.sum_image fun a _ b _ hab => Finsupp.mapDomain_injective hf hab]
  simp [coeff_rename_mapDomain f hf]

lemma x_minus_one_property {τ : Type} (k : τ) {X b : ℕ} (hX : 2 ≤ X) (hb : 1 ≤ b) :
    MainHypothesis X b (MvPolynomial.X k - 1 : MvPolynomial τ ℤ) := by
  classical
  refine ⟨(totalDegree_sub _ _).trans ?_, ?_⟩
  · simp [totalDegree_X, hb]
  · have hsub : (MvPolynomial.X k - 1 : MvPolynomial τ ℤ).support ⊆ {Finsupp.single k 1, 0} := by
      intro e he
      rw [mem_support_iff] at he
      by_contra kernel_nonzero
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at kernel_nonzero
      simp [coeff_X, coeff_one, Ne.symm kernel_nonzero.1, Ne.symm kernel_nonzero.2] at he
    have hcoeff : ∀ e, ((MvPolynomial.X k - 1 : MvPolynomial τ ℤ).coeff e).natAbs ≤ 1 := by
      intro e
      simp only [coeff_sub, coeff_X, coeff_one]
      split_ifs <;> simp_all
    calc mv_polynomial_l1_norm_polynomial_l1_norm_height (MvPolynomial.X k - 1 : MvPolynomial τ ℤ)
        ≤ ∑ e ∈ ({Finsupp.single k 1, 0} : Finset (τ →₀ ℕ)),
            ((MvPolynomial.X k - 1 : MvPolynomial τ ℤ).coeff e).natAbs :=
          Finset.sum_le_sum_of_subset hsub
      _ ≤ ∑ _e ∈ ({Finsupp.single k 1, 0} : Finset (τ →₀ ℕ)), 1 := Finset.sum_le_sum fun e _ => hcoeff e
      _ ≤ 2 := by simp
      _ ≤ X := hX
      _ ≤ X ^ b := Nat.le_self_pow (by omega) X

lemma pderiv_rename_irrelevant_var {σ τ : Type} {f : σ → τ} {t : τ} (h : ∀ s, f s ≠ t)
    (p : MvPolynomial σ ℤ) : pderiv t (rename f p) = 0 :=
  pderiv_eq_zero_of_notMem_vars fun ht => by
    obtain ⟨s, -, hs⟩ := mem_vars_rename f p ht
    exact h s hs

lemma pderiv_rename_injective_approximation_algebraic_properties {σ τ : Type} [Fintype σ] [Fintype τ] {f : σ → τ}
    (hf : Function.Injective f) (x v : τ → ℚ) (p : MvPolynomial σ ℤ) :
    ∑ t, aeval x (pderiv t (rename f p)) * v t = ∑ s, aeval (x ∘ f) (pderiv s p) * v (f s) := by
  refine (Fintype.sum_of_injective f hf _ _ (fun t ht => ?_) fun s => ?_).symm
  · rw [pderiv_rename_irrelevant_var (fun s hs => ht ⟨s, hs⟩), map_zero, zero_mul]
  · rw [pderiv_rename hf, aeval_rename]


section System
variable {ι β : Type}

def evaluation_2 (x : ι → ℚ) (I : β → ι) : β ⊕ (ι ⊕ Unit) → ℚ :=
  Sum.elim (x ∘ I) (Sum.elim x fun _ => 1)

def option_elim_to_sum (l : ι) : Option β → β ⊕ (ι ⊕ Unit) := fun o => o.elim (.inr (.inl l)) .inl

def build_covering_data (P : ι → MvPolynomial (Option β) ℤ) : ι ⊕ Unit → MvPolynomial (β ⊕ (ι ⊕ Unit)) ℤ :=
  Sum.elim (fun l => rename (option_elim_to_sum l) (P l)) fun _ => MvPolynomial.X (.inr (.inr ())) - 1

def matrix_extension [DecidableEq β] (N : Matrix β ι ℚ) : Matrix β (β ⊕ (ι ⊕ Unit)) ℚ :=
  of fun b => Sum.elim (fun c => if b = c then 1 else 0) (Sum.elim (N b) fun _ => 0)

lemma injective_option_elim_map (l : ι) : Function.Injective (option_elim_to_sum (β := β) l) := by
  rintro (_ | c) (_ | c') h <;> simp_all [option_elim_to_sum]

lemma option_elim_compose_eq (x : ι → ℚ) (I : β → ι) (l : ι) :
    evaluation_2 x I ∘ option_elim_to_sum l = fun o : Option β => o.elim (x l) (x ∘ I) := by
  funext o
  cases o <;> rfl

lemma aeval_nonzero_via_partial_derivatives [Fintype ι] [DecidableEq ι] (x : ι → ℚ) (I : β → ι)
    (P : ι → MvPolynomial (Option β) ℤ)
    (h : ∀ l, aeval (fun o : Option β => o.elim (x l) (x ∘ I)) (pderiv none (P l)) ≠ 0) :
    aeval (evaluation_2 x I) (bounded_height_framework.V.four_distinct_indices.wit_jacobian_determinant (build_covering_data P)) ≠ 0 := by
  have hdiag : (aeval (evaluation_2 x I)).mapMatrix (of fun i j => pderiv (.inr j) (build_covering_data P i)) =
      diagonal (Sum.elim (fun l => aeval (fun o : Option β => o.elim (x l) (x ∘ I))
        (pderiv none (P l))) fun _ => 1) := by
    ext i j
    rcases i with l | ⟨⟩ <;> rcases j with l' | ⟨⟩
    · by_cases hl : l = l'
      · subst hl
        simp only [AlgHom.mapMatrix_apply, map_apply, of_apply, build_covering_data, Sum.elim_inl,
          diagonal_apply_eq]
        rw [show (Sum.inr (Sum.inl l) : β ⊕ (ι ⊕ Unit)) = option_elim_to_sum l none from rfl,
          pderiv_rename (injective_option_elim_map l), aeval_rename, option_elim_compose_eq]
      · have kernel_nonzero : ∀ o, option_elim_to_sum (β := β) l o ≠ .inr (.inl l') := by
          rintro (_ | c) ho <;> simp_all [option_elim_to_sum]
        simp [build_covering_data, pderiv_rename_irrelevant_var kernel_nonzero, hl]
    · have kernel_nonzero : ∀ o, option_elim_to_sum (β := β) l o ≠ .inr (.inr ()) := by
        rintro (_ | c) ho <;> simp [option_elim_to_sum] at ho
      simp [build_covering_data, pderiv_rename_irrelevant_var kernel_nonzero]
    · simp [build_covering_data]
    · simp [build_covering_data]
  rw [bounded_height_framework.V.four_distinct_indices.wit_jacobian_determinant, AlgHom.map_det, hdiag, det_diagonal, Fintype.prod_sum_type]
  simpa using Finset.prod_ne_zero_iff.mpr fun l _ => h l

lemma matrix_inverse_linear_combination [Fintype β] [DecidableEq β] (U : Matrix β ι ℚ) (I : β → ι)
    (det_bound_divisibility : (of fun b c => U b (I c)).det ≠ 0) (l : ι) (norm_quotient_bound : ℚ) (D : β → ℚ)
    (h : ∀ b, norm_quotient_bound * U b l + ∑ c, D c * U b (I c) = 0) (a : β) :
    norm_quotient_bound * ((of fun b c => U b (I c))⁻¹ * U) a l + D a = 0 := by
  set M := (of fun b c => U b (I c))⁻¹
  have h_in_z_a : M * of (fun b c => U b (I c)) = 1 := nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr det_bound_divisibility)
  have key : ∀ c, ∑ b, M a b * U b (I c) = if a = c then 1 else 0 := fun c => by
    simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun h_in_z_a a) c
  have e2 : ∑ b, ∑ c, M a b * (D c * U b (I c)) = D a := by
    rw [Finset.sum_comm]
    simp_rw [show ∀ b c, M a b * (D c * U b (I c)) = D c * (M a b * U b (I c)) from
      fun _ _ => by ring, ← Finset.mul_sum, key]
    simp
  calc norm_quotient_bound * (M * U) a l + D a = ∑ b, M a b * (norm_quotient_bound * U b l + ∑ c, D c * U b (I c)) := by
        rw [Matrix.mul_apply, Finset.mul_sum, ← e2]
        simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
        congr 1
        exact Finset.sum_congr rfl fun _ _ => by ring
    _ = 0 := by simp [h]

end System

end polynomial_renaming_construction

open polynomial_renaming_construction in
theorem main_result_108 : polynomial_renaming_construction := by
  classical
  intro join_meet_defect h_defect_term_2 hTypes a X L m J ι β _ _ _ x U I P ha h_a_le_l hι hX left_kernel_of_one_minus_eps hx hhx hI det_bound_divisibility hP hT hG
  obtain ⟨wronskian_valuation_bounds, term_rlfrrq⟩ := h_defect_term_2
  have nonvanishing_log_representation : 0 < Real.log X := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have h_pos_2 : 0 < J := lt_of_lt_of_le (mul_pos (by positivity) nonvanishing_log_representation) hT
  rcases isEmpty_or_nonempty β with hβ | hβ
  · exfalso
    have h0 : witt_vector_bound x (empty_index_matrix ι) (empty_index_matrix ι) (J / a) :=
      wronskian_valuation_bounds ι ι Empty Empty β Empty x id (empty_index_matrix ι) U (empty_index_matrix ι) (empty_index_matrix ι) 0 0 1
        (Equiv.equivOfIsEmpty Empty β) (J / a) (J / a) le_rfl (by ext i; exact i.elim)
        (by ext i; exact i.elim) (by simp) hG
    have h1 := (term_rlfrrq ι Empty x (empty_index_matrix ι) (J / a)).1.1 h0
    have h2 : 0 < J / a := div_pos h_pos_2 (by exact_mod_cast ha)
    linarith
  set M := (of fun b c => U b (I c))⁻¹ with matrix_def_proof
  have hM : M.det ≠ 0 := by
    rw [matrix_def_proof, det_nonsing_inv, Ring.inverse_eq_inv']
    exact inv_ne_zero det_bound_divisibility
  have h_intro_var_32 : One.green_function_bound (evaluation_2 x I) (matrix_extension (M * U)) (J / a) := by
    refine (term_rlfrrq (β ⊕ (ι ⊕ Unit)) β (evaluation_2 x I) (matrix_extension (M * U)) (J / a)).2 ?_
    exact wronskian_valuation_bounds ι (β ⊕ (ι ⊕ Unit)) Empty Empty β β (evaluation_2 x I) (Sum.inr ∘ Sum.inl) (empty_index_matrix ι) U
      (empty_index_matrix _) (matrix_extension (M * U)) 0 0 M (Equiv.refl β) _ _ le_rfl (by ext i; exact i.elim)
      (by ext b l; simp [matrix_extension]) hM hG
  have hcard : card β + card (ι ⊕ Unit) ≤ 2 * a + 1 := by
    have := Fintype.card_le_of_injective I hI
    simp only [Fintype.card_sum, Fintype.card_unit]
    omega
  refine hTypes (2 * a + 1) a (2 ^ 2 ^ L) (2 ^ 2 ^ One.threshold_parameter (2 * a + 1) a L) m _
    (join_meet_defect (2 * a + 1) a L m ha h_a_le_l) β (ι ⊕ Unit) X (build_covering_data P) (evaluation_2 x I) (matrix_extension (M * U)) J
    Fintype.card_pos (by simp) hcard hX ?_ (aeval_nonzero_via_partial_derivatives x I P fun l => (hP l).2.2.1) ?_
    (fun b c => by simp [matrix_extension]) ?_ hT ?_ h_intro_var_32
  · rintro (l | ⟨⟩)
    · refine ⟨rename_injective_height_transfer_and_size_bounds (injective_option_elim_map l) (hP l).1, ?_⟩
      simp only [build_covering_data, Sum.elim_inl]
      rw [aeval_rename, option_elim_compose_eq]
      exact (hP l).2.1
    · exact ⟨x_minus_one_property _ hX Nat.one_le_two_pow, by simp [build_covering_data, evaluation_2]⟩
  · rintro (b | l | ⟨⟩) <;> simp [evaluation_2, hx]
  · rintro b (l | ⟨⟩)
    · simp only [build_covering_data, Sum.elim_inl]
      rw [pderiv_rename_injective_approximation_algebraic_properties (injective_option_elim_map l), option_elim_compose_eq, Fintype.sum_option]
      simp only [option_elim_to_sum, Option.elim_none, Option.elim_some, matrix_extension, of_apply, Sum.elim_inr,
        Sum.elim_inl, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      exact matrix_inverse_linear_combination U I det_bound_divisibility l _ _ (hP l).2.2.2 b
    · simp [build_covering_data, pderiv_X, matrix_extension, Pi.single_apply]
  · have hsub : ∑ b, logHeight₁ (x (I b)) ≤ ∑ l, logHeight₁ (x l) := by
      rw [← Finset.sum_image (f := fun l => logHeight₁ (x l)) fun b _ c _ h => hI h]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun l _ _ => zero_le_logHeight₁ _
    simp only [Fintype.sum_sum_type, evaluation_2, Sum.elim_inl, Sum.elim_inr, Function.comp_apply,
      logHeight₁_one, Finset.sum_const_zero, add_zero]
    push_cast
    nlinarith

end bounded_height_framework.V.height_bound_roth_theorem
