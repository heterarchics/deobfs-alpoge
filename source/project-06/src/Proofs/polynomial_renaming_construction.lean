module
public import Proofs.height_bound_derivations

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.height_bound_roth_theorem
open MvPolynomial Matrix Height
open bounded_height_framework.height_bound_implications.algebraic_height_bounds_4 (choice_admissibility mv_polynomial_coefficient_sum_abs)
open Fintype (card)

namespace polynomial_renaming_construction

lemma rename_injective_height_transfer_and_size_bounds {σ τ : Type} {f : σ → τ} (hf : Function.Injective f) {X b : ℕ}
    {p : MvPolynomial σ ℤ} (h : choice_admissibility X b p) : choice_admissibility X b (rename f p) := by
  classical
  refine ⟨(totalDegree_rename_le f p).trans h.1, le_of_eq_of_le ?_ h.2⟩
  unfold mv_polynomial_coefficient_sum_abs
  rw [support_rename_of_injective hf,
    Finset.sum_image fun a _ b _ hab => Finsupp.mapDomain_injective hf hab]
  simp [coeff_rename_mapDomain f hf]

lemma x_minus_one_property {τ : Type} (k : τ) {X b : ℕ} (hX : 2 ≤ X) (hb : 1 ≤ b) :
    choice_admissibility X b (MvPolynomial.X k - 1 : MvPolynomial τ ℤ) := by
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
    calc mv_polynomial_coefficient_sum_abs (MvPolynomial.X k - 1 : MvPolynomial τ ℤ)
        ≤ ∑ e ∈ ({Finsupp.single k 1, 0} : Finset (τ →₀ ℕ)),
            ((MvPolynomial.X k - 1 : MvPolynomial τ ℤ).coeff e).natAbs :=
          Finset.sum_le_sum_of_subset hsub
      _ ≤ ∑ _e ∈ ({Finsupp.single k 1, 0} : Finset (τ →₀ ℕ)), 1 := Finset.sum_le_sum fun e _ => hcoeff e
      _ ≤ 2 := by simp
      _ ≤ X := hX
      _ ≤ X ^ b := Nat.le_self_pow (by omega) X

lemma pderiv_of_unrenamed_variable_is_zero {σ τ : Type} {f : σ → τ} {t : τ} (h : ∀ s, f s ≠ t)
    (p : MvPolynomial σ ℤ) : pderiv t (rename f p) = 0 :=
  pderiv_eq_zero_of_notMem_vars fun ht => by
    obtain ⟨s, -, hs⟩ := mem_vars_rename f p ht
    exact h s hs

lemma pderiv_sum_reindexing {σ τ : Type} [Fintype σ] [Fintype τ] {f : σ → τ}
    (hf : Function.Injective f) (x v : τ → ℚ) (p : MvPolynomial σ ℤ) :
    ∑ t, aeval x (pderiv t (rename f p)) * v t = ∑ s, aeval (x ∘ f) (pderiv s p) * v (f s) := by
  refine (Fintype.sum_of_injective f hf _ _ (fun t ht => ?_) fun s => ?_).symm
  · rw [pderiv_of_unrenamed_variable_is_zero (fun s hs => ht ⟨s, hs⟩), map_zero, zero_mul]
  · rw [pderiv_rename hf, aeval_rename]


section System
variable {ι β : Type}

def lift_to_away_den (x : ι → ℚ) (I : β → ι) : β ⊕ (ι ⊕ Unit) → ℚ :=
  Sum.elim (x ∘ I) (Sum.elim x fun _ => 1)

def sum_map_id_inl (l : ι) : Option β → β ⊕ (ι ⊕ Unit) := fun o => o.elim (.inr (.inl l)) .inl

def rho_def (P : ι → MvPolynomial (Option β) ℤ) : ι ⊕ Unit → MvPolynomial (β ⊕ (ι ⊕ Unit)) ℤ :=
  Sum.elim (fun l => rename (sum_map_id_inl l) (P l)) fun _ => MvPolynomial.X (.inr (.inr ())) - 1

def matrix_extension [DecidableEq β] (N : Matrix β ι ℚ) : Matrix β (β ⊕ (ι ⊕ Unit)) ℚ :=
  of fun b => Sum.elim (fun c => if b = c then 1 else 0) (Sum.elim (N b) fun _ => 0)

lemma sum_map_id_inl_injective (l : ι) : Function.Injective (sum_map_id_inl (β := β) l) := by
  rintro (_ | c) (_ | c') h <;> simp_all [sum_map_id_inl]

lemma option_elim_compose_eq (x : ι → ℚ) (I : β → ι) (l : ι) :
    lift_to_away_den x I ∘ sum_map_id_inl l = fun o : Option β => o.elim (x l) (x ∘ I) := by
  funext o
  cases o <;> rfl

lemma aeval_result_nonzero [Fintype ι] [DecidableEq ι] (x : ι → ℚ) (I : β → ι)
    (P : ι → MvPolynomial (Option β) ℤ)
    (h : ∀ l, aeval (fun o : Option β => o.elim (x l) (x ∘ I)) (pderiv none (P l)) ≠ 0) :
    aeval (lift_to_away_den x I) (bounded_height_framework.V.four_distinct_indices.wit_jacobian_determinant (rho_def P)) ≠ 0 := by
  have hdiag : (aeval (lift_to_away_den x I)).mapMatrix (of fun i j => pderiv (.inr j) (rho_def P i)) =
      diagonal (Sum.elim (fun l => aeval (fun o : Option β => o.elim (x l) (x ∘ I))
        (pderiv none (P l))) fun _ => 1) := by
    ext i j
    rcases i with l | ⟨⟩ <;> rcases j with l' | ⟨⟩
    · by_cases hl : l = l'
      · subst hl
        simp only [AlgHom.mapMatrix_apply, map_apply, of_apply, rho_def, Sum.elim_inl,
          diagonal_apply_eq]
        rw [show (Sum.inr (Sum.inl l) : β ⊕ (ι ⊕ Unit)) = sum_map_id_inl l none from rfl,
          pderiv_rename (sum_map_id_inl_injective l), aeval_rename, option_elim_compose_eq]
      · have kernel_nonzero : ∀ o, sum_map_id_inl (β := β) l o ≠ .inr (.inl l') := by
          rintro (_ | c) ho <;> simp_all [sum_map_id_inl]
        simp [rho_def, pderiv_of_unrenamed_variable_is_zero kernel_nonzero, hl]
    · have kernel_nonzero : ∀ o, sum_map_id_inl (β := β) l o ≠ .inr (.inr ()) := by
        rintro (_ | c) ho <;> simp [sum_map_id_inl] at ho
      simp [rho_def, pderiv_of_unrenamed_variable_is_zero kernel_nonzero]
    · simp [rho_def]
    · simp [rho_def]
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
theorem main_result_30 : polynomial_renaming_construction := by
  classical
  intro join_meet_defect h_defect_term_2 hTypes a X L m J ι β _ _ _ x U I P ha h_a_le_l hι hX left_kernel_of_one_minus_eps hx hhx hI det_bound_divisibility hP hT hG
  obtain ⟨wronskian_valuation_bounds_2, term_chslfo⟩ := h_defect_term_2
  have nonvanishing_log_representation : 0 < Real.log X := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have h_pos : 0 < J := lt_of_lt_of_le (mul_pos (by positivity) nonvanishing_log_representation) hT
  rcases isEmpty_or_nonempty β with hβ | hβ
  · exfalso
    have h0 : witt_vector_bound x (empty_index_matrix ι) (empty_index_matrix ι) (J / a) :=
      wronskian_valuation_bounds_2 ι ι Empty Empty β Empty x id (empty_index_matrix ι) U (empty_index_matrix ι) (empty_index_matrix ι) 0 0 1
        (Equiv.equivOfIsEmpty Empty β) (J / a) (J / a) le_rfl (by ext i; exact i.elim)
        (by ext i; exact i.elim) (by simp) hG
    have h1 := (term_chslfo ι Empty x (empty_index_matrix ι) (J / a)).1.1 h0
    have h2 : 0 < J / a := div_pos h_pos (by exact_mod_cast ha)
    linarith
  set M := (of fun b c => U b (I c))⁻¹ with matrix_def_proof
  have hM : M.det ≠ 0 := by
    rw [matrix_def_proof, det_nonsing_inv, Ring.inverse_eq_inv']
    exact inv_ne_zero det_bound_divisibility
  have h_intro_var_22 : One.green_function_bound (lift_to_away_den x I) (matrix_extension (M * U)) (J / a) := by
    refine (term_chslfo (β ⊕ (ι ⊕ Unit)) β (lift_to_away_den x I) (matrix_extension (M * U)) (J / a)).2 ?_
    exact wronskian_valuation_bounds_2 ι (β ⊕ (ι ⊕ Unit)) Empty Empty β β (lift_to_away_den x I) (Sum.inr ∘ Sum.inl) (empty_index_matrix ι) U
      (empty_index_matrix _) (matrix_extension (M * U)) 0 0 M (Equiv.refl β) _ _ le_rfl (by ext i; exact i.elim)
      (by ext b l; simp [matrix_extension]) hM hG
  have hcard : card β + card (ι ⊕ Unit) ≤ 2 * a + 1 := by
    have := Fintype.card_le_of_injective I hI
    simp only [Fintype.card_sum, Fintype.card_unit]
    omega
  refine hTypes (2 * a + 1) a (2 ^ 2 ^ L) (2 ^ 2 ^ One.threshold_parameter (2 * a + 1) a L) m _
    (join_meet_defect (2 * a + 1) a L m ha h_a_le_l) β (ι ⊕ Unit) X (rho_def P) (lift_to_away_den x I) (matrix_extension (M * U)) J
    Fintype.card_pos (by simp) hcard hX ?_ (aeval_result_nonzero x I P fun l => (hP l).2.2.1) ?_
    (fun b c => by simp [matrix_extension]) ?_ hT ?_ h_intro_var_22
  · rintro (l | ⟨⟩)
    · refine ⟨rename_injective_height_transfer_and_size_bounds (sum_map_id_inl_injective l) (hP l).1, ?_⟩
      simp only [rho_def, Sum.elim_inl]
      rw [aeval_rename, option_elim_compose_eq]
      exact (hP l).2.1
    · exact ⟨x_minus_one_property _ hX Nat.one_le_two_pow, by simp [rho_def, lift_to_away_den]⟩
  · rintro (b | l | ⟨⟩) <;> simp [lift_to_away_den, hx]
  · rintro b (l | ⟨⟩)
    · simp only [rho_def, Sum.elim_inl]
      rw [pderiv_sum_reindexing (sum_map_id_inl_injective l), option_elim_compose_eq, Fintype.sum_option]
      simp only [sum_map_id_inl, Option.elim_none, Option.elim_some, matrix_extension, of_apply, Sum.elim_inr,
        Sum.elim_inl, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      exact matrix_inverse_linear_combination U I det_bound_divisibility l _ _ (hP l).2.2.2 b
    · simp [rho_def, pderiv_X, matrix_extension, Pi.single_apply]
  · have hsub : ∑ b, logHeight₁ (x (I b)) ≤ ∑ l, logHeight₁ (x l) := by
      rw [← Finset.sum_image (f := fun l => logHeight₁ (x l)) fun b _ c _ h => hI h]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun l _ _ => zero_le_logHeight₁ _
    simp only [Fintype.sum_sum_type, lift_to_away_den, Sum.elim_inl, Sum.elim_inr, Function.comp_apply,
      logHeight₁_one, Finset.sum_const_zero, add_zero]
    push_cast
    nlinarith

end bounded_height_framework.V.height_bound_roth_theorem
