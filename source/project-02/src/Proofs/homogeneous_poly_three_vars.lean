import Mathlib

open MvPolynomial

namespace bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main.homogeneous_root_three_vars

variable {L : Type} [Field L]

theorem homogeneous_form_scaling {G : MvPolynomial (Fin 3) L} {a : ℕ} (hG : G.IsHomogeneous a)
    (t : L) (x : Fin 3 → L) : eval (t • x) G = t ^ a * eval x G := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  rw [← hG.degree_eq_sum_deg_support hd]
  ring

theorem krull_dim_three_var_poly : ringKrullDim (MvPolynomial (Fin 3) L) = 3 := by
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field]
  simp

private noncomputable def aeval_zero_first_var : MvPolynomial (Fin 3) L →ₐ[L] MvPolynomial (Fin 3) L :=
  aeval fun i => if i = 0 then 0 else X i

private noncomputable def aeval_zero_last_var : MvPolynomial (Fin 3) L →ₐ[L] MvPolynomial (Fin 3) L :=
  aeval fun i => if i = 2 then X i else 0

theorem vanishing_ideal_singleton_height_ge3 :
    3 ≤ (vanishingIdeal L ({0} : Set (Fin 3 → L)) : Ideal (MvPolynomial (Fin 3) L)).height := by
  have hcomp : (aeval_zero_last_var (L := L)).comp aeval_zero_first_var = aeval_zero_last_var := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [aeval_zero_first_var, aeval_zero_last_var]
  have homogeneous_form_eval_diophantine_approximation_main_2 : (aeval (0 : Fin 3 → L)).comp (aeval_zero_last_var (L := L)) = aeval 0 := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [aeval_zero_last_var]
  set valuation_subring_matrix_transfer : Ideal (MvPolynomial (Fin 3) L) := RingHom.ker (aeval_zero_first_var (L := L))
  set lie_adjoint_and_bilinear_forms : Ideal (MvPolynomial (Fin 3) L) := RingHom.ker (aeval_zero_last_var (L := L))
  have height_zero_one_bound : (⊥ : Ideal (MvPolynomial (Fin 3) L)) < valuation_subring_matrix_transfer := by
    refine SetLike.lt_iff_le_and_exists.mpr ⟨bot_le, X 0, ?_, ?_⟩
    · simp [valuation_subring_matrix_transfer, aeval_zero_first_var]
    · simp [X_ne_zero]
  have h12 : valuation_subring_matrix_transfer < lie_adjoint_and_bilinear_forms := by
    refine SetLike.lt_iff_le_and_exists.mpr ⟨fun p hp => ?_, X 1, ?_, ?_⟩
    · have hp' : aeval_zero_first_var p = 0 := hp
      show aeval_zero_last_var p = 0
      rw [← AlgHom.congr_fun hcomp p, AlgHom.comp_apply, hp', map_zero]
    · simp [lie_adjoint_and_bilinear_forms, aeval_zero_last_var]
    · simp [valuation_subring_matrix_transfer, aeval_zero_first_var, X_ne_zero]
  have h23 : lie_adjoint_and_bilinear_forms < vanishingIdeal L ({0} : Set (Fin 3 → L)) := by
    refine SetLike.lt_iff_le_and_exists.mpr ⟨fun p hp => ?_, X 2, ?_, ?_⟩
    · have hp' : aeval_zero_last_var p = 0 := hp
      rw [mem_vanishingIdeal_singleton_iff, ← AlgHom.congr_fun homogeneous_form_eval_diophantine_approximation_main_2 p, AlgHom.comp_apply, hp',
        map_zero]
    · simp
    · simp [lie_adjoint_and_bilinear_forms, aeval_zero_last_var, X_ne_zero]
  have : valuation_subring_matrix_transfer.IsPrime := RingHom.ker_isPrime _
  have : lie_adjoint_and_bilinear_forms.IsPrime := RingHom.ker_isPrime _
  have a1 := Ideal.height_add_one_le_of_lt_of_isPrime height_zero_one_bound
  have a2 := Ideal.height_add_one_le_of_lt_of_isPrime h12
  have a3 := Ideal.height_add_one_le_of_lt_of_isPrime h23
  rw [Ideal.height_bot, zero_add] at a1
  calc (3 : ℕ∞) = 1 + 1 + 1 := by norm_num
    _ ≤ valuation_subring_matrix_transfer.height + 1 + 1 := by gcongr
    _ ≤ lie_adjoint_and_bilinear_forms.height + 1 := by gcongr
    _ ≤ _ := a3

theorem common_nonzero_root_two_homogeneous [IsAlgClosed L] {a b : ℕ} {G H : MvPolynomial (Fin 3) L} (ha : 0 < a)
    (hb : 0 < b) (hG : G.IsHomogeneous a) (hH : H.IsHomogeneous b) :
    ∃ x ≠ (0 : Fin 3 → L), eval x G = 0 ∧ eval x H = 0 := by
  classical
  by_contra hcon
  simp only [ne_eq, not_exists, not_and] at hcon
  set m0 : Ideal (MvPolynomial (Fin 3) L) := vanishingIdeal L ({0} : Set (Fin 3 → L)) with hm0
  set I : Ideal (MvPolynomial (Fin 3) L) :=
    Ideal.span ((({G, H} : Finset (MvPolynomial (Fin 3) L))) : Set (MvPolynomial (Fin 3) L))
    with hI
  have h_min_spec : eval 0 G = 0 := by
    simpa [zero_pow ha.ne'] using homogeneous_form_scaling hG 0 0
  have h_alg_indep_apply : eval 0 H = 0 := by
    simpa [zero_pow hb.ne'] using homogeneous_form_scaling hH 0 0
  have hIm : I ≤ m0 := by
    rw [hI, Ideal.span_le]
    intro p hp
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl <;> rw [hm0, SetLike.mem_coe, mem_vanishingIdeal_singleton_iff] <;>
      assumption
  have delta_bound_hypothesis : m0 ≤ I.radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := L)]
    apply vanishingIdeal_anti_mono
    intro x hx
    rw [hI, zeroLocus_span] at hx
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, Set.mem_ofPred_eq, forall_eq_or_imp, forall_eq] at hx
    by_contra hx0
    exact hcon x hx0 hx.1 hx.2
  have exists_orthogonal_nilpotent_element : m0 ∈ I.minimalPrimes :=
    ⟨⟨inferInstance, hIm⟩, fun q hq _ => le_trans delta_bound_hypothesis (hq.1.radical_le_iff.mpr hq.2)⟩
  have h2 := Ideal.height_le_card_of_mem_minimalPrimes_span_finset exists_orthogonal_nilpotent_element
  have h3 := vanishing_ideal_singleton_height_ge3 (L := L)
  have hc : (({G, H} : Finset (MvPolynomial (Fin 3) L)).card : ℕ∞) ≤ 2 := by
    exact_mod_cast Finset.card_le_two
  have := h3.trans (h2.trans hc)
  norm_num at this

end bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main.homogeneous_root_three_vars
