import Proofs.roth_theorem_height
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace reduction_valuation_roth
open MvPolynomial IntermediateField Filter E291425 ENNReal
noncomputable section

theorem ultrafilter_limit_structure_reduction_valuation_roth.valuation_normalized_polynomial_evaluation (σ : ultrafilter_limit_structure_reduction_valuation_roth) {t : ℕ} (s : Fin (t + 1) → σ.Q) (hs : ∀ a ∈ quotient_set_of_family s, σ.choice_admissibility a) (h0 : s 0 ≠ 0) :
    ∃ y : Fin (t + 1) → σ.Q, y 0 = 1 ∧ (∀ a ∈ quotient_set_of_family y, σ.choice_admissibility a) ∧ σ.norm_tuple y = σ.norm_tuple s ∧
      (∀ (P : MvPolynomial (Fin (t + 1)) dual_algebraic_closure_Q) m, P.IsHomogeneous m → aeval s P = aeval y P * s 0 ^ m) ∧
      ∀ O : ValuationSubring σ.Q, (∀ a, O.valuation (y a) = 1) → value_group_of_family O s = O.valuation (s 0) := by
  refine ⟨(s 0)⁻¹ • s, inv_mul_cancel₀ h0, ?_, σ.conjugation_element_smul_zeta s (inv_ne_zero h0), fun P m h => ?_, fun O h => ?_⟩
  · rintro _ ⟨i, j, rfl⟩
    exact hs _ ⟨i, j, mul_div_mul_left _ _ (inv_ne_zero h0)⟩
  · rw [E291425.aeval_smul_homogeneous_valuation_ring_hom_properties_8 h, mul_right_comm, ← mul_pow, inv_mul_cancel₀ h0, one_pow, one_mul]
  · refine le_antisymm (Finset.sup_le fun a _ => ?_) (Finset.le_sup (f := fun a => O.valuation (s a)) (Finset.mem_univ 0))
    rw [← mul_inv_cancel_left₀ h0 (s a), map_mul]
    exact (congrArg _ (h a)).trans_le (mul_one _).le
theorem alg_hom_surjective_lift (hV : v_condition_univ_linear_bound) (t : ℕ) : ∃ C : ℕ, ∀ A : Set (MvPolynomial (Fin (t + 1)) dual_algebraic_closure_Q), (∀ P ∈ A, ∃ m, P.IsHomogeneous m) →
    (∀ β, Prime β → ∃ P ∈ A, ¬ β ∣ P) → (∃ P ∈ A, P ≠ 0) → 0 < t → ∃ (G : MvPolynomial (Fin (t + 1)) dual_algebraic_closure_Q) (e : ℕ), G ≠ 0 ∧
    G.IsHomogeneous e ∧ ∀ (σ : ultrafilter_limit_structure_reduction_valuation_roth) (s : Fin (t + 1) → σ.Q), (∀ a ∈ quotient_set_of_family s, σ.choice_admissibility a) → aeval s G ≠ 0 →
      σ.nested_eliminate.mass {q | ∀ P ∈ A, (σ.nested_eliminate.O q).valuation (aeval s P) < value_group_of_family (σ.nested_eliminate.O q) s ^ P.totalDegree} ≤ C * σ.norm_tuple s := by
  refine ⟨2 * t + 3, fun A h1 h2 _ _ => ?_⟩
  obtain ⟨G, e, a1, a2, a3⟩ := homogeneous_polynomial_valuation_bound_reduction_valuation_roth hV A h1 h2
  refine ⟨X 0 * G, 1 + e, mul_ne_zero (X_ne_zero _) a1, (isHomogeneous_X _ _).mul a2, fun σ s hs h => ?_⟩
  rw [map_mul, aeval_X, mul_ne_zero_iff] at h
  obtain ⟨y, y_is_nonzero, box_power, box_scalar_multiple, card_le_two_pow_threshold, complex_expression_le_bound⟩ := σ.valuation_normalized_polynomial_evaluation s hs h.1
  rw [← box_scalar_multiple]
  refine le_trans ?_ (a3 σ y y_is_nonzero box_power (left_ne_zero_of_mul (card_le_two_pow_threshold G e a2 ▸ h.2)))
  refine σ.outer_measure_monotone_ultraproduct_valuation_measure _ _ fun q hq hu P hP => ?_
  rcases eq_or_ne P 0 with rfl | P0
  · simp
  obtain ⟨m, hm⟩ := h1 P hP
  have : (σ.valuation_subring_from_family q).valuation (aeval s P) < value_group_of_family (σ.valuation_subring_from_family q) s ^ P.totalDegree := hq P hP
  rwa [card_le_two_pow_threshold P m hm, hm.totalDegree P0, complex_expression_le_bound _ hu, map_mul, map_pow,
    mul_lt_iff_lt_one_left (pow_pos (zero_lt_iff.2 ((map_ne_zero _).2 h.1)) _)] at this
theorem le_sq_bound (hV : v_condition_univ_linear_bound) (t : ℕ) : ∃ C : ℕ, ∀ (H : MvPolynomial (Fin (t + 1)) dual_algebraic_closure_Q) (m : ℕ), H.IsHomogeneous m → Squarefree H →
    ∀ (σ : ultrafilter_limit_structure_reduction_valuation_roth) (s : Fin (t + 1) → σ.Q), (∀ a ∈ quotient_set_of_family s, σ.choice_admissibility a) → trace_and_rank_formula dual_algebraic_closure_Q (quotient_set_of_family s) = t → s ≠ 0 →
      σ.nested_eliminate.mass {q | (σ.nested_eliminate.O q).valuation (aeval s H) ≤
        (σ.nested_eliminate.O q).valuation (σ.nested_eliminate.ϖ q) ^ 2 * value_group_of_family (σ.nested_eliminate.O q) s ^ m} ≤ C * σ.norm_tuple s := by
  classical
  refine ⟨2 * t + 3 + (2 * t + 3), fun H m hH hq σ s hs ht s0 => ?_⟩
  obtain ⟨G, e, a1, a2, a3⟩ := homogeneous_polynomial_valuation_bound_reduction_valuation_roth hV (insert H (Set.range fun i => pderiv i H)) (by
    rintro _ (rfl | ⟨i, rfl⟩)
    exacts [⟨m, hH⟩, ⟨_, hH.pderiv⟩]) fun β hβ => by
      by_cases h : β ∣ H
      exacts [(prime_not_divides_derivative_of_squarefree hβ hq h).elim fun i h => ⟨_, .inr ⟨i, rfl⟩, h⟩, ⟨H, .inl rfl, h⟩]
  obtain ⟨G', e', c1, c2, matrix_divisibility_implies_subspace_preservation⟩ := density_bound_finite_set hV (Finset.univ.image fun i : Fin t => Function.update (fun a => X a.succ) i H)
  have h0 : s 0 ≠ 0 := by simpa using homogeneous_aeval_nonzero ht s0 (isHomogeneous_X dual_algebraic_closure_Q 0) (X_ne_zero _)
  obtain ⟨y, y_is_nonzero, box_power, box_scalar_multiple, card_le_two_pow_threshold, complex_expression_le_bound⟩ := σ.valuation_normalized_polynomial_evaluation s hs h0
  rw [← box_scalar_multiple, Nat.cast_add, add_mul]
  refine (σ.outer_measure_monotone_ultraproduct_valuation_measure _ _ fun q hq => or_iff_not_imp_right.2 fun h hu => ?_).trans ((σ.outer_measure_subadditive_ultraproduct_valuation_measure _ _).trans (add_le_add
    (a3 σ y y_is_nonzero box_power (left_ne_zero_of_mul (card_le_two_pow_threshold G e a2 ▸ homogeneous_aeval_nonzero ht s0 a2 a1)))
    (matrix_divisibility_implies_subspace_preservation σ y y_is_nonzero box_power (left_ne_zero_of_mul (card_le_two_pow_threshold G' e' c2 ▸ homogeneous_aeval_nonzero ht s0 c2 c1)))))
  have l : (σ.valuation_subring_from_family q).valuation (aeval s H) ≤ (σ.valuation_subring_from_family q).valuation (σ.mk_element_from_family q) ^ 2 * value_group_of_family (σ.valuation_subring_from_family q) s ^ m := hq
  rw [card_le_two_pow_threshold H m hH, complex_expression_le_bound _ hu, map_mul, map_pow,
    mul_le_mul_iff_left₀ (pow_pos (zero_lt_iff.2 ((map_ne_zero _).2 h0)) _)] at l
  obtain ⟨p, hp, hp'⟩ := (σ.valuation_subring_over_base_ultraproduct_valuation_measure q).over_prime_ideal_existence fun a => ((σ.valuation_subring_from_family q).valuation_le_one_iff _).1 (hu a).le
  have d0 : H ∈ p := (hp' H).2.1.2 (l.trans_lt (pow_lt_one₀ zero_le (σ.mk_element_valuation_properties q).2.1 two_ne_zero))
  have d1 : ∀ i : Fin t, pderiv i.succ H ∈ p := fun i => by_contra fun e => h fun _ =>
    ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ i), (jacobian_det_update_formula i i H H).1.symm ▸ (hp' _).2.2.1 e, by
      rw [map_prod]
      exact (Finset.prod_le_prod_of_subset_of_le_one' (Finset.subset_univ {i}) fun a _ _ => (hp' _).1).trans
        (by simpa using l)⟩
  have d2 : pderiv 0 H ∈ p := (hp.mem_or_mem (x := X 0) (by
    have := hH.sum_X_mul_pderiv
    rw [Fin.sum_univ_succ, ← eq_sub_iff_add_eq] at this
    exact this ▸ sub_mem (nsmul_mem d0 m) (sum_mem fun i _ => p.mul_mem_left _ (d1 i)))).resolve_left
      ((hp' _).2.2.2 (by simp [y_is_nonzero]))
  rintro _ (rfl | ⟨i, rfl⟩)
  exacts [(hp' _).2.1.1 d0, (hp' _).2.1.1 (Fin.cases d2 d1 i)]
theorem height_bound_with_valuation_conditions (hV : v_condition_univ_linear_bound) (t : ℕ) : ∃ C : ℕ, ∀ (β : MvPolynomial (Fin (t + 1)) dual_algebraic_closure_Q) (m : ℕ), β.IsHomogeneous m →
    (∀ i, β.coeff (Finsupp.single i m) ≠ 0) → ∀ (σ : ultrafilter_limit_structure_reduction_valuation_roth) (s : Fin (t + 1) → σ.Q), (∀ a ∈ quotient_set_of_family s, σ.choice_admissibility a) →
    trace_and_rank_formula dual_algebraic_closure_Q (quotient_set_of_family s) = t → s ≠ 0 → ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (a : ι → σ.Q) (g : κ → σ.Q) (e e' r : ℕ), a ≠ 0 →
    (∀ O : ValuationSubring σ.Q, Over dual_algebraic_closure_Q O → value_group_of_family O g * value_group_of_family O a ≤ value_group_of_family O s ^ (e + e') ∧ (value_group_of_family O a ≤ value_group_of_family O s ^ e ∨
      ∃ i δ, aeval (Function.update s i (s i - δ)) β = 0 ∧ value_group_of_family O a * O.valuation δ ^ r ≤ value_group_of_family O s ^ (e + r))) →
    σ.norm_tuple a ≤ (e + C * r) * σ.norm_tuple s + C * r * σ.nested_eliminate.mass {q | value_group_of_family (σ.nested_eliminate.O q) g < value_group_of_family (σ.nested_eliminate.O q) s ^ e'} := by
  refine ⟨2 * (t + 1), fun β m hβ hc σ s hs ht s0 ι κ _ _ a g e e' r ha h => ?_⟩
  obtain ⟨Ω, _, _, c, z, hz, rfl⟩ := cone_realization_from_tuple σ s hs ht s0
  have hO : ∀ i, c.s i ∈ z.O := fun i => (z.O.valuation_le_one_iff _).1 (hz.unit i).le
  have h_beta_3 := homogeneous_aeval_nonzero ht s0 hβ fun e => hc 0 (by rw [e]; rfl)
  have h0 : z.val (c.s 0) ≠ 0 := (z.val_ring_homomorphism_properties (hO 0) (hO 0) 0).2.2.2.1.2 (hz.unit 0)
  have hd : ∀ i n, shift_deriv c.D (List.replicate n i) (aeval c.s β) = aeval c.s ((pderiv i)^[n] β) := fun i n => by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      refine (congrArg (c.D i) ih).trans ?_
      simp [derivation_action_on_aeval, c.dual]
  obtain ⟨B, _, j, u, hb, hf⟩ := c.frames hV hz (fun _ : Unit => aeval c.s β) (fun _ => m) (fun _ => by
    rw [zpow_natCast, div_eq_inv_mul, ← inv_pow, ← E291425.aeval_smul_homogeneous_valuation_ring_hom_properties_8 hβ]
    exact aeval_mem_intermediate_field_reduction_valuation_roth _ (fun i => c.padic_norm_rational_bound ⟨i, 0, (div_eq_inv_mul _ _).symm⟩) β) β.totalDegree
  have pos : ∀ O : ValuationSubring σ.Q, 0 < O.valuation (z.val (c.s 0)) ∧ 0 < value_group_of_family O (z.val ∘ c.s) := fun O =>
    have p := zero_lt_iff.2 ((map_ne_zero O.valuation).2 h0)
    ⟨p, p.trans_le (Finset.le_sup (f := fun i => O.valuation (z.val (c.s i))) (Finset.mem_univ 0))⟩
  have fin : ∀ (O : ValuationSubring σ.Q) b, value_group_of_family O a ≤ (O.valuation (j b) * (value_group_of_family O (z.val ∘ c.s) /
      O.valuation (z.val (c.s 0))) ^ (t + 1)) ^ (2 * r) * value_group_of_family O (z.val ∘ c.s) ^ e →
      O.valuation (z.val (c.s 0) ^ ((t + 1) * (2 * r))) * value_group_of_family O a ≤
        O.valuation (j b) ^ (2 * r) * value_group_of_family O (z.val ∘ c.s) ^ (e + (t + 1) * (2 * r)) := fun O b l => by
    refine (mul_le_mul_right l _).trans_eq ?_
    have := (pos O).1.ne'
    rw [map_pow, mul_pow, ← pow_mul, div_pow, pow_add _ e]
    field_simp
  have plain := fun O hO (l : value_group_of_family O a ≤ value_group_of_family O (z.val ∘ c.s) ^ e) => (hf O hO _ _ rfl fun _ => rfl).1.imp fun b q =>
    And.intro q.1 (fin O b (l.trans (le_mul_of_one_le_left' (one_le_pow₀ q.2.1))))
  have m1 := σ.main_inequality_mass (z.val ∘ c.s) ha hb (2 * r) 0 _ (pow_ne_zero _ h0) ∅
    {q | value_group_of_family (σ.valuation_subring_from_family q) g < value_group_of_family (σ.valuation_subring_from_family q) (z.val ∘ c.s) ^ e'} (fun O h_comap_bound => ?_) (fun q hq => plain _ (σ.valuation_subring_over_base_ultraproduct_valuation_measure q) ?_)
    fun _ h => h.elim
  · rw [Nat.cast_zero, zero_mul, add_zero, mul_zero, add_zero] at m1
    refine m1.trans (add_le_add (le_of_eq ?_) (mul_le_mul_left ?_ _))
    · push_cast; ring
    · exact_mod_cast Nat.mul_le_mul_right r (by omega)
  · obtain l | ⟨i, δ, e1, l⟩ := (h O h_comap_bound).2
    · exact (plain O h_comap_bound l).imp fun _ q => q.2
    obtain ⟨b, q⟩ := (hf O h_comap_bound _ _ rfl fun _ => rfl).2 () fun e => h_beta_3 (by
      rw [← (z.val_aeval_on_A hO β).2, show aeval c.s β = 0 from e]; exact (z.spec_val_eq_phi 0).trans (map_zero _))
    obtain ⟨n, n0, n1, l1⟩ := valuation_derivative_bound_reduction_valuation_roth O h_comap_bound β _ i δ e1 h_beta_3
    have q_times_H1_times_exp_le_H1_pi := q (List.replicate n i) (by simpa using n1)
    rw [hd, (z.val_aeval_on_A hO _).2, (z.val_aeval_on_A hO _).2, List.length_replicate, pow_mul] at q_times_H1_times_exp_le_H1_pi
    refine ⟨b, fin O b ?_⟩
    rw [pow_mul]
    generalize (O.valuation (j b) * (value_group_of_family O (z.val ∘ c.s) / O.valuation (z.val (c.s 0))) ^ (t + 1)) ^ 2 = ρ at q_times_H1_times_exp_le_H1_pi ⊢
    have H1_pi_plus_terms_le_exp_T : value_group_of_family O (z.val ∘ c.s) ≤ O.valuation δ * ρ := le_of_pow_le_pow_left₀ n0.ne' zero_le (le_of_mul_le_mul_left
      ((mul_le_mul_left l1 _).trans ((mul_assoc _ _ _).trans_le ((mul_le_mul_right q_times_H1_times_exp_le_H1_pi _).trans_eq (by
        rw [mul_pow]; ac_rfl)))) (zero_lt_iff.2 ((map_ne_zero _).2 h_beta_3)))
    refine le_of_mul_le_mul_right ((mul_le_mul_right (pow_le_pow_left' H1_pi_plus_terms_le_exp_T r) _).trans ?_) (pow_pos (pos O).2 r)
    rw [mul_pow, ← mul_assoc, mul_assoc (ρ ^ r), ← pow_add, mul_comm (ρ ^ r)]
    exact mul_le_mul_left l _
  · refine le_of_mul_le_mul_left ((mul_le_mul_left (not_lt.1 hq) _).trans ((h _ (σ.valuation_subring_over_base_ultraproduct_valuation_measure q)).1.trans_eq ?_))
      (pow_pos (pos _).2 e')
    rw [pow_add, mul_comm]

end
end reduction_valuation_roth
