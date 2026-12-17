import Proofs.germ_height_bound

noncomputable section
namespace bounded_height_framework_2.V.height_bound_roth_theorem
open bounded_height_framework_2.distance_completeness bounded_height_framework_2.height_bound_implications.algebraic_height_bounds_3

namespace germ_implication_b

private lemma monotone_in_Y_bound {X b b' : ℕ} {σ : Type} {P : MvPolynomial σ ℤ} (hX : 1 ≤ X) (h : b ≤ b')
    (hP : choice_admissibility X b P) : choice_admissibility X b' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right hX h)⟩

private lemma germ_monotone {F : Type} [Field F] {𝒢 : Germ F} {a X L L' k k' : ℕ}
    (h : 𝒢.valuation_compatibility_state_machine_expansion a X L k) (hL : L ≤ L') (hle : L' + threshold_power a k' ≤ L + threshold_power a k) :
    𝒢.valuation_compatibility_state_machine_expansion a X L' k' := by
  obtain ⟨hs, h_a_le_l, hX, hH⟩ := h
  refine ⟨hs, h_a_le_l.trans hL, hX, fun H h_alg_indep_apply eval_homogeneous_scaling_integral_nullstellensatz => hH H h_alg_indep_apply (monotone_in_Y_bound (by omega) ?_ eval_homogeneous_scaling_integral_nullstellensatz)⟩
  exact Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) hle)

private lemma f_a_four_equals_f_a_two_sq (a : ℕ) : threshold_power a 4 = threshold_power a 2 * threshold_power a 2 := by
  unfold threshold_power; ring

private lemma f_a_two_lower_bound (a : ℕ) : a + 2 ≤ threshold_power a 2 := by
  unfold threshold_power
  calc a + 2 ≤ 1000 * (a + 1) := by omega
    _ ≤ (1000 * (a + 1)) ^ 2 := Nat.le_self_pow (by norm_num) _

private lemma derivation_order_increment {F : Type} [Field F] [CharZero F] {𝒢 : Germ F} (hR : germ_closure_properties_height_bound_roth_theorem_2)
    {a X L : ℕ} (hX : 2 ≤ X) (hr : 𝒢.valuation_compatibility_state_machine_expansion a X L 4) {ι : Type} (v : ι → Derivation ℚ 𝒢.K 𝒢.K)
    (ratio_le_sum_cross : ∀ l i, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X (L + 2 * threshold_power a 2) (v l (𝒢.T i))) {h : 𝒢.K} (hh : 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X L h)
    (Λ : List ι) (hΛ : Λ.length < a) :
    𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X (L + (Λ.length + 2) * threshold_power a 2) (iterated_derivation v Λ h) := by
  induction Λ with
  | nil =>
    exact (hR F 𝒢 a X L).1 _ _ _ (by omega) le_rfl (by simp) hh
  | cons l Λ ih =>
    simp only [List.length_cons] at hΛ ⊢
    have hc := f_a_two_lower_bound a
    set c := threshold_power a 2 with h_c_def_4
    have hk : Λ.length + 3 ≤ c := by omega
    have h_val_compat_3 : 𝒢.valuation_compatibility_state_machine_expansion a X (L + (Λ.length + 2) * c) 2 := by
      refine germ_monotone hr (by omega) ?_
      rw [f_a_four_equals_f_a_two_sq, ← h_c_def_4]
      have : (Λ.length + 3) * c ≤ c * c := Nat.mul_le_mul_right c hk
      nlinarith
    have v_eval_ratio_eq : ∀ i, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X (L + (Λ.length + 2) * c) (v l (𝒢.T i)) := fun i =>
      (hR F 𝒢 a X (L + 2 * c)).1 _ _ _ (by omega) le_rfl
        (by nlinarith) (ratio_le_sum_cross l i)
    have := (hR F 𝒢 a X (L + (Λ.length + 2) * c)).2.2.2.2.2.1 _ (v l) h_val_compat_3
      (ih (by omega)) v_eval_ratio_eq
    have heq : L + (Λ.length + 2) * c + c = L + (Λ.length + 1 + 2) * c := by ring
    rw [heq] at this
    exact this

private lemma single_derivation_order_increment {F : Type} [Field F] [CharZero F] {𝒢 : Germ F} (hR : germ_closure_properties_height_bound_roth_theorem_2)
    (h_jacobian_comp : wit_jacobian_composition) {a X L s : ℕ} (hX : 2 ≤ X) (hr : 𝒢.valuation_compatibility_state_machine_expansion a X L 4) {t : Fin s → 𝒢.K}
    (ht : ∀ j, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X L (t j)) (I : Fin 𝒢.s → Fin s) (l i : Fin 𝒢.s) :
    𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X (L + 2 * threshold_power a 2) (derivation_from_matrix_inverse 𝒢.D (t ∘ I) l (𝒢.T i)) := by
  have hc := f_a_two_lower_bound a
  have norm_inv_two_real_le_one : 𝒢.valuation_compatibility_state_machine_expansion a X L 2 := germ_monotone hr le_rfl (by
    rw [f_a_four_equals_f_a_two_sq]; nlinarith)
  have discriminant_eq : 𝒢.valuation_compatibility_state_machine_expansion a X (L + threshold_power a 2) 2 := germ_monotone hr (by omega) (by
    rw [f_a_four_equals_f_a_two_sq]; nlinarith)
  have hD := ((hR F 𝒢 a X L).2.1 hX).1.2
  set M : Matrix (Fin 𝒢.s) (Fin 𝒢.s) 𝒢.K := Matrix.of fun b k => 𝒢.D b ((t ∘ I) k) with hM
  have h_p_divides : ∀ b k, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X (L + threshold_power a 2) (M b k) := fun b k =>
    (hR F 𝒢 a X L).2.2.2.2.2.1 _ (𝒢.D b) norm_inv_two_real_le_one (ht (I k)) fun i => hD b i
  have hinv := ((h_jacobian_comp F 𝒢 a X (L + threshold_power a 2) discriminant_eq).2.1 (Fin 𝒢.s) M
    (by rw [Fintype.card_fin]; exact hr.1) h_p_divides).2.1 l i
  have complex_sign_to_zmod2 : derivation_from_matrix_inverse 𝒢.D (t ∘ I) l (𝒢.T i) = M⁻¹ l i := by
    rw [derivation_from_matrix_inverse, ← Derivation.coeFn_coe, Derivation.coe_sum_linearMap, LinearMap.sum_apply]
    simp only [Derivation.coeFn_coe, Derivation.smul_apply, smul_eq_mul, 𝒢.dual, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hM]
  rw [complex_sign_to_zmod2, show L + 2 * threshold_power a 2 = L + threshold_power a 2 + threshold_power a 2 by ring]
  exact hinv

private lemma count_scaled (a : ℕ) : a + a * (a + 1) ^ (2 * a) ≤ (a + 1) ^ (2 * a + 1) := by
  have h : a ≤ (a + 1) ^ (2 * a) := by
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp
    · exact (Nat.le_succ a).trans (Nat.le_self_pow (by omega) _)
  rw [pow_succ]
  nlinarith

end germ_implication_b

open germ_implication_b in
theorem main_theorem_germ : germ_implication_b := by
  intro hR h_jacobian_comp F _ _ 𝒢 a X L s t h hr hs ht hh
  classical
  have hX : 2 ≤ X := hr.2.2.1
  have hna : 𝒢.s ≤ a := hr.1
  let g : (Σ k : Fin 𝒢.s, (Fin 𝒢.s → Fin s) × (Fin k → Fin 𝒢.s)) → 𝒢.K :=
    fun p => iterated_derivation (derivation_from_matrix_inverse 𝒢.D (t ∘ p.2.1)) (List.ofFn p.2.2) h
  have hsub : germ_auxiliary_set 𝒢.D t h ⊆
      ↑(Finset.univ.image t ∪ Finset.univ.image g) := by
    rintro u (⟨j, rfl⟩ | ⟨I, Λ, hΛ, rfl⟩)
    · simp
    · refine Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_image.2
        ⟨⟨⟨Λ.length, hΛ⟩, I, Λ.get⟩, Finset.mem_univ _, ?_⟩))
      simp only [g, List.ofFn_get]
  refine ⟨(Finset.finite_toSet _).subset hsub, ?_, ?_⟩
  · refine (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans ?_
    rw [Set.ncard_coe_finset]
    refine (Finset.card_union_le _ _).trans ?_
    refine (add_le_add Finset.card_image_le Finset.card_image_le).trans ?_
    rw [Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_sigma]
    refine le_trans (add_le_add hs (Finset.sum_le_card_nsmul _ _ ((a + 1) ^ (2 * a)) ?_))
      ?_
    · intro k _
      simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
      rw [two_mul, pow_add]
      exact Nat.mul_le_mul
        ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) hna))
        ((Nat.pow_le_pow_left (by omega) _).trans
          (Nat.pow_le_pow_right (by omega) (by have := k.isLt; omega)))
    · rw [Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      exact (add_le_add le_rfl (Nat.mul_le_mul_right _ hna)).trans (count_scaled a)
  · have hc := f_a_two_lower_bound a
    rintro u (⟨j, rfl⟩ | ⟨I, Λ, hΛ, rfl⟩)
    · exact (hR F 𝒢 a X L).1 _ _ _ (by omega) le_rfl (by omega) (ht j)
    · have := derivation_order_increment hR hX hr _ (single_derivation_order_increment hR h_jacobian_comp hX hr ht I) hh Λ (by omega)
      refine (hR F 𝒢 a X _).1 _ _ _ (by omega) le_rfl ?_ this
      rw [f_a_four_equals_f_a_two_sq]
      have : (Λ.length + 2) * threshold_power a 2 ≤ threshold_power a 2 * threshold_power a 2 :=
        Nat.mul_le_mul_right _ (by omega)
      omega

end bounded_height_framework_2.V.height_bound_roth_theorem
