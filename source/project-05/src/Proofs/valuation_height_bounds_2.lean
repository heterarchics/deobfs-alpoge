import Proofs.system_transfer_height

noncomputable section
namespace bounded_height_framework.derivation_interpolation_data.valuation_height_bounds_2
open V.height_bound_system Finset

variable {S : System} {Λ : Set (S.σ ⊕ S.ν)} {F : Type} [Field F] {abv : AbsoluteValue F ℝ}
  {x : S.σ ⊕ S.ν → F} {b : S.B → S.σ ⊕ S.ν}

private theorem valuation_of_b_image_eq_valuation_of_x (hb : ∀ s, S.β (b (S.β (.inl s))) = S.β (.inl s)) (s : S.σ) :
    action_2 S Λ abv x b (b (S.β (.inl s))) = abv (x (b (S.β (.inl s)))) := by
  unfold action_2
  split_ifs
  · rfl
  · rw [hb s]

private theorem valuation_upper_bound_valuation_height_bounds_10 (hmax : ∀ s l, S.β l = S.β (.inl s) → abv (x l) ≤ abv (x (b (S.β (.inl s)))))
    {t : S.σ} {l : S.σ ⊕ S.ν} (hl : S.β l = S.β (.inl t)) : abv (x l) ≤ action_2 S Λ abv x b l := by
  unfold action_2
  split_ifs
  · exact le_rfl
  · rw [hl]
    exact hmax t l hl

private theorem sqrt_coeff_positive (hΛ : ∀ l ∈ Λ, x l ≠ 0) (hxb : ∀ s, x (b (S.β (.inl s))) ≠ 0)
    {t : S.σ} {l : S.σ ⊕ S.ν} (hl : S.β l = S.β (.inl t)) : 0 < action_2 S Λ abv x b l := by
  unfold action_2
  split_ifs with h
  · exact abv.pos (hΛ l h)
  · rw [hl]
    exact abv.pos (hxb t)

private theorem valuation_product_update_swap (J : S.σ → S.σ ⊕ S.ν) (t : S.σ) (c : S.σ ⊕ S.ν) :
    (∏ r, action_2 S Λ abv x b (J r)) * action_2 S Λ abv x b c =
      (∏ r, action_2 S Λ abv x b (Function.update J t c r)) * action_2 S Λ abv x b (J t) := by
  rw [← Finset.mul_prod_erase univ (fun r => action_2 S Λ abv x b (J r)) (mem_univ t),
    ← Finset.mul_prod_erase univ (fun r => action_2 S Λ abv x b (Function.update J t c r)) (mem_univ t)]
  have h_prod_bound_2 : ∏ r ∈ univ.erase t, action_2 S Λ abv x b (Function.update J t c r) =
      ∏ r ∈ univ.erase t, action_2 S Λ abv x b (J r) :=
    Finset.prod_congr rfl fun r hr => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hr)]
  simp only [Function.update_self, h_prod_bound_2]
  ring

theorem triangle_bound_implies_determinant_bound_valuation_height_bounds_10_2 : triangle_bound_implies_determinant_bound_valuation_height_bounds_10_3 := by
  intro hex S Λ F _ x v h hΛ lead abv κ h_kappa_ge_one hκ b hb hmax hxb
  classical
  set W : (S.σ → S.σ ⊕ S.ν) → ℝ := fun J => ∏ t, action_2 S Λ abv x b (J t) with hW
  set Q : (S.σ → S.σ ⊕ S.ν) → ℝ := fun J => abv (determinant_evaluation_bound.cross_product_symmetry S v J) / W J with hQ
  have w_pos_4 : ∀ J : S.σ → S.σ ⊕ S.ν, (∀ t, S.β (J t) = S.β (.inl t)) → 0 < W J :=
    fun J left_kernel_of_one_minus_eps => Finset.prod_pos fun t _ => sqrt_coeff_positive hΛ hxb (left_kernel_of_one_minus_eps t)
  set good : Finset (S.σ → S.σ ⊕ S.ν) := univ.filter fun I => (∀ t, S.β (I t) = S.β (.inl t)) ∧
    ∀ s, lead (S.β (.inl s)) = s → I s = b (S.β (.inl s)) with cone_satisfaction
  have kernel_nonzero : good.Nonempty := by
    refine ⟨fun t => if lead (S.β (.inl t)) = t then b (S.β (.inl t)) else .inl t, ?_⟩
    simp only [cone_satisfaction, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun t => ?_, fun s hs => by simp [hs]⟩
    split_ifs
    · exact hb t
    · rfl
  obtain ⟨I, h_i_max, h_max_valuation⟩ := Finset.exists_max_image good Q kernel_nonzero
  have h_copy := h_i_max
  simp only [cone_satisfaction, Finset.mem_filter, Finset.mem_univ, true_and] at h_copy
  refine ⟨I, h_copy.1, h_copy.2, ?_⟩
  set option_condition : (S.σ → S.σ ⊕ S.ν) → Finset S.σ := fun J =>
    univ.filter fun r => lead (S.β (.inl r)) = r ∧ J r ≠ b (S.β (.inl r)) with ht_result
  have h_log_height_nonneg_2 : 0 ≤ Q I := div_nonneg (abv.nonneg _) (w_pos_4 I h_copy.1).le
  have period_domain_main_conjecture : ∀ J, (∀ t, S.β (J t) = S.β (.inl t)) → option_condition J = ∅ → Q J ≤ Q I := by
    intro J left_kernel_of_one_minus_eps h_det_product_inverse
    apply h_max_valuation
    simp only [cone_satisfaction, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨left_kernel_of_one_minus_eps, fun s hs => ?_⟩
    by_contra kernel_nonzero
    have hmem : s ∈ option_condition J := by simp [ht_result, hs, kernel_nonzero]
    rw [h_det_product_inverse] at hmem
    simp at hmem
  have step : ∀ n : ℕ, ∀ J, (∀ t, S.β (J t) = S.β (.inl t)) → (option_condition J).card ≤ n → Q J ≤ κ ^ n * Q I := by
    intro n
    induction n with
    | zero =>
      intro J left_kernel_of_one_minus_eps hc
      simpa using period_domain_main_conjecture J left_kernel_of_one_minus_eps (Finset.card_eq_zero.mp (Nat.le_zero.mp hc))
    | succ n ih =>
      intro J left_kernel_of_one_minus_eps hc
      by_cases h_det_product_inverse : option_condition J = ∅
      · calc Q J ≤ Q I := period_domain_main_conjecture J left_kernel_of_one_minus_eps h_det_product_inverse
          _ ≤ κ ^ (n + 1) * Q I := le_mul_of_one_le_left h_log_height_nonneg_2 (one_le_pow₀ h_kappa_ge_one)
      obtain ⟨s, hs⟩ := Finset.nonempty_iff_ne_empty.mpr h_det_product_inverse
      have hs' : lead (S.β (.inl s)) = s ∧ J s ≠ b (S.β (.inl s)) := by simpa [ht_result] using hs
      obtain ⟨t, ht, hle⟩ := hex S F x v h abv κ hκ J left_kernel_of_one_minus_eps s (b (S.β (.inl s))) (hb s)
      set U : S.σ → S.σ ⊕ S.ν := Function.update J t (b (S.β (.inl s))) with hU
      set J' : S.σ → S.σ ⊕ S.ν := U ∘ Equiv.swap s t with hJ'
      have extension_defect : ∀ r, S.β (U r) = S.β (.inl r) := by
        intro r
        by_cases monic_root_height_bound : r = t
        · rw [monic_root_height_bound, hU, Function.update_self, hb s, ht]
        · rw [hU, Function.update_of_ne monic_root_height_bound, left_kernel_of_one_minus_eps r]
      have j_prime_ge_one : ∀ r, S.β (J' r) = S.β (.inl r) := by
        intro r
        simp only [hJ', Function.comp_apply]
        by_cases hrs : r = s
        · rw [hrs, Equiv.swap_apply_left, hU, Function.update_self, hb s]
        by_cases monic_root_height_bound : r = t
        · have hst : s ≠ t := fun hh => hrs (monic_root_height_bound.trans hh.symm)
          rw [monic_root_height_bound, Equiv.swap_apply_right, hU, Function.update_of_ne hst, left_kernel_of_one_minus_eps s, ← ht]
        · rw [Equiv.swap_apply_of_ne_of_ne hrs monic_root_height_bound, hU, Function.update_of_ne monic_root_height_bound, left_kernel_of_one_minus_eps r]
      have hsub : option_condition J' ⊆ (option_condition J).erase s := by
        intro r hr
        have hr' : lead (S.β (.inl r)) = r ∧ J' r ≠ b (S.β (.inl r)) := by simpa [ht_result] using hr
        have hrs : r ≠ s := by
          intro hh
          apply hr'.2
          rw [hh, hJ', Function.comp_apply, Equiv.swap_apply_left, hU, Function.update_self]
        have monic_root_height_bound : r ≠ t := by
          intro hh
          apply hrs
          rw [← hr'.1, hh, ht, hs'.1]
        have j_prime_eq_j : J' r = J r := by
          rw [hJ', Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hrs monic_root_height_bound, hU, Function.update_of_ne monic_root_height_bound]
        rw [Finset.mem_erase]
        refine ⟨hrs, ?_⟩
        simp only [ht_result, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hr'.1, j_prime_eq_j ▸ hr'.2⟩
      have hc' : (option_condition J').card ≤ n := by
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hs] at h1
        omega
      have right_kernel_of_one_minus_eps : Q J' = Q U := by
        simp only [hQ, hW, hJ', determinant_evaluation_bound.abs_val_invariant_under_perm S]
        congr 1
        exact Equiv.prod_comp (Equiv.swap s t) fun r => action_2 S Λ abv x b (U r)
      have hwb : 0 < action_2 S Λ abv x b (b (S.β (.inl s))) := by
        rw [valuation_of_b_image_eq_valuation_of_x hb s]
        exact abv.pos (hxb s)
      have hWU := w_pos_4 U extension_defect
      have h_weighted_bound_3 := w_pos_4 J left_kernel_of_one_minus_eps
      have qj_le_kappa_qu : Q J ≤ κ * Q U := by
        have H_product_rule := valuation_product_update_swap (Λ := Λ) (abv := abv) (x := x) (b := b) J t (b (S.β (.inl s)))
        have hJt := valuation_upper_bound_valuation_height_bounds_10 (Λ := Λ) hmax (left_kernel_of_one_minus_eps t)
        rw [valuation_of_b_image_eq_valuation_of_x hb s] at H_product_rule hwb
        rw [hQ]
        simp only
        rw [div_le_iff₀ h_weighted_bound_3]
        apply le_of_mul_le_mul_right _ hwb
        calc abv (determinant_evaluation_bound.cross_product_symmetry S v J) * abv (x (b (S.β (.inl s))))
            = abv (x (b (S.β (.inl s)))) * abv (determinant_evaluation_bound.cross_product_symmetry S v J) := by ring
          _ ≤ κ * abv (x (J t)) * abv (determinant_evaluation_bound.cross_product_symmetry S v U) := hle
          _ ≤ κ * action_2 S Λ abv x b (J t) * abv (determinant_evaluation_bound.cross_product_symmetry S v U) := by
            gcongr
          _ = κ * (abv (determinant_evaluation_bound.cross_product_symmetry S v U) / W U) * (W U * action_2 S Λ abv x b (J t)) := by
            field_simp
          _ = κ * (abv (determinant_evaluation_bound.cross_product_symmetry S v U) / W U) * W J * abv (x (b (S.β (.inl s)))) := by
            have h_dual_compatibility : W J * abv (x (b (S.β (.inl s)))) = W U * action_2 S Λ abv x b (J t) := H_product_rule
            rw [mul_assoc _ (W J), h_dual_compatibility]
      calc Q J ≤ κ * Q U := qj_le_kappa_qu
        _ = κ * Q J' := by rw [right_kernel_of_one_minus_eps]
        _ ≤ κ * (κ ^ n * Q I) := mul_le_mul_of_nonneg_left (ih J' j_prime_ge_one hc') (by linarith)
        _ = κ ^ (n + 1) * Q I := by ring
  intro J left_kernel_of_one_minus_eps
  have qj_le_mu := step _ J left_kernel_of_one_minus_eps (Finset.card_le_univ _)
  have h_weighted_bound_3 := w_pos_4 J left_kernel_of_one_minus_eps
  have h_weight_bounded_2 := w_pos_4 I h_copy.1
  change abv (determinant_evaluation_bound.cross_product_symmetry S v J) * W I ≤
    κ ^ Fintype.card S.σ * abv (determinant_evaluation_bound.cross_product_symmetry S v I) * W J
  simp only [hQ] at qj_le_mu
  rw [div_le_iff₀ h_weighted_bound_3] at qj_le_mu
  calc abv (determinant_evaluation_bound.cross_product_symmetry S v J) * W I
      ≤ κ ^ Fintype.card S.σ * (abv (determinant_evaluation_bound.cross_product_symmetry S v I) / W I) * W J * W I :=
        mul_le_mul_of_nonneg_right qj_le_mu h_weight_bounded_2.le
    _ = κ ^ Fintype.card S.σ * abv (determinant_evaluation_bound.cross_product_symmetry S v I) * W J := by
      field_simp

end bounded_height_framework.derivation_interpolation_data.valuation_height_bounds_2
