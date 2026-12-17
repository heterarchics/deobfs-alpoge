module
public import Proofs.number_field_p_adic

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.V.number_field_p_adic_transfer
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField Module diophantine_approximation_height_bounds bounded_height_framework_2.height_bound_implications.ratio_in_submodule
open bounded_height_framework_2.number_field_data (log_house discr_log_bound_height_bound_monomial_system)

private theorem witt_bound_monotone_in_k {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {ν : Type} {k k' : ℕ} (h : k ≤ k') :
    weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ν => n) K 1 (k : ℝ) ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ν => n) K 1 (k' : ℝ) := fun _ hQ =>
  mem_closed_sublevel_iff.2 fun b hb => (mem_closed_sublevel_iff.1 hQ b hb).trans (Nat.cast_le.2 h)

private theorem witt_vector_index_monotone {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {ι κ : Type} {k k' : ℕ}
    (r : valuation_ring_structure p κ (computable_with_exp_bound K fun _ : ι => n)) (h : k ≤ k') : evaluation_submodule_bounded_height_framework p K n k r ≤ evaluation_submodule_bounded_height_framework p K n k' r :=
  Submodule.map_mono (inf_le_inf_left _ (witt_bound_monotone_in_k h))

private theorem submodule_approximation_condition_number_field_p_adic_transfer_2.mono {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {α β σ : Type}
    {den : MvPolynomial α (WittVector p K)} {num : β → MvPolynomial α (WittVector p K)} {e : σ → α} {u : α}
    {τ : α ⊕ β → ℝ} {γ : ℝ} {a a' κ E k k' : ℕ} (h : submodule_approximation_condition_number_field_p_adic_transfer_2 p K n den num e u τ γ a a' κ E k) (hk : k ≤ k') :
    submodule_approximation_condition_number_field_p_adic_transfer_2 p K n den num e u τ γ a a' κ E k' := by
  obtain ⟨𝒳, h1, h2, h3, H, h_alg_indep_apply, h_extra_44, hH⟩ := h
  refine ⟨𝒳, h1.trans (witt_bound_monotone_in_k hk), h2, fun Q hQ => ?_, H, h_alg_indep_apply, h_extra_44,
    SetLike.le_def.1 (mul_le_mul' (sup_le_sup_left (witt_vector_index_monotone _ hk) _) (witt_bound_monotone_in_k hk)) hH⟩
  obtain ⟨B, hB, hB'⟩ := h3 Q hQ
  exact ⟨B, witt_bound_monotone_in_k hk hB, SetLike.le_def.1 (mul_le_mul' (witt_vector_index_monotone _ hk) (witt_bound_monotone_in_k hk)) hB'⟩

private theorem number_field_data_structure_number_field_p_adic_transfer_2.mono {γ α β F : Type} [Field F] [NumberField F] {den : MvPolynomial (γ ⊕ α) ℤ}
    {num : β → MvPolynomial (γ ⊕ α) ℤ} {k k' : ℕ} {ρ J : ℝ} {c : γ → 𝓞 F} {z : α ⊕ β → 𝓞 F} {τ : α ⊕ β → ℝ}
    {M : ℤ} (h : number_field_data_structure_number_field_p_adic_transfer_2 den num k ρ J c z τ M) (hk : k ≤ k') (left_kernel_of_one_minus_eps : 0 ≤ J) :
    number_field_data_structure_number_field_p_adic_transfer_2 den num k' ρ J c z τ M where
  discr := h.discr
  small := h.small
  size l := ⟨(h.size l).1, (h.size l).2.trans (Nat.cast_le.2 hk)⟩
  positive_det_nonzero_entry := h.positive_det_nonzero_entry
  rel := h.rel
  modulus := ⟨h.modulus.1, h.modulus.2.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hk) left_kernel_of_one_minus_eps)⟩

theorem main_result_120 : five_hypotheses_chain_to_conclusion := by
  intro f_is_additive main_nonvanishing_estimate bound seq_elem γ α β σ _ _ _ _ den num e u n k d κ hn hk r hr
  classical
  obtain ⟨good_data_structure_homogeneous_approximation_4, h_det_nonzero, -⟩ := bound γ α den
  choose matrix_commutator_condition log_abs_ideal_bound _ using fun l => bound γ α (num l)
  obtain ⟨t, ht⟩ := main_nonvanishing_estimate n (good_data_structure_homogeneous_approximation_4 + ∑ l, matrix_commutator_condition l) hn
  set a : ℕ := k * (d * k * t + 1) with ha
  obtain ⟨E, k', hk'⟩ := ht k κ a
  obtain ⟨ρ, hρ, log_bound⟩ := seq_elem γ α β σ den num e u n (max k k') d a a κ E hn r hr
  refine ⟨ρ, hρ, fun F _ _ hd J γ' c z τ M hP hγ hnorm weighted_monomial_function => ?_⟩
  have left_kernel_of_one_minus_eps : 0 < J := pos_of_mul_pos_right (lt_of_lt_of_le one_pos ((f_is_additive F).1.trans hP.discr)) hρ.le
  have hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ (k : ℝ) := fun l => by
    refine ⟨?_, (hP.size l).2⟩
    have h0 : 0 ≤ τ l * J := ((f_is_additive F).2 (z l) (z l)).2.2.2.1.trans (hP.size l).1
    by_contra hneg
    nlinarith [not_le.1 hneg]
  have transition_matrix_existence : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  refine log_bound F hd J ((a : ℝ) * γ' + (k : ℝ) * (t : ℝ)) c z τ M (hP.mono (le_max_left _ _) left_kernel_of_one_minus_eps.le)
    (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hγ) (by positivity)) ?_ ?_
  · have key : ((d : ℝ) * ((a : ℝ) * γ' + (k : ℝ) * (t : ℝ)) + 1) * J =
        (a : ℝ) * (((d : ℝ) * γ' + 1 / (k : ℝ)) * J) := by
      rw [ha]
      push_cast
      field_simp
      ring
    rw [key]
    exact mul_le_mul_of_nonneg_left hnorm (Nat.cast_nonneg _)
  · intro p _ hp h_mem_filter_snd s hden
    have hsum : ∀ l, matrix_commutator_condition l ≤ good_data_structure_homogeneous_approximation_4 + ∑ l, matrix_commutator_condition l := fun l =>
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)).trans (Nat.le_add_left _ _)
    exact (hk' p (probabilistic_independence_bounds.alg_closure p) α β σ (specialize (s ∘ c) den) (fun l => specialize (s ∘ c) (num l)) e u τ γ'
      (k : ℝ) ((h_det_nonzero _ _).trans (Nat.le_add_right _ _)) (fun l => (log_abs_ideal_bound l _ _).trans (hsum l)) hden hτ
      (weighted_monomial_function p (lt_of_le_of_lt (le_max_left _ _) hp) h_mem_filter_snd s)).mono (le_max_right _ _)

end bounded_height_framework_2.V.number_field_p_adic_transfer
