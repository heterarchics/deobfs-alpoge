module
public import Proofs.derivation_valuation_extension_2

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.main_implication_framework

theorem sum_derivations_apply_pointwise_growth_derivations_and_transcendence {M ι : Type} [Field M] [CharZero M] (s : Finset ι) (f : ι → Derivation ℚ M M) (x : M) :
    (∑ b ∈ s, f b) x = ∑ b ∈ s, f b x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih => rw [Finset.sum_insert hb, Finset.sum_insert hb, Derivation.add_apply, ih]

theorem wronskian_update_column_derivation_valuation_extension {M : Type} [Field M] [CharZero M] {t : ℕ} (D : Fin t → Derivation ℚ M M) (τ : Fin t → M)
    (a : Fin t) (g : M) :
    wronskian_determinant_diophantine_approximation_framework_2_2 D (Function.update τ a g) =
      ((Matrix.of fun b i => D b (τ i) / τ i).updateCol a fun b => D b g / g).det := by
  unfold wronskian_determinant_diophantine_approximation_framework_2_2
  congr 1
  ext b i
  by_cases h : i = a
  · subst h; simp
  · simp [h]

theorem wronskian_ratio_adjugate {M : Type} [Field M] [CharZero M] {t : ℕ} (D : Fin t → Derivation ℚ M M) (τ : Fin t → M)
    (a : Fin t) (g : M) :
    (∑ b, ((Matrix.of fun b i => D b (τ i) / τ i).adjugate a b / wronskian_determinant_diophantine_approximation_framework_2_2 D τ) • D b) g / g =
      wronskian_determinant_diophantine_approximation_framework_2_2 D (Function.update τ a g) / wronskian_determinant_diophantine_approximation_framework_2_2 D τ := by
  rw [wronskian_update_column_derivation_valuation_extension, ← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec, sum_derivations_apply_pointwise_growth_derivations_and_transcendence]
  simp only [Derivation.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
  rw [Finset.sum_div, Finset.sum_div]
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

theorem main_result_73 : valuation_derivatives_existence_derivation_valuation_extension := by
  classical
  intro M _ _ O t D Ξ τ₀ h_tau0_nonneg hJ₀
  let S := (Fintype.piFinset fun _ : Fin t => Ξ).filter fun τ => wronskian_determinant_diophantine_approximation_framework_2_2 D τ ≠ 0
  have h_regulator_bound : τ₀ ∈ S := by simp [S, Fintype.mem_piFinset, h_tau0_nonneg, hJ₀]
  obtain ⟨τ₁, hτ₁, h_is_local_max⟩ := S.exists_max_image (fun τ => O.valuation (wronskian_determinant_diophantine_approximation_framework_2_2 D τ)) ⟨τ₀, h_regulator_bound⟩
  let S' := S.filter fun τ => O.valuation (wronskian_determinant_diophantine_approximation_framework_2_2 D τ) = O.valuation (wronskian_determinant_diophantine_approximation_framework_2_2 D τ₁)
  have hS₁ : τ₁ ∈ S' := by simp [S', hτ₁]
  obtain ⟨τ, hτ, hmax⟩ := S'.exists_max_image
    (fun τ => (Finset.univ.filter fun a => O.valuation (τ a) = 1).card) ⟨τ₁, hS₁⟩
  have h_tau_in_s : τ ∈ S := (Finset.mem_filter.1 hτ).1
  have h_val_eq_shift : O.valuation (wronskian_determinant_diophantine_approximation_framework_2_2 D τ) = O.valuation (wronskian_determinant_diophantine_approximation_framework_2_2 D τ₁) := (Finset.mem_filter.1 hτ).2
  have h_val_bound_14 : ∀ a, τ a ∈ Ξ := Fintype.mem_piFinset.1 (Finset.mem_filter.1 h_tau_in_s).1
  have h_entropy_bound_7 : wronskian_determinant_diophantine_approximation_framework_2_2 D τ ≠ 0 := (Finset.mem_filter.1 h_tau_in_s).2
  have hpos : 0 < O.valuation (wronskian_determinant_diophantine_approximation_framework_2_2 D τ) := by
    rw [zero_lt_iff]; exact (Valuation.ne_zero_iff _).2 h_entropy_bound_7
  refine ⟨τ, fun a => ∑ b, ((Matrix.of fun b i => D b (τ i) / τ i).adjugate a b / wronskian_determinant_diophantine_approximation_framework_2_2 D τ) • D b, h_val_bound_14, h_entropy_bound_7,
    fun a g => wronskian_ratio_adjugate D τ a g, fun a g hg => ?_⟩
  dsimp only [valuation_condition_on_derivation]
  rw [wronskian_ratio_adjugate]
  have hu : ∀ i, Function.update τ a g i ∈ Ξ := by
    intro i
    by_cases h : i = a
    · subst h; simpa using hg
    · simpa [Function.update_of_ne h] using h_val_bound_14 i
  rw [Valuation.map_div]
  by_cases h0 : wronskian_determinant_diophantine_approximation_framework_2_2 D (Function.update τ a g) = 0
  · rw [h0, Valuation.map_zero, zero_div]
    exact ⟨zero_le, fun _ _ => zero_lt_one⟩
  have h_subset_7 : Function.update τ a g ∈ S := by simp [S, Fintype.mem_piFinset, hu, h0]
  have hle : O.valuation (wronskian_determinant_diophantine_approximation_framework_2_2 D (Function.update τ a g)) ≤ O.valuation (wronskian_determinant_diophantine_approximation_framework_2_2 D τ) :=
    h_val_eq_shift ▸ h_is_local_max _ h_subset_7
  refine ⟨(div_le_one₀ hpos).2 hle, fun hna hgu => (div_lt_one₀ hpos).2 ?_⟩
  refine lt_of_le_of_ne hle fun heq => ?_
  have h_update_in_s : Function.update τ a g ∈ S' := by simp [S', h_subset_7, heq, h_val_eq_shift]
  have hcard := hmax _ h_update_in_s
  refine absurd hcard (not_le.2 (Finset.card_lt_card ?_))
  refine Finset.ssubset_iff_of_subset ?_ |>.2 ⟨a, by simp [hgu], by simp [hna]⟩
  intro i hi
  have hi' : O.valuation (τ i) = 1 := (Finset.mem_filter.1 hi).2
  have hia : i ≠ a := fun h => hna (h ▸ hi')
  simp [Function.update_of_ne hia, hi']

end bounded_height_framework.V.main_implication_framework
