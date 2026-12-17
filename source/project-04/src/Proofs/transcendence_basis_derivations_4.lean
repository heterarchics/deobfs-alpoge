module
public import Proofs.height_bound_conjecture
public import Proofs.wronskian_transcendence_independence

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding.height_bound_implication_chain
open diophantine_approximation_height_bounds MvPolynomial Module

private theorem transcendence_basis_from_condition_height_bound_implication_chain {g : ℕ} {P : Pair}
    {T : Fin P.n → Fin (P.M + 1)} (h : pair_good_condition g P T) : IsTranscendenceBasis ℚ (P.x ∘ T) := by
  obtain ⟨-, hind, halg, -⟩ := h
  set s := Set.range (P.x ∘ T)
  have hx : ∀ b, IsAlgebraic (IntermediateField.adjoin ℚ s) (P.x b) := fun b => by
    rw [IntermediateField.isAlgebraic_adjoin_iff]
    by_contra hb
    obtain ⟨H, hH, -, h_remaining_16⟩ := halg b
    have hi := ((hind.option_iff_transcendental (P.x b)).2 hb).restrictScalars
      (R := ℤ) (algebraMap ℤ ℚ).injective_int
    exact hH (hi.eq_zero_of_aeval_eq_zero H h_remaining_16)
  refine hind.isTranscendenceBasis_iff_isAlgebraic.2 ?_
  rw [← IntermediateField.isAlgebraic_adjoin_iff_top]
  set E := IntermediateField.adjoin ℚ s
  have htop : ∀ a : P.K, a ∈ IntermediateField.adjoin E (Set.range P.x) := by
    intro a
    have h : IntermediateField.adjoin ℚ (Set.range P.x) ≤
        (IntermediateField.adjoin E (Set.range P.x)).restrictScalars ℚ :=
      IntermediateField.adjoin_le_iff.2 (by
        rintro _ ⟨b, rfl⟩
        rw [SetLike.mem_coe, IntermediateField.mem_restrictScalars]
        exact IntermediateField.subset_adjoin E _ ⟨b, rfl⟩)
    rw [← IntermediateField.mem_restrictScalars ℚ]
    exact h (by rw [P.adjoin_eq_top_3]; exact IntermediateField.mem_top)
  have hE : Algebra.IsAlgebraic E (IntermediateField.adjoin E (Set.range P.x)) :=
    (IntermediateField.isAlgebraic_adjoin_iff_isAlgebraic E P.K).2 fun _ ⟨b, hb⟩ => hb ▸ hx b
  exact ⟨fun a => IntermediateField.isAlgebraic_iff.1 (hE.isAlgebraic ⟨a, htop a⟩)⟩

private theorem dual_basis_for_derivations (h_matrix_identity_2 : dual_derivations_exist_diophantine_approximation_framework_2) (group_morphism_eq_of_hom_eq : derivation_logarithmic_matrix.derivation_uniqueness_from_basis_derivation_logarithmic_matrix_3) {K : Type}
    [Field K] [CharZero K] {n : ℕ} {t : Fin n → K} (ht : IsTranscendenceBasis ℚ t) :
    ∃ b : Basis (Fin n) K (Derivation ℚ K K), ∀ i j, b j (t i) = if i = j then 1 else 0 := by
  have ht' := (derivation_logarithmic_matrix.wronskian_transcendence_independence.transcendence_basis_bot_iff t).2 ht
  obtain ⟨D, -, hD⟩ := h_matrix_identity_2 K ⊥ n t ht'
  have hli : LinearIndependent K D := by
    rw [Fintype.linearIndependent_iff]
    intro w hw i
    simpa [derivation_logarithmic_matrix.wronskian_transcendence_independence.sum_derivation_apply, hD] using congrArg (fun d => d (t i)) hw
  refine ⟨Basis.mk hli fun d _ => ?_, fun i j => by simp [hD, eq_comm]⟩
  have hd : d - ∑ l, d (t l) • D l = 0 := by
    refine group_morphism_eq_of_hom_eq K ⊥ K (Fin n) t ht' _ (fun x hx => ?_) fun i => ?_
    · obtain ⟨r, rfl⟩ := IntermediateField.mem_bot.1 hx
      exact Derivation.map_algebraMap _ r
    · simp [hD]
  rw [sub_eq_zero.1 hd]
  exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)

private theorem jacobian_determinant_relation_algebraic_independence_derivations_2 (P : Pair) (b : Basis (Fin P.n) P.K (Derivation ℚ P.K P.K))
    (u : Fin P.n → P.K) :
    P.determinant_ratio u = { P with shift_deriv := b }.determinant_ratio u * (b.toMatrix P.shift_deriv).det := by
  rw [Pair.determinant_ratio, Pair.determinant_ratio, ← Matrix.det_mul]
  congr 1
  ext i j
  simp only [Matrix.of_apply, Matrix.mul_apply]
  conv_lhs => rw [← b.sum_toMatrix_smul_self P.shift_deriv j]
  rw [derivation_logarithmic_matrix.wronskian_transcendence_independence.sum_derivation_apply, Finset.sum_div]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

theorem property_implies_parametrized_height_bound_height_bound_implication_chain_3 : property_implies_bound := by
  intro h_matrix_identity_2 group_morphism_eq_of_hom_eq G hV g P T m k N f 𝒞 p q hP h𝒞 hp hq F _ _ y hy
  obtain ⟨b, hb⟩ := dual_basis_for_derivations h_matrix_identity_2 group_morphism_eq_of_hom_eq (transcendence_basis_from_condition_height_bound_implication_chain hP)
  set c := (b.toMatrix P.shift_deriv).det with hc
  have hc0 : c ≠ 0 := by
    rw [hc, ← b.det_apply]
    exact (b.isUnit_det P.shift_deriv).ne_zero
  have exp_nilpotent_intertiner : ∀ t i, height_bound_specialization.eval_ratio_polynomial P (𝒞.invert_coordinate t) (𝒞.s t) * (f i / c ^ m / P.x (𝒞.invert_coordinate t) ^ k) =
      ∑ a, height_bound_specialization.eval_ratio_polynomial P (𝒞.invert_coordinate t) (𝒞.c t i a) *
        ∏ l, ({ P with shift_deriv := b } : Pair).determinant_ratio (𝒞.u t a l) := by
    intro t i
    have h := 𝒞.expand t i
    simp only [jacobian_determinant_relation_algebraic_independence_derivations_2 P b, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, ← hc, ← mul_assoc] at h
    rw [div_right_comm, ← mul_div_assoc, h, Finset.sum_div]
    exact Finset.sum_congr rfl fun a _ => mul_div_cancel_right₀ _ (pow_ne_zero m hc0)
  let 𝒞' : height_bound_specialization.implicit_function_data_main_multivariable_approximation { P with shift_deriv := b } m k fun i => f i / c ^ m := { 𝒞 with expand := exp_nilpotent_intertiner }
  have hq' : ∀ i, q * c ^ m * (f i / c ^ m) = aeval P.x (p i) := fun i => by
    rw [← hq i]
    field_simp
  exact hV g { P with shift_deriv := b } T m k N _ 𝒞' p (q * c ^ m) hb hP h𝒞 hp hq' F y hy

end bounded_height_framework.V.algebraic_independence_bounding.height_bound_implication_chain
