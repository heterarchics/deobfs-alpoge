import Proofs.mixed_space_trace_pairing

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open NumberField NumberField.mixedEmbedding Module
open scoped Classical nonZeroDivisors

variable {F : Type} [Field F] [NumberField F]

private def mixed_space_conjugate_half (z : mixedSpace F) : mixedSpace F := (z.1, fun w => (starRingEnd ℂ) (z.2 w) / 2)

private theorem inner_product_equals_sesquilinear_form (z : euclidean.mixedSpace F) (u : mixedSpace F) :
    inner ℝ z ((euclidean.toMixed F).symm u) = mixed_space_inner_product_algebraic_number_theory_minkowski_2 F (mixed_space_conjugate_half (euclidean.toMixed F z)) u := by
  rw [WithLp.prod_inner_apply]
  simp only [mixed_space_inner_product_algebraic_number_theory_minkowski_2, mixed_space_conjugate_half, PiLp.inner_apply, real_inner_eq_re_inner]
  simp [euclidean.toMixed]
  congr 1 <;> refine Finset.sum_congr rfl fun w _ => ?_ <;> ring

private theorem sesquilinear_form_add_left_algebraic_number_theory_minkowski (u u' v : mixedSpace F) :
    mixed_space_inner_product_algebraic_number_theory_minkowski_2 F (u + u') v = mixed_space_inner_product_algebraic_number_theory_minkowski_2 F u v + mixed_space_inner_product_algebraic_number_theory_minkowski_2 F u' v := by
  simp only [mixed_space_inner_product_algebraic_number_theory_minkowski_2, Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, Complex.add_re, mul_add,
    Finset.sum_add_distrib]
  ring

private theorem sesquilinear_form_add_right_algebraic_number_theory_minkowski (u v v' : mixedSpace F) :
    mixed_space_inner_product_algebraic_number_theory_minkowski_2 F u (v + v') = mixed_space_inner_product_algebraic_number_theory_minkowski_2 F u v + mixed_space_inner_product_algebraic_number_theory_minkowski_2 F u v' := by
  simp only [mixed_space_inner_product_algebraic_number_theory_minkowski_2, Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, Complex.add_re,
    Finset.sum_add_distrib]
  ring

private theorem sesquilinear_form_smul_left_algebraic_number_theory_minkowski (c : ℝ) (u v : mixedSpace F) :
    mixed_space_inner_product_algebraic_number_theory_minkowski_2 F (c • u) v = c * mixed_space_inner_product_algebraic_number_theory_minkowski_2 F u v := by
  simp only [mixed_space_inner_product_algebraic_number_theory_minkowski_2, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, Complex.real_smul,
    mul_assoc, Complex.re_ofReal_mul, Finset.mul_sum, mul_add]
  congr 1
  exact Finset.sum_congr rfl fun w _ => by ring

private theorem sesquilinear_form_mul_adjunction (u x v : mixedSpace F) :
    mixed_space_inner_product_algebraic_number_theory_minkowski_2 F u (x * v) = mixed_space_inner_product_algebraic_number_theory_minkowski_2 F (x * u) v := by
  simp only [mixed_space_inner_product_algebraic_number_theory_minkowski_2, Prod.fst_mul, Prod.snd_mul, Pi.mul_apply]
  congr 1 <;> refine Finset.sum_congr rfl fun w _ => ?_ <;> ring_nf

omit [NumberField F] in
private theorem mixed_space_map_injective : Function.Injective (mixed_space_conjugate_half (F := F)) := by
  intro z z' h
  simp only [mixed_space_conjugate_half, Prod.mk.injEq, funext_iff] at h
  refine Prod.ext (funext h.1) (funext fun w => ?_)
  have := h.2 w
  rw [div_left_inj' two_ne_zero] at this
  exact (starRingEnd ℂ).injective this

private theorem mixed_pairing_symmetric (u v : mixedSpace F) : mixed_space_inner_product_algebraic_number_theory_minkowski_2 F u v = mixed_space_inner_product_algebraic_number_theory_minkowski_2 F v u := by
  simp only [mixed_space_inner_product_algebraic_number_theory_minkowski_2, mul_comm]

private theorem mixed_pairing_zero_right (u : mixedSpace F) : mixed_space_inner_product_algebraic_number_theory_minkowski_2 F u 0 = 0 := by
  simp [mixed_space_inner_product_algebraic_number_theory_minkowski_2]

private theorem mixed_norm_squared_decomposition (z : euclidean.mixedSpace F) :
    ‖z‖ ^ 2 = ∑ w : {w : InfinitePlace F // w.IsReal}, (euclidean.toMixed F z).1 w ^ 2 +
      ∑ w : {w : InfinitePlace F // w.IsComplex}, ‖(euclidean.toMixed F z).2 w‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp [euclidean.toMixed]

private theorem mixed_round_norm_bound (z : euclidean.mixedSpace F) :
    ‖(euclidean.toMixed F).symm (mixed_space_conjugate_half (euclidean.toMixed F z))‖ ≤ ‖z‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
  rw [mixed_norm_squared_decomposition, mixed_norm_squared_decomposition z, ContinuousLinearEquiv.apply_symm_apply]
  refine add_le_add le_rfl (Finset.sum_le_sum fun w _ => ?_)
  simp only [mixed_space_conjugate_half, norm_div, Complex.norm_conj, Complex.norm_two]
  nlinarith [sq_nonneg ‖(euclidean.toMixed F z).2 w‖]
private theorem mixed_pairing_smul_right (c : ℝ) (u v : mixedSpace F) :
    mixed_space_inner_product_algebraic_number_theory_minkowski_2 F u (c • v) = c * mixed_space_inner_product_algebraic_number_theory_minkowski_2 F u v := by
  rw [mixed_pairing_symmetric, sesquilinear_form_smul_left_algebraic_number_theory_minkowski, mixed_pairing_symmetric]

theorem exists_nontrivial_small_norm_element (x : mixedSpace F) {ε : ℝ} (hε : 0 < ε) (y : lp2_product_mixed_space F) (hy : y ≠ 0)
    (h_matrix_identity_3 : integer_inner_product (Submodule.span ℤ (Set.range fun p : 𝓞 F × 𝓞 F => apply_equiv_x F x ε ((p.1 : F), (p.2 : F)))) y) :
    ∃ a ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F),
      ∃ b ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F),
        (a ≠ 0 ∨ b ≠ 0) ∧ ‖apply_equiv_x F x ε (a, b)‖ ≤ ‖y‖ := by
  set e := euclidean.toMixed F
  set y₁ := (WithLp.ofLp y).1
  set y₂ := (WithLp.ofLp y).2
  set p := mixed_space_conjugate_half (e y₁)
  set q := mixed_space_conjugate_half (e y₂)
  have hε0 : ε ≠ 0 := hε.ne'
  have key : ∀ a b : F, inner ℝ y (apply_equiv_x F x ε (a, b)) =
      mixed_space_inner_product_algebraic_number_theory_minkowski_2 F (ε • p + ε⁻¹ • (x * q)) (mixedEmbedding F a) + mixed_space_inner_product_algebraic_number_theory_minkowski_2 F (ε⁻¹ • q) (mixedEmbedding F b) := by
    intro a b
    have hs : apply_equiv_x F x ε (a, b) = WithLp.toLp 2 (e.symm (ε • mixedEmbedding F a),
        e.symm (ε⁻¹ • (mixedEmbedding F b + x * mixedEmbedding F a))) := rfl
    rw [hs, WithLp.prod_inner_apply, WithLp.ofLp_toLp, inner_product_equals_sesquilinear_form, inner_product_equals_sesquilinear_form]
    change mixed_space_inner_product_algebraic_number_theory_minkowski_2 F p _ + mixed_space_inner_product_algebraic_number_theory_minkowski_2 F q _ = _
    simp only [sesquilinear_form_add_left_algebraic_number_theory_minkowski, sesquilinear_form_add_right_algebraic_number_theory_minkowski, sesquilinear_form_smul_left_algebraic_number_theory_minkowski, mixed_pairing_smul_right]
    rw [sesquilinear_form_mul_adjunction q x]
    ring
  have hmem : ∀ a b : 𝓞 F, apply_equiv_x F x ε ((a : F), (b : F)) ∈
      Submodule.span ℤ (Set.range fun p : 𝓞 F × 𝓞 F => apply_equiv_x F x ε ((p.1 : F), (p.2 : F))) :=
    fun a b => Submodule.subset_span ⟨(a, b), rfl⟩
  obtain ⟨α, hα, hαq⟩ := mixed_space_integral_point_characterization (ε⁻¹ • q) fun b => by
    obtain ⟨m, hm⟩ := h_matrix_identity_3 _ (hmem 0 b)
    refine ⟨m, ?_⟩
    rw [key] at hm
    simpa [mixed_pairing_zero_right] using hm
  obtain ⟨β, hβ, h_integral_point⟩ := mixed_space_integral_point_characterization (ε • p + ε⁻¹ • (x * q)) fun b => by
    obtain ⟨m, hm⟩ := h_matrix_identity_3 _ (hmem b 0)
    refine ⟨m, ?_⟩
    rw [key] at hm
    simpa [mixed_pairing_zero_right] using hm
  have hq : q = ε • mixedEmbedding F α := by rw [hαq, smul_inv_smul₀ hε0]
  have hp : p = ε⁻¹ • (mixedEmbedding F β - x * mixedEmbedding F α) := by
    rw [h_integral_point, hq, mul_smul_comm, inv_smul_smul₀ hε0, add_sub_cancel_right, inv_smul_smul₀ hε0]
  have h_upper_unipotent_eq : apply_equiv_x F x ε (-α, β) = WithLp.toLp 2 (e.symm (-q), e.symm p) := by
    have hs : apply_equiv_x F x ε (-α, β) = WithLp.toLp 2 (e.symm (ε • mixedEmbedding F (-α)),
        e.symm (ε⁻¹ • (mixedEmbedding F β + x * mixedEmbedding F (-α)))) := rfl
    rw [hs, hq, hp, map_neg, smul_neg, mul_neg, ← sub_eq_add_neg]
  refine ⟨-α, FractionalIdeal.mem_coe.mp (Submodule.neg_mem _ (FractionalIdeal.mem_coe.mpr hα)), β, hβ, ?_, ?_⟩
  · by_contra h
    push Not at h
    obtain ⟨h1, h2⟩ := h
    have hα0 : α = 0 := neg_eq_zero.mp h1
    have zero_character_bounded_denominator : q = mixed_space_conjugate_half (e 0) := by simp [hq, hα0, mixed_space_conjugate_half]; rfl
    have hp0 : p = mixed_space_conjugate_half (e 0) := by simp [hp, hα0, h2, mixed_space_conjugate_half]; rfl
    have hy1 : y₁ = 0 := e.injective (mixed_space_map_injective hp0)
    have hy2 : y₂ = 0 := e.injective (mixed_space_map_injective zero_character_bounded_denominator)
    apply hy
    have h_eval_pair : y = WithLp.toLp 2 (y₁, y₂) := rfl
    rw [h_eval_pair, hy1, hy2]
    rfl
  · refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
    rw [h_upper_unipotent_eq, WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2 y]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, map_neg, norm_neg]
    have h1 := mixed_round_norm_bound y₁
    have h2 := mixed_round_norm_bound y₂
    rw [add_comm]
    gcongr
    exacts [h1, h2]

end bounded_height_framework.algebraic_number_theory_minkowski
