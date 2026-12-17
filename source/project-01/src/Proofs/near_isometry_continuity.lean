import Proofs.spectral_sl2_triple

noncomputable section
open Filter Topology
open Matrix hiding vec
open scoped InnerProductSpace
open derivation_frame_existence derivation_frame_existence.spectral_sl2_analytic
namespace ideal_saturation_main_theorems.spectral_sl2_analytic
namespace zero_sum_existence
variable {r : ℕ}

theorem F_b_relation (family_restrict_to_inl : matrix_embedding_properties_fock_space_operator_algebra_3) {T U V : Matrix (Fin r) (Fin r) ℂ} {ε : ℝ} (h : integer_symplectic_pairing T U V ε) :
    ‖to_int_finsupp (Uᴴ * U - 1)‖ ^ 2 ≤ 2 * r * ε * (2 * r * (1 + ε)) ∧ ‖to_int_finsupp (Vᴴ * V - 1)‖ ^ 2 ≤ 2 * r * ε * (2 * r * (1 + ε)) := by
  have l := (family_restrict_to_inl r).2
  have one : ∀ j, squared_norm_vector (fun i => (1 : Matrix (Fin r) (Fin r) ℂ) i j) = 1 := fun j => by simp [squared_norm_vector, one_apply, apply_ite (‖·‖ : ℂ → ℝ)]
  have a : ‖to_int_finsupp U‖ ^ 2 + ‖to_int_finsupp V‖ ^ 2 ≤ 2 * r * (1 + ε) := by
    have p := (l U 1).2.2.2.1
    have q := (l V 1).2.2.2.1
    rw [mul_one] at p q
    rw [p, q, ← Finset.sum_add_distrib]
    refine (Finset.sum_le_card_nsmul _ _ (2 * (1 + ε)) fun j _ => ?_).trans_eq (by simp; ring)
    have p := h.2.1 fun i => (1 : Matrix (Fin r) (Fin r) ℂ) i j
    have q := h.2.2 fun i => (1 : Matrix (Fin r) (Fin r) ℂ) i j
    rw [one] at p q
    linarith
  have b : ‖to_int_finsupp (V - U)‖ ^ 2 ≤ 2 * r * ε := by
    rw [map_sub, norm_sub_sq (𝕜 := ℂ), (l V U).1, h.1]
    simp only [trace_one, Fintype.card_fin, RCLike.natCast_re]
    linarith
  have c : ∀ X Z : Matrix (Fin r) (Fin r) ℂ, ‖to_int_finsupp X‖ ≤ ‖to_int_finsupp (V - U)‖ * ‖to_int_finsupp Z‖ → ‖to_int_finsupp Z‖ ^ 2 ≤ 2 * r * (1 + ε) → ‖to_int_finsupp X‖ ^ 2 ≤ 2 * r * ε * (2 * r * (1 + ε)) := fun X Z p q =>
    (pow_le_pow_left₀ (norm_nonneg _) p 2).trans ((mul_pow _ _ _).trans_le (mul_le_mul b q (sq_nonneg _) ((sq_nonneg _).trans b)))
  refine ⟨c _ U ?_ (by linarith [sq_nonneg ‖to_int_finsupp V‖]), c _ V ?_ (by linarith [sq_nonneg ‖to_int_finsupp U‖])⟩
  · rw [← neg_sub, map_neg, norm_neg, ← h.1, ← Matrix.sub_mul, ← conjTranspose_sub, ← (l (V - U) 1).2.2.1]
    exact (l _ _).2.1
  · rw [← h.1, ← Matrix.mul_sub, mul_comm ‖to_int_finsupp (V - U)‖, ← (l V 1).2.2.1]
    exact (l _ _).2.1

variable {B : Type} [NormedAddCommGroup B]
theorem matrix_content {G : B → Matrix (Fin r) (Fin r) ℂ} {s : B} {C : ℝ} (e : G s = 1)
    (h : ∀ᶠ t in 𝓝 s, ‖to_int_finsupp (G t - 1)‖ ^ 2 ≤ 2 * r * (C * ‖t - s‖ ^ 3) * (2 * r * (1 + C * ‖t - s‖ ^ 3))) : ContinuousAt G s := by
  refine continuousAt_pi.2 fun i => continuousAt_pi.2 fun j => tendsto_iff_norm_sub_tendsto_zero.2 ?_
  show Tendsto (fun t => ‖G t i j - G s i j‖) (𝓝 s) (𝓝 0)
  rw [e]
  have c : Continuous fun t : B => √(2 * r * (C * ‖t - s‖ ^ 3) * (2 * r * (1 + C * ‖t - s‖ ^ 3))) := by fun_prop
  exact squeeze_zero' (.of_forall fun _ => norm_nonneg _) (h.mono fun t p => (PiLp.norm_apply_le (to_int_finsupp (G t - 1)) (i, j)).trans (Real.le_sqrt_of_sq_le p))
    (c.tendsto' s 0 (by simp))
end zero_sum_existence

theorem base_case_finite_dimensional : matrix_embedding_properties_fock_space_operator_algebra_3 → continuous_inner_product_condition := by
  intro family_restrict_to_inl B _ _ _ n r O θ 𝓗 h
  refine ⟨⟨h.isOpen, h.comm, h.nil, h.subring_of_pairs, fun s m => ?_⟩, fun s m => ?_⟩
  all_goals
    obtain ⟨C, A, Y, c0, a1, parameter_y_at_least_one, d, f, g⟩ := h.frame s m
    have term_inv : ∀ᶠ t in 𝓝 s, A t * (Y t)ᴴ = 1 := d.mono fun t p => mul_eq_one_comm.1 p.1
  · refine ⟨C, A, Y, c0, a1, parameter_y_at_least_one, d, f, fun x p => ?_⟩
    change field_data θ 𝓗 s x at p
    induction p with
    | base Ω p => exact g Ω p
    | field x v _ ih =>
      filter_upwards [ih, eventually_all.2 fun i => eventually_all.2 (f v i), term_inv.eventually_nhds] with t p q e
      refine DifferentiableAt.congr_of_eventuallyEq (f := fun t => ((Y t)ᴴ * θ t v * A t) *ᵥ ((Y t)ᴴ *ᵥ x t))
        (differentiableAt_pi.2 fun i => DifferentiableAt.fun_sum (u := Finset.univ) fun j _ => (q i j).mul (differentiableAt_pi.1 p j)) (e.mono fun u e => ?_)
      simp only [mulVec_mulVec, Matrix.mul_assoc, e, Matrix.mul_one]
    | add x y _ _ p q =>
      filter_upwards [p, q] with t p q
      simpa only [Pi.add_apply, mulVec_add] using p.fun_add q
    | smul x u o _ p =>
      filter_upwards [o, p] with t o p
      simpa only [mulVec_smul] using o.fun_smul p
  · have combined_param := zero_sum_existence.matrix_content (G := fun t => (A t)ᴴ * A t) (by simp [a1]) (d.mono fun t p => (zero_sum_existence.F_b_relation family_restrict_to_inl p).1)
    have discriminant_coeff := zero_sum_existence.matrix_content (G := fun t => (Y t)ᴴ * Y t) (by simp [parameter_y_at_least_one]) (d.mono fun t p => (zero_sum_existence.F_b_relation family_restrict_to_inl p).2)
    have integer_matrix_to_complex : ∀ v, ContinuousAt (fun t => (Y t)ᴴ * θ t v * A t) s := fun v =>
      continuousAt_pi.2 fun i => continuousAt_pi.2 fun j => (f v i j).self_of_nhds.continuousAt
    refine ⟨fun v w => ?_, fun x p y q => ?_⟩
    · refine ((continuous_id (X := Matrix (Fin r) (Fin r) ℂ)).matrix_trace.continuousAt.comp ((((integer_matrix_to_complex v).star.mul combined_param).mul (integer_matrix_to_complex w)).mul discriminant_coeff)).congr (term_inv.mono fun t e => ?_)
      have e' : Y t * (A t)ᴴ = 1 := by simpa using congrArg conjTranspose e
      show trace (((Y t)ᴴ * θ t v * A t)ᴴ * ((A t)ᴴ * A t) * ((Y t)ᴴ * θ t w * A t) * ((Y t)ᴴ * Y t)) = ⟪to_int_finsupp (θ t v), to_int_finsupp (θ t w)⟫_ℂ
      rw [((family_restrict_to_inl r).2 _ _).1, ← Matrix.mul_assoc _ _ (Y t), trace_mul_comm]
      have k : ∀ Z : Matrix (Fin r) (Fin r) ℂ, A t * ((Y t)ᴴ * Z) = Z := fun Z => by rw [← Matrix.mul_assoc, e, Matrix.one_mul]
      have k' : ∀ Z : Matrix (Fin r) (Fin r) ℂ, Y t * ((A t)ᴴ * Z) = Z := fun Z => by rw [← Matrix.mul_assoc, e', Matrix.one_mul]
      simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, e, Matrix.mul_one, k, k']
    · have c : Continuous fun p : (Fin r → ℂ) × Matrix (Fin r) (Fin r) ℂ × (Fin r → ℂ) => star p.1 ⬝ᵥ p.2.1 *ᵥ p.2.2 :=
        continuous_fst.star.dotProduct (continuous_snd.fst.matrix_mulVec continuous_snd.snd)
      refine (c.continuousAt.comp ((g x p).self_of_nhds.continuousAt.prodMk (combined_param.prodMk (g y q).self_of_nhds.continuousAt))).congr (term_inv.mono fun t e => ?_)
      show star ((Y t)ᴴ *ᵥ x t) ⬝ᵥ ((A t)ᴴ * A t) *ᵥ ((Y t)ᴴ *ᵥ y t) = ⟪ev (x t), ev (y t)⟫_ℂ
      rw [← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec, mulVec_mulVec, mulVec_mulVec, e, one_mulVec, one_mulVec, dotProduct_comm]
      exact (EuclideanSpace.inner_toLp_toLp _ _).symm
end ideal_saturation_main_theorems.spectral_sl2_analytic
