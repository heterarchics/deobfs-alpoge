import Proofs.divisibility_inverse_limit

set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

namespace poly_q

theorem reduce_to_single_pivot {ι : Type} (P : (ι → ℤ) → Prop) (h : ∀ n, P n → ∃ m, P m ∧ ∀ i, n i = 2 * m i) (n : ι → ℤ)
    (hn : P n) (i : ι) : n i = 0 := by
  have k : ∀ k : ℕ, ∀ n, P n → (2 : ℤ) ^ k ∣ n i := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      intro n hn
      obtain ⟨m, hm, e⟩ := h n hn
      rw [e, pow_succ']; exact mul_dvd_mul_left 2 (ih m hm)
  refine Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (k (n i).natAbs n hn) ?_
  rw [Int.natAbs_pow]; exact Nat.lt_two_pow_self

theorem abs_le_one_cases (matrix_divisibility_scaling_result : matrix_divisibility_scaling_matrix_quadratic_form_bounds) : ring_hom_commutes := by
  intro g u galois_equivariant_pair_implies_approx_sequence inv U U' k
  refine ⟨?_, fun u_sub k' N hN A hA => ?_, fun N hN A hA => ?_⟩
  · let b := Module.finBasis ℚ U
    choose D hD A eA using fun i => rep_mul_integrable (b i : matrix_over g ℚ)
    choose l hl using fun i => LinearMap.exists_extend (b.coord i)
    choose F hF r hr using fun i => dual_cleared_by_denominator (l i)
    have transform_neg_I_smul_composition : 0 < 2 * ∏ i, F i * D i := Nat.mul_pos two_pos (Finset.prod_pos fun i _ => Nat.mul_pos (hF i) (hD i))
    choose B hB inverse_jacobian_column using fun i => k _ transform_neg_I_smul_composition (A i) (eA i ▸ U.smul_mem _ (b i).2)
    obtain ⟨v, boolean_component_weight⟩ := inv _ transform_neg_I_smul_composition
    have z := reduce_to_single_pivot (fun n => ∑ i, n i • B i = 0) fun n hn => by
      have c : approx_mod_integer (2 * ∏ i, F i * D i) (∑ i, n i • A i) 0 := by
        have e := equiv_mod_iff_map_eq.1 (commutativity_of_divisibility_product boolean_component_weight)
        have e' := congrArg (fun z => gamma_existence_2 (2 * ∏ i, F i * D i) (v * (z * u (2 * ∏ i, F i * D i)))) hn
        have e'' := fun i => equiv_mod_iff_map_eq.1 (inverse_jacobian_column i)
        rw [equiv_mod_iff_map_eq]
        simp only [map_mul, map_one, map_sum, map_zsmul, map_zero, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc,
          mul_smul_comm, zero_mul, mul_zero] at e e' e'' ⊢
        simpa only [← e'', ← mul_assoc, e, one_mul] using e'
      obtain ⟨Z, one_point_weighted_sum_probabilistic_independence_bounds⟩ := divisibility_implies_scalar_multiple_lie_ideal_classification_and_cocycle c
      have ev : ∀ i, ∃ m, n i = 2 * m := fun i => by
        obtain ⟨t, ht⟩ := Finset.dvd_prod_of_mem (fun i => F i * D i) (Finset.mem_univ i)
        have e := congrArg (fun z => l i (omega_is_good z)) one_point_weighted_sum_probabilistic_independence_bounds
        have lb : ∀ j, l i (b j : matrix_over g ℚ) = if j = i then 1 else 0 := fun j => by
          have := LinearMap.congr_fun (hl i) (b j)
          simpa [Finsupp.single_apply] using this
        simp only [embedding_finite_sum, int_to_rat_smul, eA, map_sum, map_smul, lb, smul_eq_mul, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ite_true, ht] at e
        refine ⟨t * ∑ p, r i p * Z p.1 p.2, Int.cast_injective (α := ℚ) ?_⟩
        rw [Int.cast_mul, Int.cast_mul, ← hr i Z]
        refine mul_right_cancel₀ (Nat.cast_ne_zero.2 (hD i).ne') ?_
        rw [e]; push_cast; ring
      choose m hm using ev
      refine ⟨m, ?_, hm⟩
      simp only [hm, mul_smul, ← Finset.smul_sum] at hn
      exact (smul_eq_zero.1 hn).resolve_left two_ne_zero
    have li : LinearIndependent ℚ fun i => (⟨omega_is_good (B i), hB i⟩ : U') := by
      refine Fintype.linearIndependent_iff.2 fun c hc i => ?_
      obtain ⟨E, hE, n, hn⟩ := rational_matrix_denominator_bound c
      have hc' : ∑ i, c i • omega_is_good (B i) = 0 := by simpa using congrArg Subtype.val hc
      have := z n (intEmbed_injective (by
        simp only [embedding_finite_sum, int_to_rat_smul, ← hn, mul_smul, ← Finset.smul_sum, hc', smul_zero]
        ext i j; simp [omega_is_good])) i
      have e := hn i
      rw [this, Int.cast_zero] at e
      exact (mul_eq_zero.1 e).resolve_left (Nat.cast_ne_zero.2 hE.ne')
    simpa using li.fintype_card_le_finrank
  · have : ∀ K, ∃ v, 0 < K → approx_mod_integer K (u K * v) 1 := fun K => by
      by_cases h : 0 < K
      · exact (inv K h).imp fun _ a _ => a
      · exact ⟨0, fun a => absurd a h⟩
    choose v boolean_component_weight using this
    obtain ⟨D, hD, h⟩ := Z_satisfies_relation matrix_divisibility_scaling_result {(LinearMap.id, U'), (LinearMap.id, u_sub)} (fun K => u K * A * v K) (by
      rintro _ (rfl | rfl)
      · exact ⟨1, one_pos, fun K hK => let ⟨_, a, b⟩ := k K hK A hA; approximation_in_submodule (boolean_component_weight K hK) a b⟩
      · exact ⟨1, one_pos, fun K hK => let ⟨_, a, b⟩ := k' K hK A hA; approximation_in_submodule (boolean_component_weight K hK) a b⟩)
    obtain ⟨C, hC, C_map_subtype_commutes⟩ := h N hN
    exact ⟨C, ⟨hC _ (Or.inl rfl), hC _ (Or.inr rfl)⟩,
      conjugate_sandwich_eq_id galois_equivariant_pair_implies_approx_sequence (Nat.mul_pos hD hN) (Dvd.intro_left D rfl) (boolean_component_weight _ (Nat.mul_pos hD hN)) C_map_subtype_commutes⟩
  · have key : ∀ Y ∈ Submodule.span ℚ {C | ∃ A ∈ U, ∃ B ∈ U, C = A * B - B * A}, ∃ D : ℕ, 0 < D ∧ ∃ Y₀,
        omega_is_good Y₀ = (D : ℚ) • Y ∧ ∀ K, 0 < K → ∃ C, omega_is_good C ∈ Submodule.span ℚ {C | ∃ A ∈ U', ∃ B ∈ U', C = A * B - B * A} ∧
          approx_mod_integer K (u K * Y₀) (C * u K) := by
      intro Y hY
      induction hY using Submodule.span_induction with
      | mem Y hY =>
        obtain ⟨a, ha, b, hb, rfl⟩ := hY
        obtain ⟨D, hD, a₀, idempotent_commutes_with_a⟩ := rep_mul_integrable a
        obtain ⟨E, hE, b₀, prime_bound⟩ := rep_mul_integrable b
        refine ⟨D * E, Nat.mul_pos hD hE, a₀ * b₀ - b₀ * a₀, ?_, fun K hK => ?_⟩
        · simp only [int_to_rat_sub, int_to_rat_mul, idempotent_commutes_with_a, prime_bound, mul_smul_comm, smul_mul_assoc, smul_smul, smul_sub, Nat.cast_mul,
            mul_comm (E : ℚ) D]
        · obtain ⟨a', ha', action_preserves_C⟩ := k K hK a₀ (idempotent_commutes_with_a ▸ U.smul_mem _ ha)
          obtain ⟨b', hb', tuple_x⟩ := k K hK b₀ (prime_bound ▸ U.smul_mem _ hb)
          refine ⟨a' * b' - b' * a', Submodule.subset_span ⟨_, ha', _, hb', by rw [int_to_rat_sub, int_to_rat_mul, int_to_rat_mul]⟩, ?_⟩
          rw [equiv_mod_iff_map_eq] at *
          simp only [map_mul, map_sub, mul_sub, sub_mul] at *
          rw [← mul_assoc, ← mul_assoc, action_preserves_C, tuple_x, mul_assoc, mul_assoc, action_preserves_C, tuple_x, mul_assoc, mul_assoc]
      | zero => exact ⟨1, one_pos, 0, by ext i j; simp [omega_is_good], fun K _ =>
          ⟨0, by rw [show omega_is_good (0 : matrix_over g ℤ) = 0 by ext i j; simp [omega_is_good]]; exact Submodule.zero_mem _, by
            rw [mul_zero, zero_mul]; exact mod_equiv_refl _ _⟩⟩
      | add a b _ _ ha hb =>
        obtain ⟨D, hD, a₀, idempotent_commutes_with_a, ha⟩ := ha
        obtain ⟨E, hE, b₀, prime_bound, hb⟩ := hb
        refine ⟨D * E, Nat.mul_pos hD hE, (E : ℤ) • a₀ + (D : ℤ) • b₀, ?_, fun K hK => ?_⟩
        · simp only [int_to_rat_add, int_to_rat_smul, idempotent_commutes_with_a, prime_bound, smul_smul, smul_add, Nat.cast_mul, Int.cast_natCast,
            mul_comm (E : ℚ) D]
        · obtain ⟨a', ha', action_preserves_C⟩ := ha K hK
          obtain ⟨b', hb', tuple_x⟩ := hb K hK
          refine ⟨(E : ℤ) • a' + (D : ℤ) • b', ?_, ?_⟩
          · rw [int_to_rat_add, int_to_rat_smul, int_to_rat_smul]
            exact Submodule.add_mem _ (Submodule.smul_mem _ _ ha') (Submodule.smul_mem _ _ hb')
          · rw [equiv_mod_iff_map_eq] at *
            simp only [map_mul, map_add, map_zsmul, mul_add, add_mul, mul_smul_comm, smul_mul_assoc] at *
            rw [action_preserves_C, tuple_x]
      | smul q a _ ha =>
        obtain ⟨D, hD, a₀, idempotent_commutes_with_a, ha⟩ := ha
        refine ⟨D * q.den, Nat.mul_pos hD q.den_pos, q.num • a₀, ?_, fun K hK => ?_⟩
        · rw [int_to_rat_smul, idempotent_commutes_with_a, smul_smul, smul_smul, ← Rat.mul_den_eq_num]; congr 1; push_cast; ring
        · obtain ⟨a', ha', action_preserves_C⟩ := ha K hK
          refine ⟨q.num • a', by rw [int_to_rat_smul]; exact Submodule.smul_mem _ _ ha', ?_⟩
          rw [equiv_mod_iff_map_eq] at *
          simp only [map_mul, map_zsmul, mul_smul_comm, smul_mul_assoc] at *
          rw [action_preserves_C]
    obtain ⟨D, hD, Y₀, e, h⟩ := key _ hA
    obtain rfl : Y₀ = (D : ℤ) • A := intEmbed_injective (by rw [e, int_to_rat_smul, Int.cast_natCast])
    have p := Nat.mul_pos hD hN
    obtain ⟨C, hC, C_map_subtype_commutes⟩ := h _ p
    obtain ⟨v, boolean_component_weight⟩ := inv _ p
    obtain ⟨B, rfl, hB⟩ := valuation_coefficient_bounds hD (rel_dvd_of_dvd (Dvd.intro N rfl) boolean_component_weight) C_map_subtype_commutes
    rw [int_to_rat_smul, Int.cast_natCast] at hC
    have c := galois_equivariant_pair_implies_approx_sequence N _ p (Dvd.intro_left D rfl)
    exact ⟨B, div_scalar_mem_submodule hD hC, mod_equiv_trans (matrix_congruence_mul_transitivity c (mod_equiv_refl _ _))
      (mod_equiv_trans hB (matrix_congruence_mul_transitivity (mod_equiv_refl _ _) (mod_equiv_symm c)))⟩

theorem exp_addition_formula (a b : ℂ) : ex (a + b) = ex a * ex b := by unfold ex; rw [mul_add, Complex.exp_add]
theorem exp_int_one (n : ℤ) : ex n = 1 := by unfold ex; rw [mul_comm]; exact Complex.exp_int_mul_two_pi_mul_I n

theorem cocycle_monotonicity_holds : cocycle_and_monotonicity := by
  intro g
  refine ⟨fun τ y m => ?_, fun M M' hM' ⟨k, hk⟩ => ?_⟩
  · unfold coefficient_true_branch
    rw [← tsum_mul_left, ← (Equiv.addRight fun j => m (.inr j)).tsum_eq]
    refine tsum_congr fun n => ?_
    have e : (fun j => ((Equiv.addRight (fun j => m (.inr j)) n j : ℤ) : ℂ) + -((y (.inr j) + m (.inr j) : ℚ) : ℂ)) =
        fun j => (n j : ℂ) + -(y (.inr j) : ℂ) := by
      funext j; simp
    simp only []
    rw [e, ← exp_addition_formula, ← mul_one (ex (_ + (_ - _))), ← exp_int_one (∑ j, n j * m (.inl j)), ← exp_addition_formula]
    congr 1
    generalize (fun j => (n j : ℂ) + -(y (.inr j) : ℂ)) ⬝ᵥ τ *ᵥ (fun j => (n j : ℂ) + -(y (.inr j) : ℂ)) = q
    simp only [dotProduct, Finset.sum_div]
    push_cast
    rw [add_sub_assoc, add_sub_assoc, add_left_comm, add_assoc]
    congr 1
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  · subst hk
    have kappa_injective : 0 < k := Nat.pos_of_mul_pos_left hM'
    let e : separating_model_data g M → separating_model_data g (M * k) := fun c i => ⟨c i * k, Nat.mul_lt_mul_of_pos_right (c i).2 kappa_injective⟩
    have he : ∀ τ : triplet_structure g, rational_theta_series (M * k) τ ∘ e = rational_theta_series M τ := fun τ => by
      funext c
      simp only [Function.comp, rational_theta_series, e]
      congr 1; funext i; push_cast
      exact mul_div_mul_right _ _ (Nat.cast_ne_zero.2 kappa_injective.ne')
    constructor
    · rintro _ ⟨d, P, hP, -, rfl⟩
      exact ⟨d, rename e P, hP.rename_isHomogeneous, fun _ => trivial, by simp only [eval_rename, he]⟩
    · refine Subgroup.closure_mono fun γ h τ hτ => ?_
      obtain ⟨s, hs, h⟩ := h τ hτ
      exact ⟨s, hs, by rw [← he, ← he, h]; rfl⟩

theorem aeval_homogeneous_scaling_rank_dimension_growth {κ : Type} [Fintype κ] {k : ℕ} {P : MvPolynomial κ ℂ} (hP : P.IsHomogeneous k) (f : ℂ →+* ℂ)
    (s : ℂ) (z : κ → ℂ) : eval₂ f (fun i => s * z i) P = s ^ k * eval₂ f z P := by
  rw [eval₂_eq', eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have : ∑ i, d i = k := by
    have := hP (mem_support_iff.1 hd)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at this
    simpa using this
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, this]; ring

theorem theta_integer_shift (t0 : cocycle_and_monotonicity) (τ : triplet_structure g) {M : ℕ} (hM : 0 < M) {w w' : fin_g_coproduct g → ℤ}
    (h : ∀ i, ((2 * M ^ 2 : ℕ) : ℤ) ∣ w' i - w i) : (coefficient_true_branch τ fun i => (w' i : ℚ) / M) = coefficient_true_branch τ fun i => (w i : ℚ) / M := by
  choose k hk using h
  have m0 : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have m1 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have e : (fun i => (w' i : ℚ) / M) = fun i => (w i : ℚ) / M + ((2 * M * k i : ℤ) : ℚ) := by
    funext i
    rw [eq_add_of_sub_eq' (hk i)]; push_cast; field_simp
  rw [e, (t0 g).1 τ (fun i => (w i : ℚ) / M) fun i => 2 * M * k i]
  convert one_mul _
  rw [← exp_int_one (∑ j, (w (.inl j) * k (.inr j) - w (.inr j) * k (.inl j) + 2 * M ^ 2 * k (.inl j) * k (.inr j)))]
  congr 1
  rw [Finset.sum_div]; push_cast
  exact Finset.sum_congr rfl fun j _ => by field_simp

theorem main_result_step_two (t0 : cocycle_and_monotonicity) (integer_null_vector_existence_result : global_approximation_property) (c0 : eigenvalue_bound_set) : zero_sum_existence := by
  have fwd : ∀ g σ (u : ℕ → matrix_over g ℤ) (M N : ℕ), 0 < N → 2 * M ^ 2 ∣ N → ∀ f ∈ unrestricted_homogeneous_eval_set M, ∃ f' ∈ unrestricted_homogeneous_eval_set M,
      ∀ x x', transfer_relation_at_N σ u N x x' → (f x = 0 ↔ f' x' = 0) := by
    rintro g σ u M N hN d _ ⟨k, P, hP, -, rfl⟩
    have hM : 0 < M := Nat.pos_of_ne_zero fun h => by simp [h] at d; omega
    have red : ∀ w : fin_g_coproduct g → ℤ, ∃ (c : separating_model_data g M) (ζ : ℂ), ∀ τ : triplet_structure g, (coefficient_true_branch τ fun i => (w i : ℚ) / M) = ζ * rational_theta_series M τ c := by
      intro w
      have a : ∀ i, 0 ≤ w i % M := fun i => Int.emod_nonneg _ (by omega)
      have b : ∀ i, w i % M < M := fun i => Int.emod_lt_of_pos _ (by omega)
      refine ⟨fun i => ⟨(w i % M).toNat, by have := a i; have := b i; omega⟩, _, fun τ =>
        Eq.trans ?_ ((t0 g).1 τ _ fun i => w i / M)⟩
      congr 1; funext i
      have m0 : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
      have e := congrArg (Int.cast : ℤ → ℚ) (Int.emod_add_mul_ediv (w i) M)
      rw [← Int.cast_natCast (w i % M).toNat, Int.toNat_of_nonneg (a i), ← e]
      simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast]
      field_simp
    choose π ζ hπ using fun c : separating_model_data g M => red (u N *ᵥ fun i => ((c i : ℕ) : ℤ))
    refine ⟨_, ⟨1 * k, eval₂ (C.comp (σ : ℂ →+* ℂ)) (fun c => C (ζ c) * X (π c)) P,
      hP.eval₂ _ _ (fun r => isHomogeneous_C _ _) fun c => isHomogeneous_C_mul_X _ _, fun _ => trivial, rfl⟩, ?_⟩
    rintro x x' ⟨v, mv, matrix_map_subtype⟩
    obtain ⟨κ, hκ, val⟩ := mv.val
    have e : (σ : ℂ →+* ℂ) ∘ rational_theta_series M x = fun c => κ * (ζ c * rational_theta_series M x' (π c)) := by
      funext c
      have := val M N hN d fun i => ((c i : ℕ) : ℤ)
      simp only [Int.cast_natCast] at this
      rw [← hπ, ← theta_integer_shift t0 x' hM (w' := v N *ᵥ fun i => ((c i : ℕ) : ℤ)) fun i => ?_]
      · exact this
      · rw [← Pi.sub_apply, ← Matrix.sub_mulVec]
        simp only [Matrix.mulVec, dotProduct]
        exact Finset.dvd_sum fun j _ => (rel_dvd_of_dvd d matrix_map_subtype i j).mul_right _
    have e1 : σ (eval (rational_theta_series M x) P) = κ ^ k * eval₂ (σ : ℂ →+* ℂ) (fun c => ζ c * rational_theta_series M x' (π c)) P := by
      rw [← aeval_homogeneous_scaling_rank_dimension_growth hP, ← e]
      exact eval₂_comp_left (σ : ℂ →+* ℂ) (RingHom.id ℂ) (rational_theta_series M x) P
    have e2 : eval (rational_theta_series M x') (eval₂ (C.comp (σ : ℂ →+* ℂ)) (fun c => C (ζ c) * X (π c)) P) =
        eval₂ (σ : ℂ →+* ℂ) (fun c => ζ c * rational_theta_series M x' (π c)) P := by
      rw [eval₂_comp_left]
      congr 1
      · ext r; simp
      · funext c; simp
    simp only []
    rw [e2, ← map_eq_zero_iff σ σ.injective, e1, mul_eq_zero, or_iff_right (pow_ne_zero k hκ)]
  intro g σ τ τ' u M N mk hN d
  obtain ⟨u', mk', hu'⟩ := (c0 g σ τ τ' u mk).1
  refine ⟨fun a b ⟨_, m, _⟩ => ⟨m.src, m.tgt⟩, integer_null_vector_existence_result g σ τ τ' u mk N hN, fun b hb => ?_, fwd g σ u M N hN d,
    fun f' hf' => ?_⟩
  · obtain ⟨a, h⟩ := integer_null_vector_existence_result g σ.symm τ' τ u' mk' N hN b hb
    exact ⟨a, ((hu' N hN).2.2 a b).2 h⟩
  · obtain ⟨f, hf, h⟩ := fwd g σ.symm u' M N hN d f' hf'
    exact ⟨f, hf, fun a b r => (h b a (((hu' N hN).2.2 a b).1 r)).symm⟩

end poly_q
end matrix_quadratic_form_bounds
