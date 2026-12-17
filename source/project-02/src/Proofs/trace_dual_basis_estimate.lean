import Proofs.trace_dual_basis_bound

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.trace_dual_basis_house_bound
open NumberField Module bounded_height_framework.algebraic_number_theory_minkowski

variable {F : Type} [Field F] [NumberField F]

theorem vanishing_implies_coordinate_zero {r : ℕ} (s : Fin r → 𝓞 F) (x : Finset (Fin r) → ℝ)
    (hx : ∀ φ : F →+* ℂ, ∑ J, (x J : ℂ) * subset_product_2 (fun i => φ (s i)) ∅ J = 0)
    (i : Free.ChooseBasisIndex ℤ (𝓞 F)) :
    ∑ J, ((RingOfIntegers.basis F).repr (subset_product_2 s ∅ J) i : ℝ) * x J = 0 := by
  classical
  set ω := RingOfIntegers.basis F
  set bQ := integralBasis F
  have hcard : Fintype.card (Free.ChooseBasisIndex ℤ (𝓞 F)) = Fintype.card (F →ₐ[ℚ] ℂ) := by
    rw [AlgHom.card, ← Module.finrank_eq_card_basis bQ]
  let e : Free.ChooseBasisIndex ℤ (𝓞 F) ≃ (F →ₐ[ℚ] ℂ) := Fintype.equivOfCardEq hcard
  let E := Algebra.embeddingsMatrixReindex ℚ ℂ bQ e
  have hE : E.det ≠ 0 := by
    intro h0
    apply Algebra.discr_not_zero_of_basis ℚ bQ
    have := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ bQ e
    rw [h0, zero_pow two_ne_zero] at this
    exact (map_eq_zero _).1 this
  let v : Free.ChooseBasisIndex ℤ (𝓞 F) → ℂ :=
    fun k => ∑ J, ((ω.repr (subset_product_2 s ∅ J) k : ℤ) : ℂ) * (x J : ℂ)
  have frame_derivative_formula : Matrix.vecMul v E = 0 := by
    funext j
    have hφ := hx ((e j : F →ₐ[ℚ] ℂ) : F →+* ℂ)
    simp only [Matrix.vecMul, dotProduct, Pi.zero_apply, E, Algebra.embeddingsMatrixReindex,
      Algebra.embeddingsMatrix, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply,
      Equiv.symm_symm, v]
    rw [← hφ]
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun J _ => ?_
    have left_kernel_of_one_minus_eps : ((subset_product_2 s ∅ J : 𝓞 F) : F) = ∑ k, ((ω.repr (subset_product_2 s ∅ J) k : ℤ) : F) * (bQ k) := by
      conv_lhs => rw [← ω.sum_repr (subset_product_2 s ∅ J)]
      simp [bQ, integralBasis_apply, zsmul_eq_mul]
      rfl
    have h_subset_product_empty : subset_product_2 (fun i => (e j : F →ₐ[ℚ] ℂ) (s i : F)) ∅ J =
        (e j : F →ₐ[ℚ] ℂ) ((subset_product_2 s ∅ J : 𝓞 F) : F) := by
      simp [evaluation_empty_set_product, map_prod]
    simp only [RingHom.coe_coe] at h_subset_product_empty ⊢
    rw [h_subset_product_empty, left_kernel_of_one_minus_eps, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, map_intCast, Equiv.refl_symm, Equiv.refl_apply]
    ring
  have cons_le_sum_pairs := Matrix.eq_zero_of_vecMul_eq_zero hE frame_derivative_formula
  have tendsto_v : v i = 0 := congrFun cons_le_sum_pairs i
  have : ((∑ J, ((ω.repr (subset_product_2 s ∅ J) i : ℤ) : ℝ) * x J : ℝ) : ℂ) = 0 := by
    rw [← tendsto_v]; push_cast; rfl
  exact_mod_cast this

theorem exists_linear_map_from_coordinates (y : Free.ChooseBasisIndex ℤ (𝓞 F) → ℝ) :
    ∃ Y : F →ₗ[ℚ] ℝ, ∀ x : 𝓞 F, Y (x : F) = ∑ i, y i * ((RingOfIntegers.basis F).repr x i : ℝ) := by
  refine ⟨∑ i, y i • ((Algebra.linearMap ℚ ℝ).comp ((integralBasis F).coord i)), fun x => ?_⟩
  rw [LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.smul_apply, LinearMap.comp_apply, Basis.coord_apply, smul_eq_mul,
    RingOfIntegers.coe_eq_algebraMap, integralBasis_repr_apply]
  simp

theorem separating_linear_map_mod_subgroup (I : AddSubgroup (𝓞 F)) (x₀ : 𝓞 F) (hx₀ : x₀ ∉ I) :
    ∃ Y : F →ₗ[ℚ] ℝ, (∀ x ∈ I, ∃ m : ℤ, Y (x : F) = m) ∧ ¬ ∃ m : ℤ, Y (x₀ : F) = m := by
  classical
  obtain ⟨χ, hχ⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero
    (a := (x₀ : 𝓞 F ⧸ I)) (mt (QuotientAddGroup.eq_zero_iff x₀).1 hx₀)
  let ψ : 𝓞 F →+ AddCircle (1 : ℚ) := AddMonoidHom.comp χ (QuotientAddGroup.mk' I)
  choose q hq using fun i => QuotientAddGroup.mk_surjective (ψ (RingOfIntegers.basis F i))
  obtain ⟨Y, hY⟩ := exists_linear_map_from_coordinates (F := F) (fun i => (q i : ℝ))
  let v : 𝓞 F → ℚ := fun x => ∑ i, q i * ((RingOfIntegers.basis F).repr x i : ℚ)
  have h_aeval_eq_y : ∀ x : 𝓞 F, Y (x : F) = (v x : ℝ) := fun x => by
    rw [hY]; simp [v]
  have key : ∀ x : 𝓞 F, ψ x = (QuotientAddGroup.mk' _ : ℚ →+ AddCircle (1 : ℚ)) (v x) := by
    intro x
    conv_lhs => rw [← (RingOfIntegers.basis F).sum_repr x]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, ← hq i, mul_comm, ← zsmul_eq_mul, map_zsmul]
    rfl
  have hint : ∀ x : 𝓞 F, ψ x = 0 ↔ ∃ m : ℤ, Y (x : F) = m := by
    intro x
    rw [key, h_aeval_eq_y]
    change ((v x : ℚ) : AddCircle (1 : ℚ)) = 0 ↔ _
    rw [AddCircle.coe_eq_zero_iff]
    constructor
    · rintro ⟨n, hn⟩
      exact ⟨n, by rw [← hn]; simp⟩
    · rintro ⟨m, hm⟩
      refine ⟨m, ?_⟩
      have : (v x : ℝ) = ((m : ℚ) : ℝ) := by rw [hm]; simp
      rw [Rat.cast_injective this]; simp
  refine ⟨Y, fun x hx => (hint x).1 ?_, fun h => hχ ((hint x₀).2 h)⟩
  change χ (QuotientAddGroup.mk' I x) = 0
  rw [QuotientAddGroup.mk'_apply, (QuotientAddGroup.eq_zero_iff x).2 hx, map_zero]

theorem integral_basis_main_estimate {a r : ℕ} (s : Fin r → 𝓞 F) (sc : Fin a → 𝓞 F)
    (e : Fin a ↪ Fin r) (orthogonal_bracket_yields_scalar : ∀ j, s (e j) = sc j) (c : Fin (finrank ℚ F) → Finset (Fin a) → ℤ)
    (G : ℝ) (hG : 0 < G) (hc : ∀ i J, |(c i J : ℝ)| ≤ 2 * G) (b' : Fin (finrank ℚ F) → F)
    (hb : ∀ i j, Algebra.trace ℚ F (b' i * ((gen_element_of_index_schanuel_main_existence sc (c j) : 𝓞 F) : F)) = if i = j then 1 else 0)
    (hb' : ∀ i, house (b' i) * G ≤ 4) (h_weight_pos C height_bounds_and_homogenization Λ : ℝ) (lebesgue_cover : 0 < h_weight_pos) (hC : 0 ≤ C)
    (h_house_bound_6 : ∀ J, house ((subset_product_2 s ∅ J : 𝓞 F) : F) ≤ height_bounds_and_homogenization)
    (construction_bound : ∀ (Y : F →ₗ[ℚ] ℝ) (ξ : Finset (Fin r) → ℤ) (η : ℝ), 0 ≤ η → η ≤ h_weight_pos →
      (∀ J, |(ξ J : ℝ) - Y ((subset_product_2 s ∅ J : 𝓞 F) : F)| ≤ η) →
      ∃ h : F, integral_trace_condition_algebraic_number_theory_minkowski_2 (id : 𝓞 F → 𝓞 F) h ∧
        ∀ x : F, |Y x - (Algebra.trace ℚ F (h * x) : ℝ)| ≤ η * C * house x)
    (h_j_bound_5 : h_weight_pos * (1 + C * height_bounds_and_homogenization) < 1) (hKC : integer_approximation_from_rational_algebraic_number_theory_minkowski_3)
    (one_le_lambda : ((2 : ℝ) ^ r) ^ 2 / h_weight_pos ≤ Real.exp Λ) (rank_exp_bound : 8 * (finrank ℚ F : ℝ) ^ 2 ≤ Real.exp Λ) :
    integral_basis_property_algebraic_number_theory_minkowski s Λ := by
  classical
  set ω := RingOfIntegers.basis F with hω
  have h_divisibility_4 : ∀ (c : Finset (Fin r) → ℤ) i,
      ω.repr (gen_element_of_index_schanuel_main_existence s c) i = ∑ J, c J * ω.repr (subset_product_2 s ∅ J) i := by
    intro c i
    simp only [gen_element_of_index_schanuel_main_existence, evaluation_empty_set_product, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply,
      ← zsmul_eq_mul, map_zsmul, Finsupp.smul_apply, smul_eq_mul]
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ c : Finset (Fin r) → ℤ, (∀ i, ∑ J, c J * ω.repr (subset_product_2 s ∅ J) i = 0) →
      gen_element_of_index_schanuel_main_existence s c = 0 := by
    intro c h
    refine (LinearEquiv.map_eq_zero_iff ω.repr).1 (Finsupp.ext fun i => ?_)
    rw [h_divisibility_4, h i, Finsupp.coe_zero, Pi.zero_apply]
  have h_trace_formula_2 : ∀ (h : F) (c : Finset (Fin r) → ℤ), Algebra.trace ℚ F (h * ((gen_element_of_index_schanuel_main_existence s c : 𝓞 F) : F)) =
      ∑ J, (c J : ℚ) * Algebra.trace ℚ F (h * (subset_product_2 s ∅ J : 𝓞 F)) := by
    intro h c
    rw [eval_as_sum_elementary_sym, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [mul_left_comm, trace_int_mul]
  let denominator_bound_bound_expression_positivity : Finset (Fin r) ≃ Fin (2 ^ r) := Fintype.equivFinOfCardEq (by simp)
  let eι := Fintype.equivFin (Free.ChooseBasisIndex ℤ (𝓞 F))
  let M : Matrix (Fin (Fintype.card (Free.ChooseBasisIndex ℤ (𝓞 F)))) (Fin (2 ^ r)) ℤ :=
    Matrix.of fun i j => ω.repr (subset_product_2 s ∅ (denominator_bound_bound_expression_positivity.symm j)) (eι.symm i)
  have hmul : ∀ k : Fin (2 ^ r) → ℤ, M.mulVec k = 0 → gen_element_of_index_schanuel_main_existence s (k ∘ denominator_bound_bound_expression_positivity) = 0 := by
    intro k hk
    refine house_zero_eq_zero_house_function_and_theta_polynomials _ fun i => ?_
    have h1 := congrFun hk (eι i)
    simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply, Equiv.symm_apply_apply,
      Pi.zero_apply] at h1
    rw [← h1, ← Equiv.sum_comp denominator_bound_bound_expression_positivity]
    refine Finset.sum_congr rfl fun J _ => ?_
    simp [mul_comm]
  have hK := hKC (Fintype.card (Free.ChooseBasisIndex ℤ (𝓞 F))) (2 ^ r) M h_weight_pos lebesgue_cover (by
    intro ξ y h_intro_116 k hk
    obtain ⟨Y, hY⟩ := exists_linear_map_from_coordinates (fun i => y (eι i))
    have h_anti_commute : ∀ J, Y ((subset_product_2 s ∅ J : 𝓞 F) : F) = ∑ i', y i' * (M i' (denominator_bound_bound_expression_positivity J) : ℝ) := by
      intro J
      rw [hY, ← Equiv.sum_comp eι]
      simp [M, hω]
    obtain ⟨h, h_moving_indep_convergence, h_denom_bound_2⟩ := construction_bound Y (ξ ∘ denominator_bound_bound_expression_positivity) h_weight_pos lebesgue_cover.le le_rfl (fun J => by
      rw [h_anti_commute]; exact h_intro_116 (denominator_bound_bound_expression_positivity J))
    choose m hm using fun J => h_moving_indep_convergence (subset_product_2 s ∅ J)
    have heq : ∀ J, ξ (denominator_bound_bound_expression_positivity J) = m J := by
      intro J
      have h1 := h_denom_bound_2 ((subset_product_2 s ∅ J : 𝓞 F) : F)
      have h2 : |(ξ (denominator_bound_bound_expression_positivity J) : ℝ) - Y ((subset_product_2 s ∅ J : 𝓞 F) : F)| ≤ h_weight_pos := by
        rw [h_anti_commute]; exact h_intro_116 (denominator_bound_bound_expression_positivity J)
      have h3 : ((Algebra.trace ℚ F (h * ((subset_product_2 s ∅ J : 𝓞 F) : F)) : ℚ) : ℝ) = (m J : ℝ) := by
        have := hm J; simp only [id] at this; rw [this]; simp
      rw [h3] at h1
      have h4 : h_weight_pos * C * house ((subset_product_2 s ∅ J : 𝓞 F) : F) ≤ h_weight_pos * C * height_bounds_and_homogenization :=
        mul_le_mul_of_nonneg_left (h_house_bound_6 J) (by positivity)
      have h5 : |((ξ (denominator_bound_bound_expression_positivity J) - m J : ℤ) : ℝ)| < 1 := by
        push_cast
        calc |(ξ (denominator_bound_bound_expression_positivity J) : ℝ) - m J|
            = |((ξ (denominator_bound_bound_expression_positivity J) : ℝ) - Y ((subset_product_2 s ∅ J : 𝓞 F) : F)) +
                (Y ((subset_product_2 s ∅ J : 𝓞 F) : F) - m J)| := by ring_nf
          _ ≤ _ := abs_add_le _ _
          _ < 1 := by nlinarith
      have reduction_coordinate_height_dichotomy : |ξ (denominator_bound_bound_expression_positivity J) - m J| < 1 := by exact_mod_cast h5
      exact sub_eq_zero.1 (Int.abs_lt_one_iff.1 reduction_coordinate_height_dichotomy)
    have frame_derivative_formula := hmul k hk
    have ht := h_trace_formula_2 h (k ∘ denominator_bound_bound_expression_positivity)
    rw [frame_derivative_formula] at ht
    have h0 : ((0 : 𝓞 F) : F) = 0 := by simp
    rw [h0, mul_zero, map_zero] at ht
    have h7 : ((∑ J, m J * (k ∘ denominator_bound_bound_expression_positivity) J : ℤ) : ℚ) = 0 := by
      push_cast
      rw [ht]
      refine Finset.sum_congr rfl fun J _ => ?_
      have := hm J; simp only [id] at this; rw [this]; ring
    have z_sub_x_ne_zero : ∑ J, m J * (k ∘ denominator_bound_bound_expression_positivity) J = 0 := by exact_mod_cast h7
    rw [dotProduct, ← Equiv.sum_comp denominator_bound_bound_expression_positivity, ← z_sub_x_ne_zero]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [heq]; rfl)
  have box_extension_bound : ∀ x : Finset (Fin r) → ℝ, (∀ φ : F →+* ℂ,
      ∑ J, (x J : ℂ) * subset_product_2 (fun i => φ (s i)) ∅ J = 0) →
      ∃ c, gen_element_of_index_schanuel_main_existence s c = 0 ∧ ∀ J, |x J - c J| ≤ Real.exp Λ := by
    intro x hx
    obtain ⟨k, transition_matrix_existence, factorial_divisibility_preservation⟩ := hK (x ∘ denominator_bound_bound_expression_positivity.symm) (fun i => by
      have h1 := vanishing_implies_coordinate_zero s x hx (eι.symm i)
      rw [← h1, ← Equiv.sum_comp denominator_bound_bound_expression_positivity]
      refine Finset.sum_congr rfl fun J _ => ?_
      simp [M, mul_comm, hω])
    refine ⟨k ∘ denominator_bound_bound_expression_positivity, hmul k transition_matrix_existence, fun J => ?_⟩
    have h1 := factorial_divisibility_preservation (denominator_bound_bound_expression_positivity J)
    simp only [Function.comp_apply, Equiv.symm_apply_apply] at h1
    refine h1.trans (le_trans ?_ one_le_lambda)
    push_cast
    rfl
  have hvadd : ∀ c c' : Finset (Fin r) → ℤ, gen_element_of_index_schanuel_main_existence s (c + c') = gen_element_of_index_schanuel_main_existence s c + gen_element_of_index_schanuel_main_existence s c' := by
    intro c c'
    simp [gen_element_of_index_schanuel_main_existence, add_mul, Finset.sum_add_distrib]
  have h_normal_form : ∀ x : 𝓞 F, ∃ c, gen_element_of_index_schanuel_main_existence s c = x := by
    let V : (Finset (Fin r) → ℤ) →+ 𝓞 F :=
      { toFun := fun c => gen_element_of_index_schanuel_main_existence s c
        map_zero' := by simp [gen_element_of_index_schanuel_main_existence]
        map_add' := hvadd }
    intro x₀
    by_contra hno
    have hx₀ : x₀ ∉ V.range := fun ⟨c, hc⟩ => hno ⟨c, hc⟩
    obtain ⟨Y, h_witness_83, h_cone_fibration⟩ := separating_linear_map_mod_subgroup V.range x₀ hx₀
    have hmono : ∀ J, subset_product_2 s ∅ J ∈ V.range := fun J => ⟨Pi.single J 1, by
      simp [V, gen_element_of_index_schanuel_main_existence, Pi.single_apply]⟩
    choose ξ hξ using fun J => h_witness_83 _ (hmono J)
    obtain ⟨h, h_moving_indep_convergence, h_denom_bound_2⟩ := construction_bound Y ξ 0 le_rfl lebesgue_cover.le (fun J => by rw [hξ J]; simp)
    obtain ⟨m, hm⟩ := h_moving_indep_convergence x₀
    refine h_cone_fibration ⟨m, ?_⟩
    have h1 := h_denom_bound_2 (x₀ : F)
    rw [zero_mul, zero_mul] at h1
    have h2 := abs_nonpos_iff.1 h1
    simp only [id] at hm
    rw [hm] at h2
    push_cast at h2
    linarith
  refine ⟨fun x => ?_, box_extension_bound⟩
  let q : Fin (finrank ℚ F) → ℝ := fun i => ((Algebra.trace ℚ F (b' i * x) : ℚ) : ℝ)
  let P : Fin (finrank ℚ F) → Finset (Fin r) → ℝ :=
    fun i J => ∑ J', if J'.map e = J then (c i J' : ℝ) else 0
  let X : Finset (Fin r) → ℝ := fun J => ∑ i, q i * P i J
  have hPc : ∀ i J, ((P i J : ℝ) : ℂ) = ∑ J', if J'.map e = J then (c i J' : ℂ) else 0 := by
    intro i J
    simp only [P]
    push_cast
    refine Finset.sum_congr rfl fun J' _ => ?_
    split_ifs <;> simp
  have h_product_factorization : ∀ i (w : Finset (Fin r) → ℂ),
      ∑ J, ((P i J : ℝ) : ℂ) * w J = ∑ J', (c i J' : ℂ) * w (J'.map e) := by
    intro i w
    simp_rw [hPc, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun J' _ => ?_
    simp [ite_mul, Finset.sum_ite_eq]
  have h_subset_span : ∀ i J, |P i J| ≤ 2 * G := by
    intro i J
    by_cases left_kernel_of_one_minus_eps : ∃ J' : Finset (Fin a), J'.map e = J
    · obtain ⟨J', rfl⟩ := left_kernel_of_one_minus_eps
      have : P i (J'.map e) = c i J' := by
        simp only [P]
        rw [Finset.sum_eq_single J']
        · simp
        · intro h_approx_field _ kernel_nonzero; simp [Finset.map_inj, kernel_nonzero]
        · simp
      rw [this]; exact hc i J'
    · push_neg at left_kernel_of_one_minus_eps
      have : P i J = 0 := Finset.sum_eq_zero fun J' _ => by simp [left_kernel_of_one_minus_eps J']
      rw [this, abs_zero]; linarith
  obtain ⟨c₀, hc₀⟩ := h_normal_form x
  have h_subset_product_empty : ∀ (φ : F →+* ℂ) J, subset_product_2 (fun i => φ (s i)) ∅ J = φ ((subset_product_2 s ∅ J : 𝓞 F) : F) := by
    intro φ J; simp [evaluation_empty_set_product, map_prod]
  have hrel : ∀ φ : F →+* ℂ,
      ∑ J, (((X J - c₀ J : ℝ)) : ℂ) * subset_product_2 (fun i => φ (s i)) ∅ J = 0 := by
    intro φ
    simp_rw [h_subset_product_empty]
    push_cast
    simp_rw [sub_mul]
    rw [Finset.sum_sub_distrib, sub_eq_zero]
    have h1 : ∑ J, (c₀ J : ℂ) * φ ((subset_product_2 s ∅ J : 𝓞 F) : F) = φ (x : F) := by
      rw [← hc₀, eval_as_sum_elementary_sym, map_sum]; simp
    rw [h1]
    have h2 : ∀ i, ∑ J, (q i : ℂ) * (((P i J : ℝ) : ℂ) * φ ((subset_product_2 s ∅ J : 𝓞 F) : F)) =
        (q i : ℂ) * φ ((gen_element_of_index_schanuel_main_existence sc (c i) : 𝓞 F) : F) := by
      intro i
      rw [← Finset.mul_sum, h_product_factorization i (fun J => φ ((subset_product_2 s ∅ J : 𝓞 F) : F))]
      congr 1
      rw [eval_as_sum_elementary_sym, map_sum]
      refine Finset.sum_congr rfl fun J' _ => ?_
      rw [elementary_sym_embedding_compat s sc e orthogonal_bracket_yields_scalar]; simp
    have h3 : ∑ J, ((X J : ℝ) : ℂ) * φ ((subset_product_2 s ∅ J : 𝓞 F) : F) =
        ∑ i, (q i : ℂ) * φ ((gen_element_of_index_schanuel_main_existence sc (c i) : 𝓞 F) : F) := by
      simp only [X]
      push_cast
      simp_rw [Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => h2 i
    rw [h3]
    conv_rhs => rw [dual_basis_expansion_trace_dual_basis_house_bound hb (x : F)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Rat.smul_def, q]
  obtain ⟨c₁, c_one_ne_zero, hc₁⟩ := box_extension_bound (fun J => X J - c₀ J) hrel
  refine ⟨c₀ + c₁, by rw [hvadd, hc₀, c_one_ne_zero, add_zero], fun J => ?_⟩
  have hq : ∀ i, |q i| ≤ finrank ℚ F * (4 / G * house (x : F)) := by
    intro i
    have main_hypothesis_chain_two_unconditional : house (b' i) ≤ 4 / G := by rw [le_div_iff₀ hG]; exact hb' i
    refine (trace_bound_by_house _).trans (mul_le_mul_of_nonneg_left ((house_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right main_hypothesis_chain_two_unconditional (house_nonneg _))) (Nat.cast_nonneg _))
  have hX : |X J| ≤ Real.exp Λ * house (x : F) := by
    have hhx := house_nonneg (x : F)
    calc |X J| ≤ ∑ i, |q i * P i J| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin (finrank ℚ F), finrank ℚ F * (4 / G * house (x : F)) * (2 * G) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [abs_mul]
          exact mul_le_mul (hq i) (h_subset_span i J) (abs_nonneg _) (by positivity)
      _ = 8 * (finrank ℚ F : ℝ) ^ 2 * house (x : F) := by
          simp [Finset.card_univ]; field_simp; ring
      _ ≤ Real.exp Λ * house (x : F) := mul_le_mul_of_nonneg_right rank_exp_bound hhx
  have h1 := hc₁ J
  simp only [Pi.add_apply, Int.cast_add]
  calc |(c₀ J : ℝ) + c₁ J| = |X J - (X J - c₀ J - c₁ J)| := by ring_nf
    _ ≤ |X J| + |X J - c₀ J - c₁ J| := abs_sub _ _
    _ ≤ Real.exp Λ * house (x : F) + Real.exp Λ := add_le_add hX h1
    _ = Real.exp Λ * (1 + house (x : F)) := by ring

theorem monomial_multiplicative {r : ℕ} (s : Fin r → 𝓞 F) {A B : Finset (Fin r)} (hAB : Disjoint A B) :
    ((subset_product_2 s ∅ (A ∪ B) : 𝓞 F) : F) = ((subset_product_2 s ∅ A : 𝓞 F) : F) * ((subset_product_2 s ∅ B : 𝓞 F) : F) := by
  simp [evaluation_empty_set_product, Finset.prod_union hAB]

theorem house_bound_linear_combination_trace_dual_basis_house_bound {r : ℕ} (t : Fin r → 𝓞 F) (c : Finset (Fin r) → ℤ) :
    house ((gen_element_of_index_schanuel_main_existence t c : 𝓞 F) : F) ≤ ∑ J, |(c J : ℝ)| * house ((subset_product_2 t ∅ J : 𝓞 F) : F) := by
  rw [eval_as_sum_elementary_sym]
  refine (house_sum_le_sum_house _ _).trans (Finset.sum_le_sum fun J _ => ?_)
  refine (house_mul_le _ _).trans ?_
  rw [house_intCast, Int.cast_abs]

theorem trace_approximation_error_bound {r a₁ a₃ a₄ : ℕ} (s : Fin r → 𝓞 F)
    (sc : Fin a₁ → 𝓞 F) (e₁ : Fin a₁ ↪ Fin r) (h_section_eq : ∀ j, s (e₁ j) = sc j)
    (fin_measurable : Fin a₃ → 𝓞 F) (e₃ : Fin a₃ ↪ Fin r) (h_s_eq_fin_measurable : ∀ j, s (e₃ j) = fin_measurable j)
    (sc_inv_lam_pow_c : Fin a₄ → 𝓞 F) (e₄ : Fin a₄ ↪ Fin r) (h_s_eq : ∀ j, s (e₄ j) = sc_inv_lam_pow_c j)
    (hdisj : ∀ i j, e₁ i ≠ e₄ j) (c : Fin (finrank ℚ F) → Finset (Fin a₁) → ℤ) (G : ℝ)
    (hG : 0 < G) (hc : ∀ i J, |(c i J : ℝ)| ≤ 2 * G) (b' : Fin (finrank ℚ F) → F)
    (hb : ∀ i j, Algebra.trace ℚ F (b' i * ((gen_element_of_index_schanuel_main_existence sc (c j) : 𝓞 F) : F)) = if i = j then 1 else 0)
    (b_is_homogeneous : ∀ i, house ((gen_element_of_index_schanuel_main_existence sc (c i) : 𝓞 F) : F) ≤ 2 * G)
    (h : F) (hh : integral_trace_condition_algebraic_number_theory_minkowski_2 (fun i => gen_element_of_index_schanuel_main_existence sc (c i)) h) (ξ : Finset (Fin r) → ℤ) (η : ℝ)
    (hξ : ∀ J, |((Algebra.trace ℚ F (h * (subset_product_2 s ∅ J : 𝓞 F)) : ℚ) : ℝ) - ξ J| ≤ η)
    (a : 𝓞 F) (ε : ℝ) (homogeneous_degree_2 : approximation_by_integral_element_algebraic_number_theory_minkowski_2 (id : 𝓞 F → 𝓞 F) ((a : F) * h) ε) (algebraic_dependence_decomposition number_theoretic_transfer compatible_homomorphism_data : ℝ)
    (hfin : ∀ x : 𝓞 F, ∃ cf, a ∣ x - gen_element_of_index_schanuel_main_existence fin_measurable cf ∧ ∀ J, |(cf J : ℝ)| ≤ algebraic_dependence_decomposition)
    (hHT : ∀ J, house ((subset_product_2 fin_measurable ∅ J : 𝓞 F) : F) ≤ number_theoretic_transfer)
    (hinf : ∀ x : 𝓞 F, ∃ (ci : Fin (finrank ℚ F) → Finset (Fin a₄) → ℤ) (x₁ : 𝓞 F),
      a * x = ∑ i, gen_element_of_index_schanuel_main_existence sc_inv_lam_pow_c (ci i) * gen_element_of_index_schanuel_main_existence sc (c i) + a * x₁ ∧ house (x₁ : F) ≤ compatible_homomorphism_data ∧
      ∀ i J, |(ci i J : ℝ)| ≤ compatible_homomorphism_data * (1 + house ((a * x : 𝓞 F) : F)))
    (x : 𝓞 F) : ∃ m : ℤ, |((Algebra.trace ℚ F (h * x) : ℚ) : ℝ) - m| ≤
      2 ^ a₃ * algebraic_dependence_decomposition * η + finrank ℚ F * 2 ^ a₄ *
        (compatible_homomorphism_data * (1 + (finrank ℚ F * (2 * G) + 2 ^ a₃ * algebraic_dependence_decomposition * number_theoretic_transfer))) * 2 ^ a₁ * (2 * G) * η +
      finrank ℚ F * ε * compatible_homomorphism_data := by
  classical
  have hη : 0 ≤ η := (abs_nonneg _).trans (hξ ∅)
  have h_fiber_eq : 0 ≤ compatible_homomorphism_data := by
    obtain ⟨_, x₁, _, hx₁, _⟩ := hinf 0
    exact (house_nonneg _).trans hx₁
  have hBf : 0 ≤ algebraic_dependence_decomposition := by
    obtain ⟨cf, _, hcf⟩ := hfin 0
    exact (abs_nonneg _).trans (hcf ∅)
  have h_transfer_nonneg : 0 ≤ number_theoretic_transfer := (house_nonneg _).trans (hHT ∅)
  let q : Fin (finrank ℚ F) → ℚ := fun i => Algebra.trace ℚ F (b' i * (x : F))
  let x' : 𝓞 F := x - ∑ i, ⌊q i⌋ • gen_element_of_index_schanuel_main_existence sc (c i)
  have h_x_decomposition_2 : ((x' : 𝓞 F) : F) = (x : F) - ∑ i, ((⌊q i⌋ : ℤ) : ℚ) • ((gen_element_of_index_schanuel_main_existence sc (c i) : 𝓞 F) : F) := by
    simp [x', Rat.smul_def]
  have x_prime_expansion : ((x' : 𝓞 F) : F) = ∑ i, (q i - ⌊q i⌋ : ℚ) • ((gen_element_of_index_schanuel_main_existence sc (c i) : 𝓞 F) : F) := by
    rw [h_x_decomposition_2]
    conv_lhs => enter [1]; rw [dual_basis_expansion_trace_dual_basis_house_bound hb (x : F)]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => (sub_smul _ _ _).symm
  have h_log_height_eq_4 : house ((x' : 𝓞 F) : F) ≤ finrank ℚ F * (2 * G) := by
    rw [x_prime_expansion]
    refine (house_sum_le_sum_house _ _).trans ?_
    calc ∑ i, house ((q i - ⌊q i⌋ : ℚ) • ((gen_element_of_index_schanuel_main_existence sc (c i) : 𝓞 F) : F))
        ≤ ∑ _i : Fin (finrank ℚ F), 2 * G := by
          refine Finset.sum_le_sum fun i _ => (house_smul_bound _ _).trans ?_
          have h0 : (q i - ⌊q i⌋ : ℚ) = Int.fract (q i) := rfl
          have h1 : |((q i - ⌊q i⌋ : ℚ) : ℝ)| ≤ 1 := by
            rw [h0, abs_le]
            constructor
            · have : (0 : ℝ) ≤ ((Int.fract (q i) : ℚ) : ℝ) := Rat.cast_nonneg.2 (Int.fract_nonneg _)
              linarith
            · exact_mod_cast (Int.fract_lt_one (q i)).le
          calc |((q i - ⌊q i⌋ : ℚ) : ℝ)| * house ((gen_element_of_index_schanuel_main_existence sc (c i) : 𝓞 F) : F) ≤ 1 * (2 * G) :=
                mul_le_mul h1 (b_is_homogeneous i) (house_nonneg _) zero_le_one
            _ = 2 * G := one_mul _
      _ = finrank ℚ F * (2 * G) := by simp [Finset.card_univ]
  choose n hn using hh
  have h_trace_eq_3 : ((Algebra.trace ℚ F (h * x) : ℚ) : ℝ) =
      ((∑ i, ⌊q i⌋ * n i : ℤ) : ℝ) + ((Algebra.trace ℚ F (h * (x' : F)) : ℚ) : ℝ) := by
    have : (x : F) = (x' : F) + ∑ i, ((⌊q i⌋ : ℤ) : F) * ((gen_element_of_index_schanuel_main_existence sc (c i) : 𝓞 F) : F) := by
      rw [h_x_decomposition_2]; simp [Rat.smul_def]
    rw [this, mul_add, map_add, Finset.mul_sum, map_sum]
    push_cast
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_left_comm, trace_int_mul, hn i]
    push_cast; ring
  obtain ⟨cf, ⟨z, hz⟩, hcf⟩ := hfin x'
  obtain ⟨ci, z₁, hz₁, h_inf, hci⟩ := hinf z
  obtain ⟨δ, hδ, h_delta_witness⟩ := homogeneous_degree_2
  have h_tensor_table_evaluate : house ((gen_element_of_index_schanuel_main_existence fin_measurable cf : 𝓞 F) : F) ≤ 2 ^ a₃ * algebraic_dependence_decomposition * number_theoretic_transfer := by
    refine (house_bound_linear_combination_trace_dual_basis_house_bound fin_measurable cf).trans ?_
    calc ∑ J, |(cf J : ℝ)| * house ((subset_product_2 fin_measurable ∅ J : 𝓞 F) : F) ≤ ∑ _J : Finset (Fin a₃), algebraic_dependence_decomposition * number_theoretic_transfer :=
          Finset.sum_le_sum fun J _ => mul_le_mul (hcf J) (hHT J) (house_nonneg _) hBf
      _ = 2 ^ a₃ * algebraic_dependence_decomposition * number_theoretic_transfer := by simp [Finset.card_univ]; ring
  have h_z_prop : house ((a * z : 𝓞 F) : F) ≤ finrank ℚ F * (2 * G) + 2 ^ a₃ * algebraic_dependence_decomposition * number_theoretic_transfer := by
    rw [← hz]
    have e1 : ((x' - gen_element_of_index_schanuel_main_existence fin_measurable cf : 𝓞 F) : F) = (x' : F) + ((-1 : ℤ) : F) * ((gen_element_of_index_schanuel_main_existence fin_measurable cf : 𝓞 F) : F) := by
      push_cast; ring
    rw [e1]
    refine (house_add_le _ _).trans (add_le_add h_log_height_eq_4 ?_)
    refine (house_mul_le _ _).trans ?_
    rw [house_intCast]
    simpa using h_tensor_table_evaluate
  set composite_weight := compatible_homomorphism_data * (1 + (finrank ℚ F * (2 * G) + 2 ^ a₃ * algebraic_dependence_decomposition * number_theoretic_transfer)) with w_scaled_expr
  have ci_bound : ∀ i J, |(ci i J : ℝ)| ≤ composite_weight := fun i J =>
    (hci i J).trans (mul_le_mul_of_nonneg_left (by linarith) h_fiber_eq)
  have h_abs_nonneg : 0 ≤ composite_weight := (abs_nonneg _).trans (ci_bound ⟨0, Module.finrank_pos⟩ ∅)
  have x_prime_exists : x' = gen_element_of_index_schanuel_main_existence fin_measurable cf + (∑ i, gen_element_of_index_schanuel_main_existence sc_inv_lam_pow_c (ci i) * gen_element_of_index_schanuel_main_existence sc (c i) + a * z₁) := by
    rw [← hz₁, ← hz]; ring
  have analytic_approx : ((gen_element_of_index_schanuel_main_existence fin_measurable cf : 𝓞 F) : F) = ∑ J, (cf J : F) * ((subset_product_2 s ∅ (J.map e₃) : 𝓞 F) : F) := by
    rw [eval_as_sum_elementary_sym]
    simp_rw [elementary_sym_embedding_compat s fin_measurable e₃ h_s_eq_fin_measurable]
  have iterated_tower_bounds_2 : ((∑ i, gen_element_of_index_schanuel_main_existence sc_inv_lam_pow_c (ci i) * gen_element_of_index_schanuel_main_existence sc (c i) : 𝓞 F) : F) =
      ∑ k : Fin (finrank ℚ F) × Finset (Fin a₄) × Finset (Fin a₁),
        ((ci k.1 k.2.1 * c k.1 k.2.2 : ℤ) : F) * ((subset_product_2 s ∅ (k.2.1.map e₄ ∪ k.2.2.map e₁) : 𝓞 F) : F) := by
    rw [RingOfIntegers.coe_eq_algebraMap, map_sum]
    simp only [map_mul, ← RingOfIntegers.coe_eq_algebraMap, Int.cast_mul]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_prod_type, eval_as_sum_elementary_sym, eval_as_sum_elementary_sym, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun J' _ => ?_
    have hd : Disjoint (J.map e₄) (J'.map e₁) := by
      rw [Finset.disjoint_left]
      simp only [Finset.mem_map]
      rintro _ ⟨j, _, rfl⟩ ⟨j', _, hj'⟩
      exact hdisj j' j hj'
    rw [monomial_multiplicative s hd, elementary_sym_embedding_compat s sc_inv_lam_pow_c e₄ h_s_eq, elementary_sym_embedding_compat s sc e₁ h_section_eq]
    ring
  obtain ⟨implication_chain_7, m_ge_three⟩ := hδ z₁
  simp only [id] at m_ge_three
  have weighted_finsupp_sum_def := trace_linear_combination_error s h ξ η hξ cf (fun J => J.map e₃)
  have E2 := trace_linear_combination_error s h ξ η hξ (fun k : Fin (finrank ℚ F) × Finset (Fin a₄) × Finset (Fin a₁) =>
    ci k.1 k.2.1 * c k.1 k.2.2) (fun k => k.2.1.map e₄ ∪ k.2.2.map e₁)
  rw [← analytic_approx] at weighted_finsupp_sum_def
  rw [← iterated_tower_bounds_2] at E2
  have lie_adjugation_intertwining : |((Algebra.trace ℚ F (((a : F) * h - δ) * (z₁ : F)) : ℚ) : ℝ)| ≤ finrank ℚ F * ε * compatible_homomorphism_data := by
    refine (trace_bound_by_house _).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ((house_mul_le _ _).trans ?_) (Nat.cast_nonneg _)
    exact mul_le_mul h_delta_witness h_inf (house_nonneg _) ((house_nonneg _).trans h_delta_witness)
  have hS1 : ∑ J, |(cf J : ℝ)| ≤ 2 ^ a₃ * algebraic_dependence_decomposition := by
    calc ∑ J, |(cf J : ℝ)| ≤ ∑ _J : Finset (Fin a₃), algebraic_dependence_decomposition := Finset.sum_le_sum fun J _ => hcf J
      _ = 2 ^ a₃ * algebraic_dependence_decomposition := by simp [Finset.card_univ]
  have hS2 : ∑ k : Fin (finrank ℚ F) × Finset (Fin a₄) × Finset (Fin a₁),
      |((ci k.1 k.2.1 * c k.1 k.2.2 : ℤ) : ℝ)| ≤ finrank ℚ F * 2 ^ a₄ * composite_weight * 2 ^ a₁ * (2 * G) := by
    calc _ ≤ ∑ _k : Fin (finrank ℚ F) × Finset (Fin a₄) × Finset (Fin a₁), composite_weight * (2 * G) := by
          refine Finset.sum_le_sum fun k _ => ?_
          push_cast
          rw [abs_mul]
          exact mul_le_mul (ci_bound _ _) (hc _ _) (abs_nonneg _) h_abs_nonneg
      _ = _ := by simp [Finset.card_univ]; ring
  have h_trace_eq_rank : ((Algebra.trace ℚ F (h * (x' : F)) : ℚ) : ℝ) =
      ((Algebra.trace ℚ F (h * ((gen_element_of_index_schanuel_main_existence fin_measurable cf : 𝓞 F) : F)) : ℚ) : ℝ) +
      ((Algebra.trace ℚ F (h * ((∑ i, gen_element_of_index_schanuel_main_existence sc_inv_lam_pow_c (ci i) * gen_element_of_index_schanuel_main_existence sc (c i) : 𝓞 F) : F)) : ℚ) : ℝ) +
      (((Algebra.trace ℚ F (δ * (z₁ : F)) : ℚ) : ℝ) +
        ((Algebra.trace ℚ F (((a : F) * h - δ) * (z₁ : F)) : ℚ) : ℝ)) := by
    rw [x_prime_exists]
    push_cast
    rw [← Rat.cast_add, ← Rat.cast_add, ← Rat.cast_add, ← map_add, ← map_add, ← map_add]
    congr 2
    ring
  refine ⟨(∑ i, ⌊q i⌋ * n i) + (∑ J, cf J * ξ (J.map e₃)) +
    (∑ k : Fin (finrank ℚ F) × Finset (Fin a₄) × Finset (Fin a₁),
      ci k.1 k.2.1 * c k.1 k.2.2 * ξ (k.2.1.map e₄ ∪ k.2.2.map e₁)) + implication_chain_7, ?_⟩
  rw [h_trace_eq_3, h_trace_eq_rank, m_ge_three]
  have eq : ((∑ i, ⌊q i⌋ * n i : ℤ) : ℝ) +
      (((Algebra.trace ℚ F (h * ((gen_element_of_index_schanuel_main_existence fin_measurable cf : 𝓞 F) : F)) : ℚ) : ℝ) +
      ((Algebra.trace ℚ F (h * ((∑ i, gen_element_of_index_schanuel_main_existence sc_inv_lam_pow_c (ci i) * gen_element_of_index_schanuel_main_existence sc (c i) : 𝓞 F) : F)) : ℚ) : ℝ) +
      ((((implication_chain_7 : ℤ) : ℚ) : ℝ) + ((Algebra.trace ℚ F (((a : F) * h - δ) * (z₁ : F)) : ℚ) : ℝ))) -
      ((((∑ i, ⌊q i⌋ * n i) + (∑ J, cf J * ξ (J.map e₃)) +
        (∑ k : Fin (finrank ℚ F) × Finset (Fin a₄) × Finset (Fin a₁),
          ci k.1 k.2.1 * c k.1 k.2.2 * ξ (k.2.1.map e₄ ∪ k.2.2.map e₁)) + implication_chain_7 : ℤ)) : ℝ) =
      (((Algebra.trace ℚ F (h * ((gen_element_of_index_schanuel_main_existence fin_measurable cf : 𝓞 F) : F)) : ℚ) : ℝ) -
        ((∑ J, cf J * ξ (J.map e₃) : ℤ) : ℝ)) +
      (((Algebra.trace ℚ F (h * ((∑ i, gen_element_of_index_schanuel_main_existence sc_inv_lam_pow_c (ci i) * gen_element_of_index_schanuel_main_existence sc (c i) : 𝓞 F) : F)) : ℚ) : ℝ) -
        ((∑ k : Fin (finrank ℚ F) × Finset (Fin a₄) × Finset (Fin a₁),
          ci k.1 k.2.1 * c k.1 k.2.2 * ξ (k.2.1.map e₄ ∪ k.2.2.map e₁) : ℤ) : ℝ)) +
      ((Algebra.trace ℚ F (((a : F) * h - δ) * (z₁ : F)) : ℚ) : ℝ) := by
    push_cast; ring
  rw [eq]
  refine (abs_add_three _ _ _).trans ?_
  have := mul_le_mul_of_nonneg_right hS1 hη
  have := mul_le_mul_of_nonneg_right hS2 hη
  linarith

end bounded_height_framework.algebraic_number_theory_minkowski.trace_dual_basis_house_bound
