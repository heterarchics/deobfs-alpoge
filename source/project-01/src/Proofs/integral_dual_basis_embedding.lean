import Proofs.hermitian_form_bounds
import Proofs.gl_reduction_positive_definite

namespace matrix_quadratic_forms_2

open Module Matrix NumberField NumberField.ComplexEmbedding Complex

section
variable {L : Type} [Field L] [NumberField L] {d : ℕ}

open Classical in
private structure dual_basis_integral_pair (δ ω : Fin d → L) : Prop where
  integral : ∀ j, IsIntegral ℤ (ω j)
  dual : ∀ j y, IsIntegral ℤ y → ∃ z : ℤ, Algebra.trace ℚ L (δ j * y) = z
  sum_eq : ∀ φ ψ : L →+* ℂ, ∑ j, φ (ω j) * ψ (δ j) = if φ = ψ then 1 else 0

private theorem trace_eq_sum_embeddings_2 (x : L) : (Algebra.trace ℚ L x : ℂ) = ∑ φ : L →+* ℂ, φ x := by
  rw [← eq_ratCast (algebraMap ℚ ℂ), trace_eq_sum_embeddings]
  exact (Fintype.sum_equiv (RingHom.equivRatAlgHom L ℂ) _ _ fun _ => rfl).symm

private theorem exists_integral_dual_basis_matrix_quadratic_forms : ∃ δ ω : Fin (finrank ℚ L) → L, dual_basis_integral_pair δ ω := by
  classical
  let e := (integralBasis L).indexEquiv (finBasis ℚ L)
  let b := (integralBasis L).reindex e
  refine ⟨b.traceDual, b, fun j => ?_, fun j y hy => ?_, fun φ ψ => ?_⟩
  · simp only [b, Basis.reindex_apply, integralBasis_apply]
    exact RingOfIntegers.isIntegral_coe _
  · have : y ∈ Submodule.span ℤ (Set.range b) := by
      simp only [b, Basis.range_reindex]
      exact (mem_span_integralBasis L).2 ⟨⟨y, hy⟩, rfl⟩
    obtain ⟨n, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 this
    refine ⟨n j, ?_⟩
    simp [Finset.mul_sum, Basis.trace_traceDual_mul, -zsmul_eq_mul]
  · have h : (of fun j (φ : L →+* ℂ) => φ (b.traceDual j)) * (of fun (φ : L →+* ℂ) j => φ (b j)) = 1 := by
      ext i j
      simp only [mul_apply, of_apply, ← map_mul, ← trace_eq_sum_embeddings_2, Basis.trace_traceDual_mul, one_apply, eq_comm (a := i)]
      split_ifs <;> simp
    rw [mul_eq_one_comm_of_card_eq _ _ _ (by simp [Embeddings.card])] at h
    simpa [mul_apply, one_apply] using congrFun₂ h φ ψ

private theorem trace_integrality_of_integer_combination {δ : Fin d → L} (h : ∀ j y, IsIntegral ℤ y → ∃ z : ℤ, Algebra.trace ℚ L (δ j * y) = z)
    (n : Fin d → ℤ) (y : L) (hy : IsIntegral ℤ y) : ∃ z : ℤ, Algebra.trace ℚ L ((∑ j, n j • δ j) * y) = z := by
  choose z hz using fun j => h j y hy
  refine ⟨∑ j, n j * z j, ?_⟩
  simp only [Finset.sum_mul, smul_mul_assoc, map_sum, map_zsmul, hz]
  simp

private theorem dual_basis_integral_pair.change {δ ω : Fin d → L} (h : dual_basis_integral_pair δ ω) (U : GL (Fin d) ℤ) :
    dual_basis_integral_pair (fun j => ∑ a, (U⁻¹).1 j a • δ a) fun j => ∑ a, U.1 a j • ω a := by
  classical
  refine ⟨fun j => IsIntegral.sum _ fun a _ => (h.integral a).zsmul _, fun j => trace_integrality_of_integer_combination h.dual _,
    fun φ ψ => ?_⟩
  have hU : U.1.map (Int.cast : ℤ → ℂ) * (U⁻¹).1.map (Int.cast : ℤ → ℂ) = 1 := by
    refine (Matrix.map_mul (f := Int.castRingHom ℂ)).symm.trans ?_
    rw [Units.mul_inv]
    simp
  have : (fun a => φ (ω a)) ᵥ* U.1.map (Int.cast : ℤ → ℂ) ⬝ᵥ (U⁻¹).1.map (Int.cast : ℤ → ℂ) *ᵥ (fun a => ψ (δ a)) =
      (fun a => φ (ω a)) ⬝ᵥ fun a => ψ (δ a) := by
    rw [← dotProduct_mulVec, mulVec_mulVec, hU, one_mulVec]
  rw [← h.sum_eq]
  refine Eq.trans ?_ this
  simp [dotProduct, vecMul, mulVec, mul_comm]

private def embedding_real_matrix (ω : Fin d → L) : Matrix ((L →+* ℂ) ⊕ (L →+* ℂ)) (Fin d) ℝ :=
  of fun s j => s.elim (fun φ => (φ (ω j)).re) fun φ => (φ (ω j)).im

private theorem quadratic_form_equals_embedding_norm_sum (ω : Fin d → L) (x : Fin d → ℝ) :
    x ⬝ᵥ ((embedding_real_matrix ω)ᵀ * embedding_real_matrix ω) *ᵥ x = ∑ φ : L →+* ℂ, ‖∑ j, φ (ω j) * x j‖ ^ 2 := by
  rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  simp [dotProduct, mulVec, embedding_real_matrix, Complex.sq_norm, normSq_apply, Finset.sum_add_distrib]

private theorem dual_basis_integral_pair.positive_definite_from_kernel {δ ω : Fin d → L} (h : dual_basis_integral_pair δ ω) (hd : d = finrank ℚ L) :
    ((embedding_real_matrix ω)ᵀ * embedding_real_matrix ω).PosDef := by
  classical
  have h1 : (of fun (φ : L →+* ℂ) j => φ (ω j)) * (of fun j (φ : L →+* ℂ) => φ (δ j)) = 1 := by
    ext φ ψ
    simpa [mul_apply, one_apply] using h.sum_eq φ ψ
  rw [mul_eq_one_comm_of_card_eq _ _ _ (by simp [Embeddings.card, hd])] at h1
  refine PosDef.conjTranspose_mul_self (embedding_real_matrix ω) ?_
  refine (injective_iff_map_eq_zero (embedding_real_matrix ω).mulVecLin).2 fun x hx => ?_
  have h2 : (of fun (φ : L →+* ℂ) j => φ (ω j)) *ᵥ (fun j => (x j : ℂ)) = 0 := by
    funext φ
    apply Complex.ext
    · simpa [embedding_real_matrix, mulVec, dotProduct] using congrFun hx (.inl φ)
    · simpa [embedding_real_matrix, mulVec, dotProduct] using congrFun hx (.inr φ)
  have h3 := congrArg ((of fun j (φ : L →+* ℂ) => φ (δ j)) *ᵥ ·) h2
  simp only [mulVec_mulVec, h1, one_mulVec, mulVec_zero] at h3
  funext j
  simpa using congrFun h3 j

private theorem gram_matrix_gl_action_equiv (ω : Fin d → L) (U : GL (Fin d) ℤ) :
    gl_transform U ((embedding_real_matrix ω)ᵀ * embedding_real_matrix ω) =
      (embedding_real_matrix fun j => ∑ a, U.1 a j • ω a)ᵀ * embedding_real_matrix fun j => ∑ a, U.1 a j • ω a := by
  have : (embedding_real_matrix fun j => ∑ a, U.1 a j • ω a) = embedding_real_matrix ω * U.1.map (Int.cast : ℤ → ℝ) := by
    ext (φ | φ) j <;> simp [embedding_real_matrix, mul_apply, mul_comm]
  rw [this, gl_transform, transpose_mul]
  simp only [Matrix.mul_assoc]

private theorem dual_basis_integral_pair.sq_le_two_pow_approximation_growth_bounds {δ ω : Fin d → L} (h : dual_basis_integral_pair δ ω)
    (pos : ((embedding_real_matrix ω)ᵀ * embedding_real_matrix ω).PosDef) (red : reduced_form_condition ((embedding_real_matrix ω)ᵀ * embedding_real_matrix ω))
    (ψ : L →+* ℂ) {x : Fin d → ℝ} {s : ℂ} (hs : ‖s‖ = 1 / 2)
    (hx : ∀ j, (x j : ℂ) = s * ψ (δ j) + (starRingEnd ℂ) s * conjugate ψ (δ j)) (j : Fin d) :
    x j ^ 2 ≤ (d + 1).factorial := by
  classical
  have diag (i : Fin d) : ((embedding_real_matrix ω)ᵀ * embedding_real_matrix ω) i i = ∑ φ : L →+* ℂ, ‖φ (ω i)‖ ^ 2 := by
    simp [mul_apply, embedding_real_matrix, Complex.sq_norm, normSq_apply, Finset.sum_add_distrib]
  have one : 1 ≤ ((embedding_real_matrix ω)ᵀ * embedding_real_matrix ω) j j := by
    have ne : (⟨ω j, h.integral j⟩ : 𝓞 L) ≠ 0 := fun e => by
      have e' : ω j = 0 := congrArg Subtype.val e
      simpa [diag, e'] using pos.diag_pos (i := j)
    obtain ⟨φ, hφ⟩ := exists_conjugate_one_le_norm ne
    rw [diag]
    exact (one_le_pow₀ hφ).trans
      (Finset.single_le_sum (f := fun φ : L →+* ℂ => ‖φ (ω j)‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ φ))
  have term (φ : L →+* ℂ) : ‖∑ i, φ (ω i) * x i‖ ^ 2 ≤
      (if φ = ψ then 1 / 2 else 0) + if φ = conjugate ψ then 1 / 2 else 0 := by
    have e : ∑ i, φ (ω i) * x i =
        s * (if φ = ψ then 1 else 0) + (starRingEnd ℂ) s * if φ = conjugate ψ then 1 else 0 := by
      simp only [hx, ← h.sum_eq, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have := norm_add_le (s * if φ = ψ then 1 else 0) ((starRingEnd ℂ) s * if φ = conjugate ψ then 1 else 0)
    rw [← e, norm_mul, norm_mul, norm_conj, hs] at this
    refine (pow_le_pow_left₀ (norm_nonneg _) this 2).trans ?_
    split_ifs <;> norm_num
  have form := red.form x
  rw [quadratic_form_equals_embedding_norm_sum] at form
  have sum : ∑ φ : L →+* ℂ, ‖∑ i, φ (ω i) * x i‖ ^ 2 ≤ 1 :=
    (Finset.sum_le_sum fun φ _ => term φ).trans (by norm_num [Finset.sum_add_distrib])
  calc x j ^ 2 ≤ ((embedding_real_matrix ω)ᵀ * embedding_real_matrix ω) j j * x j ^ 2 := le_mul_of_one_le_left (sq_nonneg _) one
    _ ≤ _ := Finset.single_le_sum (f := fun i => ((embedding_real_matrix ω)ᵀ * embedding_real_matrix ω) i i * x i ^ 2)
        (fun i _ => mul_nonneg pos.diag_pos.le (sq_nonneg _)) (Finset.mem_univ j)
    _ ≤ _ := form
    _ ≤ _ := mul_le_of_le_one_right (Nat.cast_nonneg _) sum

private theorem exists_nnreal_scaled_below : ∃ δ ω : Fin (finrank ℚ L) → L, dual_basis_integral_pair δ ω ∧
    ∀ (ψ : L →+* ℂ) j, ‖ψ (δ j)‖ ≤ (finrank ℚ L + 1).factorial := by
  obtain ⟨δ, ω, h⟩ := exists_integral_dual_basis_matrix_quadratic_forms (L := L)
  obtain ⟨U, hU⟩ := exists_gl_positive_definite_property (h.positive_definite_from_kernel rfl)
  rw [gram_matrix_gl_action_equiv] at hU
  have h' := h.change U
  generalize (fun j => ∑ a, (U⁻¹).1 j a • δ a) = δ' at h'
  refine ⟨δ', _, h', fun ψ j => ?_⟩
  have re := h'.sq_le_two_pow_approximation_growth_bounds (h'.positive_definite_from_kernel rfl) hU ψ (x := fun j => (ψ (δ' j)).re) (s := 1 / 2) (by simp)
    (fun j => by simp [re_eq_add_conj, map_ofNat]; ring) j
  have im := h'.sq_le_two_pow_approximation_growth_bounds (h'.positive_definite_from_kernel rfl) hU ψ (x := fun j => (ψ (δ' j)).im) (s := -I / 2) (by simp)
    (fun j => by apply Complex.ext <;> simp [map_ofNat] <;> ring) j
  have two : (2 : ℝ) ≤ (finrank ℚ L + 1).factorial := by
    exact_mod_cast (Nat.succ_le_succ (finrank_pos (R := ℚ) (M := L))).trans (Nat.self_le_factorial _)
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [Complex.sq_norm, normSq_apply]
  nlinarith

open Classical in
private theorem dual_basis_integral_pair.approximation_by_integral_element_gaussian_theta_transformations {δ ω : Fin d → L} (h : dual_basis_integral_pair δ ω) {K : ℝ}
    (hK : ∀ (ψ : L →+* ℂ) j, ‖ψ (δ j)‖ ≤ K) (s : ℂ) (χ : L →+* ℂ) : ∃ n : Fin d → ℤ, ∀ ψ : L →+* ℂ,
      ‖ψ (∑ j, n j • δ j) - (s * (if χ = ψ then 1 else 0) + (starRingEnd ℂ) s * if conjugate χ = ψ then 1 else 0)‖ ≤
        d * K / 2 := by
  refine ⟨fun j => round (2 * (s * χ (ω j)).re), fun ψ => ?_⟩
  have e : ψ (∑ j, round (2 * (s * χ (ω j)).re) • δ j) -
      (s * (if χ = ψ then 1 else 0) + (starRingEnd ℂ) s * if conjugate χ = ψ then 1 else 0) =
      -∑ j, ((2 * (s * χ (ω j)).re - round (2 * (s * χ (ω j)).re) : ℝ) : ℂ) * ψ (δ j) := by
    simp only [← h.sum_eq, Finset.mul_sum, map_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_neg_distrib, map_zsmul, conjugate_coe_eq]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ofReal_sub, ← add_conj, map_mul, zsmul_eq_mul, ofReal_intCast]
    ring
  rw [e, norm_neg]
  refine (norm_sum_le_of_le (n := fun _ => 1 / 2 * K) _ fun j _ => ?_).trans (by simp; linarith)
  rw [norm_mul, norm_real, Real.norm_eq_abs]
  exact mul_le_mul (abs_sub_round _) (hK ψ j) (norm_nonneg _) (by norm_num)

end

private theorem exists_solution_of_nonzero {E : Type} [Fintype E] [DecidableEq E] {c : E → E} (hc : Function.Involutive c)
    {B : Matrix E E ℂ} {T r : ℝ} (hr : 0 ≤ r) (hT : 2 * (Fintype.card E * r) + 1 ≤ T)
    (of_target : ∀ χ ψ, ‖B χ ψ - (T * ((1 + I) / 2) * (if χ = ψ then 1 else 0) +
      (starRingEnd ℂ) (T * ((1 + I) / 2)) * if c χ = ψ then 1 else 0)‖ ≤ r) (v : E → ℂ) :
    ∃ γ : E → ℂ, ‖γ‖ ≤ 2 * ‖v‖ ∧ γ ᵥ* B = v := by
  have bound (γ : E → ℂ) : ‖γ‖ ≤ 2 * ‖γ ᵥ* B‖ := by
    have one (ψ : E) : ‖T * ((1 + I) / 2) * γ ψ + T * ((1 - I) / 2) * γ (c ψ)‖ ≤
        ‖γ ᵥ* B‖ + Fintype.card E * r * ‖γ‖ := by
      have e : T * ((1 + I) / 2) * γ ψ + T * ((1 - I) / 2) * γ (c ψ) = (γ ᵥ* B) ψ -
          ∑ χ, γ χ * (B χ ψ - (T * ((1 + I) / 2) * (if χ = ψ then 1 else 0) +
            (starRingEnd ℂ) (T * ((1 + I) / 2)) * if c χ = ψ then 1 else 0)) := by
        simp only [hc.eq_iff]
        simp [vecMul, dotProduct, mul_sub, mul_add, Finset.sum_add_distrib, map_ofNat]
        ring
      rw [e]
      refine (norm_sub_le _ _).trans (add_le_add (norm_le_pi_norm _ _) ?_)
      refine (norm_sum_le_of_le (n := fun _ => ‖γ‖ * r) _ fun χ _ => ?_).trans (by simp; linarith)
      rw [norm_mul]
      exact mul_le_mul (norm_le_pi_norm _ _) (of_target χ ψ) (norm_nonneg _) (norm_nonneg _)
    have hd : 0 ≤ Fintype.card E * r := by positivity
    have spec_condition_a : 0 < T := by linarith
    have two : ‖γ‖ ≤ 2 * (‖γ ᵥ* B‖ + Fintype.card E * r * ‖γ‖) / T := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun ψ => ?_
      have e : T * γ ψ = (1 - I) / 2 * (T * ((1 + I) / 2) * γ ψ + T * ((1 - I) / 2) * γ (c ψ)) +
          (1 + I) / 2 * (T * ((1 + I) / 2) * γ (c ψ) + T * ((1 - I) / 2) * γ (c (c ψ))) := by
        rw [hc]
        linear_combination (T * γ ψ / 2 - T * γ (c ψ) / 2) * I_sq
      have p : ‖(1 + I) / 2‖ ≤ 1 := by
        rw [norm_div, Complex.norm_ofNat, div_le_one two_pos]
        exact (norm_add_le _ _).trans (by norm_num)
      have m : ‖(1 - I) / 2‖ ≤ 1 := by
        rw [norm_div, Complex.norm_ofNat, div_le_one two_pos]
        exact (norm_sub_le _ _).trans (by norm_num)
      have := (congrArg norm e).trans_le
        (norm_add_le_of_le (norm_mul_le_of_le m (one ψ)) (norm_mul_le_of_le p (one (c ψ))))
      rw [norm_mul, norm_real, Real.norm_of_nonneg spec_condition_a.le] at this
      rw [le_div_iff₀ spec_condition_a]
      linarith
    rw [le_div_iff₀ spec_condition_a] at two
    nlinarith [norm_nonneg γ]
  have inj : Function.Injective B.vecMulLinear := (injective_iff_map_eq_zero _).2 fun γ h => by
    simpa [show γ ᵥ* B = 0 from h] using bound γ
  obtain ⟨γ, rfl⟩ := LinearMap.injective_iff_surjective.1 inj v
  exact ⟨γ, bound γ, rfl⟩

theorem exists_pair_satisfying_property (L : Type) [Field L] [NumberField L] :
    ∃ δ ω : Fin (finrank ℚ L) ⊕ Fin (finrank ℚ L) → L, dual_basis_integral_structure (degree_bound_formula_matrix_quadratic_forms_2 (finrank ℚ L)) δ ω := by
  classical
  obtain ⟨δ, ω, h, hK⟩ := exists_nnreal_scaled_below (L := L)
  have e : Fin (finrank ℚ L) ≃ (L →+* ℂ) := (Fintype.equivFinOfCardEq (Embeddings.card L ℂ)).symm
  have card : (Fintype.card (L →+* ℂ) : ℝ) = finrank ℚ L := by rw [Embeddings.card]
  have bound : (degree_bound_formula_matrix_quadratic_forms_2 (finrank ℚ L) : ℝ) = 2 * (finrank ℚ L + 1) ^ 2 * (finrank ℚ L + 1).factorial := by
    simp [degree_bound_formula_matrix_quadratic_forms_2]
  have one : (1 : ℝ) ≤ (finrank ℚ L + 1).factorial := by exact_mod_cast Nat.factorial_pos _
  generalize ((finrank ℚ L + 1).factorial : ℝ) = K at hK bound one
  have d0 : (0 : ℝ) ≤ finrank ℚ L := Nat.cast_nonneg _
  have iterated_shift_composition : 0 ≤ finrank ℚ L * K := by positivity
  set T : ℝ := finrank ℚ L * (finrank ℚ L * K) + 1 with hT
  have spec_condition_a : 0 ≤ T := by positivity
  choose n hn using h.approximation_by_integral_element_gaussian_theta_transformations hK (T * ((1 + I) / 2))
  refine ⟨Sum.elim δ fun j => ∑ a, n (e j) a • δ a, Sum.elim ω 0, ?_, ?_, ?_, fun φ ψ => ?_, fun φ => ?_⟩
  · rintro (j | j)
    exacts [h.integral j, isIntegral_zero]
  · rintro (j | j)
    exacts [h.dual j, trace_integrality_of_integer_combination h.dual _]
  · rintro φ (j | j)
    · exact (hK φ j).trans (by nlinarith)
    · have p : ‖T * ((1 + I) / 2)‖ ≤ T := by
        rw [norm_mul, norm_real, Real.norm_of_nonneg spec_condition_a, norm_div, Complex.norm_ofNat]
        exact mul_le_of_le_one_right spec_condition_a ((div_le_one two_pos).2 ((norm_add_le _ _).trans (by norm_num)))
      have q (P : Prop) [Decidable P] : ‖(if P then 1 else 0 : ℂ)‖ ≤ 1 := by split_ifs <;> simp
      refine (norm_le_norm_sub_add _ _).trans ((add_le_add (hn (e j) φ) (norm_add_le_of_le
        (norm_mul_le_of_le p (q _)) (norm_mul_le_of_le ((norm_conj _).trans_le p) (q _)))).trans ?_)
      nlinarith
  · simpa using h.sum_eq φ ψ
  · obtain ⟨γ, hγ, hB⟩ := exists_solution_of_nonzero (involutive_conjugate L) (B := of fun χ ψ => ψ (∑ a, n χ a • δ a))
      (T := T) (r := finrank ℚ L * K / 2) (by positivity) (by rw [card]; linarith) hn (Pi.single φ 1)
    refine ⟨Sum.elim 0 (γ ∘ e), ?_, fun ψ => ?_⟩
    · rintro (j | j)
      · simp
      · refine (norm_le_pi_norm γ _).trans (hγ.trans ?_)
        rw [Pi.norm_single, norm_one]
        nlinarith
    · have := congrFun hB ψ
      rw [Pi.single_apply, vecMul, dotProduct, ← e.sum_comp] at this
      simpa [eq_comm (a := φ)] using this

end matrix_quadratic_forms_2
