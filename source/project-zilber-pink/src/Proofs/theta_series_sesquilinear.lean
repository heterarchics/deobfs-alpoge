import Proofs.matrix_congruence_mod_reduction
import Proofs.theta_series_torus
set_option autoImplicit false

noncomputable section
namespace matrix_quadratic_form_bounds.torus_fourier_theta_series
open Matrix Complex MvPolynomial
variable {g : ℕ} {N : ℕ} {σ : ℂ ≃+* ℂ}

def unitary_embedding (N : ℕ) (τ : triplet_structure g) (G : Matrix (Fin g) (Fin g) ℤ) : ℂ := ex ((map_ofReal_formula G * τ).trace / (2 * N ^ 2))
theorem theta_factor_additive_multiplicativity (τ : triplet_structure g) (G G' : Matrix (Fin g) (Fin g) ℤ) : unitary_embedding N τ (G + G') = unitary_embedding N τ G * unitary_embedding N τ G' := by
  simp [unitary_embedding, add_mul, add_div, exp_addition_formula]
def has_sesquilinear_decomposition (N : ℕ) (σ : ℂ ≃+* ℂ) (F F' : triplet_structure g → ℂ) : Prop :=
  ∃ (Ξ : Type) (G : Ξ → Matrix (Fin g) (Fin g) ℤ) (b : Ξ → ℂ), (∀ ξ, 0 ≤ (G ξ).trace ∧ (G ξ).IsSymm) ∧
    (∀ C : ℤ, {ξ | (G ξ).trace ≤ C}.Finite) ∧ ∀ τ ∈ symm_implies g,
      HasSum (fun ξ => b ξ * unitary_embedding N τ (G ξ)) (F τ) ∧ HasSum (fun ξ => σ (b ξ) * unitary_embedding N τ (G ξ)) (F' τ)
theorem constant_has_sesquilinear_decomposition (c : ℂ) : has_sesquilinear_decomposition (g := g) N σ (fun _ => c) (fun _ => σ c) :=
  ⟨Unit, fun _ => 0, fun _ => c, by simp, fun _ => Set.toFinite _, fun τ _ => by
    simpa [unitary_embedding, complex_exponential_at_zero_equals_one] using And.intro (hasSum_fintype fun _ : Unit => c) (hasSum_fintype fun _ : Unit => σ c)⟩
theorem has_sesquilinear_decomposition.add {F F' H H' : triplet_structure g → ℂ} (h : has_sesquilinear_decomposition N σ F F') (h' : has_sesquilinear_decomposition N σ H H') :
    has_sesquilinear_decomposition N σ (fun τ => F τ + H τ) (fun τ => F' τ + H' τ) := by
  obtain ⟨Ξ, G, b, a1, a2, a3⟩ := h
  obtain ⟨h_dense_subspace, G', b', bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ := h'
  refine ⟨Ξ ⊕ h_dense_subspace, Sum.elim G G', Sum.elim b b', by rintro (ξ | ξ) <;> simp [a1, bound_iterated], fun C => ?_, fun τ hτ =>
    ⟨HasSum.sum (a3 τ hτ).1 (card_le_two_pow_T τ hτ).1, HasSum.sum (a3 τ hτ).2 (card_le_two_pow_T τ hτ).2⟩⟩
  refine (((a2 C).image .inl).union ((k_leq_R_bound C).image .inr)).subset ?_
  rintro (ξ | ξ) h
  exacts [Or.inl ⟨ξ, h, rfl⟩, Or.inr ⟨ξ, h, rfl⟩]
theorem has_sum_congr_torus_fourier_theta_series {Ξ : Type} {f f' : Ξ → ℂ} {a : ℂ} (h : HasSum f a) (e : ∀ ξ, f ξ = f' ξ) : HasSum f' a :=
  (_root_.funext e : f = f') ▸ h
theorem has_sum_mul_pair {Ξ h_dense_subspace : Type} {f : Ξ → ℂ} {f' : h_dense_subspace → ℂ} {a a' : ℂ} (h : HasSum f a) (h' : HasSum f' a') :
    HasSum (fun p : Ξ × h_dense_subspace => f p.1 * f' p.2) (a * a') :=
  h.mul h' (summable_mul_of_summable_norm h.summable.norm h'.summable.norm)
theorem has_sesquilinear_decomposition.mul {F F' H H' : triplet_structure g → ℂ} (h : has_sesquilinear_decomposition N σ F F') (h' : has_sesquilinear_decomposition N σ H H') :
    has_sesquilinear_decomposition N σ (fun τ => F τ * H τ) (fun τ => F' τ * H' τ) := by
  obtain ⟨Ξ, G, b, a1, a2, a3⟩ := h
  obtain ⟨h_dense_subspace, G', b', bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ := h'
  refine ⟨Ξ × h_dense_subspace, fun p => G p.1 + G' p.2, fun p => b p.1 * b' p.2, fun p => ⟨?_, (a1 _).2.add (bound_iterated _).2⟩,
    fun C => ((a2 C).prod (k_leq_R_bound C)).subset fun p hp => ?_, fun τ hτ => ⟨?_, ?_⟩⟩
  · rw [trace_add]; exact add_nonneg (a1 _).1 (bound_iterated _).1
  · have h1 : (G p.1).trace + (G' p.2).trace ≤ C := by simpa using hp
    have h2 := (a1 p.1).1
    have h3 := (bound_iterated p.2).1
    exact ⟨show (G p.1).trace ≤ C by linarith, show (G' p.2).trace ≤ C by linarith⟩
  · simpa only [theta_factor_additive_multiplicativity, mul_mul_mul_comm (b _)] using has_sum_mul_pair (a3 τ hτ).1 (card_le_two_pow_T τ hτ).1
  · simpa only [theta_factor_additive_multiplicativity, map_mul, mul_mul_mul_comm (σ (b _))] using has_sum_mul_pair (a3 τ hτ).2 (card_le_two_pow_T τ hτ).2
theorem approx_eq_mv_poly_eval {κ : Type} {f f' : triplet_structure g → κ → ℂ} (h : ∀ c, has_sesquilinear_decomposition N σ (fun τ => f τ c) fun τ => f' τ c)
    (P : MvPolynomial κ ℂ) : has_sesquilinear_decomposition N σ (fun τ => eval (f τ) P) fun τ => eval (f' τ) (map (σ : ℂ →+* ℂ) P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simpa using constant_has_sesquilinear_decomposition c
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p c hp => simpa only [map_mul, map_X, eval_X] using hp.mul (h c)
theorem has_sesquilinear_decomposition.integrable_zero_2 (hN : 0 < N) {F F' : triplet_structure g → ℂ} (h : has_sesquilinear_decomposition N σ F F') (h0 : ∀ τ ∈ symm_implies g, F τ = 0) {τ : triplet_structure g}
    (hτ : τ ∈ symm_implies g) : F' τ = 0 := by
  obtain ⟨Ξ, G, b, a1, a2, a3⟩ := h
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have h1 := fourier_coefficient_uniqueness (a3 τ hτ).1.summable.norm (fun ξ (p : Fin g × Fin g) => G ξ p.1 p.2) fun t => by
    let S : triplet_structure g := Matrix.of fun i j => (t (i, j) : ℂ)
    have hs : τ + (N : ℂ) ^ 2 • (S + Sᵀ) ∈ symm_implies g := by
      refine ⟨hτ.1.add ((isSymm_add_transpose_self S).smul _), ?_⟩
      convert hτ.2 using 1
      ext i j; simp [S, sq]
    rw [← h0 _ hs, ← (a3 _ hs).1.tsum_eq]
    congr 1; ext ξ
    rw [mul_assoc, unitary_embedding, unitary_embedding, ← exp_addition_formula]
    congr 2
    have e1 : (map_ofReal_formula (G ξ) * S).trace = (map_ofReal_formula (G ξ) * Sᵀ).trace := by
      rw [← trace_transpose, transpose_mul, ← int_to_complex_matrix_transpose, (a1 ξ).2.eq, trace_mul_comm]
    have e2 : (map_ofReal_formula (G ξ) * Sᵀ).trace = cast_vec_int_to_rat (fun p : Fin g × Fin g => G ξ p.1 p.2) ⬝ᵥ construct_H_from_e t := by
      simp [trace, mul_apply, dotProduct, int_vec_to_complex_entry, construct_H_from_e, S, int_matrix_to_complex_entry, Fintype.sum_prod_type]
    rw [mul_add, mul_smul_comm, mul_add, trace_add, trace_smul, trace_add, e1, e2, smul_eq_mul]
    field_simp; ring
  have h2 := ((Equiv.sigmaFiberEquiv G).hasSum_iff.2 (a3 τ hτ).2).sigma (g := fun _ => 0) fun G₀ => by
    have : Fintype {ξ // G ξ = G₀} := ((a2 G₀.trace).subset fun ξ (h : G ξ = G₀) => h ▸ le_refl (G ξ).trace).fintype
    have h3 : HasSum (fun ξ : {ξ // G ξ = G₀} => b ξ * unitary_embedding N τ G₀) 0 := by
      refine (hasSum_subtype_iff_indicator (s := {ξ | G ξ = G₀}) (f := fun ξ => b ξ * unitary_embedding N τ G₀)).2 ?_
      refine has_sum_congr_torus_fourier_theta_series (h1 fun p => G₀ p.1 p.2) fun ξ => ?_
      by_cases h : G ξ = G₀
      · simp [h]
      · rw [Set.indicator_of_notMem (s := {ξ | G ξ = G₀}) h, if_neg fun h' => h (by ext i j; exact (congrFun h' (i, j)).symm)]
    have h4 := (hasSum_fintype _).unique h3
    rw [← Finset.sum_mul, mul_eq_zero_iff_right (show unitary_embedding N τ G₀ ≠ 0 from complex_exp_ne_zero_torus_fourier_theta_series _)] at h4
    have h5 := hasSum_fintype fun ξ : {ξ // G ξ = G₀} => σ (b ξ) * unitary_embedding N τ G₀
    rw [← Finset.sum_mul, ← map_sum, h4, map_zero, zero_mul] at h5
    refine has_sum_congr_torus_fourier_theta_series h5 fun ξ => ?_
    simp [ξ.2]
  exact h2.unique hasSum_zero

def digit_weighted_with_piecewise_gamma (g : ℕ) (k : ℤ) : matrix_over g ℤ := fromBlocks (k • 1) 0 0 1
theorem block_scalar_mul_inl (k : ℤ) (y : fin_g_coproduct g → ℤ) : (digit_weighted_with_piecewise_gamma g k *ᵥ y) ∘ .inl = k • (y ∘ .inl) := by
  simp [digit_weighted_with_piecewise_gamma, fromBlocks_mulVec, smul_mulVec, -zsmul_eq_mul]
theorem block_scalar_mul_inr (k : ℤ) (y : fin_g_coproduct g → ℤ) : (digit_weighted_with_piecewise_gamma g k *ᵥ y) ∘ .inr = y ∘ .inr := by simp [digit_weighted_with_piecewise_gamma, fromBlocks_mulVec]
theorem conj_one_eq_one : digit_weighted_with_piecewise_gamma g 1 = 1 := by simp [digit_weighted_with_piecewise_gamma]
theorem term_shifted_expansion (hN : 0 < N) (τ : triplet_structure g) (y : fin_g_coproduct g → ℤ) (k : ℤ) (n : Fin g → ℤ) :
    term τ ((N : ℂ)⁻¹ • cast_vec_int_to_rat (digit_weighted_with_piecewise_gamma g k *ᵥ y)) n =
      ex ((2 * ((N : ℤ) • n - y ∘ .inr) ⬝ᵥ (y ∘ .inl) + (y ∘ .inr) ⬝ᵥ (y ∘ .inl) : ℤ) * (k / (2 * N ^ 2 : ℕ))) *
        unitary_embedding N τ (vecMulVec ((N : ℤ) • n - y ∘ .inr) ((N : ℤ) • n - y ∘ .inr)) := by
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have e1 : ((N : ℂ)⁻¹ • cast_vec_int_to_rat (digit_weighted_with_piecewise_gamma g k *ᵥ y)) ∘ .inl = (N : ℂ)⁻¹ • (k : ℂ) • cast_vec_int_to_rat (y ∘ .inl) := by
    rw [← int_vec_to_complex_smul, ← block_scalar_mul_inl]; rfl
  have e2 : ((N : ℂ)⁻¹ • cast_vec_int_to_rat (digit_weighted_with_piecewise_gamma g k *ᵥ y)) ∘ .inr = (N : ℂ)⁻¹ • cast_vec_int_to_rat (y ∘ .inr) := by rw [← block_scalar_mul_inr k y]; rfl
  have g_inverse_lipschitz : cast_vec_int_to_rat n - (N : ℂ)⁻¹ • cast_vec_int_to_rat (y ∘ .inr) = (N : ℂ)⁻¹ • cast_vec_int_to_rat ((N : ℤ) • n - y ∘ .inr) := by
    rw [map_sub, int_vec_to_complex_smul, smul_sub, Int.cast_natCast, inv_smul_smul₀ hN']
  rw [term, e1, e2, g_inverse_lipschitz, unitary_embedding, ← exp_addition_formula]
  generalize (N : ℤ) • n - y ∘ .inr = w
  have eventually_property_c_at_top : (map_ofReal_formula (vecMulVec w w) * τ).trace = cast_vec_int_to_rat w ⬝ᵥ τ *ᵥ cast_vec_int_to_rat w := by
    rw [trace_mul_comm]
    simp [trace, mul_apply, dotProduct, mulVec, int_vec_to_complex_entry, int_matrix_to_complex_entry, vecMulVec_apply, Finset.mul_sum, mul_comm,
      mul_left_comm]
  congr 1
  simp only [eventually_property_c_at_top, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, dot_product_preserves_integers]
  generalize w ⬝ᵥ (y ∘ .inl) = p
  generalize (y ∘ Sum.inr) ⬝ᵥ (y ∘ .inl) = q
  push_cast; field_simp; ring
theorem approx_eq_theta_shift (hN : 0 < N) {k : ℤ} (hk : σ (ex (1 / (2 * N ^ 2 : ℕ))) = ex (k / (2 * N ^ 2 : ℕ))) (y : fin_g_coproduct g → ℤ) :
    has_sesquilinear_decomposition N σ (fun τ => base_scale_factor τ ((N : ℂ)⁻¹ • cast_vec_int_to_rat y)) fun τ => base_scale_factor τ ((N : ℂ)⁻¹ • cast_vec_int_to_rat (digit_weighted_with_piecewise_gamma g k *ᵥ y)) := by
  have ht : ∀ w : Fin g → ℤ, (vecMulVec w w).trace = ∑ i, w i * w i := fun w => rfl
  refine ⟨Fin g → ℤ, fun n => vecMulVec ((N : ℤ) • n - y ∘ .inr) ((N : ℤ) • n - y ∘ .inr), fun n =>
    ex ((2 * ((N : ℤ) • n - y ∘ .inr) ⬝ᵥ (y ∘ .inl) + (y ∘ .inr) ⬝ᵥ (y ∘ .inl) : ℤ) * (1 / (2 * N ^ 2 : ℕ))),
    fun n => ⟨Finset.sum_nonneg fun i _ => mul_self_nonneg _, transpose_vecMulVec _ _⟩, fun C => ?_, fun τ hτ => ⟨?_, ?_⟩⟩
  · refine ((Set.finite_Icc (fun _ : Fin g => -C) fun _ => C).preimage (f := fun n : Fin g → ℤ => (N : ℤ) • n - y ∘ .inr)
      fun a _ b _ h => smul_right_injective _ (Int.natCast_ne_zero.2 hN.ne') (sub_left_injective h)).subset fun n hn => ?_
    rw [Set.mem_setOf_eq, ht] at hn
    rw [Set.mem_preimage]
    generalize (N : ℤ) • n - y ∘ .inr = w at hn ⊢
    have := fun i => (Finset.single_le_sum (fun i _ => mul_self_nonneg (w i)) (Finset.mem_univ i)).trans hn
    exact ⟨fun i => by nlinarith [this i, Int.le_self_sq (-w i)], fun i => by nlinarith [this i, Int.le_self_sq (w i)]⟩
  · have := (term_series_abs_summable hτ ((N : ℂ)⁻¹ • cast_vec_int_to_rat y)).of_norm.hasSum
    refine has_sum_congr_torus_fourier_theta_series this fun n => ?_
    have := term_shifted_expansion hN τ y 1 n
    rwa [conj_one_eq_one, one_mulVec, Int.cast_one] at this
  · have := (term_series_abs_summable hτ ((N : ℂ)⁻¹ • cast_vec_int_to_rat (digit_weighted_with_piecewise_gamma g k *ᵥ y))).of_norm.hasSum
    refine has_sum_congr_torus_fourier_theta_series this fun n => ?_
    rw [term_shifted_expansion hN, ring_aut_integer_multiple_exponent hk]

end matrix_quadratic_form_bounds.torus_fourier_theta_series
