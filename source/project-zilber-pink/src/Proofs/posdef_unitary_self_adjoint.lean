import Mathlib
import Proofs.idempotent_filtration_decomposition

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.E7
open Matrix Complex ComplexConjugate

theorem posdef_complex_quadratic_real {n : ℕ} (M : sq_matrix n ℝ) (hM : M.PosDef) (v : Fin n → ℂ) (boolean_component_weight : v ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ star v ⬝ᵥ (Complex.ofRealHom.mapMatrix M *ᵥ v) = (t : ℂ) := by
  set a : Fin n → ℝ := fun i => (v i).re with ha
  set b : Fin n → ℝ := fun i => (v i).im with hb
  have hsym : ∀ i j, M j i = M i j := fun i j => by
    have := congrFun (congrFun hM.1 i) j
    simpa [Matrix.conjTranspose_apply] using this
  have e1 : star v ⬝ᵥ (Complex.ofRealHom.mapMatrix M *ᵥ v) =
      ∑ i, ∑ j, star (v i) * ((M i j : ℂ) * v j) := by
    simp [dotProduct, mulVec, Finset.mul_sum, RingHom.mapMatrix_apply]
  have h_star_mul_re : ∀ i j, (star (v i) * ((M i j : ℂ) * v j)).re = M i j * (a i * a j + b i * b j) := by
    intro i j; simp [ha, hb, Complex.mul_re, Complex.mul_im]; ring
  have star_mul_im_eq : ∀ i j, (star (v i) * ((M i j : ℂ) * v j)).im = M i j * (a i * b j - b i * a j) := by
    intro i j; simp [ha, hb, Complex.mul_re, Complex.mul_im]; ring
  have hasFDeriv_re_of_hasDerivAt : a ⬝ᵥ (M *ᵥ a) + b ⬝ᵥ (M *ᵥ b) = ∑ i, ∑ j, M i j * (a i * a j + b i * b j) := by
    simp only [dotProduct, mulVec, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have hasFDeriv_im_of_hasDerivAt : ∑ i, ∑ j, M i j * (a i * b j - b i * a j) = 0 := by
    have hswap : ∑ i, ∑ j, M i j * (b i * a j) = ∑ i, ∑ j, M i j * (a i * b j) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hsym j i]; ring
    simp only [mul_sub, Finset.sum_sub_distrib, hswap, sub_self]
  have hM' := Matrix.posDef_iff_dotProduct_mulVec.1 hM
  have hnn : ∀ w : Fin n → ℝ, 0 ≤ w ⬝ᵥ (M *ᵥ w) := by
    intro w
    by_cases hw : w = 0
    · simp [hw]
    · have := hM'.2 hw
      simpa using this.le
  have hpos : 0 < a ⬝ᵥ (M *ᵥ a) + b ⬝ᵥ (M *ᵥ b) := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 boolean_component_weight
    by_cases hai : a = 0
    · have main_hypothesis_chain_two_unconditional : b ≠ 0 := by
        intro hbz
        apply hi
        apply Complex.ext
        · simpa [ha] using congrFun hai i
        · simpa [hb] using congrFun hbz i
      have := hM'.2 main_hypothesis_chain_two_unconditional
      have h2 := hnn a
      simp only [star_trivial] at this
      linarith
    · have := hM'.2 hai
      have h2 := hnn b
      simp only [star_trivial] at this
      linarith
  refine ⟨_, hpos, ?_⟩
  rw [e1]
  apply Complex.ext
  · rw [Complex.re_sum, Complex.ofReal_re, hasFDeriv_re_of_hasDerivAt]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.re_sum]
    exact Finset.sum_congr rfl fun j _ => h_star_mul_re i j
  · rw [Complex.im_sum, Complex.ofReal_im, ← hasFDeriv_im_of_hasDerivAt]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.im_sum]
    exact Finset.sum_congr rfl fun j _ => star_mul_im_eq i j

theorem finite_order_unitary_is_self_adjoint : unitary_finite_order_is_real := by
  intro n L x hx s hK hA hc hfin
  obtain ⟨N, hN, hsN⟩ := isOfFinOrder_iff_pow_eq_one.1 hfin
  set A := ad L ℂ (unit_conjugate x) with ha_def_2
  set filtered_monomial_sum : sq_matrix n ℝ := -(transpose_relation L ℝ * (1 + (2 : ℝ) • ad L ℝ x ^ 2)) with h_def_6
  have h_one_le_gr : filtered_monomial_sum.PosDef := hx.2
  set Q : sq_matrix n ℂ := Complex.ofRealHom.mapMatrix filtered_monomial_sum with q_zero_eq
  have orthogonality_condition : Complex.ofRealHom.mapMatrix (transpose_relation L ℝ) = transpose_relation L ℂ := by
    ext i j; simp [transpose_relation, RingHom.mapMatrix_apply]
  have hac : Complex.ofRealHom.mapMatrix (ad L ℝ x) = A := by
    ext i j; simp [ha_def_2, ad, unit_conjugate, RingHom.mapMatrix_apply, Matrix.sum_apply]
  have hQ : Q = -(transpose_relation L ℂ * (1 + (A ^ 2 + A ^ 2))) := by
    rw [q_zero_eq, h_def_6, two_smul]
    simp only [map_neg, map_mul, map_add, map_one, map_pow, orthogonality_condition, hac]
  have hX : Commute s (1 + (A ^ 2 + A ^ 2)) :=
    (Commute.one_right s).add_right ((hA.pow_right 2).add_right (hA.pow_right 2))
  have hinv : sᵀ * Q * s = Q := by
    rw [hQ]
    calc sᵀ * -(transpose_relation L ℂ * (1 + (A ^ 2 + A ^ 2))) * s
        = -(sᵀ * transpose_relation L ℂ * ((1 + (A ^ 2 + A ^ 2)) * s)) := by
          simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      _ = -(sᵀ * transpose_relation L ℂ * (s * (1 + (A ^ 2 + A ^ 2)))) := by rw [hX.eq]
      _ = -((sᵀ * transpose_relation L ℂ * s) * (1 + (A ^ 2 + A ^ 2))) := by simp only [Matrix.mul_assoc]
      _ = -(transpose_relation L ℂ * (1 + (A ^ 2 + A ^ 2))) := by rw [hK]
  have house_pow_le_pow_house : ∀ k : ℕ, (s ^ k)ᵀ * Q * s ^ k = Q := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Matrix.transpose_mul]
      calc sᵀ * (s ^ k)ᵀ * Q * (s ^ k * s) = sᵀ * ((s ^ k)ᵀ * Q * s ^ k) * s := by
            simp only [Matrix.mul_assoc]
        _ = Q := by rw [ih, hinv]
  set C : sq_matrix n ℂ →+* sq_matrix n ℂ := (starRingEnd ℂ).mapMatrix with h_c_def_3
  set block_extract_lower_right : sq_matrix n ℂ := s.map star with quadratic_form_bound_by_rank
  have hCs : C s = block_extract_lower_right := by ext i j; simp [h_c_def_3, quadratic_form_bound_by_rank, RingHom.mapMatrix_apply]
  have h_det_ne_zero : C Q = Q := by ext i j; simp [h_c_def_3, q_zero_eq, RingHom.mapMatrix_apply]
  have twisted_period_cond : ∀ M : sq_matrix n ℂ, C Mᵀ = (C M)ᵀ := fun M => by
    ext i j; simp [h_c_def_3, RingHom.mapMatrix_apply]
  have h_log_bound_mul : ∀ k : ℕ, (block_extract_lower_right ^ k)ᵀ * Q * block_extract_lower_right ^ k = Q := by
    intro k
    have := congrArg C (house_pow_le_pow_house k)
    rwa [map_mul, map_mul, twisted_period_cond, map_pow, hCs, h_det_ne_zero] at this
  have h_eval_sum_pow : block_extract_lower_right ^ N = 1 := by rw [← hCs, ← map_pow, hsN, map_one]
  have hcomm : Commute block_extract_lower_right s := hc.symm
  have he : ∀ k : ℕ, (block_extract_lower_right ^ k)ᵀ * Q = Q * block_extract_lower_right ^ (k * (N - 1)) := by
    intro k
    have h1 : block_extract_lower_right ^ (k * N) = 1 := by rw [mul_comm, pow_mul, h_eval_sum_pow, one_pow]
    have h2 : block_extract_lower_right ^ k * block_extract_lower_right ^ (k * (N - 1)) = 1 := by
      rw [← pow_add, ← h1]
      congr 1
      obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      ring
    calc (block_extract_lower_right ^ k)ᵀ * Q = (block_extract_lower_right ^ k)ᵀ * Q * (block_extract_lower_right ^ k * block_extract_lower_right ^ (k * (N - 1))) := by rw [h2, Matrix.mul_one]
      _ = ((block_extract_lower_right ^ k)ᵀ * Q * block_extract_lower_right ^ k) * block_extract_lower_right ^ (k * (N - 1)) := by simp only [Matrix.mul_assoc]
      _ = Q * block_extract_lower_right ^ (k * (N - 1)) := by rw [h_log_bound_mul]
  set P : sq_matrix n ℂ := block_extract_lower_right ^ (N - 1) * s with h_p_def_2
  have h_degree_bound_14 : ∀ k : ℕ, P ^ k = block_extract_lower_right ^ (k * (N - 1)) * s ^ k := by
    intro k
    rw [h_p_def_2, ((hcomm.pow_left (N - 1))).mul_pow, ← pow_mul, Nat.mul_comm (N - 1) k]
  have hH : ∀ k : ℕ, (s ^ k)ᴴ * Q * s ^ k = Q * P ^ k := by
    intro k
    have : (s ^ k)ᴴ = (block_extract_lower_right ^ k)ᵀ := by
      rw [← hCs, ← map_pow]
      ext i j; simp [h_c_def_3, RingHom.mapMatrix_apply, Matrix.conjTranspose_apply]
    rw [this, he, h_degree_bound_14, Matrix.mul_assoc]
  have group_convolution_form : ∀ (k : ℕ) (v : Fin n → ℂ),
      star (s ^ k *ᵥ v) ⬝ᵥ (Q *ᵥ (s ^ k *ᵥ v)) = star v ⬝ᵥ (Q *ᵥ (P ^ k *ᵥ v)) := by
    intro k v
    have h1 : star (s ^ k *ᵥ v) ⬝ᵥ (Q *ᵥ (s ^ k *ᵥ v)) = star v ⬝ᵥ (((s ^ k)ᴴ * Q * s ^ k) *ᵥ v) := by
      rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec]
      simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [h1, hH, ← Matrix.mulVec_mulVec]
  have hinj : ∀ (k : ℕ) (v : Fin n → ℂ), v ≠ 0 → s ^ k *ᵥ v ≠ 0 := by
    intro k v boolean_component_weight h0
    apply boolean_component_weight
    have h1 : s ^ (N * k - k) * s ^ k = 1 := by
      rw [← pow_add, Nat.sub_add_cancel (Nat.le_mul_of_pos_left k hN), pow_mul, hsN, one_pow]
    rw [← Matrix.one_mulVec v, ← h1, ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
  set S : sq_matrix n ℂ := ∑ k ∈ Finset.range N, P ^ k with h_s_def_3
  have s_injective : ∀ v : Fin n → ℂ, S *ᵥ v = 0 → v = 0 := by
    intro v boolean_component_weight
    by_contra cons_le_sum_pairs
    have hsum : star v ⬝ᵥ (Q *ᵥ (S *ᵥ v)) =
        ∑ k ∈ Finset.range N, star (s ^ k *ᵥ v) ⬝ᵥ (Q *ᵥ (s ^ k *ᵥ v)) := by
      rw [h_s_def_3, Matrix.sum_mulVec, Matrix.mulVec_sum, dotProduct_sum]
      exact Finset.sum_congr rfl fun k _ => (group_convolution_form k v).symm
    rw [boolean_component_weight, Matrix.mulVec_zero, dotProduct_zero] at hsum
    choose t ht h_intro_19 using fun k => posdef_complex_quadratic_real filtered_monomial_sum h_one_le_gr (s ^ k *ᵥ v) (hinj k v cons_le_sum_pairs)
    have : (0 : ℂ) = ((∑ k ∈ Finset.range N, t k : ℝ) : ℂ) := by
      rw [hsum, Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun k _ => h_intro_19 k
    have hpos : 0 < ∑ k ∈ Finset.range N, t k :=
      Finset.sum_pos (fun k _ => ht k) ⟨0, Finset.mem_range.2 hN⟩
    have := congrArg Complex.re this
    simp only [Complex.zero_re, Complex.ofReal_re] at this
    linarith
  have hPN : P ^ N = 1 := by
    rw [h_degree_bound_14, hsN, Matrix.mul_one, pow_mul, h_eval_sum_pow, one_pow]
  have h_geom_sum : S * (P - 1) = 0 := by
    rw [h_s_def_3, geom_sum_mul, hPN, sub_self]
  have hP1 : P = 1 := by
    have : Matrix.toLin' (P - 1) = 0 := by
      apply LinearMap.ext
      intro w
      rw [Matrix.toLin'_apply, LinearMap.zero_apply]
      apply s_injective
      rw [Matrix.mulVec_mulVec, h_geom_sum, Matrix.zero_mulVec]
    have h2 : P - 1 = 0 := Matrix.toLin'.injective (by rw [this, map_zero])
    exact sub_eq_zero.1 h2
  have : block_extract_lower_right * P = block_extract_lower_right := by rw [hP1, Matrix.mul_one]
  rw [h_p_def_2, ← Matrix.mul_assoc, ← pow_succ', Nat.sub_add_cancel hN, h_eval_sum_pow, Matrix.one_mul] at this
  exact this.symm

end almost_complex_lattice_automorphic.E7
