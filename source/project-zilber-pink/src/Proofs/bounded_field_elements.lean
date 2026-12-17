import Proofs.symplectic_block_embedding
import Proofs.galois_theta_symplectic

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.T.K
open Matrix Complex matrix_quadratic_form_bounds
open matrix_quadratic_form_bounds.torus_fourier_theta_series hiding map_ofReal_formula over_morphism_component_properties cast_vec_int_to_rat
class cyclotomic_field_class where
  K : IntermediateField ℚ ℂ
  Q : ℕ
  un : ∀ z : ℂ, z ^ (2 * Q ^ 2) = 1 → z ∈ K
variable [κ : cyclotomic_field_class] {g : ℕ} {τ : triplet_structure g} {s x y : ℂ} {B B' : ℝ}
def bounded_integral_element_conjecture_hypothesis_coercions (B : ℝ) (x : ℂ) : Prop := W.bounded_integral_element_conjecture_hypothesis_coercions B x ∧ x ∈ κ.K
theorem mono (h : bounded_integral_element_conjecture_hypothesis_coercions B x) (l : B ≤ B') : bounded_integral_element_conjecture_hypothesis_coercions B' x := ⟨W.matrix_determinant_and_nullspace.mono h.1 l, h.2⟩
theorem integrable_zero_2 : bounded_integral_element_conjecture_hypothesis_coercions B 0 := ⟨W.matrix_determinant_and_nullspace.integrable_zero_2, zero_mem _⟩
theorem mul (h : bounded_integral_element_conjecture_hypothesis_coercions B x) (h' : bounded_integral_element_conjecture_hypothesis_coercions B' y) : bounded_integral_element_conjecture_hypothesis_coercions (B + B') (x * y) := ⟨W.matrix_determinant_and_nullspace.mul h.1 h'.1, mul_mem h.2 h'.2⟩
theorem pow (h : bounded_integral_element_conjecture_hypothesis_coercions B x) (n : ℕ) : bounded_integral_element_conjecture_hypothesis_coercions (n * B) (x ^ n) := ⟨W.matrix_determinant_and_nullspace.pow h.1 n, pow_mem h.2 n⟩
theorem sum_bounded_by_exp {ι : Type} [Fintype ι] (f : ι → ℂ) (h : ∀ i, bounded_integral_element_conjecture_hypothesis_coercions B (f i)) (hc : (Fintype.card ι : ℝ) ≤ Real.exp B') :
    bounded_integral_element_conjecture_hypothesis_coercions (B' + B) (∑ i, f i) := ⟨T.sum_bounded_by_exp f (fun i => (h i).1) hc, sum_mem fun i _ => (h i).2⟩
theorem integer_bounded_in_field (n : ℤ) (h : |(n : ℝ)| ≤ Real.exp B) : bounded_integral_element_conjecture_hypothesis_coercions B n := ⟨T.integer_bounded_in_field n h, intCast_mem _ n⟩
theorem height_bound_for_power (R k : ℕ) : bounded_integral_element_conjecture_hypothesis_coercions (k * R) ((R : ℂ) ^ k) := ⟨T.height_bound_for_power R k, pow_mem (natCast_mem _ R) k⟩
theorem root_bound {z : ℂ} {n : ℕ} (d : n ∣ 2 * κ.Q ^ 2) (hn : 0 < n) (h : z ^ n = 1) : bounded_integral_element_conjecture_hypothesis_coercions 0 z :=
  ⟨T.root_bound hn h, κ.un z (d.elim fun c e => by rw [e, pow_mul, h, one_pow])⟩
omit κ in
theorem exp_mul_eq_one {k : ℕ} {a : ℂ} (n : ℤ) (h : k * a = n) : ex a ^ k = 1 := by
  rw [← zpow_natCast, ← exp_mul_int, Int.cast_natCast, h, exp_int_one]
theorem algebraic_integer_scaling (q : ℚ) (n : ℤ) (h : 2 * κ.Q ^ 2 * q = n) : bounded_integral_element_conjecture_hypothesis_coercions 0 (ex q) := ⟨T.algebraic_integer_scaling q, κ.un _ (exp_mul_eq_one n (by exact_mod_cast h))⟩
def holds_free_lattice_evaluation (s : ℂ) (B : ℝ) (τ : triplet_structure g) : Prop := ∀ (y : fin_g_coproduct g → ℚ) (n : fin_g_coproduct g → ℤ), (∀ i, κ.Q * y i = n i) → bounded_integral_element_conjecture_hypothesis_coercions B (s * matrix_quadratic_form_bounds.coefficient_true_branch τ y)
theorem affine_transform (hτ : τ ∈ symm_implies g) (h : holds_free_lattice_evaluation s B τ) {R : ℕ} (hR : 0 < R) {F : (Fin g → ℤ) → ℂ} (hF : ∀ w, bounded_integral_element_conjecture_hypothesis_coercions 0 (F w))
    (hp : ∀ w e, F (w + (R : ℤ) • e) = F w) (a : Fin g → ℚ) (hQ : κ.Q = R) (n : Fin g → ℤ)
    (ha : ∀ j, R * a j = n j) :
    bounded_integral_element_conjecture_hypothesis_coercions (2 * g * R + B) (R ^ g * s * ∑' w, F w * E τ (torus_fourier_theta_series.cast_vec_int_to_rat w - fun i => (a i : ℂ))) := by
  let y : (Fin g → Fin R) → fin_g_coproduct g → ℚ := fun k => Sum.elim (fun j => (vector_x k j : ℚ) / R) a
  let q : (Fin g → Fin R) × (Fin g → Fin R) → ℚ := fun p => (∑ j, (a j / 2 - vector_x p.2 j) * vector_x p.1 j) / R
  have e : ∀ w, (R : ℂ) ^ g * s * (F w * E τ (torus_fourier_theta_series.cast_vec_int_to_rat w - fun i => (a i : ℂ))) =
      ∑ p, F (vector_x p.2) * ex (q p) * (s * term τ (fun i => y p.1 i) w) := fun w => by
    rw [mul_mul_mul_comm, four_R_le_A1R hR hp, Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => (Finset.sum_mul _ _ _).trans (Finset.sum_congr rfl fun r _ => ?_)
    rw [mul_mul_mul_comm, mul_mul_mul_comm _ (ex _), E, term, ← exp_addition_formula, ← exp_addition_formula]
    congr 2
    change _ = _ + ((torus_fourier_theta_series.cast_vec_int_to_rat w - fun i => (a i : ℂ)) ⬝ᵥ τ *ᵥ (torus_fourier_theta_series.cast_vec_int_to_rat w - fun i => (a i : ℂ)) / 2 + _ + _)
    generalize (torus_fourier_theta_series.cast_vec_int_to_rat w - fun i => (a i : ℂ)) ⬝ᵥ τ *ᵥ (torus_fourier_theta_series.cast_vec_int_to_rat w - fun i => (a i : ℂ)) / 2 = t
    rw [add_comm, add_assoc, add_left_comm]
    congr 1
    simp only [q, y, dotProduct, Finset.sum_div, Rat.cast_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [int_vec_to_complex_entry]
    ring
  rw [← tsum_mul_left, tsum_congr e, Summable.tsum_finsetSum fun p _ =>
    ((term_series_abs_summable hτ _).of_norm.mul_left _).mul_left _]
  refine sum_bounded_by_exp _ (fun p => ?_) (by convert nat_pow_le_exp R (2 * g) using 1 <;> simp [two_mul, pow_add])
  rw [tsum_mul_left, tsum_mul_left]
  simpa [eval_monomial_eq_theta, base_scale_factor] using mul (mul (hF (vector_x p.2)) (algebraic_integer_scaling (q p) (∑ j, (n j - 2 * R * vector_x p.2 j) * vector_x p.1 j) (by
    simp only [q, hQ, Finset.sum_div, Finset.mul_sum, Int.cast_sum]
    exact Finset.sum_congr rfl fun j _ => by push_cast; rw [← ha]; field_simp)))
    (h (y p.1) (Sum.elim (vector_x p.1) n) (by
      rw [hQ]; rintro (j | j)
      exacts [mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hR.ne'), ha j]))
theorem three_way_shifted_sum (hτ : τ ∈ symm_implies g) (h : holds_free_lattice_evaluation s B τ) {N M : ℕ} (hN : 0 < N) (hM : 0 < M) (hQ : κ.Q = 2 * N ^ 4 * M ^ 2)
    (X D S : Matrix (Fin g) (Fin g) ℤ)
    (hX : X * D = ((N : ℤ) ^ 2) • 1) {τ' : triplet_structure g} (h' : τ' ∈ symm_implies g)
    (e : τ' = ((N : ℂ) ^ 2)⁻¹ • ((torus_fourier_theta_series.map_ofReal_formula X)ᵀ * τ * torus_fourier_theta_series.map_ofReal_formula X + torus_fourier_theta_series.map_ofReal_formula S)) (c : separating_model_data g M) :
    bounded_integral_element_conjecture_hypothesis_coercions (g * N + (2 * g * (2 * N ^ 4 * M ^ 2 : ℕ) + B)) ((2 * N ^ 4 * M ^ 2 : ℕ) ^ g * s * rational_theta_series M τ' c) := by
  have n0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have m0 : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have inj : Function.Injective X.mulVec := fun a b hab => by
    refine sub_eq_zero.1 (eq_zero_of_mulVec_eq_zero (M := X) (fun h0 => ?_) (by rw [mulVec_sub, hab, sub_self]))
    have := congrArg det hX
    rw [det_mul, h0, zero_mul, det_smul, det_one, mul_one] at this
    exact absurd this.symm (by positivity)
  rw [rational_theta_series, eval_monomial_eq_theta, base_scale_factor, split hN (term_series_abs_summable h' _).of_norm, Finset.mul_sum]
  refine sum_bounded_by_exp _ (fun r => ?_) (by simpa using nat_pow_le_exp N g)
  let u : (Fin g → ℤ) → Fin g → ℤ := fun m => (M : ℤ) • (vector_x r + (N : ℤ) • m) - vector_x (c ∘ .inr)
  let φ : (Fin g → ℤ) → ℂ := fun m => ex ((((u m ⬝ᵥ S *ᵥ u m + 2 * N ^ 2 * (u m ⬝ᵥ vector_x (c ∘ .inl)) +
    N ^ 2 * (vector_x (c ∘ .inr) ⬝ᵥ vector_x (c ∘ .inl)) : ℤ) : ℚ) / (2 * N ^ 2 * M ^ 2) : ℚ))
  have h_vanishing_factor : ∀ m v, φ (m + (2 * N ^ 2 * M ^ 2 : ℤ) • v) = φ m := fun m v => by
    obtain ⟨t, ht⟩ : ∃ t, u (m + (2 * N ^ 2 * M ^ 2 : ℤ) • v) = u m + (2 * N ^ 2 * M ^ 2 : ℤ) • t :=
      ⟨(M * N : ℤ) • v, funext fun j => by simp [u]; ring⟩
    refine ex_periodic_mod_two (t ⬝ᵥ S *ᵥ u m + u m ⬝ᵥ S *ᵥ t + 2 * N ^ 2 * M ^ 2 * (t ⬝ᵥ S *ᵥ t) + 2 * N ^ 2 * (t ⬝ᵥ vector_x (c ∘ .inl))) ?_
    simp only [ht, add_dotProduct, mulVec_add, dotProduct_add, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    push_cast
    field_simp
    ring
  have sh : ∀ m v, X *ᵥ (m + (2 * N ^ 2 * M ^ 2 : ℤ) • D *ᵥ v) = X *ᵥ m + ((2 * N ^ 4 * M ^ 2 : ℕ) : ℤ) • v := fun m v => by
    rw [mulVec_add, mulVec_smul, mulVec_mulVec, hX, smul_mulVec, one_mulVec, smul_smul]
    congr 2
    push_cast
    ring
  convert affine_transform hτ h (R := 2 * N ^ 4 * M ^ 2) (by positivity) (F := Function.extend X.mulVec φ 0) (fun w => ?_) (fun w v => ?_)
    (fun i => -((X *ᵥ u 0) i : ℚ) / (N * M)) hQ (fun i => -(X *ᵥ u 0) i * (2 * N ^ 3 * M))
    (fun i => by push_cast; field_simp) using 2
  · refine Eq.trans (tsum_congr fun m => ?_) (inj.tsum_eq fun w hw => by_contra fun H => hw
      (mul_eq_zero_of_left (Function.extend_apply' φ (0 : (Fin g → ℤ) → ℂ) w H) _))
    have e1 : torus_fourier_theta_series.cast_vec_int_to_rat (vector_x r + (N : ℤ) • m) - (fun i => ((((c i : ℕ) : ℚ) / M : ℚ) : ℂ)) ∘ .inr = (M : ℂ)⁻¹ • torus_fourier_theta_series.cast_vec_int_to_rat (u m) := by
      ext j; simp [u, int_vec_to_complex_entry, vector_x]; field_simp
    have e2 : ∀ f : Fin g → fin_g_coproduct g, (fun i => ((((c i : ℕ) : ℚ) / M : ℚ) : ℂ)) ∘ f = (M : ℂ)⁻¹ • torus_fourier_theta_series.cast_vec_int_to_rat (vector_x (c ∘ f)) := fun f => by
      ext j; simp [int_vec_to_complex_entry, vector_x]; field_simp
    have g_inverse_lipschitz : (torus_fourier_theta_series.cast_vec_int_to_rat (X *ᵥ m) - fun i => ((-((X *ᵥ u 0) i : ℚ) / (N * M) : ℚ) : ℂ)) = ((N : ℂ) * M)⁻¹ • torus_fourier_theta_series.map_ofReal_formula X *ᵥ torus_fourier_theta_series.cast_vec_int_to_rat (u m) := by
      have : u m = u 0 + (N * M : ℤ) • m := funext fun j => by simp [u]; ring
      rw [int_matrix_vec_mul_compat_complex, this, mulVec_add, mulVec_smul]
      ext j; simp [int_vec_to_complex_entry]; field_simp; ring
    rw [inj.extend_apply, E, g_inverse_lipschitz, term, e1, e2, e2, ← exp_addition_formula, e]
    congr 1
    simp only [smul_mulVec, add_mulVec, mulVec_smul, smul_dotProduct, dotProduct_smul, dotProduct_add, smul_eq_mul,
      ← mulVec_mulVec, dotProduct_mulVec _ (torus_fourier_theta_series.map_ofReal_formula X)ᵀ, vecMul_transpose, int_matrix_vec_mul_compat_complex S, dot_product_preserves_integers]
    push_cast
    field_simp
    ring
  · by_cases H : ∃ m, X *ᵥ m = w
    · obtain ⟨m, rfl⟩ := H
      rw [inj.extend_apply]
      exact algebraic_integer_scaling _ (_ * (4 * N ^ 6 * M ^ 2)) (by
        rw [hQ, Int.cast_mul, mul_comm, div_mul_eq_mul_div, mul_div_assoc]; congr 1; push_cast; field_simp; ring)
    · rw [Function.extend_apply' _ _ _ H]
      exact integrable_zero_2
  · by_cases H : ∃ m, X *ᵥ m = w
    · obtain ⟨m, rfl⟩ := H
      rw [← sh, inj.extend_apply, inj.extend_apply, h_vanishing_factor]
    · rw [Function.extend_apply' _ _ _ H, Function.extend_apply']
      · rfl
      · rintro ⟨m, hm⟩
        exact H ⟨_, by rw [sh m (-v), hm, smul_neg, add_neg_cancel_right]⟩
theorem proportional_entries_from {M N : ℕ} {c : ℝ} {𝒯 : _} (b : Base g M c 𝒯) (hM : 0 < M) (hN : 0 < N) (hτ : τ ∈ symm_implies g) (s0 : s ≠ 0) (h : holds_free_lattice_evaluation s B τ)
    (hQ : κ.Q = 2 * N ^ 4 * M ^ 2)
    {α : matrix_over g ℚ} (hα : α ∈ symplecticGroup (Fin g) ℚ) (hd : ∀ i j, (α i j).den ∣ N) : ∃ s' ≠ 0, ∀ i,
      bounded_integral_element_conjecture_hypothesis_coercions (3 * g * N + 4 * g * (2 * N ^ 4 * M ^ 2 : ℕ) + 2 * B) (s' * Sum.elim (fun i => rational_theta_series M (mobius_transform_matrix_quadratic_form_bounds α τ) i ^ 2)
        (fun i => ((map_ofReal_formula α).toBlocks₂₁ * τ + (map_ofReal_formula α).toBlocks₂₂).det * rational_theta_series M τ i ^ 2) i) := by
  have n0 : (N : ℚ) ≠ 0 := by exact_mod_cast hN.ne'
  have n1 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  obtain ⟨A, hA : omega_is_good A = _⟩ := clear hd
  have sp : ∀ (α : matrix_over g ℚ) (A : matrix_over g ℤ), α ∈ symplecticGroup (Fin g) ℚ → omega_is_good A = (N : ℚ) • α →
      Aᵀ * J (Fin g) ℤ * A = (N : ℤ) ^ 2 • J (Fin g) ℤ := fun α A hα hA => intEmbed_injective (by
    rw [int_to_rat_mul, int_to_rat_mul, intEmbed_transpose, int_to_rat_smul, intEmbed_symplectic_form, hA, transpose_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm,
      SymplecticGroup.mem_iff'.1 hα, smul_smul, ← sq]; norm_cast)
  obtain ⟨γ, hγ⟩ := nodal_derivative_expansion A (by positivity) (sp α A hα hA)
  obtain ⟨l1, choice_q_H_pi_bound, -, m_divisible_by_three⟩ := helper_lemma g
  have hp := mul_mem (choice_q_H_pi_bound γ).1 hα
  have hP : omega_is_good (γ.1 * A) = (N : ℚ) • (omega_is_good γ.1 * α) := by rw [int_to_rat_mul, hA, mul_smul_comm]
  have ha : α = omega_is_good γ⁻¹.1 * (omega_is_good γ.1 * α) := by
    rw [← mul_assoc, ← int_to_rat_mul, ← Submonoid.coe_mul, inv_mul_cancel]
    simp [omega_is_good]
  have hs := sp _ _ hp hP
  rw [← fromBlocks_toBlocks (γ.1 * A), hγ] at hP hs
  generalize (γ.1 * A).toBlocks₁₁ = a, (γ.1 * A).toBlocks₁₂ = b', (γ.1 * A).toBlocks₂₂ = d, omega_is_good γ.1 * α = p, γ⁻¹ = δ at hP hs hp ha
  have ad : aᵀ * d = (N : ℤ) ^ 2 • 1 := by
    have := congrArg toBlocks₁₂ hs
    simpa [J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_smul] using this
  have mem_A_j_div_mem_A_j : ((N : ℂ)⁻¹ • (torus_fourier_theta_series.map_ofReal_formula a)ᵀ) * ((N : ℂ)⁻¹ • torus_fourier_theta_series.map_ofReal_formula d) = 1 := by
    rw [smul_mul_smul_comm, ← int_to_complex_matrix_transpose, ← map_mul, ad, torus_fourier_theta_series.numerator_map_smul, map_one, smul_smul]
    convert one_smul ℂ _; push_cast; field_simp
  have mp : map_ofReal_formula p = fromBlocks ((N : ℂ)⁻¹ • torus_fourier_theta_series.map_ofReal_formula a) ((N : ℂ)⁻¹ • torus_fourier_theta_series.map_ofReal_formula b') 0 ((N : ℂ)⁻¹ • torus_fourier_theta_series.map_ofReal_formula d) := by
    have := congrArg map_ofReal_formula hP
    rw [numerator_map_smul, integral_map_commutes_with_reduction, Rat.cast_natCast, ← inv_smul_eq_iff₀ n1] at this
    rw [← this]
    ext (i | i) (j | j) <;> simp [torus_fourier_theta_series.int_matrix_to_complex_entry]
  have ap : mobius_transform_matrix_quadratic_form_bounds p τ = ((N : ℂ)⁻¹ • torus_fourier_theta_series.map_ofReal_formula a * τ + (N : ℂ)⁻¹ • torus_fourier_theta_series.map_ofReal_formula b') * ((N : ℂ)⁻¹ • (torus_fourier_theta_series.map_ofReal_formula a)ᵀ) := by
    change ((map_ofReal_formula p).toBlocks₁₁ * τ + (map_ofReal_formula p).toBlocks₁₂) * ((map_ofReal_formula p).toBlocks₂₁ * τ + (map_ofReal_formula p).toBlocks₂₂)⁻¹ = _
    rw [mp, ← inv_eq_left_inv mem_A_j_div_mem_A_j]
    simp
  obtain ⟨p1, -, p2⟩ := (m_divisible_by_three p hp).2 τ hτ
  have bounded_of_succ : (map_ofReal_formula α).toBlocks₂₁ * τ + (map_ofReal_formula α).toBlocks₂₂ = den δ.1 (mobius_transform_matrix_quadratic_form_bounds p τ) * ((N : ℂ)⁻¹ • torus_fourier_theta_series.map_ofReal_formula d) := by
    rw [ha, mapMatrix_mul, integral_map_commutes_with_reduction, ← fromBlocks_toBlocks (torus_fourier_theta_series.map_ofReal_formula δ.1), mp, fromBlocks_multiply, ap, den, Matrix.add_mul,
      Matrix.mul_assoc, Matrix.mul_assoc, mem_A_j_div_mem_A_j, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂, Matrix.mul_zero, add_zero,
      Matrix.mul_one, Matrix.mul_add, Matrix.mul_assoc, add_assoc]
    rfl
  have t1 := three_way_shifted_sum hτ h hN hM hQ aᵀ d (b' * aᵀ) ad p1 (by
    rw [ap, map_mul, int_to_complex_matrix_transpose, transpose_transpose, smul_mul_assoc, ← smul_add, smul_mul_smul_comm, Matrix.add_mul, sq, mul_inv])
  obtain ⟨π, ζ, integer_matrix_one, -, total_scale⟩ := b.mono δ
  obtain ⟨t, t2, sum_bounded_by_next_growth⟩ := total_scale _ p1
  have d0 := ((choice_q_H_pi_bound δ).2 _ p1).1
  have q_bracket_bound : 8 * M ^ 2 ∣ 2 * κ.Q ^ 2 := ⟨N ^ 8 * M ^ 2, by rw [hQ]; ring⟩
  replace h := fun i : separating_model_data g M => h (fun j => ((i j : ℕ) : ℚ) / M) (fun j => (i j : ℕ) * (2 * N ^ 4 * M)) fun j => by
    rw [hQ]; push_cast; field_simp
  have pair_relation_def : 0 < 2 * N ^ 4 * M ^ 2 := by positivity
  rw [bounded_of_succ, ha, p2 _ (choice_q_H_pi_bound δ).1, ← l1, det_mul, det_smul, Fintype.card_fin]
  generalize 2 * N ^ 4 * M ^ 2 = R, (den δ.1 (mobius_transform_matrix_quadratic_form_bounds p τ)).det = Δ at *
  have bad_reduction_condition : (R : ℂ) ≠ 0 := by exact_mod_cast pair_relation_def.ne'
  refine ⟨(R ^ g * s) ^ 2 * N ^ g / Δ, by simp [bad_reduction_condition, s0, n1, d0], ?_⟩
  rintro (i | i)
  · obtain ⟨i, rfl⟩ := π.surjective i
    convert mul (mul (height_bound_for_power N g) (root_bound (z := t ^ 2 / Δ * ζ i ^ 2) q_bracket_bound (by positivity) ?_)) (pow (t1 i) 2) using 1
    · push_cast; ring
    · rw [Sum.elim_inl, sum_bounded_by_next_growth]; ring
    · rw [mul_pow, div_pow, ← t2, pow_right_comm (ζ i), integer_matrix_one, ← pow_mul, show 2 * (8 * M ^ 2) = 16 * M ^ 2 by ring, div_self, one_pow,
        one_mul]
      rw [t2]; exact pow_ne_zero _ d0
  · have indicator_vec : |((d.det : ℤ) : ℝ)| ≤ Real.exp ((2 * g : ℕ) * N) := by
      have := congrArg det ad
      rw [det_mul, det_smul, det_one, mul_one, Fintype.card_fin, ← pow_mul] at this
      refine le_trans ?_ (nat_pow_le_exp N _)
      exact_mod_cast Int.le_of_dvd (by positivity) ((abs_dvd _ _).2 (Dvd.intro_left _ this))
    refine mono (x := _) (by
      convert mul (mul (height_bound_for_power R (2 * g)) (integer_bounded_in_field _ indicator_vec)) (pow (h i) 2) using 1
      rw [Sum.elim_inr, show (torus_fourier_theta_series.map_ofReal_formula d).det = d.det from ((Int.castRingHom ℂ).map_det d).symm, rational_theta_series, inv_pow]
      field_simp
      ring) ?_
    push_cast
    nlinarith [show (0 : ℝ) ≤ g * N by positivity, show (0 : ℝ) ≤ g * R by positivity]
theorem all (Q_nonneg_diagonal : 0 < κ.Q) (h : T.holds_free_lattice_evaluation s B τ) (m : ∀ i, s * rational_theta_series κ.Q τ i ∈ κ.K) : holds_free_lattice_evaluation s B τ := fun y n e => ⟨h y, by
  have q0 : (κ.Q : ℚ) ≠ 0 := Nat.cast_ne_zero.2 Q_nonneg_diagonal.ne'
  have q_bracket_bound : (κ.Q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Q_nonneg_diagonal.ne'
  choose r a u using fun i => show ∃ (r : Fin κ.Q) (a : ℤ), n i = (r : ℕ) + κ.Q * a from
    ⟨⟨(n i).natMod κ.Q, Int.natMod_lt Q_nonneg_diagonal.ne'⟩, n i / κ.Q, (Int.emod_add_mul_ediv _ _).symm.trans
      (congrArg (· + _) (Int.toNat_of_nonneg (Int.emod_nonneg (n i) (by omega))).symm)⟩
  rw [show y = fun i => ((r i : ℕ) : ℚ) / κ.Q + a i from funext fun i => mul_left_cancel₀ q0 (by
    rw [e, u]; push_cast; field_simp), theta_shift_by_integer, mul_left_comm]
  refine mul_mem (κ.un _ (exp_mul_eq_one (∑ j, κ.Q * ((r (.inl j) : ℕ) * a (.inr j) - (r (.inr j) : ℕ) * a (.inl j) +
    κ.Q * (a (.inl j) * a (.inr j)))) ?_)) (m r)
  simp only [Finset.sum_div, Finset.mul_sum, Int.cast_sum]
  exact Finset.sum_congr rfl fun j _ => by push_cast; field_simp⟩
end almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.T.K
