module
public import Proofs.germ_derivations_valuation
public import Proofs.mv_poly_l1_norm

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.height_bound_roth_theorem
open MvPolynomial Matrix bounded_height_framework.V bounded_height_framework.V.adelic_transcendence_setup
open bounded_height_framework.height_bound_implications.algebraic_height_bounds_4 (choice_admissibility mv_polynomial_coefficient_sum_abs)
open Fintype (card)

namespace chain_to_height_bound_roth_theorem_4

theorem binom_mono (a : ℕ) {k k' : ℕ} (h : k ≤ k') : threshold_power a k ≤ threshold_power a k' :=
  Nat.pow_le_pow_right (by positivity) h

theorem subadditivity_inequality_cost_monotonicity_and_valuation_properties (a : ℕ) : 2 * threshold_power a 2 + 2 * threshold_power a 1 ≤ threshold_power a 3 := by
  unfold threshold_power
  have h : 1000 ≤ 1000 * (a + 1) := by omega
  generalize 1000 * (a + 1) = c at h
  have h1 : 2 * c ≤ c ^ 2 := by nlinarith
  have h2 : 2 * c ^ 2 ≤ c ^ 3 := by nlinarith [pow_pos (show 0 < c by omega) 2]
  nlinarith

theorem size_monotone_inductive_step_arithmetic {L L' : ℕ} (h : L ≤ L') : size L ≤ size L' :=
  Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos h)

theorem L_le_size_L (L : ℕ) : 2 ≤ size L ∧ L ≤ size L := by
  unfold size
  have h1 : 1 ≤ 2 ^ L := Nat.one_le_two_pow
  have h2 : L < 2 ^ L := Nat.lt_two_pow_self
  have h3 : 2 ^ L < 2 ^ 2 ^ L := Nat.lt_two_pow_self
  have h4 : 2 ^ 1 ≤ 2 ^ 2 ^ L := Nat.pow_le_pow_right two_pos h1
  omega

theorem double_n_le_pow_two (a : ℕ) : 2 * a ≤ 2 ^ a := by
  rcases a with _ | a
  · simp
  · have : a < 2 ^ a := Nat.lt_two_pow_self
    rw [pow_succ]
    omega

theorem property_monotone_in_b {σ : Type} {X b b' : ℕ} (hX : 1 ≤ X) (h : b ≤ b') {P : MvPolynomial σ ℤ} (hP : choice_admissibility X b P) :
    choice_admissibility X b' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right hX h)⟩

theorem quad_poly_satisfies {σ : Type} {X N : ℕ} (hX : 2 ≤ X) {P : MvPolynomial σ ℤ} (hd : P.totalDegree ≤ 2)
    (hl : mv_polynomial_coefficient_sum_abs P ≤ N) : choice_admissibility X (size N) P := by
  obtain ⟨h2, hN⟩ := L_le_size_L N
  refine ⟨hd.trans h2, hl.trans (hN.trans ?_)⟩
  calc size N ≤ 2 ^ size N := Nat.lt_two_pow_self.le
    _ ≤ X ^ size N := Nat.pow_le_pow_left hX _

theorem product_of_vars_degree_and_coeff_bound {σ : Type} (i j : σ) :
    (X i * X j : MvPolynomial σ ℤ).totalDegree ≤ 2 ∧ mv_polynomial_coefficient_sum_abs (X i * X j : MvPolynomial σ ℤ) ≤ 1 := by
  constructor
  · calc (X i * X j : MvPolynomial σ ℤ).totalDegree ≤ (X i : MvPolynomial σ ℤ).totalDegree + (X j).totalDegree :=
          totalDegree_mul _ _
      _ = 2 := by simp [totalDegree_X]
  · calc mv_polynomial_coefficient_sum_abs (X i * X j : MvPolynomial σ ℤ) ≤ mv_polynomial_coefficient_sum_abs (X i : MvPolynomial σ ℤ) * mv_polynomial_coefficient_sum_abs (X j : MvPolynomial σ ℤ) :=
          bounded_height_framework.height_bound_implications.algebraic_height_bounds_4.l1_norm_and_coefficient_bounds.mv_polynomial_l1_norm_mul_le _ _
      _ = 1 := by simp [X, bounded_height_framework.height_bound_implications.algebraic_height_bounds_4.l1_norm_and_coefficient_bounds.mv_polynomial_l1_norm_monomial]

section
variable {F : Type} [Field F] (𝒢 : Germ F)

theorem germ_monotone {a X L k L' k' : ℕ} (h : 𝒢.valuation_compatibility_state_machine_expansion a X L k) (ha : a ≤ L') (hL : L' + threshold_power a k' ≤ L + threshold_power a k) :
    𝒢.valuation_compatibility_state_machine_expansion a X L' k' := by
  obtain ⟨hs, -, hX, hH⟩ := h
  exact ⟨hs, ha, hX, fun H h_alg_indep_apply hS => hH H h_alg_indep_apply (property_monotone_in_b (by omega) (size_monotone_inductive_step_arithmetic hL) hS)⟩

end

section
variable {K F : Type} [Field K] [Field F] (z : pointed_stalk_hom K F)

theorem val_equals_phi (x : z.A) : z.val x = z.φ x := by
  simp [pointed_stalk_hom.val]

theorem valuation_maps_zero_to_zero_valuation_ring_hom_and_derivations : z.val 0 = 0 := by
  simpa using val_equals_phi z 0

theorem valuation_maps_one_to_one_valuation_ring_hom_and_derivations : z.val 1 = 1 := by
  simpa using val_equals_phi z 1

theorem valuation_preserves_multiplication_valuation_ring_hom_and_derivations {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x * y) = z.val x * z.val y := by
  have := val_equals_phi z (⟨x, hx⟩ * ⟨y, hy⟩)
  rw [map_mul] at this
  simpa [val_equals_phi z ⟨x, hx⟩, val_equals_phi z ⟨y, hy⟩] using this

theorem val_inverse {x : K} (hx : x ∈ z.A) (hx' : x⁻¹ ∈ z.A) (h0 : x ≠ 0) : z.val x⁻¹ = (z.val x)⁻¹ := by
  have h := valuation_preserves_multiplication_valuation_ring_hom_and_derivations z hx hx'
  rw [mul_inv_cancel₀ h0, valuation_maps_one_to_one_valuation_ring_hom_and_derivations] at h
  exact (eq_inv_of_mul_eq_one_right h.symm)

theorem val_preserves_matrix_product_height_bound_roth_theorem {μ ν ρ : Type} [Fintype ν] (M : Matrix μ ν K) (N : Matrix ν ρ K) (hM : ∀ i j, M i j ∈ z.A)
    (hN : ∀ i j, N i j ∈ z.A) : (M * N).map z.val = M.map z.val * N.map z.val := by
  let M' : Matrix μ ν z.A := Matrix.of fun i j => ⟨M i j, hM i j⟩
  let N' : Matrix ν ρ z.A := Matrix.of fun i j => ⟨N i j, hN i j⟩
  have hM' : M = M'.map z.A.subtype := by ext; rfl
  have hN' : N = N'.map z.A.subtype := by ext; rfl
  have boolean_component_weight : ∀ (α β : Type) (Q : Matrix α β z.A), (Q.map z.A.subtype).map z.val = Q.map z.φ := by
    intro α β Q; ext i j; exact val_equals_phi z (Q i j)
  rw [hM', hN', ← Matrix.map_mul, boolean_component_weight, boolean_component_weight, boolean_component_weight, Matrix.map_mul]

end

theorem smul_sum_pointwise {K κ : Type} [Field K] [CharZero K] [Fintype κ] (c : κ → K) (v : κ → Derivation ℚ K K)
    (x : K) : (∑ b, c b • v b) x = ∑ b, c b * v b x := by
  simp

end chain_to_height_bound_roth_theorem_4

open chain_to_height_bound_roth_theorem_4 in
theorem germ_dual_derivations_chain : chain_to_height_bound_roth_theorem_4 := by
  intro hR h_jacobian_comp F _ _ 𝒢 a X L κ _ _ t v r_expression hU h_indep_pair_7 left_kernel_of_one_minus_eps
  obtain ⟨hs, h_a_le_l, hX, -⟩ := id r_expression
  obtain ⟨hcard, ht⟩ := hU
  have hX1 : 1 ≤ X := by omega
  have hc := subadditivity_inequality_cost_monotonicity_and_valuation_properties a
  have h_binom_double_le_2 := binom_mono a (show 2 ≤ 3 by omega)
  have binom_mono_result := binom_mono a (show 0 ≤ 3 by omega)
  have h_cost_bound_4 : 1 ≤ threshold_power a 2 := Nat.one_le_pow _ _ (by positivity)
  have h_val_compat_2 : 𝒢.valuation_compatibility_state_machine_expansion a X L 2 := germ_monotone 𝒢 r_expression h_a_le_l (by omega)
  have valuation_compat_2 : 𝒢.valuation_compatibility_state_machine_expansion a X L 0 := germ_monotone 𝒢 r_expression h_a_le_l (by omega)
  have mono : ∀ {L₀ L₀' : ℕ} {f : 𝒢.K}, L₀ ≤ L₀' → 𝒢.constrained_simplex X L₀ f → 𝒢.constrained_simplex X L₀' f :=
    fun {L₀ L₀' f} h hf => (hR F 𝒢 a X L₀).1 X L₀' f hX1 le_rfl h hf
  have height_of_finite_family_nonneg : ∀ k, t k ≠ 0 := fun k h => (ht k).2 (by rw [h, valuation_maps_zero_to_zero_valuation_ring_hom_and_derivations])
  have h_smooth_scale_invariant : ∀ k, 𝒢.constrained_simplex X (L + 1) (t k)⁻¹ := fun k => ((hR F 𝒢 a X L).2.2.2.2.1 (t k) valuation_compat_2 (ht k).1).2
  have hvt : ∀ b k, 𝒢.constrained_simplex X (L + threshold_power a 2) (v b (t k)) := fun b k =>
    (hR F 𝒢 a X L).2.2.2.2.2.1 (t k) (v b) h_val_compat_2 (ht k).1 (fun i => h_indep_pair_7.2 b i)
  set M : Matrix κ κ 𝒢.K := Matrix.of fun b k => v b (t k) / t k with matrix_def_proof
  have h_valuation_subring_closure : ∀ b k, 𝒢.constrained_simplex X (L + threshold_power a 2 + threshold_power a 1) (M b k) := by
    intro b k
    have imaginary_part_inequality : 1 ≤ a := le_trans (Fintype.card_pos_iff.mpr ⟨b⟩) hcard
    have h := (hR F 𝒢 a X (L + threshold_power a 2)).2.2.2.1 (Fin 2) ![v b (t k), (t k)⁻¹] (MvPolynomial.X 0 * MvPolynomial.X 1) hs (by omega) hX
      (by rw [Fintype.card_fin]; exact (Nat.pow_le_pow_right two_pos imaginary_part_inequality : 2 ^ 1 ≤ 2 ^ a))
      (by intro l; fin_cases l; exacts [hvt b k, mono (by omega) (h_smooth_scale_invariant k)])
      (quad_poly_satisfies hX (product_of_vars_degree_and_coeff_bound 0 1).1 ((product_of_vars_degree_and_coeff_bound 0 1).2.trans (by omega)))
    simpa [M, div_eq_mul_inv] using h
  have mono_expansion_bound : 𝒢.valuation_compatibility_state_machine_expansion a X (L + threshold_power a 2 + threshold_power a 1) 2 := germ_monotone 𝒢 r_expression (by omega) (by omega)
  obtain ⟨-, h_exists_7, cardinality_bound_2⟩ := (h_jacobian_comp F 𝒢 a X _ mono_expansion_bound).2.1 κ M hcard h_valuation_subring_closure
  have h_det_is_unit_3 : IsUnit M.det := isUnit_iff_ne_zero.mpr left_kernel_of_one_minus_eps
  have mapped_poly_eq : M.map 𝒢.z.val = scaled_submatrix (𝒢.z.val ∘ t) (𝒢.prodLift_x v t) id := by
    ext b k
    simp only [Matrix.map_apply, M, Matrix.of_apply, scaled_submatrix, Germ.prodLift_x, Function.comp, id, div_eq_mul_inv]
    rw [valuation_preserves_multiplication_valuation_ring_hom_and_derivations _ (hvt b k).1 (h_smooth_scale_invariant k).1, val_inverse _ (ht k).1.1 (h_smooth_scale_invariant k).1 (height_of_finite_family_nonneg k)]
  have house_one_le_one_house_function_and_theta_polynomials : M.map 𝒢.z.val * M⁻¹.map 𝒢.z.val = 1 := by
    rw [← val_preserves_matrix_product_height_bound_roth_theorem _ _ _ (fun i j => (h_valuation_subring_closure i j).1) (fun i j => (h_exists_7 i j).1), Matrix.mul_nonsing_inv _ h_det_is_unit_3]
    exact Matrix.map_one _ (valuation_maps_zero_to_zero_valuation_ring_hom_and_derivations _) (valuation_maps_one_to_one_valuation_ring_hom_and_derivations _)
  have h_det_ne_zero_9 : (M.map 𝒢.z.val).det ≠ 0 := by
    intro h0
    have h := congrArg Matrix.det house_one_le_one_house_function_and_theta_polynomials
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h
    exact zero_ne_one h
  refine ⟨M⁻¹, ?_⟩
  intro v'
  have hv' : ∀ i, v' i = ∑ b, M⁻¹ i b • v b := fun i => rfl
  have h_matrix_identity_2 : ∀ i k, v' i (t k) = if i = k then t k else 0 := by
    intro i k
    have norm_bound_3 : ∀ b, v b (t k) = M b k * t k := fun b => by simp [M, div_mul_cancel₀ _ (height_of_finite_family_nonneg k)]
    rw [hv', smul_sum_pointwise]
    calc ∑ b, M⁻¹ i b * v b (t k) = (M⁻¹ * M) i k * t k := by
          rw [Matrix.mul_apply, Finset.sum_mul]
          exact Finset.sum_congr rfl fun b _ => by rw [norm_bound_3 b, mul_assoc]
      _ = _ := by rw [Matrix.nonsing_inv_mul _ h_det_is_unit_3, Matrix.one_apply]; split_ifs <;> simp
  refine ⟨fun i b => mono (by omega) (h_exists_7 i b), by rw [cardinality_bound_2, mapped_poly_eq], by rwa [← mapped_poly_eq], ⟨?_, fun i j => ?_⟩,
    h_matrix_identity_2, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg k
    have h := congrArg (fun d : Derivation ℚ 𝒢.K 𝒢.K => d (t k)) hg
    simp only [smul_sum_pointwise, h_matrix_identity_2, Derivation.zero_apply] at h
    simpa [height_of_finite_family_nonneg k] using h
  · let y : κ ⊕ κ → 𝒢.K := Sum.elim (M⁻¹ i) fun b => v b (𝒢.T j)
    let Q : MvPolynomial (κ ⊕ κ) ℤ := ∑ b, MvPolynomial.X (Sum.inl b) * MvPolynomial.X (Sum.inr b)
    have hQ : choice_admissibility X (size (L + threshold_power a 2 + threshold_power a 1 + threshold_power a 2)) Q := by
      refine quad_poly_satisfies hX ((totalDegree_finsetSum _ _).trans (Finset.sup_le fun b _ => (product_of_vars_degree_and_coeff_bound _ _).1))
        ((bounded_height_framework.height_bound_implications.algebraic_height_bounds_4.l1_norm_and_coefficient_bounds.mv_polynomial_l1_norm_finset_sum_le _ _).trans
          ((Finset.sum_le_sum fun b _ => (product_of_vars_degree_and_coeff_bound _ _).2).trans ?_))
      simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
      omega
    have h := (hR F 𝒢 a X (L + threshold_power a 2 + threshold_power a 1 + threshold_power a 2)).2.2.2.1 (κ ⊕ κ) y Q hs (by omega) hX
      (by rw [Fintype.card_sum]; have := double_n_le_pow_two a; omega)
      (by rintro (b | b); exacts [h_exists_7 i b, mono (by omega) (h_indep_pair_7.2 b j)]) hQ
    have he : aeval y Q = v' i (𝒢.T j) := by simp [Q, y, hv']
    rw [← he]
    exact mono (by omega) h
  · intro hI i k
    have hmem : ∀ i, v' i ∈ Submodule.span 𝒢.K (Set.range v) := fun i =>
      Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, rfl⟩)
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun 𝒢.K).mp (hI _ (hmem i) _ (hmem k))
    have h_forall_b_y : ∀ j, ⁅v' i, v' k⁆ (t j) = 0 := by
      intro j
      rw [Derivation.commutator_apply, h_matrix_identity_2 k j, h_matrix_identity_2 i j]
      by_cases hkj : k = j <;> by_cases hij : i = j <;> simp [hkj, hij, h_matrix_identity_2]
    have hcM : Matrix.vecMul c M = 0 := by
      funext j
      have h1 := h_forall_b_y j
      rw [← hc, smul_sum_pointwise] at h1
      simp only [Matrix.vecMul, dotProduct, M, Matrix.of_apply, Pi.zero_apply, ← mul_div_assoc]
      rw [← Finset.sum_div, h1, zero_div]
    have hc0 : c = 0 := by
      have h := congrArg (fun w => Matrix.vecMul w M⁻¹) hcM
      simpa only [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ h_det_is_unit_3, Matrix.vecMul_one,
        Matrix.zero_vecMul] using h
    rw [← hc, hc0]
    simp

end bounded_height_framework.V.height_bound_roth_theorem
