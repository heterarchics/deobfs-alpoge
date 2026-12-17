import Mathlib
import Proofs.galois_subgroup_conditions
import Proofs.matrix_spectrum_eigenvalue_bounds
import Proofs.countable_field_automorphism
import Proofs.complex_automorphism_extension

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.valuation_integrality_spectral
open Matrix

section
open Polynomial

theorem monic_polynomial_factorization_valuation_integrality_spectral (p : ℤ[X]) (hp : p.Monic) : ∃ (k : ℕ) (h : ℤ[X]), p = X ^ k * h ∧ h.Monic ∧ h.coeff 0 ≠ 0 := by
  obtain ⟨h, e, n⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp.ne_zero 0
  rw [map_zero, sub_zero] at e n
  exact ⟨_, h, e, (monic_X.pow _).of_mul_monic_left (e ▸ hp), fun z => n (X_dvd_iff.2 z)⟩

theorem polynomial_eval_bound_valuation_integrality_spectral {p : ℤ[X]} {c C : ℕ} (hd : p.natDegree ≤ c) (hc : ∀ i, |p.coeff i| ≤ C) {μ : ℂ} {B : ℕ} (hμ : ‖μ‖ ≤ B) :
    ‖(p.map (Int.castRingHom ℂ)).eval μ‖ ≤ ((c : ℝ) + 1) * C * ((B : ℝ) + 1) ^ c := by
  rw [eval_map, eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hd) μ]
  refine (norm_sum_le _ _).trans ?_
  have index_three : (0 : ℝ) ≤ B := B.cast_nonneg
  have : ∀ i ∈ Finset.range (c + 1), ‖(Int.castRingHom ℂ) (p.coeff i) * μ ^ i‖ ≤ C * ((B : ℝ) + 1) ^ c := fun i hi => by
    rw [norm_mul, norm_pow, eq_intCast, Complex.norm_intCast]
    refine mul_le_mul (by exact_mod_cast hc i) ((pow_le_pow_left₀ (norm_nonneg _) (hμ.trans (by linarith)) i).trans
      (pow_le_pow_right₀ (by linarith) (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)))) (by positivity) (by positivity)
  refine (Finset.sum_le_sum this).trans_eq ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast; ring

theorem bivariate_polynomial_eval_subtraction_complex (P : ℤ[X][X]) (q : ℤ[X]) (t : ℤ) (μ : ℂ) :
    ((P.map (evalRingHom t) - C (q.eval t)).map (Int.castRingHom ℂ)).eval μ =
      (lie_adjugation_intertwining.matrix_eigenspace_communication.ev P μ).eval (t : ℂ) - (q.map (Int.castRingHom ℂ)).eval (t : ℂ) := by
  rw [Polynomial.map_sub, eval_sub, map_C, eval_C, eval_intCast_map, Int.cast_id]
  congr 1
  exact RingHom.congr_fun (f := (evalRingHom μ).comp ((mapRingHom (Int.castRingHom ℂ)).comp (mapRingHom (evalRingHom t))))
    (g := (evalRingHom (t : ℂ)).comp ((evalRingHom (C μ)).comp (mapRingHom (mapRingHom (Int.castRingHom ℂ)))))
    (ringHom_ext' (ringHom_ext' (RingHom.ext_int _ _) (by simp)) (by simp)) P

theorem bivariate_eval_subtraction_ring_hom {R : Type} [CommRing R] (φ : ℤ →+* R) (P : ℤ[X][X]) (q : ℤ[X]) (t : ℤ) :
    (P.map (evalRingHom t) - C (q.eval t)).map φ = P.map (eval₂RingHom φ (φ t)) - C (q.eval₂ φ (φ t)) := by
  have e : φ.comp (evalRingHom t) = eval₂RingHom φ (φ t) := ringHom_ext (fun a => by simp) (by simp)
  rw [Polynomial.map_sub, map_C, Polynomial.map_map, e]
  exact congrArg (_ - C ·) (RingHom.congr_fun e q)
end

theorem matrix_vector_norm_bound_padic {n l : ℕ} [Fact l.Prime] {R : sq_matrix n ℚ_[l]} (hR : ∀ i j, ‖R i j‖ ≤ 1) (z : vec_2 n ℚ_[l]) : ‖R *ᵥ z‖ ≤ ‖z‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg z)).2 fun i => by
    simp only [mulVec, dotProduct]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg z) fun j _ =>
      (norm_mul_le _ _).trans ((mul_le_mul (hR i j) (norm_le_pi_norm z j) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))

theorem p_adic_projection_norm_inequality {n l : ℕ} [Fact l.Prime] (S e7_structure : sq_matrix n ℚ_[l]) (K V is_admissible_algebraic_number M : sq_matrix n ℤ) (finite_tiling_existence ρ : ℤ) (hq : finite_tiling_existence ≠ 0) (hρ : ρ ≠ 0)
    (hS : (finite_tiling_existence : ℚ_[l]) • (S - 1) = is_admissible_algebraic_number.map (Int.castRingHom ℚ_[l]))
    (hP : (ρ : ℚ_[l]) • (1 - e7_structure) = M.map (Int.castRingHom ℚ_[l]))
    (hK : V * is_admissible_algebraic_number * M = K * M) (differentiability_of_matrix_determinant : ¬ (l : ℤ) ∣ K.det) (hSP : S * e7_structure = e7_structure) (x : vec_2 n ℚ_[l]) :
    ‖x - e7_structure *ᵥ x‖ ≤ ‖S *ᵥ x - x‖ := by
  let ι : ℤ_[l] →+* ℚ_[l] := PadicInt.Coe.ringHom
  let peirce_condition := K.map (Int.castRingHom ℤ_[l])
  have hu : IsUnit peirce_condition.det := by
    have e : peirce_condition.det = ((K.det : ℤ) : ℤ_[l]) := (RingHom.map_det (Int.castRingHom ℤ_[l]) K).symm
    rw [e, PadicInt.isUnit_iff]
    exact le_antisymm (PadicInt.norm_le_one _) (not_lt.1 fun h => differentiability_of_matrix_determinant ((PadicInt.norm_int_lt_one_iff_dvd _).1 h))
  have nat_seq_to_real_seq : ∀ Z : sq_matrix n ℤ, (Z.map (Int.castRingHom ℤ_[l])).map ι = Z.map (Int.castRingHom ℚ_[l]) := fun Z =>
    Matrix.ext fun i j => by simp [ι]
  let R : sq_matrix n ℚ_[l] := (finite_tiling_existence : ℚ_[l]) • ((peirce_condition⁻¹ * V.map (Int.castRingHom ℤ_[l])).map ι)
  have hR : ∀ i j, ‖R i j‖ ≤ 1 := fun i j => by
    simp only [R, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, norm_mul]
    exact (mul_le_mul (Padic.norm_int_le_one finite_tiling_existence) (PadicInt.norm_le_one _) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have e1 : (S - 1) * (1 - e7_structure) = S - 1 := by rw [mul_sub, mul_one, sub_mul, one_mul, hSP, sub_self, sub_zero]
  have product_triple_homomorphism : (ρ : ℚ_[l]) ≠ 0 := Int.cast_ne_zero.2 hρ
  have e2 : 1 - e7_structure = (ρ : ℚ_[l])⁻¹ • M.map (Int.castRingHom ℚ_[l]) := by rw [← hP, smul_smul, inv_mul_cancel₀ product_triple_homomorphism, one_smul]
  have g_inverse_lipschitz : (peirce_condition⁻¹).map ι * peirce_condition.map ι = 1 := by
    rw [← Matrix.map_mul, Matrix.nonsing_inv_mul _ hu, Matrix.map_one _ (map_zero ι) (map_one ι)]
  have q0 : (finite_tiling_existence : ℚ_[l]) ≠ 0 := Int.cast_ne_zero.2 hq
  have e0 : S - 1 = (finite_tiling_existence : ℚ_[l])⁻¹ • is_admissible_algebraic_number.map (Int.castRingHom ℚ_[l]) := by rw [← hS, smul_smul, inv_mul_cancel₀ q0, one_smul]
  have key : R * (S - 1) = 1 - e7_structure := by
    calc R * (S - 1) = R * (S - 1) * (1 - e7_structure) := by rw [mul_assoc, e1]
      _ = (ρ : ℚ_[l])⁻¹ • ((peirce_condition⁻¹).map ι * (V * is_admissible_algebraic_number * M).map (Int.castRingHom ℚ_[l])) := by
          rw [e0, e2]
          simp only [R, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.map_mul, nat_seq_to_real_seq, mul_assoc]
          congr 1
          field_simp
      _ = 1 - e7_structure := by rw [hK, Matrix.map_mul, ← nat_seq_to_real_seq K, ← mul_assoc, g_inverse_lipschitz, one_mul, e2]
  have h1 : (S - 1) *ᵥ x = S *ᵥ x - x := by rw [sub_mulVec, one_mulVec]
  calc ‖x - e7_structure *ᵥ x‖ = ‖R *ᵥ (S *ᵥ x - x)‖ := by rw [← h1, mulVec_mulVec, key, sub_mulVec, one_mulVec]
    _ ≤ _ := matrix_vector_norm_bound_padic hR _

section
open Polynomial

theorem negated_multiset_product_norm_bound {s : Multiset ℂ} {shift_le_out : ℝ} (h1 : 0 ≤ shift_le_out) (h : ∀ a ∈ s, ‖a‖ ≤ shift_le_out) :
    ‖(s.map fun a => (0 : ℂ) - a).prod‖ ≤ shift_le_out ^ Multiset.card s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, norm_mul, Multiset.card_cons, pow_succ]
    calc _ ≤ shift_le_out * shift_le_out ^ Multiset.card s := mul_le_mul (by rw [zero_sub, norm_neg]; exact h a (Multiset.mem_cons_self a s))
          (ih fun b hb => h b (Multiset.mem_cons_of_mem hb)) (norm_nonneg _) h1
      _ = _ := by ring

theorem adic_integer_matrix_cofactor_bound {n : ℕ} (A : sq_matrix n ℤ) (S : Set ℂ) (hS : S.Finite)
    (ex : ∀ good_point_struct M2 : sq_matrix n ℂ, (∀ μ ∈ S, ∀ v, A.map (Int.castRingHom ℂ) *ᵥ v = μ • v → good_point_struct *ᵥ v = M2 *ᵥ v) → good_point_struct = M2)
    (y : ℤ[X]) (hy : ∀ μ ∈ S, (y.map (Int.castRingHom ℂ)).eval μ = 0 ↔ μ = 0) :
    ∃ (ρ : ℤ) (V : sq_matrix n ℤ), ρ ≠ 0 ∧ (V * aeval A y) * (V * aeval A y) = ρ • (V * aeval A y) ∧
      A * (ρ • 1 - V * aeval A y) = 0 ∧ ∀ shift_le_out : ℝ, 1 ≤ shift_le_out → (∀ μ ∈ S, ‖(y.map (Int.castRingHom ℂ)).eval μ‖ ≤ shift_le_out) →
        |(ρ : ℝ)| ≤ shift_le_out ^ n := by
  set ι := Int.castRingHom ℂ
  set Z := aeval A y
  have hZc : Z.map ι = aeval (A.map ι) (y.map ι) := lie_adjugation_intertwining.matrix_eigenspace_communication.map_weight_support_and_adic_conditions_3 ι A y
  obtain ⟨k, h, hχ, hm, h0⟩ := monic_polynomial_factorization_valuation_integrality_spectral Z.charpoly (charpoly_monic Z)
  set ρ := h.coeff 0
  set V : sq_matrix n ℤ := -aeval Z h.divX
  set point_y_coordinate : ℂ → ℂ := fun μ => (y.map ι).eval μ
  have ev : ∀ μ v, A.map ι *ᵥ v = μ • v → Z.map ι *ᵥ v = point_y_coordinate μ • v := fun μ v e => by
    rw [hZc]; exact lie_adjugation_intertwining.matrix_eigenspace_communication.aeval_eigenvector_eigenvalue_parametric_polynomial_construction_3 e _
  have hc : (Z.map ι).charpoly = X ^ k * h.map ι := by rw [charpoly_map, hχ, Polynomial.map_mul, Polynomial.map_pow, map_X]
  have bounded_integral_power_and_root : ∀ μ ∈ S, ∀ v, v ≠ 0 → A.map ι *ᵥ v = μ • v → μ ≠ 0 → (h.map ι).eval (point_y_coordinate μ) = 0 := fun μ m v z e n => by
    have t := lie_adjugation_intertwining.matrix_eigenspace_communication.aeval_eigenvector_eigenvalue_parametric_polynomial_construction_3 (ev μ v e) (Z.map ι).charpoly
    rw [aeval_self_charpoly, zero_mulVec] at t
    have t' := (smul_eq_zero.1 t.symm).resolve_right z
    rw [hc, eval_mul, eval_pow, eval_X] at t'
    exact (mul_eq_zero.1 t').resolve_left (pow_ne_zero _ (mt (hy μ m).1 n))
  have hd : ∀ w : ℂ, (h.map ι).eval w = w * (h.divX.map ι).eval w + ρ := fun w => by
    conv_lhs => rw [← X_mul_divX_add h]
    simp [ρ]
  have hM : ∀ μ v, A.map ι *ᵥ v = μ • v → (V * Z).map ι *ᵥ v = ((ρ : ℂ) - (h.map ι).eval (point_y_coordinate μ)) • v := fun μ v e => by
    have eval_at_point_derivation_wronskian_galois_invariance : V.map ι = -aeval (Z.map ι) (h.divX.map ι) := by
      rw [Matrix.map_neg _ (map_neg ι), lie_adjugation_intertwining.matrix_eigenspace_communication.map_weight_support_and_adic_conditions_3]
    rw [Matrix.map_mul, ← mulVec_mulVec, ev μ v e, mulVec_smul, eval_at_point_derivation_wronskian_galois_invariance, neg_mulVec, lie_adjugation_intertwining.matrix_eigenspace_communication.aeval_eigenvector_eigenvalue_parametric_polynomial_construction_3 (ev μ v e), hd, smul_neg,
      smul_smul, ← neg_smul]
    congr 1; ring
  have mv : ∀ μ ∈ S, ∀ v, v ≠ 0 → A.map ι *ᵥ v = μ • v →
      ((ρ : ℂ) - (h.map ι).eval (point_y_coordinate μ) = 0 ∧ μ = 0) ∨ ((ρ : ℂ) - (h.map ι).eval (point_y_coordinate μ) = ρ ∧ μ ≠ 0) := fun μ m v z e => by
    by_cases n : μ = 0
    · left; refine ⟨?_, n⟩
      rw [show point_y_coordinate μ = 0 from (hy μ m).2 n, hd, zero_mul, zero_add, sub_self]
    · right; exact ⟨by rw [bounded_integral_power_and_root μ m v z e n, sub_zero], n⟩
  have inj : Function.Injective fun M : sq_matrix n ℤ => M.map ι := Matrix.map_injective (Int.castRingHom ℂ).injective_int
  refine ⟨ρ, V, h0, inj (ex ((V * Z * (V * Z)).map ι) ((ρ • (V * Z)).map ι) fun μ m v e => ?_),
    inj (ex ((A * (ρ • 1 - V * Z)).map ι) ((0 : sq_matrix n ℤ).map ι) fun μ m v e => ?_), fun shift_le_out bound_iterated hb => ?_⟩
  · obtain rfl | z := eq_or_ne v 0
    · simp
    rw [Matrix.map_mul, ← mulVec_mulVec, hM μ v e, mulVec_smul, hM μ v e, smul_smul,
      show (ρ • (V * Z)).map ι = (ρ : ℂ) • (V * Z).map ι from Matrix.ext fun i j => by
        rw [Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, smul_eq_mul, map_mul, eq_intCast], smul_mulVec, hM μ v e, smul_smul]
    rcases mv μ m v z e with ⟨t, -⟩ | ⟨t, -⟩ <;> rw [t] <;> ring_nf
  · obtain rfl | z := eq_or_ne v 0
    · simp
    rw [Matrix.map_zero _ (map_zero ι), zero_mulVec, Matrix.map_mul, ← mulVec_mulVec,
      show (ρ • 1 - V * Z).map ι = (ρ : ℂ) • 1 - (V * Z).map ι from Matrix.ext fun i j => by
        rw [Matrix.map_apply, Matrix.sub_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.map_apply, map_sub,
          smul_eq_mul, smul_eq_mul, map_mul, eq_intCast, Matrix.one_apply, Matrix.one_apply]
        split_ifs <;> simp, sub_mulVec, smul_mulVec, one_mulVec, hM μ v e, ← sub_smul,
      mulVec_smul, e, smul_smul]
    rcases mv μ m v z e with ⟨t, t'⟩ | ⟨t, t'⟩
    · rw [t', mul_zero, zero_smul]
    · rw [t, sub_self, zero_mul, zero_smul]
  have exists_integer_valued_element_sharing_kernel := IsAlgClosed.splits (h.map ι)
  have monic_root_height_bound : ∀ ν ∈ (h.map ι).roots, ‖ν‖ ≤ shift_le_out := fun ν hν => by
    have height_zero_real : (h.map ι).eval ν = 0 := (mem_roots (hm.map ι).ne_zero).1 hν
    have r1 : (Z.map ι).charpoly.eval ν = 0 := by rw [hc, eval_mul, height_zero_real, mul_zero]
    rw [eval_charpoly] at r1
    obtain ⟨v, z, boolean_component_weight⟩ := Matrix.exists_mulVec_eq_zero_iff.2 r1
    have e : Z.map ι *ᵥ v = ν • v := by
      rw [sub_mulVec, sub_eq_zero] at boolean_component_weight
      rw [← boolean_component_weight]; funext i; simp [mulVec_diagonal]
    let Φ : ℂ[X] := ∏ rr ∈ hS.toFinset, (X - C (point_y_coordinate rr))
    have h1 : aeval (Z.map ι) Φ = 0 := ex _ _ fun μ m w e' => by
      rw [lie_adjugation_intertwining.matrix_eigenspace_communication.aeval_eigenvector_eigenvalue_parametric_polynomial_construction_3 (ev μ w e'), zero_mulVec, eval_prod]
      rw [Finset.prod_eq_zero (hS.mem_toFinset.2 m) (by simp), zero_smul]
    have h2 := lie_adjugation_intertwining.matrix_eigenspace_communication.aeval_eigenvector_eigenvalue_parametric_polynomial_construction_3 e Φ
    rw [h1, zero_mulVec] at h2
    have h3 := (smul_eq_zero.1 h2.symm).resolve_right z
    rw [eval_prod, Finset.prod_eq_zero_iff] at h3
    obtain ⟨rr, m, t⟩ := h3
    simp only [eval_sub, eval_X, eval_C, sub_eq_zero] at t
    exact t ▸ hb rr (hS.mem_toFinset.1 m)
  have e0 : (ρ : ℂ) = ((h.map ι).roots.map fun a => (0 : ℂ) - a).prod := by
    rw [← exists_integer_valued_element_sharing_kernel.eval_eq_prod_roots_of_monic (hm.map ι) 0, ← coeff_zero_eq_eval_zero, coeff_map]
    rfl
  have c1 : Multiset.card (h.map ι).roots ≤ n := by
    rw [splits_iff_card_roots.1 exists_integer_valued_element_sharing_kernel, natDegree_map_eq_of_injective (Int.castRingHom ℂ).injective_int]
    have := charpoly_natDegree_eq_dim Z
    rw [hχ, (monic_X.pow k).natDegree_mul hm, natDegree_X_pow, Fintype.card_fin] at this
    omega
  calc |(ρ : ℝ)| = ‖(ρ : ℂ)‖ := (Complex.norm_intCast ρ).symm
    _ ≤ shift_le_out ^ Multiset.card (h.map ι).roots := e0 ▸ negated_multiset_product_norm_bound (by linarith) monic_root_height_bound
    _ ≤ shift_le_out ^ n := pow_le_pow_right₀ bound_iterated c1
end

section
open Polynomial lie_adjugation_intertwining.matrix_eigenspace_communication almost_complex_lattice_automorphic.L
open frobenius_lift_framework (map_int_to_rat is_clearable_by_scaling)

theorem nat_pow_lower_bound_valuation_integrality_spectral (K B : ℕ) : K ≤ (B + 2) ^ K := K.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) K)

theorem eval_integer_poly_bound {p : ℤ[X]} {c C : ℕ} (hd : p.natDegree ≤ c) (hc : ∀ i, |p.coeff i| ≤ C) {z c' : ℕ} (hz : z ≤ c') :
    |p.eval (z : ℤ)| ≤ ((c + 1) * C * (c' + 1) ^ c : ℕ) := by
  have t := polynomial_eval_bound_valuation_integrality_spectral hd hc (μ := (z : ℂ)) (B := c') (by rw [Complex.norm_natCast]; exact_mod_cast hz)
  rw [show ((z : ℂ)) = (((z : ℤ) : ℤ) : ℂ) by push_cast; rfl, eval_intCast_map, eq_intCast, Complex.norm_intCast] at t
  exact_mod_cast t

theorem aeval_eq_eval_int_to_rat_valuation_integrality_spectral (p : ℤ[X]) (t : ℤ) : aeval (t : ℚ) p = ((p.eval t : ℤ) : ℚ) := by
  rw [aeval_def, eval₂_at_intCast, eq_intCast, Int.cast_id]

theorem matrix_eval_inverse_decomposition {n : ℕ} (G : sq_matrix n ℤ[X]) (Q_nonneg_diagonal : ℤ) (hG : ∀ i j, (G i j).coeff 0 = if i = j then Q_nonneg_diagonal else 0) (N w : ℤ)
    (q : ℤ[X]) (u' : ℤ) (hq : q.eval (Q_nonneg_diagonal * N * w) = Q_nonneg_diagonal * u') (hu : u' ≠ 0) (hQ : Q_nonneg_diagonal ≠ 0) :
    ∃ H : sq_matrix n ℤ, (((q.eval (Q_nonneg_diagonal * N * w) : ℤ) : ℚ))⁻¹ • G.map (aeval ((Q_nonneg_diagonal * N * w : ℤ) : ℚ)) =
      (u' : ℚ)⁻¹ • (1 + ((N * w : ℤ) : ℚ) • map_int_to_rat H) := by
  have k : ∀ i j, ∃ h : ℤ, (G i j).eval (Q_nonneg_diagonal * N * w) = (if i = j then Q_nonneg_diagonal else 0) + Q_nonneg_diagonal * N * w * h := fun i j => by
    obtain ⟨h, e⟩ := sub_dvd_eval_sub (Q_nonneg_diagonal * N * w) 0 (G i j)
    exact ⟨h, by rw [← hG, coeff_zero_eq_eval_zero, ← sub_eq_iff_eq_add', e, sub_zero]⟩
  choose H hH using k
  refine ⟨Matrix.of H, Matrix.ext fun i j => ?_⟩
  have q0 : (Q_nonneg_diagonal : ℚ) ≠ 0 := Int.cast_ne_zero.2 hQ
  have u0 : (u' : ℚ) ≠ 0 := Int.cast_ne_zero.2 hu
  simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul, map_int_to_rat, Matrix.of_apply,
    aeval_eq_eval_int_to_rat_valuation_integrality_spectral, hH, hq]
  split_ifs <;> push_cast <;> field_simp <;> ring


theorem exp_map_scalar_diff {n l : ℕ} [Fact l.Prime] {c : ℤ} {X W : sq_matrix n ℚ} {Y : sq_matrix n ℤ} (h : (c : ℚ) • (X - W) = map_int_to_rat Y) :
    (c : ℚ_[l]) • (E.theta_linear_map X - E.theta_linear_map W) = Y.map (Int.castRingHom ℚ_[l]) := Matrix.ext fun i j => by
  have := congrArg (fun r : ℚ => (r : ℚ_[l])) (congrFun (congrFun h i) j)
  simpa [E.theta_linear_map, map_int_to_rat] using this

theorem exp_map_one_is_one {n l : ℕ} [Fact l.Prime] : (E.theta_linear_map (1 : sq_matrix n ℚ) : sq_matrix n ℚ_[l]) = 1 := Matrix.map_one _ Rat.cast_zero Rat.cast_one

theorem rational_approximation_mod_p_existence : global_element_property := by
  intro D
  have a2 : matrix_quadratic_form_bounds.F.countable_subfield_galois_property_irreducible_component_dimension_3 := matrix_quadratic_form_bounds.F.main_implication_4_2 matrix_quadratic_form_bounds.F.countable_subfield_automorphism_extension_main
  obtain ⟨c, h_existence_2⟩ := existence_for_finite_set a2 (1 + D.n + D.n)
  obtain ⟨e1, he1⟩ : ∃ e, e = (c + 1) + c + (c + 1) * c := ⟨_, rfl⟩
  obtain ⟨e2, e2_intertwining⟩ : ∃ e, e = (c + 1) + (1 + e1) + c := ⟨_, rfl⟩
  refine ⟨c + e1 + e2 * D.n, fun 𝔱 x B a f d normalized_cross_term hT => ?_⟩
  set ι := Int.castRingHom ℂ
  set matrix_def_3 := ad D.L ℤ a
  set local_chart_independence_structure := matrix_def_3.map ι
  have q_bracket_bound : ad D.L ℚ (cast_vec_int_to_rat a) = map_int_to_rat matrix_def_3 := (galois_descent_framework.galois_eigenvalue_adjoint_action.map_ad_map (Int.castRingHom ℚ) a).symm
  have hA : (ad D.L ℚ (cast_vec_int_to_rat a)).map (Rat.cast : ℚ → ℂ) = local_chart_independence_structure := q_bracket_bound ▸ Matrix.ext fun _ _ => Rat.cast_intCast _
  have hx : x ∈ D.X := normalized_cross_term.1
  have H : transfer_structure_congruence.spectral_sl2_analytic D x (cast_vec_int_to_rat a) := by
    show ad D.L ℝ x *ᵥ int_to_rat_coe (cast_vec_int_to_rat a) = 0
    refine Submodule.span_induction (p := fun y _ => ad D.L ℝ y *ᵥ int_to_rat_coe (cast_vec_int_to_rat a) = 0) ?_ ?_ ?_ ?_ normalized_cross_term.2.2
    · rintro _ ⟨b, hb, rfl⟩
      rw [ad_antisymmetric_simultaneous_diagonalization_lie, ad_real_commutes_with_coe, coe_matrix_vecMul_commute, show ad D.L ℚ (cast_vec_int_to_rat a) *ᵥ b = 0 from ((hT.ker b).1.1 hb)]
      funext i; simp [int_to_rat_coe]
    · rw [ad_zero_simultaneous_diagonalization_lie, zero_mulVec]
    · intro y z _ _ hy hz; rw [ad_additive_adjoint_structure_constants, add_mulVec, hy, hz, add_zero]
    · intro r y _ hy; rw [ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec, hy, smul_zero]
  have exponential_map_on_endomorphisms := @ex D x hx (cast_vec_int_to_rat a) H local_chart_independence_structure hA
  have ex' : ∀ good_point_struct M2 : sq_matrix D.n ℂ, (∀ μ ∈ multiplicative_submultiplicative local_chart_independence_structure, ∀ v, local_chart_independence_structure *ᵥ v = μ • v → good_point_struct *ᵥ v = M2 *ᵥ v) → good_point_struct = M2 :=
    fun good_point_struct M2 hh => exponential_map_on_endomorphisms fun μ m _ v k => hh μ m v k
  obtain ⟨s1, s2, cancellation_mod_three⟩ := closure_transfer_across_spans matrix_def_3
  have hfr : ∀ (μ : ℂ) v, v ≠ 0 → local_chart_independence_structure *ᵥ v = μ • v → ‖μ‖ ≤ B := fun μ v z e => by
    have t := aeval_eigenvector_eigenvalue_parametric_polynomial_construction_3 e (f.map ι)
    rw [← map_weight_support_and_adic_conditions_3, hT.to_mvpolynomial.2.2.2.1, Matrix.map_zero _ (map_zero ι), zero_mulVec] at t
    have t' := (smul_eq_zero.1 t.symm).resolve_right z
    refine hT.to_mvpolynomial.2.2.2.2 μ (mem_rootSet.2 ⟨hT.to_mvpolynomial.1.ne_zero, ?_⟩)
    rw [aeval_def, eval₂_eq_eval_map, algebraMap_int_eq]; exact t'
  have h_exists_bound : ∀ μ ∈ multiplicative_submultiplicative local_chart_independence_structure, ‖μ‖ ≤ B := fun μ m => by
    rcases m with rfl | ⟨v, z, e | e⟩
    · simp
    · exact hfr μ v z e
    · exact norm_neg μ ▸ hfr (-μ) v z (by rw [neg_smul, ← e, neg_mulVec, neg_neg])
  obtain ⟨P, q, m, z₀, u⟩ := h_existence_2 (multiplicative_submultiplicative local_chart_independence_structure) B s1 s2 fun μ hμ => ⟨(cancellation_mod_three μ hμ).1, h_exists_bound μ hμ, (cancellation_mod_three μ hμ).2⟩
  obtain ⟨h_divides_2, hPc, hqs, hm0, hz₀, zero_character_bounded_denominator, hqz⟩ := u.sz
  have hy0 : ∀ μ ∈ multiplicative_submultiplicative local_chart_independence_structure, ((P.map (evalRingHom (z₀ : ℤ)) - C (q.eval (z₀ : ℤ))).map ι).eval μ = 0 ↔ μ = 0 := fun μ hμ => by
    rw [bivariate_polynomial_eval_subtraction_complex, Int.cast_natCast, ← u.zero (.inl rfl), sub_eq_zero]
    exact ⟨fun t => u.inj hμ (.inl rfl) t, fun t => t ▸ rfl⟩
  obtain ⟨ρ, V, h_delta_bound_3, m_le_m_sq, h_extra_26, num_den_bound⟩ := adic_integer_matrix_cofactor_bound matrix_def_3 (multiplicative_submultiplicative local_chart_independence_structure) s1 ex' _ hy0
  obtain ⟨C1, h_c1_eq⟩ : ∃ C1 : ℕ, C1 = (c + 1) * (B + 2) ^ c * (c + 1) ^ c := ⟨_, rfl⟩
  have hqc : ∀ i, |q.coeff i| ≤ ((B + 2) ^ c : ℕ) := hqs.2
  have hQz : |q.eval (z₀ : ℤ)| ≤ C1 := h_c1_eq ▸ eval_integer_poly_bound hqs.1 hqc hz₀
  have hPz : ∀ k, |(P.coeff k).eval (z₀ : ℤ)| ≤ C1 := fun k => h_c1_eq ▸ eval_integer_poly_bound (hPc k).1 (hPc k).2 hz₀
  have h_directed : (P.map (evalRingHom (z₀ : ℤ)) - C (q.eval (z₀ : ℤ))).natDegree ≤ c :=
    (natDegree_sub_le _ _).trans (max_le ((natDegree_map_le (f := evalRingHom (z₀ : ℤ)) (p := P)).trans h_divides_2) (by rw [natDegree_C]; exact Nat.zero_le _))
  have hyc : ∀ i, |(P.map (evalRingHom (z₀ : ℤ)) - C (q.eval (z₀ : ℤ))).coeff i| ≤ ((2 * C1 : ℕ) : ℤ) := fun i => by
    rw [coeff_sub, coeff_map, coeff_C, coe_evalRingHom, sub_eq_add_neg]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg]
    push_cast
    split_ifs
    · linarith [hPz i, hQz]
    · rw [abs_zero]; linarith [hPz i, abs_nonneg ((P.coeff i).eval (z₀ : ℤ))]
  obtain ⟨shift_le_out, h_bound_89⟩ : ∃ shift_le_out : ℕ, shift_le_out = (c + 1) * (2 * C1) * (B + 1) ^ c := ⟨_, rfl⟩
  have c1_positive : 0 < C1 := by rw [h_c1_eq]; positivity
  have h_shift_pos : 0 < shift_le_out := by rw [h_bound_89]; positivity
  have rho_pow_pos : ρ.natAbs ≤ shift_le_out ^ D.n := by
    have t := num_den_bound shift_le_out (by exact_mod_cast h_shift_pos) fun μ hμ => (polynomial_eval_bound_valuation_integrality_spectral h_directed hyc (h_exists_bound μ hμ)).trans_eq (by rw [h_bound_89]; push_cast; ring)
    have : (ρ.natAbs : ℝ) ≤ (shift_le_out : ℝ) ^ D.n := by rw [Nat.cast_natAbs]; push_cast; exact t
    exact_mod_cast this
  refine ⟨(q.eval 0 * q.eval (z₀ : ℤ) * ρ).natAbs, Int.natAbs_pos.2 (mul_ne_zero (mul_ne_zero zero_character_bounded_denominator hqz) h_delta_bound_3), ?_, ?_⟩
  · rw [Int.natAbs_mul, Int.natAbs_mul]
    have k_leq_R_bound : 2 ≤ B + 2 := by omega
    have h1 : (q.eval 0).natAbs ≤ (B + 2) ^ c := by
      have := hqc 0
      rw [coeff_zero_eq_eval_zero] at this
      exact Int.ofNat_le.1 (by rw [Int.natCast_natAbs]; exact_mod_cast this)
    have h2 : (q.eval (z₀ : ℤ)).natAbs ≤ C1 := Int.ofNat_le.1 (by rw [Int.natCast_natAbs]; exact hQz)
    have spectrum_map_comp_3 : C1 ≤ (B + 2) ^ e1 := by
      rw [h_c1_eq, he1, pow_add, pow_add, pow_mul]
      exact Nat.mul_le_mul (Nat.mul_le_mul (nat_pow_lower_bound_valuation_integrality_spectral _ _) le_rfl) (Nat.pow_le_pow_left (nat_pow_lower_bound_valuation_integrality_spectral _ _) _)
    have h_l1_norm_height : shift_le_out ≤ (B + 2) ^ e2 := by
      calc shift_le_out = (c + 1) * (2 * C1) * (B + 1) ^ c := h_bound_89
        _ ≤ (B + 2) ^ (c + 1) * ((B + 2) ^ 1 * (B + 2) ^ e1) * (B + 2) ^ c :=
          Nat.mul_le_mul (Nat.mul_le_mul (nat_pow_lower_bound_valuation_integrality_spectral _ _) (Nat.mul_le_mul (by rw [pow_one]; exact k_leq_R_bound) spectrum_map_comp_3)) (Nat.pow_le_pow_left (by omega) _)
        _ = (B + 2) ^ e2 := by rw [e2_intertwining, pow_add, pow_add, pow_add]; ring
    calc _ ≤ (B + 2) ^ c * (B + 2) ^ e1 * ((B + 2) ^ e2) ^ D.n :=
          Nat.mul_le_mul (Nat.mul_le_mul h1 (h2.trans spectrum_map_comp_3)) (rho_pow_pos.trans (Nat.pow_le_pow_left h_l1_norm_height _))
      _ = _ := by rw [pow_add, pow_add, pow_mul]
  · intro l _ N hl hN log_abs_ideal_bound
    have hp : l.Prime := Fact.out
    have hz : ∀ z : ℤ, (z : ZMod l) = 0 ↔ (l : ℤ) ∣ z := fun z => ZMod.intCast_zmod_eq_zero_iff_dvd z l
    have hl' : ¬ (l : ℤ) ∣ q.eval 0 * q.eval (z₀ : ℤ) * ρ := fun h => hl (Int.natCast_dvd.1 h)
    have h_eval_ne_zero_13 : ((q.eval 0 : ℤ) : ZMod l) ≠ 0 := fun h => hl' (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ((hz _).1 h) _) _)
    have eval_zmod_ne_zero : ((q.eval (z₀ : ℤ) : ℤ) : ZMod l) ≠ 0 := fun h => hl' (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ((hz _).1 h) _) _)
    have h_lift_growth_bound : ((ρ : ℤ) : ZMod l) ≠ 0 := fun h => hl' (dvd_mul_of_dvd_right ((hz _).1 h) _)
    have l_not_dvd_n : ¬ l ∣ N := (Nat.Prime.coprime_iff_not_dvd hp).1 (Nat.coprime_comm.1 log_abs_ideal_bound)
    have fN : (N : ZMod l) ≠ 0 := fun h => l_not_dvd_n ((ZMod.natCast_eq_zero_iff N l).1 h)
    obtain ⟨w, hw⟩ : ∃ w : ℤ, ((q.eval 0 * N * w : ℤ) : ZMod l) = ((z₀ : ℤ) : ZMod l) := by
      refine ⟨((((z₀ : ℤ) : ZMod l) * (((q.eval 0 : ℤ) : ZMod l) * (N : ZMod l))⁻¹ : ZMod l).val : ℤ), ?_⟩
      simp only [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
      field_simp
    set φ := Int.castRingHom (ZMod l)
    have hφt : φ (q.eval 0 * N * w) = φ (z₀ : ℤ) := hw
    have hqt : φ (q.eval (q.eval 0 * N * w)) = φ (q.eval (z₀ : ℤ)) := by rw [← eval₂_hom, hφt, eval₂_hom]
    have phi_eval_ne_zero : φ (q.eval (q.eval 0 * N * w)) ≠ 0 := hqt ▸ eval_zmod_ne_zero
    have h_eval_ne_zero : q.eval (q.eval 0 * N * w) ≠ 0 := fun h => phi_eval_ne_zero (by rw [h, map_zero])
    obtain ⟨ceil_t_pow, degree_le_x⟩ := sub_dvd_eval_sub (q.eval 0 * N * w) 0 q
    have q_le_u : q.eval (q.eval 0 * N * w) = q.eval 0 * (1 + N * w * ceil_t_pow) := by linear_combination degree_le_x
    have hu0 : (1 + N * w * ceil_t_pow : ℤ) ≠ 0 := fun h => h_eval_ne_zero (by rw [q_le_u, h, mul_zero])
    have ht' : aeval ((q.eval 0 * N * w : ℤ) : ℚ) q ≠ 0 := by rw [aeval_eq_eval_int_to_rat_valuation_integrality_spectral]; exact Int.cast_ne_zero.2 h_eval_ne_zero
    have n' := (Rat.cast_ne_zero (α := ℂ)).2 ht'
    have kappa_injective : aeval (0 : ℂ) (approx_of_leq_R P q ((q.eval 0 * N * w : ℤ) : ℚ)) = 1 := by
      rw [(aeval_composition_eval_inverse P q _ 0).1, u.zero (.inl rfl), ← (aeval_composition_eval_inverse P q _ 0).2, inv_mul_cancel₀ n']
    obtain ⟨Is, inv, fix⟩ := lift_map_ring_equiv_compat hx H hA kappa_injective fun μ m ν m' linear_le_tower => by
      have := congrArg (eval ((((q.eval 0 * N * w : ℤ) : ℚ)) : ℂ)) (u.mul μ m ν m' linear_le_tower)
      rw [eval_mul, eval_mul, ← (aeval_composition_eval_inverse P q _ 0).2] at this
      rw [(aeval_composition_eval_inverse P q _ _).1, (aeval_composition_eval_inverse P q _ _).1, (aeval_composition_eval_inverse P q _ _).1, mul_mul_mul_comm, ← this]
      field_simp
    set s := aeval (ad D.L ℚ (cast_vec_int_to_rat a)) (approx_of_leq_R P q ((q.eval 0 * N * w : ℤ) : ℚ))
    have left_kernel_of_one_minus_eps : ∀ (A' : sq_matrix D.n ℤ) (sg : ℂ → ℂ), (∀ μ v, local_chart_independence_structure *ᵥ v = μ • v → A'.map ι *ᵥ v = sg μ • v) →
        (∀ μ ∈ multiplicative_submultiplicative local_chart_independence_structure, -μ ∈ multiplicative_submultiplicative local_chart_independence_structure → sg μ ∈ multiplicative_submultiplicative local_chart_independence_structure) → ∀ i j, (aeval (A'.map C) P i j).coeff 0 = if i = j then q.eval 0 else 0 := by
      intro A' sg h_finrank_sum_eq finrank_dual_sum i j
      have := Matrix.map_injective (Int.castRingHom ℂ).injective_int (exponential_map_on_endomorphisms (M := (((aeval (A'.map C) P).map (·.coeff 0))).map ι)
        (M' := (q.coeff 0 • (1 : sq_matrix D.n ℤ)).map ι) fun μ m m' v k => (coeff_matrix_eigenvector_relation P 0 (h_finrank_sum_eq μ v k)).trans (by
          rw [← RingHom.mapMatrix_apply, map_zsmul, RingHom.map_one, smul_mulVec, one_mulVec, (u.cons_vector _ (finrank_dual_sum μ m m')).1,
            Int.cast_smul_eq_zsmul]))
      have t := congrFun (congrFun this i) j
      simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at t
      rw [t, coeff_zero_eq_eval_zero]; split_ifs <;> simp
    have h_main_conjunction := left_kernel_of_one_minus_eps matrix_def_3 id (fun μ v k => k) fun μ m _ => m
    have G2 := left_kernel_of_one_minus_eps (-matrix_def_3) Neg.neg (fun μ v k => by rw [Matrix.map_neg _ (map_neg ι), neg_mulVec, k, neg_smul]) fun μ _ m' => m'
    obtain ⟨H1, one_le_h⟩ := matrix_eval_inverse_decomposition _ _ h_main_conjunction N w q _ q_le_u hu0 zero_character_bounded_denominator
    obtain ⟨H2, h_coeff_vanishes_3⟩ := matrix_eval_inverse_decomposition _ _ G2 N w q _ q_le_u hu0 zero_character_bounded_denominator
    have hs : s = ((1 + N * w * ceil_t_pow : ℤ) : ℚ)⁻¹ • (1 + ((N * w : ℤ) : ℚ) • map_int_to_rat H1) := by
      rw [← one_le_h, ← aeval_eq_eval_int_to_rat_valuation_integrality_spectral, ← eval_polynomial_at_pair, ← q_bracket_bound]
    have hs' : aeval (-ad D.L ℚ (cast_vec_int_to_rat a)) (approx_of_leq_R P q ((q.eval 0 * N * w : ℤ) : ℚ)) =
        ((1 + N * w * ceil_t_pow : ℤ) : ℚ)⁻¹ • (1 + ((N * w : ℤ) : ℚ) • map_int_to_rat H2) := by
      rw [← h_coeff_vanishes_3, ← aeval_eq_eval_int_to_rat_valuation_integrality_spectral, ← eval_polynomial_at_pair, q_bracket_bound, map_int_to_rat, map_int_to_rat, Matrix.map_neg _ Int.cast_neg]
    have hs0 : s = (aeval ((q.eval 0 * N * w : ℤ) : ℚ) q)⁻¹ • (aeval (matrix_def_3.map C) P).map (aeval ((q.eval 0 * N * w : ℤ) : ℚ)) := by
      show aeval (ad D.L ℚ (cast_vec_int_to_rat a)) _ = _
      rw [q_bracket_bound]; exact eval_polynomial_at_pair P q _ matrix_def_3
    generalize hu : (1 + N * w * ceil_t_pow : ℤ) = u at hs hs' q_le_u hu0
    obtain ⟨ε, epsilon_minus_one_mem, hε2⟩ : ∃ ε : ℤ, ((u.natAbs : ℤ)) = ε * u ∧ ε * ε = 1 := by
      rcases Int.natAbs_eq u with h | h
      · exact ⟨1, by linarith, by norm_num⟩
      · exact ⟨-1, by linarith, by norm_num⟩
    have h_eventually_nhds : ((u.natAbs : ℕ) : ℚ) = ε * u := by
      rw [show ((u.natAbs : ℕ) : ℚ) = ((u.natAbs : ℤ) : ℚ) from (Int.cast_natCast _).symm, epsilon_minus_one_mem, Int.cast_mul]
    have relation_B_unique : (u : ℚ) ≠ 0 := Int.cast_ne_zero.2 hu0
    have hsi : s⁻¹ = aeval (-ad D.L ℚ (cast_vec_int_to_rat a)) (approx_of_leq_R P q ((q.eval 0 * N * w : ℤ) : ℚ)) := Matrix.inv_eq_right_inv inv
    refine ⟨s, u.natAbs, (ε * w) • (H1 - ceil_t_pow • 1), Is.2.2, fun b hb => fix b ((hT.ker b).1.1 hb), ?_,
      ⟨Int.natAbs_pos.2 hu0, (isUnit_det_of_right_inverse inv).ne_zero, ε • (1 + (N * w) • H1), ε • (1 + (N * w) • H2), ?_, ?_⟩,
      ?_, ?_⟩
    · refine Nat.Coprime.mul_right ?_ ?_
      · refine Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hp).2 fun h => phi_eval_ne_zero ?_)
        rw [q_le_u, map_mul, show φ u = 0 from (hz u).2 (Int.natCast_dvd.2 h), mul_zero]
      · show Nat.gcd u.natAbs N = 1
        have h1 : ((Nat.gcd u.natAbs N : ℕ) : ℤ) ∣ u := Int.natCast_dvd.2 (Nat.gcd_dvd_left _ _)
        have h2 : ((Nat.gcd u.natAbs N : ℕ) : ℤ) ∣ (N : ℤ) := Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_right _ _)
        have h3 : ((Nat.gcd u.natAbs N : ℕ) : ℤ) ∣ 1 := by
          have := dvd_sub h1 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h2 w) ceil_t_pow)
          rwa [show u - ↑N * w * ceil_t_pow = 1 by rw [← hu]; ring] at this
        exact Nat.dvd_one.1 (Int.natCast_dvd_natCast.1 (by simpa using h3))
    · rw [hs]
      refine Matrix.ext fun i j => ?_
      simp only [map_int_to_rat, Matrix.map_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul, h_eventually_nhds]
      split_ifs <;> push_cast <;> field_simp
    · rw [hsi, hs']
      refine Matrix.ext fun i j => ?_
      simp only [map_int_to_rat, Matrix.map_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul, h_eventually_nhds]
      split_ifs <;> push_cast <;> field_simp
    · rw [hs]
      refine Matrix.ext fun i j => ?_
      simp only [map_int_to_rat, Matrix.map_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul, h_eventually_nhds]
      have hu' : (u : ℚ) = 1 + N * w * ceil_t_pow := by rw [← hu]; push_cast; ring
      split_ifs <;> push_cast <;> field_simp <;> rw [hu'] <;> ring
    · intro a2_2 _
      set edge_valuation_dichotomy := aeval matrix_def_3 (P.map (evalRingHom (z₀ : ℤ)) - C (q.eval (z₀ : ℤ)))
      set is_admissible_algebraic_number := aeval matrix_def_3 (P.map (evalRingHom (q.eval 0 * N * w)) - C (q.eval (q.eval 0 * N * w)))
      set strong_transcendental_witness : sq_matrix D.n ℚ := 1 - (ρ : ℚ)⁻¹ • map_int_to_rat (V * edge_valuation_dichotomy)
      have quotient_lift_alg : (ρ : ℚ) ≠ 0 := Int.cast_ne_zero.2 h_delta_bound_3
      have shift_operator_mul : ∀ A X : sq_matrix D.n ℤ, map_int_to_rat A * map_int_to_rat X = map_int_to_rat (A * X) := fun A X => (Matrix.map_mul (f := Int.castRingHom ℚ)).symm
      have h_sigma_3 : map_int_to_rat matrix_def_3 * strong_transcendental_witness = 0 := by
        have e : strong_transcendental_witness = (ρ : ℚ)⁻¹ • map_int_to_rat (ρ • 1 - V * edge_valuation_dichotomy) := Matrix.ext fun i j => by
          simp only [strong_transcendental_witness, map_int_to_rat, Matrix.map_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul]
          split_ifs <;> push_cast <;> field_simp
        rw [e, Matrix.mul_smul, shift_operator_mul, h_extra_26]
        ext i j; simp [map_int_to_rat]
      have hcol : ∀ j, ad D.L ℚ (cast_vec_int_to_rat a) *ᵥ (fun k => strong_transcendental_witness k j) = 0 := fun j => funext fun i => by
        have := congrFun (congrFun h_sigma_3 i) j
        rw [q_bracket_bound]; simpa [Matrix.mul_apply, mulVec, dotProduct] using this
      have hsP : s * strong_transcendental_witness = strong_transcendental_witness := Matrix.ext fun i j => by
        have := congrFun (fix _ (hcol j)) i
        simpa [Matrix.mul_apply, mulVec, dotProduct] using this
      have hmem : (E.theta_linear_map strong_transcendental_witness : sq_matrix D.n ℚ_[l]) *ᵥ a2_2 ∈ global_lift_condition l 𝔱 := by
        have e : (E.theta_linear_map strong_transcendental_witness : sq_matrix D.n ℚ_[l]) *ᵥ a2_2 = ∑ j, a2_2 j • lie_adjugation_intertwining.option_elim_nat (fun k => strong_transcendental_witness k j) := funext fun i => by
          simp [mulVec, dotProduct, E.theta_linear_map, lie_adjugation_intertwining.option_elim_nat, Finset.sum_apply, mul_comm]
        rw [e]
        exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, (hT.ker _).1.2 (hcol j), rfl⟩)
      have h_radial_scaling_diff : map_int_to_rat is_admissible_algebraic_number = (aeval (matrix_def_3.map C) P).map (aeval ((q.eval 0 * N * w : ℤ) : ℚ)) -
          ((q.eval (q.eval 0 * N * w) : ℤ) : ℚ) • 1 := by
        have h_finrank_sum_eq := map_weight_support_and_adic_conditions_3 (evalRingHom (q.eval 0 * N * w)) (matrix_def_3.map C) P
        rw [show (matrix_def_3.map C).map (evalRingHom (q.eval 0 * N * w)) = matrix_def_3 from Matrix.ext fun i j => by simp] at h_finrank_sum_eq
        ext i j
        simp only [is_admissible_algebraic_number, map_sub, aeval_C, ← h_finrank_sum_eq, Algebra.algebraMap_eq_smul_one, map_int_to_rat, Matrix.map_apply, Matrix.sub_apply,
          Matrix.smul_apply, Matrix.one_apply, aeval_eq_eval_int_to_rat_valuation_integrality_spectral, smul_eq_mul, coe_evalRingHom]
        push_cast; split_ifs <;> simp
      have h_bilinear_bound_2 : ((q.eval (q.eval 0 * N * w) : ℤ) : ℚ) • (s - 1) = map_int_to_rat is_admissible_algebraic_number := by
        rw [h_radial_scaling_diff, hs0, aeval_eq_eval_int_to_rat_valuation_integrality_spectral, smul_sub, smul_smul, mul_inv_cancel₀ (Int.cast_ne_zero.2 h_eval_ne_zero), one_smul]
      have hS := exp_map_scalar_diff (l := l) h_bilinear_bound_2
      rw [exp_map_one_is_one] at hS
      have h_pow_bound_3 : ((ρ : ℤ) : ℚ) • (1 - strong_transcendental_witness) = map_int_to_rat (V * edge_valuation_dichotomy) := by
        simp only [strong_transcendental_witness, sub_sub_cancel, smul_smul, mul_inv_cancel₀ quotient_lift_alg, one_smul]
      have hP := exp_map_scalar_diff (l := l) h_pow_bound_3
      rw [exp_map_one_is_one] at hP
      have hK : V * is_admissible_algebraic_number * (V * edge_valuation_dichotomy) = (ρ • 1 + V * (is_admissible_algebraic_number - edge_valuation_dichotomy)) * (V * edge_valuation_dichotomy) := by
        calc V * is_admissible_algebraic_number * (V * edge_valuation_dichotomy) = V * edge_valuation_dichotomy * (V * edge_valuation_dichotomy) + V * (is_admissible_algebraic_number - edge_valuation_dichotomy) * (V * edge_valuation_dichotomy) := by noncomm_ring
          _ = _ := by rw [m_le_m_sq, add_mul, smul_mul, one_mul]
      have digit_weighted_surjective : is_admissible_algebraic_number.map φ = edge_valuation_dichotomy.map φ := by
        simp only [is_admissible_algebraic_number, edge_valuation_dichotomy]
        rw [map_weight_support_and_adic_conditions_3, map_weight_support_and_adic_conditions_3, bivariate_eval_subtraction_ring_hom, bivariate_eval_subtraction_ring_hom, hφt]
      have term_zufvih : φ.mapMatrix (ρ • 1 + V * (is_admissible_algebraic_number - edge_valuation_dichotomy)) = φ ρ • (1 : sq_matrix D.n (ZMod l)) := by
        rw [map_add, map_mul, map_sub, RingHom.mapMatrix_apply φ is_admissible_algebraic_number, RingHom.mapMatrix_apply φ edge_valuation_dichotomy, digit_weighted_surjective, sub_self, mul_zero, add_zero]
        ext i j
        rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.one_apply]
        split_ifs <;> simp
      have differentiability_of_matrix_determinant : ¬ (l : ℤ) ∣ (ρ • 1 + V * (is_admissible_algebraic_number - edge_valuation_dichotomy)).det := fun hd => by
        have e := (hz _).2 hd
        rw [← eq_intCast φ, RingHom.map_det, term_zufvih, det_smul, det_one, mul_one, Fintype.card_fin] at e
        exact pow_ne_zero _ h_lift_growth_bound e
      have hSP : (E.theta_linear_map s : sq_matrix D.n ℚ_[l]) * E.theta_linear_map strong_transcendental_witness = E.theta_linear_map strong_transcendental_witness :=
        (Matrix.map_mul (f := Rat.castHom ℚ_[l])).symm.trans (congrArg (·.map (Rat.castHom ℚ_[l])) hsP)
      refine ⟨E.theta_linear_map strong_transcendental_witness *ᵥ a2_2, ⟨Submodule.mem_top, hmem⟩, ?_⟩
      rw [pow_zero, one_mul]
      exact p_adic_projection_norm_inequality _ _ _ V is_admissible_algebraic_number (V * edge_valuation_dichotomy) _ ρ h_eval_ne_zero h_delta_bound_3 hS hP hK differentiability_of_matrix_determinant hSP a2_2
end

end almost_complex_lattice_automorphic.valuation_integrality_spectral
