import Proofs.independence_tower_height
import Proofs.bounded_predicate_tower
import Proofs.bounded_complex_property
import Proofs.integer_rational_matrix
import Proofs.cayley_diagonalization_lie

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.Z.submodule_join_and_sequence
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.Z almost_complex_lattice_automorphic.Z.OpSubgroupStructure almost_complex_lattice_automorphic.H almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.transfer_structure_congruence Matrix tower_exp_and_integral_bounds
attribute [local irreducible] nat_poly_bound_growth_bound_predicates
variable {n k l R X a b q d : ℕ} {F : ℕ → ℕ} {D : data_bundle_almost_complex_lattice_automorphic} {L : structure_alt_jac n} {M N g g' : sq_matrix n ℝ} {y : vec_2 n ℝ}
theorem A_monotone_in_k_bounded_matrix_rational_approximation (h : k ≤ l) : A k R ≤ A l R := Function.monotone_iterate_of_id_le (f := ack 6) (fun x => (lt_ack_right 6 x).le) h R
theorem F_j_maps_into_G (g : fast_growing_structure F) (b : growth_param_conditions R) (k : ℕ) (h : k ≤ 99 := by omega) : nat_poly_bound_growth_bound_predicates^[k] R ≤ F R := (iterated_map_bound_bounded_k b).trans ((A_monotone_in_k_bounded_matrix_rational_approximation (by omega)).trans (g.le R))
theorem iterate_F_bounded_by (g : fast_growing_structure F) (h : k ≤ 99) : F^[k] R ≤ iterate_99 F R :=
  Function.monotone_iterate_of_id_le (f := F) (fun x => (A_monotone_in_k_bounded_matrix_rational_approximation (Nat.zero_le 9)).trans (g.le x)) h R
theorem rational_root_bound {K : Type} [CommRing K] {z : K} {u v : ℤ} (p : 0 < u) (h : u ≤ b) (h' : |v| ≤ b) (e : u * z = v) : vanishing_ideal_cone_geometry b z := by
  have c : ∀ i, (Polynomial.C u * .X + .C (-v)).coeff i = (if i = 1 then u else 0) + if i = 0 then -v else 0 :=
    fun i => by rw [Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
  have d : 1 ≤ b := by omega
  refine ⟨Polynomial.C u * Polynomial.X + Polynomial.C (-v), fun z => ?_, (Polynomial.natDegree_linear_le (a := u) (b := -v)).trans d,
    fun i => ?_, ?_⟩
  · have := c 1
    rw [z, Polynomial.coeff_zero, if_pos rfl, if_neg one_ne_zero] at this
    omega
  · rw [c, abs_le]
    rw [abs_le] at h'
    split_ifs <;> omega
  · rw [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_C, Polynomial.aeval_X, eq_intCast, eq_intCast, e, Int.cast_neg, add_neg_cancel]
theorem theta_entry_algebraicity {r : ℚ} (h : r.den ≤ b) (h' : |r.num| ≤ b) : vanishing_ideal_cone_geometry b r :=
  rational_root_bound (Nat.cast_pos.2 r.den_pos) (Nat.cast_le.2 h) h' ((congrArg (· * r) (Int.cast_natCast _)).trans r.den_mul_eq_num)
def shift_le_out (X k : ℕ) (M : sq_matrix n ℝ) : Prop := ∀ i j, |M i j| ≤ (X : ℝ) ^ k
theorem submatrix_2 (c : n ≤ X) {f : Fin n → ℝ} (h : ∀ i, |f i| ≤ (X : ℝ) ^ k) : |∑ i, f i| ≤ (X : ℝ) ^ (k + 1) :=
  (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun i _ => h i).trans (by
    rw [Finset.card_fin, nsmul_eq_mul, pow_succ']; gcongr))
theorem weight_div_mul_left {u v : ℝ} (h : |u| ≤ (X : ℝ) ^ k) (h' : |v| ≤ (X : ℝ) ^ l) : |u * v| ≤ (X : ℝ) ^ (k + l) := by rw [abs_mul, pow_add]; gcongr
theorem shift_le_out.mul (h : shift_le_out X k M) (c : n ≤ X) (h' : shift_le_out X l N) : shift_le_out X (k + l + 1) (M * N) := fun _ _ => submatrix_2 c fun _ => weight_div_mul_left (h _ _) (h' _ _)
theorem fin2_to_int_embedding {B : sq_matrix n ℤ} (h : ∀ i j, |B i j| ≤ X) : shift_le_out X 1 (B.map Int.cast) := fun i j => by
  rw [pow_one, map_apply]; exact_mod_cast h i j
theorem make_tuple (s : choice_admissibility L X) : shift_le_out X 4 (transpose_relation L ℝ) := fun i j => by
  have := submatrix_2 s.1 fun a => (fin2_to_int_embedding (s.2 i)).mul s.1 (fin2_to_int_embedding (s.2 j)) a a
  simpa [transpose_relation, trace, mul_apply] using this
theorem trace_of_triple_product (s : choice_admissibility L X) (c : 3 ≤ X) (h : ∀ i, |y i| ≤ X) : shift_le_out X 13 (neg_j_times_tau L y) := fun i j => by
  have a : shift_le_out X 3 (ad L ℝ y) := fun i j => by
    rw [ad, Matrix.sum_apply]; exact submatrix_2 s.1 fun a => weight_div_mul_left ((h a).trans_eq (pow_one _).symm) (fin2_to_int_embedding (s.2 a) i j)
  refine (abs_neg _).trans_le ((make_tuple s).mul (l := 8) s.1 (fun i j => ?_) i j)
  have t : |(ad L ℝ y * ad L ℝ y) i j| ≤ (X : ℝ) ^ 7 := a.mul s.1 a i j
  have x : (3 : ℝ) ≤ X := by exact_mod_cast c
  have o : |(1 : sq_matrix n ℝ) i j| ≤ (X : ℝ) ^ 7 := le_trans (by rw [one_apply]; split_ifs <;> simp) (one_le_pow₀ (by linarith))
  change |(1 : sq_matrix n ℝ) i j + 2 * (ad L ℝ y ^ 2) i j| ≤ _
  rw [pow_two, pow_succ _ 7]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_two]
  linarith [mul_le_mul_of_nonneg_left x ((abs_nonneg _).trans o)]
theorem orthogonal_group_invariance (h : parabolic_automorphism_structure L g) (e : g * g' = 1) (y v) : g *ᵥ v ⬝ᵥ neg_j_times_tau L (g *ᵥ y) *ᵥ g *ᵥ v = v ⬝ᵥ neg_j_times_tau L y *ᵥ v := by
  have t : left_mult_conjugation L (g *ᵥ y) * g = g * left_mult_conjugation L y := by
    rw [left_mult_conjugation, left_mult_conjugation, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, pow_two, pow_two, mul_assoc, ← h y, ← mul_assoc, ← h y,
      mul_assoc]
  change _ ⬝ᵥ (-(transpose_relation L ℝ * left_mult_conjugation L _)) *ᵥ _ = _ ⬝ᵥ (-(transpose_relation L ℝ * left_mult_conjugation L _)) *ᵥ _
  rw [mulVec_mulVec, neg_mul, mul_assoc, t, ← vecMul_transpose g, ← dotProduct_mulVec, mulVec_mulVec, mul_neg, ← mul_assoc, ← mul_assoc, h.transpose_relation e]
theorem cauchy_schwarz_bilinear_bounded_matrix_rational_approximation (h : y ∈ special_mu_set L) (u w) : (u ⬝ᵥ transpose_relation L ℝ *ᵥ w) ^ 2 ≤ (u ⬝ᵥ neg_j_times_tau L y *ᵥ u) * (w ⬝ᵥ neg_j_times_tau L y *ᵥ w) := by
  have witt_trunc_lift : ∀ M : sq_matrix n ℝ, Mᵀ = M → ∀ u w, u ⬝ᵥ M *ᵥ w = w ⬝ᵥ M *ᵥ u := fun M e u w => by
    rw [dotProduct_mulVec, ← mulVec_transpose, e, dotProduct_comm]
  have e : ∀ w, neg_j_times_tau L y *ᵥ w = -(transpose_relation L ℝ *ᵥ left_mult_conjugation L y *ᵥ w) := fun w => by rw [mulVec_mulVec, ← neg_mulVec]; rfl
  have := discrim_le_zero (a := u ⬝ᵥ neg_j_times_tau L y *ᵥ u) (b := -2 * (u ⬝ᵥ transpose_relation L ℝ *ᵥ w)) (c := w ⬝ᵥ neg_j_times_tau L y *ᵥ w) fun t => by
    have := (posDef_simultaneous_diagonalization_lie h).posSemidef.dotProduct_mulVec_nonneg (t • u + left_mult_conjugation L y *ᵥ w)
    rw [star_trivial, mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, witt_trunc_lift (neg_j_times_tau L y) (posDef_simultaneous_diagonalization_lie h).1 (left_mult_conjugation L y *ᵥ w) (t • u), e (left_mult_conjugation L y *ᵥ w), trace_norm_weight h,
      dotProduct_neg (left_mult_conjugation L y *ᵥ w), witt_trunc_lift (transpose_relation L ℝ) (Matrix.ext fun _ _ => congrArg Int.cast (trace_mul_comm _ _)) (left_mult_conjugation L y *ᵥ w), ← dotProduct_neg,
      ← e] at this
    simp only [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, dotProduct_neg] at this
    linarith
  rw [discrim] at this
  linarith
theorem denominator_closure_under_scaling {α γ} (q0 : 0 < q) (h : character_span_and_polynomial_separation D q α) (m : γ ∈ D.tag_of 3) : character_span_and_polynomial_separation D q (int_vec_to_rat γ * α) :=
  ⟨unit_mul_closed (group_element_gives_hom m) h.1, rat_matrix_smul_denominator_divides q0 (by rw [← mul_smul_comm]; exact mul_mem ⟨γ.1, rfl⟩ (rat_matrix_smul_mem_integer_subring h.2))⟩

theorem functor_preserves_divisibility_main : functor_preserves_divisibility := fun F to_onnf_abbrev gamma_existence_2 _ D R b s l q rat_matrix_to_real_matrix q0 α h => by
  obtain ⟨γ, m, P, right_block_submatrix, Y_main, χ, -, w_of_EE_identity, w_of_WEx_identity, W_cubed_zero⟩ := (gamma_existence_2 D R s).1 _ (matvec_mem_S h.1 (mem_connectedComponentIn D.mem))
  have h' := denominator_closure_under_scaling q0 h m
  rw [← of_scalar_gamma, ← transitivity_of] at Y_main w_of_WEx_identity W_cubed_zero
  refine ⟨γ, m, ?_⟩
  generalize int_vec_to_rat γ * α = β at *
  have x1 : R + 1 ≤ F R := le_trans (by nlinarith) ((sq_le_pow_three R).trans (F_j_maps_into_G to_onnf_abbrev s.1 1))
  have left_gap_positive_part_langlands_T_sequence_bounds : 65536 ≤ F R := le_trans s.1 (by omega)
  replace l : F R ^ 18 ≤ b := (two_pow_q_leq_C (by omega) (by omega)).trans ((F_j_maps_into_G to_onnf_abbrev left_gap_positive_part_langlands_T_sequence_bounds 1).trans ((iterate_F_bounded_by (k := 2) to_onnf_abbrev (by omega)).trans l))
  generalize F R = X at *
  have c : D.n ≤ X := s.2.1.1.trans (by omega)
  have x0 : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  have B := trace_of_triple_product (L := D.L) (y := D.y₀) ⟨c, fun i j k => (s.2.1.2 i j k).trans (by omega)⟩ (by omega) fun i => by
    obtain ⟨p, p1, p2, two_pow_le_ack_three, pow_four_le_two_pow⟩ := s.2.2 (i, ())
    have := (K.dependence_transfer.bounded_complex_number_property_holds_root_norm_and_integrality R (D.y₀ i) ⟨p, p1, p2, two_pow_le_ack_three, (Polynomial.aeval_algHom_apply Complex.ofRealHom.toIntAlgHom _ p).trans
      ((congrArg _ pow_four_le_two_pow).trans (map_zero _))⟩).1
    rw [Complex.norm_real] at this
    exact this.trans (by exact_mod_cast x1)
  have e : map_to_real_x β * map_to_real_x β⁻¹ = 1 := by rw [← rat_det_mul, mul_nonsing_inv _ (det_unit_of h'.1), coe_matrix_one]
  have hm : parabolic_automorphism_structure D.L (map_to_real_x β) := hom_equivariance_of_ad h'.1.2.2
  have eisenstein_e2 : P.1.map (Int.cast : ℤ → ℝ) * P⁻¹.1.map Int.cast = 1 := (map_mul (Int.castRingHom ℝ).mapMatrix _ _).symm.trans (by simp)
  have v : ∀ j, map_to_real_x β *ᵥ Pi.single j 1 ⬝ᵥ neg_j_times_tau D.L (map_to_real_x β *ᵥ D.y₀) *ᵥ map_to_real_x β *ᵥ Pi.single j 1 ≤ (X : ℝ) ^ 13 := fun j => by
    rw [orthogonal_group_invariance hm e]; simpa using (le_abs_self _).trans (B j j)
  have matrix_map_subtype : ∀ (T : sq_matrix D.n ℝ) u, u ⬝ᵥ (Tᵀ * D.real_quadratic_operator (map_submodule_by_linear D β D.y₀) * T) *ᵥ u = T *ᵥ u ⬝ᵥ neg_j_times_tau D.L (map_to_real_x β *ᵥ D.y₀) *ᵥ T *ᵥ u := fun T u => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]; rfl
  obtain ⟨Z, one_point_weighted_sum_probabilistic_independence_bounds⟩ := rat_matrix_smul_mem_integer_subring h'.2
  have lo : ∀ i, 1 ≤ (X : ℝ) ^ 16 * χ i := fun i => by
    have t : ∀ j, ((P.1ᵀ * transpose_relation D.L ℤ * Z) i j : ℝ) = q * (P.1.map Int.cast *ᵥ Pi.single i 1 ⬝ᵥ transpose_relation D.L ℝ *ᵥ map_to_real_x β *ᵥ Pi.single j 1) := fun j => by
      have : (Int.castRingHom ℝ).mapMatrix (P.1ᵀ * transpose_relation D.L ℤ * Z) = (q : ℝ) • ((P.1.map Int.cast)ᵀ * transpose_relation D.L ℝ * map_to_real_x β) := by
        rw [map_mul, map_mul, ← mul_smul_comm]
        exact congrArg _ (Matrix.ext fun a j => by simpa [map_to_real_x] using congrArg (Rat.cast : ℚ → ℝ) (congrFun₂ one_point_weighted_sum_probabilistic_independence_bounds a j))
      rw [← vecMul_transpose (P.1.map _), ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, mulVec_single_one, single_one_dotProduct]
      exact congrFun₂ this i j
    obtain ⟨j, n⟩ : ∃ j, (P.1ᵀ * transpose_relation D.L ℤ * Z) i j ≠ 0 := by_contra fun z => by
      have : matrix_int_cast _ (P.1ᵀ * transpose_relation D.L ℤ * Z) = (int_vec_to_rat P)ᵀ * transpose_relation D.L ℚ * q • β := by rw [map_mul, map_mul, one_point_weighted_sum_probabilistic_independence_bounds]; rfl
      replace := congrArg det this
      rw [← RingHom.map_det, det_eq_zero_of_row_eq_zero i (not_exists_not.1 z), map_zero, det_mul, det_mul, det_transpose,
        ← Nat.cast_smul_eq_nsmul ℚ, det_smul] at this
      exact mul_ne_zero (mul_ne_zero ((isUnit_iff_isUnit_det _).1 (P.isUnit.map (matrix_int_cast _))).ne_zero (M_nonsingular D.mem))
        (mul_ne_zero (by positivity) (det_unit_of h'.1).ne_zero) this.symm
    have a := cauchy_schwarz_bilinear_bounded_matrix_rational_approximation (connectedComponentIn_subset _ _ Y_main) (P.1.map Int.cast *ᵥ Pi.single i 1) (map_to_real_x β *ᵥ Pi.single j 1)
    have u : P.1.map Int.cast *ᵥ Pi.single i 1 ⬝ᵥ neg_j_times_tau D.L (map_to_real_x β *ᵥ D.y₀) *ᵥ P.1.map Int.cast *ᵥ Pi.single i 1 ≤ X * χ i := by
      rw [← matrix_map_subtype, mulVec_single_one, single_one_dotProduct]
      exact (le_abs_self _).trans ((inv_mul_le_iff₀ x0).1 (one_div (X : ℝ) ▸ w_of_WEx_identity i i))
    have o : (1 : ℝ) ≤ ((P.1ᵀ * transpose_relation D.L ℤ * Z) i j : ℝ) ^ 2 := by exact_mod_cast (one_le_sq_iff_one_le_abs _).2 (Int.one_le_abs n)
    have := w_of_EE_identity i
    rw [t, mul_pow] at o
    exact o.trans ((mul_le_mul (pow_le_pow_left₀ q.cast_nonneg (Nat.cast_le.2 (by omega : q ≤ X)) 2) (a.trans (mul_le_mul u (v j)
      ((posDef_simultaneous_diagonalization_lie (connectedComponentIn_subset _ _ Y_main)).posSemidef.dotProduct_mulVec_nonneg _) (by positivity))) (sq_nonneg _)
        (sq_nonneg _)).trans_eq (by ring))
  have main_result_diagonalization_polynomial_relations : shift_le_out X 15 (P⁻¹.1.map Int.cast * map_to_real_x β) := fun i j => abs_le_of_sq_le_sq (by
    have := W_cubed_zero ((P⁻¹.1.map Int.cast * map_to_real_x β) *ᵥ Pi.single j 1)
    rw [matrix_map_subtype, mulVec_mulVec _ (P.1.map _), ← mul_assoc, eisenstein_e2, one_mul, one_div, inv_mul_le_iff₀ x0, mulVec_single_one (_ * _)] at this
    have := ((Finset.single_le_sum (fun a _ => mul_nonneg (w_of_EE_identity a).le (sq_nonneg _)) (Finset.mem_univ i)).trans this).trans
      (mul_le_mul_of_nonneg_left (v j) x0.le)
    exact (le_mul_of_one_le_left (sq_nonneg _) (lo i)).trans ((mul_assoc _ _ _).trans_le ((mul_le_mul_of_nonneg_left this
      (by positivity)).trans_eq (by ring)))) (by positivity)
  intro i j
  have := (fin2_to_int_embedding fun i j => (right_block_submatrix i j).1).mul c main_result_diagonalization_polynomial_relations i j
  rw [← mul_assoc, eisenstein_e2, one_mul] at this
  have d : (β i j).den ≤ X := (Nat.le_of_dvd q0 (h'.2 i j)).trans (by omega)
  refine denominator_monotone (theta_entry_algebraicity (d.trans (Nat.le_self_pow (by omega) X)) ?_) l
  have := weight_div_mul_left (k := 1) (u := (β i j).den) (by rw [Nat.abs_cast, pow_one]; exact_mod_cast d) this
  rw [show ((β i j).den : ℝ) * map_to_real_x β i j = (β i j).num by rw [map_to_real_x, map_apply]; exact_mod_cast Rat.den_mul_eq_num _] at this
  exact_mod_cast this

theorem torsion_element_power_in_j (q0 : 0 < q) (d0 : 0 < d) {B₀} (hA : matrix_int_cast _ B₀ = d • (transpose_relation D.L ℚ)⁻¹) (S : sq_matrix D.n ℚ → Prop) (s1 : S 1)
    (s2 : ∀ α, character_span_and_polynomial_separation D q α → ∃ γ ∈ D.tag_of 3, S (int_vec_to_rat γ * α)) : ∃ 𝒜 : Fin (((3 * (d * q) ^ 2) ^ D.n) ^ D.n + 1) → sq_matrix D.n ℚ, 𝒜 0 = 1 ∧
      filtration_pair (3 * (d * q) ^ 2) 𝒜 ∧ (∀ i, S (𝒜 i)) ∧ ∀ α, character_span_and_polynomial_separation D q α → ∃ i, ∃ δ ∈ D.tag_of 3, α = int_vec_to_rat δ * 𝒜 i := by
  have Q_nonneg_diagonal := Nat.mul_pos d0 q0
  have matrix_right_inverse : ∀ α, character_span_and_polynomial_separation D q α → (d * q) • α ∈ matrix_Z_def D.n ∧ (d * q) • α⁻¹ ∈ matrix_Z_def D.n := fun α h => by
    obtain ⟨B, e⟩ := rat_matrix_smul_mem_integer_subring h.2
    refine ⟨by rw [mul_smul]; exact nsmul_mem (rat_matrix_smul_mem_integer_subring h.2) d, B₀ * Bᵀ * transpose_relation D.L ℤ, ?_⟩
    rw [map_mul, map_mul, hA, show matrix_int_cast _ Bᵀ = (q • α)ᵀ from congrArg transpose e, show matrix_int_cast _ (transpose_relation D.L ℤ) = transpose_relation D.L ℚ from rfl,
      inv_eq_left_inv (A := α) (B := (transpose_relation D.L ℚ)⁻¹ * αᵀ * transpose_relation D.L ℚ) (by
        rw [mul_assoc _ αᵀ, mul_assoc, transpose_conjugates_form h.1, nonsing_inv_mul _ (M_nonsingular D.mem).isUnit])]
    simp only [transpose_smul, smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm q]
  have o : character_span_and_polynomial_separation D q 1 := ⟨identity_satisfies_predicate, rat_matrix_smul_denominator_divides q0 (nsmul_mem (one_mem _) _)⟩
  generalize d * q = Q at Q_nonneg_diagonal matrix_right_inverse
  haveI : NeZero (3 * Q ^ 2) := ⟨by positivity⟩
  choose! B hB using fun α h => (matrix_right_inverse α h).1
  choose r r1 r2 using fun t : sq_matrix D.n (ZMod (3 * Q ^ 2)) => show ∃ β, character_span_and_polynomial_separation D q β ∧ ∀ α, character_span_and_polynomial_separation D q α →
      (B α).map (Int.castRingHom _) = t → (B β).map (Int.castRingHom _) = t from
    (em (∃ α, character_span_and_polynomial_separation D q α ∧ (B α).map (Int.castRingHom _) = t)).elim (fun ⟨α, a, b⟩ => ⟨α, a, fun _ _ _ => b⟩)
      fun z => ⟨1, o, fun α a b => absurd ⟨α, a, b⟩ z⟩
  choose! γ g1 g2 using s2
  have e : sq_matrix D.n (ZMod (3 * Q ^ 2)) ≃ Fin (((3 * Q ^ 2) ^ D.n) ^ D.n) :=
    Fintype.equivFinOfCardEq (α := Fin D.n → Fin D.n → ZMod (3 * Q ^ 2)) (by simp)
  have matrix_left_inverse : ∀ i, character_span_and_polynomial_separation D q ((Fin.cons 1 fun i => int_vec_to_rat (γ (r (e.symm i))) * r (e.symm i) : Fin (_ + 1) → sq_matrix D.n ℚ) i) :=
    Fin.cases o fun i => denominator_closure_under_scaling q0 (r1 _) (g1 _ (r1 _))
  refine ⟨_, rfl, ⟨by positivity, ⟨Q, dvd_rfl, fun i => ⟨⟨(matrix_left_inverse i).1, rat_matrix_smul_denominator_divides Q_nonneg_diagonal (matrix_right_inverse _ (matrix_left_inverse i)).1⟩, inv_unit_closed (matrix_left_inverse i).1, rat_matrix_smul_denominator_divides Q_nonneg_diagonal (matrix_right_inverse _ (matrix_left_inverse i)).2⟩⟩,
    fun i γ g => ?_⟩, Fin.cases s1 fun i => g2 _ (r1 _), fun α h => ?_⟩
  · obtain ⟨S, s, c⟩ := galois_image_membership (matrix_left_inverse i).1 (matrix_right_inverse _ (matrix_left_inverse i)).1 (matrix_right_inverse _ (matrix_left_inverse i)).2 dvd_rfl (unit_in_set_implies_coprime g)
    obtain ⟨δ, bound_iterated, k_leq_R_bound⟩ := lift_to_set_member (unit_mul_closed (unit_mul_closed (matrix_left_inverse i).1 (group_element_gives_hom g)) (inv_unit_closed (matrix_left_inverse i).1)) s c
    exact ⟨δ, bound_iterated, by rw [k_leq_R_bound, nonsing_inv_mul_cancel_right _ _ (det_unit_of (matrix_left_inverse i).1)]⟩
  · obtain ⟨S, s, c⟩ := congruent_mod_integer_matrix_subring.1 (congruent_mod_N_iff_map_zmod.2 (r2 _ α h rfl).symm)
    refine ⟨(e ((B α).map (Int.castRingHom _))).succ, ?_⟩
    rw [Fin.cons_succ, e.symm_apply_apply]
    have b := r1 ((B α).map (Int.castRingHom _))
    generalize r _ = β at b c
    rw [hB α h, hB β b] at c
    have c' : α = β + (3 * Q) • S := rat_matrix_smul_cancel Q_nonneg_diagonal (by rw [c, smul_add, smul_smul]; congr 2; ring)
    obtain ⟨δ, bound_iterated, k_leq_R_bound⟩ := lift_to_set_member (M := 3) (unit_mul_closed h.1 (inv_unit_closed b.1)) (mul_mem s (matrix_right_inverse β b).2) (by
      rw [c', add_mul, mul_nonsing_inv _ (det_unit_of b.1), smul_mul_assoc, mul_smul_comm, smul_smul])
    refine ⟨δ * (γ β)⁻¹, mul_mem bound_iterated (inv_mem (g1 β b)), ?_⟩
    rw [← mul_assoc, show int_vec_to_rat _ * int_vec_to_rat _ = int_vec_to_rat δ from (gl_int_to_matrix_R_mul _ _).symm.trans (by rw [inv_mul_cancel_right]; rfl), k_leq_R_bound,
      nonsing_inv_mul_cancel_right _ _ (det_unit_of b.1)]
theorem finite_dim_intermediate_field : functor_preserves_decomposition := fun F to_onnf_abbrev submatrix_2 D R b s l q rat_matrix_to_real_matrix q0 => by
  replace l : F R ≤ b := (iterate_F_bounded_by (k := 1) to_onnf_abbrev (by omega)).trans l
  have r : 65536 ≤ R := s.1
  have c : ((transpose_relation D.L ℤ).det : ℚ) = (transpose_relation D.L ℚ).det := Int.cast_det _
  have n : (transpose_relation D.L ℤ).det ≠ 0 := fun z => M_nonsingular D.mem (by rw [← c, z, Int.cast_zero])
  have u : R ≤ F R := F_j_maps_into_G to_onnf_abbrev s.1 0
  obtain ⟨𝒜, h⟩ := torsion_element_power_in_j (B₀ := (transpose_relation D.L ℤ).det.sign • (transpose_relation D.L ℤ).adjugate) q0 (Int.natAbs_pos.2 n) (by
    rw [map_zsmul, RingHom.map_adjugate, inv_def, Ring.inverse_eq_inv', ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, ← Int.cast_natCast,
      ← Int.sign_mul_self_eq_natAbs, Int.cast_mul, c, mul_inv_cancel_right₀ (M_nonsingular D.mem), Int.cast_smul_eq_zsmul]; rfl) (neighborhood_structure b)
    (fun i j => denominator_monotone (theta_entry_algebraicity (b := 1) (by rw [one_apply]; split_ifs <;> simp) (by rw [one_apply]; split_ifs <;> simp))
      (by omega)) (submatrix_2 D R b s l q rat_matrix_to_real_matrix q0)
  refine ⟨_, _, 𝒜, le_trans ?_ ((F_j_maps_into_G to_onnf_abbrev s.1 9).trans l), h⟩
  have d : (transpose_relation D.L ℤ).det.natAbs ≤ D.n.factorial * (R ^ 4) ^ D.n := by
    have := det_le (A := transpose_relation D.L ℤ) (abv := .abs) (x := R ^ 4) fun i j => by
      have := make_tuple s.2.1 i j
      simp only [transpose_relation, of_apply, AbsoluteValue.abs_apply, Int.cast_id] at this ⊢
      exact_mod_cast this
    rw [Fintype.card_fin, nsmul_eq_mul, AbsoluteValue.abs_apply, Int.abs_eq_natAbs] at this
    exact_mod_cast this
  have t : ∀ k, nat_poly_bound_growth_bound_predicates (nat_poly_bound_growth_bound_predicates^[k] R) = nat_poly_bound_growth_bound_predicates^[k + 1] R := fun k => (Function.iterate_succ_apply' _ _ _).symm
  have m : ∀ k {a b}, a ≤ nat_poly_bound_growth_bound_predicates^[k] R → b ≤ nat_poly_bound_growth_bound_predicates^[k] R → a * b ≤ nat_poly_bound_growth_bound_predicates^[k + 1] R := fun k _ _ a b => (matrix_mul_span_mem a b).trans_eq (t k)
  have p : ∀ k {a b}, a ≤ nat_poly_bound_growth_bound_predicates^[k] R → b ≤ R → a ^ b ≤ nat_poly_bound_growth_bound_predicates^[k + 1] R := fun k _ _ a b =>
    (two_pow_q_leq_C (a.trans (Nat.le_add_right _ _)) ((b.trans (R_le_iterated_F k R)).trans (Nat.le_add_right _ _))).trans_eq (t k)
  have a := m 5 (a := 3) (le_trans (by omega) (R_le_iterated_F _ R)) (p 4 (b := 2) (m 3 (d.trans (m 2 ((Nat.factorial_le (s.2.1.1.trans (R_le_iterated_F 1 R))).trans
    ((factorial_le_tower_exp _).trans_eq (t 1))) (p 1 (p 0 le_rfl (by omega)) s.2.1.1))) (rat_matrix_to_real_matrix.trans (R_le_iterated_F _ R))) (by omega))
  have a' := p 7 (p 6 a s.2.1.1) s.2.1.1
  replace a := a.trans (subring_monotonicity (l := 8) (by omega) R)
  exact (add_le_add a a').trans (le_trans (by nlinarith) ((sq_le_pow_three (nat_poly_bound_growth_bound_predicates^[8] R)).trans_eq (t 8)))

end fast_growing_bounds_algebraic.Z.submodule_join_and_sequence
