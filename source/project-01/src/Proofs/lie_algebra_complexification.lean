import Proofs.cayley_transform_lie
import Proofs.exp_conjugation_automorphism
import Proofs.rational_span_characterization
import Proofs.orbit_map_structural_axioms
import Proofs.cayley_transform_lie_algebra

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.L
open Matrix Complex Finset Topology
open NormedSpace (exp)
open scoped ComplexOrder
variable {n : ℕ} {D : flatness_data} {y y' b v : vec_2 D.n ℝ} {w ξ : vec_2 D.n ℂ}

def real_to_complex_linear_map_simultaneous_diagonalization_lie (n : ℕ) : vec_2 n ℝ →ₗ[ℝ] vec_2 n ℂ := ofRealAm.toLinearMap.compLeft _
theorem eq_real_to_complex (x : vec_2 n ℝ) : aeval_comp_C_eq_algebraMap x = real_to_complex_linear_map_simultaneous_diagonalization_lie n x := rfl
theorem matrix_mul_commutes_with_complexification_simultaneous_diagonalization_lie (x z : vec_2 D.n ℝ) : D.complex_adjoint_map x *ᵥ aeval_comp_C_eq_algebraMap z = aeval_comp_C_eq_algebraMap (ad D.L ℝ x *ᵥ z) := by rw [flatness_data.complex_adjoint_map, ad_complex_lifts_real, mat_vec_mul_commutes_real_embedding]
theorem X_mem_domain_of_L (h : y ∈ D.X) : y ∈ matrix_factorization_consequence D.L := connectedComponentIn_subset _ _ h
theorem on_X_is_X (h : y ∈ D.X) : affine_set D.L y = D.X := (connectedComponentIn_eq h).symm
theorem pp_membership_iff (h : y ∈ matrix_factorization_consequence D.L) : b ∈ D.pp y ↔ eigenvector_equation D.L y b :=
  ⟨fun ⟨z, e⟩ => e ▸ ad_y_in_range h z, fun p => ⟨-(ad D.L ℝ y *ᵥ b), by rw [mulVecLin_apply, mulVec_neg, anti_commutation_iff.1 p, neg_neg]⟩⟩
theorem lie_pp_iff : b ∈ Lie.pp D.L y ↔ eigenvector_equation D.L y b := by
  rw [anti_commutation_iff, Lie.pp, LinearMap.mem_ker, mulVecLin_apply, add_mulVec, one_mulVec, pow_two, ← mulVec_mulVec, add_eq_zero_iff_neg_eq,
    eq_comm]
theorem lie_eq_x (h : y ∈ matrix_factorization_consequence D.L) : Lie.ramsey_all_set_countable D.L y = trace_ball D.L y := Set.ext fun b => (and_congr_left' lie_pp_iff).trans
  (and_congr_right fun p => by
    obtain ⟨c⟩ := simultaneous_diagonalization_exists (posDef_simultaneous_diagonalization_lie h) (p.sym h)
    refine ⟨fun q => ?_, fun q => ?_⟩
    · have := c.pos (1 - id) fun a m => by
        obtain ⟨v, d, k⟩ := c.eigenvector_derivation a m
        have := eigenvalue_positive_posdef (a := 1 - a * a) (posDef_simultaneous_diagonalization_lie h) q (by
          rw [sub_mulVec, pow_two, ← mulVec_mulVec, k, mulVec_smul, k, one_mulVec]; module) d
        change 0 < 1 - a
        nlinarith
      rwa [map_sub, map_one, c.id] at this
    · have l : ∀ (a : ℝ) v, ad D.L ℝ b *ᵥ v = a • v → v ≠ 0 → 0 < 1 - a := fun a v k d =>
        eigenvalue_positive_posdef (posDef_simultaneous_diagonalization_lie h) q (by rw [sub_mulVec, k, one_mulVec]; module) d
      have := c.pos (1 - id ^ 2) fun a m => by
        obtain ⟨v, d, k⟩ := c.eigenvector_derivation a m
        have := mul_pos (l a v k d) (l _ _ (p.eigenvector_derivation h k) fun q => d (by rw [← tower_monotonicity_hilbert_irreducibility_nullstellensatz h v, q, mulVec_zero]))
        change 0 < 1 - a ^ 2
        nlinarith
      rwa [map_sub, map_one, map_pow, c.id] at this)
theorem eigenvector_decomposition_complex {s : ℂ} (e : D.complex_adjoint_map y *ᵥ w = s • w) :
    D.pm y *ᵥ w = (2⁻¹ * (I * s - s * s)) • w ∧ D.prime_subgroup y *ᵥ w = -(2⁻¹ * (I * s + s * s)) • w := by
  simp only [flatness_data.pm, flatness_data.prime_subgroup, neg_mulVec, smul_mulVec, sub_mulVec, add_mulVec, pow_two, ← mulVec_mulVec, e, mulVec_smul]
  constructor <;> module
theorem eigenvector_pm_and (e : D.complex_adjoint_map y *ᵥ w = I • w) : D.pm y *ᵥ w = 0 ∧ D.prime_subgroup y *ᵥ w = w :=
  ⟨by rw [(eigenvector_decomposition_complex e).1, sub_self, mul_zero, zero_smul], by rw [(eigenvector_decomposition_complex e).2, I_mul_I]; module⟩
theorem eigenvector_neg_I_pm (e : D.complex_adjoint_map y *ᵥ w = -I • w) : D.pm y *ᵥ w = w := by
  rw [(eigenvector_decomposition_complex e).1, neg_mul_neg, mul_neg, I_mul_I]; module
theorem eigenvalue_I_of_ad_plus_I_v (p : eigenvector_equation D.L y v) : D.complex_adjoint_map y *ᵥ (aeval_comp_C_eq_algebraMap (ad D.L ℝ y *ᵥ v) + I • aeval_comp_C_eq_algebraMap v) = I • (aeval_comp_C_eq_algebraMap (ad D.L ℝ y *ᵥ v) + I • aeval_comp_C_eq_algebraMap v) := by
  rw [mulVec_add, mulVec_smul, matrix_mul_commutes_with_complexification_simultaneous_diagonalization_lie, matrix_mul_commutes_with_complexification_simultaneous_diagonalization_lie, anti_commutation_iff.1 p, smul_add, smul_smul, I_mul_I, eq_real_to_complex (-v), map_neg, eq_real_to_complex v]; module
theorem eigenvalue_neg_I_lie (p : eigenvector_equation D.L y b) : D.complex_adjoint_map y *ᵥ Lie.exists_measurable D.L y b = -I • Lie.exists_measurable D.L y b := by
  rw [Lie.exists_measurable, Lie.single_element, mulVec_add, mulVec_smul, matrix_mul_commutes_with_complexification_simultaneous_diagonalization_lie, matrix_mul_commutes_with_complexification_simultaneous_diagonalization_lie, anti_commutation_iff.1 p, smul_add, smul_smul, neg_mul, I_mul_I, eq_real_to_complex (-b), map_neg,
    eq_real_to_complex b]
  module
theorem e2_action_on_simultaneous_diagonalization_lie (e : D.complex_adjoint_map y *ᵥ ξ = -I • ξ) : D.e2 ξ *ᵥ aeval_comp_C_eq_algebraMap y = aeval_comp_C_eq_algebraMap y + I • ξ := by
  have : ad D.L ℂ ξ *ᵥ aeval_comp_C_eq_algebraMap y = I • ξ := by rw [ad_antisymmetric_simultaneous_diagonalization_lie, show ad D.L ℂ (aeval_comp_C_eq_algebraMap y) *ᵥ ξ = _ from e, neg_smul, neg_neg]
  rw [flatness_data.e2, add_mulVec, add_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, this, mulVec_smul, ad_self_zero, one_mulVec]; simp
theorem exp_ad_preserves_relation {Y : vec_2 D.n ℝ} (h : y ∈ matrix_factorization_consequence D.L) (p : eigenvector_equation D.L y Y) (q : eigenvector_equation D.L y b) (e : ad D.L ℝ Y *ᵥ b = 0) :
    eigenvector_equation D.L (exp (ad D.L ℝ Y) *ᵥ y) b := by
  have k := (p.ex h).2.2.2 b e
  rw [anti_commutation_iff, ← k, ← (p.ex h).1.single_element, ← (p.ex h).1.single_element, anti_commutation_iff.1 q, mulVec_neg]
theorem eigenvalue_I_of_shifted_vector (h : y ∈ matrix_factorization_consequence D.L) (m : b ∈ trace_ball D.L y) : D.complex_adjoint_map (weighted_root_sum D.L y b) *ᵥ (aeval_comp_C_eq_algebraMap (weighted_root_sum D.L y b) - (aeval_comp_C_eq_algebraMap y + I • Lie.exists_measurable D.L y b)) =
    I • (aeval_comp_C_eq_algebraMap (weighted_root_sum D.L y b) - (aeval_comp_C_eq_algebraMap y + I • Lie.exists_measurable D.L y b)) := by
  obtain ⟨Y, p, e, k⟩ := exp_map_from_set_membership h m
  have q := eigenvalue_I_of_ad_plus_I_v (exp_ad_preserves_relation h p m.1 k)
  have r := congrArg (real_to_complex_linear_map_simultaneous_diagonalization_lie _) ((cayley_transform_equation m).1 (rfl : weighted_root_sum D.L y b = _))
  rw [← e] at q
  rw [show _ - _ = -(aeval_comp_C_eq_algebraMap (ad D.L ℝ (weighted_root_sum D.L y b) *ᵥ b) + I • aeval_comp_C_eq_algebraMap b) from ?_, mulVec_neg, q, smul_neg]
  simp only [sub_mulVec, add_mulVec, one_mulVec, ad_antisymmetric_simultaneous_diagonalization_lie b, map_sub, map_add, map_neg] at r
  simp only [Lie.exists_measurable, Lie.single_element, eq_real_to_complex]
  linear_combination (norm := module) r - I_mul_I • real_to_complex_linear_map_simultaneous_diagonalization_lie _ (ad D.L ℝ y *ᵥ b)
theorem quadratic_constant_positive {M : sq_matrix n ℝ} (h : M.PosDef) : (M.map ofReal).PosDef := by
  obtain ⟨P, P', -, e, rfl, -⟩ := q_selfadjoint_factorization h (T := 1) (by simp)
  have := congrArg ofRealHom.mapMatrix (mul_eq_one_comm.1 e)
  rw [map_mul, map_one] at this
  convert PosDef.conjTranspose_mul_self _ (mulVec_injective_iff_isUnit.2 (IsUnit.of_mul_eq_one _ this)) using 1
  ext i j
  simp [Matrix.mul_apply]
theorem kernel_projection_lemma {Q G G' P : sq_matrix n ℂ} (q : (Q * G').PosDef) (e : G' * G = 1) (i : P * P = P) (s : Pᴴ * Q = Q * P) {u : vec_2 n ℂ}
    (z : (G * P * G' * P) *ᵥ u = 0) : P *ᵥ u = 0 := by_contra fun d => (q.dotProduct_mulVec_pos d).ne' (by
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, show Pᴴ * (Q * G') * P = Q * G' * (G * P * G' * P) by
    linear_combination (norm := noncomm_ring) s * G' * P - Q * e * P * G' * P, ← mulVec_mulVec, z, mulVec_zero, dotProduct_zero])
theorem pm_idempotent (h : y ∈ matrix_factorization_consequence D.L) : D.pm y * D.pm y = D.pm y := by
  have a : D.complex_adjoint_map y * D.complex_adjoint_map y ^ 2 = -D.complex_adjoint_map y := (pow_succ' _ 2).symm.trans (ad_left_cubed_is_neg_self h)
  have a' : D.complex_adjoint_map y ^ 2 * D.complex_adjoint_map y = -D.complex_adjoint_map y := (pow_succ _ 2).symm.trans (ad_left_cubed_is_neg_self h)
  have a2 : D.complex_adjoint_map y ^ 2 * D.complex_adjoint_map y ^ 2 = -D.complex_adjoint_map y ^ 2 := by linear_combination (norm := noncomm_ring) a' * D.complex_adjoint_map y
  simp only [flatness_data.pm, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, a, a', a2]
  rw [← pow_two]
  linear_combination (norm := module) (4 : ℂ)⁻¹ • I_mul_I • D.complex_adjoint_map y ^ 2
theorem pm_det_nonzero (h : y ∈ matrix_factorization_consequence D.L) (m : b ∈ trace_ball D.L y) :
    (D.pm (weighted_root_sum D.L y b) * D.pm y + (1 - D.pm (weighted_root_sum D.L y b)) * (1 - D.pm y)).det ≠ 0 := by
  obtain ⟨Y, p, k, -⟩ := exp_map_from_set_membership h m
  have e := congrArg ofRealHom.mapMatrix (exp_neg_exp_identity (ad D.L ℝ Y))
  have q : (ofRealHom.mapMatrix _).PosDef := quadratic_constant_positive (p.ex h).2.2.1
  have a : D.complex_adjoint_map (weighted_root_sum D.L y b) = _ := (ad_complex_lifts_real _).trans (congrArg ofRealHom.mapMatrix (k ▸ (p.ex h).1.equivariant_matrix_inverse_ad (exp_neg_exp_identity _) y))
  have s := congrArg ofRealHom.mapMatrix (show (ad D.L ℝ y)ᵀ * neg_j_times_tau D.L y = -(neg_j_times_tau D.L y * ad D.L ℝ y) by
    rw [neg_j_times_tau]
    linear_combination (norm := noncomm_ring) kernel_span_preserved D.L ℝ * ad_left_anticommutes_left_mult h.1 - kernel_span_preserved D.L ℝ * left_mult_anticommutes_ad_left h.1 - ad_transpose_anti_commute (L := D.L) y * left_mult_conjugation D.L y)
  have t : ofRealHom.mapMatrix (ad D.L ℝ y) = D.complex_adjoint_map y := (ad_complex_lifts_real y).symm
  have t' : ofRealHom.mapMatrix (ad D.L ℝ y)ᵀ = (D.complex_adjoint_map y)ᴴ := by rw [← t]; ext i j; simp
  simp only [map_mul, map_one, map_neg, t, t'] at e q a s
  generalize ofRealHom.mapMatrix (exp (ad D.L ℝ Y)) = G at *
  generalize ofRealHom.mapMatrix (exp (-ad D.L ℝ Y)) = G' at *
  generalize ofRealHom.mapMatrix (neg_j_times_tau D.L y) = Q at *
  have e' := mul_eq_one_comm.1 e
  have i := pm_idempotent h
  have c : D.pm (weighted_root_sum D.L y b) = G * D.pm y * G' := by
    simp only [flatness_data.pm, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, a]
    congr 2
    linear_combination (norm := noncomm_ring) G * D.complex_adjoint_map y * e' * D.complex_adjoint_map y * G'
  have r : (D.pm y)ᴴ * Q = Q * D.pm y := by
    have : (D.complex_adjoint_map y)ᴴ ^ 2 * Q = Q * D.complex_adjoint_map y ^ 2 := by linear_combination (norm := noncomm_ring) (D.complex_adjoint_map y)ᴴ * s - s * D.complex_adjoint_map y
    simp [flatness_data.pm, sub_mul, mul_sub, add_mul, s, this]
  rw [c]
  generalize D.pm y = P at *
  intro z
  obtain ⟨u, d, z⟩ := exists_mulVec_eq_zero_iff.2 z
  have term_one_x := kernel_projection_lemma q e' i r (u := u) (by
    rw [show G * P * G' * P = G * P * G' * (G * P * G' * P + (1 - G * P * G') * (1 - P)) by
      linear_combination (norm := noncomm_ring) G * P * e' * P * G' * (1 - 2 * P) + G * i * G' * (1 - 2 * P), ← mulVec_mulVec, z,
      mulVec_zero])
  have total_scale := kernel_projection_lemma q e' (P := 1 - P) (by linear_combination (norm := noncomm_ring) i) (by
    rw [conjTranspose_sub, conjTranspose_one, sub_mul, r]; noncomm_ring) (u := u) (by
    rw [add_mulVec, ← mulVec_mulVec, term_one_x, mulVec_zero, zero_add] at z
    rwa [mul_sub G, sub_mul, mul_one, e])
  rw [sub_mulVec, term_one_x, one_mulVec, sub_zero] at total_scale
  exact d total_scale
theorem co_equals_lie (h : y ∈ matrix_factorization_consequence D.L) (m : b ∈ trace_ball D.L y) : D.co y (weighted_root_sum D.L y b) = Lie.exists_measurable D.L y b := by
  have a := (eigenvector_pm_and (eigenvalue_I_of_shifted_vector h m)).1
  have c := (eigenvector_decomposition_complex (D := D) (y := weighted_root_sum D.L y b) ((ad_self_zero _).trans (zero_smul ℂ _).symm)).1
  have x := eigenvector_neg_I_pm (eigenvalue_neg_I_lie m.1)
  rw [flatness_data.co, ← mulVec_smul, show I • _ = (D.pm (weighted_root_sum D.L y b) * D.pm y + (1 - D.pm (weighted_root_sum D.L y b)) * (1 - D.pm y)) *ᵥ Lie.exists_measurable D.L y b from ?_,
    mulVec_mulVec, nonsing_inv_mul _ (pm_det_nonzero h m).isUnit, one_mulVec]
  rw [mulVec_sub, mulVec_add, mulVec_smul, c] at a
  rw [add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, sub_mulVec 1 (D.pm y), x, one_mulVec, sub_self, mulVec_zero]
  linear_combination (norm := module) -I • a - I_mul_I • D.pm (weighted_root_sum D.L y b) *ᵥ Lie.exists_measurable D.L y b
theorem set_is_neighborhood (h : y ∈ matrix_factorization_consequence D.L) (m : b ∈ trace_ball D.L y) : {x | eigenvector_equation D.L y x → x ∈ trace_ball D.L y} ∈ 𝓝 b := by
  refine Filter.mem_of_superset ((isCompact_sphere (0 : vec_2 D.n ℝ) 1).eventually_forall_of_forall_eventually
    (P := fun x v => 0 < v ⬝ᵥ (neg_j_times_tau D.L y * (1 - ad D.L ℝ x)) *ᵥ v) fun v s => (isOpen_lt continuous_const (by fun_prop)).mem_nhds
      (m.2.dotProduct_mulVec_pos (Metric.ne_of_mem_sphere s one_ne_zero))) fun x a p => ⟨p, .of_dotProduct_mulVec_pos ?_ fun v d => ?_⟩
  · change (neg_j_times_tau D.L y * (1 - ad D.L ℝ x))ᵀ = _
    rw [transpose_mul, show (neg_j_times_tau D.L y)ᵀ = neg_j_times_tau D.L y from (posDef_simultaneous_diagonalization_lie h).1, transpose_sub, transpose_one, sub_mul, p.sym h, mul_sub, one_mul, mul_one]
  · have := a _ (mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (𝕜 := ℝ) d))
    have k : 0 < ‖v‖⁻¹ := inv_pos.2 (norm_pos_iff.2 d)
    rw [mulVec_smul, smul_dotProduct, dotProduct_smul] at this
    exact (mul_pos_iff_of_pos_left k).1 ((mul_pos_iff_of_pos_left k).1 this)
theorem real_part_of_lie_is_b (y b : vec_2 D.n ℝ) : (fun i => (Lie.exists_measurable D.L y b i).re) = b := funext fun i => by simp [Lie.exists_measurable, aeval_comp_C_eq_algebraMap]
theorem holds_for_lie (h : y ∈ D.X) (m : b ∈ trace_ball D.L y) : D.periodicity_data_structure (Lie.exists_measurable D.L y b) y (weighted_root_sum D.L y b) :=
  ⟨(on_X_is_X h).le ((orbit_closed_and_characterized (X_mem_domain_of_L h)).1.ge ⟨b, m, rfl⟩), by rw [e2_action_on_simultaneous_diagonalization_lie (eigenvalue_neg_I_lie m.1)]; exact (eigenvector_pm_and (eigenvalue_I_of_shifted_vector (X_mem_domain_of_L h) m)).2⟩
theorem lie_instance : Lie.gaussian_integral_decomposition := fun _ _ h => ⟨on_X_is_X h, Submodule.ext fun _ => lie_pp_iff.trans (pp_membership_iff (X_mem_domain_of_L h)).symm, fun _ m =>
  ⟨co_equals_lie (X_mem_domain_of_L h) ((lie_eq_x (X_mem_domain_of_L h)).le m), holds_for_lie h ((lie_eq_x (X_mem_domain_of_L h)).le m)⟩⟩

end almost_complex_lattice_automorphic.L
