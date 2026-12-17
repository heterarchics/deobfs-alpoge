import Proofs.adic_approximation_submonoids

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.B
open Matrix data_bundle_almost_complex_lattice_automorphic K Polynomial IsLocalRing
open L (parabolic_automorphism_structure)
open Lie (is_good_transform)
open frobenius_lift_framework (map_int_to_rat graded_structure)
open matrix_degree_bounded (multiplier_structure transpose_2 le_pow_base_bound)
open E (theta_linear_map)

theorem exists_isometry_embedding_qbar_to_C {p : ℕ} [i : Fact p.Prime] (e : Loc p) : ∃ ι : ℚ_[p] →+* ℂ, ∀ x, e.v.ν (ι x) = ‖x‖ := by
  obtain ⟨i', J, h⟩ := e.cp
  obtain rfl : i = i' := rfl
  refine ⟨J.symm.toRingHom.comp (algebraMap ℚ_[p] ℂ_[p]), fun x => ?_⟩
  rw [h, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, J.apply_symm_apply, norm_algebraMap']
variable {p n l : ℕ} [Fact p.Prime]
theorem p_adic_norm_of_small_integer {z : ℤ} (h : z ≠ 0) (l : z.natAbs < p) : ‖(z : ℚ_[p])‖ = 1 :=
  (Padic.norm_int_le_one z).eq_of_not_lt fun c => (Nat.le_of_dvd (Int.natAbs_pos.2 h)
    (Int.natCast_dvd.1 (Padic.norm_intCast_lt_one_iff.1 c))).not_gt l

theorem algebraic_number_in_image_for_large_p {a : ℂ} (h : IsAlgebraic ℚ a) : ∃ c : ℕ, ∀ (p : ℕ) [Fact p.Prime] (e : Loc p) (ι : ℚ_[p] →+* ℂ), c < p →
    (∀ x, e.v.ν (ι x) = ‖x‖) → e.v.σ a = a → ∃ x, ι x = a ∧ a ∈ e.w.V := by
  obtain ⟨d, d0, i⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 h).exists_integral_multiple
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = d • a := ⟨_, rfl⟩
  rw [← hθ] at i
  have f1 : aeval θ (derivative (minpoly ℤ θ)) ≠ 0 := by
    have := (minpoly.irreducible (i.tower_top (A := ℚ))).separable.aeval_derivative_ne_zero (minpoly.aeval ℚ θ)
    rwa [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ i, derivative_map, aeval_map_algebraMap] at this
  obtain ⟨Δ, delta_ne_zero, i'⟩ := (IsIntegral.of_mem_of_fg _ i.fg_adjoin_singleton _
    (aeval_mem_adjoin_singleton ℤ θ (p := derivative (minpoly ℤ θ)))).isAlgebraic.inv.exists_integral_multiple
  have f_i_nonzero := minpoly.aeval ℤ θ
  generalize minpoly ℤ θ = f at f_i_nonzero f1 i'
  refine ⟨d.natAbs + Δ.natAbs, fun p _ e ι l n s => ?_⟩
  have inv_apply_2 : ∀ x : ℂ, IsIntegral ℤ x → ∃ y : e.w.V, (y : ℂ) = x := fun x h => IsIntegrallyClosed.isIntegral_iff.1 (h.tower_top (A := e.w.V))
  obtain ⟨θ, rfl⟩ := inv_apply_2 θ i
  obtain ⟨w, hw⟩ := inv_apply_2 _ i'
  let j : ℤ_[p] →+* e.w.V := (ι.comp PadicInt.Coe.ringHom).codRestrict _ fun z => (e.valuation_power_set_bound _).2 ((n _).trans_le z.2)
  have r : ∀ z, residue _ (j z) = 0 ↔ ‖z‖ < 1 := fun z => by
    rw [residue_eq_zero_iff, e.w.V.valuation_lt_one_iff, ← valuation_lt_instance]; exact iff_of_eq (congrArg (· < 1) (n z))
  have ev : ∀ g : ℤ[X], ((aeval θ g : e.w.V) : ℂ) = aeval (θ : ℂ) g := fun g => (aeval_algHom_apply e.w.V.subtype.toIntAlgHom θ g).symm
  have g_at_base : aeval θ f = 0 := Subtype.ext ((ev f).trans f_i_nonzero)
  have g1 : IsUnit (aeval θ (derivative f)) := isUnit_of_mul_isUnit_right (x := w) (by
    rw [show w * _ = j Δ from Subtype.ext (by
      rw [map_intCast, MulMemClass.coe_mul, hw, ev, zsmul_eq_mul, inv_mul_cancel_right₀ f1]; rfl)]
    exact (PadicInt.isUnit_iff.2 (p_adic_norm_of_small_integer delta_ne_zero (by omega))).map j)
  haveI : CharP (ResidueField e.w.V) p := (CharP.charP_iff_prime_eq_zero hasDerivAt_product_scaled).2 (by
    rw [← map_natCast ((residue _).comp j)]; exact (r p).2 Padic.norm_p_lt_one)
  obtain ⟨m, hm⟩ := (mem_bot_iff_intCast p _).1 ((Subfield.mem_bot_iff_pow_eq_self _ p).2 (show residue _ θ ^ p = _ by
    obtain ⟨_, t⟩ := sigma_iterate_residue_power e θ 1
    rw [pow_one p] at t
    exact t.symm.trans (congrArg _ (Subtype.ext (show e.v.σ _ = _ by rw [hθ, map_zsmul, s])))))
  have k : ∀ g : ℤ[X], residue _ (j (aeval (m : ℤ_[p]) g)) = residue _ (aeval θ g) := fun g =>
    (aeval_algHom_apply ((residue _).comp j).toIntAlgHom _ g).symm.trans ((congrArg (aeval · g) ((map_intCast _ m).trans hm)).trans
      (aeval_algHom_apply (residue _).toIntAlgHom θ g))
  have u : ‖aeval (m : ℤ_[p]) (derivative f)‖ = 1 := (PadicInt.norm_le_one _).eq_of_not_lt fun c =>
    (g1.map (residue _)).ne_zero ((k _).symm.trans ((r _).2 c))
  obtain ⟨z, integer_matrix_one, total_scale, -⟩ := hensels_lemma (F := f) (a := (m : ℤ_[p])) (by
    rw [u, one_pow]; exact (r _).1 (by rw [k, g_at_base, map_zero]))
  obtain rfl : θ = j z := IsLocalRing.eq_of_eval_eq_zero_of_not_isUnit_sub (f := f.map (algebraMap ℤ _)) ((eval_map_algebraMap _ _).trans g_at_base)
    ((eval_map_algebraMap _ _).trans ((aeval_algHom_apply j.toIntAlgHom z f).trans (by rw [integer_matrix_one, map_zero]))) (fun c =>
      (c.map (residue _)).ne_zero (by
        have := (r _).2 (total_scale.trans_eq u)
        rw [map_sub, map_sub, map_intCast, map_intCast, hm, sub_eq_zero] at this
        rw [map_sub, this, sub_self])) (by rwa [derivative_map, eval_map_algebraMap])
  have x : ι (z / d) = a := by
    rw [map_div₀, map_intCast, div_eq_iff (Int.cast_ne_zero.2 d0), mul_comm, ← zsmul_eq_mul]; exact hθ
  exact ⟨_, x, (e.valuation_power_set_bound _).2 (by rw [← x, n, norm_div, p_adic_norm_of_small_integer d0 (by omega), div_one]; exact z.2)⟩

variable {H : graded_structure n l}
theorem torsion_element_is_diagonal {t : sq_matrix n ℚ_[p]} (h : t ∈ algebraic_group_decomposition.T H ⊤) : ∃ (ν : Fin l → ℤ) (d : vec_2 n ℚ_[p]), t = diagonal d ∧
    ∀ i, ‖d i‖ = (p : ℝ)⁻¹ ^ (H.wt i ⬝ᵥ ν) := by
  have p0 : (p : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.2 hasDerivAt_product_scaled.ne_zero)
  induction h using Submonoid.closure_induction with
  | mem g h =>
    obtain ⟨ν, z, -, -, rfl⟩ := h
    exact ⟨z.1.valuation • ν, _, rfl, fun i => by
      rw [Units.val_zpow_eq_zpow_val, norm_zpow, Padic.norm_eq_zpow_neg_valuation z.ne_zero, dotProduct_smul, smul_eq_mul,
        _root_.zpow_mul, ← _root_.inv_zpow']⟩
  | one => exact ⟨0, 1, diagonal_one.symm, fun i => by simp⟩
  | mul a b _ _ h h' =>
    obtain ⟨ν, d, rfl, e⟩ := h
    obtain ⟨ν', d', rfl, e'⟩ := h'
    exact ⟨ν + ν', _, diagonal_mul_diagonal _ _, fun i => by rw [norm_mul, e, e', dotProduct_add, zpow_add₀ p0]⟩
theorem exists_adjoint_diagonal_element (σ : algebraic_group_decomposition.Std H) (ν : Fin l → ℤ) : ∃ h : vec_2 n ℂ, algebraic_group_decomposition.cartan_involution_structure H h ∧ ad H.L ℂ h = diagonal fun i => ((H.wt i ⬝ᵥ ν : ℤ) : ℂ) := by
  have γ : algebraic_group_decomposition.hypothesis_structure_nonzero_weights H ℂ := σ.h_mu_property le_rfl (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)).isUnit
  obtain ⟨h, e⟩ := γ.ad_surjective (δ := diagonal fun i => ((H.wt i ⬝ᵥ ν : ℤ) : ℂ)) fun i => Matrix.ext fun k j => by
    rw [diagonal_mulVec_single, ← smul_eq_mul, Pi.single_smul', L.ad_smul_linear_bilinear_symplectic_bounds, algebraic_group_decomposition.ad_single_basis_image, Matrix.sub_apply, diagonal_mul, mul_diagonal,
      Matrix.smul_apply, map_apply, smul_eq_mul]
    by_cases c : H.L.c i k j = 0
    · simp [c]
    · rw [H.to_onnf_abbrev i j k c, add_dotProduct, Int.cast_add]; ring
  exact ⟨h, fun i o => γ.support_function_set (S := {0}) (fun a b c => by
    rw [← e]; exact diagonal_apply_ne _ fun z => c (by rw [z, sub_self]; rfl)) o, e.symm⟩
theorem diag_of_diagonal_is_self (σ : algebraic_group_decomposition.Std H) {g : sq_matrix n ℂ} (a : parabolic_automorphism_structure H.L g) (f : ∀ x, algebraic_group_decomposition.cartan_involution_structure H x → g *ᵥ x = x) : diagonal g.diag = g :=
  IsDiag.diagonal_diag fun i j o => by
    by_cases z : H.wt j = 0
    · have := congrFun (f (Pi.single j 1) fun k c => Pi.single_eq_of_ne (fun e : k = j => c (by rw [e]; exact z)) _) i
      rwa [mulVec_single_one, Pi.single_eq_of_ne o] at this
    by_contra c
    refine o (H.one j i (funext fun k => ?_) z).symm
    obtain ⟨h, h1, h2⟩ := exists_adjoint_diagonal_element σ (Pi.single k 1)
    have := congrFun₂ (a h) i j
    rw [f h h1, h2, mul_diagonal, diagonal_mul, mul_comm] at this
    simpa using mul_right_cancel₀ c this
theorem conjugate_adjoint_locus_transfer {R : Type} [CommRing R] {L L' : structure_alt_jac n} {P Q g : sq_matrix n R} (i : P * Q = 1) (e : ∀ x, P * ad L R x = ad L' R (P *ᵥ x) * P)
    (h : parabolic_automorphism_structure L' g) : parabolic_automorphism_structure L (Q * g * P) := fun x => (IsUnit.of_mul_eq_one _ i).mul_left_cancel (by
  have k : P * (Q * g * P) = g * P := by rw [← mul_assoc, ← mul_assoc, i, one_mul]
  rw [← mul_assoc, k, ← mul_assoc P, e, mul_assoc _ P (_ * P), k, mulVec_mulVec, k, mul_assoc, e, ← mul_assoc, h, mulVec_mulVec,
    mul_assoc])

variable {D : data_bundle_almost_complex_lattice_automorphic}
variable (D p) in
def height_growth_structure : Submonoid (sq_matrix D.n ℚ) where
  carrier := {β | (∃ j, multiplier_structure D D (p ^ j) β) ∧ semiconj_map p β ∈ unit_approximation_set D p 3}
  one_mem' := ⟨⟨0, positive_d⟩, by rw [map_preserves_one_p_adic_valuation_galois_2]; exact one_in_modular_set⟩
  mul_mem' := fun ⟨⟨i, a⟩, b⟩ ⟨⟨j, a'⟩, b'⟩ => ⟨⟨i + j, by rw [pow_add]; exact mul_integral_extension_automorphism_3 a a'⟩, by rw [map_preserves_multiplication_p_adic_valuation_galois_2]; exact modular_set_mul_closed b b'⟩
theorem submonoid_dense_in_topological_closure (map_preserves_matrix : E.nilpotent_exp_approximation) (implies_E : E.is_constructible_curve D) (h3 : 3 < p) :
    U D.L ℚ_[p] ≤ ((height_growth_structure p D).map (Rat.castHom ℚ_[p]).mapMatrix).topologicalClosure := by
  refine Submonoid.closure_le.2 ?_
  rintro _ ⟨Z, z, rfl⟩
  refine (Metric.mem_closure_iff (α := Fin D.n → Fin D.n → ℚ_[p])).2 fun ε ε0 => ?_
  obtain ⟨α, ⟨a1, ⟨j, a2, a3, A, A', a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A⟩, iterate_ack_four_le_ack_six⟩, a7⟩ := map_preserves_matrix D p 3 Z implies_E three_pos (abs_le_one_cases h3) z ε ε0
  have k := iff_integral_extension_automorphism.2 ⟨a2, mul_nonsing_inv _ a3.isUnit, a1, hom_of_inverse_matrix a1 a3, ⟨A, a_le_t_minus_invR_times_J_with_Q⟩, A', ackermann_bound_by_A⟩
  exact ⟨_, ⟨α, ⟨⟨j, k⟩, power_construction_in_modular_set k iterate_ack_four_le_ack_six⟩, rfl⟩, (dist_pi_lt_iff ε0).2 fun i => (dist_pi_lt_iff ε0).2 fun j =>
    (dist_eq_norm' _ _).trans_lt (a7 i j)⟩
theorem coprime_denominator_reduction {d : ℕ} {α : sq_matrix D.n ℚ} (h : multiplier_structure D D d α) (i : ∀ i j, ‖(α i j : ℚ_[p])‖ ≤ 1) : ∃ d', Nat.Coprime d' p ∧ multiplier_structure D D d' α := by
  obtain ⟨-, h1, h2, h3, -⟩ := iff_integral_extension_automorphism.1 h
  obtain ⟨d, A, d0, d1, e⟩ := integral_clearing_denominators (p := 0) {⟨⟨p, hasDerivAt_product_scaled⟩, hasDerivAt_product_scaled.ne_zero⟩} one_pos (α := α) (by
    rintro _ rfl; rw [Nat.cast_one, norm_one]; exact i)
  have c := (hasDerivAt_product_scaled.coprime_iff_not_dvd.2 (d1 _ rfl)).symm
  rw [Nat.cast_one, one_smul] at e
  have k := congrArg det (parabolic_automorphism_structure.transpose_relation h2.1 h1)
  rw [det_mul, det_mul, det_transpose, mul_right_comm, mul_left_eq_self₀, or_iff_left (L.M_nonsingular D.mem)] at k
  obtain ⟨s, hs⟩ : ∃ s : ℤ, α.det = s := (mul_self_eq_one_iff.1 k).elim (fun e => ⟨1, by simpa using e⟩) fun e => ⟨-1, by simpa using e⟩
  have z : ∀ (s : ℤ) (A : sq_matrix D.n ℤ), map_int_to_rat (s • A) = (s : ℚ) • map_int_to_rat A := fun s A => Matrix.ext fun _ _ => Int.cast_mul _ _
  refine ⟨d * d ^ (Fintype.card (Fin D.n) - 1), c.mul_left (c.pow_left _), iff_integral_extension_automorphism.2 ⟨by positivity, h1, h2, h3,
    ⟨(d ^ (Fintype.card (Fin D.n) - 1) : ℤ) • A, ?_⟩, (d * s) • A.adjugate, ?_⟩⟩
  · rw [z, ← e, smul_smul, mul_comm]; norm_cast
  · rw [z, show map_int_to_rat A.adjugate = (map_int_to_rat A).adjugate from (Int.castRingHom ℚ).map_adjugate A, ← e, adjugate_smul,
      inv_eq_right_inv (B := α.det • α.adjugate) (by rw [mul_smul_comm, mul_adjugate, smul_smul, k, one_smul]), smul_smul, smul_smul, hs]
    congr 1
    push_cast
    ring

theorem norm_one_approximation (map_preserves_matrix : E.nilpotent_exp_approximation) (implies_E : E.is_constructible_curve D) (h3 : 3 < p) {v : sq_matrix D.n ℚ_[p]} (h : v ∈ U D.L ℚ_[p]) (A B : sq_matrix D.n ℚ_[p])
    (k : ∀ i j, ‖(A * v * B) i j‖ ≤ 1) : ∃ γ ∈ height_growth_structure p D, ∀ i j, ‖(A * theta_linear_map γ * B : sq_matrix D.n ℚ_[p]) i j‖ ≤ 1 := by
  have o : IsOpen (⋂ i, ⋂ j, (fun x : sq_matrix D.n ℚ_[p] => (A * x * B) i j) ⁻¹' Metric.closedBall 0 1) :=
    isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => (IsUltrametricDist.isOpen_closedBall 0 one_ne_zero).preimage
      (((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).matrix_elem i j)
  obtain ⟨_, x1, γ, c0_prime_bound, rfl⟩ := _root_.mem_closure_iff.1 (submonoid_dense_in_topological_closure map_preserves_matrix implies_E h3 h) _ o
    (Set.mem_iInter₂.2 fun i j => Set.mem_preimage.2 (mem_closedBall_zero_iff.2 (k i j)))
  exact ⟨γ, c0_prime_bound, fun i j => mem_closedBall_zero_iff.1 (Set.mem_preimage.1 (Set.mem_iInter₂.1 x1 i j))⟩
theorem integrality_transfer_through_injective_map {R : Type} [Ring R] {A V B P Q U T W : R} (i : P * Q = 1) (u : P * U = V * P) (b : B * P = P * (T * W)) :
    P * (Q * A * P * (U * T)) * W * Q = A * V * B := by
  linear_combination (norm := noncomm_ring) i * A * P * U * T * W * Q + A * u * T * W * Q - A * V * b * Q + A * V * B * i
theorem diagonal_in_valuation_subring {V : ValuationSubring ℂ} {d : vec_2 n ℂ} (h : ∀ i, d i ∈ V) : diagonal d ∈ V.toSubring.matrix := fun i j => by
  show diagonal d i j ∈ V
  rw [diagonal_apply]
  split_ifs
  exacts [h i, zero_mem V]
theorem fixed_point_subgroup {𝔱 : nat_le_mul_class n} {β : sq_matrix n ℚ} (h : ∀ a ∈ 𝔱, β *ᵥ a = a) {x : vec_2 n ℂ} (m : x ∈ Submodule.span ℂ (unit_conjugate '' (real_span_lie 𝔱 : Set (vec_2 n ℝ)))) :
    le_pow_base_bound β *ᵥ x = x := by
  refine LinearMap.mem_eqLocus.1 ((Submodule.span_le (p := LinearMap.eqLocus (le_pow_base_bound β).mulVecLin .id)).2 ?_ m)
  rintro _ ⟨y, m, rfl⟩
  have : map_to_real_x β *ᵥ y = y := LinearMap.mem_eqLocus.1 ((L.real_span_le_iff (W := LinearMap.eqLocus (map_to_real_x β).mulVecLin .id)).2
    (fun a m => (L.coe_matrix_vecMul_commute β a).trans (congrArg int_to_rat_coe (h a m))) m)
  have e : le_pow_base_bound β = (map_to_real_x β).map Complex.ofReal := Matrix.ext fun _ _ => (Complex.ofReal_ratCast _).symm
  show le_pow_base_bound β *ᵥ unit_conjugate y = unit_conjugate y
  rw [e, ← L.mat_vec_mul_commutes_real_embedding, this]
theorem weight_diagonalization_existence {C : D.galois_descent_data_approximation_admissibility} (e : p_adic_data_structure D C p) {H : graded_structure D.n l} (σ : algebraic_group_decomposition.Std H) {P Q : sq_matrix D.n ℂ} (i₀ : P * Q = 1)
    (e₀ : ∀ x, P * ad H.L ℂ x = ad D.L ℂ (P *ᵥ x) * P)
    (action_preserves_C : ∀ x, algebraic_group_decomposition.cartan_involution_structure H x → P *ᵥ x ∈ Submodule.span ℂ (unit_conjugate '' (real_span_lie e.𝔱 : Set (vec_2 D.n ℝ)))) (ν : Fin l → ℤ) :
    ∃ β ∈ height_growth_structure p D, ∃ w, le_pow_base_bound β * P = P * diagonal w ∧ ∀ i, w i / (p : ℂ) ^ (H.wt i ⬝ᵥ ν) ∈ e.w.V := by
  obtain ⟨h₀, h1, h2⟩ := exists_adjoint_diagonal_element σ ν
  have eg : ad D.L ℂ (P *ᵥ h₀) * P = P * diagonal fun i => ((H.wt i ⬝ᵥ ν : ℤ) : ℂ) := by rw [← e₀, h2]
  have left_comp_is_lie_hom := mulVec_injective_of_isUnit (IsUnit.of_mul_eq_one _ i₀)
  have ev : ∀ (A : sq_matrix D.n ℂ) w, A * P = P * diagonal w → ∀ i, A *ᵥ P *ᵥ Pi.single i 1 = w i • P *ᵥ Pi.single i 1 := fun A w k i => by
    rw [mulVec_mulVec, k, ← mulVec_mulVec, diagonal_mulVec_single, ← smul_eq_mul, Pi.single_smul', mulVec_smul]
  obtain ⟨β, ⟨j, h_beta_le_iterate⟩, beta_plus_one_le_iter, eval_rename_sum_exists, h_a_le_t⟩ := e.M_of.zero_t _ (action_preserves_C _ h1) fun x μ x0 c => by
    obtain ⟨x, rfl⟩ : ∃ y, P *ᵥ y = x := ⟨Q *ᵥ x, by rw [mulVec_mulVec, i₀, one_mulVec]⟩
    obtain ⟨i, c'⟩ := Function.ne_iff.1 (show x ≠ 0 from fun z => x0 (by rw [z, mulVec_zero]))
    rw [mulVec_mulVec, eg, ← mulVec_mulVec, ← mulVec_smul] at c
    exact ⟨_, mul_right_cancel₀ c' ((congrFun (left_comp_is_lie_hom c) i).symm.trans (mulVec_diagonal _ _ i))⟩
  have dg : le_pow_base_bound β * P = P * diagonal (Q * le_pow_base_bound β * P).diag := by
    rw [diag_of_diagonal_is_self σ (conjugate_adjoint_locus_transfer (g := le_pow_base_bound β) i₀ e₀ (ad_intertwining_map (Rat.castHom ℂ) h_beta_le_iterate.2.1.1)) fun x m => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, fixed_point_subgroup beta_plus_one_le_iter (action_preserves_C x m), mulVec_mulVec, mul_eq_one_comm.1 i₀, one_mulVec], ← mul_assoc,
      ← mul_assoc, i₀, one_mul]
  refine ⟨β, ⟨⟨j, h_beta_le_iterate⟩, power_construction_in_modular_set h_beta_le_iterate eval_rename_sum_exists⟩, _, dg, fun i => (e.w.V.valuation_le_one_iff _).1 ?_⟩
  rw [map_div₀, map_zpow₀, h_a_le_t _ _ _ (fun z => one_ne_zero (α := ℂ) (Pi.single_eq_zero_iff.1 (left_comp_is_lie_hom (z.trans (mulVec_zero _).symm))))
    (ev _ _ eg i) (ev _ _ dg i)]
  exact div_self_le_one _

theorem main_result_assembly_adic_approximation_submonoids (rel : algebraic_group_decomposition.definable_lattice_transfer) (aut : algebraic_group_decomposition.structural_axioms) (Iwasawa_decomposition : algebraic_group_decomposition.valuation_ring_Iwasawa_decomposition) (map_preserves_matrix : E.nilpotent_exp_approximation) (approximation_main_estimate : auxiliary_field_reduction) : invertible_matrix_prop := fun D C g s => by
  have implies_E := (approximation_main_estimate D _ s g.tower_one_lower_bound).1
  obtain ⟨σ, u₀, al, e₀, action_preserves_C⟩ := g.approximation_main_estimate
  obtain ⟨c₁, -, rel⟩ := rel _ _ _ σ
  obtain ⟨c₂, -, aut⟩ := aut _ _ _ σ
  obtain ⟨c₃, -, Iwasawa_decomposition⟩ := Iwasawa_decomposition _ _ _ σ
  obtain ⟨𝒟, -, aut⟩ := aut ⊤
  obtain ⟨Q₀, i₀, h_is_algebraic_6⟩ : ∃ Q₀, g.P₀ * Q₀ = 1 ∧ ∀ i j, IsAlgebraic ℚ (Q₀ i j) := by
    obtain ⟨P, e⟩ : ∃ P : sq_matrix D.n (algebraicClosure ℚ ℂ), (algebraMap _ ℂ).mapMatrix P = g.P₀ :=
      ⟨fun i j => ⟨_, mem_algebraicClosure_iff.2 (al i j)⟩, rfl⟩
    rw [← e, isUnit_iff_isUnit_det, ← RingHom.map_det, isUnit_map_iff] at u₀
    exact ⟨(algebraMap _ ℂ).mapMatrix P⁻¹, by rw [← e, ← map_mul, mul_nonsing_inv _ u₀, map_one],
      fun i j => mem_algebraicClosure_iff.1 (P⁻¹ i j).2⟩
  choose c hc using fun x : Fin D.n × Fin D.n => algebraic_number_in_image_for_large_p (al x.1 x.2)
  choose c' hc' using fun x : Fin D.n × Fin D.n => algebraic_number_in_image_for_large_p (h_is_algebraic_6 x.1 x.2)
  refine ⟨c₁ + c₂ + c₃ + Finset.univ.sup c + Finset.univ.sup c' + 3, by positivity, fun p _ e eg l d α h => ?_⟩
  subst eg
  have h3 : 3 < p := by omega
  obtain ⟨ι, hι⟩ := exists_isometry_embedding_qbar_to_C e.toLoc
  have scale_integer_matrix : e.v.σ.mapMatrix Q₀ = Q₀ := right_inv_eq_right_inv (by
    rw [← show e.v.σ.mapMatrix _ = e.tolocal_data_structure_weight_decomposition_proximity.P₀ from Matrix.ext e.fix.2.2, ← map_mul]
    exact (congrArg _ i₀).trans (map_one _)) i₀
  choose P poly_q lie_adjoint_and_bilinear_forms using fun i j => hc (i, j) p e.toLoc ι ((Finset.le_sup (Finset.mem_univ _)).trans_lt (by omega)) hι (e.fix.2.2 i j)
  choose Q bad_prime_condition matrix_auxiliary_linear_relation_existence using fun i j => hc' (i, j) p e.toLoc ι ((Finset.le_sup (Finset.mem_univ _)).trans_lt (by omega)) hι (congrFun₂ scale_integer_matrix i j)
  obtain ⟨P, poly_q⟩ : ∃ P, ι.mapMatrix P = e.tolocal_data_structure_weight_decomposition_proximity.P₀ := ⟨P, Matrix.ext poly_q⟩
  obtain ⟨Q, rfl⟩ : ∃ Q, ι.mapMatrix Q = Q₀ := ⟨Q, Matrix.ext bad_prime_condition⟩
  rw [← poly_q] at e₀ action_preserves_C i₀ lie_adjoint_and_bilinear_forms
  have nat_log_eval : Function.Injective (ι.mapMatrix (m := Fin D.n)) := Matrix.map_injective ι.injective
  have i₁ : P * Q = 1 := nat_log_eval (by rw [map_mul, i₀, map_one])
  have e₁ : ∀ x, P * ad e.tolocal_data_structure_weight_decomposition_proximity.H₀.L _ x = ad D.L _ (P *ᵥ x) * P := fun x => nat_log_eval (by
    rw [map_mul, map_mul, ι.mapMatrix_apply (ad _ _ _), ι.mapMatrix_apply (ad _ _ _), map_ad_map, map_ad_map, e₀]
    exact congrArg (ad D.L ℂ · * _) (funext (ι.map_mulVec P x)).symm)
  let φ := (Rat.castHom ℚ_[p]).mapMatrix (m := Fin D.n)
  have real_to_complex_matrix_algebra_map_integer_matrix_properties : ∀ β, ι.mapMatrix (φ β) = le_pow_base_bound β := fun β => Matrix.ext fun _ _ => map_ratCast ι _
  have ok : ∀ c, c < p → algebraic_group_decomposition.base_change_data c (e.w.V.comap ι).toSubring := fun c l => ⟨_, (e.valuation_power_set_bound _).2 ((hι _).trans_le (by
    rw [norm_inv, Padic.norm_natCast_eq_one_iff.2 (hasDerivAt_product_scaled.coprime_iff_not_dvd.2 (mt hasDerivAt_product_scaled.dvd_factorial.1 l.not_ge)), inv_one])),
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 c.factorial_ne_zero)⟩
  have h_out_component : ∀ c, c < p → algebraic_group_decomposition.base_change_data c (⊤ : Subring ℚ_[p]) := fun c l => (ok c l).imp fun _ h => ⟨trivial, h.2⟩
  obtain ⟨r1, r2, -⟩ := rel ⊤ _ _ (h_out_component c₁ (by omega))
  obtain ⟨-, minimum_exponential_sum_implies_zero_derivative, -⟩ := rel ⊤ _ _ (ok c₁ (by omega))
  obtain ⟨δ, -, k, matrix_right_inverse, matrix_left_inverse⟩ := ((aut _ (h_out_component c₂ (by omega)) (Q * φ α * P)).1 ⟨((IsUnit.of_mul_eq_one_right _ i₁).mul
    ((IsUnit.of_mul_eq_one _ (right_inv_2 h)).map φ)).mul (.of_mul_eq_one _ i₁), conjugate_adjoint_locus_transfer i₁ e₁ (ad_intertwining_map _ h.2.1.1)⟩).exists
  obtain ⟨k', unit_shift_lemma, pair_four_eq_neg_2⟩ := (r2 k (r1 ▸ matrix_right_inverse)).2.2
  obtain ⟨u, u1, t, t1, k₀, K_difference_in_span, rfl⟩ := (Iwasawa_decomposition ⊤ _ _ (ok c₃ (by omega)) k' unit_shift_lemma).2
  obtain ⟨k₁, bounded_isotropic_set_cardinality, ackermann_7_realization⟩ := (minimum_exponential_sum_implies_zero_derivative k₀ K_difference_in_span).2.2
  obtain ⟨b, bound_iterated, k_leq_R_bound⟩ := ok c₂ (by omega)
  have m₁ : ι.mapMatrix (Q * φ α * P * (u * t)) ∈ e.w.V.toSubring.matrix := by
    rw [← one_smul ℚ_[p] (Q * φ α * P), ← k_leq_R_bound, mul_smul, matrix_left_inverse, ← smul_mul_assoc, mul_assoc, ← mul_one (u * t), ← ackermann_7_realization, ← mul_assoc (u * t),
      ← mul_assoc k, pair_four_eq_neg_2, one_mul, map_mul]
    exact mul_mem (fun i j => (e.w.V.comap ι).toSubring.mul_mem bound_iterated (intCast_mem _ _)) (minimum_exponential_sum_implies_zero_derivative k₁ bounded_isotropic_set_cardinality).2.1
  obtain ⟨v, v1, v2⟩ := intertwining_unipotent_via_split_surjection i₁ e₁ (std_unit_group_bound σ _ u1)
  obtain ⟨ν, τ, rfl, t2⟩ := torsion_element_is_diagonal t1
  obtain ⟨β, h_beta_le_iterate, w, dg, beta_plus_one_le_iter⟩ := weight_diagonalization_existence e σ i₀ e₀ action_preserves_C ν
  have p0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hasDerivAt_product_scaled.ne_zero
  have h_intro_56 : ∀ i, ι (τ i) ≠ 0 := fun i => (_root_.map_ne_zero ι).2 (norm_ne_zero_iff.1 ((t2 i).trans_ne
    (zpow_ne_zero _ (inv_ne_zero (Nat.cast_ne_zero.2 hasDerivAt_product_scaled.ne_zero)))))
  have m₂ : (diagonal fun i => w i / ι (τ i)) ∈ e.w.V.toSubring.matrix := diagonal_in_valuation_subring fun i => by
    rw [← div_mul_div_cancel₀ (zpow_ne_zero (e.tolocal_data_structure_weight_decomposition_proximity.H₀.wt i ⬝ᵥ ν) p0)]
    refine mul_mem (beta_plus_one_le_iter i) ((e.valuation_power_set_bound _).2 ?_)
    rw [map_div₀, map_zpow₀, hι, t2, e.v.hp.2]
    exact div_self_le_one _
  have gaussian_sum_period_domain : ι.mapMatrix P ∈ e.w.V.toSubring.matrix := lie_adjoint_and_bilinear_forms
  have bounded_rational_combination : ι.mapMatrix Q ∈ e.w.V.toSubring.matrix := matrix_auxiliary_linear_relation_existence
  have m₃ := mul_mem (mul_mem (mul_mem gaussian_sum_period_domain m₁) m₂) bounded_rational_combination
  rw [map_mul, map_mul, map_mul, map_mul, integrality_transfer_through_injective_map (V := ι.mapMatrix v) (B := ι.mapMatrix (φ β)) i₀ (by rw [← map_mul, v2, map_mul]) (by
    rw [real_to_complex_matrix_algebra_map_integer_matrix_properties, dg, ι.mapMatrix_apply (diagonal τ), diagonal_map (map_zero ι), diagonal_mul_diagonal]
    exact congrArg (fun d => _ * diagonal d) (funext fun i => (mul_div_cancel₀ (w i) (h_intro_56 i)).symm)), ← map_mul, ← map_mul] at m₃
  obtain ⟨γ, c0_prime_bound, x1⟩ := norm_one_approximation map_preserves_matrix implies_E h3 v1 (φ α) (φ β) fun i j => (hι _).symm.trans_le ((e.valuation_power_set_bound _).1 (m₃ i j))
  obtain ⟨⟨j, one_le_y_x⟩, y2⟩ := mul_mem c0_prime_bound h_beta_le_iterate
  obtain ⟨d', integer_matrix_one, total_scale⟩ := coprime_denominator_reduction (p := p) (mul_integral_extension_automorphism_3 h one_le_y_x) fun i j => by
    have : ‖(φ α * φ γ * φ β) i j‖ ≤ 1 := x1 i j
    rw [← map_mul, ← map_mul, mul_assoc] at this
    exact this
  exact ⟨d', _, j, _, integer_matrix_one, total_scale, inv_integral_extension_automorphism one_le_y_x, equiv_from_data three_pos (by rw [← det_inv_eq_inv_det one_le_y_x, map_preserves_one_p_adic_valuation_galois_2]; exact (inverse_in_level_set h3 y2).2.1),
    by rw [mul_assoc, right_inv_2 one_le_y_x, mul_one]⟩

end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.B
