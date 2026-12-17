import Proofs.hensel_lift_positivity
import Proofs.quotient_composition_lift
import Proofs.adic_approximation_units
import Proofs.loc_integral_matrix_conds
import Proofs.formal_series_valuation
import Proofs.finite_basis_decomposition

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.transfer_data_structure_lie_adjugation_intertwining.data_structure_height_bounds_and_theta_series_approximation
open Matrix almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2 almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.modulus_exponent_shifted almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.K Filter Topology
open almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.A hiding power_bounds
open matrix_degree_bounded (multiplier_structure transpose_2 le_pow_base_bound)
open frobenius_lift_framework (map_int_to_rat)
open MvPolynomial (eval aeval vanishingIdeal)
variable {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {p d N : ℕ} {β : sq_matrix D.n ℚ} {U : nat_le_mul_class D.n} {y : vec_2 D.n ℝ}

theorem integer_cast_bound_at_level {n : ℕ} (B : sq_matrix n ℤ) (a : vec_2 n ℤ) : map_int_to_rat B *ᵥ cast_vec_int_to_rat a = cast_vec_int_to_rat (B *ᵥ a) := funext fun i => ((Int.castRingHom ℚ).map_mulVec B a i).symm
theorem den [Fact p.Prime] (h3 : 3 < p) {v} (h : D.projection_structure_step_filtration_projection U N v) (u : multiplier_structure D D d β) (c : d.Coprime p) {η} (g : η ∈ transfer_structure_congruence D p)
    (k : semiconj_map p β * η ∈ unit_approximation_set D p 3) (s : ∀ a ∈ U, η *ᵥ combined_param p a ∈ Submodule.span (contraction_like_map p) (combined_param p '' (U : Set (vec_2 D.n ℚ)))) :
    D.valuation_divisibility_property_bounded_integer_matrix_constructions (U.map β.mulVecLin) N := by
  have n0 : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 h.1.ne'
  obtain ⟨π, hπ⟩ : ∃ π, (N : ℚ) • π = map_int_to_rat v := ⟨_, smul_inv_smul₀ n0 _⟩
  have e1 : ∀ j, cast_vec_int_to_rat (Pi.single j 1 : vec_2 D.n ℤ) = Pi.single j 1 := fun j => funext fun i => by simp [cast_vec_int_to_rat, Pi.single_apply]
  have p0 := fun j => h.2 (Pi.single j 1)
  simp only [← integer_cast_bound_at_level, ← hπ, e1, smul_mulVec, ← smul_sub, smul_dotProduct, smul_eq_zero_iff_right n0, U.smul_mem_iff n0] at p0
  have p1 : ∀ a, π *ᵥ a ∈ U := fun a => by
    rw [pi_eq_sum_univ' a, mulVec_sum]
    exact sum_mem fun j _ => by rw [mulVec_smul]; exact U.smul_mem _ (p0 j).1
  have p2 : ∀ x ∈ U, πᵀ *ᵥ transpose_relation D.L ℚ *ᵥ x = transpose_relation D.L ℚ *ᵥ x := fun x m => funext fun j => by
    have := (p0 j).2 x m
    rw [sub_dotProduct, sub_eq_zero, single_one_dotProduct, mulVec_single_one] at this
    exact this.symm
  have metric_det_is_unit := (L.M_nonsingular (R := ℚ) D.mem).isUnit
  have two_pow_le_ack_three : πᵀ * (transpose_relation D.L ℚ * π) = transpose_relation D.L ℚ * π := mulVec_injective (funext fun a => by simp only [← mulVec_mulVec, p2 _ (p1 a)])
  have pow_four_le_two_pow : πᵀ * transpose_relation D.L ℚ = transpose_relation D.L ℚ * π := by
    have := congrArg transpose two_pow_le_ack_three
    rw [transpose_mul, transpose_mul, transpose_transpose, L.ad_trace_form_symmetric, mul_assoc] at this
    exact this.symm.trans two_pow_le_ack_three
  have ad_H_is_diagonalizable : ∀ x ∈ U, π *ᵥ x = x := fun x m => mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 metric_det_is_unit) (by
    rw [mulVec_mulVec, ← pow_four_le_two_pow, ← mulVec_mulVec, p2 x m])
  have real_inner_product_compatibility : transpose_relation D.L (contraction_like_map p) = semiconj_map p (transpose_relation D.L ℚ) := Matrix.ext fun _ _ => (map_intCast (to_rat_alg_hom p) _).symm
  have r := right_inverse_in_units_set h3 g
  have q := existence_of_commuting_projection (K := semiconj_map p (transpose_relation D.L ℚ)) (v := semiconj_map p π) ((to_rat_alg_hom p).map_det (transpose_relation D.L ℚ) ▸ metric_det_is_unit.map (to_rat_alg_hom p) :) ((map_preserves_multiplication_p_adic_valuation_galois_2 πᵀ _).symm.trans (by rw [pow_four_le_two_pow, map_preserves_multiplication_p_adic_valuation_galois_2]))
    (by rw [← real_inner_product_compatibility]; nth_rw 2 [← L.parabolic_automorphism_structure.transpose_relation (B.mem_set_implies_property h3 g).2 r]; rw [mul_assoc _ η, r, mul_one]) (left_inverse_in_units_set h3 g)
    ((map_preserves_multiplication_p_adic_valuation_galois_2 _ _).symm.trans (congrArg _ (mulVec_injective (funext fun a => (mulVec_mulVec _ _ _).symm.trans (ad_H_is_diagonalizable _ (p1 a))))))
    (Matrix.ext_of_mulVec_single fun j => by
      rw [show (Pi.single j 1 : vec_2 D.n (contraction_like_map p)) = combined_param p (Pi.single j 1) from funext fun i =>
        (Pi.apply_single (fun _ => to_rat_alg_hom p) (fun _ => map_zero _) j 1 i).trans (by rw [map_one]) |>.symm]
      simp only [← mulVec_mulVec, map_smul_compat_p_adic_valuation_galois_2]
      exact Submodule.span_le (p := LinearMap.eqLocus (semiconj_map p π).mulVecLin .id).2 (Set.forall_mem_image.2 fun x m =>
        (map_smul_compat_p_adic_valuation_galois_2 π x).trans (congrArg _ (ad_H_is_diagonalizable x m))) (s _ (p1 _)))
  obtain ⟨d0, i, hm, -, ⟨A, a⟩, A', a'⟩ := iff_integral_extension_automorphism.1 u
  have z : map_int_to_rat (A * v * A') = ((d * d : ℕ) : ℚ) • (β * map_int_to_rat v * β⁻¹) := by
    rw [mul_integral_extension_automorphism_2, mul_integral_extension_automorphism_2, a, a', smul_mul_assoc, smul_mul_smul_comm, Nat.cast_mul]
  obtain ⟨B', b⟩ := coprime_scalar_reduction hasDerivAt_product_scaled (mul_pos d0 d0) z (Nat.lt_pow_self (hasDerivAt_product_scaled (p := p)).one_lt).le fun l => by
    have := ((K.modular_set_implies_condition (q := l) k).hasDeriv_mul_eventuallyEq (int_reduction_norm_bounded v)).hasDeriv_mul_eventuallyEq (integral_iff_unit_everywhere.1 k.2.2 l)
    have w : η * semiconj_map p (frobenius_lift_framework.map_int_to_rat v) * η⁻¹ = semiconj_map p (frobenius_lift_framework.map_int_to_rat v) := by
      rw [← hπ, Nat.cast_smul_eq_nsmul, map_eq_cast_ring_hom_map, map_nsmul, mul_smul_comm, smul_mul_assoc, ← map_eq_cast_ring_hom_map, q]
    rwa [Matrix.mul_inv_rev, ← mul_assoc, mul_assoc _ η, mul_assoc (semiconj_map p β), w, det_inv_eq_inv_det u, ← map_preserves_multiplication_p_adic_valuation_galois_2, ← map_preserves_multiplication_p_adic_valuation_galois_2] at this
  obtain ⟨m, n, e⟩ := Nat.isCoprime_iff_coprime.2 ((c.mul_left c).pow_right (d * d))
  obtain ⟨B, b⟩ : ∃ B, map_int_to_rat B = β * map_int_to_rat v * β⁻¹ := ⟨m • (A * v * A') + n • B', by
    rw [show map_int_to_rat (m • (A * v * A') + n • B') = (m : ℚ) • map_int_to_rat (A * v * A') + (n : ℚ) • map_int_to_rat B' from Matrix.ext fun _ _ => by
        simp only [map_int_to_rat, map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_add, Int.cast_mul], z, b,
      smul_smul, smul_smul, ← add_smul, show (m : ℚ) * _ + n * _ = 1 by exact_mod_cast e, one_smul]⟩
  refine ⟨h.1, fun a => ⟨B *ᵥ a, ?_⟩⟩
  rw [← integer_cast_bound_at_level, b, ← hπ, ← mulVec_mulVec, ← mulVec_mulVec, smul_mulVec]
  refine ⟨⟨_, U.smul_mem _ (p1 _), rfl⟩, ?_⟩
  rintro _ ⟨x, m, rfl⟩
  nth_rw 1 [← one_mulVec (cast_vec_int_to_rat a)]
  rw [← i, ← mulVec_mulVec, ← mulVec_smul, ← mulVec_sub, ← vecMul_transpose, ← dotProduct_mulVec, mulVecLin_apply, mulVec_mulVec x,
    mulVec_mulVec x, ← mul_assoc, L.parabolic_automorphism_structure.transpose_relation hm.1 i, ← smul_sub, smul_dotProduct, sub_dotProduct, ← vecMul_transpose π, ← dotProduct_mulVec,
    p2 x m, sub_self, smul_zero]
theorem orbit_triviality (h : D.good_sequence_properties U y) : D.shifted_set U y = D.shifted_set U 0 := Set.ext fun x => and_congr_right fun _ => by
  rw [sub_zero]; exact (real_span_lie U).sub_mem_iff_left h.2.2
variable (C U) in
def vanishing_on_ideal (v : Fin (C.r 3) → ℂ) : Prop := ∀ F ∈ vanishingIdeal ℂ (good_tuple_structure_polynomial_representation_and_determinant_solvers.small_nats_distinct_mod_p_private (fun _ => 1) (C.θ 3) (D.shifted_set U 0)), ∀ s : ℂ, s ≠ 0 → eval (s • v) F = 0
theorem evaluation_alg_hom_at_point {σ τ : Type} (x : τ → ℂ) (g : σ → MvPolynomial τ ℂ) (P) : eval x (aeval g P) = eval (fun k => eval x (g k)) P :=
  DFunLike.congr_fun (MvPolynomial.ringHom_ext (f := (eval x).comp (aeval g : _ →ₐ[ℂ] _).toRingHom) (by simp) (by simp)) P
theorem rel_zero_explicit_form {ι κ : Type} {n : ℕ} (ε : Option (Option ι) ≃ Fin (n + 1)) {S : Set (κ → ℂ)} (h : good_tuple_structure_polynomial_representation_and_determinant_solvers.finite_generation_bound S n) (i) (I : Option ι → κ) :
    ∃ R : MvPolynomial (Option ι) ℂ, R ≠ 0 ∧ ∀ v : κ → ℂ, v i ≠ 0 → (∀ F ∈ vanishingIdeal ℂ S, ∀ s : ℂ, s ≠ 0 → eval (s • v) F = 0) →
      eval (fun j => v (I j) / v i) R = 0 := by
  obtain ⟨R, height_zero_real, r⟩ := h fun k => .X ((ε.symm k).elim i I)
  obtain ⟨w, hw⟩ : ∃ w, eval w (R * .X (ε none)) ≠ 0 := not_forall.1 fun h => mul_ne_zero height_zero_real (MvPolynomial.X_ne_zero (ε none))
    (MvPolynomial.funext fun w => by rw [h w, map_zero])
  rw [map_mul, MvPolynomial.eval_X, mul_ne_zero_iff] at hw
  refine ⟨aeval (fun k => (.C (w (ε none)) * (ε.symm k).elim 1 .X : MvPolynomial (Option ι) ℂ)) R, fun z => hw.1 ?_, fun v v0 z => ?_⟩
  · have := congrArg (eval fun j => w (ε (some j)) / w (ε none)) z
    rw [evaluation_alg_hom_at_point, map_zero] at this
    refine (congrArg (eval · R) (funext fun k => ?_)).trans this
    obtain ⟨_ | k, rfl⟩ := ε.surjective k <;> simp [mul_div_cancel₀ _ hw.2]
  · have := z _ r _ (div_ne_zero hw.2 v0)
    rw [evaluation_alg_hom_at_point] at this
    rw [evaluation_alg_hom_at_point]
    refine (congrArg (eval · R) (funext fun k => ?_)).trans this
    obtain ⟨_ | k, rfl⟩ := ε.surjective k <;> simp [v0, div_mul_eq_mul_div, mul_div_assoc]
theorem rel (rk : good_tuple_structure_polynomial_representation_and_determinant_solvers.neighborhood_growth_bound) {ι : Type} [Fintype ι] (i) (I : Option ι → Fin (C.r 3)) (U) : ∃ R : MvPolynomial (Option ι) ℂ, R ≠ 0 ∧
    ∀ y, D.good_sequence_properties U y → D.product_height U y = Nat.card ι → ∀ v, v i ≠ 0 → vanishing_on_ideal C U v → eval (fun j => v (I j) / v i) R = 0 := by
  by_cases h : ∃ y, D.good_sequence_properties U y ∧ D.product_height U y = Nat.card ι
  · obtain ⟨y, a, b⟩ := h
    have r := rk D 3 _ (C.θ 3) _ three_pos dvd_rfl (C.base 3 three_pos dvd_rfl).1 U y (L.strong_implies_weak_condition a)
    rw [orbit_triviality a] at r
    exact (rel_zero_explicit_form (Fintype.equivFinOfCardEq (by simp [b])) r i I).imp fun R u => ⟨u.1, fun _ _ _ => u.2⟩
  · exact ⟨1, one_ne_zero, fun y a b => (h ⟨y, a, b⟩).elim⟩
theorem exp_ad_in_closure {e : Loc p} {Λ} {Z₀ : vec_2 e.s.N e.w.V} (l : main_arithmetic_geometry_results e.H e.μ Λ Z₀) {t : e.w.V} (t0 : t ≠ 0) (P : MvPolynomial _ ℂ)
    (h : ∀ Z, main_arithmetic_geometry_results e.H e.μ Λ Z → (∀ i, t ∣ Z i - Z₀ i) → eval (e.w.V.subtype ∘ Z) P = 0) (Z) (z : main_arithmetic_geometry_results e.H e.μ Λ Z) : eval Z P = 0 := by
  have ev : ∀ s, (aeval (fun i => Polynomial.C (Z₀ i : ℂ) + Polynomial.C (Z i - Z₀ i) * .X) P).eval s =
      eval (fun i => Z₀ i + (Z i - Z₀ i) * s) P := fun s => DFunLike.congr_fun (MvPolynomial.ringHom_ext
    (f := (Polynomial.evalRingHom s).comp (aeval _ : _ →ₐ[ℂ] _).toRingHom) (by simp) (by simp)) P
  obtain ⟨j, hj⟩ := Q.valuation_uniform_bound_exists e (fun i => Z i - Z₀ i) one_pos
  have := ev 1
  rw [Polynomial.eq_zero_of_infinite_isRoot _ (Set.infinite_of_injective_forall_mem (f := fun k : ℕ => (t : ℂ) * p ^ j * k)
    (fun _ _ q => Nat.cast_injective (mul_left_cancel₀ (mul_ne_zero (fun u => t0 (Subtype.ext u)) (pow_ne_zero j
      (Nat.cast_ne_zero.2 e.v.hp.1.ne_zero))) q)) fun k => (ev _).trans (Eq.trans (congrArg (eval · P) (funext fun i => ?_))
      (h (fun i => Z₀ i + t * (k * ⟨_, (e.valuation_power_set_bound _).2 (hj i)⟩)) (fun i n => by_contra fun m => n (Subtype.ext ?_)) fun i => by simp)))] at this
  · simpa using this.symm
  · simp
    ring
  · simp [show Z₀ i = 0 from by_contra fun u => m (l i u), show Z i = 0 from by_contra fun u => m (z i u)]

theorem iterate_R_ge_two (lipschitz_polynomial_coincidence_result : lipschitz_polynomial_coincidence) {e : Loc p} (v : p_adic_complete_regular p e.w.V) (γ : hypothesis_structure_nonzero_weights e.H e.μ e.w.V) (Λ : algebraic_group_decomposition.lie_algebra_basis_structure e.l) {κ : Type} [Fintype κ]
    (G : κ → MvPowerSeries (Fin e.s.m) e.w.V) (i : Function.Injective (of fun a k => (MvPowerSeries.coeff (Finsupp.single k 1) (G a)).1).mulVec)
    (M : ℕ → sq_matrix e.s.N e.w.V) (a : ∀ n, weight_condition_and_lattice_diff e.H ⊤ (1 + (p : e.w.V) ^ (n + 2) • M n))
    (r : ∀ I : Option {k // e.H.wt (e.s.low k).1 ∈ Λ} → κ, ∃ R : MvPolynomial _ ℂ, R ≠ 0 ∧ ∀ n Z (ev : _ →ₐ[e.w.V] e.w.V),
      main_arithmetic_geometry_results e.H e.μ Λ Z → (∀ i, (p : e.w.V) ^ 2 ∣ Z i) → strict_weight_vanishing e.H e.μ (ex e.H (-pair_shift e fun k => p * ev (.X k)) *
        (1 + (p : e.w.V) ^ (n + 2) • M n) * ex e.H Z) → eval (fun j => (ev (G (I j))).1) R = 0) :
    ∃ n n', n < n' ∧ ∃ Z₀ t, main_arithmetic_geometry_results e.H e.μ Λ Z₀ ∧ t ≠ 0 ∧ ∀ Z, main_arithmetic_geometry_results e.H e.μ Λ Z → (∀ i, t ∣ Z i - Z₀ i) → ∃ Z' W, main_arithmetic_geometry_results e.H e.μ Λ Z' ∧
      main_arithmetic_geometry_results e.H e.μ ⊤ W ∧ strict_weight_vanishing e.H e.μ (ex e.H (-W) * (1 + (p : e.w.V) ^ (n + 2) • M n) * ex e.H Z) ∧
        strict_weight_vanishing e.H e.μ (ex e.H (-W) * (1 + (p : e.w.V) ^ (n' + 2) • M n') * ex e.H Z') := by
  classical
  obtain ⟨_, j, hj⟩ := e.cp
  obtain ⟨ω, hω⟩ : ∃ ω : e.w.V →+* ℂ_[p], ∀ a, ω a = j a := ⟨j.toRingHom.comp e.w.V.subtype, fun _ => rfl⟩
  have epsilon_param_2 : ∀ a, ‖ω a‖ = e.v.ν a := fun a => by rw [hω, hj]
  have witness_from_mem : Function.Injective ω := fun a b h => Subtype.ext (j.injective (by rwa [← hω, ← hω]))
  obtain ⟨τ, sc_inv_lam_pow_le_one⟩ := witness_from_mem.hasLeftInverse
  have h_tau_pow : ∀ a, ‖a‖ ≤ 1 → ω (τ a) = a := fun a h => by
    obtain ⟨a, rfl⟩ := j.surjective a
    lift a to e.w.V using (e.valuation_power_set_bound a).2 (hj a ▸ h)
    rw [← hω, sc_inv_lam_pow_le_one]
  have h_intro_56 : τ 0 = 0 := map_zero ω ▸ sc_inv_lam_pow_le_one 0
  have tau_exists : ∀ {ι : Type} [Fintype ι] (w w' : ι → ℂ_[p]), ‖w‖ ≤ 1 → ‖w'‖ ≤ 1 → ∀ k, e.v.ν (τ (w k) - τ (w' k) : e.w.V) ≤ ‖w - w'‖ :=
    fun w w' h h' k => by
      rw [← epsilon_param_2, map_sub, h_tau_pow _ ((norm_le_pi_norm w k).trans h), h_tau_pow _ ((norm_le_pi_norm w' k).trans h')]
      exact norm_le_pi_norm (w - w') k
  obtain ⟨ev, e1, e2⟩ := idempotent_trace_decomposition v e.s.m
  choose ζ W h using fun n => section_agrees_on_neighborhood v γ (dvd_pow_self (p : e.w.V) (n + 1).succ_ne_zero) (a n) Λ
  obtain ⟨L, L1, L2⟩ : ∃ L : ({k // e.H.wt (e.s.low k).1 ∈ Λ} → ℂ_[p]) × ({k // e.H.wt (e.s.low k).1 ∉ Λ} → ℂ_[p]) →L[ℂ_[p]]
      Fin e.s.m → ℂ_[p], (∀ {w k} m, L w k = w.1 ⟨k, m⟩) ∧ ∀ {w k} m, L w k = w.2 ⟨k, m⟩ :=
    ⟨.pi fun k => if m : e.H.wt (e.s.low k).1 ∈ Λ then .comp (.proj (⟨k, m⟩ : {k // e.H.wt (e.s.low k).1 ∈ Λ})) (.fst _ _ _)
      else .comp (.proj (⟨k, m⟩ : {k // e.H.wt (e.s.low k).1 ∉ Λ})) (.snd _ _ _),
      fun m => by rw [ContinuousLinearMap.pi_apply, dif_pos m]; rfl,
      fun m => by rw [ContinuousLinearMap.pi_apply, dif_neg m]; rfl⟩
  obtain ⟨z, integer_matrix_one, total_scale⟩ : ∃ z : _ → vec_2 e.s.N e.w.V, (∀ x, main_arithmetic_geometry_results e.H e.μ Λ (z x)) ∧ ∀ x, z x = pair_shift e fun k => p ^ 2 * τ (L (x, 0) k) :=
    ⟨_, fun x => weighted_single_sum_in_lattice fun k n => by_contra fun m => n (by rw [show L (x, 0) k = 0 from L2 m, h_intro_56, mul_zero]), fun _ => rfl⟩
  choose c hc using fun n x k => ((h n _ (integer_matrix_one x)).2.2.2.1 (e.s.low k).1).2.1
  have p2 := pow_ne_zero 2 (zeta_eval_pair (e := e))
  have key : ∀ n x, (pair_shift e fun k => p * (p * τ (L (x, fun k => ω (p ^ n * c n x k.1)) k))) = W n (z x) := fun n x =>
    ring_hom_unique_if_close (h n _ (integer_matrix_one x)).2.1 fun k => by
      by_cases m : e.H.wt (e.s.low k).1 ∈ Λ
      · rw [((h n _ (integer_matrix_one x)).2.2.2.1 _).1 m, total_scale, weighted_single_sum_eval, sq, mul_assoc]
        exact congrArg (fun a => _ * (_ * τ a)) ((L1 m).trans (L1 (w := (x, 0)) m).symm)
      · rw [L2 m]
        dsimp only
        rw [sc_inv_lam_pow_le_one, eq_add_of_sub_eq (hc n x k), total_scale, weighted_single_sum_eval,
          show L (x, 0) k = 0 from L2 m, h_intro_56]
        ring
  have level_c_preservation : ∀ t x x', (∀ k, t ∣ τ (x k) - τ (x' k)) → ∀ i, (p : e.w.V) ^ 2 * t ∣ z x i - z x' i := fun t x x' u => by
    rw [total_scale, total_scale]
    refine divisibility_preserved_by_reconstruction fun k => mul_sub ((p : e.w.V) ^ 2) _ _ ▸ mul_dvd_mul_left _ ?_
    by_cases m : e.H.wt (e.s.low k).1 ∈ Λ
    · rw [show L (x, 0) k = x ⟨k, m⟩ from L1 m, show L (x', 0) k = x' ⟨k, m⟩ from L1 m]
      exact u _
    · rw [show L (x, 0) k = L (x', 0) k from (L2 m).trans (L2 (w := (x', 0)) m).symm, sub_self]
      exact dvd_zero t
  have p_is_nonunit : ‖ω p‖ < 1 := (epsilon_param_2 _).trans_lt (units_map_uniformizer.trans_lt (poly_q_is (e := e)))
  have sd : HasStrictFDerivAt (fun w a => ω (ev (τ ∘ w) (G a))) (LinearMap.toContinuousLinearMap (of fun a k =>
      ω (p * MvPowerSeries.coeff (Finsupp.single k 1) (G a))).mulVecLin) (L 0) := by
    rw [map_zero, hasStrictFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro c c0
    filter_upwards [Metric.closedBall_mem_nhds (0, 0) (lt_min c0 one_pos)] with w m
    obtain ⟨m1, double_poly_map⟩ := max_le_iff.1 (show max ‖w.1‖ ‖w.2‖ ≤ _ from mem_closedBall_zero_iff.1 m)
    rw [le_min_iff] at m1 double_poly_map
    have n := fun w m k => tau_exists (ι := Fin e.s.m) w 0 m (norm_zero.trans_le one_pos.le) k
    simp only [Pi.zero_apply, h_intro_56, sub_zero] at n
    obtain ⟨ρ, product_triple_le, rho_eq_s_on_G2⟩ := count_in_set (f := Sum.elim (τ ∘ w.1) (τ ∘ w.2)) c0.le (Sum.forall.2 ⟨fun k => (n _ m1.2 k).trans m1.1,
      fun k => (n _ double_poly_map.2 k).trans double_poly_map.1⟩)
    obtain ⟨t, t1, t2⟩ := count_in_set (norm_nonneg _) (tau_exists _ _ m1.2 double_poly_map.2)
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a => le_trans (Eq.trans_le ?_ (divisibility_iff_padic_norm_bound.1 (e2 (G a) ρ t (τ ∘ w.1) (τ ∘ w.2)
      fun k => ⟨rho_eq_s_on_G2 (.inl k), rho_eq_s_on_G2 (.inr k), t2 k⟩))) ((map_mul e.v.ν ρ.1 t).trans_le (mul_le_mul product_triple_le t1 (e.v.ν.nonneg _) c0.le))
    rw [← epsilon_param_2, map_sub ω, map_sub ω, map_sum ω]
    refine congrArg (fun s => ‖ω (ev (τ ∘ w.1) (G a)) - ω (ev (τ ∘ w.2) (G a)) - s‖) (show ∑ k, ω (p * MvPowerSeries.coeff
      (Finsupp.single k 1) (G a)) * (w.1 k - w.2 k) = _ from Finset.sum_congr rfl fun k _ => ?_)
    exact (by
      rw [map_mul ω _ (_ - _), map_sub, Function.comp_apply, Function.comp_apply, h_tau_pow _ ((norm_le_pi_norm _ k).trans m1.2),
        h_tau_pow _ ((norm_le_pi_norm _ k).trans double_poly_map.2)])
  have nat_log_eval : Function.Injective (of fun a k => ω (p * MvPowerSeries.coeff (Finsupp.single k 1) (G a))).mulVecLin :=
    (injective_iff_map_eq_zero _).2 fun w u => by
      have : j.symm ∘ w = 0 := i (funext fun a => j.injective (mul_left_cancel₀ ((witness_from_mem.ne_iff' (map_zero ω)).2 zeta_eval_pair) (by
        have := congrFun u a
        simp only [mulVecLin_apply, mulVec, dotProduct, of_apply, map_mul, mul_assoc, ← Finset.mul_sum, hω (MvPowerSeries.coeff _ _)] at this
        simpa only [mulVec, dotProduct, of_apply, map_sum, map_mul, Function.comp_apply, RingEquiv.apply_symm_apply, Pi.zero_apply,
          mul_zero, map_zero, Finset.sum_const_zero] using this)))
      exact funext fun k => j.symm.injective ((congrFun this k).trans (map_zero _).symm)
  have iL : Function.Injective L := fun a b u => Prod.ext (funext fun k => (L1 k.2).symm.trans ((congrFun u k).trans (L1 k.2)))
    (funext fun k => (L2 k.2).symm.trans ((congrFun u k).trans (L2 k.2)))
  obtain ⟨φ, hφ⟩ : ∃ φ : ℕ → _ → {k // e.H.wt (e.s.low k).1 ∉ Λ} → ℂ_[p], ∀ n x, φ n x = fun k => ω (p ^ n * c n x k.1) :=
    ⟨_, fun _ _ => rfl⟩
  simp only [← hφ] at key
  have lp : ∀ n, LipschitzOnWith (‖ω p‖₊ ^ n) (φ n) (Metric.ball 0 1) := fun n => lipschitzOnWith_iff_dist_le_mul.2 fun x m x' m' => by
    obtain ⟨t, t1, t2⟩ := count_in_set (norm_nonneg _) (tau_exists _ _ (mem_ball_zero_iff.1 m).le (mem_ball_zero_iff.1 m').le)
    rw [dist_eq_norm, dist_eq_norm]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => ?_
    have := ((h n _ (integer_matrix_one x)).2.2.2.2 _ _ (integer_matrix_one x')).1 (level_c_preservation t x x' t2) (e.s.low k).1
    rw [Pi.sub_apply, hc, hc, ← mul_sub, mul_dvd_mul_iff_left (pow_ne_zero _ zeta_eval_pair)] at this
    rw [Pi.sub_apply, hφ, hφ, ← map_sub, ← mul_sub, map_mul, map_pow, norm_mul, norm_pow, epsilon_param_2 (_ - _)]
    exact mul_le_mul_of_nonneg_left ((divisibility_iff_padic_norm_bound.1 ((dvd_mul_left t _).trans this)).trans t1) (by positivity)
  have p_adic_prime_nonzero : ∀ n, ‖φ n 0‖ ≤ (‖ω p‖₊ ^ n : NNReal) := fun n => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => by
    simp only [hφ]
    rw [map_mul, map_pow, norm_mul, norm_pow, epsilon_param_2 (c _ _ _)]
    exact mul_le_of_le_one_right (by positivity) (v_invariant_under_proj _)
  have nat_literal_bound : ∀ I : Option {k // e.H.wt (e.s.low k).1 ∈ Λ} → κ, ∃ R : MvPolynomial _ ℂ_[p], R ≠ 0 ∧ ∀ n, ∀ x ∈ Metric.ball 0 (1 : ℝ),
      eval ((fun a => ω (ev (τ ∘ L (x, φ n x)) (G a))) ∘ I) R = 0 := fun I => (r I).elim fun R u =>
    ⟨R.map j.toRingHom, ((MvPolynomial.map_injective j.toRingHom j.injective).ne_iff' (map_zero _)).2 u.1, fun n x _ => by
      have := congrArg j.toRingHom (u.2 n _ (ev (τ ∘ L (x, φ n x))) (h n _ (integer_matrix_one x)).1 (fun i => by
        have := divisibility_preserved_by_reconstruction (e := e) (w' := 0) (w := fun k => p ^ 2 * τ (L (x, 0) k)) (t := p ^ 2) (fun k => by simp) i
        rw [← total_scale, show pair_shift e (0 : Fin e.s.m → e.w.V) = 0 by simp [pair_shift], Pi.zero_apply, sub_zero] at this
        exact sub_add_cancel (ζ n (z x) i) (z x i) ▸ dvd_add ((pow_dvd_pow _ (by omega)).trans ((h n _ (integer_matrix_one x)).2.2.2.1 i).2.2) this)
        (by simp only [e1, Function.comp_apply, key]; exact (h n _ (integer_matrix_one x)).2.2.1))
      rw [MvPolynomial.map_eval, map_zero] at this
      exact (congrArg (eval · _) (funext fun a => hω _)).trans this⟩
  have pi : ∃ n n', n ≠ n' ∧ ∃ x ∈ Metric.ball 0 (1 : ℝ), φ n =ᶠ[𝓝 x] φ n' := lipschitz_polynomial_coincidence_result ℂ_[p] _ _ κ _ _ φ _ 1 one_pos
    (sd.comp 0 L.hasStrictFDerivAt) (nat_log_eval.comp iL) (NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one p_is_nonunit) (fun n => ⟨lp n, p_adic_prime_nonzero n⟩) nat_literal_bound
  obtain ⟨n, n', ne, x, x1, c0_prime_bound⟩ := pi
  wlog l : n < n' generalizing n n'
  · exact this n' n ne.symm c0_prime_bound.symm (by omega)
  obtain ⟨δ, δ0, intermediate_field_witness⟩ := Metric.eventually_nhds_iff.1 c0_prime_bound
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one δ0 p_is_nonunit
  refine ⟨n, n', l, _, p ^ 2 * p ^ k, (h n _ (integer_matrix_one x)).1, mul_ne_zero p2 (pow_ne_zero k zeta_eval_pair), fun Z l d => ?_⟩
  obtain ⟨y, one_le_y_x, rfl, y2⟩ := ((h n _ (integer_matrix_one x)).2.2.2.2 _ Z l).2 d
  choose b hb using y2
  have off_diag_param : ∃ x', z x' = y ∧ dist x' x < δ := ⟨fun q => ω (τ (x q) + p ^ k * b (e.s.low q).1), (total_scale _).trans (ring_hom_unique_if_close one_le_y_x fun q => by
    by_cases m : e.H.wt (e.s.low q).1 ∈ Λ
    · rw [eq_add_of_sub_eq (hb _), total_scale, weighted_single_sum_eval, L1 m, L1 m]
      dsimp only
      rw [sc_inv_lam_pow_le_one]
      ring
    · rw [L2 m]
      exact ((congrArg _ h_intro_56).trans (mul_zero _)).trans (by_contra fun u => m (one_le_y_x _ (Ne.symm u)).2)), (dist_pi_lt_iff δ0).2 fun q => by
      rw [dist_eq_norm, map_add, h_tau_pow _ ((norm_le_pi_norm x q).trans (mem_ball_zero_iff.1 x1).le), add_sub_cancel_left, map_mul, map_pow,
        norm_mul, norm_pow, epsilon_param_2 (b _)]
      exact (mul_le_of_le_one_right (by positivity) (v_invariant_under_proj _)).trans_lt hk⟩
  obtain ⟨x', rfl, u⟩ := off_diag_param
  exact ⟨_, _, (h n' _ one_le_y_x).1, (h n _ one_le_y_x).2.1, (h n _ one_le_y_x).2.2.1, by rw [← key, intermediate_field_witness u, key]; exact (h n' _ one_le_y_x).2.2.1⟩

end almost_complex_lattice_automorphic.transfer_data_structure_lie_adjugation_intertwining.data_structure_height_bounds_and_theta_series_approximation
