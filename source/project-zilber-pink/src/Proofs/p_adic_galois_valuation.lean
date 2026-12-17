import Proofs.lie_lattice_congruence

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2
open Matrix data_bundle_almost_complex_lattice_automorphic
open frobenius_lift_framework (rule_entry OpSubgroupStructure Eqv map_int_to_rat is_clearable_by_scaling dvd_map)
variable {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {p n : ℕ}
theorem mul_integral_extension_automorphism_4 (α β : sq_matrix n ℚ) : matrix_degree_bounded.le_pow_base_bound (α * β) = matrix_degree_bounded.le_pow_base_bound α * matrix_degree_bounded.le_pow_base_bound β := Matrix.map_mul (f := Rat.castHom ℂ)
theorem one_integral_extension_automorphism : matrix_degree_bounded.le_pow_base_bound (1 : sq_matrix n ℚ) = 1 := Matrix.map_one _ Rat.cast_zero Rat.cast_one
theorem map_commutes_with_nsmul (k : ℕ) (α : sq_matrix n ℚ) : semiconj_map p ((k : ℚ) • α) = (k : contraction_like_map p) • semiconj_map p α := by
  rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]
  exact map_nsmul (to_rat_alg_hom p).mapMatrix k α
theorem unit_criterion_iff {a : sq_matrix n (contraction_like_map p)} : p_adic_approximation_p_adic_valuation_galois_2 1 a 0 ↔ ∀ q, norm_bounded_by_p_adic_valuation_galois_2 q 1 a := by simp [equiv_iff_valuation]
theorem adjoint_reduction_compat (t : vec_2 D.n ℚ) : ad D.L (contraction_like_map p) (combined_param p t) = semiconj_map p (ad D.L ℚ t) := Matrix.ext fun i j => funext fun q => by
  simp [ad, combined_param, semiconj_map, Matrix.sum_apply]
theorem galois_commutes_with_reduced_adjoin {t : vec_2 D.n ℚ} {θ : sq_matrix D.n ℚ} (h : θ ∈ Algebra.adjoin ℚ {ad D.L ℚ t}) {g : sq_matrix D.n (contraction_like_map p)} (a : Lie.is_good_transform D.L g)
    (f : g *ᵥ combined_param p t = combined_param p t) : g * semiconj_map p θ = semiconj_map p θ * g := by
  induction h using Algebra.adjoin_induction with
  | mem z hz => rw [Set.mem_singleton_iff.1 hz, ← adjoint_reduction_compat, a.2, f]
  | algebraMap r =>
    rw [show semiconj_map p (algebraMap ℚ (sq_matrix D.n ℚ) r) = scalar _ (to_rat_alg_hom p r) from diagonal_map (map_zero (to_rat_alg_hom p))]
    exact (scalar_commute _ (fun _ => Commute.all _ _) g).symm
  | add x y _ _ hx hy => rw [show semiconj_map p (x + y) = semiconj_map p x + semiconj_map p y from map_add (to_rat_alg_hom p).mapMatrix x y, mul_add, add_mul, hx, hy]
  | mul x y _ _ hx hy => rw [map_preserves_multiplication_p_adic_valuation_galois_2, ← Matrix.mul_assoc, hx, Matrix.mul_assoc, hy, Matrix.mul_assoc]
theorem fixed_point_eigenvalue_one {U : nat_le_mul_class D.n} {θ : sq_matrix D.n ℚ} {y : vec_2 D.n ℝ} (hy : y ∈ real_span_lie U) (h : ∀ a ∈ U, θ *ᵥ a = a) : matrix_degree_bounded.transpose_2 θ y = y := by
  refine LinearMap.eqOn_span (f := (θ.map (Rat.cast : ℚ → ℝ)).mulVecLin) (g := LinearMap.id) ?_ hy
  rintro _ ⟨a, ha, rfl⟩
  exact funext fun i => (RingHom.map_mulVec (Rat.castHom ℝ) θ a i).symm.trans (by rw [h a ha]; rfl)
theorem adjoint_pair_vanishing_symmetry {a b : vec_2 D.n ℚ} (h : ad D.L ℚ a *ᵥ b = 0) : ad D.L ℚ b *ᵥ a = 0 := funext fun k => by
  have := congrFun h k
  simp only [ad, mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Finset.sum_mul,
    Pi.zero_apply] at this ⊢
  rw [Finset.sum_comm, ← neg_eq_zero, ← this, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [D.L.alt i j k]; push_cast; ring
theorem divisibility_implies_fixed_point_mod_p (hp : p.Prime) (h3 : 3 < p) {u : ℕ → sq_matrix n ℤ} {γ : sq_matrix n (contraction_like_map p)} (hu : structure_good_function u γ) {t : vec_2 n ℤ}
    (h : ∀ (N : ℕ) i, 0 < N → (N : ℤ) ∣ (u N *ᵥ t - t) i) : γ *ᵥ combined_param p (cast_vec_int_to_rat t) = combined_param p (cast_vec_int_to_rat t) := by
  let Z : sq_matrix n ℤ := .of fun i _ => t i
  have : γ * semiconj_map p (map_int_to_rat Z) = semiconj_map p (map_int_to_rat Z) := prime_gt_three_implies_equal hp h3 fun M l => equiv_iff_valuation.2 fun q => by
    refine ((equiv_iff_valuation.1 (hu M l.1 l.2.2) q).sandwich_mul_distrib (integral_zero_diff (norm_nonneg _)) (norm_nonneg _) (int_reduction_norm_bounded _) (int_reduction_norm_bounded Z)).symm.trans ?_
    choose k hk using fun i => h M i l.1
    refine map_preserves_multiplication_p_adic_valuation_galois_2 _ _ ▸ mul_integral_extension_automorphism_2 _ _ ▸ equiv_iff_valuation.1 (equiv_of_eqv hp ⟨0, .of fun i _ => k i, Matrix.ext fun i j => ?_⟩) q
    simpa [map_int_to_rat, Z, Matrix.mul_apply, mulVec, dotProduct] using congrArg (Int.cast : ℤ → ℚ) (hk i)
  exact funext fun i => congrFun (congrFun this i) i
theorem integral_lift_via_coprime_denominator {α : sq_matrix n ℚ} {A : sq_matrix n ℤ} {d : ℕ} (hd : d.Coprime p) (h0 : 0 < d) (a : map_int_to_rat A = (d : ℚ) • α)
    (h : ∀ q : primes_neq_p p, norm_bounded_by_p_adic_valuation_galois_2 q 1 (semiconj_map p α)) : ∃ B, map_int_to_rat B = α := by
  refine ⟨.of fun i j => (α i j).num, Matrix.ext fun i j => Rat.coe_int_num_of_den_eq_one
    (Nat.eq_one_iff_not_exists_prime_dvd.2 fun l hl e => norm_le_one_denominator_coprime (h ⟨⟨l, hl⟩, fun e' => ?_⟩ i j) e)⟩
  have h2 : α i j = Rat.divInt (A i j) d := by
    rw [Rat.divInt_eq_div, eq_div_iff (by exact_mod_cast h0.ne'), mul_comm]
    exact (congrFun (congrFun a i) j).symm
  exact hl.one_lt.ne' (Nat.eq_one_of_dvd_coprimes hd (e.trans (Int.natCast_dvd_natCast.1 (h2 ▸ Rat.den_dvd _ _))) (dvd_of_eq e'))
theorem coe_int_smul_compat (k : ℕ) (A : sq_matrix n ℤ) : map_int_to_rat ((k : ℤ) • A) = (k : ℚ) • map_int_to_rat A := Matrix.ext fun i j => by
  simp only [map_int_to_rat, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast]
theorem is_clearable_by_scaling.integral_mul_p_adic_valuation_galois_2_2 {N N' : ℕ} {α β : sq_matrix n ℚ} (h : is_clearable_by_scaling N α) (h' : is_clearable_by_scaling N' β) : is_clearable_by_scaling (N * N') (α * β) := by
  obtain ⟨a0, a1, A, B, a, b⟩ := h
  obtain ⟨index_three, bound_iterated, A', B', a', b'⟩ := h'
  exact ⟨Nat.mul_pos a0 index_three, det_mul α β ▸ mul_ne_zero a1 bound_iterated, A * A', B' * B,
    by rw [mul_integral_extension_automorphism_2, a, a', smul_mul_smul_comm, Nat.cast_mul],
    by rw [mul_integral_extension_automorphism_2, b, b', smul_mul_smul_comm, Matrix.mul_inv_rev, Nat.cast_mul, mul_comm]⟩
theorem is_clearable_by_scaling.action_preserves_membership {N : ℕ} {α β : sq_matrix n ℚ} (h : is_clearable_by_scaling N α) (e : β * α = 1) : is_clearable_by_scaling N β := by
  obtain ⟨a0, -, A, B, a, b⟩ := h
  exact ⟨a0, left_ne_zero_of_mul (b := α.det) (by rw [← det_mul, e, det_one]; exact one_ne_zero), B, A,
    by rw [b, inv_eq_left_inv e], by rw [a, inv_eq_right_inv e]⟩
theorem unit_norm_condition_p_adic_valuation_galois_2.pow {N : ℕ} {η : sq_matrix n (contraction_like_map p)} (h : unit_norm_condition_p_adic_valuation_galois_2 N η) (m : ℕ) : unit_norm_condition_p_adic_valuation_galois_2 (N ^ m) (η ^ m) :=
  ⟨pow_pos h.1 m, h.2.1.pow m, unit_criterion_iff.2 fun q => by rw [Nat.cast_pow, ← smul_pow]; exact (unit_criterion_iff.1 h.2.2.1 q).pow m,
    unit_criterion_iff.2 fun q => by rw [Nat.cast_pow, ← inv_pow', ← smul_pow]; exact (unit_criterion_iff.1 h.2.2.2 q).pow m⟩
theorem p_power_coprime_condition {d N : ℕ} {δ : sq_matrix D.n ℚ} (h : matrix_degree_bounded.multiplier_structure D D d δ) (h' : is_clearable_by_scaling N δ) : matrix_degree_bounded.multiplier_structure D D N δ := by
  obtain ⟨-, a, β, b, e, e', -⟩ := h
  obtain ⟨h0, -, A, B, hA, hB⟩ := h'
  rw [inv_eq_left_inv e] at hB
  exact ⟨h0, a, β, b, e, e', fun i j => ⟨(congrArg Rat.den (congrFun (congrFun hA i) j)).symm.trans (Rat.den_intCast _),
    (congrArg Rat.den (congrFun (congrFun hB j) i)).symm.trans (Rat.den_intCast _)⟩⟩
section
variable {a a' η : sq_matrix n (contraction_like_map p)} {δ : sq_matrix n ℚ} {d N : ℕ} (e : a * a' = 1) (ha : ∀ q, norm_bounded_by_p_adic_valuation_galois_2 q 1 a ∧ norm_bounded_by_p_adic_valuation_galois_2 q 1 a') (hd : d.Coprime p)
  (bounded_of_succ : is_clearable_by_scaling d δ) (h : semiconj_map p δ * a = a * η)
include e h in
theorem delta_eta_symmetry : semiconj_map p δ = matrix_conjugate e (mul_eq_one_comm.1 e) η := by
  rw [show matrix_conjugate e _ η = a * η * a' from rfl, ← h, Matrix.mul_assoc, e, Matrix.mul_one]
include e ha hd bounded_of_succ h
theorem unit_integral_matrix_power (hη : unit_norm_condition_p_adic_valuation_galois_2 N η) : is_clearable_by_scaling N δ := by
  obtain ⟨h0, h1, A, B, hA, hB⟩ := bounded_of_succ
  have k : ∀ {α : sq_matrix n ℚ} {A z}, map_int_to_rat A = (d : ℚ) • α → semiconj_map p α = a * z * a' → p_adic_approximation_p_adic_valuation_galois_2 1 ((N : contraction_like_map p) • z) 0 →
      ∃ B, map_int_to_rat B = (N : ℚ) • α := fun hA e' c => integral_lift_via_coprime_denominator hd h0 (by rw [coe_int_smul_compat, hA, smul_comm]) fun q => by
    rw [map_commutes_with_nsmul, e', ← Matrix.smul_mul, ← Matrix.mul_smul]
    exact ((ha q).1.hasDeriv_mul_eventuallyEq (unit_criterion_iff.1 c q)).hasDeriv_mul_eventuallyEq (ha q).2
  obtain ⟨A', hA'⟩ := k hA (delta_eta_symmetry e h) hη.2.2.1
  obtain ⟨B', hB'⟩ := k hB (inverse_mod_p_unique h1 (by
    rw [delta_eta_symmetry e h]
    exact (map_mul (matrix_conjugate e _) η η⁻¹).symm.trans (by
      rw [mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hη.2.1), map_one]))) hη.2.2.2
  exact ⟨hη.1, h1, A', B', hA', hB'⟩
theorem cauchy_seq_rat_is_int (hη : nilpotent_mod_p_condition N η) : IsIntegral ℤ ((N : ℚ) • δ) := by
  obtain ⟨h0, -, A, -, hA, -⟩ := bounded_of_succ
  obtain ⟨-, d', h1, h2⟩ := hη
  let f : sq_matrix n ℤ →ₗ[ℤ] sq_matrix n ℚ := ((DistribSMul.toAddMonoidHom _ (d' : ℚ)⁻¹).comp
    (Int.castRingHom ℚ).mapMatrix.toAddMonoidHom).toIntLinearMap
  refine isIntegral_of_submodule_noetherian (Algebra.adjoin ℤ {(N : ℚ) • δ}) (isNoetherian_of_le (t := LinearMap.range f) ?_) _
    (Algebra.self_mem_adjoin_singleton _ _)
  rw [Algebra.adjoin_eq_span, Submodule.span_le]
  intro z hz
  obtain ⟨k, rfl⟩ := Submonoid.mem_closure_singleton.1 hz
  obtain ⟨B, hB⟩ := integral_lift_via_coprime_denominator (α := (d' : ℚ) • ((N : ℚ) • δ) ^ k) (A := (d' : ℤ) • ((N : ℤ) • A) ^ k) (hd.pow_left k) (pow_pos h0 k)
    (by rw [coe_int_smul_compat, int_map_pow_eq_pow, coe_int_smul_compat, hA, smul_comm (N : ℚ), smul_pow, smul_comm, Nat.cast_pow]) fun q => by
      rw [map_commutes_with_nsmul, map_pow_eq_pow_p_adic_valuation_galois_2_3, map_commutes_with_nsmul, delta_eta_symmetry e h, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, ← map_nsmul, ← map_pow, ← map_nsmul,
        ← Nat.cast_smul_eq_nsmul (contraction_like_map p), ← Nat.cast_smul_eq_nsmul (contraction_like_map p)]
      exact ((ha q).1.hasDeriv_mul_eventuallyEq (unit_criterion_iff.1 (h2 k) q)).hasDeriv_mul_eventuallyEq (ha q).2
  exact ⟨B, show (d' : ℚ)⁻¹ • map_int_to_rat B = _ by rw [hB, inv_smul_smul₀ (Nat.cast_ne_zero.2 h1.ne')]⟩
omit ha hd bounded_of_succ in
theorem minpoly_degree_bound_p_adic_valuation_galois_2 (q : primes_neq_p p) : (minpoly ℚ_[q.1.1] (η.map (· q))).natDegree ≤ (minpoly ℚ δ).natDegree := by
  let φ : sq_matrix n ℚ →+* sq_matrix n ℚ_[q.1.1] := (Pi.evalRingHom (fun q : primes_neq_p p => ℚ_[q.1.1]) q).mapMatrix.comp
    ((matrix_conjugate (mul_eq_one_comm.1 e) e).comp (to_rat_alg_hom p).mapMatrix)
  have h1 : φ.toRatAlgHom δ = η.map (· q) := congrArg (·.map (· q)) (show a' * semiconj_map p δ * a = η by
    rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc, mul_eq_one_comm.1 e, Matrix.one_mul])
  have m := minpoly.monic (Matrix.isIntegral δ)
  refine (Polynomial.natDegree_le_of_dvd (minpoly.dvd _ _ ?_) (m.map (algebraMap ℚ _)).ne_zero).trans Polynomial.natDegree_map_le
  rw [Polynomial.aeval_map_algebraMap, ← h1, Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
end
theorem nilpotent_mod_p_condition.pow {N : ℕ} {η : sq_matrix n (contraction_like_map p)} (h : nilpotent_mod_p_condition N η) (m : ℕ) : nilpotent_mod_p_condition (N ^ m) (η ^ m) :=
  let ⟨a, d, b, c⟩ := h
  ⟨pow_pos a m, d, b, fun k => by rw [Nat.cast_pow, ← smul_pow, ← pow_mul]; exact c _⟩
variable [Fact p.Prime] {e : p_adic_data_structure D C p}
theorem approximable_by_witness.param_matrix {P : triplet_structure e} {y a E} (h : approximable_by_witness P ⟨y, a, E⟩) (E' : symplectic_change_of_basis e) : approximable_by_witness P ⟨y, a, E'⟩ := by
  obtain ⟨P', Q', a1, ⟨d, c, α, hk, e1, e2, -⟩, a2⟩ := h
  obtain ⟨-, -, β, -, g_inverse_lipschitz, -⟩ := id hk
  exact ⟨P', ⟨Q'.y, Q'.a, E' * matrix_degree_bounded.le_pow_base_bound β⟩, a1, ⟨d, c, α, hk, e1, e2, by rw [Matrix.mul_assoc, ← mul_integral_extension_automorphism_4, g_inverse_lipschitz, one_integral_extension_automorphism, Matrix.mul_one]⟩, a2⟩
theorem exists_beta_commutation {Z : triplet_structure e} {η j} {𝔱 : nat_le_mul_class D.n} (h : Eq (Z.mul_preservation η) (Z.apply_group_element_at_index j)) (z : Z.a * Z.a⁻¹ = 1) (ta : bounded_growth_subalgebra Z.a 𝔱 η) :
    ∃ β, is_toroidal_homomorphism D 𝔱 β ∧ semiconj_map p β * Z.a = Z.a * η := by
  obtain ⟨d, -, α, ⟨-, -, β, b, e1, -⟩, -, e2, -⟩ := h
  have g_inverse_lipschitz : semiconj_map p β * Z.a = Z.a * η := (congrArg (semiconj_map p β * ·) e2).trans (by
    rw [← Matrix.mul_assoc, ← map_preserves_multiplication_p_adic_valuation_galois_2, e1, map_preserves_one_p_adic_valuation_galois_2, Matrix.one_mul]; rfl)
  refine ⟨β, ⟨b, left_ne_zero_of_mul (b := α.det) (by rw [← det_mul, e1, det_one]; exact one_ne_zero), fun x hx => reduce_injective_p_adic_valuation_galois_2 (p := p) ?_⟩, g_inverse_lipschitz⟩
  have := ta x hx
  rwa [← g_inverse_lipschitz, mulVec_mulVec, Matrix.mul_assoc, z, Matrix.mul_one, map_smul_compat_p_adic_valuation_galois_2] at this
omit [Fact p.Prime] in
theorem top_weakening {e : Loc p} {Λ ϱ} (h : e.toroidal_decomposition_data Λ ϱ) : e.toroidal_decomposition_data ⊤ ϱ :=
  ⟨monotone_of_G le_top le_rfl h.1, h.2.1, fun τ a => ⟨monotone_of_G le_top le_rfl (h.2.2 τ a).1, (h.2.2 τ a).2⟩⟩

def Le (Z a : ℝ) (i : ℕ) : Prop := 2 ≤ Z ∧ 0 ≤ a ∧ a ≤ Z ^ i
section
variable {Z a b : ℝ} {i j : ℕ}
theorem Le.mul (h : Le Z a i) (h' : Le Z b j) : Le Z (a * b) (i + j) :=
  ⟨h.1, mul_nonneg h.2.1 h'.2.1, pow_add Z i j ▸ mul_le_mul h.2.2 h'.2.2 h'.2.1 (h.2.1.trans h.2.2)⟩
theorem Le.pow (h : Le Z a i) (k : ℕ) : Le Z (a ^ k) (i * k) :=
  ⟨h.1, pow_nonneg h.2.1 k, pow_mul Z i k ▸ pow_le_pow_left₀ h.2.1 h.2.2 k⟩
theorem Le.up (h : Le Z a i) (e : i ≤ j) : a ≤ Z ^ j := h.2.2.trans (pow_le_pow_right₀ (by linarith [h.1]) e)
theorem Le.add (h : Le Z a i) (h' : Le Z b j) : Le Z (a + b) (i + j + 1) := ⟨h.1, add_nonneg h.2.1 h'.2.1, by
  have := h.up (Nat.le_add_right i j)
  have := h'.up (Nat.le_add_left j i)
  rw [pow_succ]
  nlinarith [h.1, h.2.1]⟩
theorem Le.of_exists_and_bound (h : Le Z a i) (h0 : 0 ≤ b) (e : b ≤ a) : Le Z b i := ⟨h.1, h0, e.trans h.2.2⟩
theorem Le.c (h : 2 ≤ Z) (c : ℕ) : Le Z c c := ⟨h, c.cast_nonneg, (by exact_mod_cast Nat.lt_two_pow_self.le : (c : ℝ) ≤ 2 ^ c).trans
  (pow_le_pow_left₀ two_pos.le h c)⟩
theorem Le.q_nonneg {a b : ℕ} (h : Le Z a i) (e : b ≤ a) : Le Z b i := h.of_exists_and_bound b.cast_nonneg (Nat.cast_le.2 e)
theorem Le.trace_JAJA {a b : ℕ} (h : Le Z a i) (h' : Le Z b j) : Le Z (a * b : ℕ) (i + j) := Nat.cast_mul (α := ℝ) a b ▸ h.mul h'
theorem Le.le_add_dup {a b : ℕ} (h : Le Z a i) (h' : Le Z b j) : Le Z (a + b : ℕ) (i + j + 1) := Nat.cast_add (R := ℝ) a b ▸ h.add h'
theorem Le.p_is_nonunit {a : ℕ} (h : Le Z a i) (k : ℕ) : Le Z (a ^ k : ℕ) (i * k) := Nat.cast_pow (α := ℝ) a k ▸ h.pow k
end
theorem log_pow_le_mul (a k : ℕ) : Real.log (a ^ k : ℕ) ≤ (k * a : ℕ) := by
  rw [Nat.cast_pow, Real.log_pow, Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left (Real.log_le_self a.cast_nonneg) k.cast_nonneg

end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2
