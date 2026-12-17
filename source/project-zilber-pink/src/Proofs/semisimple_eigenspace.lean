import Proofs.integral_matrix_powers
import Proofs.special_submodule_idempotent
import Proofs.lie_bracket_weight_vectors
import Proofs.adjoint_iterate_filtration

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.E.p_adic_complete_regular
open Matrix Filter Topology IsUltrametricDist almost_complex_lattice_automorphic.L
open frobenius_lift_framework (map_int_to_rat is_clearable_by_scaling Eqv)
open scoped Nat
variable {n : ℕ} {L : structure_alt_jac n} {l : ℕ}

open LieAlgebra LieSubalgebra in
theorem exists_semi_regular_element {K 𝔤 : Type} [Field K] [CharZero K] [LieRing 𝔤] [LieAlgebra K 𝔤] [FiniteDimensional K 𝔤] [IsKilling K 𝔤] (h : 𝔤) :
    ∃ a : 𝔤, (∀ b : 𝔤, ⁅a, ⁅a, b⁆⁆ = 0 → ⁅a, b⁆ = 0) ∧ ∀ b : 𝔤, ⁅a, b⁆ = 0 → (∃ k : ℕ, (LieAlgebra.ad K 𝔤 h ^ k) b = 0) ∧
      ∀ b' : 𝔤, ⁅a, b'⁆ = 0 → ⁅b, b'⁆ = 0 := by
  obtain ⟨_, ⟨x, le, rfl⟩, basis_product⟩ := (wellFounded_lt (α := Submodule K 𝔤)).has_min
    {V | ∃ x, engel K x ≤ engel K h ∧ V = (engel K x).toSubmodule} ⟨_, h, le_rfl, rfl⟩
  haveI : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  haveI : IsCartanSubalgebra (engel K x) := ⟨isNilpotent_of_forall_le_engel _ fun y hy =>
    engel_isBot_of_isMin (Cardinal.natCast_lt_aleph0.le.trans (Cardinal.aleph0_le_mk K)) (engel K x)
      ⟨engel K x, x, self_mem_engel _ _, rfl⟩ le_rfl (by
        rintro ⟨_, z, norm_nonneg_z, rfl⟩ hz
        have hz' : engel K z ≤ engel K x := hz
        have : (engel K z).toSubmodule = (engel K x).toSubmodule :=
          eq_of_le_of_not_lt hz' (basis_product _ ⟨z, hz'.trans le, rfl⟩)
        exact (LieSubalgebra.toSubmodule_injective this).ge) ⟨engel K y, y, hy, rfl⟩, normalizer_engel _ _⟩
  have k : ∀ b : 𝔤, ⁅x, b⁆ = 0 → b ∈ engel K x := fun b e => (mem_engel_iff _ _ _).2 ⟨1, by simpa using e⟩
  exact ⟨x, fun b e => congrArg Subtype.val (trivial_lie_zero (engel K x) (engel K x) ⟨x, self_mem_engel _ _⟩
    ⟨b, (mem_engel_iff _ _ _).2 ⟨2, by simpa [pow_two] using e⟩⟩), fun b e =>
    ⟨(mem_engel_iff _ _ _).1 (le (k b e)), fun b' e' =>
      congrArg Subtype.val (trivial_lie_zero (engel K x) (engel K x) ⟨b, k b e⟩ ⟨b', k b' e'⟩)⟩⟩

section
variable {K : Type} [Field K] [CharZero K]
theorem at_4 {J : vec_2 n ℝ} (left_kernel_of_one_minus_eps : J ∈ special_mu_set L) (h : vec_2 n K) : ∃ a : vec_2 n K, (∀ b, ad L K a *ᵥ ad L K a *ᵥ b = 0 → ad L K a *ᵥ b = 0) ∧
    ∀ b, ad L K a *ᵥ b = 0 → (∃ k : ℕ, ad L K h ^ k *ᵥ b = 0) ∧ ∀ b', ad L K a *ᵥ b' = 0 → ad L K b *ᵥ b' = 0 := by
  letI := LT.left_right_mul L K; letI := LT.la L K; haveI := LT.membership_implies_lie_property L K left_kernel_of_one_minus_eps
  obtain ⟨a, s, k⟩ := exists_semi_regular_element (K := K) h
  have e : ∀ x, LieAlgebra.ad K (vec_2 n K) x = toLin' (ad L K x) := fun x => LinearMap.ext fun y => rfl
  refine ⟨a, s, fun b hb => ⟨(k b hb).1.imp fun j hj => ?_, (k b hb).2⟩⟩
  rwa [e, ← toLin'_pow, toLin'_apply] at hj

variable {A : sq_matrix n K}
abbrev p_adic_condition (A : sq_matrix n K) (k : ℤ) : Submodule K (vec_2 n K) := Module.End.eigenspace (mulVecLin A) k
theorem analytic_extension_composition (A : sq_matrix n K) (ψ : ℤ → K) : ∃ s : sq_matrix n K, ∀ k, ∀ w ∈ p_adic_condition A k, s *ᵥ w = ψ k • w := by
  classical
  have f := (Module.End.finite_hasEigenvalue (mulVecLin A)).preimage (Int.cast_injective (α := K)).injOn
  refine ⟨LinearMap.toMatrix' (Polynomial.aeval (R := K) (mulVecLin A : Module.End K (vec_2 n K))
    (Lagrange.interpolate f.toFinset (Int.cast : ℤ → K) ψ)), fun k w m => ?_⟩
  by_cases z : w = 0
  · rw [z, mulVec_zero, smul_zero]
  · have v : Module.End.HasEigenvector (mulVecLin A) (k : K) w := ⟨m, z⟩
    rw [LinearMap.toMatrix'_mulVec, Module.End.aeval_apply_of_hasEigenvector v, Lagrange.eval_interpolate_at_node ψ
      Int.cast_injective.injOn (f.mem_toFinset.2 (Module.End.hasEigenvalue_of_hasEigenvector v))]
omit [CharZero K] in
theorem matrix_equal_on_full_eigenspace_decomposition (h : ⨆ k, p_adic_condition A k = ⊤) {B C : sq_matrix n K} (e : ∀ k, ∀ w ∈ p_adic_condition A k, B *ᵥ w = C *ᵥ w) : B = C :=
  mulVec_injective (funext fun w => (h.ge.trans (iSup_le (a := LinearMap.eqLocus B.mulVecLin C.mulVecLin) e)) (x := w) trivial)
omit [CharZero K] in
theorem mem_wt_iff_eigenvalue {k : ℤ} {w : vec_2 n K} : w ∈ p_adic_condition A k ↔ A *ᵥ w = (k : K) • w := Module.End.mem_eigenspace_iff

theorem exists_diagonalizing_element_for_lie_element {h : vec_2 n K} (t : ⨆ k, p_adic_condition (ad L K h) k = ⊤) {u : K} (u0 : u ≠ 0) : ∃ s : sq_matrix n K, parabolic_automorphism_structure L s ∧
    ∀ k, ∀ w ∈ p_adic_condition (ad L K h) k, s *ᵥ w = u ^ k • w := by
  obtain ⟨s, hs⟩ := analytic_extension_composition (ad L K h) (u ^ ·)
  refine ⟨s, fun x => matrix_equal_on_full_eigenspace_decomposition t fun j z lifting_with_ring_hom => ?_, hs⟩
  rw [← mulVec_mulVec, ← mulVec_mulVec, ad_antisymmetric_simultaneous_diagonalization_lie x, ad_antisymmetric_simultaneous_diagonalization_lie (s *ᵥ x), mulVec_neg, mulVec_mulVec, mulVec_mulVec]
  congr 2
  refine matrix_equal_on_full_eigenspace_decomposition t fun i x max_bound_bounded_arithmetic_instances_3_2 => ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, hs _ _ lifting_with_ring_hom, hs _ _ max_bound_bounded_arithmetic_instances_3_2, hs (j + i), ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec, mulVec_smul, smul_smul,
    zpow_add₀ u0]
  rw [mem_wt_iff_eigenvalue, twisted_discriminant, mem_wt_iff_eigenvalue.1 lifting_with_ring_hom, mem_wt_iff_eigenvalue.1 max_bound_bounded_arithmetic_instances_3_2, ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec, mulVec_smul, Int.cast_add, add_smul]

theorem kernel_chain_stabilizes_at_zero (t : ⨆ k, p_adic_condition A k = ⊤) (k : ℕ) {b : vec_2 n K} (e : A ^ k *ᵥ b = 0) : b ∈ p_adic_condition A 0 := by
  obtain ⟨r, hr⟩ := analytic_extension_composition A fun k => (k : K)⁻¹
  have e1 : r * A * A = A := matrix_equal_on_full_eigenspace_decomposition t fun k w m => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, mem_wt_iff_eigenvalue.1 m, mulVec_smul, mem_wt_iff_eigenvalue.1 m, mulVec_smul, mulVec_smul, hr k w m, smul_smul,
      smul_smul, mul_self_mul_inv]
  have e2 : ∀ k : ℕ, r ^ k * A ^ k * A = A := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ' r, pow_succ A, mul_assoc r, ← mul_assoc (r ^ k), ih, e1]
  rw [mem_wt_iff_eigenvalue, Int.cast_zero, zero_smul, ← e2 k, mul_assoc, ← pow_succ, pow_succ', ← mulVec_mulVec, ← mulVec_mulVec, e,
    mulVec_zero, mulVec_zero]
end

theorem evaluation_nonzero_etale_subring_valuation (p_adic_prime_nonzero : 0 < l) {j : ℕ} {α : sq_matrix n ℚ} {A : sq_matrix n ℤ} (e : map_int_to_rat A = (l : ℚ) ^ j • α) : monotone_predicate_le (representable_by_polynomial l) α := fun a b =>
  ⟨j, A a b, (congrFun (congrFun e a) b).symm⟩

theorem isunit_equiv_mod_p (p_adic_prime_nonzero : 0 < l) {D : data_bundle_almost_complex_lattice_automorphic} {M : ℕ} {α : sq_matrix D.n ℚ} : α ∈ submodule_extension_structure D l M ↔ D.Hom D α ∧
    ∃ α' B, α * α' = 1 ∧ monotone_predicate_le (representable_by_polynomial l) α ∧ monotone_predicate_le (representable_by_polynomial l) α' ∧ monotone_predicate_le (representable_by_polynomial l) B ∧ α = 1 + (M : ℚ) • B := by
  refine and_congr_right fun _ => ⟨fun ⟨⟨j, _, d, A, B, a, b⟩, i, C, c⟩ => ?_, fun ⟨α', B, i, a, a', b, e⟩ => ⟨unit_integral_matrix_power p_adic_prime_nonzero i a a', ?_⟩⟩
  · have q : (l : ℚ) ^ i ≠ 0 := by positivity
    rw [Nat.cast_pow] at a b
    exact ⟨_, ((l : ℚ) ^ i)⁻¹ • map_int_to_rat C, mul_nonsing_inv α d.isUnit, evaluation_nonzero_etale_subring_valuation p_adic_prime_nonzero a, evaluation_nonzero_etale_subring_valuation p_adic_prime_nonzero b, evaluation_nonzero_etale_subring_valuation p_adic_prime_nonzero (smul_inv_smul₀ q _).symm,
      by rw [smul_comm, ← c, inv_smul_smul₀ q, add_sub_cancel]⟩
  · obtain ⟨j, C, c⟩ := (integral_matrix_scalar_power_eventually b).exists
    exact ⟨j, C, by rw [e, add_sub_cancel_left, smul_comm, ← Nat.cast_pow, ← c]; rfl⟩

theorem integral_matrix_maps_to_congruence_group (p_adic_prime_nonzero : 0 < l) {D : data_bundle_almost_complex_lattice_automorphic} {M : ℕ} {γ : gl_int D.n} (h : γ ∈ D.tag_of M) : map_int_to_rat γ.1 ∈ submodule_extension_structure D l M := by
  obtain ⟨a, c⟩ := ((field_property_instance D M).1 γ).1 h
  choose B hB using c
  refine (isunit_equiv_mod_p p_adic_prime_nonzero).2 ⟨((field_property_instance D M).2 γ a).2.2, _, integer_cast_bound_at_level ℚ (of B), (gl_int_to_matrix_R_inv γ).1, monotone_predicate_le.int _, monotone_predicate_le.int _, monotone_predicate_le.int _, ?_⟩
  have := congrArg (integer_cast_bound_at_level ℚ) (show γ.1 - 1 = (M : ℤ) • (of B : sq_matrix D.n ℤ) from Matrix.ext hB)
  rw [map_sub, map_one, int_matrix_to_R_smul, Int.cast_natCast] at this
  exact eq_add_of_sub_eq' this

theorem set_antitone_in_M {D : data_bundle_almost_complex_lattice_automorphic} {M M' : ℕ} (h : M ∣ M') : D.tag_of M' ≤ D.tag_of M :=
  Subgroup.closure_mono fun _ a => ⟨a.1, fun i j => (Int.natCast_dvd_natCast.2 h).trans (a.2 i j)⟩

theorem ad_in_span_of_level_set_differences (extract_witness_from_existential_bounded_field_degree_framework : galois_descent_framework.special_submodule_idempotent.orbit_boundedness) {D : data_bundle_almost_complex_lattice_automorphic} (h : is_constructible_curve D) {M : ℕ} (M0 : 0 < M) (block_matrix_type : 3 ∣ M) (x : vec_2 D.n ℚ) :
    ad D.L ℚ x ∈ Submodule.span ℚ {A | ∃ γ ∈ D.tag_of M, A = map_int_to_rat γ.1 - 1} := by
  obtain ⟨U, -, s, sp⟩ := extract_witness_from_existential_bounded_field_degree_framework D M M0 block_matrix_type
  obtain ⟨o, one_le_I_one, one_le_two_pow_nat⟩ := exists_orthogonal_complement_involution (K := ℚ) D.mem
  refine Submodule.span_mono (by rintro _ ⟨γ, m, rfl⟩; exact ⟨γ, m, rfl⟩) (sp x ?_)
  rw [← one_le_two_pow_nat U, one_le_I_one]
  intro a admissible_from_relation
  rw [h a (galois_descent_framework.special_submodule_idempotent.centralizer_element_in_central_subalgebra fun y hy => ?_), zero_dotProduct]
  have m : y - D.y₀ ∈ real_span_lie U := (s.ge hy).2
  rw [dot_product_symmetry]
  generalize y - D.y₀ = z at m
  induction m using Submodule.span_induction with
  | mem z m =>
    obtain ⟨z, m, rfl⟩ := m
    simpa [int_to_rat_coe, transpose_relation, mulVec, dotProduct] using congrArg (Rat.cast : ℚ → ℝ) ((one_le_I_one U a).1 admissible_from_relation z m)
  | zero => exact zero_dotProduct _
  | add _ _ _ _ a b => rw [add_dotProduct, a, b, add_zero]
  | smul _ _ _ a => rw [smul_dotProduct, a, smul_zero]

variable [Fact l.Prime]
variable (l) in
def pair_well_formed (D : data_bundle_almost_complex_lattice_automorphic) (M : ℕ) : Submonoid (sq_matrix D.n ℚ_[l]) where
  carrier := {g | ∃ α ∈ submodule_extension_structure D l M, g = le_pow_base_bound ℚ_[l] α}
  one_mem' := ⟨_, integral_matrix_maps_to_congruence_group (Fact.out : l.Prime).pos (one_mem _), ((mod_three_cancellation_stabilizer.int_matrix_map_naturality 1).trans gl_int_to_matrix_R_one).symm⟩
  mul_mem' := by
    rintro _ _ ⟨α, m, rfl⟩ ⟨β, m', rfl⟩
    have p_adic_prime_nonzero := (Fact.out : l.Prime).pos
    obtain ⟨a0, α', A, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A⟩ := (isunit_equiv_mod_p p_adic_prime_nonzero).1 m
    obtain ⟨index_three, β', B, bound_iterated, k_leq_R_bound, card_le_two_pow_T, block_matrix_assembly, le_two_pow_T⟩ := (isunit_equiv_mod_p p_adic_prime_nonzero).1 m'
    refine ⟨α * β, (isunit_equiv_mod_p p_adic_prime_nonzero).2 ⟨⟨parabolic_automorphism_structure.mul a0.1 index_three.1, fun y hy => ?_⟩, β' * α', A + α * B, ?_, a2.mul k_leq_R_bound, card_le_two_pow_T.mul a3,
      fun i j => add_mem (a_le_t_minus_invR_times_J_with_Q i j) (a2.mul block_matrix_assembly i j), ?_⟩, (map_mul _ _ _).symm⟩
    · show le_pow_base_bound ℝ (α * β) *ᵥ y ∈ _
      rw [map_mul, ← mulVec_mulVec]
      exact a0.2 _ (index_three.2 y hy)
    · rw [mul_assoc, ← mul_assoc β, bound_iterated, one_mul, a1]
    · rw [smul_add, ← add_assoc, ← ackermann_bound_by_A, le_two_pow_T, mul_add, mul_one, mul_smul_comm]

theorem conjugate_power_identity_adic_approximation_submonoids {R : Type} [Monoid R] {v v' : R} (i : v * v' = 1) (i' : v' * v = 1) (s : R) (j : ℕ) :
    (v * s * v') ^ j = v * s ^ j * v' := by
  induction j with
  | zero => rw [pow_zero, pow_zero, mul_one, i]
  | succ j ih => rw [pow_succ, pow_succ, ih, mul_assoc _ v', ← mul_assoc v', ← mul_assoc v', i', one_mul]; simp only [mul_assoc]

theorem exp_conjugation_nilpotent {A v v' : sq_matrix n ℚ_[l]} (h : IsNilpotent A) (i : v * v' = 1) :
    NormedSpace.exp (v * A * v') = v * IsNilpotent.exp A * v' := by
  obtain ⟨N, e⟩ := h
  have i' := mul_eq_one_comm.1 i
  have e1 : NormedSpace.exp (v * A * v') = ∑' m : ℕ, ((m ! : ℚ_[l]))⁻¹ • (v * A * v') ^ m :=
    congrFun (NormedSpace.exp_eq_tsum (𝕂 := ℚ_[l])) _
  rw [e1, tsum_eq_sum (s := Finset.range N) fun m hm => by
    rw [conjugate_power_identity_adic_approximation_submonoids i i', pow_eq_zero_of_le (by simpa using hm) e, mul_zero, zero_mul, smul_zero], IsNilpotent.exp_eq_sum e,
    Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [conjugate_power_identity_adic_approximation_submonoids i i', ← Rat.cast_smul_eq_qsmul ℚ_[l], mul_smul_comm, smul_mul_assoc, Rat.cast_inv, Rat.cast_natCast]

omit [Fact l.Prime] in
theorem map_preserves_matrix (extract_witness_from_existential_bounded_field_degree_framework : galois_descent_framework.special_submodule_idempotent.orbit_boundedness) (gamma_existence_2 : matrix_quadratic_form_bounds.self_referential_property) (choice_q_H_pi_bound : matrix_quadratic_form_bounds.symplectic_action_axiom) : nilpotent_exp_approximation := by
  have tau := main_approximation_holds gamma_existence_2 choice_q_H_pi_bound
  intro D l _ M Z implies_E M0 c nil
  have p0 := (Fact.out : l.Prime).pos
  obtain ⟨C, hC, C0⟩ : ∃ C : Submonoid (sq_matrix D.n ℚ_[l]), (∀ g, g ∈ C ↔ ∀ ε > 0, ∃ α ∈ submodule_extension_structure D l M, approx_pair_polynomial_approximation_bounds_2 ε (theta_linear_map α) g) ∧
      ∀ α ∈ submodule_extension_structure D l M, theta_linear_map α ∈ C :=
    ⟨(pair_well_formed l D M).topologicalClosure, fun g => Metric.mem_closure_iff.trans (forall₂_congr fun ε e =>
      ⟨fun ⟨_, ⟨α, m, e1⟩, d⟩ => ⟨α, m, (matrix_norm_lt_iff_entries_lt e).1 (by rwa [dist_comm, dist_eq_norm, e1] at d)⟩,
        fun ⟨α, m, d⟩ => ⟨_, ⟨α, m, rfl⟩, by rw [dist_comm, dist_eq_norm]; exact (matrix_norm_lt_iff_entries_lt e).2 d⟩⟩),
      fun α m => subset_closure ⟨α, m, rfl⟩⟩
  rw [← hC]
  by_cases z : Z = 0
  · rw [z, ad_zero_simultaneous_diagonalization_lie, IsNilpotent.exp_zero]; exact C.one_mem
  obtain ⟨ε, e, e1, main_assembly_step⟩ : ∃ ε > 0, ε ≤ 1 ∧ ∀ g, parabolic_automorphism_structure D.L g → ‖g - 1‖ < ε → g ∈ C := by
    obtain ⟨ε, e, H⟩ := mod_three_cancellation_stabilizer.cocycle_ray_open D l (D.tag_of (3 * M)) (set_antitone_in_M (dvd_mul_right 3 M))
      (ad_in_span_of_level_set_differences extract_witness_from_existential_bounded_field_degree_framework implies_E (by positivity) (dvd_mul_right 3 M))
    refine ⟨min ε 1, lt_min e one_pos, min_le_right _ _, fun g a d => (hC g).2 fun ε' e' => ?_⟩
    obtain ⟨g', i, -⟩ := unit_near_one_has_bounded_inverse (d.trans_le (min_le_right _ _))
    obtain ⟨γ, m, d'⟩ := H g ⟨IsUnit.of_mul_eq_one _ i, a⟩ ((matrix_norm_lt_iff_entries_lt e).1 (d.trans_le (min_le_left _ _))) ε' e'
    exact ⟨_, integral_matrix_maps_to_congruence_group p0 (set_antitone_in_M (dvd_mul_left M 3) m), d'⟩
  have h_morphism_2 : ∀ g, Lie.is_good_transform D.L g → approx_pair_polynomial_approximation_bounds_2 ε g 1 → g ∈ C ∧ ∃ g' ∈ C, g * g' = 1 := fun g a d => by
    replace d := (matrix_norm_lt_iff_entries_lt e).2 d
    obtain ⟨g', i, -, n'⟩ := unit_near_one_has_bounded_inverse (d.trans_le e1)
    refine ⟨main_assembly_step g a.2 d, g', main_assembly_step g' (parabolic_automorphism_structure.action_preserves_membership a.2 i) ?_, i⟩
    rw [norm_sub_rev, show 1 - g' = (g - 1) * g' by rw [sub_mul, i, one_mul]]
    exact (fiber_norm_scaling n' _).trans_lt d
  obtain ⟨h, t, one_point_weighted_sum_probabilistic_independence_bounds, -⟩ := lie_structure_instance D.n D.L ℚ_[l] ⟨_, D.mem⟩ (Submodule.span ℚ_[l] {Z}) (fun x a y b => by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 a
      obtain ⟨c', rfl⟩ := Submodule.mem_span_singleton.1 b
      rw [Lie.commutator_x, ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec, mulVec_smul, ad_self_zero, smul_zero, smul_zero]
      exact zero_mem _) (by simpa using z) fun x a => by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 a
    rw [ad_smul_linear_bilinear_symplectic_bounds]
    exact nil.smul c
  obtain ⟨a, sp, ha⟩ := at_4 (K := ℚ_[l]) D.mem h
  obtain ⟨s, as, hs⟩ := exists_diagonalizing_element_for_lie_element t (p_adic_prime_nonzero (l := l))
  obtain ⟨s', mem_A_j_sub_mem_A_j, hs'⟩ := exists_diagonalizing_element_for_lie_element t (inv_ne_zero (p_adic_prime_nonzero (l := l)))
  have i : s * s' = 1 := matrix_equal_on_full_eigenspace_decomposition t fun k w m => by
    rw [← mulVec_mulVec, hs' k w m, mulVec_smul, hs k w m, smul_smul, ← _root_.mul_zpow, inv_mul_cancel₀ p_adic_prime_nonzero, _root_.one_zpow, one_smul,
      one_mulVec]
  have i' := mul_eq_one_comm.1 i
  have nat_poly_bound_growth_bound_predicates : ∀ (s s' : sq_matrix D.n ℚ_[l]) (u : ℚ_[l]), s * s' = 1 → parabolic_automorphism_structure D.L s → (∀ k, ∀ w ∈ p_adic_condition (ad D.L ℚ_[l] h) k, s *ᵥ w = u ^ k • w) →
      ∃ j, 0 < j ∧ s ^ j ∈ C := fun s s' u i as hs => by
    obtain ⟨τ, m, j, v, w, ring_int_embedding, -, volume_bound_measure, alpha_mul_w_zero, dvd_map, downward_map, e1, -⟩ := tau D l M s a M0 c ⟨IsUnit.of_mul_eq_one _ i, as⟩ sp (fun b hb =>
      ⟨by obtain ⟨k, hk⟩ := (ha b hb).1; rw [hs 0 b (kernel_chain_stabilizes_at_zero t k hk), zpow_zero, one_smul], (ha b hb).2⟩) ε e
    obtain ⟨mv, v', h_exists_32, inv_apply_2⟩ := h_morphism_2 v volume_bound_measure dvd_map
    obtain ⟨-, w', h_remainder_12, semiconj_submodule⟩ := h_morphism_2 w alpha_mul_w_zero downward_map
    refine ⟨j, ring_int_embedding, ?_⟩
    have := C.mul_mem h_exists_32 (C.mul_mem (C.mul_mem (C0 τ m) mv) h_remainder_12)
    rwa [e1, mul_assoc _ w, semiconj_submodule, mul_one, ← mul_assoc, mul_eq_one_comm.1 inv_apply_2, one_mul] at this
  obtain ⟨j, ring_int_embedding, three_p_pow_j_pos⟩ := nat_poly_bound_growth_bound_predicates s s' _ i as hs
  obtain ⟨j', wronskian_ne_zero, power_result⟩ := nat_poly_bound_growth_bound_predicates s' s _ i' mem_A_j_sub_mem_A_j hs'
  let V : Submodule ℚ_[l] (vec_2 D.n ℚ_[l]) :=
    { carrier := {z | Tendsto (fun k : ℕ => s ^ k *ᵥ z) atTop (𝓝 0)}
      add_mem' := fun a b => by simpa only [mulVec_add, add_zero, Set.mem_setOf_eq] using Tendsto.add a b
      zero_mem' := by simpa only [mulVec_zero, Set.mem_setOf_eq] using tendsto_const_nhds
      smul_mem' := fun c _ a => by simpa only [mulVec_smul, smul_zero, Set.mem_setOf_eq] using Tendsto.const_smul a c }
  have poly_size_bound : Z ∈ V := (one_point_weighted_sum_probabilistic_independence_bounds.trans (iSup₂_le fun k kappa_injective w m => by
    have e2 : ∀ i : ℕ, ((l : ℚ_[l]) ^ k) ^ i • w = s ^ i *ᵥ w := fun i => by
      induction i with
      | zero => simp
      | succ i ih => rw [pow_succ s, ← mulVec_mulVec, hs k w m, mulVec_smul, ← ih, smul_smul, pow_succ']
    have := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := (l : ℚ_[l]) ^ k) (by
      rw [norm_zpow]; exact zpow_lt_one₀ height_zero_real height_one_real kappa_injective)).smul_const w
    rw [zero_smul] at this
    exact this.congr e2)) (Submodule.mem_span_singleton_self Z)
  have matrix_right_inverse := Metric.tendsto_nhds.1 (exp_continuous_and_strict_fderiv (ad_linear_map_simultaneous_diagonalization_lie D.L ℚ_[l]) 0 0).1 ε e
  have matrix_left_inverse := Metric.tendsto_nhds.1 ((ad_linear_map_simultaneous_diagonalization_lie D.L ℚ_[l]).toContinuousLinearMap.continuous.tendsto 0) _ (pow_pos (height_zero_real (l := l)) 2)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (Tendsto.eventually poly_size_bound (matrix_right_inverse.and matrix_left_inverse))
  obtain ⟨d1, d2⟩ := hN (j * j' * N) (Nat.le_mul_of_pos_left N (mul_pos ring_int_embedding wronskian_ne_zero))
  simp only [map_zero, NormedSpace.exp_zero, dist_eq_norm, sub_zero] at d1 d2
  have m1 := main_assembly_step _ (exp_ad_mem_set (y := s ^ (j * j' * N) *ᵥ Z) d2.le) d1
  have integrable_fderiv_smul := pow_mul_pow_eq_one (j * j' * N) i
  rw [(is_eigenvector_pow as _).ad_linear_expansion integrable_fderiv_smul, exp_conjugation_nilpotent nil integrable_fderiv_smul] at m1
  have double_poly_map := C.pow_mem three_p_pow_j_pos (j' * N)
  have ad_J_is_idempotent_cubed := C.pow_mem power_result (j * N)
  rw [← pow_mul, ← mul_assoc] at double_poly_map ad_J_is_idempotent_cubed
  rw [mul_comm j'] at ad_J_is_idempotent_cubed
  have := C.mul_mem ad_J_is_idempotent_cubed (C.mul_mem m1 double_poly_map)
  rwa [mul_assoc _ (s' ^ _), mul_eq_one_comm.1 integrable_fderiv_smul, mul_one, ← mul_assoc, mul_eq_one_comm.1 integrable_fderiv_smul, one_mul] at this

end almost_complex_lattice_automorphic.E.p_adic_complete_regular
