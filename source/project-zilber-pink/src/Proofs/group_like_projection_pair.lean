import Proofs.p_adic_exp_approximation
import Proofs.semisimple_eigenspace
import Proofs.zero_locus_orbit_invariance
import Proofs.lie_sl2_triple_existence

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.valuation_integrality_spectral.A
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.E.p_adic_complete_regular Module
open lie_adjugation_intertwining (is_symplectic_form)
open frobenius_lift_framework (map_int_to_rat)
variable {n : ℕ} {L : structure_alt_jac n} {K : Type} [Field K] [CharZero K] {π π' g g' : sq_matrix n K}

variable (L π π') in
structure projection_pair_data : Prop where
  id : π * π = π
  property_B_monotone_in_R : πᵀ * transpose_relation L K = transpose_relation L K * π
  sub : ∀ x, ad L K (π *ᵥ x) * π = π * ad L K (π *ᵥ x)
  exists_commute : ∀ x, ad L K (π *ᵥ x) * π' = 0
  ad_projection : ∀ c, ad L K c * π = 0 → π' *ᵥ c = c
  o : π * π' = 0
variable (π π') in
def topologically_generates : NonUnitalSubalgebra K (sq_matrix n K) where
  carrier := {X | X * π = π * X ∧ X * π' = 0}
  add_mem' a b := ⟨by rw [add_mul, mul_add, a.1, b.1], by rw [add_mul, a.2, b.2, add_zero]⟩
  zero_mem' := ⟨by simp, by simp⟩
  mul_mem' a b := ⟨by rw [mul_assoc, b.1, ← mul_assoc, a.1, mul_assoc], by rw [mul_assoc, b.2, mul_zero]⟩
  smul_mem' c _ a := ⟨by rw [smul_mul_assoc, mul_smul_comm, a.1], by rw [smul_mul_assoc, a.2, smul_zero]⟩
variable (L π π') in
def theta_series_lie_algebra (g : sq_matrix n K) : Prop := parabolic_automorphism_structure L g ∧ g * π = π * g ∧ g * π' = π'
section
omit [CharZero K]
theorem vanishing_by_trace_condition (u : (transpose_relation L K).det ≠ 0) {y : vec_2 n K} (h : ∀ x, x ⬝ᵥ transpose_relation L K *ᵥ y = 0) : y = 0 :=
  eq_zero_of_mulVec_eq_zero u (funext fun i => by simpa using h (Pi.single i 1))
theorem group_like_iff_shift_in_subalgebra : theta_series_lie_algebra L π π' g ↔ parabolic_automorphism_structure L g ∧ g - 1 ∈ topologically_generates π π' := and_congr_right fun _ => by
  show _ ↔ _ ∧ _
  rw [sub_mul, mul_sub, sub_mul, one_mul, mul_one, one_mul, sub_left_inj, sub_eq_zero]
theorem theta_series_lie_algebra.mul (a : theta_series_lie_algebra L π π' g) (b : theta_series_lie_algebra L π π' g') : theta_series_lie_algebra L π π' (g * g') :=
  ⟨a.1.mul b.1, by rw [mul_assoc, b.2.1, ← mul_assoc, a.2.1, mul_assoc], by rw [mul_assoc, b.2.2, a.2.2]⟩
theorem theta_series_lie_algebra.one_2 : theta_series_lie_algebra L π π' 1 := ⟨fun x => by simp, by simp, one_mul _⟩
theorem theta_series_lie_algebra.pow (a : theta_series_lie_algebra L π π' g) (k : ℕ) : theta_series_lie_algebra L π π' (g ^ k) := by
  induction k with
  | zero => rw [pow_zero]; exact theta_series_lie_algebra.one_2
  | succ k ih => rw [pow_succ]; exact ih.mul a
theorem theta_series_lie_algebra.action_preserves_membership (a : theta_series_lie_algebra L π π' g) (i : g * g' = 1) : theta_series_lie_algebra L π π' g' := by
  have i' := mul_eq_one_comm.1 i
  refine ⟨a.1.action_preserves_membership i, ?_, ?_⟩
  · rw [← mul_one (g' * π), ← i, ← mul_assoc, mul_assoc g', ← a.2.1, ← mul_assoc, i', one_mul]
  · conv_lhs => rw [← a.2.2, ← mul_assoc, i', one_mul]
theorem theta_series_lie_algebra.span_implies (a : theta_series_lie_algebra L π π' g) {c : vec_2 n K} (h : π' *ᵥ c = c) : g *ᵥ c = c := by rw [← h, mulVec_mulVec, a.2.2]
variable (r : projection_pair_data L π π')
include r
theorem projection_pair_data.pp (x : vec_2 n K) : π *ᵥ π *ᵥ x = π *ᵥ x := by rw [mulVec_mulVec, r.id]
theorem projection_pair_data.low_map_injective {x : vec_2 n K} (h : π *ᵥ x = x) : ad L K x ∈ topologically_generates π π' := h ▸ ⟨r.sub x, r.exists_commute x⟩
theorem projection_pair_data.commutator_x {x y : vec_2 n K} (h : ad L K y * π = π * ad L K y) (m : π *ᵥ x = x) : π *ᵥ ad L K y *ᵥ x = ad L K y *ᵥ x := by
  rw [mulVec_mulVec, ← h, ← mulVec_mulVec, m]
theorem projection_pair_data.multiplicative_action_instance {y : vec_2 n K} (h : ad L K y * π = π * ad L K y) : ad L K (y - π *ᵥ y) * π = 0 := ext_iff_mulVec.2 fun x => by
  rw [← mulVec_mulVec, ad_subtractive_simultaneous_diagonalization_lie, sub_mulVec, ad_antisymmetric_simultaneous_diagonalization_lie (π *ᵥ y), mulVec_mulVec y, r.sub, ← mulVec_mulVec, ad_antisymmetric_simultaneous_diagonalization_lie (π *ᵥ x), mulVec_neg,
    neg_neg, r.commutator_x h (r.pp x), sub_self, zero_mulVec]
theorem projection_pair_data.act' {x y : vec_2 n K} (h : ad L K y * π = π * ad L K y) (m : π *ᵥ x = x) : ad L K (π *ᵥ y) *ᵥ x = ad L K y *ᵥ x := by
  have := congrArg (· *ᵥ x) (r.multiplicative_action_instance h)
  simp only [← mulVec_mulVec, m, ad_subtractive_simultaneous_diagonalization_lie, sub_mulVec, zero_mulVec] at this
  exact (sub_eq_zero.1 this).symm
theorem projection_pair_data.fixed_subfield_def (x y : vec_2 n K) : (π *ᵥ x) ⬝ᵥ transpose_relation L K *ᵥ y = x ⬝ᵥ transpose_relation L K *ᵥ π *ᵥ y := by
  rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, r.property_B_monotone_in_R]
theorem projection_pair_data.lift_zero_mem {x : vec_2 n K} : x ∈ LinearMap.range π.mulVecLin ↔ π *ᵥ x = x := ⟨fun ⟨y, e⟩ => e ▸ r.pp y, fun h => ⟨x, h⟩⟩
theorem projection_pair_data.p_adic_span_submodule : Lie.Sub L (LinearMap.range π.mulVecLin) := fun _ a _ b => r.lift_zero_mem.2 (r.commutator_x (r.low_map_injective (r.lift_zero_mem.1 a)).1 (r.lift_zero_mem.1 b))
theorem projection_pair_data.top_divides_y0 (u : (transpose_relation L K).det ≠ 0) {y : vec_2 n K} (h : ∀ x, π *ᵥ ad L K y *ᵥ π *ᵥ x = ad L K y *ᵥ π *ᵥ x) :
    ad L K y * π = π * ad L K y := ext_iff_mulVec.2 fun x => by
  rw [← mulVec_mulVec, ← mulVec_mulVec, ← h, ← sub_eq_zero, ← mulVec_sub, ← mulVec_sub]
  exact vanishing_by_trace_condition u fun w => by
    rw [← r.fixed_subfield_def, ← neg_eq_zero, ← ad_skew_orthogonality, ← h, r.fixed_subfield_def, mulVec_sub π, r.pp, sub_self, mulVec_zero, dotProduct_zero]
theorem projection_pair_data.implies_E (u : (transpose_relation L K).det ≠ 0) (x : vec_2 n K) : ad L K (π' *ᵥ x) * π = 0 ∧ π * ad L K (π' *ᵥ x) = 0 := by
  have k : ∀ y, ad L K (π' *ᵥ x) *ᵥ π *ᵥ y = 0 := fun y => by rw [ad_antisymmetric_simultaneous_diagonalization_lie, mulVec_mulVec, r.exists_commute, zero_mulVec, neg_zero]
  exact ⟨ext_iff_mulVec.2 fun y => by rw [← mulVec_mulVec, k, zero_mulVec], ext_iff_mulVec.2 fun y => by
    rw [← mulVec_mulVec, zero_mulVec]
    exact vanishing_by_trace_condition u fun z => by rw [← r.fixed_subfield_def, ← neg_eq_zero, ← ad_skew_orthogonality, k, zero_dotProduct]⟩
end

theorem linear_map_commutes_with_matrix_vec_unit_approximation_norm_bounds (φ : K →ₗ[ℚ] ℚ) (A : sq_matrix n ℚ) (y : vec_2 n K) : φ ∘ (le_pow_base_bound K A *ᵥ y) = A *ᵥ (φ ∘ y) := funext fun i => by
  simp [mulVec, dotProduct, ← Rat.smul_def]
theorem coercion_adjoint_compat (x : vec_2 n ℚ) : le_pow_base_bound K (ad L ℚ x) = ad L K fun i => (x i : K) := map_ad_map _ x
theorem coercion_matrix_vec_compat (A : sq_matrix n ℚ) (x : vec_2 n ℚ) : (le_pow_base_bound K A *ᵥ fun i => (x i : K)) = fun i => ((A *ᵥ x) i : K) := ring_hom_map_matVec_mul _ A x
theorem projection_pair_data.map {π π' : sq_matrix n ℚ} (r : projection_pair_data L π π') (K : Type) [Field K] [CharZero K] : projection_pair_data L (le_pow_base_bound K π) (le_pow_base_bound K π') := by
  have k : ∀ x, ad L K (le_pow_base_bound K π *ᵥ x) ∈ topologically_generates (le_pow_base_bound K π) (le_pow_base_bound K π') := fun x =>
    (Submodule.span_le (p := (topologically_generates (le_pow_base_bound K π) (le_pow_base_bound K π')).toSubmodule.comap (ad_linear_map_simultaneous_diagonalization_lie L K ∘ₗ (le_pow_base_bound K π).mulVecLin))).2 (by
      rintro _ ⟨x, -, rfl⟩
      show ad L K (le_pow_base_bound K π *ᵥ _) ∈ topologically_generates _ _
      rw [coercion_matrix_vec_compat, ← coercion_adjoint_compat]
      exact ⟨by rw [← map_mul, r.sub, map_mul], by rw [← map_mul, r.exists_commute, map_zero]⟩) ((span_rational_characterization (U := ⊤)).2 fun _ => trivial)
  refine ⟨by rw [← map_mul, r.id], by rw [← ring_hom_map_identity_matrix (Rat.castHom K), ← rat_cast_matrix_transpose, ← map_mul, r.property_B_monotone_in_R, map_mul], fun x => (k x).1,
    fun x => (k x).2, fun c h => funext fun i => sub_eq_zero.1 ((forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => ?_),
    by rw [← map_mul, r.o, map_zero]⟩
  rw [map_sub, sub_eq_zero]
  refine congrFun ((linear_map_commutes_with_matrix_vec_unit_approximation_norm_bounds φ π' c).trans (r.ad_projection _ (ext_iff_mulVec.2 fun x => ?_))) i
  rw [← mulVec_mulVec, ad_antisymmetric_simultaneous_diagonalization_lie, ← linear_map_commutes_with_matrix_vec_unit_approximation_norm_bounds, coercion_adjoint_compat, ← coercion_matrix_vec_compat, ad_antisymmetric_simultaneous_diagonalization_lie, mulVec_mulVec, h, zero_mulVec, zero_mulVec, neg_zero, neg_eq_zero]
  exact funext fun _ => φ.map_zero
theorem theta_series_lie_algebra.map {π π' g : sq_matrix n ℚ} (a : theta_series_lie_algebra L π π' g) (K : Type) [Field K] [CharZero K] : theta_series_lie_algebra L (le_pow_base_bound K π) (le_pow_base_bound K π') (le_pow_base_bound K g) :=
  ⟨matrix_set_preserved_under_ring_hom _ a.1, by rw [← map_mul, a.2.1, map_mul], by rw [← map_mul, a.2.2]⟩

theorem exists_pi_pi_prime_for_U (le_H_plus_one_times_pi : F.gram_matrix_determinant) (field_descent_valuation_3 : F.field_descent_valuation) {D : data_bundle_almost_complex_lattice_automorphic} {U y} (t : D.stewart_theorem_identity U y) : ∃ π π', projection_pair_data D.L π π' ∧ (∀ x, x ∈ U ↔ π *ᵥ x = x) ∧
    ∀ x, x ∈ D.exists_commute U ↔ π' *ᵥ x = x := by
  have u := M_nonsingular (R := ℚ) D.mem
  obtain ⟨N, triangular_action_conditions, hN⟩ := (le_H_plus_one_times_pi D U _ t.1).1
  choose b bound_iterated k_leq_R_bound using fun j => hN (Pi.single j 1)
  have N' : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 triangular_action_conditions.ne'
  obtain ⟨π, m, k⟩ : ∃ π : sq_matrix D.n ℚ, (∀ x, π *ᵥ x ∈ U) ∧ ∀ x ∈ U, transpose_relation D.L ℚ *ᵥ x = πᵀ *ᵥ transpose_relation D.L ℚ *ᵥ x :=
    ⟨of fun i j => (N : ℚ)⁻¹ * cast_vec_int_to_rat (b j) i, fun x => by
      rw [mulVec_eq_sum]; exact sum_mem fun j _ => U.smul_of_tower_mem _ (U.smul_mem (N : ℚ)⁻¹ (bound_iterated j)), fun x a => funext fun j => by
      have := k_leq_R_bound j x a
      rw [sub_dotProduct, sub_eq_zero, smul_dotProduct, show cast_vec_int_to_rat (Pi.single j 1) = Pi.single j 1 from funext fun i => by
        simp [cast_vec_int_to_rat, Pi.single_apply], single_one_dotProduct] at this
      show _ = ((N : ℚ)⁻¹ • cast_vec_int_to_rat (b j)) ⬝ᵥ _
      rw [smul_dotProduct, ← this, inv_smul_smul₀ N']⟩
  have e : transpose_relation D.L ℚ * π = πᵀ * transpose_relation D.L ℚ * π := ext_iff_mulVec.2 fun x => by simpa only [← mulVec_mulVec] using k _ (m x)
  have property_B_monotone_in_R : πᵀ * transpose_relation D.L ℚ = transpose_relation D.L ℚ * π := by
    have := congrArg transpose e
    rwa [transpose_mul, transpose_mul, transpose_mul, transpose_transpose, ad_trace_form_symmetric, ← mul_assoc, ← e] at this
  have kf : ∀ x y, (π *ᵥ x) ⬝ᵥ transpose_relation D.L ℚ *ᵥ y = x ⬝ᵥ transpose_relation D.L ℚ *ᵥ π *ᵥ y := fun x y => by
    rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, property_B_monotone_in_R]
  have f : ∀ x ∈ U, π *ᵥ x = x := fun x a => sub_eq_zero.1 (eq_zero_of_mulVec_eq_zero u (by
    rw [mulVec_sub, k x a, mulVec_mulVec, mulVec_mulVec, property_B_monotone_in_R, sub_self]))
  obtain ⟨p, hp⟩ := (D.exists_commute U).subtype.exists_leftInverse_of_injective (Submodule.ker_subtype _)
  obtain ⟨π', m', f'⟩ : ∃ π' : sq_matrix D.n ℚ, (∀ x, π' *ᵥ x ∈ D.exists_commute U) ∧ ∀ x ∈ D.exists_commute U, π' *ᵥ x = x :=
    ⟨LinearMap.toMatrix' (Submodule.subtype _ ∘ₗ p), fun z => by rw [LinearMap.toMatrix'_mulVec]; exact (p z).2, fun z hz => by
      rw [LinearMap.toMatrix'_mulVec]; exact congrArg Subtype.val (LinearMap.congr_fun hp ⟨z, hz⟩)⟩
  refine ⟨π, π', ⟨ext_iff_mulVec.2 fun x => by rw [← mulVec_mulVec, f _ (m x)], property_B_monotone_in_R, fun x => ext_iff_mulVec.2 fun z => ?_,
    fun x => ext_iff_mulVec.2 fun z => by rw [← mulVec_mulVec, mem_iff_ad_zero.1 (m' z) _ (m x), zero_mulVec], fun c h => f' c (mem_iff_ad_zero.2
      fun x a => by rw [ad_antisymmetric_simultaneous_diagonalization_lie, ← f x a, mulVec_mulVec, h, zero_mulVec, neg_zero]), ext_iff_mulVec.2 fun z => ?_⟩,
    fun x => ⟨f x, fun h => h ▸ m x⟩, fun x => ⟨f' x, fun h => h ▸ m' x⟩⟩
  · rw [← mulVec_mulVec, ← mulVec_mulVec, ← f _ (t.1.2.1 _ (m x) _ (m z)), ← sub_eq_zero, ← mulVec_sub, ← mulVec_sub]
    exact vanishing_by_trace_condition u fun w => by
      rw [← kf, ← neg_eq_zero, ← ad_skew_orthogonality, ← f _ (t.1.2.1 _ (m x) _ (m w)), kf, mulVec_sub π, f _ (m z), sub_self, mulVec_zero,
        dotProduct_zero]
  · rw [← mulVec_mulVec, zero_mulVec]
    refine vanishing_by_trace_condition u fun w => ?_
    rw [← kf]
    have a := ((field_descent_valuation_3 D U y).2 t).2.1.ge (m w)
    generalize π *ᵥ w = v at a
    induction a using Submodule.span_induction with
    | mem v a => obtain ⟨x, a, x', -, rfl⟩ := a; rw [ad_skew_orthogonality, mem_iff_ad_zero.1 (m' z) x a, mulVec_zero, dotProduct_zero, neg_zero]
    | zero => exact zero_dotProduct _
    | add _ _ _ _ a b => rw [add_dotProduct, a, b, add_zero]
    | smul _ _ _ a => rw [smul_dotProduct, a, smul_zero]

omit [CharZero K] in
theorem from_conditions_unit_approximation_norm_bounds (r : projection_pair_data L π π') (u : (transpose_relation L K).det ≠ 0) (a : parabolic_automorphism_structure L g) (i : g * g' = 1) (h : ∀ x, π *ᵥ x = x → π *ᵥ g *ᵥ x = g *ᵥ x)
    (h' : ∀ x, π *ᵥ x = x → ∃ y, π *ᵥ y = y ∧ g *ᵥ y = x) (c : g * π' = π') : theta_series_lie_algebra L π π' g :=
  ⟨a, ext_iff_mulVec.2 fun x => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← h _ (r.pp x), ← sub_eq_zero, ← mulVec_sub, ← mulVec_sub]
    refine vanishing_by_trace_condition u fun w => ?_
    obtain ⟨y, e, e'⟩ := h' _ (r.pp w)
    rw [← r.fixed_subfield_def, ← e', ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, a.transpose_relation i, ← e, r.fixed_subfield_def, mulVec_sub π, r.pp,
      sub_self, mulVec_zero, dotProduct_zero], c⟩

theorem rational_matrix_integer_clearing_unit_approximation_norm_bounds (A : sq_matrix n ℚ) : ∃ (d : ℤ) (P : sq_matrix n ℤ), d ≠ 0 ∧ integer_cast_bound_at_level ℚ P = (d : ℚ) • A := by
  obtain ⟨⟨d, d0⟩, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) fun p : Fin n × Fin n => A p.1 p.2
  choose T hT using hd
  exact ⟨d, of fun i j => T (i, j), nonZeroDivisors.ne_zero d0, Matrix.ext fun i j => by simpa using hT (i, j)⟩
theorem congruent_mod_all_implies_eq (f : sq_matrix n ℚ →ₗ[ℚ] ℚ) {A : sq_matrix n ℤ} (h : ∀ N : ℕ, 0 < N → ∃ B, congruent_mod_n N A B ∧ f (integer_cast_bound_at_level ℚ B) = 0) : f (integer_cast_bound_at_level ℚ A) = 0 := by
  obtain ⟨d, P, d0, e⟩ := rational_matrix_integer_clearing_unit_approximation_norm_bounds (of fun i j => f (single i j 1))
  have k : ∀ B : sq_matrix n ℤ, d * f (integer_cast_bound_at_level ℚ B) = (∑ i, ∑ j, B i j * P i j : ℤ) := fun B => by
    rw [matrix_eq_sum_single (integer_cast_bound_at_level ℚ B)]
    simp only [map_sum, Finset.mul_sum, Int.cast_sum, Int.cast_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [show (P i j : ℚ) = d * f (single i j 1) from congrFun (congrFun e i) j, mul_left_comm, ← smul_eq_mul (B i j : ℚ), ← map_smul,
      smul_single, smul_eq_mul, mul_one]
    rfl
  refine (mul_eq_zero.1 ((k A).trans (Int.cast_eq_zero.2 ?_))).resolve_left (Int.cast_ne_zero.2 d0)
  obtain ⟨B, c, z⟩ := h _ (Nat.succ_pos (∑ i, ∑ j, A i j * P i j).natAbs)
  have e1 := k (A - B)
  rw [map_sub, map_sub, z, sub_zero, k, Int.cast_inj] at e1
  exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (Dvd.dvd.trans (Finset.dvd_sum fun i _ => Finset.dvd_sum fun j _ =>
    (c i j).mul_right (P i j)) e1.symm.dvd) (Nat.lt_succ_self _)

def adjoint_span_condition : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) U y π π', D.stewart_theorem_identity U y → projection_pair_data D.L π π' → (∀ x, x ∈ U ↔ π *ᵥ x = x) → (∀ x, x ∈ D.exists_commute U ↔ π' *ᵥ x = x) →
  ∀ x ∈ U, ad D.L ℚ x ∈ Submodule.span ℚ {A | ∃ γ ∈ D.tag_of 3, theta_series_lie_algebra D.L π π' (gl_int_to_matrix_R ℚ γ) ∧ A = gl_int_to_matrix_R ℚ γ - 1}
open transfer_structure_congruence transfer_structure_congruence.bounded_finite_fiber_structure almost_complex_lattice_automorphic.bounded_lattice_approximation in
theorem adjoint_span_condition_proved (S : zeta_measure_structure) (base : divisibility_base_property) (weight_ker_subgroup : approximate_eigenvector_condition) (partial_sum_mul_element : bounded_lattice_approximation) (alg : master_axioms) (field_descent_valuation_3 : F.field_descent_valuation) (action_preserves_subspace_and_rank : F.axiom_equivariance) (box_projection_property : F.local_orbit_stability) (derive_transcendence_axioms_from_chain : F.axiom_compact_finiteness)
    (hx : good_tuple_structure_polynomial_representation_and_determinant_solvers.automorphic_function_algebra) (c1 : zero_sum_existence) (c2 : F.main_rank_bound) (main_result_step_three : m_def_11) : adjoint_span_condition := by
  intro D U y π π' ht r mU floor_scaled_decay
  have u := M_nonsingular (R := ℚ) D.mem
  obtain ⟨_, θ, 𝒯, b⟩ := base D 3 three_pos dvd_rfl
  replace alg := alg D 3 _ θ 𝒯 three_pos dvd_rfl b
  have cartan_positive_definite_data := (alg U y ht.1).1
  obtain ⟨B, h, U', hB, hh, ⟨w, hw, w_is_grade_zero⟩, block_to_move_alt, divisor_x_is_variable, sc_inv_lam_pow_c, mono⟩ := partial_sum_mul_element D 3 _ θ 𝒯 three_pos dvd_rfl b _ cartan_positive_definite_data
  obtain ⟨⟨T, s1, s2⟩, cancellation_mod_three⟩ := (weight_ker_subgroup D 3 _ θ 𝒯 three_pos dvd_rfl b _).1 (zero_set_in_family hh)
  obtain ⟨f, f1, z, integer_matrix_one, total_scale⟩ : ∃ f ∈ T, ∃ z ∈ D.shifted_set U y, f z ≠ 0 := by
    by_contra! k
    exact w_is_grade_zero (cancellation_mod_three.subset (orbit_map_monotone (fun z a => s2.symm.subset ⟨a.1, fun f l => k f l z a⟩) hw)).2
  obtain ⟨O, one_le_I_one, one_le_two_pow_nat⟩ := continuousOn_iff'.1 ((hx D).2.1 f (s1 f1).1).1 {0}ᶜ isOpen_compl_singleton
  obtain ⟨x, x1, hg⟩ := box_projection_property D U y O ht.1 one_le_I_one ⟨z, (one_le_two_pow_nat.subset ⟨total_scale, integer_matrix_one.1⟩).1, integer_matrix_one⟩
  obtain ⟨ε, a, x', hx', ex⟩ := block_to_move_alt x (subset_of_saturation _ _ hg.1) fun h0 => (one_le_two_pow_nat.symm.subset ⟨x1, hg.1.1⟩).1 ((s2.subset ⟨hg.1.1, h0⟩).2 f f1)
  have fast_growth_property := hB.trans (subset_X cartan_positive_definite_data.1)
  have m₂ := ((S.C D).one x' (fast_growth_property hx') x fun _ => ε.1).2 ⟨ε, a, ex, fun _ _ => congruent_mod_N_refl⟩
  obtain ⟨δ, a', ⟨t, t1, t2⟩, exists_subalgebra_with_measure_equality⟩ := main_result_step_three D (transfer_from_class (S.C D)) _ x' x _ U y B (c1 D _) m₂ ht.1 hx' fast_growth_property divisor_x_is_variable fun b k =>
    ⟨b, hB k, relation_composition_step (T := transfer_from_class (S.C D)) (N := 3) (v := fun _ => 1) m₂ ⟨fun _ => 1, ((S.C D).one b (fast_growth_property k) b _).2
      ⟨1, one_mem _, (bounded_lattice_approximation.gl_rep_one b).symm, fun _ _ => congruent_mod_N_refl⟩, congruent_mod_N_refl⟩⟩
  rw [inverse_image_symmetry (hg.2 δ⁻¹ (inv_mem a') (by rwa [← t2, action_inv_left]))] at exists_subalgebra_with_measure_equality
  have key : ∀ v ∈ U'.map (int_vec_to_rat ε).mulVecLin, ad D.L ℚ v ∈
      Submodule.span ℚ {A | ∃ γ ∈ D.tag_of 3, theta_series_lie_algebra D.L π π' (gl_int_to_matrix_R ℚ γ) ∧ A = gl_int_to_matrix_R ℚ γ - 1} := by
    rintro _ ⟨v, mv, rfl⟩
    obtain ⟨_, c, γ, hγ, e⟩ := mono v mv
    refine (ad_conjugation_by_int (gamma_in_level3_implies_L_property a) v).symm ▸ ?_
    rw [e, Matrix.mul_sum, Matrix.sum_mul]
    refine sum_mem fun i _ => ?_
    have m := mul_mem (mul_mem a (hγ i).1) (inv_mem a)
    rw [mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_one, (gl_int_to_matrix_R_inv ε).1, ← gl_int_to_matrix_R_mul, ← gl_int_to_matrix_R_mul]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, m, group_like_iff_shift_in_subalgebra.2 ⟨ad_int_equivariance (gamma_in_level3_implies_L_property m), ?_⟩, rfl⟩)
    refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff (topologically_generates π π').toSubmodule _).1 fun φ hφ => ?_
    have := congruent_mod_all_implies_eq φ (A := (ε * γ i * ε⁻¹).1 - 1) fun N p => by
      obtain ⟨_, complement_wrt_subalgebra_sup, v, m₁, c⟩ := exists_subalgebra_with_measure_equality N p _ ((hγ i).2 x' hx')
      obtain ⟨β, graded_alg_hom_iterated, rfl, c'⟩ := ((S.C D).one _ (fast_growth_property ((hγ i).2 x' hx')) _ v).1 m₁
      have m' := mul_mem (mul_mem graded_alg_hom_iterated (hγ i).1) (inv_mem a)
      obtain ⟨g1, g2⟩ := c2 D U y _ m' ht (hg.2 _ m' (by rwa [ex, bounded_lattice_approximation.action_composition_group_action_height_bounds_2, action_inv_left, bounded_lattice_approximation.action_composition_group_action_height_bounds_2]))
      refine ⟨(β * γ i * ε⁻¹).1 - 1, fun p' q => ?_, (Submodule.mem_dualAnnihilator φ).1 hφ _ ?_⟩
      · rw [sub_sub_sub_cancel_right]
        exact approx_cong_mul (approx_cong_mul (relation_M_transitive (relation_M_symmetric c) (c' N p)) congruent_mod_N_refl) congruent_mod_N_refl p' q
      · rw [map_sub, map_one]
        exact (group_like_iff_shift_in_subalgebra.1 (from_conditions_unit_approximation_norm_bounds r u (ad_int_equivariance (gamma_in_level3_implies_L_property m')) (gl_int_to_matrix_R_inv _).1 (fun x m => (mU _).1 (g1.le ⟨x, (mU x).2 m, rfl⟩))
          (fun x m => (g1.ge ((mU x).2 m)).imp fun _ k => ⟨(mU _).1 k.1, k.2⟩) (ext_iff_mulVec.2 fun x => by
            rw [← mulVec_mulVec]; exact g2 _ ((floor_scaled_decay _).2 (r.ad_projection _ (r.implies_E u x).1))))).2
    rwa [map_sub, map_one] at this
  have iso := fun γ (m : γ ∈ D.tag_of 3) => action_preserves_subspace_and_rank D D _ U' x' ((field_property_instance D 3).2 γ (gamma_in_level3_implies_L_property m)) (sc_inv_lam_pow_c x' hx').1.1
  have li : ∀ v ∈ U'.map (int_vec_to_rat ε).mulVecLin, ad D.L ℚ v ∈ topologically_generates π π' := fun v m =>
    (Submodule.span_le (p := (topologically_generates π π').toSubmodule)).2 (by rintro _ ⟨γ, -, k, rfl⟩; exact (group_like_iff_shift_in_subalgebra.1 k).2) (key v m)
  have le : U'.map (int_vec_to_rat ε).mulVecLin ≤ U := ((field_descent_valuation_3 D _ _).2 ((iso ε a).2.2.2.2 (sc_inv_lam_pow_c x' hx').1)).2.1.ge.trans (Submodule.span_le.2 (by
    rintro _ ⟨v, m, v', m', rfl⟩
    have e := congrArg (· *ᵥ (v' - π *ᵥ v')) (li v m).2
    simp only [← mulVec_mulVec, r.ad_projection _ (r.multiplicative_action_instance (li v' m').1), zero_mulVec] at e
    rw [mulVec_sub, sub_eq_zero] at e
    exact (mU _).2 (by rw [e]; exact r.commutator_x (li v m).1 (r.pp v'))))
  obtain ⟨γ, m, s⟩ := (derive_transcendence_axioms_from_chain D U' x' (sc_inv_lam_pow_c x' hx').1.1).2 3 U y ht.1 ((subset_of_saturation _ _).trans ((cartan_positive_definite_data.2.2 _ _ (alg U' x' (sc_inv_lam_pow_c x' hx').1.1).1.1
    (zero_set_in_family hh) fun t a => (em (h t = 0)).elim (fun z => .inr ⟨subset_X cartan_positive_definite_data.1 a, z⟩)
      fun z => .inl (orbit_map_monotone (sc_inv_lam_pow_c x' hx').2 (block_to_move_alt t a z))).resolve_right fun s => w_is_grade_zero (s hw).2))
  have q : map_to_real_x (int_vec_to_rat γ) = gl_int_to_matrix_R ℝ γ := E.mod_three_cancellation_stabilizer.int_matrix_map_naturality γ
  have := Submodule.finrank_mono (((field_descent_valuation_3 D U y).2 ht).2.2 _ _ (iso γ m).1 (by rw [← (iso γ m).2.1, q]; exact s))
  rw [rho_map_commutes_ring_hom, ← rho_map_commutes_ring_hom ε U'] at this
  exact Submodule.eq_of_le_of_finrank_le le this ▸ key

inductive inductive_closure_under_ad (H : sq_matrix n K) : vec_2 n K → Prop
  | z : inductive_closure_under_ad H 0
  | s (k : ℤ) (v : vec_2 n K) : inductive_closure_under_ad H (H *ᵥ v - (k : K) • v) → inductive_closure_under_ad H v
theorem nilpotent_element_has_eigenvector {E F H : sq_matrix n K} (h1 : E * F - F * E = H) (h2 : H * E - E * H = (2 : K) • E) (nil : IsNilpotent E) (v : vec_2 n K) :
    inductive_closure_under_ad H v := by
  obtain ⟨m, e⟩ := nil
  have paired_weight_bracket_h_e_o : E * H = H * E - (2 : K) • E := by rw [← h2, sub_sub_cancel]
  have sh : ∀ (c : K) v, E *ᵥ (H *ᵥ v - c • v) = H *ᵥ E *ᵥ v - (c + 2) • E *ᵥ v := fun c v => by
    rw [mulVec_sub, mulVec_mulVec, paired_weight_bracket_h_e_o, sub_mulVec, smul_mulVec, mulVec_smul, add_smul, ← mulVec_mulVec]; abel
  have theta_specialization : ∀ (i : ℕ) u, E ^ (i + 1) *ᵥ F *ᵥ u = F *ᵥ E *ᵥ E ^ i *ᵥ u + ((i : K) + 1) • (H *ᵥ E ^ i *ᵥ u - (i : K) • E ^ i *ᵥ u) :=
    fun i u => by
    have b : ∀ w, E *ᵥ F *ᵥ w = F *ᵥ E *ᵥ w + H *ᵥ w := fun w => by
      rw [← h1, sub_mulVec, mulVec_mulVec, mulVec_mulVec, add_sub_cancel]
    induction i with
    | zero => simpa only [zero_add, pow_one, pow_zero, one_mulVec, Nat.cast_zero, one_smul, zero_smul, sub_zero] using b u
    | succ i ih =>
      rw [pow_succ' E (i + 1), ← mulVec_mulVec, ih, mulVec_add, b, mulVec_smul, sh, pow_succ' E i, ← mulVec_mulVec, Nat.cast_succ]
      module
  have kappa_injective : ∀ j i, i + j = m → ∀ u, E *ᵥ E ^ i *ᵥ u = 0 → inductive_closure_under_ad H (E ^ i *ᵥ u) := fun j => by
    induction j with
    | zero => rintro i rfl u -; rw [show E ^ i = 0 from e, zero_mulVec]; exact .z
    | succ j ih =>
      intro i hi u z
      have e1 : E ^ (i + 1) *ᵥ (((i : K) + 1)⁻¹ • F *ᵥ u) = H *ᵥ E ^ i *ᵥ u - (i : K) • E ^ i *ᵥ u := by
        rw [mulVec_smul, theta_specialization, z, mulVec_zero, zero_add, inv_smul_smul₀ (Nat.cast_add_one_ne_zero i)]
      refine .s i _ ?_
      rw [Int.cast_natCast, ← e1]
      exact ih _ (by omega) _ (by rw [e1, sh, z, mulVec_zero, smul_zero, sub_zero])
  have matrix_right_inverse : ∀ w, inductive_closure_under_ad H w → ∀ v, E *ᵥ v = w → inductive_closure_under_ad H v := fun w a => by
    induction a with
    | z => exact fun v z => by simpa using kappa_injective m 0 (zero_add m) v (by simpa using z)
    | s k w _ ih => rintro v rfl; exact .s (k - 2) v (ih _ (by rw [sh]; push_cast; rw [sub_add_cancel]))
  have matrix_left_inverse : ∀ (j : ℕ) v, E ^ j *ᵥ v = 0 → inductive_closure_under_ad H v := fun j => by
    induction j with
    | zero => exact fun v z => by rw [pow_zero, one_mulVec] at z; exact z ▸ .z
    | succ j ih => exact fun v z => matrix_right_inverse _ (ih _ (by rwa [mulVec_mulVec, ← pow_succ])) v rfl
  exact matrix_left_inverse m v (by rw [e, zero_mulVec])
omit [CharZero K] in
theorem eigenvector_in_max_gen_eigenspace {H : sq_matrix n K} {v : vec_2 n K} (h : inductive_closure_under_ad H v) : v ∈ ⨆ k : ℤ, End.maxGenEigenspace (toLin' H) k := by
  induction h with
  | z => exact zero_mem _
  | s k v _ ih =>
    obtain ⟨S, hS⟩ : ∃ S, S = ⨆ k : ℤ, End.maxGenEigenspace (toLin' H) k := ⟨_, rfl⟩
    obtain ⟨f, hf⟩ : ∃ f : End K (vec_2 n K), f = toLin' H - (k : K) • 1 := ⟨_, rfl⟩
    have st : S.map f ≤ S := by
      rw [hS, Submodule.map_iSup]
      exact iSup_mono fun j => Submodule.map_le_iff_le_comap.2 (End.mapsTo_maxGenEigenspace_of_comm
        (hf ▸ (Commute.refl _).sub_right ((Commute.one_right _).smul_right _)) _)
    obtain ⟨_, ⟨j, rfl⟩, basis_product⟩ := (wellFounded_lt (α := is_symplectic_form n K)).has_min (Set.range fun j : ℕ => S.map (f ^ j)) ⟨_, 0, rfl⟩
    obtain ⟨u, mu, e⟩ := (eq_of_le_of_not_lt (show S.map (f ^ (j + 1)) ≤ S.map (f ^ j) by
      rw [pow_succ, End.mul_eq_comp, Submodule.map_comp]; exact Submodule.map_mono st) (basis_product _ ⟨j + 1, rfl⟩)).ge
      ⟨f v, by rw [hS, hf]; exact ih, rfl⟩
    rw [← sub_add_cancel v u]
    exact add_mem (Submodule.mem_iSup_of_mem k ((End.mem_maxGenEigenspace _ _ _).2 ⟨j + 1, by
      rw [← hf, map_sub, e, pow_succ, End.mul_apply, sub_self]⟩)) (hS ▸ mu)

theorem degree_filter_bound {J : vec_2 n ℝ} (left_kernel_of_one_minus_eps : J ∈ special_mu_set L) (r : projection_pair_data L π π') {Z : vec_2 n K} (m : π *ᵥ Z = Z) (nil : IsNilpotent (ad L K Z)) :
    ∃ h, ad L K h ∈ topologically_generates π π' ∧ ⨆ k, p_adic_condition (ad L K h) k = ⊤ ∧ Z ∈ p_adic_condition (ad L K h) 2 := by
  classical
  obtain ⟨z, hz⟩ := algebraic_group_decomposition.to_real_block_matrix.nilpotent_adjoint_preimage (M_nonsingular left_kernel_of_one_minus_eps) nil
  obtain ⟨h, hh⟩ : ∃ h, h = ad L K Z *ᵥ ((-2 : K) • π *ᵥ z) := ⟨_, rfl⟩
  have c := (r.low_map_injective m).1
  have one_point_weighted_sum_probabilistic_independence_bounds : ad L K h *ᵥ Z = (2 : K) • Z := by
    rw [ad_antisymmetric_simultaneous_diagonalization_lie, hh, mulVec_smul, mulVec_smul, mulVec_mulVec z, c, mulVec_mulVec, ← mul_assoc, c, mul_assoc, ← mulVec_mulVec, hz, m,
      neg_smul, neg_neg]
  have li := r.low_map_injective (x := h) (hh ▸ r.commutator_x c (by rw [mulVec_smul, r.pp]))
  obtain ⟨W, hW⟩ : ∃ W : ℤ → is_symplectic_form n K, W = fun k : ℤ => End.maxGenEigenspace (toLin' (ad L K h)) k := ⟨_, rfl⟩
  have top : ⨆ k, W k = ⊤ := eq_top_iff.2 fun v _ => hW ▸ eigenvector_in_max_gen_eigenspace (nilpotent_element_has_eigenvector ((ad_antisymmetry_lie_algebra_adjoint_properties _ _).symm.trans (congrArg _ hh.symm))
    (by rw [← ad_antisymmetry_lie_algebra_adjoint_properties, one_point_weighted_sum_probabilistic_independence_bounds, ad_smul_linear_bilinear_symplectic_bounds]) nil v)
  have int := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (hW ▸ (End.independent_maxGenEigenspace _).comp Int.cast_injective) top
  obtain ⟨S, hS⟩ : ∃ S : sq_matrix n K, ∀ k, ∀ w ∈ W k, S *ᵥ w = (k : K) • w :=
    ⟨LinearMap.toMatrix' (DirectSum.toModule K ℤ _ (fun k => (k : K) • (W k).subtype) ∘ₗ
      (LinearEquiv.ofBijective (DirectSum.coeLinearMap W) int).symm.toLinearMap), fun k w m => by
      rw [LinearMap.toMatrix'_mulVec, LinearMap.comp_apply, LinearEquiv.coe_coe, (LinearEquiv.symm_apply_eq _).2
        (show w = _ from (DirectSum.coeLinearMap_lof W k ⟨w, m⟩).symm), DirectSum.toModule_lof]
      rfl⟩
  have ex : ∀ B C : sq_matrix n K, (∀ k, ∀ w ∈ W k, B *ᵥ w = C *ᵥ w) → B = C := fun B C e => ext_iff_mulVec.2 fun w =>
    (top.ge.trans (iSup_le (a := LinearMap.eqLocus B.mulVecLin C.mulVecLin) e)) (x := w) trivial
  have commutator_x : ∀ i j, ∀ x ∈ W i, ∀ y ∈ W j, ad L K x *ᵥ y ∈ W (i + j) := fun i j x a y b => by
    letI := LT.left_right_mul L K; letI := LT.la L K
    rw [hW] at a b ⊢
    simp only [Int.cast_add]
    exact LieModule.lie_mem_maxGenEigenspace_toEnd (R := K) (x := h) a b
  have ev : ∀ (k : ℤ) w, ad L K h *ᵥ w = (k : K) • w → w ∈ W k := fun k w e => hW ▸ (End.mem_maxGenEigenspace _ _ _).2
    ⟨1, by rw [pow_one]; exact sub_eq_zero.2 e⟩
  obtain ⟨y, rfl⟩ := derivation_is_inner_simultaneous_diagonalization_lie left_kernel_of_one_minus_eps (δ := S) fun x => ex _ _ fun j w b => by
    have := ex (ad L K w * S) (S * ad L K w - (j : K) • ad L K w) fun i x a => by
      rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hS _ _ a, hS _ _ (commutator_x j i w b x a), mulVec_smul, smul_mulVec, Int.cast_add,
        add_smul, add_sub_cancel_left]
    rw [ad_antisymmetric_simultaneous_diagonalization_lie, mulVec_mulVec, this, sub_mulVec, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hS _ _ b, ad_antisymmetric_simultaneous_diagonalization_lie w,
      mulVec_smul, smul_mulVec, ad_antisymmetric_simultaneous_diagonalization_lie w, mulVec_neg, smul_neg]
    abel
  refine ⟨y, ⟨ex _ _ fun k w a => ?_, ext_iff_mulVec.2 fun x => ?_⟩, eq_top_iff.2 (top.ge.trans (iSup_mono fun k w a =>
    mem_wt_iff_eigenvalue.2 (hS k w a))), mem_wt_iff_eigenvalue.2 (hS 2 Z (ev 2 Z (by rw [one_point_weighted_sum_probabilistic_independence_bounds, Int.cast_ofNat])))⟩
  · rw [← mulVec_mulVec, ← mulVec_mulVec, hS k w a, mulVec_smul]
    refine hS k _ ?_
    rw [hW] at a ⊢
    exact End.mapsTo_maxGenEigenspace_of_comm (g := toLin' π) (LinearMap.ext fun x => by
      simp only [End.mul_apply, toLin'_apply, mulVec_mulVec, li.1]) _ a
  · rw [← mulVec_mulVec, hS 0 _ (ev 0 _ (by rw [mulVec_mulVec, li.2]; simp))]
    simp

open LieAlgebra LieSubalgebra LieModule in
theorem exists_cartan_element_for_element {𝔤 M : Type} [LieRing 𝔤] [LieAlgebra K 𝔤] [FiniteDimensional K 𝔤] [AddCommGroup M] [Module K M] [LieRingModule 𝔤 M]
    [LieModule K 𝔤 M] [FiniteDimensional K M] (nd : ∀ y : 𝔤, (∀ z, traceForm K 𝔤 M y z = 0) → y = 0) (h : 𝔤) :
    ∃ a : 𝔤, (∀ b : 𝔤, ⁅a, ⁅a, b⁆⁆ = 0 → ⁅a, b⁆ = 0) ∧ ∀ b : 𝔤, ⁅a, b⁆ = 0 → (∃ k : ℕ, (LieAlgebra.ad K 𝔤 h ^ k) b = 0) ∧
      ∀ b' : 𝔤, ⁅a, b'⁆ = 0 → ⁅b, b'⁆ = 0 := by
  obtain ⟨_, ⟨x, le, rfl⟩, basis_product⟩ := (wellFounded_lt (α := Submodule K 𝔤)).has_min
    {V | ∃ x, engel K x ≤ engel K h ∧ V = (engel K x).toSubmodule} ⟨_, h, le_rfl, rfl⟩
  haveI : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  haveI : LieRing.IsNilpotent (engel K x) := isNilpotent_of_forall_le_engel _ fun y hy =>
    engel_isBot_of_isMin (Cardinal.natCast_lt_aleph0.le.trans (Cardinal.aleph0_le_mk K)) (engel K x)
      ⟨engel K x, x, self_mem_engel _ _, rfl⟩ le_rfl (by
        rintro ⟨_, z, norm_nonneg_z, rfl⟩ hz
        have hz' : engel K z ≤ engel K x := hz
        have : (engel K z).toSubmodule = (engel K x).toSubmodule :=
          eq_of_le_of_not_lt hz' (basis_product _ ⟨z, hz'.trans le, rfl⟩)
        exact (LieSubalgebra.toSubmodule_injective this).ge) ⟨engel K y, y, hy, rfl⟩
  have inv_apply_2 : ∀ (k : ℕ) y z, (LieAlgebra.ad K 𝔤 x ^ k) y = 0 → traceForm K 𝔤 M y ((LieAlgebra.ad K 𝔤 x ^ k) z) = 0 := fun k => by
    induction k with
    | zero => intro y z e; rw [show y = 0 from e]; simp
    | succ k ih =>
      intro y z e
      rw [pow_succ', End.mul_apply, LieAlgebra.ad_apply, ← neg_eq_zero, ← traceForm_apply_lie_apply']
      exact ih _ _ (by rwa [pow_succ] at e)
  haveI : IsLieAbelian (engel K x) := isLieAbelian_of_ker_traceForm_eq_bot K (engel K x) M (eq_bot_iff.2 fun y hy =>
    Subtype.ext (nd y.1 fun z => by
      obtain ⟨k, hk⟩ := (mem_engel_iff _ _ _).1 y.2
      obtain ⟨j, c, le⟩ := ((LieAlgebra.ad K 𝔤 x).eventually_codisjoint_ker_pow_range_pow.and (Filter.eventually_ge_atTop k)).exists
      obtain ⟨p, mp, _, ⟨q, rfl⟩, rfl⟩ := Submodule.mem_sup.1 (c.top_le (Submodule.mem_top (x := z)))
      rw [map_add, inv_apply_2 j _ _ (End.pow_map_zero_of_le le hk), add_zero]
      exact LinearMap.congr_fun hy ⟨p, (mem_engel_iff _ _ _).2 ⟨j, mp⟩⟩))
  have k : ∀ b : 𝔤, ⁅x, b⁆ = 0 → b ∈ engel K x := fun b e => (mem_engel_iff _ _ _).2 ⟨1, by simpa using e⟩
  exact ⟨x, fun b e => congrArg Subtype.val (trivial_lie_zero (engel K x) (engel K x) ⟨x, self_mem_engel _ _⟩
    ⟨b, (mem_engel_iff _ _ _).2 ⟨2, by simpa [pow_two] using e⟩⟩), fun b e =>
    ⟨(mem_engel_iff _ _ _).1 (le (k b e)), fun b' e' =>
      congrArg Subtype.val (trivial_lie_zero (engel K x) (engel K x) ⟨b, k b e⟩ ⟨b', k b' e'⟩)⟩⟩

theorem surjective_element_annihilation {V : is_symplectic_form n K} (s : Lie.Sub L V) (nd : ∀ y ∈ V, (∀ z ∈ V, y ⬝ᵥ transpose_relation L K *ᵥ z = 0) → y = 0) {h : vec_2 n K} (m : h ∈ V) :
    ∃ a ∈ V, ∀ b ∈ V, (ad L K a *ᵥ ad L K a *ᵥ b = 0 → ad L K a *ᵥ b = 0) ∧ (ad L K a *ᵥ b = 0 → (∃ k : ℕ, ad L K h ^ k *ᵥ b = 0) ∧
      ∀ b' ∈ V, ad L K a *ᵥ b' = 0 → ad L K b *ᵥ b' = 0) := by
  letI := LT.left_right_mul L K; letI := LT.la L K
  let A : LieSubalgebra K (vec_2 n K) := ⟨V, fun a b => s _ a _ b⟩
  obtain ⟨a, k, k'⟩ := exists_cartan_element_for_element (K := K) (𝔤 := A) (M := vec_2 n K)
    (fun y e => Subtype.ext (nd y.1 y.2 fun z a => (LT.bracket_of_function_space_elements L K y.1 z).symm.trans (e ⟨z, a⟩))) ⟨h, m⟩
  have e : ∀ (j : ℕ) (b : A), ((LieAlgebra.ad K A ⟨h, m⟩ ^ j) b).1 = ad L K h ^ j *ᵥ b.1 := fun j b => by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ', pow_succ', ← mulVec_mulVec, ← ih]; rfl
  exact ⟨a.1, a.2, fun b graded_alg_hom_iterated => ⟨fun z => congrArg Subtype.val (k ⟨b, graded_alg_hom_iterated⟩ (Subtype.ext z)), fun z =>
    ⟨(k' ⟨b, graded_alg_hom_iterated⟩ (Subtype.ext z)).1.imp fun j hj => (e j ⟨b, graded_alg_hom_iterated⟩).symm.trans (congrArg Subtype.val hj),
      fun b' mb' z' => congrArg Subtype.val ((k' ⟨b, graded_alg_hom_iterated⟩ (Subtype.ext z)).2 ⟨b', mb'⟩ (Subtype.ext z'))⟩⟩⟩

end almost_complex_lattice_automorphic.valuation_integrality_spectral.A
