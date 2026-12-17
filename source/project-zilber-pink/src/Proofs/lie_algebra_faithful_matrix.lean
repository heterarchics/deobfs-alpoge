import Proofs.special_eigenspace_defect
import Proofs.symplectic_block_matrix_3
import Proofs.transfer_structure_congruence
import Proofs.adjoint_trace_form

set_option autoImplicit false
noncomputable section
namespace automorphic_transfer_framework.analytic_matrix_symplectic.bounded_height_algebraic_element
open Matrix almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L Module
open matrix_quadratic_form_bounds (matrix_over omega_is_good anti_commutes_with_J)
open theta_series_lie_algebra (submodule_of_sub)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
theorem energy_vector {G : ℕ} (𝔭 : matrix_quadratic_form_bounds.Lie G) : ∃ (n : ℕ) (L : structure_alt_jac n) (ρ : vec_2 n ℚ →ₗ[ℚ] matrix_over G ℚ), Function.Injective ρ ∧
    (∀ A, A ∈ 𝔭 ↔ ∃ x, ρ x = A) ∧ (∀ x, (∃ b, x = cast_vec_int_to_rat b) ↔ ∃ B, ρ x = omega_is_good B) ∧ ∀ x y, ρ (ad L ℚ x *ᵥ y) = ρ x * ρ y - ρ y * ρ x := by
  let q : matrix_over G ℤ →+* matrix_over G ℚ := (Int.castRingHom ℚ).mapMatrix
  let M := (𝔭.toSubmodule.restrictScalars ℤ).comap q.toIntAlgHom.toLinearMap
  let b := finBasis ℤ M
  let T : M →ₗ[ℤ] M →ₗ[ℤ] M := .mk₂ ℤ (fun x y => ⟨x.1 * y.1 - y.1 * x.1, show q _ ∈ 𝔭 by
      rw [map_sub, map_mul, map_mul]; exact 𝔭.lie_mem x.2 y.2⟩) (fun _ _ _ => Subtype.ext (by simp [add_mul, mul_add]; abel))
    (fun _ _ _ => Subtype.ext (by simp [smul_sub, -zsmul_eq_mul])) (fun _ _ _ => Subtype.ext (by simp [add_mul, mul_add]; abel))
    fun _ _ _ => Subtype.ext (by simp [smul_sub, -zsmul_eq_mul])
  let L : structure_alt_jac _ := ⟨fun i => LinearMap.toMatrix b b (T (b i)), fun i j k => by
    rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, ← Finsupp.neg_apply, ← map_neg]
    exact congrArg (b.repr · k) (Subtype.ext (neg_sub _ _).symm), fun i j => by
    simp only [LinearMap.toMatrix_apply, ← map_smul, ← map_sum, b.sum_repr, ← LinearMap.toMatrix_mul, ← map_sub]
    exact congrArg _ (LinearMap.ext fun z => Subtype.ext (by simp [T]; noncomm_ring))⟩
  let ρ := Fintype.linearCombination ℚ fun i => q (b i)
  have submonoid_element_is_nonsingular : ∀ x, ρ x = ∑ i, x i • q (b i) := Fintype.linearCombination_apply _ _
  have matrix_int_to_zmod : ∀ m : M, ρ (cast_vec_int_to_rat (b.repr m)) = q m := fun m => by
    conv_rhs => rw [← b.sum_repr m, AddSubmonoidClass.coe_finset_sum, map_sum]
    exact (submonoid_element_is_nonsingular _).trans <| Finset.sum_congr rfl fun k _ => ((map_zsmul q (b.repr m k) (b k).1).trans (Int.cast_smul_eq_zsmul ℚ _ _).symm).symm
  have nat_log_eval : Function.Injective ρ := (injective_iff_map_eq_zero ρ).2 fun x e => funext (Fintype.linearIndependent_iff.1
    ((LinearIndependent.iff_fractionRing ℤ ℚ).1
    (b.linearIndependent.map' (q.toIntAlgHom.toLinearMap ∘ₗ M.subtype) (LinearMap.ker_eq_bot.2
      ((Matrix.map_injective Int.cast_injective).comp Subtype.val_injective)))) x ((submonoid_element_is_nonsingular x).symm.trans e))
  have spectral_sum_mul_e : ∀ x, ρ x ∈ 𝔭 := fun x => submonoid_element_is_nonsingular x ▸ sum_mem fun i _ => 𝔭.smul_mem _ (b i).2
  refine ⟨_, L, ρ, nat_log_eval, fun A => ⟨fun h => ?_, fun ⟨x, e⟩ => e ▸ spectral_sum_mul_e x⟩, fun x => ⟨?_, fun ⟨B, e⟩ =>
    ⟨_, nat_log_eval (e.trans (matrix_int_to_zmod ⟨B, show omega_is_good B ∈ 𝔭 from e ▸ spectral_sum_mul_e x⟩).symm)⟩⟩, fun x y => ?_⟩
  · obtain ⟨d, e⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) fun i : _ × _ => A i.1 i.2
    choose B e using e
    have : q (of fun i j => B (i, j)) = (d.1 : ℚ) • A := Matrix.ext fun i j => (e (i, j)).trans (zsmul_eq_mul _ _)
    exact ⟨(d.1 : ℚ)⁻¹ • cast_vec_int_to_rat (b.repr ⟨_, show q _ ∈ 𝔭 from this ▸ 𝔭.smul_mem _ h⟩), by
      rw [map_smul, matrix_int_to_zmod, this, inv_smul_smul₀ (Int.cast_ne_zero.2 (nonZeroDivisors.coe_ne_zero d))]⟩
  · rintro ⟨a, rfl⟩
    exact ⟨_, (congrArg (ρ ∘ cast_vec_int_to_rat) (b.equivFun.apply_symm_apply a).symm).trans (matrix_int_to_zmod _)⟩
  · rw [submonoid_element_is_nonsingular, submonoid_element_is_nonsingular, submonoid_element_is_nonsingular]
    refine ad_commutator_expansion _ (fun i j => ?_) x y
    rw [← map_mul, ← map_mul, ← map_sub]
    exact (matrix_int_to_zmod (T (b i) (b j))).symm.trans ((submonoid_element_is_nonsingular _).trans (Finset.sum_congr rfl fun k _ => by simp [L, cast_vec_int_to_rat, LinearMap.toMatrix_apply]))
theorem lift_uniqueness_mod_p (D : data_bundle_almost_complex_lattice_automorphic) (f : vec_2 D.n ℚ →ₗ[ℚ] ℚ) (h : ∀ x y, f (ad D.L ℚ x *ᵥ y) = 0) (x) : f x = 0 := by
  have u := (isUnit_iff_isUnit_det _).2 (M_nonsingular (R := ℚ) D.mem).isUnit
  obtain ⟨z, e⟩ := mulVec_surjective_iff_isUnit.2 u fun j => f (Pi.single j 1)
  have k : ∀ x, f x = x ⬝ᵥ transpose_relation D.L ℚ *ᵥ z := fun x => by
    rw [e, LinearMap.pi_apply_eq_sum_univ]
    exact Finset.sum_congr rfl fun j _ => congrArg (x j * f ·) (funext fun i => by simp [Pi.single_apply, eq_comm])
  rw [k, ad_trivial_kernel (L := D.L) (x := z) D.mem (Matrix.ext_iff_mulVec.2 fun x => mulVec_injective_iff_isUnit.2 u
    (dotProduct_eq _ _ fun y => ?_)), mulVec_zero, dotProduct_zero]
  rw [dotProduct_comm, ad_antisymmetric_simultaneous_diagonalization_lie, mulVec_neg, dotProduct_neg, ← ad_skew_orthogonality, ← k, h]; simp
theorem P_idempotent {n : ℕ} {P : sq_matrix n ℚ} (h : P * P = P) : 0 ≤ P.trace ∧ (P.trace = 0 → P = 0) := by
  rw [← trace_toLin'_eq, (LinearMap.IsIdempotentElem.isProj_range _ ((toLin'_mul _ _).symm.trans (by rw [h]))).trace]
  exact ⟨Nat.cast_nonneg _, fun z => toLin'.map_eq_zero_iff.1 (LinearMap.range_eq_bot.1 (Submodule.finrank_eq_zero.1 (Nat.cast_eq_zero.1 z)))⟩
theorem double_bracket_vanishes {n : ℕ} {A : sq_matrix n ℚ} (h : A * A * A + (2 : ℚ) • A = (3 : ℚ) • (A * A)) (z : (A * A).trace = 0) : A * A = A := by
  have e := congrArg (· * A) h
  simp only [add_mul, smul_mul_assoc] at e
  have a := P_idempotent (P := (2 : ℚ) • A - A * A) (by
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, ← mul_assoc]; linear_combination (norm := module) e - h)
  have b := P_idempotent (P := (2 : ℚ)⁻¹ • (A * A - A)) (by
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, ← mul_assoc]; linear_combination (norm := module) (4 : ℚ)⁻¹ • (e + h))
  simp only [trace_sub, trace_smul, z, smul_eq_mul] at a b
  exact sub_eq_zero.1 ((smul_eq_zero.1 (b.2 (by linarith [a.1, b.1]))).resolve_left (by norm_num))
theorem lie_subalgebra_matrix_realization (m1 : theta_series_lie_algebra.seminorm_axioms) (transfer_integral_closure : theta_series_lie_algebra.orbit_stabilizer_axioms) (sp : transfer_structure_congruence.valid_pair_exists_for_all_g) (g r) (𝔲 : theta_series_lie_algebra.Sub r) : ∃ (n : ℕ) (D : theta_structure_torus_fourier_theta_series n) (ρ : vec_2 n ℚ →ₗ[ℚ] matrix_over (g + r) ℚ),
    Function.Injective ρ ∧ (∀ A, theta_series_lie_algebra.is_block_upper_triangular A ↔ ∃ x, ρ x = A) ∧ (∀ x, (∃ b, x = cast_vec_int_to_rat b) ↔ ∃ B, ρ x = omega_is_good B) ∧
      (∀ x y, ρ (ad D.L ℚ x *ᵥ y) = ρ x * ρ y - ρ y * ρ x) ∧ ρ D.w = -theta_series_lie_algebra.central_element g r ∧ ∀ x, x ∈ D.u ↔ ρ x ∈ theta_series_lie_algebra.pair_well_formed g 𝔲 := by
  obtain ⟨e1, e2, g_inverse_lipschitz, -⟩ := m1 g r
  obtain ⟨-, ⟨𝔭, hp, -⟩, -⟩ := transfer_integral_closure g r
  obtain ⟨n, L, ρ, nat_log_eval, t_is_divisible_by_p, it, commutator_x⟩ := energy_vector 𝔭
  obtain ⟨D, ϱ, _, -, s1, -, s2, -⟩ := sp g
  have s0 : anti_commutes_with_J (0 : matrix_over g ℚ) := (s1 _).2 (zero_mem _)
  have li := fun t c c' a a' v v' S S' => (e1 ℚ c c' t a a' v v' S S').1
  have z0 : submodule_of_sub (0 : ℚ) 0 (0 : theta_series_lie_algebra.is_product_function g r ℚ) 0 = 0 := by simpa using li 1 0 0 0 0 0 0 0 0
  have submatrix_2 : ∀ (t c : ℚ) a (v : theta_series_lie_algebra.is_product_function g r ℚ) S, t • submodule_of_sub c a v S = submodule_of_sub (t * c) (t • a) (t • v) (t • S) := fun t c a v S => by
    simpa [z0] using li t 0 c 0 a 0 v 0 S
  have ex : ∀ c a, anti_commutes_with_J a → ∃ x, ρ x = submodule_of_sub c a 0 0 := fun c a h =>
    (t_is_divisible_by_p _).1 ((hp _).2 (((e2 ℚ _ c).2 ⟨a, 0, 0, h, isSymm_zero, rfl⟩).imp_right fun k => ⟨_, k⟩))
  have pa : ∀ x, ∃ c a v S, anti_commutes_with_J a ∧ ρ x = submodule_of_sub c a v S := fun x =>
    let ⟨h, c, k⟩ := (hp _).1 ((t_is_divisible_by_p _).2 ⟨x, rfl⟩)
    let ⟨a, v, S, p, _, q⟩ := (e2 ℚ _ (-c)).1 ⟨h, by rwa [neg_neg]⟩
    ⟨_, a, v, S, p, q⟩
  obtain ⟨w, hw⟩ := ex (-1) 0 s0
  have alpha_mul_w_zero : ∀ {x c a v S}, anti_commutes_with_J a → ρ x = submodule_of_sub c a v S → ρ (ad L ℚ w *ᵥ x) = submodule_of_sub 0 0 v ((2 : ℚ) • S) := fun h e => by
    rw [commutator_x, hw, e, (e1 ℚ _ _ 0 _ _ _ _ _ _).2.2.2.2 s0 h]; simp [theta_series_lie_algebra.make_tuple]
  have wronskian_growth_bound : ad L ℚ w * ad L ℚ w * ad L ℚ w + (2 : ℚ) • ad L ℚ w = (3 : ℚ) • (ad L ℚ w * ad L ℚ w) := Matrix.ext_iff_mulVec.2 fun x => nat_log_eval (by
    obtain ⟨c, a, v, S, h, e⟩ := pa x
    rw [add_mulVec, smul_mulVec, smul_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, map_add, map_smul, map_smul,
      alpha_mul_w_zero s0 (alpha_mul_w_zero s0 (alpha_mul_w_zero h e)), alpha_mul_w_zero s0 (alpha_mul_w_zero h e), alpha_mul_w_zero h e, li, submatrix_2]
    congr 1 <;> first | module | simp)
  choose ψ hψ using fun z => ex 0 (ϱ z) ((s1 _).2 ⟨z, rfl⟩)
  have kappa_injective := lift_uniqueness_mod_p D ⟨⟨fun z => ψ z ⬝ᵥ transpose_relation L ℚ *ᵥ w, fun z z' => by
      rw [← add_dotProduct, nat_log_eval (show ρ (ψ (z + z')) = ρ (ψ z + ψ z') by simpa [hψ] using (li 1 0 0 (ϱ z) (ϱ z') 0 0 0 0).symm)]⟩, fun t z => by
      simp only [nat_log_eval (show ρ (ψ (t • z)) = ρ (t • ψ z) by simp [hψ, submatrix_2]), smul_dotProduct, RingHom.id_apply]⟩ fun z z' => by
    have h := fun z => (s1 _).2 ⟨z, rfl⟩
    show ψ _ ⬝ᵥ _ = 0
    rw [nat_log_eval (show ρ (ψ _) = ρ (ad L ℚ (ψ z) *ᵥ ψ z') by
      rw [commutator_x, hψ, hψ, hψ, s2, (e1 ℚ _ _ 0 _ _ _ _ _ _).2.2.2.2 (h z) (h z')]; simp [theta_series_lie_algebra.make_tuple]), ad_skew_orthogonality, ad_antisymmetric_simultaneous_diagonalization_lie,
      nat_log_eval (show ρ (ad L ℚ w *ᵥ ψ z) = ρ 0 by rw [alpha_mul_w_zero (h z) (hψ z), smul_zero, z0, map_zero])]
    simp
  refine ⟨n, ⟨L, w, (theta_series_lie_algebra.pair_well_formed g 𝔲).toSubmodule.comap ρ, ?_, fun x p k s q => by_contra fun z => ?_, fun x p => nat_log_eval ?_⟩, ρ, nat_log_eval,
    fun A => (hp A).symm.trans (t_is_divisible_by_p A), it, commutator_x, by rw [hw, theta_series_lie_algebra.central_element, ← neg_one_smul ℚ (submodule_of_sub _ _ _ _), submatrix_2]; simp, fun _ => Iff.rfl⟩
  · rw [← one_add_one_eq_two]
    simp only [mul_sub, sub_mul, mul_add, mul_one]
    linear_combination (norm := module) wronskian_growth_bound
  · replace p : ad L ℚ w *ᵥ x = 0 := p.trans (by simp)
    replace q : ad L ℚ w *ᵥ s = (2 : ℚ) • s := q
    obtain ⟨c, a, v, S, h, e⟩ := pa x
    obtain ⟨-, -, rfl, i⟩ := (e1 ℚ _ _ 0 _ _ _ _ _ _).2.1.1 ((alpha_mul_w_zero h e).symm.trans (by rw [p, map_zero, ← z0]))
    obtain rfl := (smul_eq_zero.1 i).resolve_left two_ne_zero
    obtain ⟨y, rfl⟩ := (s1 a).1 h
    obtain ⟨c', a', v, S, h', e'⟩ := pa s
    have f := alpha_mul_w_zero h' e'
    have f' := alpha_mul_w_zero s0 f
    rw [q, mulVec_smul, map_smul, f, submatrix_2] at f'
    obtain rfl : v = 0 := by linear_combination (norm := module) ((e1 ℚ _ _ 0 _ _ _ _ _ _).2.1.1 f').2.2.1
    rw [nat_log_eval (show ρ x = ρ (ψ y + -c • w) by rw [map_add, map_smul, hψ, hw, li, e]; simp), add_dotProduct, show ψ y ⬝ᵥ _ = 0 from kappa_injective y,
      zero_add, smul_dotProduct, smul_eq_zero, neg_eq_zero, ad_trace_bilinear_form] at k
    refine z ((smul_eq_zero.1 (k.elim (fun k => nat_log_eval ?_) fun k => ?_)).resolve_left (two_ne_zero' ℚ))
    · rw [← mulVec_smul, ← q, commutator_x, e, f, (e1 ℚ _ _ 0 _ _ _ _ _ _).2.2.2.2 h s0, k]; simp [theta_series_lie_algebra.make_tuple, z0]
    · have := congrArg (· *ᵥ s) (double_bracket_vanishes wronskian_growth_bound k)
      simp only [← mulVec_mulVec, q, mulVec_smul] at this
      rw [← mulVec_smul, show (2 : ℚ) • s = 0 by linear_combination (norm := module) this, mulVec_zero]
  · obtain ⟨S, -, e⟩ := (g_inverse_lipschitz 𝔲 _).1 p
    exact (alpha_mul_w_zero s0 e).trans (by rw [map_smul, e, submatrix_2]; simp)

end automorphic_transfer_framework.analytic_matrix_symplectic.bounded_height_algebraic_element
