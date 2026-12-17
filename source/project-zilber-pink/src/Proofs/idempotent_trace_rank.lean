import Proofs.derivation_lift_frame_structure
import Proofs.adjoint_invariant_subspace
import Proofs.operator_eigen_decomposition

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.evaluation_subspace.ackermann_dominating_class
open Matrix Complex Filter Topology almost_complex_lattice_automorphic.L
open matrix_degree_bounded (CoefficientData Frame)

theorem bounded_factorial_instance {F : Type} [Field F] {n : ℕ} {p : sq_matrix n F} (h : p * p = p) :
    ∃ (A : Matrix (Fin p.rank) (Fin n) F) (B : Matrix (Fin n) (Fin p.rank) F), A * B = 1 ∧ B * A = p := by
  let V := LinearMap.range p.mulVecLin
  let b : Module.Basis (Fin p.rank) F V := Module.finBasis F V
  refine ⟨LinearMap.toMatrix (Pi.basisFun F _) b p.mulVecLin.rangeRestrict,
    LinearMap.toMatrix b (Pi.basisFun F _) V.subtype, ?_, ?_⟩
  · rw [← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_id b]
    congr 1
    refine LinearMap.ext fun ⟨_, x, rfl⟩ => Subtype.ext ?_
    show p *ᵥ p *ᵥ x = p *ᵥ x
    rw [mulVec_mulVec, h]
  · rw [← LinearMap.toMatrix_comp]; ext i j; simp
theorem idempotent_trace_equals_rank_toroidal_frame_construction {F : Type} [Field F] {n : ℕ} {p : sq_matrix n F} (h : p * p = p) : p.trace = p.rank := by
  obtain ⟨A, B, a, b⟩ := bounded_factorial_instance h
  exact (congrArg trace b).symm.trans (by rw [trace_mul_comm, a]; simp)
variable {D : data_bundle_almost_complex_lattice_automorphic}
theorem ad_L_anticommutes_with (x : vec_2 D.n ℂ) : (ad D.L ℂ x)ᵀ * transpose_relation D.L ℂ = -(transpose_relation D.L ℂ * ad D.L ℂ x) := matrix_bilinear_form_injective fun u v => by
  rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, ad_skew_orthogonality, neg_mulVec, dotProduct_neg, mulVec_mulVec]
theorem ad_trace_zero (x : vec_2 D.n ℂ) : (ad D.L ℂ x).trace = 0 := by
  have u := (M_nonsingular (R := ℂ) D.mem).isUnit
  have := congrArg (fun M => trace (M * (transpose_relation D.L ℂ)⁻¹)) (ad_L_anticommutes_with x)
  simp only [mul_nonsing_inv_cancel_right _ _ u, trace_transpose, neg_mul, trace_neg] at this
  rw [trace_mul_comm, nonsing_inv_mul_cancel_left _ _ u] at this
  linear_combination this / 2
theorem rank_equals_half_trace_of_square (D : data_bundle_almost_complex_lattice_automorphic) : (D.filter_add_step D.y₀).rank = good_dim D.L D.y₀ ∧ (D.pm D.y₀).trace = (D.filter_add_step D.y₀).rank := by
  have t := idempotent_trace_equals_rank_toroidal_frame_construction (group_action_analytic_solution.polynomial_data_structure.idempotent_padic_matrix_lie_algebra (D := D) D.mem)
  have z : (D.embed_right_real D.y₀).trace = 0 := ad_trace_zero _
  have c := D.mem.1
  have q : -ad D.L ℝ D.y₀ * ad D.L ℝ D.y₀ * ad D.L ℝ D.y₀ = ad D.L ℝ D.y₀ := by rw [neg_mul, neg_mul, ← pow_three', c, neg_neg]
  have r : (-ad D.L ℝ D.y₀ * ad D.L ℝ D.y₀).rank = (ad D.L ℝ D.y₀).rank :=
    (rank_mul_le_right _ _).antisymm ((congrArg rank q).ge.trans (rank_mul_le_left _ _))
  have s := idempotent_trace_equals_rank_toroidal_frame_construction (p := -ad D.L ℝ D.y₀ * ad D.L ℝ D.y₀) (by rw [← mul_assoc, mul_neg, q])
  have s' : (D.embed_right_real D.y₀ ^ 2).trace = -((ad D.L ℝ D.y₀).rank : ℂ) := by
    rw [r, neg_mul, trace_neg, neg_eq_iff_eq_neg] at s
    rw [data_bundle_almost_complex_lattice_automorphic.embed_right_real, group_action_analytic_solution.polynomial_data_structure.ad_map_eq, ← map_pow, sq, ← ofReal_natCast, ← ofReal_neg, ← s]
    simp [trace, Matrix.mul_apply]
  have p : (D.filter_add_step D.y₀).trace = 2⁻¹ * ((ad D.L ℝ D.y₀).rank : ℂ) := by
    rw [data_bundle_almost_complex_lattice_automorphic.filter_add_step, trace_neg, trace_smul, trace_add, trace_smul, z, s']; simp
  refine ⟨?_, by rw [← t, p, data_bundle_almost_complex_lattice_automorphic.pm, trace_smul, trace_sub, trace_smul, z, s']; simp⟩
  have : ((ad D.L ℝ D.y₀).rank : ℂ) = (2 * (D.filter_add_step D.y₀).rank : ℕ) := by push_cast; rw [← t, p]; ring
  rw [good_dim, Nat.cast_injective this]; omega
theorem exists_commute {e : sq_matrix D.n ℝ} (i_e_anticommutation : galois_descent_framework.idempotent_projection D e) (v : vec_2 D.n ℂ) (h : ad D.L ℂ v * D.embed_right_real D.y₀ = 0) : e.map ofReal *ᵥ v = 0 := by
  have c := ad_left_cubed_is_neg_self D.mem
  refine galois_descent_framework.adjoint_action_invariant_subspace.witt_ideal i_e_anticommutation galois_descent_framework.adjoint_action_invariant_subspace.y0_in_X_adjoint_action_invariant_subspace one_ne_zero (W := {v | ad D.L ℂ v * ad D.L ℂ (unit_conjugate D.y₀) = 0}) (fun Z w m => ?_) (fun w m => ?_) v h
  · have m : ad D.L ℂ w * ad D.L ℂ (unit_conjugate D.y₀) = 0 := m
    have k : ad D.L ℂ (unit_conjugate D.y₀) *ᵥ (unit_conjugate Z + ad D.L ℂ (unit_conjugate D.y₀) *ᵥ ad D.L ℂ (unit_conjugate D.y₀) *ᵥ unit_conjugate Z) = 0 := by
      rw [mulVec_add, group_action_analytic_solution.polynomial_data_structure.uniform_ball D.mem, add_neg_cancel]
    have e : ad D.L ℂ (unit_conjugate Z) *ᵥ w = ad D.L ℂ (unit_conjugate Z + ad D.L ℂ (unit_conjugate D.y₀) *ᵥ ad D.L ℂ (unit_conjugate D.y₀) *ᵥ unit_conjugate Z) *ᵥ w := by
      rw [ad_additive_adjoint_structure_constants, add_mulVec, ad_antisymmetric_simultaneous_diagonalization_lie (_ *ᵥ _) w, mulVec_mulVec, m]; simp
    replace k := congrArg (ad D.L ℂ) k
    rw [ad_antisymmetry_lie_algebra_adjoint_properties, ad_zero_simultaneous_diagonalization_lie, sub_eq_zero] at k
    show _ * _ = 0
    rw [e, ad_antisymmetry_lie_algebra_adjoint_properties, sub_mul, mul_assoc, m, mul_assoc, ← k, ← mul_assoc, m]; simp
  · have m : ad D.L ℂ w * ad D.L ℂ (unit_conjugate D.y₀) = 0 := m
    have m' : ad D.L ℂ (unit_conjugate D.y₀) * ad D.L ℂ w = 0 := by
      have := congrArg (·ᵀ * transpose_relation D.L ℂ) m
      simp only [transpose_mul, mul_assoc, ad_L_anticommutes_with, mul_neg, transpose_zero, zero_mul] at this
      rw [← mul_assoc, ad_L_anticommutes_with, neg_mul, neg_neg, mul_assoc] at this
      exact ((isUnit_iff_isUnit_det _).2 (M_nonsingular (R := ℂ) D.mem).isUnit).mul_right_eq_zero.1 this
    have : ad D.L ℂ (unit_conjugate D.y₀) *ᵥ w = 0 := ad_trivial_kernel D.mem (by rw [ad_antisymmetry_lie_algebra_adjoint_properties, m, m', sub_zero])
    simp [this]

theorem index_type_constructor (s0 : lie_algebra_diagonalization) (sq : standard_implies_polys) {N : ℕ} {A : Matrix (Fin N) (Fin D.n) ℂ} {B : Matrix (Fin D.n) (Fin N) ℂ} (ad_orthogonality : A * B = 1)
    (l : ∀ x, B * A * ad D.L ℂ x = ad D.L ℂ ((B * A) *ᵥ x) ∧ ad D.L ℂ x * (B * A) = ad D.L ℂ ((B * A) *ᵥ x))
    (kl : (B * A)ᵀ * transpose_relation D.L ℂ = transpose_relation D.L ℂ * (B * A)) (derivation_vanishes_on_k0 : ∀ x, power_bound_property D x ↔ (B * A) *ᵥ x = 0)
    (id : ∀ v, ad D.L ℂ v * D.embed_right_real D.y₀ = 0 → (B * A) *ᵥ v = 0) (eval_mv_poly_map : (B * A) *ᵥ unit_conjugate D.y₀ = unit_conjugate D.y₀) :
    ∃ (s : CoefficientData) (l : ℕ) (H : frobenius_lift_framework.graded_structure s.N l), ∃ ν 𝒬 E₀, approx_condition_A s H ν 𝒬 ∧ class_preserves_equivalence D s E₀ := by
  let c : Fin N → sq_matrix N ℂ := fun i => A * ad D.L ℂ (B *ᵥ Pi.single i 1) * B
  have ae : A * (B * A) = A := by rw [← Matrix.mul_assoc, ad_orthogonality, Matrix.one_mul]
  have prime_bound : B * A * B = B := by rw [Matrix.mul_assoc, ad_orthogonality, Matrix.mul_one]
  have hc : ∀ x, ad_equivariance c x = A * ad D.L ℂ (B *ᵥ x) * B := fun x => by
    have : B *ᵥ x = ∑ i, x i • B *ᵥ Pi.single i 1 := by
      ext j; simp [mulVec, dotProduct, mul_comm, Finset.sum_apply]
    rw [this, ad_finset_sum, Matrix.mul_sum, Matrix.sum_mul]; simp only [ad_smul_linear_bilinear_symplectic_bounds, Matrix.mul_smul, Matrix.smul_mul]; rfl
  have matrix_right_inverse : ∀ x, A * ad D.L ℂ x * B * A = A * ad D.L ℂ x := fun x => by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, (l x).2, ← (l x).1, ← Matrix.mul_assoc, ae]
  have matrix_left_inverse : ∀ x, ad_equivariance c (A *ᵥ x) = A * ad D.L ℂ x * B := fun x => by rw [hc, mulVec_mulVec, ← (l x).1, ← Matrix.mul_assoc, ae]
  have unit_shift_lemma : ∀ x (M : sq_matrix D.n ℂ), A * ad D.L ℂ x * B * (A * M * B) = A * (ad D.L ℂ x * M) * B := fun x M => by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, matrix_right_inverse, Matrix.mul_assoc A]
  have en : ∀ i k j, c i k j = (A *ᵥ ad D.L ℂ (B *ᵥ Pi.single i 1) *ᵥ B *ᵥ Pi.single j 1) k := fun i k j => by
    rw [mulVec_mulVec, mulVec_mulVec, mulVec_single_one]; rfl
  have recursive_sequence_def : ad D.L ℂ (-I • unit_conjugate D.y₀) = -I • D.embed_right_real D.y₀ := ad_smul_linear_bilinear_symplectic_bounds _ _
  have wronskian_growth_bound : ad_equivariance c (A *ᵥ (-I • unit_conjugate D.y₀)) ^ 3 = ad_equivariance c (A *ᵥ (-I • unit_conjugate D.y₀)) := by
    rw [matrix_left_inverse, pow_three, unit_shift_lemma, unit_shift_lemma, ← pow_three, recursive_sequence_def, smul_pow, data_bundle_almost_complex_lattice_automorphic.embed_right_real, ad_left_cubed_is_neg_self D.mem]
    congr 2; rw [smul_neg, ← neg_smul]; congr 1; rw [pow_three]; linear_combination I * I_mul_I
  obtain ⟨r, H, ν, g, st, unit_determinant_in_group, shifted_finsupp_construction, h_mu_property⟩ := s0 N c (A *ᵥ (-I • unit_conjugate D.y₀))
    ⟨fun i j k => by rw [en, en, ad_antisymmetric_simultaneous_diagonalization_lie, mulVec_neg]; rfl, fun i j => by
      rw [show ∑ k, c i k j • c k = ad_equivariance c _ from Finset.sum_congr rfl fun k _ => congrArg (· • c k) (en i k j), matrix_left_inverse, ad_antisymmetry_lie_algebra_adjoint_properties,
        unit_shift_lemma, unit_shift_lemma, Matrix.mul_sub, Matrix.sub_mul]⟩
    (fun d => by
      obtain ⟨x, x0, hx⟩ := exists_mulVec_eq_zero_iff.2 d
      have e : (of fun i j => (c i * c j).trace) = Bᵀ * transpose_relation D.L ℂ * B := by
        ext i j
        rw [of_apply, unit_shift_lemma, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc, (l _).2, mulVec_mulVec, prime_bound, ← ad_trace_bilinear_form,
          mulVec_mulVec, mulVec_single_one, mulVec_single_one, Matrix.mul_assoc]; rfl
      have := congrArg (Aᵀ *ᵥ ·) hx
      simp only [e, mulVec_mulVec, mulVec_zero] at this
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul, kl, Matrix.mul_assoc, prime_bound, ← mulVec_mulVec] at this
      have := congrArg (A *ᵥ ·) (eq_zero_of_mulVec_eq_zero (M_nonsingular D.mem) this)
      exact x0 (by simpa [ad_orthogonality] using this)) wronskian_growth_bound
    (fun z hz => by
      rw [matrix_left_inverse, hc, unit_shift_lemma] at hz
      have := congrArg (B * · * A) hz
      simp only [Matrix.mul_zero, Matrix.zero_mul] at this
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, (l _).1, mulVec_mulVec, prime_bound, Matrix.mul_assoc, Matrix.mul_assoc,
        (l _).2, mulVec_smul, eval_mv_poly_map, recursive_sequence_def, Matrix.mul_smul, smul_eq_zero_iff_right (neg_ne_zero.2 I_ne_zero)] at this
      have := congrArg (A *ᵥ ·) (id _ this)
      simpa [ad_orthogonality, prime_bound, ae] using this)
  obtain ⟨𝒬, inv_apply_2⟩ := sq N r H st
  have d3 : ∀ i, -(H.wt i ⬝ᵥ ν) = -1 ∨ -(H.wt i ⬝ᵥ ν) = 0 ∨ -(H.wt i ⬝ᵥ ν) = 1 := fun i => by
    have := congrArg (g * ·) wronskian_growth_bound
    simp only [pow_three] at this
    rw [← mul_assoc, h_mu_property, mul_assoc, ← mul_assoc g, h_mu_property, mul_assoc, h_mu_property, ← mul_assoc, ← mul_assoc, unit_determinant_in_group.mul_left_inj,
      diagonal_mul_diagonal, diagonal_mul_diagonal] at this
    have := congrFun (diagonal_injective this) i
    generalize -(H.wt i ⬝ᵥ ν) = d at this ⊢
    have e : (d + 1) * d * (d - 1) = 0 := by
      have : d * d * d = d := by exact_mod_cast this
      linear_combination this
    simp only [mul_eq_zero] at e; omega
  let w : Fin N → Fin 3 := fun i => ⟨(1 - H.wt i ⬝ᵥ ν).toNat, by have := d3 i; omega⟩
  have hw : ∀ i, ((w i : ℕ) : ℤ) = 1 - H.wt i ⬝ᵥ ν := fun i => Int.toNat_of_nonneg (by have := d3 i; omega)
  let s : CoefficientData := ⟨N, H.L, w, fun a b c h => by
    have := congrArg (· ⬝ᵥ ν) (H.to_onnf_abbrev a b c h)
    simp only [add_dotProduct] at this
    have := hw a; have := hw b; have := hw c; omega, _, (Fintype.equivFin _).symm⟩
  have gi : g * A * (B * g⁻¹) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc A, ad_orthogonality, Matrix.one_mul, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 unit_determinant_in_group)]
  have pair_relation_preserves_integrality : B * g⁻¹ * (g * A) = B * A := by
    rw [Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 unit_determinant_in_group)]
  have to_onnf_abbrev : g * A * (-I • D.embed_right_real D.y₀) = (diagonal fun a => ((w a : ℕ) : ℂ) - 1) * (g * A) := by
    rw [Matrix.mul_assoc, ← recursive_sequence_def, ← matrix_right_inverse, ← matrix_left_inverse, ← Matrix.mul_assoc, h_mu_property, Matrix.mul_assoc]
    congr 2; funext a
    have := congrArg (Int.cast : ℤ → ℂ) (hw a)
    push_cast at this ⊢
    rw [this]; ring
  have g1 : ∀ a, (g * A) a ᵥ* D.embed_right_real D.y₀ = (I * (((w a : ℕ) : ℂ) - 1)) • (g * A) a := fun a => funext fun k => by
    have := congrFun (congrFun to_onnf_abbrev a) k
    rw [Matrix.mul_smul, diagonal_mul] at this
    have e : -I * ((g * A) a ᵥ* D.embed_right_real D.y₀) k = _ := this
    rw [Pi.smul_apply, smul_eq_mul]
    linear_combination I * e + ((g * A) a ᵥ* D.embed_right_real D.y₀) k * I_mul_I
  have g2 : ∀ a, (g * A) a ᵥ* D.filter_add_step D.y₀ = (if w a = 2 then (1 : ℂ) else 0) • (g * A) a ∧
      (g * A) a ᵥ* D.pm D.y₀ = (if w a = 0 then (1 : ℂ) else 0) • (g * A) a := fun a => by
    simp only [data_bundle_almost_complex_lattice_automorphic.filter_add_step, data_bundle_almost_complex_lattice_automorphic.pm, Matrix.vecMul_neg, vecMul_smul, vecMul_add, vecMul_sub, pow_two, ← vecMul_vecMul, g1, smul_vecMul, smul_smul,
      ← add_smul, ← sub_smul, ← neg_smul]
    generalize w a = t
    constructor <;> congr 1 <;> fin_cases t <;> simp <;> norm_num
  have idempotent_commutes_with_a : B * A * D.embed_right_real D.y₀ = D.embed_right_real D.y₀ := by rw [data_bundle_almost_complex_lattice_automorphic.embed_right_real, (l _).1, eval_mv_poly_map]
  have m1 : (Fintype.card {a // w a = 0}) = (D.filter_add_step D.y₀).rank := by
    have e : g * A * D.pm D.y₀ = (diagonal fun a => if w a = 0 then (1 : ℂ) else 0) * (g * A) := by
      ext a k; rw [diagonal_mul]; exact congrFun (g2 a).2 k
    have := congrArg (fun M => trace (B * g⁻¹ * M)) e
    rw [← Matrix.mul_assoc, pair_relation_preserves_integrality, trace_mul_comm (B * g⁻¹), Matrix.mul_assoc (diagonal _), gi, Matrix.mul_one, data_bundle_almost_complex_lattice_automorphic.pm, mul_smul_comm,
      mul_sub, mul_smul_comm, pow_two, ← mul_assoc, idempotent_commutes_with_a, ← pow_two, ← data_bundle_almost_complex_lattice_automorphic.pm, (rank_equals_half_trace_of_square D).2, trace_diagonal, Finset.sum_boole] at this
    rw [Fintype.card_subtype]; exact_mod_cast this.symm
  refine ⟨s, r, H, ν, 𝒬, g * A, ⟨⟨rfl, st, hw⟩, inv_apply_2⟩, m1.trans (rank_equals_half_trace_of_square D).1, ⟨?_, fun x => ?_, fun x => ?_, ?_, fun a => ⟨fun h => ?_, fun h => ?_⟩⟩, to_onnf_abbrev⟩
  · exact (rank_le_height _).antisymm (by simpa [gi] using rank_mul_le_left (g * A) (B * g⁻¹))
  · show g * A * _ = ad H.L ℂ ((g * A) *ᵥ x) * (g * A)
    rw [Matrix.mul_assoc, ← matrix_right_inverse, ← matrix_left_inverse, ← Matrix.mul_assoc, shifted_finsupp_construction, mulVec_mulVec, Matrix.mul_assoc]
  · refine .trans ⟨fun h => ?_, fun h => ?_⟩ (derivation_vanishes_on_k0 x).symm
    · have h : (g * A) *ᵥ x = 0 := h
      rw [← pair_relation_preserves_integrality, ← mulVec_mulVec, h, mulVec_zero]
    · show (g * A) *ᵥ x = 0
      rw [← ae, ← Matrix.mul_assoc, ← mulVec_mulVec, h, mulVec_zero]
  · have e : B * g⁻¹ * (g * A * D.filter_add_step D.y₀) = D.filter_add_step D.y₀ := by
      rw [← Matrix.mul_assoc, pair_relation_preserves_integrality, data_bundle_almost_complex_lattice_automorphic.filter_add_step, mul_neg, mul_smul_comm, mul_add, mul_smul_comm, pow_two, ← mul_assoc, idempotent_commutes_with_a]
    exact ((rank_mul_le_right _ _).antisymm ((congrArg rank e).ge.trans (rank_mul_le_right _ _))).trans m1.symm
  · exact (g2 a).1.trans (by rw [ite_eq_right h, zero_smul])
  · exact (g2 a).2.trans (by rw [ite_eq_left h, one_smul])

theorem regular_p_divisibility_factorization (s0 : lie_algebra_diagonalization) (sq : standard_implies_polys) : frame_existence_statement_frame_derivation_lift := fun D => by
  obtain ⟨e, i_e_anticommutation⟩ := galois_descent_framework.adjoint_action_invariant_subspace.ex D
  have E := galois_descent_framework.adjoint_action_invariant_subspace.central_idempotent_axioms_conclusion D e i_e_anticommutation
  have exp_decay_factor : e.map ofReal * e.map ofReal = e.map ofReal := by
    have := congrArg ofRealHom.mapMatrix E.1
    rwa [map_mul] at this
  obtain ⟨A, B, ad_orthogonality, mul_e2_eq_self⟩ := bounded_factorial_instance exp_decay_factor
  refine index_type_constructor s0 sq ad_orthogonality (by rw [mul_e2_eq_self]; exact E.2.1) (by rw [mul_e2_eq_self]; exact (galois_descent_framework.adjoint_action_invariant_subspace.c_i_in_E i_e_anticommutation).transpose_relation) (fun x => ?_) (by rw [mul_e2_eq_self]; exact exists_commute i_e_anticommutation)
    (by rw [mul_e2_eq_self]; exact galois_descent_framework.adjoint_action_invariant_subspace.e_fixes_tangent_vector i_e_anticommutation galois_descent_framework.adjoint_action_invariant_subspace.y0_in_X_adjoint_action_invariant_subspace)
  rw [mul_e2_eq_self]
  refine ⟨fun h => galois_descent_framework.adjoint_action_invariant_subspace.witt_ideal i_e_anticommutation galois_descent_framework.adjoint_action_invariant_subspace.y0_in_X_adjoint_action_invariant_subspace (neg_ne_zero.2 I_ne_zero) galois_descent_framework.adjoint_action_invariant_subspace.invariant_subspace_closed_under_ad
    (fun w m => m.self_of_nhdsWithin galois_descent_framework.adjoint_action_invariant_subspace.y0_in_X_adjoint_action_invariant_subspace) x (eventually_mem_nhdsWithin.mono fun z m => by
      simp [show ad D.L ℂ (unit_conjugate z) *ᵥ x = 0 from h z m]), fun h y hy => ?_⟩
  rw [data_bundle_almost_complex_lattice_automorphic.embed_right_real, ← galois_descent_framework.adjoint_action_invariant_subspace.e_fixes_tangent_vector i_e_anticommutation hy, ← (E.2.1 _).2, ← mulVec_mulVec, h, mulVec_zero]

end almost_complex_lattice_automorphic.evaluation_subspace.ackermann_dominating_class
