import Proofs.eigenvalue_integer_matrix
import Proofs.tau_matrix_decomposition

set_option autoImplicit false
noncomputable section
namespace complex_torus_lattice.P.root_coefficient_relations
open Matrix almost_complex_lattice_automorphic almost_complex_lattice_automorphic.FiniteDimAlgebraicClosure.matrix_eigenvalue_lattice almost_complex_lattice_automorphic.transfer_structure_congruence.height_bounds_and_bounded_generators Polynomial
open bilinear_form_shift_operator (int_matrix_to_rat_bilinear_form_shift_operator)

abbrev int_matrix_to_real_approximation_roots_threshold {ι : Type} (a : Matrix ι ι ℤ) : Matrix ι ι ℝ := a.map Int.cast

theorem psi_bot_comap {n R : ℕ} (g : approximation_growth_bounds.growth_param_conditions R) (l : n ≤ R) : ∃ c ≤ approximation_growth_bounds.E 1 R, power_bound_property n c := by
  obtain ⟨c, lc, H⟩ := bilinear_form_shift_operator.Z.submodule_diophantine_bound_matrix_diophantine_approximation (Fin n) R g ((Fintype.card_fin n).trans_le l)
  refine ⟨c, lc, fun W X ⟨S, b, e⟩ x hx => ?_⟩
  have t : ∀ (A : sq_matrix n ℚ) s, (A * diagonal s).trace = A.diag ⬝ᵥ s := fun A s => by simp [trace, dotProduct]
  have := (H (Submodule.span ℚ ((fun s => diagonal (mv_poly_zero_coeff s)) '' S)) X X.cast_nonneg (Submodule.span_mono (by
    rintro _ ⟨s, m, rfl⟩
    refine ⟨Submodule.subset_span ⟨s, m, rfl⟩, diagonal s, (diagonal_map Int.cast_zero).symm, fun i j => ?_⟩
    rw [diagonal_apply]
    split_ifs
    · exact_mod_cast b s m i
    · simp))).1 (show diagonal x ∈ bilinear_form_shift_operator.via_tendsto _ from fun _ => bilinear_form_shift_operator.Z.trace_zero_on_span (by
      rintro _ ⟨s, m, rfl⟩
      rw [t, diag_diagonal]
      exact (e x).1 hx s m))
  rw [← diag_diagonal x]
  refine Submodule.mem_comap.1 ((Submodule.span_le (p := Submodule.comap (diagLinearMap _ ℚ ℚ) _)).2 ?_ this)
  rintro _ ⟨m, z, rfl, b'⟩
  exact Submodule.subset_span ⟨(e _).2 fun s k => (t (int_matrix_to_rat_bilinear_form_shift_operator z) (mv_poly_zero_coeff s)).symm.trans (m _ (Submodule.subset_span ⟨s, k, rfl⟩)), z.diag, rfl,
    fun i => by exact_mod_cast b' i i⟩

def poly_roots_set (m x : ℕ) (t : ℝ) : Prop := ∃ (q : ℤ[X]) (τ : Fin m → ℂ), (q.Monic ∧ q.natDegree ≤ 1 + m) ∧ (∀ μ : ℂ, aeval μ q = 0 → μ.re = 0 ∧ ‖μ‖ ≤ (m * x : ℕ)) ∧
  (∀ k, aeval (τ k) q = 0) ∧ ∑ k, τ k = Complex.I / 2 * t

theorem nonzero_tuple_evaluation {m x : ℕ} {J Q : sq_matrix m ℝ} {B : sq_matrix m ℤ} (j : J * J = -1) (c : J * int_matrix_to_real_approximation_roots_threshold B = int_matrix_to_real_approximation_roots_threshold B * J) (p : Q.PosDef) (s : (int_matrix_to_real_approximation_roots_threshold B)ᵀ * Q = -(Q * int_matrix_to_real_approximation_roots_threshold B))
    (b : ∀ i j, |B i j| ≤ x) : poly_roots_set m x (J * int_matrix_to_real_approximation_roots_threshold B).trace := by
  let f : sq_matrix m ℝ →+* sq_matrix m ℂ := Complex.ofRealHom.mapMatrix
  have e : f (int_matrix_to_real_approximation_roots_threshold B) = B.map (algebraMap ℤ ℂ) := Matrix.ext fun _ _ => by simp [f]
  have fin_measurable : ∀ A, (f A).trace = (A.trace : ℝ) := fun A => by simp [f, trace]
  have j' : f J * f J = -1 := by rw [← map_mul, j, map_neg, map_one]
  have c' : Commute (f J) (f (int_matrix_to_real_approximation_roots_threshold B)) := Commute.map c f
  obtain ⟨τ, t1, t2⟩ := lie_tangent_space (e := (1 / 2 : ℂ) • (1 + Complex.I • f J)) (B := f (int_matrix_to_real_approximation_roots_threshold B)) (by
    have : Complex.I • f J * Complex.I • f J = 1 := by rw [smul_mul_smul_comm, j', Complex.I_mul_I, neg_smul_neg, one_smul]
    generalize Complex.I • f J = K at this
    simp only [smul_mul_assoc, mul_smul_comm, add_mul, mul_add, one_mul, mul_one, this]
    module) (((Commute.one_left _).add_left (c'.smul_left _)).smul_left _)
  have r : ∀ μ : ℂ, aeval μ (X * B.charpoly) = 0 → μ.re = 0 ∧ ‖μ‖ ≤ (m * x : ℕ) := fun μ z => by
    simp only [map_mul, aeval_X, mul_eq_zero, ← eigenvalue_int_matrix_iff_charpoly_aeval] at z
    rcases z with rfl | z
    exacts [⟨rfl, norm_zero.trans_le (Nat.cast_nonneg _)⟩, ⟨skew_adjoint_eigenvalue_imaginary p s (show set_indicator_representation (f (int_matrix_to_real_approximation_roots_threshold B)) μ from e ▸ z), ev_ratio_norm_bound b z⟩]
  have z : ∀ k, aeval (τ k) (X * B.charpoly) = 0 := fun k => by
    simp only [map_mul, aeval_X, mul_eq_zero, ← eigenvalue_int_matrix_iff_charpoly_aeval, ← e]
    exact t2 k
  refine ⟨_, τ, ⟨monic_X.mul (charpoly_monic _), natDegree_mul_le.trans (add_le_add natDegree_X_le (by simp))⟩, r, z, Complex.ext ?_ ?_⟩
  · simp [fun k => (r _ (z k)).1]
  · rw [← t1, smul_mul_assoc, add_mul, one_mul, smul_mul_assoc, ← map_mul, trace_smul, trace_add, trace_smul, fin_measurable, fin_measurable]
    simp

variable {ι : Type}
theorem one_2 [Fintype ι] [DecidableEq ι] {m x : ℕ} (e : Fin m ≃ ι) {J Q : Matrix ι ι ℝ} {B : Matrix ι ι ℤ} (j : J * J = -1) (c : J * int_matrix_to_real_approximation_roots_threshold B = int_matrix_to_real_approximation_roots_threshold B * J) (p : Q.PosDef)
    (s : (int_matrix_to_real_approximation_roots_threshold B)ᵀ * Q = -(Q * int_matrix_to_real_approximation_roots_threshold B)) (b : ∀ i j, |B i j| ≤ x) : poly_roots_set m x (J * int_matrix_to_real_approximation_roots_threshold B).trace := by
  have z : int_matrix_to_real_approximation_roots_threshold (B.submatrix e e) = (int_matrix_to_real_approximation_roots_threshold B).submatrix e e := rfl
  have := nonzero_tuple_evaluation (J := J.submatrix e e) (Q := Q.submatrix e e) (B := B.submatrix e e) (by rw [submatrix_mul_equiv, j, ← submatrix_one_equiv e]; rfl)
    (by rw [z, submatrix_mul_equiv, submatrix_mul_equiv, c]) (p.submatrix e.injective)
    (by rw [z, transpose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv, s]; rfl) fun i j => b _ _
  rw [z, submatrix_mul_equiv] at this
  rwa [show ((J * int_matrix_to_real_approximation_roots_threshold B).submatrix e e).trace = (J * int_matrix_to_real_approximation_roots_threshold B).trace from e.sum_comp (J * int_matrix_to_real_approximation_roots_threshold B).diag] at this

def max_valuation {n : ℕ} (ε : ι × ι ≃ Fin n) : vec_2 n ℚ →ₗ[ℚ] Matrix ι ι ℚ := ⟨⟨fun v => of fun a b => v (ε (a, b)), fun _ _ => rfl⟩, fun _ _ => rfl⟩
theorem matrix_from_vector_apply {n : ℕ} (ε : ι × ι ≃ Fin n) (v : vec_2 n ℚ) (a b : ι) : max_valuation ε v a b = v (ε (a, b)) := rfl

theorem bound_span {n x : ℕ} (ε : ι × ι ≃ Fin n) {V : Submodule ℚ (Matrix ι ι ℚ)} (h : bilinear_form_shift_operator.choice_admissibility (V : Set (Matrix ι ι ℚ)) x) : transfer_structure_congruence.bounded_rational_submodule (V.comap (max_valuation ε)) x := fun v ratio_le_sum_cross => by
  obtain ⟨w, hw, e⟩ := (Submodule.span_le (p := (Submodule.span ℚ {v ∈ V.comap (max_valuation ε) | ∃ a, v = mv_poly_zero_coeff a ∧ ∀ i, |a i| ≤ x}).map (max_valuation ε))).2 (by
    rintro _ ⟨m, z, rfl, b⟩
    have e : max_valuation ε (mv_poly_zero_coeff fun k => z (ε.symm k).1 (ε.symm k).2) = int_matrix_to_rat_bilinear_form_shift_operator z := Matrix.ext fun a b => by simp [matrix_from_vector_apply, mv_poly_zero_coeff, int_matrix_to_rat_bilinear_form_shift_operator]
    exact ⟨_, Submodule.subset_span ⟨Submodule.mem_comap.2 (e ▸ m), _, rfl, fun i => by exact_mod_cast b _ _⟩, e⟩) (h ratio_le_sum_cross)
  rwa [show v = w from funext fun k => by obtain ⟨⟨a, b⟩, rfl⟩ := ε.surjective k; exact (congrFun (congrFun e a) b).symm]

theorem bounded_cover_monotone {n x y : ℕ} (ε : ι × ι ≃ Fin n) {V : Submodule ℚ (Matrix ι ι ℚ)} (h : transfer_structure_congruence.bounded_rational_submodule (V.comap (max_valuation ε)) x) (l : x ≤ y) : bilinear_form_shift_operator.choice_admissibility (V : Set (Matrix ι ι ℚ)) y := fun z hz => by
  obtain ⟨v, rfl⟩ : ∃ v, max_valuation ε v = z := ⟨fun k => z (ε.symm k).1 (ε.symm k).2, Matrix.ext fun a b => by simp [matrix_from_vector_apply]⟩
  refine Submodule.mem_comap.1 (is_unit_of_is_unit_submodule h (fun a m b => ?_) hz)
  exact Submodule.subset_span ⟨m, of fun i j => a (ε (i, j)), rfl, fun i j => by exact_mod_cast (b _).trans (Int.ofNat_le.2 l)⟩

theorem le_of_le_default (n m c x : ℕ) : n * (((1 + m) ^ (n * m) * (m * (m * x)) ^ 2 + 2) ^ c * x) ≤ (x + 2) ^ (n + (((1 + m) ^ (n * m) * m ^ 4 + 2) * c + 1)) := by
  have a : ∀ k, k < (x + 2) ^ k := fun k => Nat.lt_pow_self (by omega)
  rw [pow_add (x + 2), pow_succ (x + 2), pow_mul (x + 2)]
  refine Nat.mul_le_mul (a n).le (Nat.mul_le_mul (Nat.pow_le_pow_left ?_ c) (by omega))
  rw [show (1 + m) ^ (n * m) * (m * (m * x)) ^ 2 = (1 + m) ^ (n * m) * m ^ 4 * x ^ 2 by ring, pow_add (x + 2)]
  generalize (1 + m) ^ (n * m) * m ^ 4 = K
  exact le_trans (show _ ≤ (K + 1) * (x + 2) ^ 2 by nlinarith [Nat.zero_le (K * x), Nat.zero_le (x ^ 2)]) (Nat.mul_le_mul_right ((x + 2) ^ 2) (a K))

open matrix_quadratic_form_bounds approximation_growth_bounds in
theorem from_avg (h R x : ℕ) (τ : valuation_ring_structure h) (U : Submodule ℚ (real_matrix h ℚ)) (sigma_tendsto_at_top : approximation_growth_bounds.growth_param_conditions R) (hR : 4 * h ≤ R) (hτ : τ ∈ symm_implies h)
    (hU : ∀ z ∈ U, subring_second_projection_condition z ∧ cast_to_complex τ * toR z = toR z * cast_to_complex τ) (hs : bilinear_form_shift_operator.choice_admissibility (U : Set (real_matrix h ℚ)) x) :
    bilinear_form_shift_operator.choice_admissibility {z | z ∈ U ∧ (cast_to_complex τ * toR z).trace = 0} ((x + 2) ^ E 5 R : ℕ) := by
  obtain ⟨aeval_ring_hom_transcendence_composite_result, j_cusp_form_discriminant_decay, h_main_implication, -⟩ := (period_domain_axiom_holds_matrix_quadratic_form_bounds h).1 τ hτ
  obtain ⟨m, hm, ⟨e⟩⟩ : ∃ m ≤ R, Nonempty (Fin m ≃ fin_g_coproduct h) := ⟨h + h, by omega, ⟨finSumFinEquiv.symm⟩⟩
  let ε : fin_g_coproduct h × fin_g_coproduct h ≃ Fin (m * m) := (e.prodCongr e).symm.trans finProdFinEquiv
  obtain ⟨c, lc, unit_ball_embedding⟩ := psi_bot_comap (n := m * m) (sigma_tendsto_at_top.E 1) (le_one_of_le_enum sigma_tendsto_at_top (.mul (.le_of_le_R hm) (.le_of_le_R hm)))
  rw [E_add_cancel] at lc
  obtain ⟨A, a1, a2, a3⟩ := fg_implies_finite_span (bound_span ε hs)
  let l : real_matrix h ℚ →ₗ[ℚ] ℝ := AddMonoidHom.toRatLinearMap (AddMonoidHom.mk' (fun z => (cast_to_complex τ * toR z).trace) fun a b => by
    rw [← trace_add, ← mul_add]; congr 2; ext; simp [toR])
  have r : ∀ j, poly_roots_set m x (l (max_valuation ε (mv_poly_zero_coeff (A j)))) := fun j => by
    have z : toR (max_valuation ε (mv_poly_zero_coeff (A j))) = int_matrix_to_real_approximation_roots_threshold (of fun a b => A j (ε (a, b))) := Matrix.ext fun a b => by simp [toR, matrix_from_vector_apply, mv_poly_zero_coeff]
    obtain ⟨u1, primrec_snd_unpair⟩ := hU _ (a2 j)
    have witt_vector_generator_root_height_bounds_3_2 : subring_second_projection_condition (toR (max_valuation ε (mv_poly_zero_coeff (A j)))) := by
      have := congrArg (Rat.castHom ℝ).mapMatrix u1
      rw [map_add, map_mul, map_mul, map_zero, show (Rat.castHom ℝ).mapMatrix (J (Fin h) ℚ) = J (Fin h) ℝ by simp [J, fromBlocks_map, Matrix.map_neg]] at this
      exact this
    change poly_roots_set m x (cast_to_complex τ * toR _).trace
    rw [z] at primrec_snd_unpair witt_vector_generator_root_height_bounds_3_2 ⊢
    refine one_2 e aeval_ring_hom_transcendence_composite_result primrec_snd_unpair h_main_implication ?_ fun _ _ => a1 _ _
    rw [subring_second_projection_condition] at witt_vector_generator_root_height_bounds_3_2
    rw [matrix_quadratic_form_bounds.neg_j_times_tau]
    linear_combination (norm := noncomm_ring) -(witt_vector_generator_root_height_bounds_3_2 * cast_to_complex τ) - J (Fin h) ℝ * primrec_snd_unpair
  choose q t field_extension_valuation_closure existence_of_t_and_pi ev_negation_identity existence_of_z_v_t_pi using r
  obtain ⟨G, g1, g2⟩ := almost_complex_lattice_automorphic.FiniteDimAlgebraicClosure.matrix_eigenvalue_lattice.rel q field_extension_valuation_closure existence_of_t_and_pi (fun p => t p.1 p.2) fun p => ev_negation_identity p.1 p.2
  rw [Fintype.card_fin] at g1
  have hm' := hm.trans (E_geq_R_monotone_lower_bound 2 R)
  refine bounded_cover_monotone (V := U ⊓ LinearMap.ker l) ε (almost_complex_lattice_automorphic.FiniteDimAlgebraicClosure.matrix_eigenvalue_lattice.sub_2 unit_ball_embedding _ A G x _ a1 g1 (fun v ratio_le_sum_cross => (a3 v).1 ratio_le_sum_cross.1) fun s => ?_) ((le_of_le_default _ m c x).trans
    (Nat.pow_le_pow_right (by omega) (up (hensel_derivative_val_one_factorization (k := 2) sigma_tendsto_at_top (.add (.mul (.le_of_le_R hm') (.le_of_le_R hm')) (.add (.mul (.add (.mul (.pow (.add .le_of_le_default (.le_of_le_R hm'))
      (.mul (.mul (.le_of_le_R hm') (.le_of_le_R hm')) (.le_of_le_R hm'))) (.pow (.le_of_le_R hm') .le_of_le_default)) .le_of_le_default) (.le_of_le_R lc)) .le_of_le_default))))))
  rw [← g2]
  have : ∑ j, s j • ∑ k, t j k = Complex.I / 2 * (l (max_valuation ε (s ᵥ* bilinear_form_shift_operator.int_matrix_to_rat_bilinear_form_shift_operator A)) : ℝ) := by
    simp only [value_group_invariant_under_reindexing, map_sum, map_smul, existence_of_z_v_t_pi, Rat.smul_def]
    push_cast
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [this, mul_eq_zero, or_iff_right (by simp), Complex.ofReal_eq_zero]
  exact and_iff_right ((a3 _).2 ⟨s, rfl⟩)

end complex_torus_lattice.P.root_coefficient_relations
