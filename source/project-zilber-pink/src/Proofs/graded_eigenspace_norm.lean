import Proofs.rational_matrix_cast
import Proofs.automorphic_transfer_hypotheses_3
import Proofs.separation_minimal_condition

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace automorphic_transfer_framework.analytic_path_structure
open Matrix Complex almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L automorphic_transfer_framework.S Set Filter Topology
open theta_series_lie_algebra (exp_decay_factor real_cast_bound_at_level)

theorem summable_power_series_limit {ι : Type} {z : ι → ℂ} (hz : Summable fun i => ‖z i‖) (b : ∀ i, ‖z i‖ ≤ 1) :
    (∀ j N, Summable fun i => z i ^ (j + 1) * ((1 + z i) / 2) ^ N) ∧ Tendsto (fun N => ∑' i, z i ^ (0 + 1) * ((1 + z i) / 2) ^ N)
      atTop (𝓝 (∑' i, ((if z i = 1 then 1 else 0 : ℝ) : ℂ))) := by
  have c : ∀ i, z i ≠ 1 → ‖(1 + z i) / 2‖ < 1 := fun i e => by
    have := norm_combo_lt_of_ne (norm_one (α := ℂ)).le (b i) e.symm one_half_pos one_half_pos (add_halves 1)
    rwa [show (1 + z i) / 2 = (1 / 2 : ℝ) • (1 : ℂ) + (1 / 2 : ℝ) • z i by simp; ring]
  have k : ∀ j N i, ‖z i ^ (j + 1) * ((1 + z i) / 2) ^ N‖ ≤ ‖z i‖ := fun j N i => by
    rw [norm_mul, norm_pow, norm_pow, pow_succ', mul_assoc]
    refine mul_le_of_le_one_right (norm_nonneg _) (mul_le_one₀ (pow_le_one₀ (norm_nonneg _) (b i)) (by positivity)
      (pow_le_one₀ (norm_nonneg _) ?_))
    by_cases e : z i = 1
    · simp [e]
    · exact (c i e).le
  refine ⟨fun j N => hz.of_norm_bounded (k j N), tendsto_tsum_of_dominated_convergence hz (fun i => ?_) (.of_forall (k 0))⟩
  split_ifs with e
  · simp [e]
  · simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (c i e)).const_mul (z i)
theorem summable_lower_bound_finite {ι : Type} {z : ι → ℝ} (hz : Summable z) {r : ℝ} (h : 0 < r) : {i | r ≤ z i}.Finite :=
  Set.Finite.subset (hz.tendsto_cofinite_zero.eventually_lt_const h) fun i (u : r ≤ z i) (v : z i < r) => v.not_ge u
theorem dominant_term_zero {ι κ : Type} {z : ι → ℂ} {z' : κ → ℂ} (hz : Summable fun i => ‖z i‖) (hz' : Summable fun i => ‖z' i‖)
    (h : ∀ j, ∑' i, z i ^ (j + 1) = ∑' i, z' i ^ (j + 1)) (i : ι) (hi : ∀ k, ‖z' k‖ < ‖z i‖) : z i = 0 := by_contra fun c => by
  obtain ⟨m, m1, double_poly_map⟩ := exists_max_image _ (fun i => ‖z i‖) (summable_lower_bound_finite hz (norm_pos_iff.2 c)) ⟨i, le_refl ‖z i‖⟩
  have p := (norm_pos_iff.2 c).trans_le m1
  have s : ∀ {ι : Type} {w : ι → ℂ}, (Summable fun i => ‖w i‖) → Summable fun i => ‖w i / z m‖ := fun u => by
    simpa only [norm_div] using u.div_const _
  have b : ∀ k, ‖z' k / z m‖ < 1 := fun k => by rw [norm_div, div_lt_one p]; exact (hi k).trans_le m1
  obtain ⟨a1, a2⟩ := summable_power_series_limit (s hz) fun k => by
    rw [norm_div, div_le_one p]; exact (le_total ‖z i‖ ‖z k‖).elim (double_poly_map k) fun u => u.trans m1
  obtain ⟨bound_iterated, k_leq_R_bound⟩ := summable_power_series_limit (s hz') fun k => (b k).le
  have e : ∀ N j, ∑' i, (z i / z m) ^ (j + 1) * ((1 + z i / z m) / 2) ^ N = ∑' i, (z' i / z m) ^ (j + 1) * ((1 + z' i / z m) / 2) ^ N := by
    intro N
    induction N with
    | zero => intro j; simp only [pow_zero, mul_one, div_pow, tsum_div_const, h]
    | succ N ih =>
      intro j
      have r : ∀ x : ℂ, x ^ (j + 1) * ((1 + x) / 2) ^ (N + 1) = (x ^ (j + 1) * ((1 + x) / 2) ^ N + x ^ (j + 1 + 1) * ((1 + x) / 2) ^ N) / 2 :=
        fun x => by ring
      simp only [r, tsum_div_const, (a1 j N).tsum_add (a1 (j + 1) N), (bound_iterated j N).tsum_add (bound_iterated (j + 1) N), ih]
  have := tendsto_nhds_unique (a2.congr fun N => e N 0) k_leq_R_bound
  rw [tsum_congr fun k => congrArg ofReal (if_neg fun q : z' k / z m = 1 => (b k).ne (by rw [q, norm_one])), ← ofReal_tsum, ← ofReal_tsum,
    tsum_zero, ofReal_inj] at this
  refine (Summable.tsum_pos ((s hz).of_nonneg_of_le (fun _ => by positivity) fun k => ?_) (fun _ => by positivity) m ?_).ne' this
  · split_ifs with q
    · rw [q, norm_one]
    · exact norm_nonneg _
  · rw [if_pos (div_self (norm_pos_iff.1 p))]; exact one_pos
theorem adic_cover_finite_subcover {H : Type} [Group H] (Γ : Subgroup H) {T : Set H} (hT : T.Finite) :
    ∃ M : ℕ, 0 < M ∧ ∀ ν : H, (∀ j : ℕ, ∃ t ∈ T, t⁻¹ * ν ^ j ∈ Γ) → ν ^ M ∈ Γ := by
  refine ⟨hT.toFinset.card.factorial, Nat.factorial_pos _, fun ν h => ?_⟩
  choose t t1 t2 using h
  obtain ⟨i, u, j, v, ne, e⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := Finset.range (hT.toFinset.card + 1))
    (t := hT.toFinset) (by simp) (f := t) fun j _ => hT.mem_toFinset.2 (t1 j)
  wlog l : i < j generalizing i j
  · exact this j v i u ne.symm e.symm (by omega)
  obtain ⟨c, hc⟩ := Nat.dvd_factorial (Nat.sub_pos_of_lt l) (show j - i ≤ hT.toFinset.card by have := Finset.mem_range.1 v; omega)
  rw [hc, pow_mul]
  refine pow_mem ?_ c
  have := mul_mem (inv_mem (t2 i)) (t2 j)
  rwa [e, _root_.mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left, ← Nat.add_sub_cancel' l.le, pow_add, inv_mul_cancel_left] at this

variable {n : ℕ} {D : theta_structure_torus_fourier_theta_series n} {μ₀ μ μ' : vec_2 n ℂ}
theorem add_mul_single_index_vector_analyticity (x y : ℂ) : exp_decay_factor (x + y) = exp_decay_factor x * exp_decay_factor y := by rw [exp_decay_factor, mul_add, exp_add]; rfl
theorem ne_zero_graded_complex_eigenspace (x : ℂ) : exp_decay_factor x ≠ 0 := exp_ne_zero _
theorem norm_graded_complex_eigenspace (x : ℂ) : ‖exp_decay_factor x‖ = Real.exp (-(2 * Real.pi * x.im)) := by simp [exp_decay_factor, norm_exp]
theorem additive_graded_complex_eigenspace (χ χ' : vec_2 n ℚ) : bounded_of_le ℂ (χ + χ') = bounded_of_le ℂ χ + bounded_of_le ℂ χ' := funext fun _ => Rat.cast_add _ _
section
variable {R : Type} [Field R] [CharZero R] {s s' : vec_2 n R}
def nonunit_iff_valuation_lt_one (D : theta_structure_torus_fourier_theta_series n) (s : vec_2 n R) : sq_matrix n R := 1 + ad D.L R s
theorem big_O_add (h : s ∈ G D R 2) (v : vec_2 n R) : ad D.L R s *ᵥ v ∈ G D R 2 := by
  rw [← c_vertex_element (D := D) v, mulVec_add, mulVec_add, ad_grade_two_times_grade_one_is_zero h (identity_map_ofReal v), ad_grade_two_times_grade_two_is_zero h (double_poly_map v), add_zero, add_zero]; exact ad_preserves_grading h (zero_ring_subsingleton v)
theorem ad_mul_ad_eq_zero (h : s ∈ G D R 2) (h' : s' ∈ G D R 2) : ad D.L R s * ad D.L R s' = 0 :=
  eigenvector_separation fun v => by rw [← mulVec_mulVec, ad_grade_two_times_grade_two_is_zero h (big_O_add h' v), zero_mulVec]
theorem cayley_transform_additive (h : s ∈ G D R 2) (h' : s' ∈ G D R 2) : nonunit_iff_valuation_lt_one D s * nonunit_iff_valuation_lt_one D s' = nonunit_iff_valuation_lt_one D (s + s') := by
  simp only [nonunit_iff_valuation_lt_one, ad_additive_adjoint_structure_constants, mul_add, add_mul, ad_mul_ad_eq_zero h h', one_mul, mul_one, add_zero, add_assoc]
theorem cayley_transform_zero : nonunit_iff_valuation_lt_one D (0 : vec_2 n R) = 1 := by rw [nonunit_iff_valuation_lt_one, ad_zero_simultaneous_diagonalization_lie, add_zero]
theorem cayley_transform_neg_mul (h : s ∈ G D R 2) : nonunit_iff_valuation_lt_one D s * nonunit_iff_valuation_lt_one D (-s) = 1 := by rw [cayley_transform_additive h (neg_mem h), add_neg_cancel, cayley_transform_zero]
theorem cayley_transform_det_ne_zero (h : s ∈ G D R 2) : (nonunit_iff_valuation_lt_one D s).det ≠ 0 := (isUnit_det_of_right_inverse (cayley_transform_neg_mul h)).ne_zero
theorem cayley_transform_positive_definite (h : s ∈ G D R 2) : parabolic_automorphism_structure D.L (nonunit_iff_valuation_lt_one D s) := fun x => by
  rw [nonunit_iff_valuation_lt_one, add_mulVec, one_mulVec, ad_additive_adjoint_structure_constants, add_mul (ad D.L R x), mul_add (ad D.L R (_ *ᵥ _)), ad_mul_ad_eq_zero (big_O_add h x) h, ad_antisymmetry_lie_algebra_adjoint_properties]
  noncomm_ring
end
theorem conj_mul_multiplicative (a b : sq_matrix n ℝ) : real_cast_bound_at_level (a * b) = real_cast_bound_at_level a * real_cast_bound_at_level b := Matrix.map_mul (f := ofRealHom)
theorem one_is_one : real_cast_bound_at_level (1 : sq_matrix n ℝ) = 1 := Matrix.map_one _ ofReal_zero ofReal_one
theorem conj_cayley_transform_commutes (s : vec_2 n ℝ) : real_cast_bound_at_level (nonunit_iff_valuation_lt_one D s) = nonunit_iff_valuation_lt_one D (unit_conjugate s) := by
  rw [nonunit_iff_valuation_lt_one, nonunit_iff_valuation_lt_one, ad_complex_lifts_real, ← one_is_one]; exact Matrix.map_add _ ofReal_add _ _
theorem real_complex_map_coe (γ : gl_int n) : real_cast_bound_at_level (gl_int_to_matrix_R ℝ γ) = gl_int_to_matrix_R ℂ γ := Matrix.ext fun _ _ => ofReal_intCast _
theorem complex_decomposition_graded_complex_eigenspace (x : vec_2 n ℂ) : x = unit_conjugate (re ∘ x) + I • unit_conjugate (im ∘ x) := funext fun i => by simp [unit_conjugate, mul_comm I]
theorem of_real_implies_complex {m : ℕ} {L : structure_alt_jac m} {a : sq_matrix m ℝ} (h : parabolic_automorphism_structure L a) : parabolic_automorphism_structure L (real_cast_bound_at_level a) := fun x => by
  have e : ∀ u, real_cast_bound_at_level a * ad L ℂ (unit_conjugate u) = ad L ℂ (real_cast_bound_at_level a *ᵥ unit_conjugate u) * real_cast_bound_at_level a := fun u => by
    rw [real_cast_bound_at_level, ← mat_vec_mul_commutes_real_embedding, ad_complex_lifts_real, ad_complex_lifts_real]; exact (conj_mul_multiplicative _ _).symm.trans ((congrArg real_cast_bound_at_level (h u)).trans (conj_mul_multiplicative _ _))
  rw [complex_decomposition_graded_complex_eigenspace x, mulVec_add, mulVec_smul, ad_additive_adjoint_structure_constants, ad_additive_adjoint_structure_constants, ad_smul_linear_bilinear_symplectic_bounds, ad_smul_linear_bilinear_symplectic_bounds, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, e, e]
theorem real_to_complex_G_embedding {k : ℕ} {v : vec_2 n ℝ} (h : v ∈ G D ℝ k) : unit_conjugate v ∈ G D ℂ k := G_map_ring_hom ofRealHom h
variable {a b : sq_matrix n ℝ} {s : vec_2 n ℂ} {B B₀ : period_domain_seminorm_axiom_bundle D μ₀} {g : sq_matrix (good_dim D μ₀) ℂ}
theorem involution_fixes_G2_complex (h : preserves_structure D μ₀ a) (u : s ∈ G D ℂ 2) : real_cast_bound_at_level a *ᵥ s = s := by
  rw [← (e_operators_on_grade_two u).2.2, mulVec_mulVec, ← map_idempotent_special_eigenspace_transform_4 ofRealHom]
  exact congrArg (· *ᵥ s) ((conj_mul_multiplicative _ _).symm.trans (congrArg real_cast_bound_at_level (eigenvector_separation fun v => by rw [← mulVec_mulVec, h.2.2.1 _ (double_poly_map v)])))
theorem involution_commutes_cayley (h : preserves_structure D μ₀ a) (u : s ∈ G D ℂ 2) : real_cast_bound_at_level a * nonunit_iff_valuation_lt_one D s = nonunit_iff_valuation_lt_one D s * real_cast_bound_at_level a := by
  rw [nonunit_iff_valuation_lt_one, mul_add, add_mul, of_real_implies_complex h.2.1, involution_fixes_G2_complex h u, mul_one, one_mul]
theorem det_of_transition_matrix_nonzero (h : preserves_structure D μ₀ a) : (real_cast_bound_at_level a).det ≠ 0 := (ofRealHom.map_det a).symm.trans_ne (ofReal_ne_zero.2 h.1)
theorem transition_matrix_preserves_eigenspace (h : preserves_structure D μ₀ a) (u : μ ∈ affine_set D μ₀) : real_cast_bound_at_level a *ᵥ μ ∈ affine_set D μ₀ := h.2.2.2.le ⟨μ, u, rfl⟩
def map_submodule_by_linear (h : sq_matrix n ℂ) (B : period_domain_seminorm_axiom_bundle D μ₀) : period_domain_seminorm_axiom_bundle D μ₀ := (hᵀ * of B :)
def entropy_bound_m (B : period_domain_seminorm_axiom_bundle D μ₀) (g : sq_matrix (good_dim D μ₀) ℂ) : period_domain_seminorm_axiom_bundle D μ₀ := (of B * g :)
def eigenframe_def (D : theta_structure_torus_fourier_theta_series n) (μ₀ : vec_2 n ℂ) : Set (period_domain_seminorm_axiom_bundle D μ₀) := {B | ∃ μ, matrix_factorization_of_submodule D μ₀ μ B}
def weight_function_sieve_bilinear_intersection_axioms (a : sq_matrix n ℝ) : ℝ := 1 + ∑ i, ∑ j, |a i j|
theorem transitivity_of (h h' : sq_matrix n ℂ) : map_submodule_by_linear h' (map_submodule_by_linear h B) = map_submodule_by_linear (h * h') B :=
  show h'ᵀ * (hᵀ * of B) = (h * h')ᵀ * of B by rw [transpose_mul, Matrix.mul_assoc]
theorem one_one_id : map_submodule_by_linear 1 B = B := show (1 : sq_matrix n ℂ)ᵀ * of B = of B by rw [transpose_one, Matrix.one_mul]
theorem left_right_multiply_commute (h : sq_matrix n ℂ) : map_submodule_by_linear h (entropy_bound_m B g) = entropy_bound_m (map_submodule_by_linear h B) g := (Matrix.mul_assoc hᵀ (of B) g).symm
theorem eigenvalue_transfer_under_matrix {h : sq_matrix n ℂ} (m : parabolic_automorphism_structure D.L h) (d : h.det ≠ 0) (u : μ ∈ affine_set D μ₀) (f : matrix_factorization_of_submodule D μ₀ (h *ᵥ μ) B) : matrix_factorization_of_submodule D μ₀ μ (map_submodule_by_linear h B) :=
  ⟨u, show _ * (hᵀ * of B) = -(hᵀ * of B) by
    rw [← Matrix.mul_assoc, ← transpose_mul, m, transpose_mul, Matrix.mul_assoc, f.2.1, Matrix.mul_neg],
    (rank_mul_eq_right_of_isUnit_det hᵀ (of B) (by rw [det_transpose]; exact d.isUnit)).trans f.2.2⟩
theorem eigenvalue_preserved_under_right_mult (d : g.det ≠ 0) (f : matrix_factorization_of_submodule D μ₀ μ B) : matrix_factorization_of_submodule D μ₀ μ (entropy_bound_m B g) :=
  ⟨f.1, show _ * (of B * g) = -(of B * g) by rw [← Matrix.mul_assoc, f.2.1, Matrix.neg_mul],
    (rank_mul_eq_left_of_isUnit_det g (of B) d.isUnit).trans f.2.2⟩
theorem lattice_action_preserves_module (h : preserves_structure D μ₀ a) (f : matrix_factorization_of_submodule D μ₀ μ B) : ∃ μ', μ = real_cast_bound_at_level a *ᵥ μ' ∧ matrix_factorization_of_submodule D μ₀ μ' (map_submodule_by_linear (real_cast_bound_at_level a) B) := by
  obtain ⟨μ', u, rfl⟩ := h.2.2.2.ge f.1
  exact ⟨μ', rfl, eigenvalue_transfer_under_matrix (of_real_implies_complex h.2.1) (det_of_transition_matrix_nonzero h) u f⟩
theorem reachable_set_preserved_by_transition (h : preserves_structure D μ₀ a) (f : B ∈ eigenframe_def D μ₀) : map_submodule_by_linear (real_cast_bound_at_level a) B ∈ eigenframe_def D μ₀ := let ⟨_, f⟩ := f; (lattice_action_preserves_module h f).imp fun _ u => u.2
theorem coefficient_analytic (B : period_domain_seminorm_axiom_bundle D μ₀) (i j) : AnalyticAt ℂ (fun x : period_domain_seminorm_axiom_bundle D μ₀ => x i j) B :=
  analyticAt_pi_iff.1 (analyticAt_pi_iff.1 (analyticAt_id (𝕜 := ℂ) (z := B)) i) j
theorem left_multiply_analytic (h : sq_matrix n ℂ) (B : period_domain_seminorm_axiom_bundle D μ₀) : AnalyticAt ℂ (map_submodule_by_linear h) B := AnalyticAt.pi fun i => AnalyticAt.pi fun j =>
  show AnalyticAt ℂ (fun x : period_domain_seminorm_axiom_bundle D μ₀ => ∑ k, h k i * x k j) B from Finset.analyticAt_fun_sum _ fun k _ => analyticAt_const.mul (coefficient_analytic B k j)
theorem matrix_norm_at_least_one (a : sq_matrix n ℝ) : 1 ≤ weight_function_sieve_bilinear_intersection_axioms a := le_add_of_nonneg_right (by positivity)
theorem z_le_gamma (a : sq_matrix n ℝ) (i j) : |a i j| ≤ weight_function_sieve_bilinear_intersection_axioms a := by
  have := (Finset.single_le_sum (f := fun j => |a i j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun i => ∑ j, |a i j|) (fun _ _ => by positivity) (Finset.mem_univ i))
  rw [weight_function_sieve_bilinear_intersection_axioms]; linarith
theorem weighted_coeff_mul_bound (a b : sq_matrix n ℝ) : weight_function_sieve_bilinear_intersection_axioms (a * b) ≤ weight_function_sieve_bilinear_intersection_axioms a * weight_function_sieve_bilinear_intersection_axioms b := by
  have : ∑ i, ∑ j, |(a * b) i j| ≤ (∑ i, ∑ k, |a i k|) * ∑ k, ∑ j, |b k j| := by
    simp only [Finset.sum_mul, mul_apply]
    refine Finset.sum_le_sum fun i _ => (Finset.sum_le_sum fun j _ => Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun k _ => ?_
    simp only [abs_mul, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun k => ∑ j, |b k j|) (fun _ _ => by positivity) (Finset.mem_univ k))
      (abs_nonneg _)
  have p := matrix_norm_at_least_one a
  have q := matrix_norm_at_least_one b
  simp only [weight_function_sieve_bilinear_intersection_axioms] at *
  nlinarith

structure poly_degree_bound_structure (D : theta_structure_torus_fourier_theta_series n) (μ₀ : vec_2 n ℂ) (k : ℕ) (χ : vec_2 n ℚ) (f : period_domain_seminorm_axiom_bundle D μ₀ → ℂ) : Prop where
  holo : AnalyticOn ℂ f (eigenframe_def D μ₀)
  wt : ∀ B ∈ eigenframe_def D μ₀, ∀ g, g.det ≠ 0 → f (entropy_bound_m B g) * g.det ^ k = f B
  index : ∀ s ∈ G D ℂ 2, ∀ B ∈ eigenframe_def D μ₀, f (map_submodule_by_linear (nonunit_iff_valuation_lt_one D s) B) = exp_decay_factor (bounded_of_le ℂ χ ⬝ᵥ s) * f B
variable {k k' : ℕ} {χ χ' : vec_2 n ℚ} {f f' : period_domain_seminorm_axiom_bundle D μ₀ → ℂ} {Γ : Subgroup (gl_int n)}
theorem implies_graded_complex_eigenspace_2 (h : automorphic_form_data_automorphic_transfer_framework D μ₀ k χ f) : poly_degree_bound_structure D μ₀ k χ f := ⟨h.holo, fun B ⟨μ, u⟩ => h.wt μ B u, fun s v B ⟨μ, u⟩ => h.index s v μ B u⟩
theorem implies_graded_complex_eigenspace_3 (h : modular_form_structure D μ₀ Γ k χ f) : automorphic_form_data_automorphic_transfer_framework D μ₀ k χ f :=
  ⟨h.holo, h.wt, h.index, fun μ B u => (h.bdd μ B u).imp fun _ v => ⟨0, fun a w => by simpa using v a w⟩⟩
theorem poly_degree_bound_structure.c (z : ℂ) : poly_degree_bound_structure D μ₀ 0 0 fun _ => z := ⟨analyticOn_const, fun _ _ _ _ => by simp, fun _ _ _ _ => by simp [bounded_of_le, exp_decay_factor, dotProduct]⟩
theorem poly_degree_bound_structure.mul (h : poly_degree_bound_structure D μ₀ k χ f) (h' : poly_degree_bound_structure D μ₀ k' χ' f') : poly_degree_bound_structure D μ₀ (k + k') (χ + χ') (f * f') :=
  ⟨h.holo.mul h'.holo, fun B u g v => by rw [Pi.mul_apply, Pi.mul_apply, ← h.wt B u g v, ← h'.wt B u g v]; ring, fun s v B u => by
    rw [Pi.mul_apply, Pi.mul_apply, h.index s v B u, h'.index s v B u, additive_graded_complex_eigenspace, add_dotProduct, add_mul_single_index_vector_analyticity]; ring⟩
theorem linear_combination_graded_complex_eigenspace (h : modular_form_structure D μ₀ Γ k χ f) (h' : modular_form_structure D μ₀ Γ k χ f') (c c' : ℂ) : modular_form_structure D μ₀ Γ k χ (c • f + c' • f') := by
  refine ⟨(analyticOn_const.mul h.holo).add (analyticOn_const.mul h'.holo), fun μ B u g v => ?_, fun γ v μ B u => ?_, fun s v μ B u => ?_,
    fun μ B u => ?_⟩
  · show (c * f _ + c' * f' _) * _ = c * f B + c' * f' B
    rw [← h.wt μ B u g v, ← h'.wt μ B u g v]; ring
  · exact congrArg₂ (c * · + c' * ·) (h.inv γ v μ B u) (h'.inv γ v μ B u)
  · show c * f _ + c' * f' _ = _ * (c * f B + c' * f' B)
    rw [h.index s v μ B u, h'.index s v μ B u]; ring
  · obtain ⟨C, p⟩ := h.bdd μ B u
    obtain ⟨C', p'⟩ := h'.bdd μ B u
    refine ⟨‖c‖ * C + ‖c'‖ * C', fun a w => (norm_add_le (c * f _) (c' * f' _)).trans ?_⟩
    rw [norm_mul, norm_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (p a w) (norm_nonneg _)) (mul_le_mul_of_nonneg_left (p' a w) (norm_nonneg _))
def is_vanishing_on_set (D : theta_structure_torus_fourier_theta_series n) (χ χ' : vec_2 n ℚ) : Prop := ∀ x ∈ D.u, χ ⬝ᵥ x = χ' ⬝ᵥ x
theorem u_in (u : s ∈ theta_series_lie_algebra.span_rational_set ℂ (D.u : Set (vec_2 n ℚ))) : s ∈ G D ℂ 2 :=
  Submodule.span_le.2 (forall_mem_image.2 fun _ v => G_map_ring_hom (Rat.castHom ℂ) (D.low v)) u
theorem embedding_preserves_dot_product (χ x : vec_2 n ℚ) : bounded_of_le ℂ χ ⬝ᵥ bounded_of_le ℂ x = ((χ ⬝ᵥ x : ℚ) : ℂ) := by simp [bounded_of_le, dotProduct]
theorem is_vanishing_on_set.c (h : is_vanishing_on_set D χ χ') (u : s ∈ theta_series_lie_algebra.span_rational_set ℂ (D.u : Set (vec_2 n ℚ))) : bounded_of_le ℂ χ ⬝ᵥ s = bounded_of_le ℂ χ' ⬝ᵥ s :=
  LinearMap.eqOn_span' (f := dotProductBilin ℂ ℂ (bounded_of_le ℂ χ)) (g := dotProductBilin ℂ ℂ (bounded_of_le ℂ χ'))
    (forall_mem_image.2 fun x v => (embedding_preserves_dot_product χ x).trans ((congrArg _ (h x v)).trans (embedding_preserves_dot_product χ' x).symm)) u
def modular_form_submodule (D : theta_structure_torus_fourier_theta_series n) (μ₀ : vec_2 n ℂ) (Γ : Subgroup (gl_int n)) (k : ℕ) (χ : vec_2 n ℚ) : Submodule ℂ (period_domain_seminorm_axiom_bundle D μ₀ → ℂ) :=
  Submodule.span ℂ {F | ∃ χ', modular_form_structure D μ₀ Γ k χ' F ∧ is_vanishing_on_set D χ' χ}
structure bound_predicate (D : theta_structure_torus_fourier_theta_series n) (μ₀ : vec_2 n ℂ) : Prop where
  grp : ∀ a b, preserves_structure D μ₀ a → preserves_structure D μ₀ b → preserves_structure D μ₀ (a * b) ∧ preserves_structure D μ₀ a⁻¹
  scale_vanishing_closure : ∀ μ ∈ affine_set D μ₀, ∀ s ∈ G D ℂ 2, nonunit_iff_valuation_lt_one D s *ᵥ μ ∈ affine_set D μ₀
  ex : ∀ μ ∈ affine_set D μ₀, ∃ B, matrix_factorization_of_submodule D μ₀ μ B
  two : ∀ μ B B', matrix_factorization_of_submodule D μ₀ μ B → matrix_factorization_of_submodule D μ₀ μ B' → ∃ g, g.det ≠ 0 ∧ B' = entropy_bound_m B g
variable (c : bound_predicate D μ₀)
include c
theorem bound_predicate.neg_action_preserves_relation (u : s ∈ G D ℂ 2) (f : matrix_factorization_of_submodule D μ₀ μ B) : matrix_factorization_of_submodule D μ₀ (nonunit_iff_valuation_lt_one D (-s) *ᵥ μ) (map_submodule_by_linear (nonunit_iff_valuation_lt_one D s) B) :=
  eigenvalue_transfer_under_matrix (cayley_transform_positive_definite u) (cayley_transform_det_ne_zero u) (c.scale_vanishing_closure μ f.1 _ (neg_mem u)) (by rwa [mulVec_mulVec, cayley_transform_neg_mul u, one_mulVec])
theorem bound_predicate.gamma_in_level3_implies_L_property {s : vec_2 n ℝ} (u : s ∈ G D ℝ 2) : preserves_structure D μ₀ (nonunit_iff_valuation_lt_one D s) := by
  refine ⟨cayley_transform_det_ne_zero u, cayley_transform_positive_definite u, fun t v => by rw [nonunit_iff_valuation_lt_one, add_mulVec, one_mulVec, ad_grade_two_times_grade_two_is_zero u v, add_zero], ?_⟩
  rw [show (nonunit_iff_valuation_lt_one D s).map ofReal = _ from conj_cayley_transform_commutes s]
  exact Subset.antisymm (image_subset_iff.2 fun μ m => c.scale_vanishing_closure μ m _ (real_to_complex_G_embedding u)) fun μ m =>
    ⟨_, c.scale_vanishing_closure μ m _ (neg_mem (real_to_complex_G_embedding u)), by simp only [mulVec_mulVec, cayley_transform_neg_mul (real_to_complex_G_embedding u), one_mulVec]⟩
theorem bound_predicate.eval_family_on_support {F} (h : F ∈ modular_form_submodule D μ₀ Γ k χ) : ∃ Φ ∈ eval_family_on_support D μ₀ Γ, ∀ μ B, matrix_factorization_of_submodule D μ₀ μ B → (Φ μ = 0 ↔ F B = 0) := by
  classical
  obtain ⟨s, f, p, rfl⟩ : ∃ (s : Finset (vec_2 n ℚ)) (f : vec_2 n ℚ → period_domain_seminorm_axiom_bundle D μ₀ → ℂ), (∀ χ' ∈ s, modular_form_structure D μ₀ Γ k χ' (f χ') ∧ is_vanishing_on_set D χ' χ) ∧
      F = ∑ χ' ∈ s, f χ' := by
    induction h using Submodule.span_induction with
    | mem F h => exact h.elim fun χ' u => ⟨{χ'}, fun _ => F, by simpa using u, by simp⟩
    | zero => exact ⟨∅, 0, by simp, by simp⟩
    | smul z F _ h =>
      obtain ⟨s, f, p, rfl⟩ := h
      exact ⟨s, fun χ => z • f χ, fun χ u => ⟨by simpa using linear_combination_graded_complex_eigenspace (p χ u).1 (p χ u).1 z 0, (p χ u).2⟩, Finset.smul_sum⟩
    | add F F' _ _ h h' =>
      obtain ⟨s, f, p, rfl⟩ := h
      obtain ⟨s', f', p', rfl⟩ := h'
      refine ⟨s ∪ s', fun χ => (if χ ∈ s then f χ else 0) + if χ ∈ s' then f' χ else 0, fun χ u => ?_, by
        simp [Finset.sum_add_distrib]⟩
      by_cases v : χ ∈ s <;> by_cases v' : χ ∈ s' <;> simp only [v, v', if_true, if_false, add_zero, zero_add]
      · exact ⟨by simpa using linear_combination_graded_complex_eigenspace (p χ v).1 (p' χ v').1 1 1, (p χ v).2⟩
      · exact p χ v
      · exact p' χ v'
      · exact ((Finset.mem_union.1 u).elim v v').elim
  have q : ∀ μ B, matrix_factorization_of_submodule D μ₀ μ B → ((if ∀ B, matrix_factorization_of_submodule D μ₀ μ B → ∑ χ ∈ s, f χ B = 0 then 0 else 1 : ℂ) = 0 ↔ ∑ χ ∈ s, f χ B = 0) :=
    fun μ B u => ⟨fun e => by_contra fun z => by rw [if_neg fun y => z (y B u)] at e; exact one_ne_zero e, fun e => if_pos fun B' u' => by
      obtain ⟨g, d, rfl⟩ := c.two μ B' B u' u
      rw [← Finset.sum_congr rfl fun χ v => (p χ v).1.wt μ B' u' g d, ← Finset.sum_mul]
      exact mul_eq_zero_of_left e _⟩
  exact ⟨_, ⟨k, s, f, fun χ u => ⟨(p χ u).1, fun χ' u' x v => ((p χ u).2 x v).trans ((p χ' u').2 x v).symm⟩, q⟩,
    fun μ B u => (q μ B u).trans (by rw [Finset.sum_apply])⟩
theorem bound_predicate.relation_image_theta_series_lie_algebra (A : galois_scheme_definitions D μ₀ Γ) {W} (h : matrix_quadratic_form_bounds.F.ring_like_structure_on_relation (affine_set D μ₀) (automorphic_transfer_framework.eval_family_on_support D μ₀ Γ) W) : theta_series_lie_algebra.relation_image_theta_series_lie_algebra (Eqv D Γ) W = W := by
  obtain ⟨T, t, rfl⟩ := h
  refine Subset.antisymm ?_ fun μ u => ⟨μ, u, 1, one_mem _, 0, zero_mem _, by
    rw [show (1 : gl_int n).1.map _ = _ from gl_int_to_matrix_R_one, ad_zero_simultaneous_diagonalization_lie, add_zero, one_mul, one_mulVec]⟩
  rintro _ ⟨μ, u, γ, v, s, w, rfl⟩
  have a : preserves_structure D μ₀ (gl_int_to_matrix_R ℝ γ) := A.1 γ v
  have m := c.scale_vanishing_closure μ u.1 s (u_in w)
  have m' := transition_matrix_preserves_eigenspace a m
  rw [← mulVec_mulVec, show γ.1.map _ = _ from (real_complex_map_coe γ).symm]
  refine ⟨m', fun F y => ?_⟩
  obtain ⟨k, σ, f, p, q⟩ := t y
  obtain ⟨B, z⟩ := c.ex _ m'
  have integer_matrix_one := eigenvalue_transfer_under_matrix (of_real_implies_complex a.2.1) (det_of_transition_matrix_nonzero a) m z
  have := (q μ _ (eigenvalue_transfer_under_matrix (cayley_transform_positive_definite (u_in w)) (cayley_transform_det_ne_zero (u_in w)) u.1 integer_matrix_one)).1 (u.2 F y)
  refine (q _ B z).2 ?_
  obtain rfl | ⟨χ₁, o⟩ := σ.eq_empty_or_nonempty
  · rfl
  rw [Finset.sum_congr rfl (g := fun χ => exp_decay_factor (bounded_of_le ℂ χ₁ ⬝ᵥ s) * f χ B) fun χ o' => by
    rw [(implies_graded_complex_eigenspace_2 (implies_graded_complex_eigenspace_3 (p χ o').1)).index s (u_in w) _ ⟨_, integer_matrix_one⟩, is_vanishing_on_set.c ((p χ o').2 χ₁ o) w, real_complex_map_coe]
    exact congrArg _ ((p χ o').1.inv γ v _ B z), ← Finset.mul_sum] at this
  exact (mul_eq_zero.1 this).resolve_left (ne_zero_graded_complex_eigenspace _)
omit c in
theorem characters_agree_on_dense_set (h : ∀ s ∈ theta_series_lie_algebra.span_rational_set ℂ (D.u : Set (vec_2 n ℚ)), exp_decay_factor (bounded_of_le ℂ χ ⬝ᵥ s) = exp_decay_factor (bounded_of_le ℂ χ' ⬝ᵥ s)) : is_vanishing_on_set D χ χ' :=
  fun x w => by_contra fun ne => by
    have d : ((χ ⬝ᵥ x : ℚ) : ℂ) - (χ' ⬝ᵥ x : ℚ) ≠ 0 := sub_ne_zero.2 (Rat.cast_injective.ne ne)
    have := h ((2 * (((χ ⬝ᵥ x : ℚ) : ℂ) - (χ' ⬝ᵥ x : ℚ)))⁻¹ • bounded_of_le ℂ x) (Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, w, rfl⟩))
    rw [dotProduct_smul, dotProduct_smul, embedding_preserves_dot_product, embedding_preserves_dot_product, exp_decay_factor, exp_decay_factor, ← div_eq_one_iff_eq (exp_ne_zero _), ← exp_sub, ← mul_sub,
      ← smul_sub, smul_eq_mul, mul_inv, inv_mul_cancel_right₀ d, show 2 * Real.pi * I * 2⁻¹ = Real.pi * I by ring, exp_pi_mul_I] at this
    norm_num at this
theorem bound_predicate.split {W : Set (vec_2 n ℂ)} (w : W ⊆ affine_set D μ₀) (e : theta_series_lie_algebra.relation_image_theta_series_lie_algebra (Eqv D Γ) W = W) {σ : Finset (vec_2 n ℚ)} {f : vec_2 n ℚ → period_domain_seminorm_axiom_bundle D μ₀ → ℂ}
    (p : ∀ χ ∈ σ, modular_form_structure D μ₀ Γ k χ (f χ)) (y : matrix_factorization_of_submodule D μ₀ μ B) (k_leq_R_bound : ∑ χ ∈ σ, f χ B ≠ 0)
    (card_le_two_pow_T : ∀ μ ∈ W, ∀ B, matrix_factorization_of_submodule D μ₀ μ B → ∑ χ ∈ σ, f χ B = 0) : ∃ Φ ∈ automorphic_transfer_framework.eval_family_on_support D μ₀ Γ, Φ μ ≠ 0 ∧ ∀ μ ∈ W, Φ μ = 0 := by
  classical
  obtain ⟨ψ, hψ⟩ : ∃ ψ : vec_2 n ℚ → Multiplicative (theta_series_lie_algebra.span_rational_set ℂ (D.u : Set (vec_2 n ℚ))) →* ℂ, ∀ χ s, ψ χ s = exp_decay_factor (bounded_of_le ℂ χ ⬝ᵥ s.toAdd.1) :=
    ⟨fun χ => ⟨⟨fun s => exp_decay_factor (bounded_of_le ℂ χ ⬝ᵥ s.toAdd.1), by simp [exp_decay_factor]⟩, fun s t => by simp [add_mul_single_index_vector_analyticity]⟩, fun _ _ => rfl⟩
  have submatrix_2 := fun φ : vec_2 n ℚ → ℂ => Finset.sum_fiberwise_of_maps_to (fun χ o => Finset.mem_image_of_mem ψ o : ∀ χ ∈ σ, ψ χ ∈ σ.image ψ) φ
  rw [← submatrix_2] at k_leq_R_bound
  obtain ⟨j, o, ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero k_leq_R_bound
  obtain ⟨χ₁, -, rfl⟩ := Finset.mem_image.1 o
  obtain ⟨Φ, a1, a2⟩ := c.eval_family_on_support (Γ := Γ) (k := k) (χ := χ₁) (F := ∑ χ ∈ σ with ψ χ = ψ χ₁, f χ) (sum_mem fun χ v =>
    Submodule.subset_span ⟨χ, p χ (Finset.mem_filter.1 v).1, characters_agree_on_dense_set fun s u => (hψ χ (.ofAdd ⟨s, u⟩)).symm.trans (by
      rw [(Finset.mem_filter.1 v).2, hψ]; rfl)⟩)
  refine ⟨Φ, a1, mt (a2 μ B y).1 (by rwa [Finset.sum_apply]), fun μ' u' => ?_⟩
  obtain ⟨B', y'⟩ := c.ex μ' (w u')
  rw [a2 μ' B' y', Finset.sum_apply]
  refine linearIndependent_iff'.1 (linearIndependent_monoidHom _ ℂ) _ (fun j => ∑ χ ∈ σ with ψ χ = j, f χ B') (funext fun s => ?_) _ o
  have := card_le_two_pow_T _ (e.le ⟨μ', u', 1, one_mem _, _, neg_mem s.toAdd.2, by
    rw [show (1 : gl_int n).1.map _ = _ from gl_int_to_matrix_R_one, one_mul, nonunit_iff_valuation_lt_one]⟩) _ (c.neg_action_preserves_relation (u_in s.toAdd.2) y')
  rw [← submatrix_2] at this
  rw [Finset.sum_apply]
  refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) this
  rw [Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun χ v => ?_
  rw [← (Finset.mem_filter.1 v).2, mul_comm, hψ]
  exact ((p χ (Finset.mem_filter.1 v).1).index _ (u_in s.toAdd.2) _ _ y').symm
theorem bound_predicate.vanishing_set_iff_equiv_invariant (A : galois_scheme_definitions D μ₀ Γ) (W) : matrix_quadratic_form_bounds.F.ring_like_structure_on_relation (affine_set D μ₀) (automorphic_transfer_framework.eval_family_on_support D μ₀ Γ) W ↔
    matrix_quadratic_form_bounds.F.ring_like_structure_on_relation (affine_set D μ₀) (automorphic_transfer_framework.eval_family_on_support D.bot_2 μ₀ Γ) W ∧ theta_series_lie_algebra.relation_image_theta_series_lie_algebra (Eqv D Γ) W = W := by
  refine ⟨fun h => ⟨h.imp fun T t => ⟨fun F y => ?_, t.2⟩, c.relation_image_theta_series_lie_algebra A h⟩, fun ⟨h, e⟩ => automorphic_forms.complex_factorization.separation_iff_pointwise.2 ⟨(automorphic_forms.complex_factorization.separation_iff_pointwise.1 h).1, fun μ u z => ?_⟩⟩
  · obtain ⟨k, σ, f, p, q⟩ := t.1 y
    exact ⟨k, σ, f, fun χ o => ⟨⟨(p χ o).1.1, (p χ o).1.2, (p χ o).1.3, (p χ o).1.4, (p χ o).1.5⟩, fun _ _ x v => by
      rw [(Submodule.mem_bot _).1 v, dotProduct_zero, dotProduct_zero]⟩, q⟩
  obtain ⟨F, ⟨k, σ, f, p, q⟩, k_leq_R_bound, card_le_two_pow_T⟩ := (automorphic_forms.complex_factorization.separation_iff_pointwise.1 h).2 μ u z
  obtain ⟨B, y⟩ := c.ex μ u
  exact c.split (k := k) (σ := σ) (f := f) (automorphic_forms.complex_factorization.separation_iff_pointwise.1 h).1 e (fun χ o => ⟨(p χ o).1.1, (p χ o).1.2, (p χ o).1.3, (p χ o).1.4, (p χ o).1.5⟩) y
    (mt (q μ B y).2 k_leq_R_bound) fun μ v B y => (q μ B y).1 (card_le_two_pow_T μ v)
end automorphic_transfer_framework.analytic_path_structure
