import Proofs.bounded_lattice_approximation_2
import Proofs.automorphic_forms_approximation

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic
open Matrix Complex MvPolynomial
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds chain_threshold_structure is_algebraically_dependent matrix_eq_entrywise ex)
namespace bounded_lattice_approximation
open almost_complex_lattice_automorphic.L
variable {n : ℕ} {D : data_bundle_almost_complex_lattice_automorphic} {U : nat_le_mul_class D.n} {x y : vec_2 D.n ℝ}

theorem subadditivity_of_evaluation {ι κ : Type} [Finite ι] [Finite κ] (B : ℝ) : {v : ι → κ → ℤ | ∀ i j, |(v i j : ℝ)| ≤ B}.Finite :=
  (Set.Finite.pi' fun _ : ι => Set.Finite.pi' fun _ : κ => Set.finite_Icc (-⌈B⌉) ⌈B⌉).subset fun v h i j =>
    abs_le.1 (by exact_mod_cast (h i j).trans (Int.le_ceil B))
theorem membership_via_generators {W : nat_le_mul_class n} (h : ∀ a, cast_vec_int_to_rat a ∈ W) (a : vec_2 n ℚ) : a ∈ W := by
  rw [pi_eq_sum_univ' a]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
  convert h (Pi.single i 1) using 1
  funext j; simp [cast_vec_int_to_rat, Pi.single_apply]
theorem find (monomial_inverse_map : def_integral_approximation_bound) : F.axiom_finite_centers_finite := by
  intro D P c N c0
  obtain ⟨C, hC⟩ := monomial_inverse_map D P c c0
  refine ((subadditivity_of_evaluation (C * N ^ 2)).image fun v : sq_matrix D.n ℤ =>
    LinearMap.range (v.map (Int.cast : ℤ → ℚ)).mulVecLin).subset ?_
  rintro U ⟨d, y, r, o⟩
  obtain ⟨v, b, h⟩ := hC U y N r o d
  have m : ∀ a, v.map (Int.cast : ℤ → ℚ) *ᵥ a ∈ U := membership_via_generators (W := U.comap (v.map (Int.cast : ℤ → ℚ)).mulVecLin)
    fun a => by rw [Submodule.mem_comap, mulVecLin_apply, ← embedding_mul_vec]; exact (h a).1
  refine ⟨v, b, le_antisymm (by rintro _ ⟨a, rfl⟩; exact m a) fun a ha => ⟨(N : ℚ)⁻¹ • a, ?_⟩⟩
  have z := lie_module_property o (sub_mem (U.smul_mem (N : ℚ) ha) (m a)) fun w hw => by
    have := membership_via_generators (W := LinearMap.ker ((Matrix.toLinearMap₂' ℚ (transpose_relation D.L ℚ)).flip w ∘ₗ
      ((N : ℚ) • LinearMap.id - (v.map (Int.cast : ℤ → ℚ)).mulVecLin))) (fun a => by
        have := (h a).2 w hw
        rw [embedding_mul_vec] at this
        exact (Matrix.toLinearMap₂'_apply' _ _ _).trans this) a
    exact (Matrix.toLinearMap₂'_apply' _ _ _).symm.trans this
  rw [map_smul, mulVecLin_apply, ← sub_eq_zero.1 z, inv_smul_smul₀ (Nat.cast_ne_zero.2 d.1.ne')]

theorem cauchy_schwarz_pos_def {Q : sq_matrix n ℝ} (h : Q.PosDef) (u v : vec_2 n ℝ) : (u ⬝ᵥ Q *ᵥ v) ^ 2 ≤ (u ⬝ᵥ Q *ᵥ u) * (v ⬝ᵥ Q *ᵥ v) := by
  have s : v ⬝ᵥ Q *ᵥ u = u ⬝ᵥ Q *ᵥ v := by
    rw [dotProduct_mulVec, ← mulVec_transpose, ← conjTranspose_eq_transpose_of_trivial, h.1.eq, dotProduct_comm]
  have := discrim_le_zero (a := u ⬝ᵥ Q *ᵥ u) (b := 2 * (u ⬝ᵥ Q *ᵥ v)) (c := v ⬝ᵥ Q *ᵥ v) fun t => by
    have := h.posSemidef.dotProduct_mulVec_nonneg (t • u + v)
    simp only [star_trivial, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, s] at this
    linarith
  rw [discrim] at this; linarith
theorem cauchy_schwarz_domain_pointwise (h : x ∈ D.X) (u v : vec_2 D.n ℝ) :
    (u ⬝ᵥ transpose_relation D.L ℝ *ᵥ v) ^ 2 ≤ (u ⬝ᵥ D.real_quadratic_operator x *ᵥ u) * (v ⬝ᵥ D.real_quadratic_operator x *ᵥ v) := by
  have := cauchy_schwarz_pos_def (posDef_bounded_lattice_approximation h) u (left_mult_conjugation D.L x *ᵥ v)
  rwa [bilinear_form_antisymmetry_bounded_lattice_approximation u (_ *ᵥ v), bilinear_form_antisymmetry_bounded_lattice_approximation (_ *ᵥ v), mulVec_mulVec v (left_mult_conjugation D.L x), left_mult_involution (mem_limit_set_implies_in_domain h).1, one_mulVec, neg_sq,
    dot_product_symmetry (_ *ᵥ v), ← bilinear_form_antisymmetry_bounded_lattice_approximation v] at this
def int_to_real_matrix_map (a : vec_2 n ℤ) : vec_2 n ℝ := int_to_rat_coe (cast_vec_int_to_rat a)
theorem matrix_mul_cast_commutes (γ : gl_int n) (a : vec_2 n ℤ) : int_to_real_matrix_map (γ.1 *ᵥ a) = gl_int_to_matrix_R ℝ γ *ᵥ int_to_real_matrix_map a := by
  funext i; simp [int_to_real_matrix_map, int_to_rat_coe, cast_vec_int_to_rat, mulVec, dotProduct]
theorem property_C_monotone (s2 : matrix_quadratic_form_bounds.extended_structure_polynomial_ring_hom_triangulation) (P : gl_int D.n) {c : ℝ} (c0 : 0 < c) {ν : ℝ} (n0 : 0 ≤ ν) : ∃ B : ℝ, ∀ x, D.approximable_by_witness P c x →
    ∀ (ι : Type) (b : ι → vec_2 D.n ℤ), (∀ l, int_to_real_matrix_map (b l) ⬝ᵥ D.real_quadratic_operator x *ᵥ int_to_real_matrix_map (b l) ≤ ν) →
      (∀ l, left_mult_conjugation D.L x *ᵥ int_to_real_matrix_map (b l) ∈ Submodule.span ℝ (Set.range fun l => int_to_real_matrix_map (b l))) →
        ∀ l j, |((P⁻¹.1 *ᵥ b l) j : ℝ)| ≤ B := by
  obtain ⟨C, hC⟩ := s2 (Fin D.n) c c0
  refine ⟨√(C * ν * ((ν + 1) / c)), ?_⟩
  rintro x ⟨hx, χ, w⟩ ι b hb st l j
  have e : gl_int_to_matrix_R ℝ P *ᵥ int_to_real_matrix_map (P⁻¹.1 *ᵥ b l) = int_to_real_matrix_map (b l) := by rw [matrix_mul_cast_commutes, mulVec_mulVec, (gl_int_to_matrix_R_inv P).1, one_mulVec]
  have q : ∀ u v, u ⬝ᵥ ((gl_int_to_matrix_R ℝ P)ᵀ * D.real_quadratic_operator x * gl_int_to_matrix_R ℝ P) *ᵥ v = (gl_int_to_matrix_R ℝ P *ᵥ u) ⬝ᵥ D.real_quadratic_operator x *ᵥ gl_int_to_matrix_R ℝ P *ᵥ v := fun u v => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose]
  have := hC _ χ (int_to_real_matrix_map (P⁻¹.1 *ᵥ b l)) ((ν + 1) / c) ν w (by positivity) (by rw [q, e]; exact hb l) (fun i hi => by
    have s1 : int_to_real_matrix_map (Pi.single i 1 : vec_2 D.n ℤ) = Pi.single i 1 := by
      funext j; simp only [int_to_real_matrix_map, int_to_rat_coe, cast_vec_int_to_rat, Pi.single_apply]; split_ifs <;> simp
    refine ((one_mul _).symm.trans (single_dotProduct _ 1 i).symm).trans ?_
    rw [q, e, bilinear_form_antisymmetry_bounded_lattice_approximation, neg_eq_zero]
    refine (Matrix.toLinearMap₂'_apply' _ _ _).symm.trans ((Submodule.span_le (p := LinearMap.ker
      (Matrix.toLinearMap₂' ℝ (transpose_relation D.L ℝ) (gl_int_to_matrix_R ℝ P *ᵥ Pi.single i 1)))).2 ?_ (st l))
    rintro _ ⟨m, rfl⟩
    refine (Matrix.toLinearMap₂'_apply' _ _ _).trans ?_
    have a := cauchy_schwarz_domain_pointwise hx (gl_int_to_matrix_R ℝ P *ᵥ Pi.single i 1) (int_to_real_matrix_map (b m))
    have a1 : c * ((gl_int_to_matrix_R ℝ P *ᵥ Pi.single i 1) ⬝ᵥ D.real_quadratic_operator x *ᵥ gl_int_to_matrix_R ℝ P *ᵥ Pi.single i 1) ≤ χ i := by
      rw [← q]
      exact le_trans (mul_le_mul_of_nonneg_left (by simpa using le_abs_self _) c0.le) (w.2.2.1 i i)
    have a2 := (posDef_bounded_lattice_approximation hx).posSemidef.dotProduct_mulVec_nonneg (gl_int_to_matrix_R ℝ P *ᵥ Pi.single i 1)
    rw [star_trivial] at a2
    obtain ⟨z, hz⟩ : ∃ z : ℤ, (gl_int_to_matrix_R ℝ P *ᵥ Pi.single i 1) ⬝ᵥ transpose_relation D.L ℝ *ᵥ int_to_real_matrix_map (b m) = z :=
      ⟨(P.1 *ᵥ Pi.single i 1) ⬝ᵥ transpose_relation D.L ℤ *ᵥ b m, by
        rw [← s1, ← matrix_mul_cast_commutes]; simp [int_to_real_matrix_map, int_to_rat_coe, cast_vec_int_to_rat, transpose_relation, dotProduct, mulVec]⟩
    rw [hz] at a ⊢
    rw [div_mul_eq_mul_div, div_lt_one c0] at hi
    have a3 : (z : ℝ) ^ 2 < 1 := lt_of_mul_lt_mul_left (a := c) (by
      nlinarith [mul_le_mul_of_nonneg_left (a.trans (mul_le_mul_of_nonneg_left (hb m) a2)) c0.le,
        mul_le_mul_of_nonneg_right a1 n0, w.2.1 i]) c0.le
    have a_le_t_minus_invR_times_J_with_Q : z ^ 2 < 1 := by exact_mod_cast a3
    exact_mod_cast (by nlinarith : z = 0)) j
  exact Real.abs_le_sqrt (by simpa [int_to_real_matrix_map, int_to_rat_coe, cast_vec_int_to_rat] using this)
theorem lattice_spans_rational_subspace (V : nat_le_mul_class n) : ∃ (s : ℕ) (z : Fin s → vec_2 n ℤ), (∀ i, cast_vec_int_to_rat (z i) ∈ V) ∧
    real_span_lie V ≤ Submodule.span ℝ (Set.range fun i => int_to_real_matrix_map (z i)) := by
  obtain ⟨s, t, rfl⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian V)
  choose d hd using fun i => IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) (t i)
  choose z hz using hd
  have e : ∀ i, cast_vec_int_to_rat (z i) = ((d i : ℤ) : ℚ) • t i := fun i => funext fun j => by simpa [cast_vec_int_to_rat] using hz i j
  refine ⟨s, z, fun i => e i ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩), Submodule.span_le.2 ?_⟩
  rintro _ ⟨a, ha, rfl⟩
  obtain ⟨r, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 ha
  refine (Submodule.mem_span_range_iff_exists_fun ℝ).2 ⟨fun i => (r i : ℝ) / ((d i : ℤ) : ℝ), funext fun j => ?_⟩
  simp only [int_to_real_matrix_map, e, int_to_rat_coe, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : ((d i : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.2 (nonZeroDivisors.coe_ne_zero (d i))
  field_simp
theorem central_matrix_ad_action {a z : vec_2 D.n ℝ} (ha : a ∈ real_span_lie U) (hz : z ∈ real_span_lie (D.exists_commute U)) : ad D.L ℝ a *ᵥ z = 0 := by
  rw [ad_antisymmetric_simultaneous_diagonalization_lie, neg_eq_zero]
  refine span_map_eq_map_span (ad D.L ℝ z).mulVecLin ⊥ (fun b hb => ?_) ha
  rw [Submodule.mem_bot, mulVecLin_apply, ad_antisymmetric_simultaneous_diagonalization_lie, neg_eq_zero]
  refine span_map_eq_map_span (ad D.L ℝ (int_to_rat_coe b)).mulVecLin ⊥ (fun w hw => ?_) hz
  have : ad D.L ℚ b *ᵥ w = 0 := (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 hw b) hb
  rw [Submodule.mem_bot, mulVecLin_apply, ad_real_commutes_with_coe, ← rat_coe_mulVec_commute, this]
  funext i; simp [int_to_rat_coe]
theorem linear_form_agrees_on_coset (o : D.compatible_tau_lie (D.exists_commute U) y) (h : x - y ∈ real_span_lie U) {z : vec_2 D.n ℝ} (hz : z ∈ real_span_lie (D.exists_commute U)) :
    left_mult_conjugation D.L x *ᵥ z = left_mult_conjugation D.L y *ᵥ z := by
  have e : ∀ z ∈ real_span_lie (D.exists_commute U), ad D.L ℝ x *ᵥ z = ad D.L ℝ y *ᵥ z := fun z hz => by
    rw [← sub_eq_zero, ← sub_mulVec, ← ad_subtractive_simultaneous_diagonalization_lie]; exact central_matrix_ad_action h hz
  simp only [left_mult_conjugation, add_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec]
  rw [e z hz, e _ (ad_mulVec_mem_extension o hz)]

theorem main_property_from_hypotheses (s2 : matrix_quadratic_form_bounds.extended_structure_polynomial_ring_hom_triangulation) (lv : F.theta_abelian_variety_heights) (le_H_plus_one_times_pi : F.gram_matrix_determinant) (galois_gl_finite_fiber_3 : F.galois_gl_finite_fiber) (action_preserves_subspace_and_rank : F.axiom_equivariance) (fd : F.axiom_finite_centers_finite) : F.axiom_finite_level_set := by
  intro D P c U y c0 o
  obtain ⟨⟨N, d⟩, -, ⟨a, ha, hz⟩, gamma_bound_to_self_bound, -⟩ := le_H_plus_one_times_pi D U y o
  obtain ⟨s, z, matrix_int_cast, sp⟩ := lattice_spans_rational_subspace (D.exists_commute U)
  obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 (sp hz)
  obtain ⟨B, hB⟩ := property_C_monotone s2 P c0 (ν := ∑ i, |int_to_real_matrix_map (z i) ⬝ᵥ D.real_quadratic_operator y *ᵥ int_to_real_matrix_map (z i)|) (by positivity)
  refine ((fd D P c N c0).image2 (fun U' (w : Fin s → vec_2 D.n ℤ) => D.shifted_set U' (∑ i, r i • int_to_real_matrix_map (P.1 *ᵥ w i)))
    (subadditivity_of_evaluation B)).subset ?_
  rintro _ ⟨⟨γ, h, rfl⟩, _, ⟨x, hx, rfl⟩, gamma_existence_2⟩
  have hm : parabolic_automorphism_structure D.L (gl_int_to_matrix_R ℝ γ) := ad_int_equivariance h
  have coefficient_true_branch : ∀ i, left_mult_conjugation D.L (multiplicative_action_instance γ x) *ᵥ int_to_real_matrix_map (γ.1 *ᵥ z i) = gl_int_to_matrix_R ℝ γ *ᵥ left_mult_conjugation D.L y *ᵥ int_to_real_matrix_map (z i) := fun i => by
    rw [matrix_mul_cast_commutes, show multiplicative_action_instance γ x = gl_int_to_matrix_R ℝ γ *ᵥ x from rfl, hm.left_mult_conjugation (gl_int_to_matrix_R_inv γ).1, mulVec_mulVec, mul_assoc, (gl_int_to_matrix_R_inv γ).2, mul_one,
      ← mulVec_mulVec, int_to_real_matrix_map, linear_form_agrees_on_coset gamma_bound_to_self_bound hx.2 (toR_mem_span_toR (matrix_int_cast i))]
  refine ⟨_, ⟨map_preserves_dependence h d, _, gamma_existence_2, (transpose_2 lv action_preserves_subspace_and_rank h ((galois_gl_finite_fiber_3 D U y o).1 x hx).1).1⟩, fun i => P⁻¹.1 *ᵥ γ.1 *ᵥ z i,
    hB _ gamma_existence_2 _ _ (fun i => ?_) fun i => ?_, ?_⟩
  · rw [bilinear_form_antisymmetry_bounded_lattice_approximation, coefficient_true_branch, matrix_mul_cast_commutes, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec _ (gl_int_to_matrix_R ℝ γ)ᵀ,
      mulVec_mulVec _ (_ * _) (gl_int_to_matrix_R ℝ γ), M_invariant_under_int_symplectic h, ← bilinear_form_antisymmetry_bounded_lattice_approximation]
    exact (le_abs_self _).trans
      (Finset.single_le_sum (f := fun i => |int_to_real_matrix_map (z i) ⬝ᵥ D.real_quadratic_operator y *ᵥ int_to_real_matrix_map (z i)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
  · rw [coefficient_true_branch]
    refine (Submodule.span_le (p := Submodule.comap (gl_int_to_matrix_R ℝ γ).mulVecLin
      (Submodule.span ℝ (Set.range fun l => int_to_real_matrix_map (γ.1 *ᵥ z l))))).2 ?_ (sp (mulVec_mem_extension gamma_bound_to_self_bound (toR_mem_span_toR (matrix_int_cast i))))
    rintro _ ⟨l, rfl⟩
    exact Submodule.subset_span ⟨l, matrix_mul_cast_commutes _ _⟩
  · rw [(transpose_2 lv action_preserves_subspace_and_rank h o).2.1]
    refine (equivalence_of_members ?_).symm
    have : ∑ i, r i • int_to_real_matrix_map (P.1 *ᵥ P⁻¹.1 *ᵥ γ.1 *ᵥ z i) = gl_int_to_matrix_R ℝ γ *ᵥ (y - a) := by
      rw [← hr, mulVec_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [mulVec_mulVec _ P.1, Units.mul_inv, one_mulVec, matrix_mul_cast_commutes, mulVec_smul]
    rw [this, mulVec_sub, show multiplicative_action_instance γ y = gl_int_to_matrix_R ℝ γ *ᵥ y from rfl, sub_sub_cancel]
    exact span_membership_under_map ha

theorem compact_set_positive_lower_bound {K : Set (vec_2 D.n ℝ)} (kX : K ⊆ D.X) (derivation_vanishes_on_k0 : IsCompact K) : ∃ c, 0 < c ∧ ∀ x ∈ K, D.approximable_by_witness 1 c x := by
  have action_preserves_C : Continuous fun x : vec_2 D.n ℝ => ad D.L ℝ x := (ad_linear_map_simultaneous_diagonalization_lie D.L ℝ).continuous_of_finiteDimensional
  have cm : Continuous D.real_quadratic_operator := (continuous_const.mul (continuous_const.add ((action_preserves_C.pow 2).const_smul (2 : ℝ)))).neg
  obtain ⟨a, a0, ha⟩ := (derivation_vanishes_on_k0.prod (isCompact_sphere (0 : vec_2 D.n ℝ) 1)).exists_forall_le'
    (f := fun p => p.2 ⬝ᵥ D.real_quadratic_operator p.1 *ᵥ p.2) (a := 0)
    (continuous_snd.dotProduct ((cm.comp continuous_fst).matrix_mulVec continuous_snd)).continuousOn fun p hp =>
      (posDef_bounded_lattice_approximation (kX hp.1)).dotProduct_mulVec_pos (ne_zero_of_mem_sphere one_ne_zero ⟨p.2, hp.2⟩)
  obtain ⟨B, hB⟩ := derivation_vanishes_on_k0.exists_bound_of_continuousOn (f := fun x i j => D.real_quadratic_operator x i j) cm.continuousOn
  refine ⟨min (a / (D.n + 1)) (|B| + 1)⁻¹, by positivity, fun x hx => ⟨kX hx, fun _ => 1, ?_⟩⟩
  rw [show (1 : gl_int D.n).1.map (Int.cast : ℤ → ℝ) = 1 from gl_int_to_matrix_R_one, transpose_one, one_mul, mul_one]
  refine ⟨(conjTranspose_eq_transpose_of_trivial _).symm.trans (posDef_bounded_lattice_approximation (kX hx)).1, fun _ => one_pos, fun i j => ?_,
    fun m => ?_⟩
  · have : |D.real_quadratic_operator x i j| ≤ |B| + 1 := (((norm_le_pi_norm _ j).trans (norm_le_pi_norm (fun i j => D.real_quadratic_operator x i j) i)).trans
      ((hB x hx).trans (le_abs_self B))).trans (lt_add_one _).le
    exact (mul_le_mul (min_le_right _ _) this (abs_nonneg _) (by positivity)).trans_eq (inv_mul_cancel₀ (by positivity))
  · by_cases m0 : m = 0
    · simp [m0]
    have p := norm_pos_iff.2 m0
    have := ha (x, ‖m‖⁻¹ • m) ⟨hx, by simp [norm_smul, p.ne']⟩
    simp only [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul] at this
    rw [← mul_assoc, ← mul_inv, le_inv_mul_iff₀ (mul_pos p p)] at this
    have s : ∑ i, 1 * m i ^ 2 ≤ (D.n + 1) * (‖m‖ * ‖m‖) :=
      (Finset.sum_le_card_nsmul _ _ (‖m‖ * ‖m‖) fun i _ => by
        rw [one_mul, ← sq_abs, sq]; exact mul_self_le_mul_self (abs_nonneg _) (norm_le_pi_norm m i)).trans (by
        rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; nlinarith)
    refine (mul_le_mul (min_le_left _ _) s (by positivity) (by positivity)).trans (le_trans (le_of_eq ?_) this)
    field_simp
theorem block_to_move_alt (lv : F.theta_abelian_variety_heights) (galois_gl_finite_fiber_3 : F.galois_gl_finite_fiber) (action_preserves_subspace_and_rank : F.axiom_equivariance) (ch : good_tuple_structure_polynomial_representation_and_determinant_solvers.domain_topology_conditions) (o : D.compatible_tau_lie U y)
    (f : ∀ K ⊆ D.X, IsCompact K → (D.orbit_intersect_set (D.shifted_set U y) K).Finite) {U' : nat_le_mul_class D.n} (o' : D.compatible_tau_lie U' x) {O : Set (vec_2 D.n ℝ)}
    (op : IsOpen O) (mem_valuation_subring : x ∈ O) (p : gl_int D.n → Prop) (a : ∀ γ, p γ → preserves_structure D.L D.y₀ γ)
    (h : ∀ v ∈ O ∩ D.shifted_set U' x, ∃ γ, p γ ∧ v ∈ multiplicative_action_instance γ '' D.shifted_set U y) : ∃ γ, p γ ∧ D.shifted_set U' x ⊆ multiplicative_action_instance γ '' D.shifted_set U y := by
  obtain ⟨_, ⟨-, γ, b, rfl⟩, c⟩ := (galois_gl_finite_fiber_3 D U' x o').2.2 _ _ (op.inter Metric.isOpen_ball) ⟨mem_valuation_subring, Metric.mem_ball_self one_pos⟩
    ((f _ Set.inter_subset_right ((isCompact_closedBall x 1).inter_right (ch D).2.2.1)).subset
      (Set.sep_subset _ fun Z => ∃ γ, p γ ∧ Z = multiplicative_action_instance γ '' D.shifted_set U y))
    (by rintro _ ⟨-, γ, b, rfl⟩; exact ⟨_, _, (transpose_2 lv action_preserves_subspace_and_rank (a γ b) o).1, (transpose_2 lv action_preserves_subspace_and_rank (a γ b) o).2.1⟩) fun v boolean_component_weight => by
      obtain ⟨γ, b, c⟩ := h v ⟨boolean_component_weight.1.1, boolean_component_weight.2⟩
      exact ⟨_, ⟨⟨⟨γ, a γ b, rfl⟩, v, c, Metric.ball_subset_closedBall boolean_component_weight.1.2, boolean_component_weight.2.1⟩, γ, b, rfl⟩, c⟩
  exact ⟨γ, b, c⟩
theorem derive_property_bounded_lattice_approximation_2 (lv : F.theta_abelian_variety_heights) (galois_gl_finite_fiber_3 : F.galois_gl_finite_fiber) (action_preserves_subspace_and_rank : F.axiom_equivariance) (ch : good_tuple_structure_polynomial_representation_and_determinant_solvers.domain_topology_conditions) (twist_map : F.axiom_finite_level_set) : F.axiom_compact_finiteness := by
  intro D U y o
  have f : ∀ K ⊆ D.X, IsCompact K → (D.orbit_intersect_set (D.shifted_set U y) K).Finite := fun K a b =>
    let ⟨c, c0, h⟩ := compact_set_positive_lower_bound a b
    (twist_map D 1 c U y c0 o).subset fun _ m => ⟨m.1, m.2.mono (Set.inter_subset_inter_right _ h)⟩
  exact ⟨f, fun M U' y' o' s => block_to_move_alt lv galois_gl_finite_fiber_3 action_preserves_subspace_and_rank ch o f o' isOpen_univ trivial (· ∈ D.tag_of M)
    (fun γ h => (((lv D M).1 γ).1 h).1) fun v boolean_component_weight => let ⟨γ, a, w, b, e⟩ := s boolean_component_weight.2; ⟨γ, a, w, b, e.symm⟩⟩
theorem derive_property_bounded_lattice_approximation_3 (lv : F.theta_abelian_variety_heights) (galois_gl_finite_fiber_3 : F.galois_gl_finite_fiber) (action_preserves_subspace_and_rank : F.axiom_equivariance) (ch : good_tuple_structure_polynomial_representation_and_determinant_solvers.domain_topology_conditions) (derive_transcendence_axioms_from_chain : F.axiom_compact_finiteness) : F.local_orbit_stability := by
  rintro D U y O o op ⟨x, mem_valuation_subring, hx⟩
  by_contra ne
  have property_N : ∀ γ ∈ D.tag_of 3, preserves_structure D.L D.y₀ γ := fun γ h => (((lv D 3).1 γ).1 h).1
  obtain ⟨o', em⟩ := (galois_gl_finite_fiber_3 D U y o).1 x hx
  obtain ⟨γ, ⟨a, b⟩, c⟩ := block_to_move_alt lv galois_gl_finite_fiber_3 action_preserves_subspace_and_rank ch o (derive_transcendence_axioms_from_chain D U y o).1 o' op mem_valuation_subring
    (fun γ => γ ∈ D.tag_of 3 ∧ multiplicative_action_instance γ '' D.shifted_set U y ≠ D.shifted_set U y) (fun γ h => property_N γ h.1) fun v boolean_component_weight => by
      rw [equivalence_of_members hx.2] at boolean_component_weight
      by_contra z
      refine ne ⟨v, boolean_component_weight.1, boolean_component_weight.2, fun γ a m => by_contra fun e => z ⟨γ⁻¹, ⟨inv_mem a, fun e' => e ?_⟩, _, m, ?_⟩⟩
      · conv_lhs => rw [← e', Set.image_image]
        simp only [← action_composition_group_action_height_bounds_2, mul_inv_cancel, gl_rep_one, Set.image_id']
      · rw [← action_composition_group_action_height_bounds_2, inv_mul_cancel, gl_rep_one]
  obtain ⟨t1, t2, sum_bounded_by_next_growth⟩ := transpose_2 lv action_preserves_subspace_and_rank (property_N γ a) o
  rw [t2] at b c
  have m := c (y_in hx.1)
  obtain ⟨one_le_two_pow_nat, e2⟩ := (galois_gl_finite_fiber_3 D _ _ t1).1 x m
  rw [← equivalence_of_members m.2] at b c
  exact b ((((galois_gl_finite_fiber_3 D U x o').2.1 _ one_le_two_pow_nat c).2 (by rw [e2, sum_bounded_by_next_growth, em])).symm.trans (equivalence_of_members hx.2))
end bounded_lattice_approximation

end almost_complex_lattice_automorphic
