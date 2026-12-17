import Proofs.admissible_action_growth
import Proofs.torus_norm_determinant
import Proofs.matrix_trace_growth_bounds
import Proofs.orbit_separation_action
import Proofs.lie_algebra_zilber_pink

set_option autoImplicit false
noncomputable section
namespace automorphic_forms_lie_algebra.delta_to_real_matrix_properties
open Matrix Complex automorphic_forms automorphic_forms.sl2_triple_structure_analytic_structural_axioms automorphic_forms.integer_matrix_properties automorphic_forms.prop_canonical_bound
open matrix_quadratic_form_bounds (triplet_structure matrix_over multiplicative_submultiplicative Lie fin_g_coproduct multiplicative_action_instance den is_eigenvalue_condition h_omega_set symm_implies cast_to_complex toR omega_is_good good_sequence_properties product_height real_span_lie mono_order anti_commutes_with_J inverse_sq_list symplectic_action_axiom pade_approximation_main analytic_coordinate_subalgebra neg_j_times_tau compatible_tau_lie shifted_set)
open almost_complex_lattice_automorphic (structure_alt_jac ad transpose_relation special_mu_set affine_set good_dim period_domain_seminorm_axiom_bundle matrix_factorization_of_submodule preserves_structure galois_scheme_definitions)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g n m : ℕ} {L : structure_alt_jac n} {J₀ : Fin n → ℝ}

variable {𝔥 : Lie g}

theorem map_preserves_multiplication_delta_to_real_matrix_properties (δ δ' : multiplicative_submultiplicative g) : delta_to_real_matrix (δ * δ') = delta_to_real_matrix δ * delta_to_real_matrix δ' := Matrix.map_mul (f := Int.castRingHom ℝ)
theorem map_preserves_identity_delta_to_real_matrix_properties : delta_to_real_matrix (1 : multiplicative_submultiplicative g) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one

theorem predicate_implication {δ : multiplicative_submultiplicative g} (h : δ ∈ nonvanishing_on_set_homogeneous_polynomial_nonvanishing 𝔥) : seminorm_structure 𝔥 (delta_to_real_matrix δ) := by
  induction h using Subgroup.closure_induction with
  | mem _ h => exact h
  | one => exact fun A a => ⟨A, a, by rw [map_preserves_identity_delta_to_real_matrix_properties, one_mul, mul_one]⟩
  | mul x y _ _ hx hy =>
    intro A a
    obtain ⟨B, b, e⟩ := hy A a
    obtain ⟨C, c, e'⟩ := hx B b
    exact ⟨C, c, by rw [map_preserves_multiplication_delta_to_real_matrix_properties, mul_assoc, e, ← mul_assoc, e', mul_assoc]⟩
  | inv x _ hx =>
    have i_two_ge_one : delta_to_real_matrix x * delta_to_real_matrix x⁻¹ = 1 := by rw [← map_preserves_multiplication_delta_to_real_matrix_properties, mul_inv_cancel, map_preserves_identity_delta_to_real_matrix_properties]
    have inv_gamma_mul_eq_one : delta_to_real_matrix x⁻¹ * delta_to_real_matrix x = 1 := by rw [← map_preserves_multiplication_delta_to_real_matrix_properties, inv_mul_cancel, map_preserves_identity_delta_to_real_matrix_properties]
    have inj : Function.Injective (toR (g := g)) := Matrix.map_injective (Rat.cast_injective (α := ℝ))
    let f := (LinearMap.mulLeft ℚ (omega_is_good x.1)).comp (LinearMap.mulRight ℚ (omega_is_good (x⁻¹).1))
    have z : ∀ y : multiplicative_submultiplicative g, toR (omega_is_good y.1) = delta_to_real_matrix y := fun y => Matrix.ext fun _ _ => Rat.cast_intCast _
    have weight_div_mul_left : ∀ A B : matrix_over g ℚ, toR (A * B) = toR A * toR B := fun A B => Matrix.map_mul (f := Rat.castHom ℝ)
    have e : ∀ A, toR (f A) = delta_to_real_matrix x * (toR A * delta_to_real_matrix x⁻¹) := fun A => by rw [← z, ← z, ← weight_div_mul_left, ← weight_div_mul_left]; rfl
    have e' : ∀ A, delta_to_real_matrix x⁻¹ * toR (f A) = toR A * delta_to_real_matrix x⁻¹ := fun A => by rw [e, ← mul_assoc, inv_gamma_mul_eq_one, one_mul]
    have mp : ∀ A ∈ 𝔥.toSubmodule, f A ∈ 𝔥.toSubmodule := fun A a => by
      obtain ⟨B, b, u⟩ := hx A a
      rwa [inj ((e A).trans (((mul_assoc _ _ _).symm.trans (congrArg (· * delta_to_real_matrix x⁻¹) u)).trans
        ((mul_assoc _ _ _).trans (by rw [i_two_ge_one]; exact mul_one (toR B)))))]
    intro A a
    obtain ⟨B, u⟩ := LinearMap.injective_iff_surjective.1 (show Function.Injective (f.restrict mp) from fun B B' u =>
      Subtype.ext (inj (by
        rw [← mul_one (toR B.1), ← inv_gamma_mul_eq_one, ← mul_assoc, ← e', show f B.1 = f B'.1 from congrArg Subtype.val u, e', mul_assoc,
          inv_gamma_mul_eq_one, mul_one]))) ⟨A, a⟩
    exact ⟨B.1, B.2, (show f B.1 = A from congrArg Subtype.val u) ▸ e' B.1⟩

theorem lattice_polarization_property (ac : galois_height_theory) (gamma_existence_2 : main_hypothesis_part_two) {τ₀ : triplet_structure g} (h : good_sequence_properties 𝔥 τ₀) (h0 : τ₀ ∈ h_omega_set 𝔥) :
    theta_structure_torus_fourier_theta_series 𝔥 (fun δ : nonvanishing_on_set_homogeneous_polynomial_nonvanishing 𝔥 => multiplicative_action_instance δ.1.1) (fun δ τ => (den δ.1.1 τ).det) 1 := by
  obtain ⟨a1, a2, -⟩ := ac g
  let ι : nonvanishing_on_set_homogeneous_polynomial_nonvanishing 𝔥 →* symplecticGroup (Fin g) ℝ := MonoidHom.mk' (fun δ => ⟨delta_to_real_matrix δ.1, a2 _⟩) fun _ _ => Subtype.ext (map_preserves_multiplication_delta_to_real_matrix_properties _ _)
  have d := gamma_existence_2 g 𝔥 ι.range h.2.1 ⟨_, h0⟩ (by rintro _ ⟨δ, rfl⟩; exact predicate_implication δ.2)
    ⟨{1}, fun ⟨_, δ, e⟩ => ⟨1, Finset.mem_singleton_self _, δ.1, by rw [inv_one, mul_one]; exact congrArg Subtype.val e.symm⟩⟩
    ⟨1, one_pos, fun δ _ u => ⟨ι.rangeRestrict ⟨δ, Subgroup.subset_closure u⟩, rfl⟩⟩
  have e1 : (fun δ : nonvanishing_on_set_homogeneous_polynomial_nonvanishing 𝔥 => multiplicative_action_instance δ.1.1) = fun δ => extend_y_to_sum_type (ι.rangeRestrict δ).1.1 := funext₂ fun δ τ => (a1 δ.1 τ).1.symm
  have e2 : (fun (δ : nonvanishing_on_set_homogeneous_polynomial_nonvanishing 𝔥) τ => (den δ.1.1 τ).det) = fun δ τ => (lower_left_block_action (ι.rangeRestrict δ).1.1 τ).det :=
    funext₂ fun δ τ => congrArg det (a1 δ.1 τ).2.symm
  rw [e1, e2]
  refine ⟨d.sp, d.ne, one_pos, fun τ u => ⟨?_, fun γ => ⟨((d.mul τ u).2 _).1, fun δ => ?_⟩⟩, fun γ => d.jet_implies _,
    fun γ => d.rat _, fun γ => d.teichm_ller_lift _, ⊤, 1, inferInstance, inferInstance, one_pos, fun γ _ => ⟨γ.1, fun τ _ =>
      ⟨(a1 _ τ).1, (congrArg det (a1 _ τ).2).trans (pow_one _).symm⟩⟩, fun δ _ u => ⟨⟨δ, Subgroup.subset_closure u⟩,
        trivial, fun τ _ => ⟨(a1 _ τ).1, (congrArg det (a1 _ τ).2).trans (pow_one _).symm⟩⟩⟩
  · simp only [map_one]
    exact (d.mul τ u).1
  · simp only [map_mul]
    exact ((d.mul τ u).2 _).2 _

theorem norm_formula_via_trace (τ : triplet_structure g) : trace_norm_weight τ = 1 + ((neg_j_times_tau τ)ᵀ * neg_j_times_tau τ).trace := by
  rw [neg_j_times_tau, transpose_neg, neg_mul_neg, transpose_mul, J_transpose, mul_assoc, ← mul_assoc (-_), neg_mul, J_squared, neg_neg,
    one_mul, trace_norm_weight]

theorem nonunit_iff_valuation_lt_one {τ₀ : triplet_structure g} (h : τ₀ ∈ symm_implies g) : structure_admissible_data 𝔥 fun τ => (τ.map im).det / ‖mul_preservation τ τ₀‖ ^ 2 := by
  obtain ⟨κ, kappa_injective, hκ⟩ : ∃ κ : ℝ, 0 < κ ∧ ∀ τ ∈ symm_implies g, (τ.map im).det / ‖mul_preservation τ τ₀‖ ^ 2 = (κ * avg_det (neg_j_times_tau τ) (neg_j_times_tau τ₀))⁻¹ :=
    ⟨2 ^ g * q_nonneg τ₀ ^ 2, mul_pos (by positivity) (pow_pos (norm_positive_and_squared h).1 2), fun τ u => by
      have a := (norm_positive_and_squared h).1.ne'
      have b := u.2.det_pos.ne'
      rw [← (height_sq_identity ⟨τ, u⟩ ⟨τ₀, h⟩).1, basis_matrices, t_pow_r_eq, div_pow, mul_pow, sq (q_nonneg τ), (norm_positive_and_squared u).2, ← inv_div]
      congr 1
      field_simp⟩
  have en : ∀ τ : triplet_structure g, 1 ≤ trace_norm_weight τ ∧ ∀ i j, |neg_j_times_tau τ i j| ≤ trace_norm_weight τ := fun τ => norm_formula_via_trace τ ▸ matrix_trace_polynomial_growth.trace_bound_entries (neg_j_times_tau τ)
  obtain ⟨N, hN⟩ : ∃ N, N = Fintype.card (fin_g_coproduct g) := ⟨_, rfl⟩
  have t0 := (en τ₀).1
  refine ⟨κ * (N.factorial * trace_norm_weight τ₀ ^ N) + κ⁻¹ ^ (N + 4) * (1 + N * (N * (8 * trace_norm_weight τ₀) ^ 2)), N + 4, by omega, fun τ u => ?_⟩
  obtain ⟨d1, -, d2, -⟩ := bilinear_form_comparison_bounds h u.1
  rw [avg_det_symmetric] at d1 d2
  have t1 := (en τ).1
  have d3 : avg_det (neg_j_times_tau τ) (neg_j_times_tau τ₀) ≤ N.factorial * trace_norm_weight τ₀ ^ N * trace_norm_weight τ ^ (N + 4) := by
    have := Matrix.det_le (abv := AbsoluteValue.abs) (A := (2 : ℝ)⁻¹ • (neg_j_times_tau τ + neg_j_times_tau τ₀)) (x := trace_norm_weight τ₀ * trace_norm_weight τ) fun i j => by
      have a := abs_le.1 ((en τ).2 i j)
      have b := abs_le.1 ((en τ₀).2 i j)
      have c := mul_nonneg (sub_nonneg.2 t0) (sub_nonneg.2 t1)
      exact abs_le.2 (show -(trace_norm_weight τ₀ * trace_norm_weight τ) ≤ 2⁻¹ * (neg_j_times_tau τ i j + neg_j_times_tau τ₀ i j) ∧ 2⁻¹ * (neg_j_times_tau τ i j + neg_j_times_tau τ₀ i j) ≤ trace_norm_weight τ₀ * trace_norm_weight τ from
        ⟨by nlinarith, by nlinarith⟩)
    rw [← hN, nsmul_eq_mul, mul_pow, ← mul_assoc] at this
    exact ((le_abs_self _).trans this).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ t1 (by omega)) (by positivity))
  have D4_vec_mul_injective : trace_norm_weight τ ≤ (1 + N * (N * (8 * trace_norm_weight τ₀) ^ 2)) * avg_det (neg_j_times_tau τ) (neg_j_times_tau τ₀) ^ 4 := by
    have p := ((matrix_quadratic_form_bounds.period_domain_axiom_holds_matrix_quadratic_form_bounds g).1 τ u.1).2.2.1
    have dg : ∀ i, neg_j_times_tau τ i i ≤ 4 * avg_det (neg_j_times_tau τ) (neg_j_times_tau τ₀) ^ 2 * trace_norm_weight τ₀ := fun i => le_trans (by simpa using d2 (Pi.single i 1))
      (mul_le_mul_of_nonneg_left ((le_abs_self _).trans ((en τ₀).2 i i)) (by positivity))
    have of : ∀ i j, neg_j_times_tau τ i j * neg_j_times_tau τ i j ≤ (8 * trace_norm_weight τ₀) ^ 2 * avg_det (neg_j_times_tau τ) (neg_j_times_tau τ₀) ^ 4 := fun i j => by
      have s : neg_j_times_tau τ j i = neg_j_times_tau τ i j := p.1.apply i j
      have a := p.posSemidef.dotProduct_mulVec_nonneg (Pi.single i 1 + Pi.single j 1)
      have b := p.posSemidef.dotProduct_mulVec_nonneg (Pi.single i 1 - Pi.single j 1)
      simp only [star_trivial, mulVec_add, mulVec_sub, add_dotProduct, sub_dotProduct, single_dotProduct, one_mul,
        mulVec_single_one, Pi.add_apply, Pi.sub_apply, col_apply, s] at a b
      have c : 0 ≤ avg_det (neg_j_times_tau τ) (neg_j_times_tau τ₀) ^ 2 * trace_norm_weight τ₀ := by positivity
      exact (sq _).ge.trans ((sq_le_sq' (b := 8 * trace_norm_weight τ₀ * avg_det (neg_j_times_tau τ) (neg_j_times_tau τ₀) ^ 2) (by linarith [dg i, dg j])
        (by linarith [dg i, dg j])).trans_eq (by ring))
    have := Finset.sum_le_card_nsmul Finset.univ _ _ fun j _ => Finset.sum_le_card_nsmul Finset.univ _ _ fun i _ => of i j
    rw [Finset.card_univ, ← hN, nsmul_eq_mul, nsmul_eq_mul] at this
    rw [norm_formula_via_trace, add_mul, one_mul]
    exact add_le_add (one_le_pow₀ d1) (le_trans this (le_of_eq (by ring)))
  beta_reduce
  rw [hκ τ u.1]
  generalize avg_det (neg_j_times_tau τ) (neg_j_times_tau τ₀) = D at *
  refine ⟨by positivity, ?_, le_trans ?_ (le_add_of_nonneg_left (by positivity))⟩
  · rw [mul_right_comm, ← div_eq_mul_inv, one_le_div (by positivity), add_mul, mul_assoc κ]
    exact (mul_le_mul_of_nonneg_left d3 kappa_injective.le).trans (le_add_of_nonneg_right (by positivity))
  · rw [mul_inv, mul_pow, mul_assoc, inv_pow D]
    exact mul_le_mul_of_nonneg_left ((inv_mul_le_iff₀' (by positivity)).2 (D4_vec_mul_injective.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ d1 (by omega)) (by positivity)))) (by positivity)

theorem implies_delta_to_real_matrix_properties (gamma_existence_2 : main_hypothesis_part_two) : invariance_and_det_implies_det_invariance_automorphic_forms_lie_algebra := by
  intro ac analytic_implies_invariance_instance g 𝔥 τ₀ h
  have l1 := matrix_quadratic_form_bounds.period_domain_axiom_holds_matrix_quadratic_form_bounds
  have h_eigenvalue_condition : ∀ τ ∈ h_omega_set 𝔥, is_eigenvalue_condition τ (cast_to_complex τ) := fun τ u => (((l1 g).1 τ u.1).2.2.2.2 _).2 rfl
  have h0 : τ₀ ∈ h_omega_set 𝔥 := ⟨h.1, _, h.2.2, (((l1 g).1 τ₀ h.1).2.2.2.2 _).2 rfl⟩
  have d := lattice_polarization_property ac gamma_existence_2 h h0
  have K := equiv_extension_pointwise_iff (fun γ τ u => by
    rw [← ((ac g).1 γ τ).1, ← ((ac g).1 γ τ).2]; exact ((((ac g).2.2.2 _ ((ac g).2.1 γ)).2.2 τ u).2.2.1)) (nonvanishing_on_set_homogeneous_polynomial_nonvanishing 𝔥)
  have hn : ∀ τ ∈ h_omega_set 𝔥, mul_preservation τ τ₀ ≠ 0 := fun τ u => K.kernel_nonzero ⟨τ, u.1⟩ ⟨τ₀, h.1⟩
  have hh : Differentiable ℂ fun τ : Fin g → Fin g → ℂ => mul_preservation (of τ) τ₀ := by
    simp only [mul_preservation, det_apply', Matrix.smul_apply, Matrix.sub_apply, of_apply, smul_eq_mul]
    fun_prop
  have D : quaternion_structure 𝔥 (fun δ : nonvanishing_on_set_homogeneous_polynomial_nonvanishing 𝔥 => multiplicative_action_instance δ.1.1) (fun δ τ => (den δ.1.1 τ).det * mul_preservation (multiplicative_action_instance δ.1.1 τ) τ₀ * (mul_preservation τ τ₀)⁻¹)
      fun τ => (τ.map im).det / ‖mul_preservation τ τ₀‖ ^ 2 := by
    refine ⟨d.sp, d.ne, fun τ u => ⟨(d.mul τ u).1, fun γ => ⟨action_closes_on_set d γ u, fun δ => ⟨map_mul_distrib d δ γ u, ?_⟩⟩⟩,
      fun γ => ⟨(DifferentiableOn.mul (d.jet_implies γ).1 (hh.comp_differentiableOn (differentiableOn_pi.2 fun p =>
        differentiableOn_pi.2 fun q => (d.jet_implies γ).2 p q))).mul (hh.differentiableOn.inv fun τ u => hn _ u), (d.jet_implies γ).2⟩,
      fun γ => (d.rat γ).imp fun φ ⟨ψ, u, v⟩ => ⟨ψ, u, fun τ w =>
        ((((l1 g).1 _ (action_closes_on_set d γ w).1).2.2.2.2 _).1 (v τ w _ (h_eigenvalue_condition τ w))).symm⟩, fun γ τ u => ?_, nonunit_iff_valuation_lt_one h.1,
      Set.Finite.subset (s := (MulAction.stabilizer (nonvanishing_on_set_homogeneous_polynomial_nonvanishing 𝔥) (⟨τ₀, h.1⟩ : symm_implies g) : Set (nonvanishing_on_set_homogeneous_polynomial_nonvanishing 𝔥))) (K.fin ⟨τ₀, h.1⟩)
        fun δ u => Subtype.ext (u τ₀ h0),
      ⊤, inferInstance, fun γ _ => ⟨γ.1, γ.2, fun _ _ => rfl⟩⟩
    · obtain ⟨e1, e2⟩ := ((d.mul τ u).2 γ).2 δ
      have := hn _ (action_closes_on_set d γ u)
      beta_reduce at e1 e2 this ⊢
      rw [e1, e2]
      field_simp
    · have e := d.teichm_ller_lift γ τ u
      have := norm_ne_zero_iff.2 (hn _ (action_closes_on_set d γ u))
      beta_reduce at e this ⊢
      rw [pow_one, pow_one] at e
      rw [← e, norm_mul, norm_mul, norm_inv]
      field_simp
  refine ⟨d, fun Γ W => ⟨fun c => ?_, fun c => ?_⟩⟩
  · obtain ⟨c1, c2⟩ := separation_property_iff.1 c
    refine ⟨separation_property_iff.2 ⟨c1, fun τ u v => (c2 τ u v).imp fun f w => ⟨?_, w.2⟩⟩,
      (orbit_stabilizer_invariance_iff d c1).2 fun γ u τ v => by_contra fun n => ?_⟩
    · obtain ⟨k, f1, -, C, e, l_fixes_vector_c⟩ := w.1
      refine ⟨f1, 1 + |C| * g.factorial ^ k, e + g * k, fun τ u => ?_⟩
      obtain ⟨t1, t2⟩ : 1 ≤ trace_norm_weight τ ∧ ∀ i j, |cast_to_complex τ i j| ≤ trace_norm_weight τ := matrix_trace_polynomial_growth.trace_bound_entries (cast_to_complex τ)
      have p := u.1.2.det_pos
      have a : ‖f τ‖ ^ 2 * (τ.map im).det ^ (1 * k) ≤ C * trace_norm_weight τ ^ e := l_fixes_vector_c τ u _ (h_eigenvalue_condition τ u)
      have b := Matrix.det_le (abv := AbsoluteValue.abs) (A := (τ.map im)⁻¹) fun i j => t2 (.inr i) (.inl j)
      rw [det_nonsing_inv, Ring.inverse_eq_inv', Fintype.card_fin, nsmul_eq_mul] at b
      rw [one_mul, ← le_mul_inv_iff₀ (by positivity), ← inv_pow] at a
      have c : ‖f τ‖ ^ 2 ≤ |C| * trace_norm_weight τ ^ e * (g.factorial * trace_norm_weight τ ^ g) ^ k := a.trans (mul_le_mul
        (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)) (pow_le_pow_left₀ (by positivity)
          ((le_abs_self _).trans b) k) (by positivity) (by positivity))
      rw [add_mul, one_mul]
      exact le_trans (b := 1 + ‖f τ‖ ^ 2) (by nlinarith [sq_nonneg (‖f τ‖ - 1), norm_nonneg (f τ)])
        (add_le_add (one_le_pow₀ t1) (c.trans_eq (by ring)))
    · obtain ⟨f, ⟨k, f1⟩, f2, l_fixes_vector_c⟩ := c2 _ (action_closes_on_set d γ (c1 v)) n
      exact f2 ((f1.inv γ u τ (c1 v)).trans (mul_eq_zero_of_right _ (l_fixes_vector_c τ v)))
  obtain ⟨c1, c2⟩ := separation_property_iff.1 ((analytic_implies_invariance_instance g 𝔥 _ _ _ _ D Γ W).2 c)
  refine separation_property_iff.2 ⟨c1, fun τ u v => ?_⟩
  obtain ⟨f, ⟨k, f1, f2, C, l_fixes_vector_c⟩, w_of_EE_identity, w_of_WEx_identity⟩ := c2 τ u v
  refine ⟨fun σ => f σ * (mul_preservation σ τ₀)⁻¹ ^ k, ⟨k, DifferentiableOn.mul f1 ((hh.differentiableOn.inv fun τ u => hn _ u).pow k),
    fun γ x σ y => ?_, C, 0, fun σ y _ _ => ?_⟩, mul_ne_zero w_of_EE_identity (pow_ne_zero k (inv_ne_zero (hn τ u))),
    fun σ y => mul_eq_zero_of_left (w_of_WEx_identity σ y) _⟩
  · have e := f2 γ x σ y
    have := hn _ (action_closes_on_set d γ y)
    beta_reduce at e this ⊢
    rw [e, mul_pow, mul_pow, inv_pow (mul_preservation (multiplicative_action_instance _ _) _)]
    field_simp
  · refine le_trans (le_of_eq ?_) ((l_fixes_vector_c σ y).trans_eq (by rw [pow_zero, mul_one]))
    beta_reduce
    rw [norm_mul, norm_pow, norm_inv, div_eq_mul_inv]
    ring

end automorphic_forms_lie_algebra.delta_to_real_matrix_properties
