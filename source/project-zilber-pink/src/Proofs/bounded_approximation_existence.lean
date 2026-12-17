import Proofs.iterated_power_inequalities
import Proofs.matrix_entry_bounds_3
import Proofs.diophantine_approximation_bound_2
import Proofs.lie_algebra_entry_bound
import Proofs.hermitian_pos_semidefinite

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace almost_complex_lattice_automorphic.transfer_structure_congruence.integral_lift_result
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic
open almost_complex_lattice_automorphic.bounded_lattice_approximation (embedding_mul_vec)
open bilinear_form_shift_operator (map_int_to_rat)
attribute [local irreducible] fast_growing_bounds_algebraic.A approximation_growth_bounds.E
variable {n : ℕ} {U V W : nat_le_mul_class n} {X Y : ℕ}
theorem centralizer_span_property {normalized_valuation_ratio_diophantine_approximation_and_valuation : ℕ} (f_preserves_bound : fast_growing_bounds_algebraic.growth_param_conditions normalized_valuation_ratio_diophantine_approximation_and_valuation) (l : n ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation) : ∃ c ≤ fast_growing_bounds_algebraic.A 3 normalized_valuation_ratio_diophantine_approximation_and_valuation, ∀ (W : nat_le_mul_class n) X, involutive_structure W X → bounded_rational_submodule W ((X + 2) ^ c) := by
  obtain ⟨c, c1, H⟩ := bilinear_form_shift_operator.Z.submodule_diophantine_bound_matrix_diophantine_approximation (Fin n) normalized_valuation_ratio_diophantine_approximation_and_valuation f_preserves_bound (by simpa)
  refine ⟨c, fast_growing_bounds_algebraic.approximation_valuation_bounds.single_finsupp_probabilistic_independence_bounds f_preserves_bound c1, fun W X ⟨S, b, e⟩ x hx => ?_⟩
  have t : ∀ (A : sq_matrix n ℚ) s, (A * diagonal s).trace = A.diag ⬝ᵥ s := fun A s => by simp [trace, dotProduct]
  have := (H (Submodule.span ℚ ((fun s => diagonal (cast_vec_int_to_rat s)) '' S)) X X.cast_nonneg (Submodule.span_mono (by
    rintro _ ⟨s, m, rfl⟩
    refine ⟨Submodule.subset_span ⟨s, m, rfl⟩, diagonal s, (diagonal_map Int.cast_zero).symm, fun i j => ?_⟩
    rw [diagonal_apply]
    split_ifs
    · exact_mod_cast b s m i
    · simp))).1 (show diagonal x ∈ bilinear_form_shift_operator.ad_injective_via_dot_product _ from fun _ => bilinear_form_shift_operator.Z.trace_zero_on_span (by
      rintro _ ⟨s, m, rfl⟩
      rw [t, diag_diagonal]
      exact (e x).1 hx s m))
  rw [← diag_diagonal x]
  refine Submodule.mem_comap.1 ((Submodule.span_le (p := Submodule.comap (diagLinearMap _ ℚ ℚ) _)).2 ?_ this)
  rintro _ ⟨m, z, rfl, b'⟩
  exact Submodule.subset_span ⟨(e _).2 fun s k => (t (map_int_to_rat z) (cast_vec_int_to_rat s)).symm.trans (m _ (Submodule.subset_span ⟨s, k, rfl⟩)), z.diag, rfl,
    fun i => by exact_mod_cast b' i i⟩
theorem hilbert_irreducibility_wan268 {normalized_valuation_ratio_diophantine_approximation_and_valuation : ℕ} (f_preserves_bound : fast_growing_bounds_algebraic.growth_param_conditions normalized_valuation_ratio_diophantine_approximation_and_valuation) (l : n ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation) : ∃ c ≤ fast_growing_bounds_algebraic.A 3 normalized_valuation_ratio_diophantine_approximation_and_valuation, ∀ (V : nat_le_mul_class n) X, bounded_rational_submodule V X → involutive_structure V ((X + 2) ^ c) := by
  obtain ⟨c, c1, H⟩ := centralizer_span_property f_preserves_bound l
  refine ⟨c, c1, fun V X h => ?_⟩
  have m : ∀ w, w ∈ ⨅ x ∈ V, dot_product x ↔ ∀ x ∈ V, x ⬝ᵥ w = 0 := fun w => by simp only [Submodule.mem_iInf]; rfl
  have := H _ X ⟨{a | cast_vec_int_to_rat a ∈ V ∧ ∀ i, |a i| ≤ X}, fun _ => And.right, fun w => (m w).trans
    ⟨fun k s q => (dotProduct_comm _ _).trans (k _ q.1), fun k x q => (dotProduct_comm _ _).trans
      (lift_equiv (W := dot_product w) h (fun a p b => k a ⟨p, b⟩) q)⟩⟩
  refine ⟨{a | (cast_vec_int_to_rat a ∈ ⨅ x ∈ V, dot_product x) ∧ ∀ i, |a i| ≤ ((X + 2) ^ c : ℕ)}, fun _ => And.right,
    fun x => ⟨fun q s k => (m _).1 k.1 x q, fun k => by_contra fun q => ?_⟩⟩
  obtain ⟨f, f1, f2⟩ := Submodule.exists_dual_map_eq_bot_of_notMem q inferInstance
  have e : ∀ y, y ⬝ᵥ (fun i => f fun j => if i = j then 1 else 0) = f y := fun y => (f.pi_apply_eq_sum_univ y).symm
  exact f1 ((e x).symm.trans (lift_equiv (W := dot_product x) this (fun a p b => k a ⟨p, b⟩)
    ((m _).2 fun y q => (e y).trans (f2.le (Submodule.mem_map_of_mem q)))))
theorem discriminant_coefficient_bound {D : data_bundle_almost_complex_lattice_automorphic} {C : ℕ} (h : fast_growing_bounds_algebraic.gl_scaling_invariance.spectral_gap_data D C) (a : vec_2 D.n ℤ) (X : ℕ) (b : ∀ i, |a i| ≤ X) (i j) : |ad D.L ℤ a i j| ≤ (D.n * (X * C) : ℕ) := by
  rw [ad, Matrix.sum_apply]
  exact extract_witness_from_existential_bounded_field_degree_framework b fun l => (Int.natCast_natAbs _).symm.trans_le (Int.ofNat_le.2 (h.2 l i j))
theorem property_case_25 {C : ℕ} (f_preserves_bound : fast_growing_bounds_algebraic.growth_param_conditions C) {D : data_bundle_almost_complex_lattice_automorphic} (s : fast_growing_bounds_algebraic.gl_scaling_invariance.spectral_gap_data D C) : ∃ c ≤ fast_growing_bounds_algebraic.A 3 C, ∀ U X y, bounded_rational_submodule U X → D.compatible_tau_lie U y →
    ∃ N ≤ (D.n * (X * C) + 2) ^ c * (transpose_relation D.L ℤ).det.natAbs ^ 2, D.valuation_divisibility_property_bounded_integer_matrix_constructions U N := by
  have hC := discriminant_coefficient_bound s
  obtain ⟨c, c1, H⟩ := bilinear_form_shift_operator.Z.submodule_diophantine_bound_matrix_diophantine_approximation (Fin D.n) C f_preserves_bound (by simpa using s.1)
  refine ⟨c, fast_growing_bounds_algebraic.approximation_valuation_bounds.single_finsupp_probabilistic_independence_bounds f_preserves_bound c1, fun U X y h o => ?_⟩
  obtain ⟨N, ⟨triangular_action_conditions, d⟩, b⟩ := (H (U.map (ad_linear_map_simultaneous_diagonalization_lie D.L ℚ)) (D.n * (X * C) : ℕ) (Nat.cast_nonneg _) (Submodule.map_le_iff_le_comap.2
    (lift_equiv h fun a m b => Submodule.subset_span ⟨⟨_, m, rfl⟩, _, adjoint_commutes_with_coe a, fun i j => by exact_mod_cast hC a X b i j⟩))).2 (by
      rintro _ ⟨w, m, rfl⟩ k
      rw [bounded_lattice_approximation.lie_module_property o m fun a q => (ad_trace_bilinear_form _ _).trans (k _ ⟨a, q, rfl⟩), map_zero])
  have kappa_injective : ((transpose_relation D.L ℤ).det : ℚ) ≠ 0 := (Int.cast_det _).trans_ne (M_nonsingular (R := ℚ) D.mem)
  refine ⟨N * _, Nat.mul_le_mul_right _ (by exact_mod_cast b),
    mul_pos triangular_action_conditions (pow_pos (Int.natAbs_pos.2 (Int.cast_ne_zero.1 kappa_injective)) 2), fun a => ?_⟩
  obtain ⟨B, ⟨w, m, e⟩, k⟩ := d (ad D.L ℤ a)
  have e1 : cast_vec_int_to_rat (fun i => (ad D.L ℤ (Pi.single i 1) * B).trace) = map_int_to_rat (transpose_relation D.L ℤ) *ᵥ w := funext fun i => by
    have := ad_trace_bilinear_form (L := D.L) (cast_vec_int_to_rat (Pi.single i 1)) w
    rw [adjoint_commutes_with_coe, ad_eq_linear_map w, e, bilinear_form_shift_operator.Z.trace_int_cast_mul_commutes, show cast_vec_int_to_rat (Pi.single i 1) = Pi.single i 1 from funext fun j => by
      simp [cast_vec_int_to_rat, Pi.single_apply], single_one_dotProduct] at this
    exact this.symm
  have e2 : cast_vec_int_to_rat (((transpose_relation D.L ℤ).det • (transpose_relation D.L ℤ).adjugate) *ᵥ fun i => (ad D.L ℤ (Pi.single i 1) * B).trace) =
      ((transpose_relation D.L ℤ).det : ℚ) ^ 2 • w := by
    have := congrArg (Int.castRingHom ℚ).mapMatrix (smul_mul_assoc (transpose_relation D.L ℤ).det (transpose_relation D.L ℤ).adjugate (transpose_relation D.L ℤ))
    rw [adjugate_mul, map_mul, map_zsmul _ _ (_ • 1), map_zsmul _ _ 1, map_one] at this
    rw [embedding_mul_vec, e1, mulVec_mulVec]
    refine (congrArg (· *ᵥ w) this).trans ?_
    simp only [smul_mulVec, one_mulVec, pow_two, mul_smul, Int.cast_smul_eq_zsmul]
  refine ⟨_, e2 ▸ U.smul_mem _ m, fun x q => ?_⟩
  have := k _ ⟨x, q, rfl⟩
  rw [← adjoint_commutes_with_coe, ← e, ad_eq_linear_map, ← map_smul, ← map_sub, ← ad_eq_linear_map, ← ad_eq_linear_map, ← ad_trace_bilinear_form] at this
  rw [e2, Nat.cast_mul, Nat.cast_pow, Nat.cast_natAbs, Int.cast_abs, sq_abs, mul_comm, mul_smul, ← smul_sub, smul_dotProduct,
    this, smul_zero]
theorem main_result_instance_height_bounds_and_bounded_generators : fast_growing_bounds_algebraic.approximation_valuation_bounds.uniform_bound_statement_approximation_valuation_bounds_2 := fun D e f_preserves_bound s => by
  obtain ⟨a, _, ha⟩ := centralizer_span_property f_preserves_bound s.1
  obtain ⟨b, _, hb⟩ := hilbert_irreducibility_wan268 f_preserves_bound s.1
  have he := discriminant_coefficient_bound s
  obtain ⟨g, _, hd⟩ := property_case_25 f_preserves_bound s
  have := s.1
  have := fast_growing_bounds_algebraic.gl_scaling_invariance.det_natAbs_bound_lie_algebra_determinant_bounds_3 f_preserves_bound s
  have : e ≤ e := le_rfl
  have H : ∀ X, (D.n * (X * e) + 2) ^ g * (transpose_relation D.L ℤ).det.natAbs ^ 2 + ((X + 2) ^ b + 2) ^ a +
    (D.n * ((X + 2) ^ b * (D.n * (X * e))) + 2) ^ a ≤ (X + 2) ^ fast_growing_bounds_algebraic.A 30 e := fun X => by repeat' first | exact fast_growing_bounds_algebraic.approximation_valuation_bounds.x_le_pow_A_j_R f_preserves_bound | exact fast_growing_bounds_algebraic.approximation_valuation_bounds.le_pow_base_bound (fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_›) | exact fast_growing_bounds_algebraic.approximation_valuation_bounds.le_pow_base_bound (fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_›) | exact fast_growing_bounds_algebraic.approximation_valuation_bounds.le_pow_base_bound (fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide)) | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.approximation_valuation_bounds.semiconj_map f_preserves_bound | apply fast_growing_bounds_algebraic.approximation_valuation_bounds.mod_p_map f_preserves_bound | apply fast_growing_bounds_algebraic.approximation_valuation_bounds.pos_sqrt_matrix f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound
  refine ⟨_, le_rfl, fun U X h => ⟨fun y o => (hd U X y h o).imp fun N k => ⟨by have := H X; omega, k.2⟩, fun V h' => ?_⟩⟩
  obtain ⟨S, s1, s2⟩ := hb U X h
  obtain ⟨T, t1, t2⟩ := hb V X h'
  refine ⟨mono (ha _ ((X + 2) ^ b) ⟨S ∪ T, fun s m => m.elim (s1 s) (t1 s), fun x => ?_⟩) (by have := H X; omega),
    mono (ha _ (D.n * ((X + 2) ^ b * (D.n * (X * e)))) ⟨Set.image2 (fun s a => s ᵥ* ad D.L ℤ a) T
      {a | cast_vec_int_to_rat a ∈ U ∧ ∀ i, |a i| ≤ X}, ?_, fun z => ?_⟩) (by have := H X; omega)⟩
  · rw [Submodule.mem_inf, s2, t2, Set.forall_mem_union]
  · rintro _ ⟨s, m, a, q, rfl⟩ i
    exact extract_witness_from_existential_bounded_field_degree_framework (t1 s m) fun l => he a X q.2 l i
  · have : ∀ s a, z ⬝ᵥ cast_vec_int_to_rat (s ᵥ* ad D.L ℤ a) = (ad D.L ℚ (cast_vec_int_to_rat a) *ᵥ z) ⬝ᵥ cast_vec_int_to_rat s := fun s a => by
      rw [← mulVec_transpose, embedding_mul_vec, dotProduct_mulVec, ← mulVec_transpose, adjoint_commutes_with_coe]
      rfl
    simp only [mem_annihilator_iff_mul_vec, Set.forall_mem_image2, this]
    refine ⟨fun k s m a q => (t2 _).1 (k _ q.1) s m, fun k x q => ?_⟩
    rw [ad_antisymmetric_simultaneous_diagonalization_lie]
    exact neg_mem (lift_equiv (W := V.comap (ad D.L ℚ z).mulVecLin) h (fun a p r => by
      rw [Submodule.mem_comap, mulVecLin_apply, ad_antisymmetric_simultaneous_diagonalization_lie]; exact neg_mem ((t2 _).2 fun s m => k s m a ⟨p, r⟩)) q)
end almost_complex_lattice_automorphic.transfer_structure_congruence.integral_lift_result
namespace almost_complex_lattice_automorphic.transfer_structure_congruence.bounded_approximation_properties
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic almost_complex_lattice_automorphic.transfer_structure_congruence.integral_lift_result
open almost_complex_lattice_automorphic.bounded_lattice_approximation (embedding_mul_vec bilinear_form_antisymmetry_bounded_lattice_approximation)
open matrix_quadratic_form_bounds (int_matrix_to_real_matrix_quadratic_form_bounds)
open matrix_quadratic_form_bounds.gaussian_sum_period_domain.T (determinant_mul_lie_lattice_entry_bounds pair_height_add P_idempotent floor_log_theta_inverse_over_f)
attribute [local irreducible] fast_growing_bounds_algebraic.A approximation_growth_bounds.E
variable {n : ℕ} {D : data_bundle_almost_complex_lattice_automorphic} {U W : nat_le_mul_class D.n} {x y w z : vec_2 D.n ℝ} {N : ℕ} {v : sq_matrix D.n ℤ} {t : vec_2 D.n ℤ} {γ : gl_int D.n}
def pair_goodness_condition (D : data_bundle_almost_complex_lattice_automorphic) (P P' : gl_int D.n) (c : ℝ) := fast_growing_bounds_algebraic.gl_scaling_invariance.extract_witness_from_existential_bounded_field_degree_framework fun h : existence_of_special_jets ∧ 0 < c => h.1 D P P' c h.2
def single_polynomial_approximation_property (D : data_bundle_almost_complex_lattice_automorphic) (P : gl_int D.n) (c : ℝ) := fast_growing_bounds_algebraic.gl_scaling_invariance.extract_witness_from_existential_bounded_field_degree_framework fun h : def_integral_approximation_bound ∧ 0 < c => h.1 D P c h.2
theorem pairwise_approximation_from_bounds {normalized_valuation_ratio_diophantine_approximation_and_valuation : ℕ} (f_preserves_bound : fast_growing_bounds_algebraic.growth_param_conditions normalized_valuation_ratio_diophantine_approximation_and_valuation) {P P' : gl_int D.n} {c : ℝ} (hc : 0 < c) (_ : D.n ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation) (l : c⁻¹ ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation) (s : fast_growing_bounds_algebraic.pure_shimura_bounds_composite_structure normalized_valuation_ratio_diophantine_approximation_and_valuation P) (s' : fast_growing_bounds_algebraic.pure_shimura_bounds_composite_structure normalized_valuation_ratio_diophantine_approximation_and_valuation P') {b : ℕ}
    (u : fast_growing_bounds_algebraic.A 12 normalized_valuation_ratio_diophantine_approximation_and_valuation ≤ b) : pair_goodness_condition D P P' c b := by
  obtain ⟨C, c1, H⟩ := matrix_quadratic_form_bounds.gaussian_sum_period_domain.T.matrix_entry_bound_pair (κ := Fin D.n) matrix_quadratic_form_bounds.condition_implies_tau_property_matrix_quadratic_form_bounds hc (fast_growing_bounds_algebraic.gl_scaling_invariance.tower_one_lower_bound f_preserves_bound (j := 1)) (by simpa using fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound (j := 0) (fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_›) (fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_›))
    (l.trans (Nat.cast_le.2 (fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer le_rfl)))
  have hp : ∀ q : Fin D.n × Fin D.n, |(P'.1 q.1 q.2 : ℝ)| ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation := fun q => by exact_mod_cast (s' _ _).1
  have hp' : ∀ q : Fin D.n × Fin D.n, |(P⁻¹.1 q.1 q.2 : ℝ)| ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation := fun q => by exact_mod_cast (s _ _).2
  have := (fast_growing_bounds_algebraic.approximation_valuation_bounds.single_finsupp_probabilistic_independence_bounds (fast_growing_bounds_algebraic.gl_scaling_invariance.tower_one_lower_bound f_preserves_bound (j := 1)) (j := 5) le_rfl).trans_eq fast_growing_bounds_algebraic.gl_scaling_invariance.A_composition_law_bounded_growth_height_transcendence
  have : normalized_valuation_ratio_diophantine_approximation_and_valuation ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation := le_rfl
  have k : D.n * (D.n * (normalized_valuation_ratio_diophantine_approximation_and_valuation * (approximation_growth_bounds.E 5 (fast_growing_bounds_algebraic.A 1 normalized_valuation_ratio_diophantine_approximation_and_valuation) * 2)) * normalized_valuation_ratio_diophantine_approximation_and_valuation) ≤ fast_growing_bounds_algebraic.A 12 normalized_valuation_ratio_diophantine_approximation_and_valuation := by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound
  rintro x x' A B ν ⟨hx, χ, w⟩ ⟨hx', χ', w'⟩ e n0 t i j
  have b' := H _ _ χ χ' (P'⁻¹.1 * A * P.1) (P⁻¹.1 * B * P'.1) (2 * ν) w w' (by positivity) (by
    have c : ∀ (γ : gl_int D.n) (Z : sq_matrix D.n ℝ), int_matrix_to_real_matrix_quadratic_form_bounds γ.1 * (int_matrix_to_real_matrix_quadratic_form_bounds γ⁻¹.1 * Z) = Z := fun γ Z => by
      rw [← mul_assoc, show int_matrix_to_real_matrix_quadratic_form_bounds γ.1 * int_matrix_to_real_matrix_quadratic_form_bounds γ⁻¹.1 = 1 from (gl_int_to_matrix_R_inv γ).1, one_mul]
    change (int_matrix_to_real_matrix_quadratic_form_bounds P.1)ᵀ * _ * int_matrix_to_real_matrix_quadratic_form_bounds P.1 * _ = ((int_matrix_to_real_matrix_quadratic_form_bounds P'.1)ᵀ * _ * int_matrix_to_real_matrix_quadratic_form_bounds P'.1 * _)ᵀ
    simp only [determinant_mul_lie_lattice_entry_bounds, mul_assoc, c]
    simp only [transpose_mul, transpose_transpose, witt_trunc_lift hx', mul_assoc]
    rw [← mul_assoc (D.real_quadratic_operator x), ← e, mul_assoc]) (by
    rw [← determinant_mul_lie_lattice_entry_bounds, trace_int_cast_commutes, ← mul_assoc, trace_mul_comm]
    simp only [← mul_assoc, Units.mul_inv, one_mul, Units.mul_inv_cancel_right]
    linarith)
  have := product_of_powers_of_two_bound (B := P⁻¹.1) (product_of_powers_of_two_bound (A := P'.1) (fun i j => hp (i, j)) b') (fun i j => hp' (i, j)) i j
  rw [show P'.1 * (P'⁻¹.1 * A * P.1) * P⁻¹.1 = A by
    simp only [← mul_assoc, Units.mul_inv, one_mul, Units.mul_inv_cancel_right]] at this
  refine this.trans (le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (k.trans u)) n0.le))
  rw [Fintype.card_fin]
  push_cast
  refine le_of_le_of_eq (b := D.n * (D.n * (normalized_valuation_ratio_diophantine_approximation_and_valuation * (approximation_growth_bounds.E 5 (fast_growing_bounds_algebraic.A 1 normalized_valuation_ratio_diophantine_approximation_and_valuation) * (2 * ν))) * normalized_valuation_ratio_diophantine_approximation_and_valuation)) (by gcongr) (by ring)
theorem approximation_yields_bounded_solution {P : gl_int D.n} {c : ℝ} {C : ℕ} (H : single_polynomial_approximation_property D P c C) : ∀ U y N, D.approximable_by_witness P c y → D.compatible_tau_lie U y → D.valuation_divisibility_property_bounded_integer_matrix_constructions U N →
    bounded_rational_submodule U (C * N ^ 2) ∧ ∃ v, D.projection_structure_step_filtration_projection U N v ∧ ∀ i j, |(v i j : ℝ)| ≤ (C * N ^ 2 : ℕ) := by
  intro U y N r o d
  obtain ⟨v, b, h⟩ := H U y N r o d
  have b' : ∀ i j, |(v i j : ℝ)| ≤ (C * N ^ 2 : ℕ) := fun i j => (b i j).trans_eq (by push_cast; rfl)
  refine ⟨computable_pred_nat_le_computable_function_closure_5 ⟨d.1, h⟩ o fun i => Submodule.subset_span ⟨(h _).1, _, rfl, fun j => ?_⟩, v, ⟨d.1, h⟩, b'⟩
  rw [show (v *ᵥ Pi.single i 1) j = v j i by simp]
  exact_mod_cast b' j i
theorem combined_approximation_implies_main {normalized_valuation_ratio_diophantine_approximation_and_valuation : ℕ} (f_preserves_bound : fast_growing_bounds_algebraic.growth_param_conditions normalized_valuation_ratio_diophantine_approximation_and_valuation) (lv : F.theta_abelian_variety_heights) (le_H_plus_one_times_pi : F.gram_matrix_determinant) (galois_gl_finite_fiber_3 : F.galois_gl_finite_fiber) (field_descent_valuation_3 : F.field_descent_valuation) (action_preserves_subspace_and_rank : F.axiom_equivariance) (M_of : step_2_commutator_property) (s : fast_growing_bounds_algebraic.gl_scaling_invariance.spectral_gap_data D normalized_valuation_ratio_diophantine_approximation_and_valuation) {P P' : gl_int D.n} {c : ℝ}
    (h1 : single_polynomial_approximation_property D P c normalized_valuation_ratio_diophantine_approximation_and_valuation) (h2 : single_polynomial_approximation_property D P' c normalized_valuation_ratio_diophantine_approximation_and_valuation) (h3 : pair_goodness_condition D P P' c normalized_valuation_ratio_diophantine_approximation_and_valuation) (h4 : pair_goodness_condition D P' P' c normalized_valuation_ratio_diophantine_approximation_and_valuation) : fast_growing_bounds_algebraic.approximation_valuation_bounds.poly_consequence D P P' c (fast_growing_bounds_algebraic.A 50 normalized_valuation_ratio_diophantine_approximation_and_valuation) := by
  obtain ⟨a, _, ha⟩ := main_result_instance_height_bounds_and_bounded_generators D normalized_valuation_ratio_diophantine_approximation_and_valuation f_preserves_bound s
  replace h1 := approximation_yields_bounded_solution h1
  replace h2 := approximation_yields_bounded_solution h2
  have := s.1
  have : normalized_valuation_ratio_diophantine_approximation_and_valuation ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation := le_rfl
  have : ⌈(normalized_valuation_ratio_diophantine_approximation_and_valuation : ℝ)⌉₊ ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation := (Nat.ceil_natCast normalized_valuation_ratio_diophantine_approximation_and_valuation).le
  have : Fintype.card (Fin 3 × Fin D.n × Fin D.n) ≤ fast_growing_bounds_algebraic.A 2 normalized_valuation_ratio_diophantine_approximation_and_valuation := by
    simp only [Fintype.card_prod, Fintype.card_fin]; exact by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound
  have hk : ∀ X, (2 * (normalized_valuation_ratio_diophantine_approximation_and_valuation * X ^ 2 + ⌈(normalized_valuation_ratio_diophantine_approximation_and_valuation : ℝ)⌉₊ * (X + 1) + ⌈(normalized_valuation_ratio_diophantine_approximation_and_valuation : ℝ)⌉₊ * (D.n * (((normalized_valuation_ratio_diophantine_approximation_and_valuation * X ^ 2 + 2) ^ a + 2) ^ a) ^ 2 + 1)) + 1) ^
    Fintype.card (Fin 3 × Fin D.n × Fin D.n) ≤ (X + 2) ^ fast_growing_bounds_algebraic.A 50 normalized_valuation_ratio_diophantine_approximation_and_valuation := fun X => by repeat' first | exact fast_growing_bounds_algebraic.approximation_valuation_bounds.x_le_pow_A_j_R f_preserves_bound | exact fast_growing_bounds_algebraic.approximation_valuation_bounds.le_pow_base_bound (fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_›) | exact fast_growing_bounds_algebraic.approximation_valuation_bounds.le_pow_base_bound (fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_›) | exact fast_growing_bounds_algebraic.approximation_valuation_bounds.le_pow_base_bound (fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide)) | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.approximation_valuation_bounds.semiconj_map f_preserves_bound | apply fast_growing_bounds_algebraic.approximation_valuation_bounds.mod_p_map f_preserves_bound | apply fast_growing_bounds_algebraic.approximation_valuation_bounds.pos_sqrt_matrix f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound
  intro y U X Y r sc_inv_lam_pow_c d
  obtain ⟨-, -, ⟨u, hu, hz⟩, gamma_bound_to_self_bound, -⟩ := le_H_plus_one_times_pi D U y sc_inv_lam_pow_c.1
  obtain ⟨N, nb, mk_derivative_from_leibniz⟩ := (ha (D.exists_commute U) _ ((ha U _ (h1 U y X r sc_inv_lam_pow_c.1 d).1).2 ⊥ (show (⊥ : nat_le_mul_class D.n) ≤ _ from bot_le)).2).1 y gamma_bound_to_self_bound
  obtain ⟨v, predicate_from_base_condition⟩ := ((le_H_plus_one_times_pi D _ y gamma_bound_to_self_bound).2.1 N).1 mk_derivative_from_leibniz
  obtain ⟨S, S1, extended_structure_polynomial_ring_hom_triangulation⟩ := floor_log_theta_inverse_over_f (normalized_valuation_ratio_diophantine_approximation_and_valuation * X ^ 2 + ⌈(normalized_valuation_ratio_diophantine_approximation_and_valuation : ℝ)⌉₊ * (Y + 1) + ⌈(normalized_valuation_ratio_diophantine_approximation_and_valuation : ℝ)⌉₊ * (D.n * N ^ 2 + 1))
    (fun (d : Fin 3 × Fin D.n × Fin D.n → ℤ) (p : vec_2 D.n ℝ) => ∃ V t, D.compatible_tau_lie V p ∧ D.projection_structure_step_filtration_projection V X (of fun i j => d (0, i, j)) ∧
      root_data_structure D V t p ∧ ad D.L ℤ t = (of fun i j => d (1, i, j)) ∧ (N : ℝ) • p - int_matrix_to_real_matrix_quadratic_form_bounds (of fun i j => d (2, i, j)) *ᵥ y ∈ real_span_lie V) (by
    rintro d p q ⟨V, t, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A⟩ ⟨V', t', bound_iterated, k_leq_R_bound, card_le_two_pow_T, block_matrix_assembly, le_two_pow_T⟩
    obtain rfl := le_antisymm (computable_pred_nat_le_computable_function_closure_5 a2 a1 fun _ => (k_leq_R_bound.2 _).1) (computable_pred_nat_le_computable_function_closure_5 k_leq_R_bound bound_iterated fun _ => (a2.2 _).1)
    obtain rfl : t = t' := funext fun i => Int.cast_injective (α := ℚ) (congrFun (ad_L_injective_char_zero D.mem
      (by rw [adjoint_commutes_with_coe, adjoint_commutes_with_coe, a_le_t_minus_invR_times_J_with_Q, block_matrix_assembly] : ad D.L ℚ (cast_vec_int_to_rat t) = ad D.L ℚ (cast_vec_int_to_rat t'))) i)
    refine injectivity_on_fiber galois_gl_finite_fiber_3 bound_iterated ⟨a1.1, ((real_span_lie V).smul_mem_iff (zeta_eval_pair predicate_from_base_condition).ne').1 ?_⟩ a3 card_le_two_pow_T
    simpa only [smul_sub, sub_sub_sub_cancel_right] using sub_mem ackermann_bound_by_A le_two_pow_T)
  refine ⟨S, S1.trans (le_trans ?_ (hk _)), fun t x m γ hγ pi hY r' => ?_⟩
  · have := X.le_add_right Y
    have := Y.le_add_left X
    have : N ≤ ((normalized_valuation_ratio_diophantine_approximation_and_valuation * (X + Y) ^ 2 + 2) ^ a + 2) ^ a := nb.trans (by gcongr)
    gcongr
  have g := (((lv D 3).1 γ).1 hγ).1
  have j_invariant_formula := ((galois_gl_finite_fiber_3 D U y sc_inv_lam_pow_c.1).1 x m).1
  have o' := (bounded_lattice_approximation.transpose_2 lv action_preserves_subspace_and_rank g j_invariant_formula).1
  obtain ⟨-, v', h_ev_submodule_transfer, bound_iterated⟩ := h2 _ _ X r' o' (bounded_lattice_approximation.map_preserves_dependence g d)
  have p' := group_action_preserves_relation_bounded_approximation_properties_3 g pi
  have k_leq_R_bound := h4 _ _ _ _ (Y + 1 : ℕ) r' r' (ad_L_anticommutes_with (computable_snd_snd_triple p')) (by positivity) (by
    have : (γ.1 *ᵥ t) ⬝ᵥ transpose_relation D.L ℤ *ᵥ γ.1 *ᵥ t = fixed_subfield_def D t t := by
      conv_rhs => rw [fixed_subfield_def, ← M_invariant_under_int_symplectic g, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
      rfl
    rw [neg_mul, trace_neg, ← ad_trace_bilinear_form, this]
    exact_mod_cast ((neg_le_abs _).trans hY).trans (Int.le_add_one le_rfl))
  have card_le_two_pow_T := h3 _ _ (γ.1 * v) (v * γ⁻¹.1) (D.n * N ^ 2 + 1 : ℕ) r r' (by
    rw [determinant_mul_lie_lattice_entry_bounds, determinant_mul_lie_lattice_entry_bounds, transpose_mul, mul_assoc, inverse_transform_action g, ← mul_assoc, pow_four_le_two_pow predicate_from_base_condition (le_H_plus_one_times_pi D U x j_invariant_formula).2.2.2.1, ← mul_assoc]
    refine congrArg (· * _) (matrix_bilinear_form_injective fun a b => ?_)
    rw [← mulVec_mulVec, ← mulVec_mulVec, bilinear_form_antisymmetry_bounded_lattice_approximation, bilinear_form_antisymmetry_bounded_lattice_approximation, bounded_lattice_approximation.linear_form_agrees_on_coset gamma_bound_to_self_bound m.2 (poly_q_is predicate_from_base_condition b)]) (by positivity) (by
    rw [mul_assoc, Units.inv_mul_cancel_left]
    exact ad_H_is_diagonalizable predicate_from_base_condition gamma_bound_to_self_bound)
  refine extended_structure_polynomial_ring_hom_triangulation (fun q => ![v', ad D.L ℤ (γ.1 *ᵥ t), γ.1 * v] q.1 q.2.1 q.2.2) _ ?_ ⟨_, _, o', h_ev_submodule_transfer, p', rfl, ?_⟩
  · rintro ⟨l, i, j⟩
    fin_cases l
    exacts [(bound_iterated i j).trans (Nat.cast_le.2 (by omega)), (e_is (k_leq_R_bound i j)).trans (Nat.cast_le.2 (by omega)),
      (e_is (card_le_two_pow_T i j)).trans (Nat.cast_le.2 (by omega))]
  · have e := two_pow_le_ack_three predicate_from_base_condition gamma_bound_to_self_bound hz
    rw [mulVec_sub, Q_to_B gamma_bound_to_self_bound (poly_q_is predicate_from_base_condition u) fun z k => (p_ne_two_jet_integral_uniqueness predicate_from_base_condition u k).trans (mul_eq_zero_of_right _
      (((M_of D).2 y sc_inv_lam_pow_c.1.1).2.2 U ((field_descent_valuation_3 D U y).2 sc_inv_lam_pow_c).2.1 u hu z k)), sub_zero] at e
    change (N : ℝ) • int_matrix_to_real_matrix_quadratic_form_bounds γ.1 *ᵥ x - int_matrix_to_real_matrix_quadratic_form_bounds (γ.1 * v) *ᵥ y ∈ _
    rw [determinant_mul_lie_lattice_entry_bounds, ← mulVec_mulVec, ← mulVec_smul, ← mulVec_sub, e, ← smul_sub, ← sub_add]
    exact bounded_lattice_approximation.span_membership_under_map (Submodule.smul_mem _ _ (add_mem m.2 hu))
theorem main_property_at_level_50 {normalized_valuation_ratio_diophantine_approximation_and_valuation : ℕ} (f_preserves_bound : fast_growing_bounds_algebraic.growth_param_conditions normalized_valuation_ratio_diophantine_approximation_and_valuation) (lv : F.theta_abelian_variety_heights) (galois_gl_finite_fiber_3 : F.galois_gl_finite_fiber) (action_preserves_subspace_and_rank : F.axiom_equivariance) (implies_four_properties : polynomial_pairing) (s : fast_growing_bounds_algebraic.gl_scaling_invariance.spectral_gap_data D normalized_valuation_ratio_diophantine_approximation_and_valuation) (gamma_existence_2 : fast_growing_bounds_algebraic.bounded_approximation_properties_2.polynomial_set_property D normalized_valuation_ratio_diophantine_approximation_and_valuation) : fast_growing_bounds_algebraic.approximation_valuation_bounds.single_hyp_consequence D (fast_growing_bounds_algebraic.A 50 normalized_valuation_ratio_diophantine_approximation_and_valuation) := by
  obtain ⟨c, PP, ⟨hc, R⟩, -, h1⟩ := gamma_existence_2
  obtain ⟨a, _, ha⟩ := main_result_instance_height_bounds_and_bounded_generators D normalized_valuation_ratio_diophantine_approximation_and_valuation f_preserves_bound s
  have : normalized_valuation_ratio_diophantine_approximation_and_valuation ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation := le_rfl
  have hk : ∀ X, (((normalized_valuation_ratio_diophantine_approximation_and_valuation * X ^ 2 + 2) ^ a + normalized_valuation_ratio_diophantine_approximation_and_valuation * X ^ 2 + 2) ^ a + normalized_valuation_ratio_diophantine_approximation_and_valuation * X ^ 2 + 2) ^ a ≤ (X + 2) ^ fast_growing_bounds_algebraic.A 50 normalized_valuation_ratio_diophantine_approximation_and_valuation := fun X => by repeat' first | exact fast_growing_bounds_algebraic.approximation_valuation_bounds.x_le_pow_A_j_R f_preserves_bound | exact fast_growing_bounds_algebraic.approximation_valuation_bounds.le_pow_base_bound (fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_›) | exact fast_growing_bounds_algebraic.approximation_valuation_bounds.le_pow_base_bound (fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_›) | exact fast_growing_bounds_algebraic.approximation_valuation_bounds.le_pow_base_bound (fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide)) | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.approximation_valuation_bounds.semiconj_map f_preserves_bound | apply fast_growing_bounds_algebraic.approximation_valuation_bounds.mod_p_map f_preserves_bound | apply fast_growing_bounds_algebraic.approximation_valuation_bounds.pos_sqrt_matrix f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound
  intro U y x X N₁ o hm m d cast_to_complex
  obtain ⟨γ, hγ, P, hP, r⟩ := R x m.1
  have g := (((lv D 3).1 γ).1 hγ).1
  have o' := (bounded_lattice_approximation.transpose_2 lv action_preserves_subspace_and_rank g ((galois_gl_finite_fiber_3 D U y o).1 x m).1).1
  have e := (action_preserves_subspace_and_rank D D _ U y ((lv D 1).2 γ g) o).2.2.2.1
  rw [bounded_lattice_approximation.linear_action_on_integer_vector_matches_real_embedding] at e
  obtain ⟨V, a1, a2, d'⟩ := (((implies_four_properties D).2 x m.1).2 N₁ cast_to_complex).1 γ hγ
  obtain ⟨bound_iterated, k_leq_R_bound⟩ := good_filter o' (bounded_lattice_approximation.action_preserves_parabolic g o.1) (e ▸ Submodule.map_mono hm) ((bounded_lattice_approximation.transpose_2 lv action_preserves_subspace_and_rank g o).2.1.le ⟨x, m, rfl⟩).2 a1 a2
  have s1 := mono (Y := normalized_valuation_ratio_diophantine_approximation_and_valuation * (X + N₁) ^ 2) (approximation_yields_bounded_solution (h1 P hP).1 _ _ X r o' (bounded_lattice_approximation.map_preserves_dependence g d)).1 (by gcongr; omega)
  have s2 := mono (Y := normalized_valuation_ratio_diophantine_approximation_and_valuation * (X + N₁) ^ 2) (approximation_yields_bounded_solution (h1 P hP).1 _ _ N₁ r (strong_implies_weak_condition a1) d').1 (by gcongr; omega)
  obtain ⟨N, nb, bounded_of_succ⟩ := (ha _ _ (height_sup_le_bounded_arithmetic_instances_3 (mono s1 (Nat.le_add_left _ _)) (mono ((ha _ _ (mono s2 (Nat.le_add_left _ _))).2 _
    (mono ((ha _ _ s1).2 _ s1).2 (Nat.le_add_right _ _))).1 (Nat.le_add_right _ _)))).1 _ (strong_implies_weak_condition bound_iterated)
  have := (((implies_four_properties D).2 _ bound_iterated.1).2 N ⟨_, bound_iterated, k_leq_R_bound, bounded_of_succ⟩).1 γ⁻¹ (inv_mem hγ)
  rw [← bounded_lattice_approximation.action_composition_group_action_height_bounds_2, inv_mul_cancel, bounded_lattice_approximation.gl_rep_one] at this
  exact ⟨N, this, nb.trans (hk _)⟩
theorem equiv_transfer (le_H_plus_one_times_pi : F.gram_matrix_determinant) : fast_growing_bounds_algebraic.approximation_valuation_bounds.prop_field_property_one := fun F g re D R b s u => by
  classical
  have s' := fast_growing_bounds_algebraic.approximation_valuation_bounds.monotone_in_rank_bound s (fast_growing_bounds_algebraic.approximation_valuation_bounds.eval_le_constant_bound g R)
  have f_preserves_bound := s'.1
  have p : (0 : ℝ) < F R := Nat.cast_pos.2 (lt_of_lt_of_le (by decide) f_preserves_bound)
  have := s'.2.1.1
  have : F R ≤ F R := le_rfl
  obtain ⟨S, S1, extended_structure_polynomial_ring_hom_triangulation⟩ := floor_log_theta_inverse_over_f (F R) (fun (d : Fin D.n × Fin D.n → ℤ) (P : gl_int D.n) => P.1 = of fun i j => d (i, j))
    fun d p q a b => Units.ext (a.trans b.symm)
  refine ⟨1 / F R, S.filter (fast_growing_bounds_algebraic.pure_shimura_bounds_composite_structure (F R)), ⟨one_div_pos.2 p, fun y m => ?_⟩, ((Finset.card_filter_le _ _).trans S1).trans
    ((fast_growing_bounds_algebraic.approximation_valuation_bounds.bound_witness g (i := 1) (j := 9) (by simp only [Fintype.card_prod, Fintype.card_fin, Function.iterate_one]; exact by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound)).trans u),
    fun P a => ⟨fun U y N r o d => ?_, fun P' a' => pairwise_approximation_from_bounds f_preserves_bound (one_div_pos.2 p) ‹_› (by rw [one_div, inv_inv])
      (Finset.mem_filter.1 a).2 (Finset.mem_filter.1 a').2 ((fast_growing_bounds_algebraic.approximation_valuation_bounds.bound_witness g (i := 1) le_rfl).trans u)⟩⟩
  · obtain ⟨γ, a, P, k, r⟩ := (re D R s).1 y m
    exact ⟨γ, a, P, Finset.mem_filter.2 ⟨extended_structure_polynomial_ring_hom_triangulation (fun q => P.1 q.1 q.2) P (fun q => by exact_mod_cast (k _ _).1) rfl, k⟩, r⟩
  · obtain ⟨v, predicate_from_base_condition⟩ := ((le_H_plus_one_times_pi D U y o).2.1 N).1 d
    refine ⟨v, fun i j => ?_, predicate_from_base_condition.2⟩
    have := ((re D _ s').2.1 U y N v ⟨P, (Finset.mem_filter.1 a).2, r⟩ o predicate_from_base_condition i j).trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.2 ((fast_growing_bounds_algebraic.approximation_valuation_bounds.bound_witness g (i := 2) (j := 0) (fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer le_rfl)).trans u)) (sq_nonneg _))
    exact_mod_cast this
theorem solution_implies_approximation {b : ℕ} (h : fast_growing_bounds_algebraic.bounded_approximation_properties_2.polynomial_set_property D b) : fast_growing_bounds_algebraic.gl_scaling_invariance.bounded_coefficient_bound_C D b := fun x m => by
  obtain ⟨c, PP, ⟨-, R⟩, -, h⟩ := h
  obtain ⟨γ, a, P, k, r⟩ := R x m
  exact ⟨γ, a, fun U N o d => (approximation_yields_bounded_solution (h P k).1 U _ N r o d).2⟩
end almost_complex_lattice_automorphic.transfer_structure_congruence.bounded_approximation_properties
