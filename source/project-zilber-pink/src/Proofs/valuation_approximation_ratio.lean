import Proofs.lie_algebra_weight_support
import Proofs.finite_basis_decomposition
import Proofs.integral_valuation_subring_3
import Proofs.bordered_det_interpolation
import Proofs.dual_submodule_transfer
import Proofs.distinguished_set_properties
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.transfer_data_structure_lie_adjugation_intertwining.is_symplectic_form
open Matrix almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2 almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.K almost_complex_lattice_automorphic.transfer_data_structure_lie_adjugation_intertwining.Q Filter Topology
open frobenius_lift_framework (rule_entry trace_JAJA)
open matrix_degree_bounded (multiplier_structure transpose_2 le_pow_base_bound)
open W (bounded_integral_element_conjecture_hypothesis_coercions paired_relation_structure theta_functoriality)
open schwarz_vanishing_approximation.Q (le_pointwise_from_family valuation_bound_from_le integral_val_bound schmidt_subspace_bound_quadratic_form_packing_bounds)
variable {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {p d k : ℕ} {α β : sq_matrix D.n ℚ} {f : vec_2 D.n ℝ → ℂ} {x y y' : vec_2 D.n ℝ} {v v' : rule_entry p}

theorem integral_element_approximation_diophantine_approximation_and_valuation {a : ℂ} (h : IsIntegral ℤ a) : ∃ B, bounded_integral_element_conjecture_hypothesis_coercions B a := by
  obtain ⟨P, m, e⟩ := id h
  obtain ⟨b, hb⟩ := ((P.rootSet_finite ℂ).image norm).bddAbove
  exact ⟨b, h, fun σ => (hb ⟨_, (Polynomial.mem_rootSet_of_ne m.ne_zero).2 ((Polynomial.aeval_algHom_apply σ.toRingHom.toIntAlgHom a P).trans
    ((congrArg σ e).trans (map_zero σ))), rfl⟩).trans (by linarith [_root_.Real.add_one_le_exp b])⟩
theorem integrality_transfer_through_injective_map (property_N : matrix_quadratic_form_bounds.F.countable_subfield_galois_property_irreducible_component_dimension_3) (field_special_element_in_closure : F.special_element_in_closure) (combined_symplectic_specialization_result : F.product_ideal_membership_ideal_membership_bounds) (C : D.galois_descent_data_approximation_admissibility) : schwarz_vanishing_approximation.polynomial_data_structure C := by
  obtain ⟨y, -, cm⟩ := Set.Nonempty.of_closure ⟨_, (field_special_element_in_closure D).2.2 ⊤ D.y₀ ⟨matrix_entrywise_analytic_complex_structure_analytic_matrices.P.zero_mem_V, fun _ _ _ _ => trivial, L.mem_real_span_top⟩⟩
  have n := (C.base 3 three_pos dvd_rfl).1.model.ne y cm.1
  obtain ⟨j, hj⟩ := Function.ne_iff.1 n
  choose a a0 ha using fun i => ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 (mem_algebraicClosure_iff.1
    (transfer_structure_congruence.matroid_structure_entropy_decomposition_determinant_4.ratio_of_theta_values_in_field property_N field_special_element_in_closure combined_symplectic_specialization_result C three_pos dvd_rfl cm i j))).exists_integral_multiple
  choose B hB using fun i => integral_element_approximation_diophantine_approximation_and_valuation (a := (∏ i, a i : ℤ) / C.θ 3 y j * C.θ 3 y i) (by
    obtain ⟨c, e⟩ := Finset.dvd_prod_of_mem a (Finset.mem_univ i)
    convert (ha i).zsmul c using 1
    rw [e, zsmul_eq_mul, zsmul_eq_mul]; push_cast; ring)
  obtain ⟨b, hb⟩ := (Set.finite_range B).bddAbove
  exact ⟨y, cm.1, b, n, _, div_ne_zero (Int.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ => a0 i)) hj,
    fun i => W.matrix_determinant_and_nullspace.mono (hB i) (hb ⟨i, rfl⟩)⟩
theorem valuation_of_small_integers_diophantine_approximation_and_valuation (v : rule_entry p) (d0 : 0 < d) (h : d < p) : v.ν d = 1 := by
  have i : ∀ a : ℤ, v.ν a ≤ 1 := fun a => integral_val_bound v isIntegral_algebraMap
  obtain ⟨a, b, e⟩ := Nat.isCoprime_iff_coprime.2 ((Nat.coprime_of_lt_prime d0.ne' h v.hp.1))
  have := v.le_add_dup (a * p) (b * d)
  rw [show (a * p + b * d : ℂ) = 1 by exact_mod_cast e, map_one, map_mul, map_mul, v.hp.2] at this
  refine (i d).antisymm ((le_max_iff.1 this).elim (fun q => absurd q (mul_lt_one_of_nonneg_of_lt_one_right (i a) (by positivity)
    (inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 v.hp.1.one_lt))).not_ge) fun q => q.trans (mul_le_of_le_one_left (v.ν.nonneg _) (i b)))
theorem conjugate_bound_inequality (f_preserves_bound : smoothness_elimination_density.m_def_5) (v : rule_entry p) (h : D.smooth_decay_condition f) {A : ℝ} (b : ∀ y ∈ D.X, v.ν (f y) ≤ A) (m : y ∈ D.X) (m' : y' ∈ D.X) : f y = f y' := by
  obtain ⟨β, hβ⟩ := (f_preserves_bound D).1
  obtain ⟨cd, c⟩ := smoothness_elimination_density.K.ex f_preserves_bound hβ
  rcases (c.analytic h).is_constant_or_isOpen c.matrix_map_subtype.isPreconnected with ⟨w, e⟩ | o
  · rw [← (c.inv y m).2, ← (c.inv y' m').2]; exact (e _ (c.inv y m).1).trans (e _ (c.inv y' m').1).symm
  have p1 : (1 : ℝ) < p := Nat.one_lt_cast.2 v.hp.1.one_lt
  have t := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := (p : ℂ)⁻¹) (by
    rw [norm_inv, Complex.norm_natCast]; exact inv_lt_one_of_one_lt₀ p1)).const_add (f y)
  obtain ⟨n, ⟨z, integer_matrix_one, total_scale⟩, q⟩ := ((t.eventually ((o _ le_rfl c.op).mem_nhds ⟨_, (c.inv y m).1, by
    simp only [(c.inv y m).2, add_zero]⟩)).and ((tendsto_pow_atTop_atTop_of_one_lt p1).eventually_gt_atTop (A + A))).exists
  have := v.ν.sub_le_add (f (smoothness_elimination_density.scaled_y0 D β z)) (f y)
  rw [show f _ = _ from total_scale, add_sub_cancel_left, map_pow, map_inv₀, v.hp.2, inv_inv, ← show f _ = _ from total_scale] at this
  exact absurd (this.trans (add_le_add (b _ (c.mem z integer_matrix_one).1) (b y m))) q.not_ge
theorem ring_hom_agreement_on_vanishing_elements (f_preserves_bound : smoothness_elimination_density.m_def_5) (h : D.smooth_decay_condition f) {A : ℝ} {n : ℕ} (b : ∀ y ∈ D.X, v.ν (f y) * trace_JAJA C v y ^ n ≤ A) (m : y ∈ D.X) (m' : y' ∈ D.X) :
    v.ν (f y) * trace_JAJA C v y ^ n ≤ v.ν (f y') * trace_JAJA C v y' ^ n := by
  obtain ⟨-, i, e⟩ := sup_valuation_norm_pos (C := C) v m
  have l : ∀ y, v.ν (f y * C.θ 3 y i ^ n) ≤ v.ν (f y) * trace_JAJA C v y ^ n := fun y => by
    rw [map_mul, map_pow]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (v.ν.nonneg _) (valuation_le_threshold v y i) _) (v.ν.nonneg _)
  rw [e, ← map_pow, ← map_mul, conjugate_bound_inequality f_preserves_bound v (f := fun y => f y * C.θ 3 y i ^ n) ((smoothness_elimination_density.K.theta_submodule D).mul_mem h ((smoothness_elimination_density.K.theta_submodule D).pow_mem
    ((C.base 3 three_pos dvd_rfl).1.jet_implies i).1 n)) (fun y q => (l y).trans (b y q)) m m']
  exact l y'
theorem lipschitz_approximation_2 (f_preserves_bound : smoothness_elimination_density.m_def_5) (h : D.smooth_decay_condition f) {R : vec_2 D.n ℝ → ℝ} {A δ : ℝ} {e e' : ℕ} (δ0 : 0 < δ) (b : ∀ y ∈ D.X, 0 < R y ∧ R y ≤ A ∧ 1 ≤ A * R y ∧
    δ * (v.ν (f y) * R y * trace_JAJA C v y ^ e) ≤ trace_JAJA C v y ^ e' ∧ δ * trace_JAJA C v y ^ e' ≤ v.ν (f y) * R y * trace_JAJA C v y ^ e) (m : y ∈ D.X) (m' : y' ∈ D.X) :
    δ ^ 2 * R y ≤ R y' := by
  have n := fun y q (l : ℕ) => pow_pos (sup_valuation_norm_pos (C := C) (x := y) v q).1 l
  have mem_A_zero_iff := (b y m).1.trans_le (b y m).2.1
  have r := (b y m).1
  have r' := (b y' m').1
  have can : ∀ {a b c : ℝ}, 0 < c → a * c ≤ b * c → a ≤ b := fun h k => le_of_mul_le_mul_right k h
  rcases le_total e' e with i | i <;> obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le i <;> simp only [pow_add] at b
  · have c : ∀ y ∈ D.X, δ * (v.ν (f y) * trace_JAJA C v y ^ l * R y) ≤ 1 ∧ δ ≤ v.ν (f y) * trace_JAJA C v y ^ l * R y := fun y q =>
      ⟨can (n y q e') (by linarith [(b y q).2.2.2.1]),
        can (n y q e') (by linarith [(b y q).2.2.2.2])⟩
    have k := ring_hom_agreement_on_vanishing_elements f_preserves_bound h (A := A / δ) (fun y q => (le_div_iff₀ δ0).2 (by
      nlinarith [mul_le_mul_of_nonneg_left (c y q).1 mem_A_zero_iff.le, mul_le_mul_of_nonneg_left (b y q).2.2.1
        (mul_nonneg (mul_nonneg (v.ν.nonneg (f y)) (n y q l).le) δ0.le)])) m' m
    nlinarith [mul_le_mul_of_nonneg_left ((c y' m').2.trans (mul_le_mul_of_nonneg_right k r'.le)) (mul_pos δ0 r).le,
      mul_le_mul_of_nonneg_right (c y m).1 r'.le]
  · have f_i_nonzero : ∀ y ∈ D.X, f y ≠ 0 := fun y q z => by
      have := (b y q).2.2.2.2
      rw [z, map_zero, zero_mul, zero_mul] at this
      exact this.not_gt (mul_pos δ0 (mul_pos (n y q _) (n y q _)))
    have c : ∀ y ∈ D.X, δ * R y ≤ v.ν (f y)⁻¹ * trace_JAJA C v y ^ l ∧ δ * (v.ν (f y)⁻¹ * trace_JAJA C v y ^ l) ≤ R y := fun y q => by
      have := v.ν.pos (f_i_nonzero y q)
      rw [map_inv₀, le_inv_mul_iff₀ this, mul_left_comm δ, inv_mul_le_iff₀ this]
      exact ⟨can (n y q e) (by linarith [(b y q).2.2.2.1]),
        can (n y q e) (by linarith [(b y q).2.2.2.2])⟩
    obtain ⟨β, hβ⟩ := (f_preserves_bound D).1
    obtain ⟨cd, o⟩ := smoothness_elimination_density.K.ex f_preserves_bound hβ
    have k := ring_hom_agreement_on_vanishing_elements f_preserves_bound (f := fun y => (f y)⁻¹) (o.jet_implies.2 ((o.jet_implies.1 h).inv fun z q => f_i_nonzero _ (o.mem z q).1)) (A := A / δ)
      (fun y q => (le_div_iff₀' δ0).2 ((c y q).2.trans (b y q).2.1)) m m'
    rw [pow_two, mul_assoc]
    exact (mul_le_mul_of_nonneg_left ((c y m).1.trans k) δ0.le).trans (c y' m').2

variable (C v k α y) in
def normalized_valuation_ratio_diophantine_approximation_and_valuation : ℝ := trace_JAJA C v (transpose_2 α y) / (v.ν (D.twisted_determinant (le_pow_base_bound α) y) ^ k * trace_JAJA C v y)
variable (cn : matrix_entrywise_analytic_complex_structure_analytic_matrices.image_density_property)
include cn
theorem factorial_times_product_positive (h : multiplier_structure D D d α) (m : y ∈ D.X) : 0 < v.ν (D.twisted_determinant (le_pow_base_bound α) y) ^ k * trace_JAJA C v y :=
  mul_pos (pow_pos (v.ν.pos (nonvanishing_and_multiplicativity cn h m).1) k) (sup_valuation_norm_pos v m).1
theorem ratio_achieved_by_some_index (h : multiplier_structure D D d α) (m : y ∈ D.X) : (∀ i, v.ν (Q.e_is_idempotent k α (C.θ 3 · i) y) / trace_JAJA C v y ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation C k α y v) ∧
    ∃ i, normalized_valuation_ratio_diophantine_approximation_and_valuation C k α y v = v.ν (Q.e_is_idempotent k α (C.θ 3 · i) y) / trace_JAJA C v y := by
  simp only [Q.e_is_idempotent, map_div₀, map_pow, div_div, normalized_valuation_ratio_diophantine_approximation_and_valuation]
  exact ⟨fun i => div_le_div_of_nonneg_right (valuation_le_threshold v _ i) (factorial_times_product_positive cn h m).le,
    (sup_valuation_norm_pos v (x := transpose_2 α y) (h.2.1.2 y m)).2.imp fun i e => by rw [e]⟩
theorem ratio_strict_positivity (h : multiplier_structure D D d α) (m : y ∈ D.X) : 0 < normalized_valuation_ratio_diophantine_approximation_and_valuation C k α y v := div_pos (sup_valuation_norm_pos v (h.2.1.2 y m)).1 (factorial_times_product_positive cn h m)
theorem scaling_factor_existence (h : multiplier_structure D D d α) (h' : multiplier_structure D D d β) (m : y ∈ D.X) (m' : x ∈ D.X) (e : ∀ i j, v.ν (Q.e_is_idempotent k α (C.θ 3 · i) y / C.θ 3 y j) =
    v'.ν (Q.e_is_idempotent k β (C.θ 3 · i) x / C.θ 3 x j)) : normalized_valuation_ratio_diophantine_approximation_and_valuation C k α y v ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation C k β x v' := by
  simp only [map_div₀] at e
  obtain ⟨i, a⟩ := (ratio_achieved_by_some_index (C := C) (k := k) (v := v) cn h m).2
  obtain ⟨b, i', a'⟩ := ratio_achieved_by_some_index (C := C) (k := k) (v := v') cn h' m'
  obtain ⟨-, j, c⟩ := sup_valuation_norm_pos (C := C) v' m'
  have := ratio_strict_positivity (C := C) (k := k) (v := v') cn h' m'
  rw [a', c, ← e] at this
  rw [a]
  refine le_trans (div_le_div_of_nonneg_left (v.ν.nonneg _) ((v.ν.nonneg _).lt_of_ne fun z => ?_) (valuation_le_threshold v y j)) (e i j ▸ c ▸ b i)
  rw [← z, div_zero] at this; exact this.false
theorem extract_witness_from_existential_bounded_field_degree_framework (sl : transfer_structure_congruence.SL) (fiber_norm_scaling : function_space_approximation_property) (w : good_tuple_structure_polynomial_representation_and_determinant_solvers.p_adic_condition D 3 (C.θ 3) k) (h : multiplier_structure D D d α) : ∃ A, ∀ y ∈ D.X, normalized_valuation_ratio_diophantine_approximation_and_valuation C k α y v ≤ A ∧ 1 ≤ A * normalized_valuation_ratio_diophantine_approximation_and_valuation C k α y v := by
  have u : ∀ α, multiplier_structure D D d α → ∃ A, ∀ y ∈ D.X, normalized_valuation_ratio_diophantine_approximation_and_valuation C k α y v ≤ A := fun α h => by
    obtain ⟨M, m, s⟩ := (sl D _ (scaled_hom_implies_lattice_hom h)).1 3 three_pos
    choose c c0 hc using fun i => ((fiber_norm_scaling D C p v k (M * 3) w (by omega) (dvd_mul_left _ _)).1 1 (Q.e_is_idempotent k α (C.θ 3 · i))).2
      (by rw [mul_one]; exact bound_monotone_in_modulus (s k _ (coordinate_projection_preserves_bound w i)) (dvd_mul_right _ _))
    obtain ⟨A, a⟩ := (Set.finite_range fun i => (v.ν (c i))⁻¹).bddAbove
    refine ⟨A, fun y q => (ratio_achieved_by_some_index cn h q).2.elim fun i e => e.trans_le (le_trans ?_ (a ⟨i, rfl⟩))⟩
    rw [div_le_iff₀ (sup_valuation_norm_pos v q).1, le_inv_mul_iff₀ (v.ν.pos (c0 i)), ← map_mul, ← pow_one (trace_JAJA C v y)]
    exact (hc i).2.1 y q
  obtain ⟨A, a⟩ := u α h
  obtain ⟨B, b⟩ := u _ (inv_integral_extension_automorphism h)
  refine ⟨max A B, fun y q => ⟨(a y q).trans (le_max_left _ _), le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    ((b (transpose_2 α y) (h.2.1.2 y q)).trans (le_max_right _ _)) (ratio_strict_positivity cn h q).le)⟩⟩
  have c := congrArg (v.ν · ^ k) ((nonvanishing_and_multiplicativity cn h q).2 α⁻¹)
  simp only [left_inv_2 h, one_integral_extension_automorphism, matrix_entrywise_analytic_complex_structure_analytic_matrices.P.unit_element_one cn q, map_one, one_pow, map_mul, mul_pow] at c
  rw [normalized_valuation_ratio_diophantine_approximation_and_valuation, normalized_valuation_ratio_diophantine_approximation_and_valuation, ← hom_composition_action, left_inv_2 h, hom_identity_action, div_mul_div_comm, mul_mul_mul_comm, ← c, one_mul, mul_comm,
    div_self (mul_pos (sup_valuation_norm_pos v (x := transpose_2 α y) (h.2.1.2 y q)).1 (sup_valuation_norm_pos v q).1).ne']
omit cn in
theorem span_of_algebra_map_image (fn : homomorphism_compatibility) {τ x' u u' B} (h : multiplier_structure D D d β) (b : frobenius_lift_framework.map_int_to_rat B = (d : ℚ) • β) (m : C.is_Galois_equivariant_pair τ y x u) (m' : C.is_Galois_equivariant_pair τ (transpose_2 β y) x' u') :
    ∃ α A, multiplier_structure D D d α ∧ canonical_submodule_pair u u' β α ∧ frobenius_lift_framework.map_int_to_rat A = (d : ℚ) • α ∧ ∀ N, 0 < N → congruent_mod_n N (u' N * B) (A * u N) := by
  have co : ∀ {τ y x u}, C.is_Galois_equivariant_pair τ y x u → transfer_structure_congruence.approx_sequence u := fun m => (C.wf _ _ _ _ m).2.2.2.1
  have inv_apply_2 : ∀ {y x u}, C.is_Galois_equivariant_pair τ y x u → ∃ w, transfer_structure_congruence.approx_sequence w ∧ transfer_structure_congruence.ad_mul_vec_swap_right u * transfer_structure_congruence.ad_mul_vec_swap_right w = 1 := fun m => (C.inv _ _ _ _ m).imp fun w k =>
    ⟨co k.1, mul_eq_one_comm.1 ((transfer_structure_congruence.approx_to_adic_matrix_mul _ _).symm.trans ((transfer_structure_congruence.adjoint_map_commutes k.2).trans transfer_structure_congruence.one_in_subgroup))⟩
  have it : ∀ {y x u y' x' u' α β B}, C.is_Galois_equivariant_pair τ y x u → C.is_Galois_equivariant_pair τ y' x' u' → transfer_structure_congruence.ad_mul_vec_swap_right u' * transfer_structure_congruence.mod_p_map β = transfer_structure_congruence.mod_p_map α * transfer_structure_congruence.ad_mul_vec_swap_right u → frobenius_lift_framework.map_int_to_rat B = (d : ℚ) • β →
      ∃ A, frobenius_lift_framework.map_int_to_rat A = (d : ℚ) • α := fun {_ _ _ _ _ _ _ _ B} m m' l b => by
    obtain ⟨w, w_of_EE_identity, w_of_WEx_identity⟩ := inv_apply_2 m
    exact (transfer_structure_congruence.integral_lift_via_coprime_denominator (((co m').mul (.const B)).mul w_of_EE_identity) (by
      rw [transfer_structure_congruence.approx_to_adic_matrix_mul, transfer_structure_congruence.approx_to_adic_matrix_mul, transfer_structure_congruence.of_real_implies_complex, show transfer_structure_congruence.map_int_to_rat B = _ from b, map_smul, map_smul, mul_smul_comm, l, smul_mul_assoc, mul_assoc, w_of_WEx_identity,
        mul_one])).imp fun _ => Eq.symm
  obtain ⟨α, a1, a2, -⟩ := fn D D C C τ β y x x' u u' h.2.1 m m'
  obtain ⟨α', c1, c2, -⟩ := fn D D C C τ β⁻¹ (transpose_2 β y) x' x u' u (inv_integral_extension_automorphism h).2.1 m' (show C.is_Galois_equivariant_pair τ (transpose_2 β⁻¹ (transpose_2 β y)) x u by
    rwa [← hom_composition_action, left_inv_2 h, hom_identity_action])
  have l := (transfer_structure_congruence.equiv_iff_rational_matrix_eq (co m) (co m')).1 a2
  have l' := (transfer_structure_congruence.equiv_iff_rational_matrix_eq (co m') (co m)).1 c2
  obtain ⟨w, -, w_of_WEx_identity⟩ := inv_apply_2 m'
  have e : α * α' = 1 := transfer_structure_congruence.matrix_cast_injective (by
    rw [transfer_structure_congruence.rat_matrix_det_mul, ← mul_one (transfer_structure_congruence.mod_p_map α'), ← w_of_WEx_identity, ← mul_assoc (transfer_structure_congruence.mod_p_map α'), ← l', ← mul_assoc, ← mul_assoc, ← l, mul_assoc (transfer_structure_congruence.ad_mul_vec_swap_right u'), ← transfer_structure_congruence.rat_matrix_det_mul,
      right_inv_2 h, transfer_structure_congruence.rat_matrix_det_one, mul_one, w_of_WEx_identity])
  obtain rfl := inv_eq_right_inv e
  obtain ⟨A, a⟩ := it m m' l b
  exact ⟨α, A, iff_integral_extension_automorphism.2 ⟨h.1, e, a1, c1, ⟨A, a⟩, (iff_integral_extension_automorphism.1 h).2.2.2.2.2.elim fun _ => it m' m l'⟩, a2, a, (transfer_structure_congruence.equiv_int_iff_matrix_eq (co m) (co m')).2 (by
    rw [show transfer_structure_congruence.map_int_to_rat B = _ from b, show transfer_structure_congruence.map_int_to_rat A = _ from a, map_smul, map_smul, mul_smul_comm, smul_mul_assoc, l])⟩
theorem trace_nonneg_from_posdef (fn : homomorphism_compatibility) (nm : H.m_def_14) (w : ∀ i, D.symplectic_change_of_basis 3 k fun y => C.θ 3 y i) : ∃ ζ : ℂ, IsAlgebraic ℚ ζ ∧ ∀ (τ : ℂ ≃+* ℂ) d β, τ ζ = ζ →
    τ (C.ζ 3) = C.ζ 3 → multiplier_structure D D d β → ∃ α, multiplier_structure D D d α ∧ ∀ y ∈ D.X, ∃ x ∈ D.X, ∀ i j,
      τ (Q.e_is_idempotent k β (C.θ 3 · i) y / C.θ 3 y j) = Q.e_is_idempotent k α (C.θ 3 · i) x / C.θ 3 x j := (nm D C k w).imp fun ζ z => ⟨z.1, fun τ d β t t' h => by
  obtain ⟨B, b⟩ := (iff_integral_extension_automorphism.1 h).2.2.2.2.1
  have M0 : 0 < 3 * d ^ 2 := mul_pos three_pos (pow_pos h.1 2)
  obtain ⟨x₀, u, m, -⟩ := (C.ex 3 τ three_pos dvd_rfl t').1 _ matrix_entrywise_analytic_complex_structure_analytic_matrices.P.zero_mem_V
  obtain ⟨A₀, -, l⟩ := C.lin _ _ _ _ _ M0 (dvd_mul_right _ _) m
  obtain ⟨u', -, i⟩ := C.inv _ _ _ _ m
  have k : ∀ y ∈ D.X, ∃ α A, multiplier_structure D D d α ∧ frobenius_lift_framework.map_int_to_rat A = (d : ℚ) • α ∧ congruent_mod_n (3 * d ^ 2) A (u (3 * d ^ 2) * B * u' (3 * d ^ 2)) ∧ ∃ x ∈ D.X, ∀ i j,
      τ (Q.e_is_idempotent k β (C.θ 3 · i) y / C.θ 3 y j) = Q.e_is_idempotent k α (C.θ 3 · i) x / C.θ 3 x j := fun y q => by
    obtain ⟨x, s, s1, s2⟩ := (l y q).1
    obtain ⟨x', r, r1, r2⟩ := (l (transpose_2 β y) (h.2.1.2 y q)).1
    obtain ⟨α, A, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩ := span_of_algebra_map_image fn h b s1 r1
    refine ⟨α, A, a1, a3, ?_, x, (C.wf _ _ _ _ s1).2.1, fun i j => by
      simp only [Q.e_is_idempotent, div_div]; exact z.2 τ y x x' s r β α t (scaled_hom_implies_lattice_hom h) (scaled_hom_implies_lattice_hom a1) s1 r1 a2 i j⟩
    have e1 := transfer_structure_congruence.congruent_mod_N_iff_map_zmod.1 (a_le_t_minus_invR_times_J_with_Q _ M0)
    have e2 := transfer_structure_congruence.congruent_mod_N_iff_map_zmod.1 (i _ M0)
    simp only [Matrix.map_mul, transfer_structure_congruence.congruent_mod_N_iff_map_zmod.1 s2, transfer_structure_congruence.congruent_mod_N_iff_map_zmod.1 r2, transfer_structure_congruence.congruent_mod_N_iff_map_zmod, Matrix.map_one _ (map_zero _) (map_one _)] at e1 e2 ⊢
    rw [e1, mul_assoc, mul_eq_one_comm.1 e2, mul_one]
  obtain ⟨α, A, a1, a2, a3, -⟩ := k _ matrix_entrywise_analytic_complex_structure_analytic_matrices.P.zero_mem_V
  refine ⟨α, a1, fun y q => ?_⟩
  obtain ⟨α', A', c1, c2, abs_le_one_cases, x, main_result_step_three, linear_bound_coefficient⟩ := k y q
  obtain ⟨γ, g, rfl⟩ := Z_satisfies_relation c1 a1 c2 a2 (transfer_structure_congruence.relation_M_transitive abs_le_one_cases (transfer_structure_congruence.relation_M_symmetric a3))
  exact ⟨x, main_result_step_three, fun i j => by rw [linear_bound_coefficient, twist_valuation_invariance cn (w i) g a1 main_result_step_three]⟩⟩

end almost_complex_lattice_automorphic.transfer_data_structure_lie_adjugation_intertwining.is_symplectic_form
