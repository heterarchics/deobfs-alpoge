import Proofs.matrix_subspace_complexification

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.galois_finite_fiber_bound
open Matrix Complex matrix_quadratic_form_bounds theta_series_lie_algebra.pade_approximation_main Module
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
variable {𝔩 : Lie (g + r)} {𝔥 : Lie g} {B : Submodule ℚ (is_product_function g r ℚ)} {L : Sub r} {T T' : triplet_structure (g + r)}

def hypothesis_structure_nonzero_weights (𝔩 : Lie (g + r)) (𝔥 : Lie g) (B : Submodule ℚ (is_product_function g r ℚ)) (L : Sub r) : Prop :=
  ∀ a v S, submodule_of_sub 0 a v S ∈ 𝔩 ↔ a ∈ 𝔥 ∧ v ∈ B ∧ S ∈ L
def triangular_action_conditions (𝔥 : Lie g) (B : Submodule ℚ (is_product_function g r ℚ)) (L : Sub r) (T : triplet_structure (g + r)) : Prop :=
  matrix_quadratic_form_bounds.compatible_tau_lie 𝔥 (delta_i T) ∧ (∀ b ∈ B, cast_to_complex (delta_i T) * map_to_real_x b ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ B ∧ make_tuple (abs_ev T) (map_to_real_x b) ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ L) ∧ ∀ a ∈ 𝔥, toR a * abs_ev T ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ B

theorem hypothesis_structure_nonzero_weights.unit_conjugate (h : hypothesis_structure_nonzero_weights 𝔩 𝔥 B L) {a : matrix_over g ℝ} {v : is_product_function g r ℂ} {S : neighborhood_structure r ℂ} :
    submodule_of_sub 0 (real_cast_bound_at_level a) v S ∈ theta_series_lie_algebra.cons_bit 𝔩 ↔ a ∈ real_span_lie 𝔥 ∧ v ∈ extend_scalars_submodule_theta_series_lie_algebra ℂ B ∧ S ∈ extend_scalars_submodule_theta_series_lie_algebra ℂ L := by
  refine Iff.trans ?_ (and_congr_left' (combined_condition_equiv (U := 𝔥.toSubmodule)))
  refine (matrix_in_subspace_iff_q_linear_map (U := 𝔩.toSubmodule)).trans ?_
  simp only [matrix_in_subspace_iff_q_linear_map, ← forall_and]
  refine forall_congr' fun φ => ?_
  rw [show (submodule_of_sub 0 (real_cast_bound_at_level a) v S).map φ = _ from map_ring_hom_special_eigenspace_transform_2 φ.toAddMonoidHom _ _ _ _, map_zero]
  exact h _ _ _

theorem toC_rational (c : ℚ) (a : matrix_over g ℚ) (v : is_product_function g r ℚ) (S : neighborhood_structure r ℚ) :
    toC (submodule_of_sub c a v S) = submodule_of_sub (c : ℂ) (real_cast_bound_at_level (toR a)) (real_cast_bound_at_level (map_to_real_x v)) (real_cast_bound_at_level (map_to_real_x S)) :=
  (map_ring_hom_special_eigenspace_transform_2 (Rat.castHom ℂ).toAddMonoidHom c a v S).trans (by congr 1 <;> ext <;> simp [rc, map_to_real_x, toR])

theorem complexify_preserves_matrix_mul {l m n : Type} [Fintype m] (x : Matrix l m ℝ) (y : Matrix m n ℝ) : real_cast_bound_at_level (x * y) = real_cast_bound_at_level x * real_cast_bound_at_level y :=
  Matrix.map_mul (f := ofRealHom)
theorem map_sub_distributive {m n : Type} (x y : Matrix m n ℝ) : real_cast_bound_at_level (x - y) = real_cast_bound_at_level x - real_cast_bound_at_level y := by ext; simp [real_cast_bound_at_level]
theorem map_zero_matrix_real {m n : Type} : real_cast_bound_at_level (0 : Matrix m n ℝ) = 0 := by ext; simp [real_cast_bound_at_level]
theorem map_zero_matrix_rational {m n : Type} : map_to_real_x (0 : Matrix m n ℚ) = 0 := by ext; simp [map_to_real_x]
theorem map_additive_real (v w : is_product_function g r ℝ) : real_cast_bound_at_level (make_tuple v w) = make_tuple (real_cast_bound_at_level v) (real_cast_bound_at_level w) := symplectic_pairing_map_ring_hom ofRealHom v w
theorem scalar_mult_mem_closure {m n : Type} {U : Submodule ℚ (Matrix m n ℚ)} {A} (h : A ∈ U) : map_to_real_x A ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ U :=
  Submodule.subset_span (Set.mem_image_of_mem _ h)

theorem scalar_mul_preserves_submodule (h : principal_element_conditions 𝔥 B L) {a : matrix_over g ℝ} {v : is_product_function g r ℝ} (ha : a ∈ real_span_lie 𝔥) (boolean_component_weight : v ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ B) : a * v ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ B := by
  refine linear_map_preserves_span_from_rationals (U := 𝔥.toSubmodule) (V := extend_scalars_submodule_theta_series_lie_algebra ℝ B) (mulRightLinearMap _ ℝ v) (fun A hA => ?_) ha
  refine linear_map_preserves_span_from_rationals (V := extend_scalars_submodule_theta_series_lie_algebra ℝ B) (mulLeftLinearMap _ ℝ (A.map Rat.cast)) (fun b hb => ?_) boolean_component_weight
  exact (congrArg (· ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ B) (Matrix.map_mul (f := Rat.castHom ℝ))).mp (scalar_mult_mem_closure (h.2.2.1 A hA b hb))
theorem add_preserves_submodule_L (h : principal_element_conditions 𝔥 B L) {v w : is_product_function g r ℝ} (boolean_component_weight : v ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ B) (hw : w ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ B) : make_tuple v w ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ L := by
  refine linear_map_preserves_span_from_rationals (V := extend_scalars_submodule_theta_series_lie_algebra ℝ L) ((bilinear_form_from_column ℝ).flip w) (fun A hA => ?_) boolean_component_weight
  refine linear_map_preserves_span_from_rationals (V := extend_scalars_submodule_theta_series_lie_algebra ℝ L) (bilinear_form_from_column ℝ (A.map Rat.cast)) (fun b hb => ?_) hw
  exact (congrArg (· ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ L) (symplectic_pairing_map_ring_hom (Rat.castHom ℝ) A b)).mp (scalar_mult_mem_closure (h.2.2.2 A hA b hb))
theorem triangular_action_conditions.snd_2 (h : triangular_action_conditions 𝔥 B L T) {b : is_product_function g r ℝ} (hb : b ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ B) : cast_to_complex (delta_i T) * b ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ B :=
  linear_map_preserves_span_from_rationals (V := extend_scalars_submodule_theta_series_lie_algebra ℝ B) (mulLeftLinearMap _ ℝ (cast_to_complex (delta_i T))) (fun b hb => (h.2.1 b hb).1) hb
theorem triangular_action_conditions.T_maps_B_to_L (h : triangular_action_conditions 𝔥 B L T) {b : is_product_function g r ℝ} (hb : b ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ B) : make_tuple (abs_ev T) b ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ L :=
  linear_map_preserves_span_from_rationals (V := extend_scalars_submodule_theta_series_lie_algebra ℝ L) (bilinear_form_from_column ℝ (abs_ev T)) (fun b hb => (h.2.1 b hb).2) hb
theorem triangular_action_conditions.v (h : triangular_action_conditions 𝔥 B L T) {a : matrix_over g ℝ} (ha : a ∈ real_span_lie 𝔥) : a * abs_ev T ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ B :=
  linear_map_preserves_span_from_rationals (U := 𝔥.toSubmodule) (V := extend_scalars_submodule_theta_series_lie_algebra ℝ B) (mulRightLinearMap _ ℝ (abs_ev T)) h.2.2 ha
theorem commutator_of_antisymmetric {a b : matrix_over g ℝ} (ha : anti_commutes_with_J a) (hb : anti_commutes_with_J b) : anti_commutes_with_J (a * b - b * a) := by
  have e1 := eq_neg_of_add_eq_zero_left ha
  have e2 := eq_neg_of_add_eq_zero_left hb
  simp only [anti_commutes_with_J, transpose_sub, transpose_mul, sub_mul, mul_assoc, e1, e2, mul_neg]
  simp only [← mul_assoc, e1, e2]
  noncomm_ring
theorem h_element_is_nilpotent (h : anti_commuting_with_J 𝔥) {a : matrix_over g ℝ} (ha : a ∈ real_span_lie 𝔥) : anti_commutes_with_J a := by
  induction ha using Submodule.span_induction with
  | mem x hx => obtain ⟨A, hA, rfl⟩ := hx; exact antisymmetric_map (Rat.castHom ℝ) (h A hA)
  | zero => exact zero_is_central
  | add x y _ _ a b => rw [anti_commutes_with_J, transpose_add, add_mul, mul_add, add_add_add_comm, a, b, add_zero]
  | smul t x _ a => rw [anti_commutes_with_J, transpose_smul, smul_mul_assoc, mul_smul_comm, ← smul_add, a, smul_zero]

variable (l1 : inverse_sq_list) (m1 : seminorm_axioms) (galois_division_valuation : complex_conjugation_axioms) (hT : T ∈ extended_siegel_domain g r)
include m1 in
theorem mk_satisfies_conditions (ε : Bool) (h : principal_element_conditions 𝔥 B L) : hypothesis_structure_nonzero_weights (mk ε 𝔥 B L) 𝔥 B L ∧ ∀ A ∈ mk ε 𝔥 B L, is_block_upper_triangular A := by
  have k := ((m1 g r).2.2.2 ε 𝔥 B L h).1
  refine ⟨fun a v S => (k _).trans ⟨?_, fun e => ⟨0, fun _ => rfl, a, e.1, v, e.2.1, S, e.2.2, rfl⟩⟩, fun A hA => ?_⟩
  · rintro ⟨c, -, a', ha, v', boolean_component_weight, S', hS, e⟩
    obtain ⟨-, rfl, rfl, rfl⟩ := (tuple_eq_iff _ _ _ _ _ _ _ _ m1).1 e
    exact ⟨ha, boolean_component_weight, hS⟩
  · obtain ⟨c, -, a, ha, v, -, S, hS, e⟩ := (k A).1 hA
    exact (iff_decomposition m1).2 ⟨c, a, v, S, h.1 a ha, h.2.1 S hS, e⟩

include l1 m1 galois_division_valuation hT
theorem bracket_existence_complex (c : ℂ) {a : matrix_over g ℝ} (ha : anti_commutes_with_J a) (b : is_product_function g r ℂ) (S : neighborhood_structure r ℂ) :
    ∃ X Y, ⁅to_onnf_abbrev T, submodule_of_sub c (real_cast_bound_at_level a) b S⁆ = submodule_of_sub 0 (real_cast_bound_at_level (cast_to_complex (delta_i T) * a - a * cast_to_complex (delta_i T))) X Y := by
  rw [map_sub_distributive, complexify_preserves_matrix_mul, complexify_preserves_matrix_mul, (galois_division_valuation g r T hT).2.2.1]
  exact ⟨_, _, bracket_formula _ _ _ _ _ _ m1 (antisymmetric_map ofRealHom ((l1 g).1 (delta_i T) hT.2).2.1) (antisymmetric_map ofRealHom ha)⟩

theorem ad_commutator_expansion {a : matrix_over g ℝ} (ha : anti_commutes_with_J a) (b : is_product_function g r ℝ) (S : neighborhood_structure r ℂ) : ⁅to_onnf_abbrev T, submodule_of_sub 0 (real_cast_bound_at_level a) (real_cast_bound_at_level b) S⁆ =
    submodule_of_sub 0 (real_cast_bound_at_level (cast_to_complex (delta_i T) * a - a * cast_to_complex (delta_i T)))
      (-(I • real_cast_bound_at_level (a * abs_ev T) - real_cast_bound_at_level (a * (cast_to_complex (delta_i T) * abs_ev T))) - (I • real_cast_bound_at_level b - real_cast_bound_at_level (cast_to_complex (delta_i T) * b)))
      (I • real_cast_bound_at_level (make_tuple (abs_ev T) b) - real_cast_bound_at_level (make_tuple (cast_to_complex (delta_i T) * abs_ev T) b) - (2 * I) • S) := by
  rw [(galois_division_valuation g r T hT).2.2.1, bracket_formula _ _ _ _ _ _ m1 (a := real_cast_bound_at_level _) (a' := real_cast_bound_at_level a)
    (antisymmetric_map ofRealHom ((l1 g).1 (delta_i T) hT.2).2.1) (antisymmetric_map ofRealHom ha)]
  congr 1
  · rw [map_sub_distributive, complexify_preserves_matrix_mul, complexify_preserves_matrix_mul]
  · simp only [complexify_preserves_matrix_mul, Matrix.mul_sub, Matrix.mul_smul, zero_smul]; abel
  · simp only [map_additive_real]
    simp [bilinear_map_equality]

theorem implies_lie_algebra_complexification (hd : hypothesis_structure_nonzero_weights 𝔩 𝔥 B L) (h : compatible_tau_lie 𝔩 T) : triangular_action_conditions 𝔥 B L T := by
  have sp : anti_commuting_with_J 𝔥 := fun a ha => (exists_decomposition_symm m1 (h.2.1 _ ((hd a 0 0).2 ⟨ha, zero_mem _, zero_mem _⟩))).1
  have k := fun a (ha : a ∈ 𝔥) b (hb : b ∈ B) => hd.unit_conjugate.1 ((congrArg (· ∈ theta_series_lie_algebra.cons_bit 𝔩)
    (ad_commutator_expansion l1 m1 galois_division_valuation hT (a := toR a) (antisymmetric_map (Rat.castHom ℝ) (sp a ha)) (map_to_real_x b) 0)).mp (by
      simpa only [toC_rational, Rat.cast_zero, map_zero_matrix_rational, map_zero_matrix_real, Ring.lie_def] using h.2.2 _ ((hd a b 0).2 ⟨ha, hb, zero_mem _⟩)))
  refine ⟨⟨hT.2, sp, fun a ha => (k a ha 0 (zero_mem _)).1⟩, fun b hb => ?_, fun a ha => ?_⟩
  · obtain ⟨-, matrix_right_inverse, matrix_left_inverse⟩ := k 0 (zero_mem _) b hb
    simp only [show toR (0 : matrix_over g ℚ) = 0 from map_zero_matrix_rational, Matrix.zero_mul, map_zero_matrix_real, smul_zero, sub_zero, neg_zero,
      zero_sub, neg_mem_iff, piecewise_on_A_equals_gamma] at matrix_right_inverse matrix_left_inverse
    exact ⟨matrix_right_inverse.2, matrix_left_inverse.1⟩
  · have matrix_right_inverse := (k a ha 0 (zero_mem _)).2.1
    simp only [map_zero_matrix_rational, Matrix.mul_zero, map_zero_matrix_real, smul_zero, sub_zero, neg_mem_iff, piecewise_on_A_equals_gamma] at matrix_right_inverse
    exact matrix_right_inverse.1

omit m1 galois_division_valuation in
theorem triangular_action_conditions.commutator_maps_B_to_L (h : triangular_action_conditions 𝔥 B L T) {b : is_product_function g r ℝ} (hb : b ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ B) : theta_series_lie_algebra.make_tuple (cast_to_complex (delta_i T) * abs_ev T) b ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ L := by
  rw [antisymmetry_scalar ((l1 g).1 (delta_i T) hT.2).2.1]
  exact neg_mem (h.T_maps_B_to_L (h.snd_2 hb))

theorem false_case_implies_target (ht : principal_element_conditions 𝔥 B L) (h : triangular_action_conditions 𝔥 B L T) : compatible_tau_lie (mk false 𝔥 B L) T := by
  refine ⟨hT, (mk_satisfies_conditions m1 _ ht).2, fun A hA => ?_⟩
  obtain ⟨c, hc, a, ha, b, hb, S, hS, rfl⟩ := (((m1 g r).2.2.2 _ 𝔥 B L ht).1 A).1 hA
  rw [hc rfl, toC_rational, Rat.cast_zero, ← Ring.lie_def, ad_commutator_expansion l1 m1 galois_division_valuation hT (a := toR a) (antisymmetric_map (Rat.castHom ℝ) (ht.1 a ha)),
    (mk_satisfies_conditions m1 _ ht).1.unit_conjugate]
  refine ⟨h.1.2.2 a ha, sub_mem (neg_mem (piecewise_on_A_equals_gamma.2 ⟨h.2.2 a ha, ?_⟩)) (piecewise_on_A_equals_gamma.2 ⟨scalar_mult_mem_closure hb, (h.2.1 b hb).1⟩),
    sub_mem (piecewise_on_A_equals_gamma.2 ⟨(h.2.1 b hb).2, h.commutator_maps_B_to_L l1 hT (scalar_mult_mem_closure hb)⟩) (Submodule.smul_mem _ _ (real_matrix_lifts_to_complex (scalar_mult_mem_closure hS)))⟩
  simpa only [Matrix.sub_mul, Matrix.mul_assoc, sub_sub_cancel] using sub_mem (h.snd_2 (h.2.2 a ha)) (h.v (h.1.2.2 a ha))

omit l1 in
theorem true_case_iff_decomposition (ht : principal_element_conditions 𝔥 B L) : good_sequence_properties (mk true 𝔥 B L) T ↔ matrix_quadratic_form_bounds.good_sequence_properties 𝔥 (delta_i T) ∧ abs_ev T ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ B ∧ at_5 T ∈ extend_scalars_submodule_theta_series_lie_algebra ℂ L := by
  have w : I • toC (submodule_of_sub 1 0 (0 : is_product_function g r ℚ) 0) ∈ cons_bit (mk true 𝔥 B L) := Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨_, (((m1 g r).2.2.2 _ 𝔥 B L ht).1 _).2 ⟨1, nofun, 0, zero_mem _, 0, zero_mem _, 0, zero_mem _, rfl⟩, rfl⟩)
  have inv_gamma_mul_eq_one : 2 * I ≠ 0 := mul_ne_zero two_ne_zero I_ne_zero
  rw [good_sequence_properties, ← Submodule.sub_mem_iff_left _ w, (galois_division_valuation g r T hT).2.2.1, toC_rational, tuple_smul _ _ _ _ _ m1, tuple_sub _ _ _ _ _ _ _ _ m1]
  simp only [show toR (0 : matrix_over g ℚ) = 0 from map_zero_matrix_rational, map_zero_matrix_rational, map_zero_matrix_real, smul_zero, sub_zero, Rat.cast_one, mul_one,
    sub_self, (mk_satisfies_conditions m1 _ ht).1.unit_conjugate, piecewise_on_A_equals_gamma]
  refine ⟨fun ⟨_, _, a, ⟨b, c⟩, d⟩ => ⟨⟨hT.2, ht.1, a⟩, b, (Submodule.smul_mem_iff _ inv_gamma_mul_eq_one).1
    ((Submodule.sub_mem_iff_left _ (Submodule.smul_mem _ _ (real_matrix_lifts_to_complex (add_preserves_submodule_L ht b c)))).1 d)⟩, fun ⟨a, b, d⟩ => ?_⟩
  have c := scalar_mul_preserves_submodule ht a.2.2 b
  exact ⟨hT, (mk_satisfies_conditions m1 _ ht).2, a.2.2, ⟨b, c⟩,
    sub_mem (Submodule.smul_mem _ _ d) (Submodule.smul_mem _ _ (real_matrix_lifts_to_complex (add_preserves_submodule_L ht b c)))⟩

theorem difference_iff_component_membership (hd : hypothesis_structure_nonzero_weights 𝔩 𝔥 B L) (ht : principal_element_conditions 𝔥 B L) (h : triangular_action_conditions 𝔥 B L T) (hT' : T' ∈ extended_siegel_domain g r) : to_onnf_abbrev T' - to_onnf_abbrev T ∈ cons_bit 𝔩 ↔
    delta_i T' ∈ matrix_quadratic_form_bounds.shifted_set 𝔥 (delta_i T) ∧ abs_ev T' - abs_ev T ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ B ∧ at_5 T' - at_5 T ∈ extend_scalars_submodule_theta_series_lie_algebra ℂ L := by
  rw [(galois_division_valuation g r T hT).2.2.1, (galois_division_valuation g r T' hT').2.2.1, tuple_sub _ _ _ _ _ _ _ _ m1, sub_self, ← map_sub_distributive, hd.unit_conjugate,
    sub_sub_sub_comm, ← smul_sub, ← map_sub_distributive, ← map_sub_distributive, piecewise_on_A_equals_gamma, sub_sub_sub_comm, ← smul_sub, ← smul_sub, ← map_sub_distributive,
    show delta_i T' ∈ matrix_quadratic_form_bounds.shifted_set 𝔥 (delta_i T) ↔ _ from and_iff_right hT'.2, and_assoc]
  refine and_congr_right fun a => and_congr_right fun b => ?_
  have c : cast_to_complex (delta_i T') * abs_ev T' - cast_to_complex (delta_i T) * abs_ev T ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ B := by
    convert add_mem (add_mem (h.v a) (h.snd_2 b)) (scalar_mul_preserves_submodule ht a b) using 1
    simp only [Matrix.sub_mul, Matrix.mul_sub]; abel
  have d : make_tuple (abs_ev T') (cast_to_complex (delta_i T') * abs_ev T') - make_tuple (abs_ev T) (cast_to_complex (delta_i T) * abs_ev T) ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ L := by
    convert add_mem (sub_mem (h.T_maps_B_to_L c) (h.commutator_maps_B_to_L l1 hT b)) (add_preserves_submodule_L ht b c) using 1
    rw [antisymmetric_symmetric_maps_and_von_mangoldt_structure (cast_to_complex (delta_i T) * abs_ev T)]
    simp only [bilinear_map_equality, map_sub, LinearMap.sub_apply]; abel
  rw [and_iff_right c, Submodule.sub_mem_iff_left _ (Submodule.smul_mem _ _ (real_matrix_lifts_to_complex d)),
    Submodule.smul_mem_iff _ (mul_ne_zero two_ne_zero I_ne_zero)]

end theta_series_lie_algebra.galois_finite_fiber_bound
