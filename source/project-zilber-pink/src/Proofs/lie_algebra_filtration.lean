import Proofs.lie_subalgebra_constructions
import Proofs.rational_matrix_clearable
set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.height_bounds_and_theta_series_approximation.G
open Matrix Complex matrix_quadratic_form_bounds Filter Topology
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (coord_is_special conjugate_by_gamma_group_action_analytic_solution)
open matrix_quadratic_form_bounds.number_theoretic_transfer (shift_le_out p_adic_valuation_bound_spectral_decomposition_core compatible_family_truncated_gauge_approximation kronecker_conjugation_matrix commutator_kronecker int_to_real_matrix span_of_integer_set diophantine_approx_class conjugated_representation map_submodule_by_linear fraction_ring_embedding sub_module_closure_inductive)
open matrix_quadratic_form_bounds.number_theoretic_transfer.G hiding pair_well_formed index_type_constructor
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem element_membership_via_commutator {𝔥 : Lie (g + r)} (hp : ∀ A ∈ 𝔥, is_block_upper_triangular A) {w : matrix_over (g + r) ℚ} (hw : w ∈ 𝔥) (w_of_EE_identity : good_data (-1) w)
    (w_of_WEx_identity : submatrix_top_left_sum_type w = 0) {y : matrix_over (g + r) ℂ} (one_le_y_x : good_data 0 y) (y2 : submatrix_top_left_sum_type y ∈ extend_scalars_submodule_theta_series_lie_algebra ℂ (𝔥.toSubmodule.map (module_restriction_map ℚ)))
    (k : y * matrix_map_K_to_C ℂ w - matrix_map_K_to_C ℂ w * y ∈ theta_series_lie_algebra.cons_bit 𝔥) : y ∈ theta_series_lie_algebra.cons_bit 𝔥 := by
  obtain ⟨A', a1, a2⟩ : _ ∈ (theta_series_lie_algebra.cons_bit 𝔥).map (module_restriction_map ℂ) :=
    linear_map_preserves_extension LinearMap.id _ (by rintro _ ⟨B, hB, rfl⟩; exact ⟨_, complexification_of_lie_element hB, rfl⟩) _ y2
  obtain ⟨e, he⟩ := complex_lie_element_has_scalar_property hp a1
  have a3 := add_mem a1 (Submodule.smul_mem _ e (complexification_of_lie_element hw))
  have := low_in_set_truncated_gauge_approximation_3 hw w_of_EE_identity w_of_WEx_identity (y := y - (A' + e • matrix_map_K_to_C ℂ w)) (by simpa using one_le_y_x.sub_2 (he.add ((w_of_EE_identity.matrix_map_K_to_C (K := ℂ)).smul e)))
    (by rw [sub_lie_subalgebra_constructions_and_rational_maps, add_lie_subalgebra_constructions_and_rational_maps, map_smul_lie_subalgebra_constructions_and_rational_maps, show submatrix_top_left_sum_type A' = submatrix_top_left_sum_type y from a2, show submatrix_top_left_sum_type (matrix_map_K_to_C ℂ w) = matrix_map_K_to_C ℂ (submatrix_top_left_sum_type w) from rfl, w_of_WEx_identity,
      map_zero_matrix, smul_zero, add_zero, sub_self]) (by
      convert sub_mem k (bilinear_on_spans (fun _ a _ b => ad_real_span_closure a b) _ a3 _ (complexification_of_lie_element hw)) using 1
      generalize A' + e • matrix_map_K_to_C ℂ w = B
      noncomm_ring)
  simpa using add_mem this a3
def period_domain_seminorm_axiom_bundle.tuple_to_linear_map (F : period_domain_seminorm_axiom_bundle) (g r : ℕ) : matrix_over g ℚ × theta_series_lie_algebra.is_product_function g r ℚ × neighborhood_structure r ℚ →ₗ[ℚ] matrix_over (g + r) ℚ :=
  ⟨⟨fun p => submodule_of_sub 0 p.1 p.2.1 p.2.2, fun p q => by simpa using (F.additive_linearity 1 p.1 q.1 p.2.1 q.2.1 p.2.2 q.2.2).symm⟩,
    fun t p => by
      have z0 : submodule_of_sub 0 0 (0 : theta_series_lie_algebra.is_product_function g r ℚ) 0 = 0 := by simpa using (F.additive_linearity (-1) 0 0 (0 : theta_series_lie_algebra.is_product_function g r ℚ) 0 0 0).symm
      simpa [z0] using (F.additive_linearity t 0 p.1 0 p.2.1 0 p.2.2).symm⟩
theorem period_domain_seminorm_axiom_bundle.mk_iff (F : period_domain_seminorm_axiom_bundle) {𝔨 : Lie g} {B : Submodule ℚ (theta_series_lie_algebra.is_product_function g r ℚ)} {L} (three_way_shifted_sum : principal_element_conditions 𝔨 B L) (A) :
    A ∈ theta_series_lie_algebra.mk false 𝔨 B L ↔ ∃ a ∈ 𝔨, ∃ v ∈ B, ∃ S ∈ L, A = submodule_of_sub 0 a v S :=
  (((F.m1 g r).2.2.2 false _ _ _ three_way_shifted_sum).1 A).trans ⟨fun ⟨_, h, k⟩ => h rfl ▸ k, fun k => ⟨0, fun _ => rfl, k⟩⟩

theorem lie_algebra_filtration_subset_inclusion (F : period_domain_seminorm_axiom_bundle) (choice_cp_log_q_bound : analytic_coordinate_subalgebra) : derivation_eval_structure.filtration_subset_inclusion := fun g r T 𝔨 B L three_way_shifted_sum top_divides_y0 hL hB hw T' hT' => by
  have h := top_divides_y0.1
  have pm := (F.projection_satisfies_relation h).2.1
  obtain ⟨w, w_is_grade_zero, w_of_EE_identity, w_of_WEx_identity, v, e⟩ := F.ad_mul_vec_in_module h
  have perturbation_weight : ∀ A ∈ theta_series_lie_algebra.mk false 𝔨 B L, A * w - w * A ∈ theta_series_lie_algebra.mk false 𝔨 B L := fun A hA => by
    simpa using neg_mem (normalizer_iff_bracket_in_subalgebra.1 ((F.predicate_iff h top_divides_y0.2.1).1 top_divides_y0 w_is_grade_zero) A hA)
  let K := (theta_series_lie_algebra.minimal_sub_object T).toSubmodule.comap (F.tuple_to_linear_map g r)
  have matrix_right_inverse : ∀ b ∈ B, ∃ S, (0, b, S) ∈ K := fun b hb => by
    let D : Lie (g + r) := lie_subalgebra_of_predicate (fun A => A ∈ theta_proportionality g r ∧ ∃ m ∈ theta_series_lie_algebra.minimal_sub_object T, A - m ∈ pair_well_formed g (symmetric_submodule r))
      ⟨zero_mem _, 0, zero_mem _, by simp⟩
      (fun _ _ ⟨a, m, b, c⟩ ⟨a', m', b', c'⟩ => ⟨add_mem a a', _, add_mem b b', add_sub_add_comm _ _ m m' ▸ add_mem c c'⟩)
      (fun t _ ⟨a, m, b, c⟩ => ⟨LieSubalgebra.smul_mem _ t a, _, LieSubalgebra.smul_mem _ t b,
        smul_sub t _ m ▸ LieSubalgebra.smul_mem _ t c⟩)
      fun _ _ ⟨a, m, b, c⟩ ⟨a', m', b', c'⟩ => ⟨ad_real_span_closure a a', _, ad_real_span_closure b b', by
        convert sub_mem (F.commutator_preservation (iff_decomposition.2 a) c') (F.commutator_preservation (pm m' b') c) using 1
        noncomm_ring⟩
    have : combined_lie_algebra (symmetric_submodule r) T ≤ D := sup_le (fun A hA => ⟨iff_decomposition.1 (pm A hA), A, hA, by simp⟩) fun A hA =>
      ⟨iff_decomposition.1 ((F.holds_for_section h sub_object_satisfies_condition).2.1 A ((le_sup_right : pair_well_formed g _ ≤ combined_lie_algebra _ T) hA)), 0, zero_mem _, by simpa using hA⟩
    obtain ⟨-, m, m1, double_poly_map⟩ := this (hB b hb)
    obtain ⟨S, -, ad_J_is_idempotent_cubed⟩ := ((F.m1 g r).2.2.1 _ _).1 double_poly_map
    refine ⟨-S, ?_⟩
    rw [show ((0, b, -S) : matrix_over g ℚ × theta_series_lie_algebra.is_product_function g r ℚ × neighborhood_structure r ℚ) = (0, b, 0) - (0, 0, S) by simp, Submodule.mem_comap, map_sub]
    change submodule_of_sub 0 0 b 0 - submodule_of_sub 0 0 0 S ∈ _
    rwa [← ad_J_is_idempotent_cubed, sub_sub_cancel]
  have matrix_left_inverse : ∀ S ∈ L, (0, 0, S) ∈ K := fun S hS =>
    (Submodule.span_le (p := K.comap (LinearMap.inr ℚ _ _ ∘ₗ LinearMap.inr ℚ _ _))).2 (by
      rintro _ ⟨b, hb, b', hb', rfl⟩
      obtain ⟨S, s⟩ := matrix_right_inverse b hb
      obtain ⟨S', s'⟩ := matrix_right_inverse b' hb'
      have : submodule_of_sub 0 0 b S * submodule_of_sub 0 0 b' S' - submodule_of_sub 0 0 b' S' * submodule_of_sub 0 0 b S ∈ theta_series_lie_algebra.minimal_sub_object T := ad_real_span_closure s s'
      rw [F.bracket_formula _ _ _ _ _ _ zero_is_central zero_is_central] at this
      change submodule_of_sub 0 0 0 (make_tuple b b') ∈ theta_series_lie_algebra.minimal_sub_object T
      simpa using this) (hL hS)
  have unit_shift_lemma : ∀ b ∈ B, (0, b, 0) ∈ K := fun b hb => by
    obtain ⟨S, s⟩ := matrix_right_inverse b hb
    have s2 : (0, b, make_tuple b v + (2 : ℚ) • S) ∈ K := (congrArg (· ∈ theta_series_lie_algebra.minimal_sub_object T) (e b S)).mp (ad_real_span_closure s w_is_grade_zero)
    obtain ⟨_, -, _, -, S', cancellation_mod_three, existence_bound_nat_param⟩ := (F.mk_iff three_way_shifted_sum _).1 (perturbation_weight _ ((F.mk_iff three_way_shifted_sum _).2
      ⟨0, zero_mem _, b, hb, 0, zero_mem _, rfl⟩))
    rw [e] at existence_bound_nat_param
    convert add_mem (sub_mem (add_mem s s) s2) (matrix_left_inverse _ cancellation_mod_three) using 1
    rw [← (F.tuple_eq_iff existence_bound_nat_param).2.2]; simp [two_smul]
  have c0_prime_bound : submatrix_top_left_sum_type (to_onnf_abbrev T' - to_onnf_abbrev T) = real_cast_bound_at_level (cast_to_complex (delta_i T') - cast_to_complex (delta_i T)) := by rw [sub_lie_subalgebra_constructions_and_rational_maps, map_sub_distributive, F.projection_of_cartan_image h, F.projection_of_cartan_image hT'.1]
  refine ⟨hT'.1, element_membership_via_commutator pm w_is_grade_zero w_of_EE_identity w_of_WEx_identity (by simpa using (F.complex_structure_on_cartan hT'.1).sub_2 (F.complex_structure_on_cartan h)) ?_
    (linear_map_preserves_extension (U := (theta_series_lie_algebra.mk false 𝔨 B L).toSubmodule) (LinearMap.mulRight ℂ (matrix_map_K_to_C ℂ w) - LinearMap.mulLeft ℂ (matrix_map_K_to_C ℂ w)) _
      (fun A hA => ?_) _ hT'.2)⟩
  · let I : Lie g := lie_subalgebra_of_predicate (· ∈ (theta_series_lie_algebra.minimal_sub_object T).toSubmodule.map (module_restriction_map ℚ)) (zero_mem _) (fun _ _ => add_mem)
      (fun c _ => Submodule.smul_mem _ c) (by
        rintro _ _ ⟨A, a, rfl⟩ ⟨A', a', rfl⟩
        obtain ⟨_, p⟩ := iff_decomposition.1 (pm A a)
        obtain ⟨_, p'⟩ := iff_decomposition.1 (pm A' a')
        exact ⟨_, ad_real_span_closure a a', (sub_lie_subalgebra_constructions_and_rational_maps _ _).trans (by rw [map_mul_of_scalar p p', map_mul_of_scalar p' p]; rfl)⟩)
    have : matrix_quadratic_form_bounds.minimal_sub_object (delta_i T) ≤ I := ((choice_cp_log_q_bound g).2.2.2.2 _ h.2).2 I ((real_matrix_lifts_to_complex (U := I.toSubmodule)).1
      (F.projection_of_cartan_image h ▸ mem_extension_iff_map.2 fun l => ⟨_, lie_complex_extension_criterion.1 (F.projection_satisfies_relation h).2.2 l, rfl⟩))
    rw [c0_prime_bound]
    refine (real_matrix_lifts_to_complex (U := I.toSubmodule)).2 (integral_form_monotone this (hw ⟨hT'.1.2, real_part_in_generated_subalgebra (span_le_iff (coset_elem := graph_subalgebra r 𝔨) (fun A hA =>
      ⟨iff_decomposition.1 (top_divides_y0.2.1 A hA), ?_⟩) hT'.2) c0_prime_bound⟩).2)
    obtain ⟨a, ha, _, -, _, -, rfl⟩ := (F.mk_iff three_way_shifted_sum _).1 hA
    rwa [F.of_eq_b]
  · change matrix_map_K_to_C ℂ A * matrix_map_K_to_C ℂ w - matrix_map_K_to_C ℂ w * matrix_map_K_to_C ℂ A ∈ _
    rw [← matrix_cast_mul, ← matrix_cast_mul, ← map_sub_matrix_lie_subalgebra_constructions_and_rational_maps]
    obtain ⟨_, p⟩ := iff_decomposition.1 (top_divides_y0.2.1 A hA)
    obtain ⟨a, -, b, hb, S, hS, s⟩ := (F.mk_iff three_way_shifted_sum _).1 (perturbation_weight A hA)
    have := congrArg submatrix_top_left_sum_type s
    rw [F.of_eq_b, sub_lie_subalgebra_constructions_and_rational_maps, map_mul_of_scalar p w_of_EE_identity, map_mul_of_scalar w_of_EE_identity p, w_of_WEx_identity, mul_zero, zero_mul, sub_self] at this
    rw [s, ← this]
    have k := add_mem (unit_shift_lemma b hb) (matrix_left_inverse S hS)
    simp only [Prod.mk_add_mk, add_zero, zero_add] at k
    exact complexification_of_lie_element k

def strict_inequality_condition (𝔲 : Sub r) (𝔫 : Lie (g + r)) (T : triplet_structure (g + r)) : Prop := theta_series_lie_algebra.compatible_tau_lie 𝔫 T ∧ theta_series_lie_algebra.shifted_set 𝔫 T ⊆ theta_series_lie_algebra.shifted_set (combined_lie_algebra 𝔲 T) T ∧
  ¬ theta_series_lie_algebra.shifted_set 𝔫 T ⊆ theta_series_lie_algebra.shifted_set (pair_well_formed g 𝔲) T
theorem period_domain_seminorm_axiom_bundle.strict_condition_preserved_under_map (F : period_domain_seminorm_axiom_bundle) {𝔲 : Sub r} {α : matrix_over (g + r) ℚ} (p : stabilizes_low_vectors α) {𝔫 exponential_size_witness : Lie (g + r)} (c : matrix_quadratic_form_bounds.compatible_data α 𝔫 exponential_size_witness) {T}
    (h : strict_inequality_condition 𝔲 𝔫 T) : strict_inequality_condition 𝔲 exponential_size_witness (mobius_transform_matrix_quadratic_form_bounds α T) := by
  obtain ⟨a1, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩ := F.galois_analytic_div g r α p
  have m := h.1.1
  refine ⟨((a_le_t_minus_invR_times_J_with_Q _ _ c).2.2 T m).1 h.1, ?_, fun k => h.2.2 fun x hx => ?_⟩
  · rw [← ((a_le_t_minus_invR_times_J_with_Q _ _ c).2.2 T m).2.2.1, ← ((a_le_t_minus_invR_times_J_with_Q _ _ (a3 𝔲 T m)).2.2 T m).2.2.1]; exact Set.image_mono h.2.1
  · rw [← ((a_le_t_minus_invR_times_J_with_Q _ _ c).2.2 T m).2.2.1, ← ((a_le_t_minus_invR_times_J_with_Q _ _ (a2 𝔲)).2.2 T m).2.2.1] at k
    obtain ⟨y, hy, e⟩ := k ⟨x, hx, rfl⟩
    have i : ∀ z ∈ extended_siegel_domain g r, mobius_transform_matrix_quadratic_form_bounds α⁻¹ (mobius_transform_matrix_quadratic_form_bounds α z) = z := fun z hz => by
      rw [← ((F.galois_division_valuation g r z hz).2.2.2 α p).2.2 _ a1, nonsing_inv_mul _ (SymplecticGroup.symplectic_det p.1),
        ((F.choice_q_H_pi_bound _).2.2.1 z).1]
    rwa [← i x hx.1, ← e, i y hy.1]
theorem existence_of_isomorphic_lie {G : ℕ} {α : matrix_over G ℚ} (d : IsUnit α.det) (a : Lie G) : ∃ b, matrix_quadratic_form_bounds.compatible_data α a b :=
  ⟨lie_subalgebra_of_predicate (fun A => α⁻¹ * A * α ∈ a) (by simp) (fun _ _ h k => by simpa [mul_add, add_mul] using add_mem h k)
    (fun c _ h => by simpa using a.smul_mem c h) fun x y h k => by
      convert ad_real_span_closure h k using 1
      linear_combination (norm := noncomm_ring) α⁻¹ * y * mul_nonsing_inv _ d * x * α - α⁻¹ * x * mul_nonsing_inv _ d * y * α,
    fun A => by
      change _ ↔ α⁻¹ * (α * A * α⁻¹) * α ∈ a
      rw [← mul_assoc, ← mul_assoc, nonsing_inv_mul _ d, one_mul, mul_assoc, nonsing_inv_mul _ d, mul_one]⟩
section
variable {m n k : Type} {P a b : ℕ}
def bounded_rational_matrix_lie_algebra_height_and_submodule (K : ℕ) (A : Matrix m n ℚ) : Prop := ∃ B : Matrix m n ℤ, (∀ i j, |B i j| ≤ K) ∧ B.map (Int.cast : ℤ → ℚ) = A
theorem bounded_rational_matrix_lie_algebra_height_and_submodule.up {A : Matrix m n ℚ} (h : bounded_rational_matrix_lie_algebra_height_and_submodule a A) (k : a ≤ b) : bounded_rational_matrix_lie_algebra_height_and_submodule b A :=
  h.imp fun _ x => ⟨fun i j => (x.1 i j).trans (by exact_mod_cast k), x.2⟩
theorem bounded_rational_matrix_lie_algebra_height_and_submodule.mul [Fintype n] {A : Matrix m n ℚ} {B : Matrix n k ℚ} (hn : Fintype.card n ≤ P) (h : bounded_rational_matrix_lie_algebra_height_and_submodule (P ^ a) A)
    (k : bounded_rational_matrix_lie_algebra_height_and_submodule (P ^ b) B) : bounded_rational_matrix_lie_algebra_height_and_submodule (P ^ (a + b + 1)) (A * B) := by
  obtain ⟨A, a1, rfl⟩ := h
  obtain ⟨B, bound_iterated, rfl⟩ := k
  refine ⟨A * B, matrix_bounded_iff_entrywise.1 (bound_mono_real (mul_closed_in (matrix_bounded_iff_entrywise.2 a1) (matrix_bounded_iff_entrywise.2 bound_iterated)) ?_), Matrix.map_mul (f := Int.castRingHom ℚ)⟩
  rw [pow_succ', pow_add]; exact_mod_cast Nat.mul_le_mul_right _ hn
theorem bounded_rational_matrix_lie_algebra_height_and_submodule.sub_2 {A B : Matrix m n ℚ} (hP : 2 ≤ P) (h : bounded_rational_matrix_lie_algebra_height_and_submodule (P ^ a) A) (k : bounded_rational_matrix_lie_algebra_height_and_submodule (P ^ a) B) : bounded_rational_matrix_lie_algebra_height_and_submodule (P ^ (a + 1)) (A - B) := by
  obtain ⟨A, a1, rfl⟩ := h
  obtain ⟨B, bound_iterated, rfl⟩ := k
  refine ⟨A - B, matrix_bounded_iff_entrywise.1 (bound_mono_real (entrywise_bound_sub_group_action_estimates (matrix_bounded_iff_entrywise.2 a1) (matrix_bounded_iff_entrywise.2 bound_iterated)) ?_), by ext; simp⟩
  rw [pow_succ', ← two_mul]; exact_mod_cast Nat.mul_le_mul_right _ hP
theorem bounded_rational_matrix_lie_algebra_height_and_submodule.neg_2 {A : Matrix m n ℚ} (h : bounded_rational_matrix_lie_algebra_height_and_submodule a A) : bounded_rational_matrix_lie_algebra_height_and_submodule a (-A) := by
  obtain ⟨A, a1, rfl⟩ := h
  exact ⟨-A, by simpa using a1, by ext; simp⟩
theorem bounded_rational_matrix_lie_algebra_height_and_submodule.transpose_2 {A : Matrix m n ℚ} (h : bounded_rational_matrix_lie_algebra_height_and_submodule a A) : bounded_rational_matrix_lie_algebra_height_and_submodule a Aᵀ := by
  obtain ⟨A, a1, rfl⟩ := h
  exact ⟨Aᵀ, fun i j => a1 j i, rfl⟩
theorem bounded_rational_matrix_lie_algebra_height_and_submodule.smul {A : Matrix m n ℚ} {c : ℕ} (hc : c ≤ P) (h : bounded_rational_matrix_lie_algebra_height_and_submodule (P ^ a) A) : bounded_rational_matrix_lie_algebra_height_and_submodule (P ^ (a + 1)) ((c : ℚ) • A) := by
  obtain ⟨A, a1, rfl⟩ := h
  refine ⟨(c : ℤ) • A, fun i j => ?_, by ext; simp⟩
  rw [Matrix.smul_apply, smul_eq_mul, abs_mul, Nat.abs_cast, pow_succ', Nat.cast_mul]
  exact mul_le_mul (by exact_mod_cast hc) (a1 i j) (abs_nonneg _) (by positivity)
theorem bounded_integer_lift_zero : bounded_rational_matrix_lie_algebra_height_and_submodule a (0 : Matrix m n ℚ) := ⟨0, by simp, Matrix.map_zero _ Int.cast_zero⟩
theorem base_case_zero_power : bounded_rational_matrix_lie_algebra_height_and_submodule (P ^ 0) (J (Fin g) ℚ) := ⟨J (Fin g) ℤ, by
  rintro (i | i) (j | j) <;> simp [J, one_apply] <;> split_ifs <;> simp, by
  ext (i | i) (j | j) <;> simp [J, one_apply]⟩
theorem bounded_rational_matrix_lie_algebra_height_and_submodule.make_tuple {p q : theta_series_lie_algebra.is_product_function g r ℚ} (hP : 2 ≤ P) (hn : Fintype.card (fin_g_coproduct g) ≤ P) (h : bounded_rational_matrix_lie_algebra_height_and_submodule (P ^ a) p) (k : bounded_rational_matrix_lie_algebra_height_and_submodule (P ^ a) q) :
    bounded_rational_matrix_lie_algebra_height_and_submodule (P ^ (a + 0 + 1 + a + 1 + 1)) (make_tuple p q) := ((k.transpose_2.mul hn base_case_zero_power).mul hn h).sub_2 hP ((h.transpose_2.mul hn base_case_zero_power).mul hn k)
theorem bounded_rational_matrix_lie_algebra_height_and_submodule.submodule_of_sub {x : matrix_over g ℚ} {v : theta_series_lie_algebra.is_product_function g r ℚ} {S : neighborhood_structure r ℚ} (hP : 2 ≤ P) (hn : Fintype.card (fin_g_coproduct g) ≤ P) (h1 : bounded_rational_matrix_lie_algebra_height_and_submodule (P ^ a) x)
    (h2 : bounded_rational_matrix_lie_algebra_height_and_submodule (P ^ a) v) (h3 : bounded_rational_matrix_lie_algebra_height_and_submodule (P ^ a) S) : bounded_rational_matrix_lie_algebra_height_and_submodule (P ^ (a + 0 + 1)) (submodule_of_sub 0 x v S) := by
  have u : P ^ a ≤ P ^ (a + 0 + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  obtain ⟨Z, integer_matrix_one, total_scale⟩ := (h2.transpose_2.mul hn base_case_zero_power).neg_2
  obtain ⟨x, x1, rfl⟩ := h1.up u
  obtain ⟨S, s1, rfl⟩ := h3.up u
  obtain ⟨V, v1, v2⟩ := h2.up u
  rw [theta_series_lie_algebra.submodule_of_sub, ← total_scale, ← v2]
  generalize P ^ (a + 0 + 1) = K at *
  refine ⟨reindex (g_inverse_lipschitz g r) (g_inverse_lipschitz g r) (fromBlocks x (fromCols 0 V) (fromRows Z 0) (fromBlocks 0 S 0 0)), fun i j => ?_, ?_⟩
  · obtain ⟨i, rfl⟩ := (g_inverse_lipschitz g r).surjective i
    obtain ⟨j, rfl⟩ := (g_inverse_lipschitz g r).surjective j
    rcases i with i | i | i <;> rcases j with j | j | j <;> simp [x1, s1, v1, integer_matrix_one]
  · ext i j
    obtain ⟨i, rfl⟩ := (g_inverse_lipschitz g r).surjective i
    obtain ⟨j, rfl⟩ := (g_inverse_lipschitz g r).surjective j
    rcases i with i | i | i <;> rcases j with j | j | j <;> simp [fromBlocks_2]
end

end theta_series_lie_algebra.height_bounds_and_theta_series_approximation.G
