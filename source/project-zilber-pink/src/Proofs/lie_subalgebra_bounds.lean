import Proofs.lie_algebra_conjugation
import Proofs.lie_subalgebra_rational_maps

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.height_bounds_and_theta_series_approximation.G
open Matrix Complex matrix_quadratic_form_bounds Filter Topology
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (coord_is_special conjugate_by_gamma_group_action_analytic_solution)
open matrix_quadratic_form_bounds.number_theoretic_transfer (shift_le_out map_submodule_by_linear)
open matrix_quadratic_form_bounds.number_theoretic_transfer.G hiding pair_well_formed index_type_constructor
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

def exponential_covering_existence (g r : ℕ) (c : ℝ) (N X : ℕ) : Prop := ∀ (𝔥 : Lie (g + r)) T, bounded_element_condition c T → theta_series_lie_algebra.good_sequence_properties 𝔥 T → spectral_gap_data 𝔥 N →
  ∃ h : fin_g_coproduct (g + r) × fin_g_coproduct (g + r) → matrix_over (g + r) ℤ, (∀ k i j, |h k i j| ≤ X) ∧
    theta_series_lie_algebra.cons_bit 𝔥 = Submodule.span ℂ (Set.range fun k => theta_series_lie_algebra.toC (omega_is_good (h k)))
def normalizer_bound_condition (g : ℕ) (c : ℝ) (X Y : ℕ) : Prop := ∀ (𝔥 𝔫 : Lie g) τ, hermite_reduction_conditions c τ → matrix_quadratic_form_bounds.compatible_tau_lie 𝔥 τ → stewart_theorem_identity 𝔫 τ → 𝔫 ≤ 𝔥 →
  𝔥 ≤ 𝔫.normalizer → bounded_rational_submodule 𝔥.toSubmodule X → ∃ N v, projection_structure_step_filtration_projection 𝔫 N v ∧ N ≤ Y ∧ ∀ a b, |v a b| ≤ Y
def rational_nullspace_bound (κ : Type) [Fintype κ] (X Y : ℕ) : Prop := ∀ (ι : Type) (A : ι → κ → ℤ), (∀ i k, |A i k| ≤ X) →
  ∀ x : κ → ℚ, (∀ i, ∑ k, (A i k : ℚ) * x k = 0) → x ∈ Submodule.span ℚ
    {y | ∃ z : κ → ℤ, (∀ k, |z k| ≤ Y) ∧ (∀ i, ∑ k, A i k * z k = 0) ∧ y = fun k => (z k : ℚ)}

theorem dot_product_integer_bound {κ : Type} [Fintype κ] {f h : κ → ℤ} {X Y : ℕ} (a : ∀ k, |f k| ≤ X) (b : ∀ k, |h k| ≤ Y) :
    |∑ k, f k * h k| ≤ (Fintype.card κ * (X * Y) : ℕ) :=
  (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ ((X : ℤ) * Y) fun k _ => (abs_mul _ _).trans_le
    (mul_le_mul (a k) (b k) (abs_nonneg _) (Int.natCast_nonneg _))).trans_eq (by simp))
theorem rational_orthogonal_complement_trivial (le_H_plus_one_times_pi : gram_matrix_determinant) {𝔩 : Lie g} {τ : triplet_structure g} (n : matrix_quadratic_form_bounds.compatible_tau_lie 𝔩 τ) {y : matrix_over g ℚ} (hy : y ∈ 𝔩) (h : ∀ Y ∈ 𝔩, (y * Y).trace = 0) : y = 0 :=
  map_injective_matrix (K := ℝ) (((le_H_plus_one_times_pi g 𝔩 τ n).2.1 (matrix_map_K_to_C ℝ y) (map_mem_extension (U := 𝔩.toSubmodule) hy) fun Z one_point_weighted_sum_probabilistic_independence_bounds => (Submodule.span_le
    (p := LinearMap.ker (traceLinearMap _ ℝ ℝ ∘ₗ LinearMap.mulLeft ℝ (matrix_map_K_to_C ℝ y)))).2 (by
      rintro _ ⟨A, a, rfl⟩
      change (matrix_map_K_to_C ℝ y * matrix_map_K_to_C ℝ A).trace = 0
      rw [← matrix_cast_mul, trace_commutes_with_base_change, h A a, Rat.cast_zero]) one_point_weighted_sum_probabilistic_independence_bounds).trans map_zero_matrix.symm)
theorem lie_submodule_size_bound_condition {𝔩 : Lie (g + r)} {N : ℕ} (s : bounded_rational_submodule 𝔩.toSubmodule N) : spectral_gap_data 𝔩 N := ⟨1, identity_satisfies_galois_action_height_bounds, s.trans (Submodule.span_mono
  fun A h => And.intro h.1 (h.2.imp fun _ x => And.intro x.1 (x.2.trans (mul_right_one A).symm)))⟩
def project_onto_lie_g (𝔮 : Lie (g + r)) (h : ∀ A ∈ 𝔮, is_block_upper_triangular A) : Lie g := lie_subalgebra_of_predicate (fun a => ∃ A ∈ 𝔮, submatrix_top_left_sum_type A = a) ⟨0, zero_mem _, rfl⟩
  (by rintro _ _ ⟨A, a, rfl⟩ ⟨B, b, rfl⟩; exact ⟨A + B, add_mem a b, rfl⟩)
  (by rintro c _ ⟨A, a, rfl⟩; exact ⟨c • A, 𝔮.smul_mem c a, rfl⟩) (by
    rintro _ _ ⟨A, a, rfl⟩ ⟨B, b, rfl⟩
    obtain ⟨_, x⟩ := iff_decomposition.1 (h A a)
    obtain ⟨_, y⟩ := iff_decomposition.1 (h B b)
    exact ⟨A * B - B * A, ad_real_span_closure a b, by rw [sub_lie_subalgebra_constructions_and_rational_maps, map_mul_of_scalar x y, map_mul_of_scalar y x]⟩)
theorem period_domain_seminorm_axiom_bundle.projected_admissibility (F : period_domain_seminorm_axiom_bundle) {𝔮 : Lie (g + r)} {T : triplet_structure (g + r)} (a : theta_series_lie_algebra.good_sequence_properties 𝔮 T) : matrix_quadratic_form_bounds.good_sequence_properties (project_onto_lie_g 𝔮 a.2.1) (delta_i T) :=
  ⟨a.1.2, by
    rintro _ ⟨A, h, rfl⟩
    obtain ⟨_, x⟩ := iff_decomposition.1 (a.2.1 A h)
    exact (F.decomposition_of_scalar_element x).choose_spec.choose_spec.1, (real_matrix_lifts_to_complex (U := (project_onto_lie_g 𝔮 a.2.1).toSubmodule)).1 (mem_extension_iff_map.2 fun l =>
      ⟨_, lie_complex_extension_criterion.1 a.2.2 l, by rw [← F.projection_of_cartan_image a.1]; rfl⟩)⟩
theorem period_domain_seminorm_axiom_bundle.closure_preserves_admissibility (F : period_domain_seminorm_axiom_bundle) {𝒯 : Set (Bool → triplet_structure (g + r))} (h : ∀ T ∈ 𝒯, ∀ j, T j ∈ extended_siegel_domain g r) {b} (hb : ∀ j, b j ∈ extended_siegel_domain g r)
    (cl : b ∈ closure 𝒯) {𝔮 : Lie ((g + g) + (r + r))} (p : ∀ A ∈ 𝔮, is_block_upper_triangular A) (ad : ∀ T ∈ 𝒯, theta_series_lie_algebra.good_sequence_properties 𝔮 (base_three_property_automorphism_valuation_transfer T)) : theta_series_lie_algebra.good_sequence_properties 𝔮 (base_three_property_automorphism_valuation_transfer b) := by
  have c1 : Continuous (block_diag : (Bool → matrix_over (g + r) ℂ) → _) :=
    ((continuous_apply false).matrix_fromBlocks continuous_const continuous_const (continuous_apply true)).matrix_reindex _ _
  have co : ContinuousOn (fun (T : Bool → triplet_structure (g + r)) j => to_onnf_abbrev (T j)) {τ | ∀ j, τ j ∈ extended_siegel_domain g r} := continuousOn_pi.2 fun j =>
    F.cartan_image_continuous.comp (continuous_apply j).continuousOn fun _ h => h j
  refine ⟨(F.prod_additive hb).1, p, (F.prod_additive hb).2 ▸ (theta_series_lie_algebra.cons_bit 𝔮).closed_of_finiteDimensional.closure_subset_iff.2 ?_
    (((c1.comp_continuousOn co b hb).mono h).mem_closure_image cl)⟩
  rintro _ ⟨T, hT, rfl⟩
  have := (ad T hT).2.2
  rwa [(F.prod_additive (h T hT)).2] at this

theorem main_lie_subalgebra_existence (F : period_domain_seminorm_axiom_bundle) (le_H_plus_one_times_pi : gram_matrix_determinant) (field_descent_valuation_3 : field_descent_valuation) {c : ℝ} {N X X₁ X₃ : ℕ} (h1 : exponential_covering_existence g r c N X) (h2 : normalizer_bound_condition g c X X₁)
    (h3 : rational_nullspace_bound (fin_g_coproduct (g + r) × fin_g_coproduct (g + r)) (Fintype.card (fin_g_coproduct g × fin_g_coproduct g) * (X₁ * X) + X₁ * X) X₃) {a β : triplet_structure (g + r)}
    (ha : a ∈ extended_siegel_domain g r) (over_morphism_component_properties : bounded_element_condition c β) (ad : theta_series_lie_algebra.good_sequence_properties (lie_subalgebra_construction ⊥ a) β) (sz : spectral_gap_data (lie_subalgebra_construction ⊥ a) N) : ∃ 𝔠 : Lie (g + r), 𝔠 ≤ combined_lie_algebra ⊥ a ∧
      lie_subalgebra_construction ⊥ a ≤ 𝔠.normalizer ∧ (∀ T, theta_series_lie_algebra.good_sequence_properties (lie_subalgebra_construction ⊥ a) T → to_onnf_abbrev T - to_onnf_abbrev β ∈ theta_series_lie_algebra.cons_bit 𝔠) ∧
      bounded_rational_submodule 𝔠.toSubmodule (Fintype.card (fin_g_coproduct (g + r) × fin_g_coproduct (g + r)) * (X₃ * X)) := by
  obtain ⟨h, hb, e⟩ := h1 _ β over_morphism_component_properties ad sz
  have hq : ∀ k, omega_is_good (h k) ∈ lie_subalgebra_construction ⊥ a := fun k => mem_extension_implies_mem (K := ℂ) (U := (lie_subalgebra_construction ⊥ a).toSubmodule)
    (e.ge (Submodule.subset_span ⟨k, rfl⟩))
  have hx : ∀ A ∈ lie_subalgebra_construction ⊥ a, ∃ x : _ → ℚ, ∑ k, x k • omega_is_good (h k) = A := fun A hA =>
    (Submodule.mem_span_range_iff_exists_fun ℚ).1 (mem_extension_implies_mem (K := ℂ) ((Submodule.span_le (p := extend_scalars_submodule_theta_series_lie_algebra ℂ _)).2
      (by rintro _ ⟨k, rfl⟩; exact map_mem_extension (Submodule.subset_span ⟨k, rfl⟩)) (e.le (complexification_of_lie_element hA))))
  have pb := F.projected_admissibility ad
  obtain ⟨𝔩, le, sc_inv_lam_pow_c, w, nz⟩ := (field_descent_valuation_3 g _ _).1 (membership_gives_decomposition pb)
  have formal_deriv_coeff : ∀ T, theta_series_lie_algebra.good_sequence_properties (lie_subalgebra_construction ⊥ a) T → delta_i T ∈ matrix_quadratic_form_bounds.shifted_set 𝔩 (delta_i β) := fun T k =>
    w ▸ ⟨k.1.2, sub_mem (F.projected_admissibility k).2.2 pb.2.2⟩
  have am := F.holds_for_section ha bottom_is_subalgebra
  have pm := F.projected_admissibility am
  have lm : 𝔩 ≤ project_onto_lie_g _ am.2.1 := (((field_descent_valuation_3 g 𝔩 _).2 sc_inv_lam_pow_c).1 _ (formal_deriv_coeff a (F.predicate_holds_on_subalgebra ha bottom_is_subalgebra))).2 _ fun Y hY =>
    anticommuting_element_in_lie ((F.l1 g).1 _ ha.2).1 pm.2.2 hY.2 (lie_bracket_span_closure (U := 𝔩) (by
      rintro A hA _ ⟨B, b, rfl⟩
      obtain ⟨A, a', rfl⟩ := le hA
      obtain ⟨_, x⟩ := iff_decomposition.1 (ad.2.1 A a')
      obtain ⟨_, y⟩ := iff_decomposition.1 (am.2.1 B b)
      exact ⟨_, (membership_in_ideal_characterization.1 a').1 B b, by rw [sub_lie_subalgebra_constructions_and_rational_maps, map_mul_of_scalar x y, map_mul_of_scalar y x]⟩) Y hY.1 _ pm.2.2)
  obtain ⟨n, v, ⟨n0, pj⟩, n1, vb⟩ := h2 _ 𝔩 _ over_morphism_component_properties.2.1 (membership_gives_decomposition pb) sc_inv_lam_pow_c le nz (by
    rintro _ ⟨A, hA, rfl⟩
    obtain ⟨x, rfl⟩ := hx A hA
    rw [show submatrix_top_left_sum_type (∑ k, x k • omega_is_good (h k)) = ∑ k, x k • omega_is_good (submatrix_top_left_sum_type (h k)) from map_sum (module_restriction_map ℚ) _ _]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨⟨_, hq k, rfl⟩, submatrix_top_left_sum_type (h k), fun i j => hb k _ _, rfl⟩))
  have commutator_x : ∀ A ∈ lie_subalgebra_construction ⊥ a, ∀ B ∈ lie_subalgebra_construction ⊥ a, submatrix_top_left_sum_type (A * B - B * A) = submatrix_top_left_sum_type A * submatrix_top_left_sum_type B - submatrix_top_left_sum_type B * submatrix_top_left_sum_type A := fun A x B y => by
    obtain ⟨_, x⟩ := iff_decomposition.1 (ad.2.1 A x)
    obtain ⟨_, y⟩ := iff_decomposition.1 (ad.2.1 B y)
    rw [sub_lie_subalgebra_constructions_and_rational_maps, map_mul_of_scalar x y, map_mul_of_scalar y x]
  refine ⟨lie_subalgebra_of_predicate (fun A => A ∈ lie_subalgebra_construction ⊥ a ∧ submatrix_top_left_sum_type A ∈ 𝔩) ⟨zero_mem _, zero_mem _⟩ (fun _ _ x y => ⟨add_mem x.1 y.1, add_mem x.2 y.2⟩)
    (fun t _ x => ⟨LieSubalgebra.smul_mem _ t x.1, 𝔩.smul_mem t x.2⟩)
    fun A B x y => ⟨ad_real_span_closure x.1 y.1, commutator_x A x.1 B y.1 ▸ ad_real_span_closure x.2 y.2⟩, fun A hA => ?_, fun A x => normalizer_iff_bracket_in_subalgebra.2 fun B y =>
      ⟨ad_real_span_closure x y.1, commutator_x A x B y.1 ▸ normalizer_iff_bracket_in_subalgebra.1 (nz ⟨A, x, rfl⟩) _ y.2⟩, fun T k => lie_complex_extension_criterion.2 fun l =>
      ⟨lie_complex_extension_criterion.1 (sub_mem k.2.2 ad.2.2) l, ?_⟩, fun A hA => ?_⟩
  · obtain ⟨B, b, e⟩ := lm hA.2
    obtain ⟨u, u0, u1, double_submodule_via_product⟩ := F.exponential_integral_bound ha
    have u0 : u ∈ combined_lie_algebra ⊥ a := le_sup_left (b := pair_well_formed g ⊥) u0
    have d := sub_mem hA.1 (F.level_bound_propagation ha bottom_is_subalgebra b)
    obtain ⟨t, x⟩ := iff_decomposition.1 (ad.2.1 _ d)
    have y : good_data 0 (A - B + t • u) := by simpa using x.add (u1.smul t)
    have z := mem_extension_implies_mem (U := (combined_lie_algebra ⊥ a).toSubmodule) (low_in_set_truncated_gauge_approximation_3 u0 u1 double_submodule_via_product (by simpa using y.matrix_map_K_to_C (K := ℂ)) (by
      change matrix_map_K_to_C ℂ (submatrix_top_left_sum_type A - submatrix_top_left_sum_type B + t • submatrix_top_left_sum_type u) = 0
      rw [e, double_submodule_via_product, sub_self, smul_zero, add_zero, map_zero_matrix]) (by
      rw [← matrix_cast_mul, ← matrix_cast_mul, ← map_sub_matrix_lie_subalgebra_constructions_and_rational_maps]
      exact complexification_of_lie_element ((membership_in_ideal_characterization.1 (add_mem d (LieSubalgebra.smul_mem _ t (F.level_bound_propagation ha bottom_is_subalgebra u0)))).1 u u0)))
    simpa using add_mem (sub_mem (show _ ∈ combined_lie_algebra ⊥ a from z) (LieSubalgebra.smul_mem _ t u0)) b
  · have := mem_extension_iff_map.1 ((real_matrix_lifts_to_complex (U := 𝔩.toSubmodule)).2 (formal_deriv_coeff T k).2) l
    rwa [map_sub_distributive, ← F.projection_of_cartan_image k.1, ← F.projection_of_cartan_image ad.1] at this
  obtain ⟨x, rfl⟩ := hx A hA.1
  have lin : ∀ (x : _ → ℚ) (p : fin_g_coproduct g × fin_g_coproduct g), ∑ k, ((primrec_fst_of_tuple v (submatrix_top_left_sum_type (h k)) - (n : ℤ) • submatrix_top_left_sum_type (h k)) p.1 p.2 : ℤ) * x k =
      (∑ k, x k • omega_is_good (primrec_fst_of_tuple v (submatrix_top_left_sum_type (h k))) - (n : ℚ) • submatrix_top_left_sum_type (∑ k, x k • omega_is_good (h k))) p.1 p.2 := fun x p => by
    rw [show submatrix_top_left_sum_type (∑ k, x k • omega_is_good (h k)) = ∑ k, x k • omega_is_good (submatrix_top_left_sum_type (h k)) from map_sum (module_restriction_map ℚ) _ _, Finset.smul_sum,
      ← Finset.sum_sub_distrib, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [omega_is_good, Matrix.sub_apply, Matrix.smul_apply, map_apply, smul_eq_mul]
    push_cast; ring
  have weight_div_mul_left : ∀ x : _ → ℚ, ∑ k, x k • omega_is_good (primrec_fst_of_tuple v (submatrix_top_left_sum_type (h k))) ∈ 𝔩 := fun x => sum_mem fun k _ => 𝔩.smul_mem _ (pj _).1
  rw [← Fintype.linearCombination_apply, ← Submodule.mem_comap]
  refine Submodule.span_le.2 ?_
    (h3 _ (fun (p : fin_g_coproduct g × fin_g_coproduct g) k => (primrec_fst_of_tuple v (submatrix_top_left_sum_type (h k)) - (n : ℤ) • submatrix_top_left_sum_type (h k)) p.1 p.2) (fun p k => ?_) x fun p => ?_)
  · rintro _ ⟨z, integer_matrix_one, total_scale, rfl⟩
    refine Submodule.subset_span ⟨⟨sum_mem fun k _ => LieSubalgebra.smul_mem _ _ (hq k), ?_⟩, of fun i j => ∑ k, z k * h k i j,
      fun i j => dot_product_integer_bound integer_matrix_one fun k => hb k i j, ?_⟩
    · refine (𝔩.toSubmodule.smul_mem_iff (show (n : ℚ) ≠ 0 from Nat.cast_ne_zero.2 n0.ne')).1 ?_
      have : ∑ k, (z k : ℚ) • omega_is_good (primrec_fst_of_tuple v (submatrix_top_left_sum_type (h k))) - (n : ℚ) • submatrix_top_left_sum_type (∑ k, (z k : ℚ) • omega_is_good (h k)) = 0 :=
        Matrix.ext fun i j => (lin _ (i, j)).symm.trans (show _ = (0 : ℚ) by exact_mod_cast total_scale (i, j))
      exact sub_eq_zero.1 this ▸ weight_div_mul_left _
    · ext i j
      simp only [Fintype.linearCombination_apply, Matrix.sum_apply, omega_is_good, Matrix.smul_apply, map_apply, of_apply, smul_eq_mul]
      push_cast; rfl
  · rw [Nat.cast_add]
    refine (abs_sub _ _).trans (add_le_add (dot_product_integer_bound (fun q => vb _ q) fun q => hb k _ _) ?_)
    rw [Matrix.smul_apply, smul_eq_mul, abs_mul, Nat.abs_cast, Nat.cast_mul]
    exact mul_le_mul (by exact_mod_cast n1) (hb k _ _) (abs_nonneg _) (Int.natCast_nonneg _)
  · rw [lin, rational_orthogonal_complement_trivial le_H_plus_one_times_pi sc_inv_lam_pow_c.1 (sub_mem (weight_div_mul_left x) (𝔩.smul_mem _ hA.2)) fun Y hY => ?_]
    · rfl
    rw [show submatrix_top_left_sum_type (∑ k, x k • omega_is_good (h k)) = ∑ k, x k • omega_is_good (submatrix_top_left_sum_type (h k)) from map_sum (module_restriction_map ℚ) _ _, Finset.smul_sum,
      ← Finset.sum_sub_distrib, Finset.sum_mul, trace_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [smul_comm, ← smul_sub, ← neg_sub, smul_mul_assoc, neg_mul, trace_smul, trace_neg, (pj _).2 Y hY, neg_zero, smul_zero]

theorem bilinear_form_span_extension_integer_matrix_properties {A : Type} [Ring A] [Algebra ℚ A] {s t : Set A} {V : Submodule ℚ A} (h : ∀ y ∈ s, ∀ u ∈ t, y * u - u * y ∈ V) :
    ∀ y ∈ Submodule.span ℚ s, ∀ u ∈ Submodule.span ℚ t, y * u - u * y ∈ V := fun y hy u hu =>
  (Submodule.span_le (p := V.comap (LinearMap.mulRight ℚ u - LinearMap.mulLeft ℚ u))).2 (fun y hy =>
    (Submodule.span_le (p := V.comap (LinearMap.mulLeft ℚ y - LinearMap.mulRight ℚ y))).2 (h y hy) hu) hy
theorem minimal_ideal_existence {n : Type} [Fintype n] [DecidableEq n] {S W : Submodule ℚ (Matrix n n ℚ)} {X : ℕ} (hS : bounded_rational_submodule S X) (hW : bounded_rational_submodule W X) :
    ∃ U : Submodule ℚ (Matrix n n ℚ), W ≤ U ∧ (∀ y ∈ S, ∀ u ∈ U, y * u - u * y ∈ U) ∧
      (∀ V, W ≤ V → (∀ y ∈ S, ∀ u ∈ V, y * u - u * y ∈ V) → U ≤ V) ∧
      bounded_rational_submodule U ((2 * Fintype.card n * X + 1) ^ Fintype.card n ^ 2 * X) := by
  obtain ⟨U, u1, double_submodule_via_product, triple_product_of_t_minus_one_is_zero⟩ : ∃ U : Submodule ℚ (Matrix n n ℚ), W ≤ U ∧ (∀ y ∈ S, ∀ u ∈ U, y * u - u * y ∈ U) ∧
      ∀ V, W ≤ V → (∀ y ∈ S, ∀ u ∈ V, y * u - u * y ∈ V) → U ≤ V :=
    ⟨sInf {V | W ≤ V ∧ ∀ y ∈ S, ∀ u ∈ V, y * u - u * y ∈ V}, le_sInf fun _ h => h.1, fun y hy u hu =>
      Submodule.mem_sInf.2 fun V h => h.2 y hy u (Submodule.mem_sInf.1 hu V h), fun V a b => sInf_le ⟨a, b⟩⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℕ, ∀ j, β j = (2 * Fintype.card n * X + 1) ^ j * X := ⟨_, fun _ => rfl⟩
  obtain ⟨Z, one_point_weighted_sum_probabilistic_independence_bounds⟩ : ∃ Z : ℕ → Submodule ℚ (Matrix n n ℚ), ∀ j, Z j = Submodule.span ℚ {A ∈ U | ∃ B : Matrix n n ℤ,
    (∀ i k, |B i k| ≤ β j) ∧ B.map (Int.cast : ℤ → ℚ) = A} := ⟨_, fun _ => rfl⟩
  have mono : Monotone Z := fun i j h => by
    have : β i ≤ β j := by rw [hβ, hβ]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (Nat.succ_pos _) h)
    rw [one_point_weighted_sum_probabilistic_independence_bounds, one_point_weighted_sum_probabilistic_independence_bounds]
    refine Submodule.span_mono ?_
    rintro _ ⟨a, B, b, e⟩
    exact ⟨a, B, fun p q => (b p q).trans (Int.ofNat_le.2 this), e⟩
  have st : ∀ j, ∀ y ∈ S, ∀ u ∈ Z j, y * u - u * y ∈ Z (j + 1) := fun j y hy u hu => by
    have : Fintype.card n * (X * β j) + Fintype.card n * (β j * X) ≤ β (j + 1) := by
      rw [hβ (j + 1), pow_succ, mul_right_comm, ← hβ]; nlinarith
    rw [one_point_weighted_sum_probabilistic_independence_bounds] at hu ⊢
    refine bilinear_form_span_extension_integer_matrix_properties ?_ y (hS hy) u hu
    rintro _ ⟨a, A, a', rfl⟩ _ ⟨b, B, b', rfl⟩
    refine Submodule.subset_span ⟨double_submodule_via_product _ a _ b, A * B - B * A, fun p q => (abs_sub _ _).trans ((add_le_add
      (dot_product_integer_bound (fun t => a' p t) fun t => b' t q) (dot_product_integer_bound (fun t => b' p t) fun t => a' t q)).trans (by exact_mod_cast this)), ?_⟩
    ext p q; simp [Matrix.mul_apply]
  have w_is_grade_zero : W ≤ Z 0 := hW.trans (by
    rw [one_point_weighted_sum_probabilistic_independence_bounds, hβ, pow_zero, one_mul]
    refine Submodule.span_mono ?_
    rintro _ ⟨a, b⟩
    exact ⟨u1 a, b⟩)
  obtain ⟨j, delta_x_expansion_sum, delta_eq_difference⟩ : ∃ j ≤ Fintype.card n ^ 2, Z (j + 1) ≤ Z j := by
    by_contra! c
    have : ∀ j ≤ Fintype.card n ^ 2 + 1, j ≤ Module.finrank ℚ (Z j) := fun j => by
      induction j with
      | zero => exact fun _ => Nat.zero_le _
      | succ j ih => exact fun h => (ih (by omega)).trans_lt (Submodule.finrank_lt_finrank_of_lt
          (lt_of_le_not_ge (mono j.le_succ) (c j (by omega))))
    have := (this _ le_rfl).trans (Submodule.finrank_le _)
    rw [Module.finrank_matrix, Module.finrank_self, mul_one, ← sq] at this
    omega
  refine ⟨U, u1, double_submodule_via_product, triple_product_of_t_minus_one_is_zero, ?_⟩
  rw [bounded_rational_submodule, ← hβ, ← one_point_weighted_sum_probabilistic_independence_bounds]
  exact (triple_product_of_t_minus_one_is_zero (Z j) (w_is_grade_zero.trans (mono j.zero_le)) fun y hy u hu => delta_eq_difference (st j y hy u hu)).trans (mono delta_x_expansion_sum)

def extract_witness_from_existential_bounded_field_degree_framework (G X X₃ : ℕ) : ℕ := (2 * Fintype.card (fin_g_coproduct G) * (2 * (X₃ * X)) + 1) ^ Fintype.card (fin_g_coproduct G) ^ 2 * (2 * (X₃ * X))
section
variable (F : period_domain_seminorm_axiom_bundle) (le_H_plus_one_times_pi : gram_matrix_determinant) (field_descent_valuation_3 : field_descent_valuation) {c : ℝ} {Y X X₁ X₃ : ℕ} (red : ∀ τ ∈ symm_implies g, ∃ γ : multiplicative_submultiplicative g, hermite_reduction_conditions c (multiplicative_action_instance γ.1 τ))
  (h1 : exponential_covering_existence (g + g) (r + r) c Y X) (h2 : normalizer_bound_condition (g + g) c X X₁) (h3 : rational_nullspace_bound (fin_g_coproduct ((g + g) + (r + r)) × fin_g_coproduct ((g + g) + (r + r)))
    (Fintype.card (fin_g_coproduct (g + g) × fin_g_coproduct (g + g)) * (X₁ * X) + X₁ * X) X₃)
include F le_H_plus_one_times_pi field_descent_valuation_3 h1 h2 h3
theorem bounded_normalizer_subalgebra {b : triplet_structure (g + r)} (over_morphism_component_properties : bounded_element_condition c b) {a : Bool → triplet_structure (g + r)} (ha : ∀ j, a j ∈ extended_siegel_domain g r) (sz : spectral_gap_data (lie_subalgebra_construction ⊥ (base_three_property_automorphism_valuation_transfer a)) Y)
    (ad : theta_series_lie_algebra.good_sequence_properties (lie_subalgebra_construction ⊥ (base_three_property_automorphism_valuation_transfer a)) (base_three_property_automorphism_valuation_transfer fun _ => b)) {𝔞 : Lie (g + r)} (le_add_dup : theta_series_lie_algebra.compatible_tau_lie 𝔞 (a true))
    (x1 : to_onnf_abbrev (a true) - to_onnf_abbrev (a false) ∈ theta_series_lie_algebra.cons_bit 𝔞) : ∃ 𝔫, quotient_Galois_by_subgroup (lie_subalgebra_construction ⊥ (base_three_property_automorphism_valuation_transfer a)) 1 𝔫 ∧ bounded_rational_submodule 𝔫.toSubmodule
      (extract_witness_from_existential_bounded_field_degree_framework (g + r) X (Fintype.card (fin_g_coproduct ((g + g) + (r + r)) × fin_g_coproduct ((g + g) + (r + r))) * X₃)) ∧ 𝔫 ≤ 𝔞 := by
  have admissible_from_relation := F.prod_additive ha
  obtain ⟨𝔠, c1, c2, abs_le_one_cases, main_result_step_three⟩ := main_lie_subalgebra_existence F le_H_plus_one_times_pi field_descent_valuation_3 h1 h2 h3 admissible_from_relation.1 (((F.card_bound_2 g r g r).1 b b).2.1 c over_morphism_component_properties over_morphism_component_properties) ad sz
  rw [← mul_assoc] at main_result_step_three
  generalize Fintype.card (fin_g_coproduct ((g + g) + (r + r)) × fin_g_coproduct ((g + g) + (r + r))) * X₃ = Z at main_result_step_three ⊢
  have cf : 𝔠 ≤ box_sum_over_finite_set 1 𝔞 := c1.trans (sup_le (F.point_stabilizer_le_submodule admissible_from_relation.1 (admissible_from_relation.2 ▸ membership_in_doubled_subalgebra_iff.2 ⟨span_le_iff ((F.predicate_iff le_add_dup.1 le_add_dup.2.1).1 le_add_dup)
    (F.projection_satisfies_relation le_add_dup.1).2.2, by rwa [mul_right_one]⟩)) (bot_le_lie_ideal _))
  have conditional_select : ∀ A ∈ 𝔠, ∃ t, good_data t A := fun A h => iff_decomposition.1 ((F.holds_for_section admissible_from_relation.1 bottom_is_subalgebra).2.1 A (c1 h))
  have sp : ∀ (φ : matrix_over ((g + g) + (r + r)) ℚ →ₗ[ℚ] matrix_over (g + r) ℚ) (V : Submodule ℚ _), 𝔠.toSubmodule.map φ ≤ V →
      (∀ B : matrix_over _ ℤ, (∀ i j, |B i j| ≤ (Z * X : ℕ)) → ∃ B' : matrix_over _ ℤ, (∀ i j, |B' i j| ≤ (2 * (Z * X) : ℕ)) ∧ omega_is_good B' = φ (omega_is_good B)) →
      𝔠.toSubmodule.map φ ≤ Submodule.span ℚ {A ∈ V | ∃ B : matrix_over _ ℤ, (∀ i j, |B i j| ≤ (2 * (Z * X) : ℕ)) ∧
        B.map (Int.cast : ℤ → ℚ) = A} := fun φ V v h => Submodule.map_le_iff_le_comap.2 (main_result_step_three.trans (Submodule.span_le.2 (by
    rintro _ ⟨x, B, y, rfl⟩
    exact Submodule.subset_span ⟨v ⟨_, x, rfl⟩, h B y⟩)))
  have one : ∀ s, ∀ B : matrix_over ((g + g) + (r + r)) ℤ, (∀ i j, |B i j| ≤ (Z * X : ℕ)) → ∃ B' : matrix_over (g + r) ℤ,
      (∀ i j, |B' i j| ≤ (2 * (Z * X) : ℕ)) ∧ omega_is_good B' = block_extract_linear_map s s (omega_is_good B) := fun s B h =>
    ⟨block_extract_lower_right s s B, fun i j => (h _ _).trans (Int.ofNat_le.2 (by omega)), rfl⟩
  obtain ⟨U, u1, double_submodule_via_product, triple_product_of_t_minus_one_is_zero, u4⟩ := minimal_ideal_existence (S := 𝔠.toSubmodule.map (block_extract_linear_map true true) ⊔ 𝔠.toSubmodule.map (block_extract_linear_map false false))
    (W := 𝔠.toSubmodule.map (block_extract_linear_map true true - block_extract_linear_map false false)) (X := 2 * (Z * X))
    (sup_le (sp _ _ le_sup_left (one true)) (sp _ _ le_sup_right (one false))) (sp _ _ le_rfl fun B h =>
      ⟨block_extract_lower_right true true B - block_extract_lower_right false false B, fun i j => (abs_sub _ _).trans ((add_le_add (h _ _) (h _ _)).trans_eq (by
        push_cast; ring)), by ext i j; exact Int.cast_sub _ _⟩)
  have eta_to_fourth : ∀ s, ∀ A ∈ 𝔠, block_extract_lower_right s s A ∈ 𝔠.toSubmodule.map (block_extract_linear_map true true) ⊔ 𝔠.toSubmodule.map (block_extract_linear_map false false) := by
    rintro (_ | _) A h
    exacts [Submodule.mem_sup_right ⟨A, h, rfl⟩, Submodule.mem_sup_left ⟨A, h, rfl⟩]
  have low : ∀ V : Submodule ℚ (matrix_over (g + r) ℚ), (∀ A ∈ 𝔠, block_extract_lower_right true true A - block_extract_lower_right false false A ∈ V) →
      (∀ s, ∀ A ∈ 𝔠, ∀ u ∈ V, block_extract_lower_right s s A * u - u * block_extract_lower_right s s A ∈ V) → U ≤ V := fun V p q => triple_product_of_t_minus_one_is_zero V
    (by rintro _ ⟨A, h, rfl⟩; exact p A h) fun y hy u hu => by
      obtain ⟨_, ⟨A, x, rfl⟩, _, ⟨B, z, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hy
      rw [add_mul, mul_add, add_sub_add_comm]
      exact add_mem (q true A x u hu) (q false B z u hu)
  let 𝔑 : Lie (g + r) := lie_subalgebra_of_predicate (fun x => ∀ u ∈ U, x * u - u * x ∈ U) (by simp)
    (fun x y p q u h => by rw [add_mul, mul_add, add_sub_add_comm]; exact add_mem (p u h) (q u h))
    (fun t x p u h => by rw [smul_mul_assoc, mul_smul_comm, ← smul_sub]; exact U.smul_mem t (p u h))
    fun x y p q u h => by convert sub_mem (p _ (q u h)) (q _ (p u h)) using 1; noncomm_ring
  have scaled_partial_sum_probabilistic_independence_bounds_3 : ∀ s, ∀ A ∈ 𝔠, block_extract_lower_right s s A ∈ 𝔑 := fun s A h => double_submodule_via_product _ (eta_to_fourth s A h)
  have h_sub_le_nhood : U ≤ 𝔑.toSubmodule := low _ (fun A h => sub_mem (scaled_partial_sum_probabilistic_independence_bounds_3 _ A h) (scaled_partial_sum_probabilistic_independence_bounds_3 _ A h)) fun s A h u hu => ad_real_span_closure (scaled_partial_sum_probabilistic_independence_bounds_3 s A h) hu
  have homogeneous_polynomial_nonvanishing_criterion_def : U ≤ (ev_z_eval_one 𝔞).toSubmodule := low _ (fun A h => ⟨by simpa only [mul_right_one] using (cf h).2.2.2, by
      obtain ⟨t, x⟩ := conditional_select A h
      simpa using (x.block_extract_lower_right true).sub_2 (x.block_extract_lower_right false)⟩) fun s A h u hu => ⟨normalizer_iff_bracket_in_subalgebra.1 (by
      cases s
      · simpa only [mul_right_one, sub_sub_cancel] using sub_mem (cf h).2.2.1 (𝔞.le_normalizer (cf h).2.2.2)
      · exact (cf h).2.2.1) u hu.1, ((conditional_select A h).choose_spec.block_extract_lower_right s).commutator_x hu.2⟩
  refine ⟨lie_subalgebra_of_predicate (· ∈ U) (zero_mem _) (fun _ _ => add_mem) (fun t _ => U.smul_mem t) fun x y p q => h_sub_le_nhood p y q,
    ⟨fun A h => (homogeneous_polynomial_nonvanishing_criterion_def h).2, fun T h k => ?_⟩, u4, fun A h => (homogeneous_polynomial_nonvanishing_criterion_def h).1⟩
  have graded_alg_hom_iterated := F.prod_additive (T := fun _ => b) fun _ => over_morphism_component_properties.1
  have d : ∀ l : ℂ →ₗ[ℚ] ℚ, ∃ A ∈ 𝔠, ∀ s, block_extract_lower_right s s A = (to_onnf_abbrev (T s)).map l - (to_onnf_abbrev b).map l := fun l =>
    ⟨_, lie_complex_extension_criterion.1 (abs_le_one_cases _ k) l, fun s => by
      rw [(F.prod_additive h).2, graded_alg_hom_iterated.2, linear_map_sub_lie_subalgebra_constructions_and_rational_maps, graded_pair_map _ (map_zero l), graded_pair_map _ (map_zero l), block_sub, block_diag_extract, block_diag_extract, if_pos rfl, if_pos rfl]⟩
  refine ⟨lie_complex_extension_criterion.2 fun l => normalizer_iff_bracket_in_subalgebra.2 ?_, lie_complex_extension_criterion.2 fun l => ?_⟩
  · obtain ⟨A, x, e⟩ := d l
    have j := normalizer_iff_bracket_in_subalgebra.1 (c2 (lie_complex_extension_criterion.1 ad.2.2 l))
    rw [graded_alg_hom_iterated.2, graded_pair_map _ (map_zero l)] at j
    generalize (to_onnf_abbrev b).map l = y at e j
    have symplectic_block_from_XZ : ∀ s, ∀ A, block_extract_lower_right s s (block_diag (fun _ => y) * A - A * block_diag fun _ => y) = y * block_extract_lower_right s s A - block_extract_lower_right s s A * y := fun s A => by
      rw [block_sub, block_diag_mul_left, block_diag_mul_right]
    have : y ∈ 𝔑 := fun u hu => (low (U ⊓ U.comap (LinearMap.mulLeft ℚ y - LinearMap.mulRight ℚ y)) (fun A h =>
      ⟨u1 ⟨A, h, rfl⟩, by
        have : block_extract_lower_right true true _ - block_extract_lower_right false false _ ∈ U := u1 ⟨_, j A h, rfl⟩
        rw [symplectic_block_from_XZ, symplectic_block_from_XZ] at this
        change y * _ - _ * y ∈ U
        convert this using 1; noncomm_ring⟩) (fun s A h u hu => ⟨scaled_partial_sum_probabilistic_independence_bounds_3 s A h u hu.1, by
        have := add_mem (scaled_partial_sum_probabilistic_independence_bounds_3 s _ (j A h) u hu.1) (scaled_partial_sum_probabilistic_independence_bounds_3 s A h (y * u - u * y) hu.2)
        rw [symplectic_block_from_XZ] at this
        change y * _ - _ * y ∈ U
        convert this using 1; noncomm_ring⟩) hu).2
    have z := add_mem (scaled_partial_sum_probabilistic_independence_bounds_3 true A x) this
    rwa [e, sub_add_cancel] at z
  · obtain ⟨A, x, e⟩ := d l
    have : block_extract_lower_right true true A - block_extract_lower_right false false A ∈ U := u1 ⟨A, x, rfl⟩
    rwa [e, e, sub_sub_sub_cancel_right, ← linear_map_sub_lie_subalgebra_constructions_and_rational_maps, ← mul_right_one (to_onnf_abbrev (T false))] at this
include red
theorem existence_of_bounded_normal_subgroup {κ : multiplicative_submultiplicative (g + r)} (hκ : fixes_low_vectors κ) {b : triplet_structure (g + r)} (hb : b ∈ extended_siegel_domain g r) {a : Bool → triplet_structure (g + r)}
    (ha : ∀ j, a j ∈ extended_siegel_domain g r) (sz : spectral_gap_data (lie_subalgebra_construction ⊥ (base_three_property_automorphism_valuation_transfer a)) Y) (ad : theta_series_lie_algebra.good_sequence_properties (lie_subalgebra_construction ⊥ (base_three_property_automorphism_valuation_transfer a)) (base_three_property_automorphism_valuation_transfer fun j => cond j (multiplicative_action_instance κ.1 b) b))
    {𝔞 : Lie (g + r)} (le_add_dup : theta_series_lie_algebra.compatible_tau_lie 𝔞 (a true)) (x1 : to_onnf_abbrev (a true) - conjugate_by_gamma_group_action_analytic_solution ℂ κ (to_onnf_abbrev (a false)) ∈ theta_series_lie_algebra.cons_bit 𝔞) :
    ∃ 𝔫, quotient_Galois_by_subgroup (lie_subalgebra_construction ⊥ (base_three_property_automorphism_valuation_transfer a)) κ 𝔫 ∧ spectral_gap_data 𝔫
      (extract_witness_from_existential_bounded_field_degree_framework (g + r) X (Fintype.card (fin_g_coproduct ((g + g) + (r + r)) × fin_g_coproduct ((g + g) + (r + r))) * X₃)) ∧ 𝔫 ≤ 𝔞 := by
  obtain ⟨γ, hγ, over_morphism_component_properties⟩ := (F.ad_J_is_idempotent_cubed g r).2.2.2.2.2.2 c red _ (F.action_preserves_cartan_and_transforms_image hb hκ).1
  have hβ : ∀ j : Bool, fixes_low_vectors (cond j γ (γ * κ)) := by rintro (_ | _); exacts [units_mul hγ hκ, hγ]
  obtain ⟨δ, d1, -, -, D4_vec_mul_injective⟩ := F.bound_two_a hβ
  have q := F.galois_action_on_larger_subalgebra (𝔲 := ⊥) (F.prod_additive ha).1 d1
  have diagonal_torus_element_root_group_frobenius := F.transpose_2 d1 q
  rw [D4_vec_mul_injective a ha] at diagonal_torus_element_root_group_frobenius
  obtain ⟨h_approx_extension, action_preserves_C⟩ := exists_equivariant_conjugate γ 𝔞
  have relation_monotone_zero_level : ∀ T : Bool → triplet_structure (g + r), (∀ j, T j ∈ extended_siegel_domain g r) → to_onnf_abbrev (multiplicative_action_instance γ.1 (T true)) - to_onnf_abbrev (multiplicative_action_instance (γ * κ).1 (T false)) =
      conjugate_by_gamma_group_action_analytic_solution ℂ γ (to_onnf_abbrev (T true) - conjugate_by_gamma_group_action_analytic_solution ℂ κ (to_onnf_abbrev (T false))) := fun T h => by
    rw [(F.action_preserves_cartan_and_transforms_image (h true) hγ).2, (F.action_preserves_cartan_and_transforms_image (h false) (units_mul hγ hκ)).2, group_action_sub, ← mul_right_mul]
  obtain ⟨exponential_size_witness, ⟨p0, int_vec_to_rat⟩, s, le⟩ := bounded_normalizer_subalgebra F le_H_plus_one_times_pi field_descent_valuation_3 h1 h2 h3 over_morphism_component_properties (a := map_submodule_by_linear (fun j => cond j γ (γ * κ)) a)
    (fun j => (F.action_preserves_cartan_and_transforms_image (ha j) (hβ j)).1) (diagonal_torus_element_root_group_frobenius.1 Y sz) (by
      have := (diagonal_torus_element_root_group_frobenius.2 _).2 ad
      rw [D4_vec_mul_injective _ (by rintro (_ | _); exacts [hb, (F.action_preserves_cartan_and_transforms_image hb hκ).1])] at this
      convert this using 2
      ext1 j
      cases j
      exacts [(F.action_is_composition_cartan_decomposition_and_conjugation_properties hb hγ hκ).symm, rfl]) (((F.transpose_2 hγ action_preserves_C).2 _).1 le_add_dup) (by
      have := (membership_equiv_under_lie_correspondence action_preserves_C _).1 x1
      rw [← relation_monotone_zero_level a ha] at this
      exact this)
  obtain ⟨𝔫, cn⟩ := exists_equivariant_conjugate γ⁻¹ exponential_size_witness
  have h_char_coeff := conjugation_map_apply (ad_action_inverse cn) (inv_inv γ).symm
  refine ⟨𝔫, ⟨fun A h => ?_, fun T h k => ?_⟩, (F.transpose_2 (units_inv hγ) cn).1 _ (lie_submodule_size_bound_condition s),
    fun A h => (mem_lie_iff_algebra_map action_preserves_C A).2 (le ((mem_lie_iff_algebra_map h_char_coeff A).1 h))⟩
  · have := (p0 _ ((mem_lie_iff_algebra_map h_char_coeff A).1 h)).local_data_structure_p_adic_valuation_galois_2 (units_inv hγ)
    rwa [← mul_right_mul, inv_mul_cancel, mul_right_one] at this
  have m' := fun j => (F.action_preserves_cartan_and_transforms_image (h j) (hβ j)).1
  obtain ⟨one_le_y_x, y2⟩ := int_vec_to_rat (map_submodule_by_linear (fun j => cond j γ (γ * κ)) T) m' (by rw [← D4_vec_mul_injective T h]; exact (diagonal_torus_element_root_group_frobenius.2 _).2 k)
  rw [mul_right_one] at y2
  refine ⟨?_, (membership_equiv_under_lie_correspondence h_char_coeff _).2 (by rw [← relation_monotone_zero_level T h]; exact y2)⟩
  have := ((F.transpose_2 (units_inv hγ) cn).2 _).1 ((F.predicate_iff (m' true) fun A h => iff_decomposition.2 ⟨0, p0 A h⟩).2 (F.point_stabilizer_le_submodule (m' true) one_le_y_x))
  replace this : theta_series_lie_algebra.compatible_tau_lie 𝔫 (T true) := F.action_inverse_compose_id (h true) hγ ▸ this
  exact span_le_iff ((F.predicate_iff this.1 this.2.1).1 this) (F.projection_satisfies_relation this.1).2.2
theorem bounded_subgroup_from_closure_data (M : ℕ) (G : Type) [Group G] (ρ : Bool → G →* multiplicative_submultiplicative (g + r)) π 𝒯 (𝔲 : Sub r) b (κ : multiplicative_submultiplicative (g + r)) (N : ℕ) t
    (D : triangular_structure ρ π 𝒯) (u : automorphic_data_structure_automorphic_equivariance_bounds 𝔲) (hκ : fixes_low_vectors κ) (hb : b ∈ extended_siegel_domain g r) (cl : (fun j => cond j (multiplicative_action_instance κ.1 b) b) ∈ closure 𝒯) a
    (ha : a ∈ 𝒯) (s1 : spectral_gap_data (lie_subalgebra_construction ⊥ (base_three_property_automorphism_valuation_transfer a)) N) (s2 : spectral_gap_data (lie_subalgebra_construction ⊥ (base_three_property_automorphism_valuation_transfer a)) Y) (ad : ∀ T ∈ 𝒯, theta_series_lie_algebra.good_sequence_properties (lie_subalgebra_construction ⊥ (base_three_property_automorphism_valuation_transfer a)) (base_three_property_automorphism_valuation_transfer T)) s (hs : s ∈ 𝒯)
    (matrix_conjugate : ∀ γ, matrix_quadratic_form_bounds.compatible_data (omega_is_good (ρ true γ * κ * (ρ false γ)⁻¹).1) (lie_subalgebra_construction 𝔲 (s false)) (lie_subalgebra_construction 𝔲 (s true))) (α : Bool → multiplicative_submultiplicative (g + r))
    (hα : ∀ j, fixes_low_vectors (α j)) (st : (α true)⁻¹ * κ * α false ∈ star_preserves_lie_bracket g r M) : main_conjunction_structure (M := M) 𝔲 N
      (extract_witness_from_existential_bounded_field_degree_framework (g + r) X (Fintype.card (fin_g_coproduct ((g + g) + (r + r)) × fin_g_coproduct ((g + g) + (r + r))) * X₃))
      (multiplicative_action_instance (α false)⁻¹.1 (s false)) (multiplicative_action_instance (α true)⁻¹.1 (s true)) (.inl t) := by
  have m := D.mem s hs
  have le : intersection_of_conjugated_subalgebras (ρ true) (lie_subalgebra_construction 𝔲 (s true)) ≤ lie_subalgebra_construction 𝔲 (s true) := fun A h => by
    have := h 1
    rwa [map_one, mul_right_one] at this
  have x1 := main_membership_result_lie_subalgebra_constructions_and_rational_maps F D u hκ hb cl hs matrix_conjugate ha
  have le_add_dup := sub_module_action_property F D u hs a ha
  generalize intersection_of_conjugated_subalgebras (ρ true) (lie_subalgebra_construction 𝔲 (s true)) = 𝔞 at le x1 le_add_dup
  have good_dim : ∀ T : Bool → triplet_structure (g + r), (∀ j, T j ∈ extended_siegel_domain g r) → theta_series_lie_algebra.good_sequence_properties (lie_subalgebra_construction ⊥ (base_three_property_automorphism_valuation_transfer a)) (base_three_property_automorphism_valuation_transfer T) →
      to_onnf_abbrev (T true) ∈ theta_series_lie_algebra.cons_bit 𝔞.normalizer ∧ to_onnf_abbrev (T true) - conjugate_by_gamma_group_action_analytic_solution ℂ κ (to_onnf_abbrev (T false)) ∈ theta_series_lie_algebra.cons_bit 𝔞 := fun T h k => by
    have := F.affine_set (F.prod_additive (D.mem a ha)).1 k (𝔣 := box_sum_over_finite_set κ 𝔞) (by
      rw [(F.prod_additive (D.mem a ha)).2]
      exact membership_in_doubled_subalgebra_iff.2 ⟨span_le_iff ((F.predicate_iff le_add_dup.1 le_add_dup.2.1).1 le_add_dup) (F.projection_satisfies_relation le_add_dup.1).2.2, x1⟩)
    rw [(F.prod_additive h).2] at this
    exact membership_in_doubled_subalgebra_iff.1 this
  obtain ⟨h_bound_37, ⟨p0, int_vec_to_rat⟩, sz, na'⟩ := existence_of_bounded_normal_subgroup F le_H_plus_one_times_pi field_descent_valuation_3 red h1 h2 h3 hκ hb (D.mem a ha) s2 (F.closure_preserves_admissibility D.mem
    (by rintro (_ | _); exacts [hb, (F.action_preserves_cartan_and_transforms_image hb hκ).1]) cl (ad a ha).2.1 ad) le_add_dup x1
  have hα' := fun j => units_inv (hα j)
  refine ⟨F.preservation_of_subalgebra_relation_under_twist hα' m ⟨_, N, le_rfl, ad s hs, s1, fun T₀ h₀ T₂ h₂ k => F.centralizer_inclusion (m true) u ⟨h₂, ?_⟩⟩, ?_⟩
  · have matrix_right_inverse := (good_dim (fun j => cond j T₂ T₀) (by rintro (_ | _); exacts [h₀.1, h₂]) k).2
    have matrix_left_inverse := (membership_equiv_under_lie_correspondence ((F.galois_analytic_div g r _ (F.of_symm_c hκ)).2.1 𝔲) _).1 h₀.2
    convert add_mem (span_le_iff le (sub_mem matrix_right_inverse (good_dim s m (ad s hs)).2))
      (span_le_iff ((le_sup_right : pair_well_formed g 𝔲 ≤ combined_lie_algebra 𝔲 _).trans (F.level_bound_propagation (m true) u)) matrix_left_inverse) using 1
    simp only [group_action_sub, cond_true, cond_false]; abel
  · obtain ⟨𝔫, c⟩ := exists_equivariant_conjugate (α true)⁻¹ h_bound_37
    have n1 : theta_series_lie_algebra.compatible_tau_lie h_bound_37 (s true) := (F.predicate_iff (m true) fun A h => iff_decomposition.2 ⟨0, p0 A h⟩).2
      (F.point_stabilizer_le_submodule (m true) (int_vec_to_rat s m (ad s hs)).1)
    have mk := F.action_preserves_cartan_and_transforms_image (m false) hκ
    refine ⟨𝔫, ((F.transpose_2 (hα' true) c).2 _).1 n1, fun A hA j => ?_,
      (F.transpose_2 (hα' true) c).1 _ sz, fun T hT => ?_,
      _, inv_mem st, _, (F.adjoint_conjugation_equivalence (hα' true) c (m true) mk.1).1 ⟨mk.1, ?_⟩, ?_⟩
    · have := (p0 _ ((mem_lie_iff_algebra_map (ad_action_inverse c) A).1 hA)).local_data_structure_p_adic_valuation_galois_2 (hα' true)
      rw [group_action_inv_left_group_action_estimates] at this
      rw [eigenvector_iff_diag_eigenvalue.2 this.2 j, zero_smul]
    · obtain ⟨T, h, rfl⟩ := F.exists_tau_matching_JQ (hα' true) hT.1
      exact (F.adjoint_conjugation_equivalence (hα' true) (F.subalgebra_action_compatibility (m true) (hα' true)) (m true) h).1 (F.centralizer_inclusion (m true) u
        ⟨h, span_le_iff (na'.trans le) ((F.adjoint_conjugation_equivalence (hα' true) c (m true) h).2 hT).2⟩)
    · rw [mk.2, ← neg_sub]
      exact neg_mem (int_vec_to_rat s m (ad s hs)).2
    · rw [← F.action_is_composition_cartan_decomposition_and_conjugation_properties (m false) (hα' true) hκ, ← F.action_is_composition_cartan_decomposition_and_conjugation_properties (m false)
        (units_inv (units_mul (units_mul (hα' true) hκ) (hα false))) (units_mul (hα' true) hκ)]
      exact congrArg (fun x : multiplicative_submultiplicative (g + r) => multiplicative_action_instance x.1 (s false)) (by group)
end
end theta_series_lie_algebra.height_bounds_and_theta_series_approximation.G
