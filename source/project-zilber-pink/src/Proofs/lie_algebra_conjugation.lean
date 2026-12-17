import Proofs.block_matrix_assembly
import Proofs.diophantine_bounded_span
import Proofs.lie_ideal_group_action
set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.height_bounds_and_theta_series_approximation.G
open Matrix Complex matrix_quadratic_form_bounds Filter Topology
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (coord_is_special conjugate_by_gamma_group_action_analytic_solution)
open matrix_quadratic_form_bounds.number_theoretic_transfer (shift_le_out p_adic_valuation_bound_spectral_decomposition_core compatible_family_truncated_gauge_approximation kronecker_conjugation_matrix commutator_kronecker int_to_real_matrix span_of_integer_set diophantine_approx_class conjugated_representation map_submodule_by_linear fraction_ring_embedding sub_module_closure_inductive)
open matrix_quadratic_form_bounds.number_theoretic_transfer.G hiding pair_well_formed index_type_constructor
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem torus_properties_from_vanishing (F : period_domain_seminorm_axiom_bundle) : growth_bound_def.torus_properties := fun _ _ _ h =>
  have u : automorphic_data_structure_automorphic_equivariance_bounds (⊥ : Sub _) := fun S hS => by rw [(Submodule.mem_bot ℚ).1 hS]; exact isSymm_zero
  ⟨F.predicate_holds_on_subalgebra h u, F.centralizer_inclusion h u, fun _ => F.normalizer_implies_membership h u, fun _ => F.galois_action_on_larger_subalgebra h⟩
theorem bottom_is_subalgebra : automorphic_data_structure_automorphic_equivariance_bounds (⊥ : Sub r) := fun S hS => by rw [(Submodule.mem_bot ℚ).1 hS]; exact isSymm_zero
theorem bot_le_lie_ideal (𝔩 : Lie (g + r)) : pair_well_formed g ⊥ ≤ 𝔩 := LieSubalgebra.lieSpan_le.2 (by
  rintro _ ⟨S, hS, rfl⟩
  rw [(Submodule.mem_bot ℚ).1 hS]; simp)
theorem conj_map_sylvester {G : ℕ} {α β : multiplicative_submultiplicative G} {a b c : Lie G} (h : matrix_quadratic_form_bounds.compatible_data (omega_is_good α.1) b c) (k : matrix_quadratic_form_bounds.compatible_data (omega_is_good β.1) a b) :
    matrix_quadratic_form_bounds.compatible_data (omega_is_good (α * β).1) a c := conjugate_subalgebra_exists fun A => by rw [mul_right_mul, mem_lie_iff_algebra_map k, mem_lie_iff_algebra_map h]
theorem ad_action_inverse {G : ℕ} {α : multiplicative_submultiplicative G} {a b : Lie G} (h : matrix_quadratic_form_bounds.compatible_data (omega_is_good α.1) a b) : matrix_quadratic_form_bounds.compatible_data (omega_is_good (α⁻¹).1) b a :=
  conjugate_subalgebra_exists fun A => by rw [mem_lie_iff_algebra_map h, group_action_inv_left_group_action_estimates]
theorem graded_mul {R : Type} [CommRing R] (A B : Bool → matrix_over (g + r) R) : block_diag A * block_diag B = block_diag fun j => A j * B j :=
  block_matrix_ext fun s t => by rw [block_diag_mul_left, block_diag_extract, block_diag_extract]; split_ifs <;> simp
theorem map_one_lie_subalgebra_constructions_and_rational_maps_3 {R : Type} [CommRing R] : block_diag (fun _ => (1 : matrix_over (g + r) R)) = 1 := block_matrix_ext fun s t => by
  have := block_diag_mul_left (R := R) (g := g) (r := r) s t (fun _ => 1) 1
  rwa [mul_one, one_mul] at this
abbrev base_three_property_automorphism_valuation_transfer (T : Bool → triplet_structure (g + r)) : triplet_structure ((g + g) + (r + r)) := combine_integrals (T false) (T true)
theorem bounded_integer_matrices_finite_lie_subalgebra_constructions_and_rational_maps (G Y : ℕ) : {B : matrix_over G ℤ | ∀ i j, |B i j| ≤ Y}.Finite :=
  (Set.Finite.pi' fun _ => Set.Finite.pi' fun _ => Set.finite_Icc (-(Y : ℤ)) Y).subset fun _ h i j => abs_le.1 (h i j)
theorem bounded_lie_elements_finite (G Y : ℕ) : {𝔮 : Lie G | bounded_rational_submodule 𝔮.toSubmodule Y}.Finite := by
  have le : ∀ a b : Lie G, bounded_rational_submodule a.toSubmodule Y → {B : matrix_over G ℤ | (∀ i j, |B i j| ≤ Y) ∧ omega_is_good B ∈ a} =
      {B : matrix_over G ℤ | (∀ i j, |B i j| ≤ Y) ∧ omega_is_good B ∈ b} → a ≤ b := fun a b h e x hx =>
    (Submodule.span_le (p := b.toSubmodule)).2 (by rintro _ ⟨h1, B, h2, rfl⟩; exact (e.subset ⟨h2, h1⟩).2) (h hx)
  exact Set.Finite.of_injOn (f := fun 𝔮 : Lie G => {B : matrix_over G ℤ | (∀ i j, |B i j| ≤ Y) ∧ omega_is_good B ∈ 𝔮})
    (t := {s | s ⊆ {B : matrix_over G ℤ | ∀ i j, |B i j| ≤ Y}}) (fun _ _ _ h => h.1) (fun a ha b hb e => le_antisymm (le a b ha e) (le b a hb e.symm)) (bounded_integer_matrices_finite_lie_subalgebra_constructions_and_rational_maps G Y).finite_subsets
theorem bounded_group_elements_finite (G Y : ℕ) : {κ : multiplicative_submultiplicative G | shift_le_out Y κ.1}.Finite :=
  ((bounded_integer_matrices_finite_lie_subalgebra_constructions_and_rational_maps G Y).preimage Subtype.val_injective.injOn).subset fun κ h i j => by
    have := h i j
    rw [Int.norm_eq_abs] at this
    exact_mod_cast this
theorem and_le_E6 {𝔩 : Lie (g + r)} {N N' : ℕ} (h : spectral_gap_data 𝔩 N) (hN : N ≤ N') : spectral_gap_data 𝔩 N' :=
  let ⟨γ, a, b⟩ := h
  ⟨γ, a, b.trans (Submodule.span_mono fun _ ⟨x, B, y, z⟩ => ⟨x, B, fun i j => (y i j).trans (by exact_mod_cast hN), z⟩)⟩

namespace period_domain_seminorm_axiom_bundle
variable (F : period_domain_seminorm_axiom_bundle)
include F
theorem exists_preimage_under_projection_cartan_decomposition_and_conjugation_properties {γ : multiplicative_submultiplicative (g + r)} (k : fixes_low_vectors γ) : ∃ γ₀ : multiplicative_submultiplicative g, γ₀.1 = submatrix_top_left_sum_type γ.1 :=
  let ⟨a, _, _, h, _⟩ := ((F.double_poly_map g r).2.2.1 γ k).2
  ⟨a, h⟩
theorem inverse_commutes_with_projection {γ : multiplicative_submultiplicative (g + r)} (k : fixes_low_vectors γ) {γ₀ : multiplicative_submultiplicative g} (e : γ₀.1 = submatrix_top_left_sum_type γ.1) : (γ₀⁻¹).1 = submatrix_top_left_sum_type (γ⁻¹).1 := by
  obtain ⟨δ, h⟩ := F.exists_preimage_under_projection_cartan_decomposition_and_conjugation_properties (units_inv k)
  have := implies_projection k (units_inv k) e h
  rw [mul_inv_cancel] at this
  rw [← h, ← eq_inv_of_mul_eq_one_right (Subtype.ext (this.trans truncation_preserves_one) : γ₀ * δ = 1)]
theorem path_continuous {γ : multiplicative_submultiplicative (g + r)} (k : fixes_low_vectors γ) : ContinuousOn (multiplicative_action_instance γ.1) (extended_siegel_domain g r) := fun T h => by
  obtain ⟨γ₀, e⟩ := F.exists_preimage_under_projection_cartan_decomposition_and_conjugation_properties k
  have d : (den γ.1 T).det ≠ 0 := by
    rw [(F.ad_J_is_idempotent_cubed g r).2.2.1 γ k, ← e]; exact (((F.choice_q_H_pi_bound g).2.1 γ₀).2 _ h.2).1
  have c2 : Continuous (den γ.1) := (continuous_const.mul continuous_id).add continuous_const
  have e : (fun T : triplet_structure (g + r) => (den γ.1 T)⁻¹) = fun T => ((den γ.1 T).det)⁻¹ • (den γ.1 T).adjugate := by
    funext σ; rw [Matrix.inv_def, Ring.inverse_eq_inv']
  have abs_le_one_cases : ContinuousAt (fun T : triplet_structure (g + r) => (den γ.1 T)⁻¹) T :=
    e ▸ ((c2.matrix_det.continuousAt).inv₀ d).smul c2.matrix_adjugate.continuousAt
  exact ((((continuous_const.mul continuous_id).add continuous_const).continuousAt).mul abs_le_one_cases).continuousWithinAt
theorem closure_preserved_under_map {α : Bool → multiplicative_submultiplicative (g + r)} (k : ∀ j, fixes_low_vectors (α j)) {𝒯 : Set (Bool → triplet_structure (g + r))}
    (h : ∀ T ∈ 𝒯, ∀ j, T j ∈ extended_siegel_domain g r) {b} (hb : ∀ j, b j ∈ extended_siegel_domain g r) (cl : b ∈ closure 𝒯) :
    map_submodule_by_linear α b ∈ closure (map_submodule_by_linear α '' 𝒯) :=
  have co : ContinuousOn (map_submodule_by_linear α) {τ | ∀ j, τ j ∈ extended_siegel_domain g r} := continuousOn_pi.2 fun j =>
    (F.path_continuous (k j)).comp (continuous_apply j).continuousOn fun _ h => h j
  ((co b hb).mono h).mem_closure_image cl
theorem bound_two_a {α : Bool → multiplicative_submultiplicative (g + r)} (k : ∀ j, fixes_low_vectors (α j)) : ∃ δ : multiplicative_submultiplicative ((g + g) + (r + r)), fixes_low_vectors δ ∧
    δ.1 = block_diag (fun j => (α j).1) ∧ (δ⁻¹).1 = block_diag (fun j => ((α j)⁻¹).1) ∧
      ∀ T : Bool → triplet_structure (g + r), (∀ j, T j ∈ extended_siegel_domain g r) → multiplicative_action_instance δ.1 (base_three_property_automorphism_valuation_transfer T) = base_three_property_automorphism_valuation_transfer (map_submodule_by_linear α T) := by
  obtain ⟨δ, a, b, c⟩ := (F.card_bound_2 g r g r).2.1 _ _ (k false) (k true)
  change δ.1 = block_diag (fun j => (α j).1) at b
  refine ⟨δ, a, b, ?_, fun T h => c _ (h _) _ (h _)⟩
  have : δ.1 * block_diag (fun j => ((α j)⁻¹).1) = 1 := by simp only [b, graded_mul, inv_mul_cancel_left_2, map_one_lie_subalgebra_constructions_and_rational_maps_3]
  rw [← mul_one (δ⁻¹).1, ← this, ← mul_assoc, mul_inv_cancel_left_2, one_mul]
theorem factorization_lift_existence {G : Type} [Group G] {ρ : Bool → G →* multiplicative_submultiplicative (g + r)} {π 𝒯} (M : triangular_structure ρ π 𝒯) {α : Bool → multiplicative_submultiplicative (g + r)}
    (k : ∀ j, fixes_low_vectors (α j)) : ∃ π', triangular_structure (fun j => conjugated_representation (α j) (ρ j)) π' (map_submodule_by_linear α '' 𝒯) := by
  choose α₀ e using fun j => F.exists_preimage_under_projection_cartan_decomposition_and_conjugation_properties (k j)
  have hP := fun j γ => (M.h_fixes_low_vectors j γ).1
  refine ⟨fun j => conjugated_representation (α₀ j) (π j), ?_, fun j γ => ⟨units_mul (units_mul (k j) (hP j γ)) (units_inv (k j)),
    implies_projection (units_mul (k j) (hP j γ)) (units_inv (k j)) (implies_projection (k j) (hP j γ) (e j) (M.h_fixes_low_vectors j γ).2) (F.inverse_commutes_with_projection (k j) (e j))⟩,
    ?_, ?_, ?_⟩
  · rintro _ ⟨T, h, rfl⟩ j; exact (F.action_preserves_cartan_and_transforms_image (M.mem T h j) (k j)).1
  · rintro γ _ ⟨T, h, rfl⟩
    refine ⟨_, M.lift_matrix_invariance γ T h, funext fun j => ?_⟩
    change multiplicative_action_instance _ (multiplicative_action_instance _ _) = multiplicative_action_instance (α j * ρ j γ * (α j)⁻¹).1 (multiplicative_action_instance _ _)
    rw [← F.action_is_composition_cartan_decomposition_and_conjugation_properties (M.mem T h j) (k j) (hP j γ),
      ← F.action_is_composition_cartan_decomposition_and_conjugation_properties (M.mem T h j) (units_mul (units_mul (k j) (hP j γ)) (units_inv (k j))) (k j), inv_mul_cancel_right]
  · convert number_theoretic_transfer.conjugated_family_preserves_structure F.choice_q_H_pi_bound M.pure α₀ using 1
    rw [Set.image_image, Set.image_image]
    exact Set.image_congr fun T h => funext fun j => F.tau_projection_commutes_with_action (M.mem T h j) (k j) (e j)
  · rintro _ ⟨T, h, rfl⟩ _ ⟨T', h', rfl⟩
    obtain ⟨n, c, γ, m⟩ := M.mon T h T' h'
    obtain ⟨δ, d1, d2, d3, D4_vec_mul_injective⟩ := F.bound_two_a k
    refine ⟨n, c, γ, fun Y hY => ?_⟩
    have := congrArg (conjugate_by_gamma_group_action_analytic_solution ℂ δ) (m _ (property_preserved_under_group_action_lie_subalgebra_constructions_and_rational_maps hY (units_inv d1)))
    change conjugate_by_gamma_group_action_analytic_solution ℂ δ (_ * matrix_map_K_to_C ℂ _ - matrix_map_K_to_C ℂ _ * _) = _ at this
    rw [conjugation_map_preserves_bracket, map_commutes_with_group_rep, group_action_inv_left_group_action_estimates, group_action_sub, ← (F.action_preserves_cartan_and_transforms_image (F.prod_additive (M.mem T h)).1 d1).2,
      ← (F.action_preserves_cartan_and_transforms_image (F.prod_additive (M.mem T' h')).1 d1).2, D4_vec_mul_injective T (M.mem T h), D4_vec_mul_injective T' (M.mem T' h')] at this
    refine this.trans ?_
    rw [conjugate_by_gamma_group_action_analytic_solution, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => (conjugation_map_smul _ _ _).trans (congrArg _ ((map_commutes_with_group_rep _ _).symm.trans (congrArg _ ?_)))
    have e1 : ∀ x : Bool → multiplicative_submultiplicative (g + r), omega_is_good (map_finset_sum_matrix (α false * x false * (α false)⁻¹).1 (α true * x true * (α true)⁻¹).1) =
        conjugate_by_gamma_group_action_analytic_solution ℚ δ (omega_is_good (map_finset_sum_matrix (x false).1 (x true).1)) := fun x => by
      change omega_is_good (block_diag fun j => (α j).1 * (x j).1 * ((α j)⁻¹).1) = omega_is_good δ.1 * omega_is_good (block_diag fun j => (x j).1) * omega_is_good (δ⁻¹).1
      rw [← number_theoretic_transfer.G.int_to_rat_mul, ← number_theoretic_transfer.G.int_to_rat_mul, d2, d3, graded_mul, graded_mul]
    rw [group_action_sub, group_action_mul_linear, group_action_mul_linear, group_action_inv_left_group_action_estimates, ← e1 fun j => ρ j (γ i), ← e1 fun j => (ρ j (γ i))⁻¹]
    simp only [conjugation_formula_group_action_estimates, _root_.conj_inv]
theorem adjoint_conjugation_equivalence {γ : multiplicative_submultiplicative (g + r)} (k : fixes_low_vectors γ) {𝔩 coset_elem : Lie (g + r)} (c : matrix_quadratic_form_bounds.compatible_data (omega_is_good γ.1) 𝔩 coset_elem) {T T' : triplet_structure (g + r)}
    (h : T ∈ extended_siegel_domain g r) (h' : T' ∈ extended_siegel_domain g r) : T' ∈ theta_series_lie_algebra.shifted_set 𝔩 T ↔ multiplicative_action_instance γ.1 T' ∈ theta_series_lie_algebra.shifted_set coset_elem (multiplicative_action_instance γ.1 T) := by
  simp only [theta_series_lie_algebra.shifted_set, Set.mem_setOf_eq, h', (F.action_preserves_cartan_and_transforms_image h' k).1, true_and, (F.action_preserves_cartan_and_transforms_image h' k).2, (F.action_preserves_cartan_and_transforms_image h k).2, ← group_action_sub]
  exact membership_equiv_under_lie_correspondence c _
theorem exists_tau_matching_JQ {γ : multiplicative_submultiplicative (g + r)} (k : fixes_low_vectors γ) {T : triplet_structure (g + r)} (h : T ∈ extended_siegel_domain g r) : ∃ T' ∈ extended_siegel_domain g r, T = multiplicative_action_instance γ.1 T' :=
  ⟨_, (F.action_preserves_cartan_and_transforms_image h (units_inv k)).1, by simpa only [inv_inv] using (F.action_inverse_compose_id h (units_inv k)).symm⟩
theorem transpose_2 {γ : multiplicative_submultiplicative (g + r)} (k : fixes_low_vectors γ) {𝔩 coset_elem : Lie (g + r)} (c : matrix_quadratic_form_bounds.compatible_data (omega_is_good γ.1) 𝔩 coset_elem) : (∀ N, spectral_gap_data 𝔩 N → spectral_gap_data coset_elem N) ∧
    ∀ T, (theta_series_lie_algebra.compatible_tau_lie 𝔩 T → theta_series_lie_algebra.compatible_tau_lie coset_elem (multiplicative_action_instance γ.1 T)) ∧ (theta_series_lie_algebra.good_sequence_properties 𝔩 T → theta_series_lie_algebra.good_sequence_properties coset_elem (multiplicative_action_instance γ.1 T)) := by
  obtain ⟨a, -, b⟩ := (F.galois_analytic_div g r _ (F.of_symm_c k)).2.2.2 _ _ c
  simp only [F.action_via_norm]
  exact ⟨a γ rfl, fun T => ⟨fun h => (b T h.1).1 h, fun h => (b T h.1).2.1 h⟩⟩
theorem preservation_of_subalgebra_relation_under_twist {α : Bool → multiplicative_submultiplicative (g + r)} (k : ∀ j, fixes_low_vectors (α j)) {𝔲 : Sub r} {X : ℝ} {T : Bool → triplet_structure (g + r)}
    (h : ∀ j, T j ∈ extended_siegel_domain g r) : lie_algebra_approximation_property 𝔲 X (T false) (T true) → lie_algebra_approximation_property 𝔲 X (map_submodule_by_linear α T false) (map_submodule_by_linear α T true) := by
  rintro ⟨𝔮, N, a, b, c, d⟩
  obtain ⟨δ, d1, -, -, D4_vec_mul_injective⟩ := F.bound_two_a k
  obtain ⟨h_lie_subalgebra, q⟩ := exists_equivariant_conjugate δ 𝔮
  refine ⟨h_lie_subalgebra, N, a, (congrArg (theta_series_lie_algebra.good_sequence_properties h_lie_subalgebra) (D4_vec_mul_injective T h)).mp (((F.transpose_2 d1 q).2 _).2 b), (F.transpose_2 d1 q).1 N c, fun T₀ h₀ T₂ h₂ ad => ?_⟩
  obtain ⟨T₀, k₀, rfl⟩ := F.exists_tau_matching_JQ (k false) h₀.1
  obtain ⟨T₂, k₂, rfl⟩ := F.exists_tau_matching_JQ (k true) h₂
  have m : ∀ j, cond j T₂ T₀ ∈ extended_siegel_domain g r := by rintro (_ | _); exacts [k₀, k₂]
  refine (F.adjoint_conjugation_equivalence (k true) (F.subalgebra_action_compatibility (h true) (k true)) (h true) k₂).1 (d T₀
    ((F.adjoint_conjugation_equivalence (k false) ((F.galois_analytic_div g r _ (F.of_symm_c (k false))).2.1 𝔲) (h false) k₀).2 h₀) T₂ k₂ ?_)
  have := ((F.transpose_2 (units_inv d1) (ad_action_inverse q)).2 _).2 ad
  rw [show combine_integrals (multiplicative_action_instance (α false).1 T₀) (multiplicative_action_instance (α true).1 T₂) = _ from (D4_vec_mul_injective _ m).symm, F.action_inverse_compose_id (F.prod_additive m).1 d1] at this
  exact this
theorem affine_set {a X : triplet_structure (g + r)} (h : a ∈ extended_siegel_domain g r) (k : theta_series_lie_algebra.good_sequence_properties (lie_subalgebra_construction ⊥ a) X) {𝔣 : Lie (g + r)} (f : to_onnf_abbrev a ∈ theta_series_lie_algebra.cons_bit 𝔣) :
    to_onnf_abbrev X ∈ theta_series_lie_algebra.cons_bit 𝔣 := by
  have := add_mem (span_le_iff (sup_le (F.point_stabilizer_le_submodule h f) (bot_le_lie_ideal 𝔣))
    (F.centralizer_inclusion h bottom_is_subalgebra ⟨k.1, sub_mem k.2.2 (F.predicate_holds_on_subalgebra h bottom_is_subalgebra).2.2⟩).2) f
  rwa [sub_add_cancel] at this
end period_domain_seminorm_axiom_bundle

def box_sum_over_finite_set (κ : multiplicative_submultiplicative (g + r)) (𝔞 : Lie (g + r)) : Lie ((g + g) + (r + r)) := lie_subalgebra_of_predicate (fun Y => block_extract_lower_right false true Y = 0 ∧
    block_extract_lower_right true false Y = 0 ∧ block_extract_lower_right true true Y ∈ 𝔞.normalizer ∧ block_extract_lower_right true true Y - conjugate_by_gamma_group_action_analytic_solution ℚ κ (block_extract_lower_right false false Y) ∈ 𝔞)
  ⟨rfl, rfl, zero_mem _, by change 0 - conjugate_by_gamma_group_action_analytic_solution ℚ κ 0 ∈ _; simp [conjugation_map_zero]⟩
  (fun a b h k => by
    simp only [block_add, conjugation_map_additive, h.1, h.2.1, k.1, k.2.1, add_zero, true_and, add_sub_add_comm]
    exact ⟨add_mem h.2.2.1 k.2.2.1, add_mem h.2.2.2 k.2.2.2⟩)
  (fun c a h => by
    simp only [block_smul, conjugation_map_smul, h.1, h.2.1, smul_zero, true_and, ← smul_sub]
    exact ⟨LieSubalgebra.smul_mem _ c h.2.2.1, 𝔞.smul_mem c h.2.2.2⟩)
  fun a b h k => by
    simp only [block_sub, block_mul, h.1, h.2.1, k.1, k.2.1, mul_zero, zero_mul, add_zero, zero_add, sub_self, true_and, conjugation_map_preserves_bracket]
    refine ⟨ad_real_span_closure h.2.2.1 k.2.2.1, ?_⟩
    convert sub_mem (sub_mem (normalizer_iff_bracket_in_subalgebra.1 h.2.2.1 _ k.2.2.2) (normalizer_iff_bracket_in_subalgebra.1 k.2.2.1 _ h.2.2.2)) (ad_real_span_closure h.2.2.2 k.2.2.2) using 1
    noncomm_ring
theorem membership_in_doubled_subalgebra_iff {κ : multiplicative_submultiplicative (g + r)} {𝔞 : Lie (g + r)} {x : Bool → matrix_over (g + r) ℂ} : block_diag x ∈ theta_series_lie_algebra.cons_bit (box_sum_over_finite_set κ 𝔞) ↔
    x true ∈ theta_series_lie_algebra.cons_bit 𝔞.normalizer ∧ x true - conjugate_by_gamma_group_action_analytic_solution ℂ κ (x false) ∈ theta_series_lie_algebra.cons_bit 𝔞 := by
  simp only [lie_complex_extension_criterion, ← forall_and, linear_map_sub_lie_subalgebra_constructions_and_rational_maps, map_commutes_with_group_action_lie_subalgebra_constructions_and_rational_maps_2]
  refine forall_congr' fun l => ?_
  rw [graded_pair_map _ (map_zero l)]
  change _ ∧ _ ∧ _ ∧ _ ↔ _
  simp [block_diag_extract]
def quotient_Galois_by_subgroup (𝔮 : Lie ((g + g) + (r + r))) (κ : multiplicative_submultiplicative (g + r)) (𝔩 : Lie (g + r)) : Prop := (∀ A ∈ 𝔩, good_data 0 A) ∧
  ∀ T : Bool → triplet_structure (g + r), (∀ j, T j ∈ extended_siegel_domain g r) → theta_series_lie_algebra.good_sequence_properties 𝔮 (base_three_property_automorphism_valuation_transfer T) →
    to_onnf_abbrev (T true) ∈ theta_series_lie_algebra.cons_bit 𝔩.normalizer ∧ to_onnf_abbrev (T true) - conjugate_by_gamma_group_action_analytic_solution ℂ κ (to_onnf_abbrev (T false)) ∈ theta_series_lie_algebra.cons_bit 𝔩
def evaluation_norm_bound (𝔮 : Lie ((g + g) + (r + r))) (κ : multiplicative_submultiplicative (g + r)) : Lie (g + r) := lie_subalgebra_of_predicate (fun A => ∀ 𝔩, quotient_Galois_by_subgroup 𝔮 κ 𝔩 → A ∈ 𝔩)
  (fun _ _ => zero_mem _) (fun _ _ h k l m => add_mem (h l m) (k l m)) (fun c _ h l m => l.smul_mem c (h l m))
  fun _ _ h k l m => ad_real_span_closure (h l m) (k l m)
def ev_z_eval_one (𝔞 : Lie (g + r)) : Lie (g + r) := lie_subalgebra_of_predicate (fun A => A ∈ 𝔞 ∧ good_data 0 A) ⟨zero_mem _, congruent_zero⟩
  (fun _ _ h k => ⟨add_mem h.1 k.1, by simpa using h.2.add k.2⟩)
  (fun c _ h => ⟨𝔞.smul_mem c h.1, by simpa using h.2.smul c⟩) fun _ _ h k => ⟨ad_real_span_closure h.1 k.1, h.2.commutator_x k.2⟩

theorem conjugation_map_apply {G : ℕ} {α β : multiplicative_submultiplicative G} {a b : Lie G} (h : matrix_quadratic_form_bounds.compatible_data (omega_is_good α.1) a b) (e : β = α) : matrix_quadratic_form_bounds.compatible_data (omega_is_good β.1) a b := e ▸ h
theorem main_membership_result_lie_subalgebra_constructions_and_rational_maps (F : period_domain_seminorm_axiom_bundle) {G : Type} [Group G] {ρ : Bool → G →* multiplicative_submultiplicative (g + r)} {π 𝒯} (D : triangular_structure ρ π 𝒯) {𝔲 : Sub r} (u : automorphic_data_structure_automorphic_equivariance_bounds 𝔲)
    {κ : multiplicative_submultiplicative (g + r)} (hκ : fixes_low_vectors κ) {b} (hb : b ∈ extended_siegel_domain g r) (cl : (fun j => cond j (multiplicative_action_instance κ.1 b) b) ∈ closure 𝒯) {s}
    (hs : s ∈ 𝒯) (matrix_conjugate : ∀ γ, matrix_quadratic_form_bounds.compatible_data (omega_is_good (ρ true γ * κ * (ρ false γ)⁻¹).1) (lie_subalgebra_construction 𝔲 (s false)) (lie_subalgebra_construction 𝔲 (s true))) {a}
    (ha : a ∈ 𝒯) : to_onnf_abbrev (a true) - conjugate_by_gamma_group_action_analytic_solution ℂ κ (to_onnf_abbrev (a false)) ∈ theta_series_lie_algebra.cons_bit (intersection_of_conjugated_subalgebras (ρ true) (lie_subalgebra_construction 𝔲 (s true))) := by
  have hβ : ∀ j : Bool, fixes_low_vectors (cond j 1 κ) := by rintro (_ | _); exacts [hκ, identity_satisfies_galois_action_height_bounds]
  obtain ⟨π', D'⟩ := F.factorization_lift_existence D hβ
  have graded_alg_hom_iterated := (F.action_preserves_cartan_and_transforms_image hb hκ).1
  have e1 : ∀ T : Bool → triplet_structure (g + r), map_submodule_by_linear (fun j => cond j 1 κ) T true = T true := fun T => number_theoretic_transfer.G.gl_rep_one F.choice_q_H_pi_bound _
  have e2 : ∀ T : Bool → triplet_structure (g + r), map_submodule_by_linear (fun j => cond j 1 κ) T false = multiplicative_action_instance κ.1 (T false) := fun T => rfl
  have h_in_closure_2 := F.closure_preserved_under_map hβ D.mem (by rintro (_ | _); exacts [hb, graded_alg_hom_iterated]) cl
  rw [show map_submodule_by_linear (fun j => cond j 1 κ) (fun j => cond j (multiplicative_action_instance κ.1 b) b) = fun _ => multiplicative_action_instance κ.1 b from
    funext fun j => by cases j; exacts [e2 _, e1 _]] at h_in_closure_2
  refine lie_complex_extension_criterion.2 fun l γ => ?_
  have c := F.galois_action_on_larger_subalgebra (𝔲 := 𝔲) (D.mem s hs true) (D.h_fixes_low_vectors true γ⁻¹).1
  have := tau_difference_formula F g r G _ π' _ 𝔲 _ D' u graded_alg_hom_iterated h_in_closure_2 _ ⟨_, D.lift_matrix_invariance γ⁻¹ s hs, rfl⟩ (fun β => by
    rw [e1]
    refine conjugation_map_apply (conj_map_sylvester (conj_map_sylvester c (conj_map_sylvester (matrix_conjugate (γ * β)) (ad_action_inverse (matrix_conjugate γ)))) (ad_action_inverse c)) ?_
    simp only [cond_true, cond_false, conjugation_formula_group_action_estimates, map_mul, map_inv]; group) _ ⟨a, ha, rfl⟩
  rw [e1, e1, e2, (F.action_preserves_cartan_and_transforms_image (D.mem a ha false) hκ).2] at this
  rw [← map_commutes_with_group_action_lie_subalgebra_constructions_and_rational_maps_2]
  refine lie_complex_extension_criterion.1 ((membership_equiv_under_lie_correspondence c _).2 ?_) l
  rw [← mul_right_mul, ← map_mul, inv_mul_cancel, map_one, mul_right_one]
  exact this

theorem group_representation_closure_property_holds (F : period_domain_seminorm_axiom_bundle) (auxiliary_complex_matrix_G_result : complex_matrix_G) : uniform_bound_proposition := fun g r M Y => by
  choose sz log_height_upper_bound_height_bounds_and_monotonicity using (auxiliary_complex_matrix_G_result g r).1
  obtain ⟨B, hB⟩ := (((bounded_lie_elements_finite ((g + g) + (r + r)) Y).prod (bounded_group_elements_finite (g + r) Y)).image
    fun p => sz (evaluation_norm_bound p.1 p.2)).bddAbove
  refine ⟨B, fun G _ ρ π 𝒯 𝔲 b κ N t D u hκ basis_def hb cl a ha s1 s2 ad s hs matrix_conjugate α hα st => ?_⟩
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
  have int_vec_to_rat : quotient_Galois_by_subgroup (lie_subalgebra_construction ⊥ (base_three_property_automorphism_valuation_transfer a)) κ (ev_z_eval_one 𝔞) := ⟨fun _ h => h.2, fun T h k =>
    ⟨lie_complex_extension_criterion.2 fun l => normalizer_iff_bracket_in_subalgebra.2 fun A hA => ⟨normalizer_iff_bracket_in_subalgebra.1 (lie_complex_extension_criterion.1 (good_dim T h k).1 l) A hA.1, ((F.complex_structure_on_cartan (h true)).weight_div_mul_left l).commutator_x hA.2⟩,
      lie_complex_extension_criterion.2 fun l => ⟨lie_complex_extension_criterion.1 (good_dim T h k).2 l, by
        simpa using ((F.complex_structure_on_cartan (h true)).sub_2 ((F.complex_structure_on_cartan (h false)).local_data_structure_p_adic_valuation_galois_2 hκ)).weight_div_mul_left l⟩⟩⟩
  have hα' := fun j => units_inv (hα j)
  refine ⟨F.preservation_of_subalgebra_relation_under_twist hα' m ⟨_, N, le_rfl, ad s hs, s1, fun T₀ h₀ T₂ h₂ k => F.centralizer_inclusion (m true) u ⟨h₂, ?_⟩⟩, ?_⟩
  · have matrix_right_inverse := (good_dim (fun j => cond j T₂ T₀) (by rintro (_ | _); exacts [h₀.1, h₂]) k).2
    have matrix_left_inverse := (membership_equiv_under_lie_correspondence ((F.galois_analytic_div g r _ (F.of_symm_c hκ)).2.1 𝔲) _).1 h₀.2
    convert add_mem (span_le_iff le (sub_mem matrix_right_inverse (good_dim s m (ad s hs)).2))
      (span_le_iff ((le_sup_right : pair_well_formed g 𝔲 ≤ combined_lie_algebra 𝔲 _).trans (F.level_bound_propagation (m true) u)) matrix_left_inverse) using 1
    simp only [group_action_sub, cond_true, cond_false]; abel
  · obtain ⟨𝔫, c⟩ := exists_equivariant_conjugate (α true)⁻¹ (evaluation_norm_bound (lie_subalgebra_construction ⊥ (base_three_property_automorphism_valuation_transfer a)) κ)
    have p0 : ∀ A ∈ evaluation_norm_bound (lie_subalgebra_construction ⊥ (base_three_property_automorphism_valuation_transfer a)) κ, good_data 0 A := fun A h => (h _ int_vec_to_rat).2
    have n1 : theta_series_lie_algebra.compatible_tau_lie (evaluation_norm_bound (lie_subalgebra_construction ⊥ (base_three_property_automorphism_valuation_transfer a)) κ) (s true) := (F.predicate_iff (m true) fun A h => iff_decomposition.2 ⟨0, p0 A h⟩).2
      (F.point_stabilizer_le_submodule (m true) (lie_complex_extension_criterion.2 fun l => normalizer_iff_bracket_in_subalgebra.2 fun A hA 𝔩 h =>
        normalizer_iff_bracket_in_subalgebra.1 (lie_complex_extension_criterion.1 (h.2 s m (ad s hs)).1 l) A (hA 𝔩 h)))
    have mk := F.action_preserves_cartan_and_transforms_image (m false) hκ
    refine ⟨𝔫, ((F.transpose_2 (hα' true) c).2 _).1 n1, fun A hA j => ?_,
      (F.transpose_2 (hα' true) c).1 B (and_le_E6 (log_height_upper_bound_height_bounds_and_monotonicity _) (hB ⟨(_, κ), ⟨s2, basis_def⟩, rfl⟩)), fun T hT => ?_,
      _, inv_mem st, _, (F.adjoint_conjugation_equivalence (hα' true) c (m true) mk.1).1 ⟨mk.1, ?_⟩, ?_⟩
    · have := (p0 _ ((mem_lie_iff_algebra_map (ad_action_inverse c) A).1 hA)).local_data_structure_p_adic_valuation_galois_2 (hα' true)
      rw [group_action_inv_left_group_action_estimates] at this
      rw [eigenvector_iff_diag_eigenvalue.2 this.2 j, zero_smul]
    · obtain ⟨T, h, rfl⟩ := F.exists_tau_matching_JQ (hα' true) hT.1
      exact (F.adjoint_conjugation_equivalence (hα' true) (F.subalgebra_action_compatibility (m true) (hα' true)) (m true) h).1 (F.centralizer_inclusion (m true) u
        ⟨h, span_le_iff (fun A hA => le (hA _ int_vec_to_rat).1) ((F.adjoint_conjugation_equivalence (hα' true) c (m true) h).2 hT).2⟩)
    · rw [mk.2, ← neg_sub]
      exact neg_mem (lie_complex_extension_criterion.2 fun l 𝔩 h => lie_complex_extension_criterion.1 (h.2 s m (ad s hs)).2 l)
    · rw [← F.action_is_composition_cartan_decomposition_and_conjugation_properties (m false) (hα' true) hκ, ← F.action_is_composition_cartan_decomposition_and_conjugation_properties (m false)
        (units_inv (units_mul (units_mul (hα' true) hκ) (hα false))) (units_mul (hα' true) hκ)]
      exact congrArg (fun x : multiplicative_submultiplicative (g + r) => multiplicative_action_instance x.1 (s false)) (by group)

end theta_series_lie_algebra.height_bounds_and_theta_series_approximation.G
