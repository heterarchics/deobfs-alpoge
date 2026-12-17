import Proofs.lie_algebra_evaluation
import Proofs.symplectic_commutator_decomposition_2
set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.good_uniformization_hypotheses.symmetric_maps_and_von_mangoldt_structure
open Matrix Complex Filter Topology Metric matrix_quadratic_form_bounds matrix_quadratic_form_bounds.good_uniformization_hypotheses
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem iSup_map_matrix {R R' : Type} [Field R] [Field R'] (f : R →+* R') (a : matrix_over g R) (v : is_product_function g r R)
    (v' : Matrix (Fin r) (fin_g_coproduct g) R) (S c d : neighborhood_structure r R) :
    (fromBlocks_2 a v v' S c d).map f = fromBlocks_2 (a.map f) (v.map f) (v'.map f) (S.map f) (c.map f) (d.map f) := by
  ext i j
  obtain ⟨i, rfl⟩ := (g_inverse_lipschitz g r).surjective i
  obtain ⟨j, rfl⟩ := (g_inverse_lipschitz g r).surjective j
  simp only [fromBlocks_2, map_apply, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
  rcases i with i | i | i <;> rcases j with j | j | j <;> simp
theorem complexification_preserves_one : theta_series_lie_algebra.toC (1 : matrix_over g ℚ) = 1 := Matrix.map_one _ Rat.cast_zero Rat.cast_one
theorem toC_preserves (v : is_product_function g r ℚ) (s : neighborhood_structure r ℚ) : theta_series_lie_algebra.toC (six_zero_instance 1 v s) = six_zero_instance 1 (v.map Rat.cast) (s.map Rat.cast) := by
  have h : (vᵀ * J (Fin g) ℚ).map (Rat.cast : ℚ → ℂ) = (v.map (Rat.cast : ℚ → ℂ))ᵀ * J (Fin g) ℂ :=
    map_additive_commutes_right_J (Rat.castHom ℂ).toAddMonoidHom vᵀ
  have o : (1 : neighborhood_structure r ℚ).map (Rat.castHom ℂ) = 1 := Matrix.map_one _ Rat.cast_zero Rat.cast_one
  refine (iSup_map_matrix (Rat.castHom ℂ) _ _ _ _ _ _).trans ?_
  rw [six_zero_instance, o, ← h, ← int_matrix_map_mul_gaussian_theta_transformations, Matrix.mul_one, Matrix.mul_one]
  congr 1
  · exact complexification_preserves_one
  · ext i j; simp
  · ext i j; simp
theorem toC_of_equals {G : ℕ} (γ : multiplicative_submultiplicative G) : theta_series_lie_algebra.toC (omega_is_good γ.1) = coord_is_special ℂ γ := by ext i j; simp [theta_series_lie_algebra.toC, omega_is_good, coord_is_special]

structure period_domain_seminorm_axiom_bundle (α α' : matrix_over (g + r) ℚ) : Prop where
  of_symm_c : stabilizes_low_vectors α
  mul : α * α' = 1
  conj : ∀ t a x (S : neighborhood_structure r ℂ), anti_commutes_with_J a → S.IsSymm → ∃ x' S', S'.IsSymm ∧
    theta_series_lie_algebra.toC α * submodule_of_sub t a x S * theta_series_lie_algebra.toC α' = submodule_of_sub t a x' S'
theorem apply_group_element_at_index (m1 : seminorm_axioms) (double_poly_map : symplectic_embedding_axioms) (v : is_product_function g r ℚ) {s : neighborhood_structure r ℚ} (hs : s.IsSymm) : period_domain_seminorm_axiom_bundle (six_zero_instance 1 v s) (six_zero_instance 1 (-v) (-s)) := by
  obtain ⟨matrix_right_inverse, matrix_left_inverse, unit_shift_lemma⟩ := (double_poly_map g r).1 ℚ
  have h : six_zero_instance 1 v s * six_zero_instance 1 (-v) (-s) = 1 := by
    rw [(unit_shift_lemma 1 (one_mem _) v s).2.1, ← equals_symmetric_maps_and_von_mangoldt_structure, Matrix.one_mul, Matrix.one_mul, map_neg, equals_symmetric_maps_and_von_mangoldt_structure, bracket_self_zero_bounded_integer_lifts_and_rational_submodules,
      add_neg_cancel, add_neg_cancel, neg_zero, smul_zero, add_zero, matrix_left_inverse]
  refine ⟨(matrix_right_inverse _).2 ⟨1, one_mem _, v, s, hs, rfl⟩, h, fun t a x S ha hS => ⟨_, _, ?_, by
    rw [toC_preserves v s, ((((double_poly_map g r).1 ℂ).2.2 1 (one_mem _) _ _).2.2 t a x S ha), ← toC_preserves, Matrix.mul_assoc, ← toC_mul_real_matrices,
      h, complexification_preserves_one, Matrix.mul_one, inv_one, Matrix.mul_one, Matrix.one_mul a]⟩⟩
  exact ((hS.add (bracket_is_symmetric m1 _ _)).sub ((bracket_is_symmetric m1 _ _).smul _)).add ((hs.map _).smul _)
theorem scaled_matrix_bound (m1 : seminorm_axioms) (double_poly_map : symplectic_embedding_axioms) (v : is_product_function g r ℚ) {s : neighborhood_structure r ℚ} (hs : s.IsSymm) :
    ∃ α', period_domain_seminorm_axiom_bundle (six_zero_instance 1 v s) α' ∧ period_domain_seminorm_axiom_bundle α' (six_zero_instance 1 v s) :=
  ⟨_, apply_group_element_at_index m1 double_poly_map v hs, by simpa only [neg_neg] using apply_group_element_at_index m1 double_poly_map (-v) hs.neg⟩
theorem period_domain_seminorm_axiom_bundle.complex_majorant_mul {α α' : matrix_over (g + r) ℚ} (h : period_domain_seminorm_axiom_bundle α α') : theta_series_lie_algebra.toC α * theta_series_lie_algebra.toC α' = 1 := by rw [← toC_mul_real_matrices, h.mul, complexification_preserves_one]
def matrix_conjugate {K : Type} [Field K] (a a' : matrix_over g K) : matrix_over g K →ₗ[K] matrix_over g K :=
  LinearMap.mulRight K a' ∘ₗ LinearMap.mulLeft K a
theorem sandwich_linear_map_apply {K : Type} [Field K] (a a' y : matrix_over g K) : matrix_conjugate a a' y = a * y * a' := rfl
theorem conj_map_sylvester {K : Type} [Field K] {a a' : matrix_over g K} (h : a' * a = 1) (y z : matrix_over g K) :
    matrix_conjugate a a' (y * z) = matrix_conjugate a a' y * matrix_conjugate a a' z := by
  simp only [sandwich_linear_map_apply, Matrix.mul_assoc, ← Matrix.mul_assoc a' a, h, Matrix.one_mul]
theorem ad_action_mul {K : Type} [Field K] {a a' : matrix_over g K} (h : a * a' = 1) (y : matrix_over g K) : matrix_conjugate a a' (matrix_conjugate a' a y) = y := by
  simp only [sandwich_linear_map_apply, Matrix.mul_assoc, ← Matrix.mul_assoc a a', h, Matrix.one_mul, Matrix.mul_one]
theorem sandwich_to_complex_commutes (a a' y : matrix_over g ℚ) : theta_series_lie_algebra.toC (matrix_conjugate a a' y) = matrix_conjugate (theta_series_lie_algebra.toC a) (theta_series_lie_algebra.toC a') (theta_series_lie_algebra.toC y) := by
  rw [sandwich_linear_map_apply, sandwich_linear_map_apply, toC_mul_real_matrices, toC_mul_real_matrices]

theorem submodule_sandwich_invariance (m1 : seminorm_axioms) {Γ : Subgroup (multiplicative_submultiplicative (g + r))} {A : matrix_over (g + r) ℚ} (h : admissible_ring_structure Γ A) (V : Submodule ℂ (matrix_over (g + r) ℂ))
    {t : ℂ} {a : matrix_over g ℂ} {v : is_product_function g r ℂ} {S : neighborhood_structure r ℂ} (ha : anti_commutes_with_J a) (hS : S.IsSymm)
    (hV : ∀ γ ∈ Γ, conjugate_by_gamma_group_action_analytic_solution ℂ γ (submodule_of_sub t a v S) - submodule_of_sub t a v S ∈ V) : theta_series_lie_algebra.toC A * submodule_of_sub t a v S - submodule_of_sub t a v S * theta_series_lie_algebra.toC A ∈ V := by
  obtain ⟨n, c, γ, hγ, h⟩ := h
  have h1 := submodule_membership_via_rat_maps (LinearMap.eqLocus (LinearMap.mulLeft ℂ (theta_series_lie_algebra.toC A) - LinearMap.mulRight ℂ (theta_series_lie_algebra.toC A))
    (∑ i, (c i : ℂ) • (matrix_conjugate (coord_is_special ℂ (γ i)) (coord_is_special ℂ (γ i)⁻¹) - LinearMap.id))) (submodule_of_sub t a v S) fun l => by
      have h2 := ((m1 g r).2.1 ℚ _ (l t)).2 ⟨_, _, _, antisymmetric_map l.toAddMonoidHom ha, hS.map _,
        map_ring_hom_special_eigenspace_transform_2 l.toAddMonoidHom t a v S⟩
      have h3 := congrArg (Algebra.linearMap ℚ ℂ).mapMatrix (h _ ⟨h2.1, _, h2.2⟩)
      have e : ∀ x : matrix_over (g + r) ℚ, (Algebra.linearMap ℚ ℂ).mapMatrix x = theta_series_lie_algebra.toC x := fun _ => rfl
      rw [map_sum] at h3
      simp only [map_smul] at h3
      simp only [e, toC_sub_real_matrices, toC_mul_real_matrices, toC_of_equals, ← Rat.cast_smul_eq_qsmul ℂ] at h3
      rw [LinearMap.mem_eqLocus, LinearMap.sum_apply]
      exact h3
  rw [LinearMap.mem_eqLocus, LinearMap.sum_apply] at h1
  exact (congrArg (· ∈ V) h1).mpr (V.sum_mem fun i _ => V.smul_mem _ (hV _ (hγ i)))

theorem main_theorem_27 : symplectic_action_hypothesis_chain := by
  intro m1 double_poly_map galois_division_valuation galois_analytic_div main_conclusion_chain_holds g r B Γ 𝔩 𝔫 H M hH h_intro_95 hUp T hT A hA
  obtain ⟨v₀, s₀, B₁, L, hs, three_way_shifted_sum, hC⟩ := M.shape
  obtain ⟨α', F, F'⟩ := scaled_matrix_bound m1 double_poly_map v₀ hs
  generalize six_zero_instance 1 v₀ s₀ = α at *
  have spectrum_map_comp_3 : ∀ X, X ∈ mk false 𝔫 B₁ L ↔ matrix_conjugate α α' X ∈ 𝔩 := fun X => by
    rw [hC X, Matrix.inv_eq_right_inv F.mul]; rfl
  have implication_chain_4 : compatible_data α' 𝔩 (mk false 𝔫 B₁ L) := fun X => by
    rw [spectrum_map_comp_3, Matrix.inv_eq_right_inv F'.mul, ← sandwich_linear_map_apply, ad_action_mul F.mul]
  have hm : T ∈ extended_siegel_domain g r := (M.top_divides_y0 T hT).1.1
  obtain ⟨d1, -, -, k⟩ := galois_division_valuation g r T hm
  obtain ⟨matrix_right_inverse, matrix_left_inverse, -⟩ := k α' F'.of_symm_c
  obtain ⟨x, hx, e⟩ := main_conclusion_chain_holds g r 𝔫 B₁ L (mobius_transform_matrix_quadratic_form_bounds α' T) (H.comap (matrix_conjugate (theta_series_lie_algebra.toC α) (theta_series_lie_algebra.toC α'))) three_way_shifted_sum
    ((((galois_analytic_div g r α' F'.of_symm_c).2.2.2 _ _ implication_chain_4).2.2 T hm).1 (M.top_divides_y0 T hT).1) M.lift_uniqueness_mod_p
    (fun a ha b hb => by
      rw [Submodule.mem_comap, map_sub, conj_map_sylvester F'.complex_majorant_mul, conj_map_sylvester F'.complex_majorant_mul]
      exact hH _ ha _ hb)
    (fun y hy => by
      obtain ⟨a, v, S, h1, h2, h3, h4⟩ := hUp _ hy
      obtain ⟨v', S', h5, reduction_coordinate_height_dichotomy⟩ := F'.conj 0 a v S h1 h2
      exact ⟨a, v', S', h1, h5, by rw [← reduction_coordinate_height_dichotomy, ← h3, ← sandwich_linear_map_apply, ad_action_mul F'.complex_majorant_mul], h4⟩)
    (fun X hX V t a v S ha hS h1 h2 => by
      obtain ⟨v', S', h5, reduction_coordinate_height_dichotomy⟩ := F.conj t a v S ha hS
      have h7 : ∀ x ∈ H, matrix_conjugate (theta_series_lie_algebra.toC α') (theta_series_lie_algebra.toC α) x ∈ H.comap (matrix_conjugate (theta_series_lie_algebra.toC α) (theta_series_lie_algebra.toC α')) := fun x hx => by
        rwa [Submodule.mem_comap, ad_action_mul F.complex_majorant_mul]
      have z_sub_x_ne_zero := submodule_sandwich_invariance m1 (M.span _ ((spectrum_map_comp_3 X).1 hX)) (V.comap (matrix_conjugate (theta_series_lie_algebra.toC α') (theta_series_lie_algebra.toC α))) (t := t) (v := v') ha h5
        fun γ hγ => h_intro_95 γ hγ _ _ (fun x hx z hz => by
          rw [Submodule.mem_comap, map_sub, conj_map_sylvester F.complex_majorant_mul, conj_map_sylvester F.complex_majorant_mul]
          exact h1 _ (h7 x hx) _ hz) fun x hx => by
          rw [Submodule.mem_comap, map_sub, conj_map_sylvester F.complex_majorant_mul, conj_map_sylvester F.complex_majorant_mul, ← reduction_coordinate_height_dichotomy, ← sandwich_linear_map_apply, ad_action_mul F'.complex_majorant_mul]
          exact h2 _ (h7 x hx)
      rwa [Submodule.mem_comap, map_sub, conj_map_sylvester F.complex_majorant_mul, conj_map_sylvester F.complex_majorant_mul, ← reduction_coordinate_height_dichotomy, ← sandwich_linear_map_apply, sandwich_to_complex_commutes, ad_action_mul F'.complex_majorant_mul,
        ad_action_mul F'.complex_majorant_mul] at z_sub_x_ne_zero)
    (matrix_conjugate α' α A) ((spectrum_map_comp_3 _).2 (by rwa [ad_action_mul F.mul]))
  refine ⟨_, hx, ?_⟩
  rw [← sub_eq_zero, ← aeval_sub_2, eigenvalue_iff_charpoly_root (galois_division_valuation g r _ matrix_right_inverse).1, matrix_left_inverse, Matrix.inv_eq_right_inv F'.complex_majorant_mul, ← sandwich_linear_map_apply (theta_series_lie_algebra.toC α'),
    sandwich_to_complex_commutes] at e
  have h1 := congrArg (matrix_conjugate (theta_series_lie_algebra.toC α) (theta_series_lie_algebra.toC α')) e
  have o : matrix_conjugate (theta_series_lie_algebra.toC α) (theta_series_lie_algebra.toC α') 1 = 1 := by rw [sandwich_linear_map_apply, Matrix.mul_one, F.complex_majorant_mul]
  rw [conj_map_sylvester F'.complex_majorant_mul, conj_map_sylvester F'.complex_majorant_mul, map_sub, map_sub, map_add, map_smul, o, ad_action_mul F.complex_majorant_mul, ad_action_mul F.complex_majorant_mul,
    map_zero] at h1
  rwa [← sub_eq_zero, ← aeval_sub_2, eigenvalue_iff_charpoly_root d1]

theorem decomposition_of_quadratic_form_identity (m1 : seminorm_axioms) (galois_division_valuation : complex_conjugation_axioms) {T : triplet_structure (g + r)} (hT : T ∈ extended_siegel_domain g r) :
    ∃ v S, S.IsSymm ∧ to_onnf_abbrev T = submodule_of_sub I (real_cast_bound_at_level (cast_to_complex (delta_i T))) v S := by
  refine ⟨_, _, IsSymm.sub (IsSymm.smul ?_ _) (((bracket_is_symmetric m1 _ _).map _).smul _), (galois_division_valuation g r T hT).2.2.1⟩
  refine (hT.1.submatrix _).add (IsSymm.smul ?_ _)
  rw [IsSymm, transpose_add, transpose_mul, transpose_mul, transpose_transpose, transpose_transpose, add_comm]

theorem opaque_theorem_chain_three : main_theorem_chain_three := by
  intro choice_q_H_pi_bound _ _ m1 double_poly_map galois_division_valuation _ _ g r B Γ 𝔩 𝔫 M T hT coset_elem hB
  obtain ⟨v₀, s₀, B₁, L, hs, three_way_shifted_sum, hC⟩ := M.shape
  obtain ⟨α', F, F'⟩ := scaled_matrix_bound m1 double_poly_map v₀ hs
  generalize six_zero_instance 1 v₀ s₀ = α at *
  have spectrum_map_comp_3 : ∀ X, X ∈ mk false 𝔫 B₁ L ↔ matrix_conjugate α α' X ∈ 𝔩 := fun X => by
    rw [hC X, Matrix.inv_eq_right_inv F.mul]; rfl
  have hm : ∀ T ∈ B, T ∈ extended_siegel_domain g r := fun T hT => (M.top_divides_y0 T hT).1.1
  have hG : ∀ T ∈ B, ∃ v S, matrix_conjugate (theta_series_lie_algebra.toC α) (theta_series_lie_algebra.toC α') (submodule_of_sub I (real_cast_bound_at_level (cast_to_complex (delta_i T))) v S) = to_onnf_abbrev T := fun T hT => by
    obtain ⟨v, S, h1, h2⟩ := decomposition_of_quadratic_form_identity m1 galois_division_valuation (hm T hT)
    obtain ⟨v', S', -, h3⟩ := F'.conj I _ v S (symmetric_element_satisfies_property (τ := delta_i T) (hm T hT).2.1) h1
    exact ⟨v', S', by rw [← h3, ← sandwich_linear_map_apply, ad_action_mul F.complex_majorant_mul, h2]⟩
  have down : ∀ (𝔨 : Lie (g + r)) a v S, matrix_conjugate (theta_series_lie_algebra.toC α) (theta_series_lie_algebra.toC α') (submodule_of_sub 0 a v S) ∈ theta_series_lie_algebra.cons_bit 𝔨 → ∀ l : ℂ →ₗ[ℚ] ℚ,
      matrix_conjugate α α' (submodule_of_sub 0 (a.map l) (v.map l) (S.map l)) ∈ 𝔨 := fun 𝔨 a v S h l => by
    have h1 := map_le_map_mulVecLin h l
    have h2 : (submodule_of_sub 0 a v S).map l = submodule_of_sub (l 0) (a.map l) (v.map l) (S.map l) := map_ring_hom_special_eigenspace_transform_2 l.toAddMonoidHom 0 a v S
    rwa [sandwich_linear_map_apply, theta_series_lie_algebra.toC, theta_series_lie_algebra.toC, map_l_commutes_with_rat_matrix_mul_right, map_l_commutes_with_rat_matrix_mul, h2, map_zero] at h1
  have commutator_in_r : ∀ A ∈ 𝔩, theta_series_lie_algebra.toC A * to_onnf_abbrev T - to_onnf_abbrev T * theta_series_lie_algebra.toC A ∈ theta_series_lie_algebra.cons_bit coset_elem := fun A hA => by
    obtain ⟨v, S, h1, h2⟩ := decomposition_of_quadratic_form_identity m1 galois_division_valuation (hm T hT)
    rw [h2]
    refine submodule_sandwich_invariance m1 (M.span A hA) _ (symmetric_element_satisfies_property (τ := delta_i T) (hm T hT).2.1) h1 fun γ hγ => ?_
    have h3 := (hB ((M.u_range_countable γ hγ).2.1 T hT)).2
    rwa [(choice_q_H_pi_bound _).1, ((galois_division_valuation g r T (hm T hT)).2.2.2 _ ((double_poly_map g r).2.2.1 γ (M.u_range_countable γ hγ).1).1).2.1, toC_of_equals, norm_inv_eq_inv_norm,
      h2] at h3
  obtain ⟨l, hl⟩ := exists_rat_linear_map_to_rat
  obtain ⟨v₁, S₁, wronskian_valuation_bounds⟩ := hG T hT
  have left_kernel_of_one_minus_eps : anti_commutes_with_J (real_cast_bound_at_level (cast_to_complex (delta_i T))) := symmetric_element_satisfies_property (τ := delta_i T) (hm T hT).2.1
  have key : ∀ v ∈ B₁, ∀ S ∈ L, ∃ S', (v = 0 → S' = (2 : ℚ) • S) ∧ S' ∈ L ∧ matrix_conjugate α α' (submodule_of_sub 0 0 v S') ∈ coset_elem := by
    intro v boolean_component_weight S hS
    have hA := (spectrum_map_comp_3 _).1 ((mk_element_membership_iff m1 three_way_shifted_sum _).2 ⟨0, 𝔫.zero_mem, v, boolean_component_weight, S, hS, rfl⟩)
    have h1 := commutator_in_r _ hA
    have h2 := (theta_series_lie_algebra.cons_bit 𝔩).neg_mem ((M.top_divides_y0 T hT).1.2.2 _ hA)
    rw [neg_sub] at h2
    rw [← wronskian_valuation_bounds, sandwich_to_complex_commutes, ← conj_map_sylvester F'.complex_majorant_mul, ← conj_map_sylvester F'.complex_majorant_mul, ← map_sub, toC_preserves_construction, toC_zero_is_zero, bracket_formula m1 zero_is_central left_kernel_of_one_minus_eps,
      Matrix.zero_mul, Matrix.zero_mul, Matrix.mul_zero, sub_self] at h1 h2
    have h3 := down _ _ _ _ h1 (l ∘ₗ imLm.restrictScalars ℚ)
    have h4 := down _ _ _ _ h2 (l ∘ₗ imLm.restrictScalars ℚ)
    have e : (0 - real_cast_bound_at_level (cast_to_complex (delta_i T)) * v.map (Rat.cast : ℚ → ℂ) + I • v.map (Rat.cast : ℚ → ℂ) - (0 : ℂ) • v₁).map
        (l ∘ₗ imLm.restrictScalars ℚ) = v := by
      rw [← map_rat_cast_idempotent, ← complexify_preserves_matrix_mul]
      ext i j
      simp [real_cast_bound_at_level, hl]
    rw [e, Matrix.map_zero _ (map_zero _)] at h3 h4
    obtain ⟨_, -, _, -, S', hS', h5⟩ := (mk_element_membership_iff m1 three_way_shifted_sum _).1 ((spectrum_map_comp_3 _).2 h4)
    refine ⟨_, fun h0 => ?_, (tuple_eq_iff m1 h5).2.2 ▸ hS', h3⟩
    rw [h0, zero_matrix_maps_to_zero, bracket_left_zero]
    ext i j
    simpa using hl (2 * S i j)
  have hL : ∀ S ∈ L, matrix_conjugate α α' (submodule_of_sub 0 0 0 S) ∈ coset_elem := fun S hS => by
    obtain ⟨S', h1, -, h2⟩ := key 0 B₁.zero_mem _ (L.smul_mem (2 : ℚ)⁻¹ hS)
    rwa [h1 rfl, smul_inv_smul₀ two_ne_zero] at h2
  have hV : ∀ v ∈ B₁, ∀ S ∈ L, matrix_conjugate α α' (submodule_of_sub 0 0 v S) ∈ coset_elem := fun v boolean_component_weight S hS => by
    obtain ⟨S', -, h1, h2⟩ := key v boolean_component_weight S hS
    have h3 := coset_elem.add_mem h2 (hL _ (L.sub_mem hS h1))
    rwa [← map_add, tuple_add m1, add_zero, add_zero, add_zero, add_sub_cancel] at h3
  let 𝔪 : Lie g :=
    { antisymmetric_submodule_symmetric_maps_and_von_mangoldt_structure g ℚ ⊓ coset_elem.toSubmodule.comap (matrix_conjugate α α' ∘ₗ tuple_to_linear_map m1 ℚ ∘ₗ LinearMap.inr ℚ _ _ ∘ₗ LinearMap.inl ℚ _ _) with
      lie_mem' := fun {x y} hx hy => by
        have h1 : matrix_conjugate α α' (submodule_of_sub 0 x 0 0) * matrix_conjugate α α' (submodule_of_sub 0 y 0 0) - matrix_conjugate α α' (submodule_of_sub 0 y 0 0) * matrix_conjugate α α' (submodule_of_sub 0 x 0 0) ∈ coset_elem :=
          coset_elem.lie_mem hx.2 hy.2
        have h2 : xᵀ * J (Fin g) ℚ + J (Fin g) ℚ * x = 0 := hx.1
        have h3 : yᵀ * J (Fin g) ℚ + J (Fin g) ℚ * y = 0 := hy.1
        rw [← conj_map_sylvester F'.mul, ← conj_map_sylvester F'.mul, ← map_sub, center_construction_commutator_zero_cocycle m1 hx.1 hy.1, Matrix.mul_zero, Matrix.mul_zero,
          sub_self, bracket_right_zero] at h1
        refine ⟨?_, h1⟩
        change (x * y - y * x)ᵀ * J (Fin g) ℚ + J (Fin g) ℚ * (x * y - y * x) = 0
        rw [transpose_sub, transpose_mul, transpose_mul]
        linear_combination (norm := noncomm_ring) yᵀ * h2 - xᵀ * h3 + h2 * y - h3 * x }
  have hn : 𝔫 ≤ 𝔪 := M.least 𝔪 fun T₁ h₁ T₂ h₂ => submodule_membership_via_rat_maps _ _ fun l' => by
    refine cast_mem_extend_scalars_iff (U := 𝔪.toSubmodule) ?_
    obtain ⟨w₁, R₁, e₁⟩ := hG T₁ h₁
    obtain ⟨w₂, R₂, e₂⟩ := hG T₂ h₂
    have h1 := (theta_series_lie_algebra.cons_bit coset_elem).sub_mem (hB h₂).2 (hB h₁).2
    have h2 := ((M.top_divides_y0 T₁ h₁).2.1 h₂).2
    rw [sub_sub_sub_cancel_right] at h1
    rw [← e₁, ← e₂, ← map_sub, tuple_sub m1, sub_self, ← map_sub_distributive] at h1 h2
    have h3 := down _ _ _ _ h1 (l' ∘ₗ reLm.restrictScalars ℚ)
    obtain ⟨a, ha, v, boolean_component_weight, S, hS, h5⟩ := (mk_element_membership_iff m1 three_way_shifted_sum _).1 ((spectrum_map_comp_3 _).2 (down _ _ _ _ h2 (l' ∘ₗ reLm.restrictScalars ℚ)))
    have reduction_coordinate_height_dichotomy : (cast_to_complex (delta_i T₂) - cast_to_complex (delta_i T₁)).map l' = a := (tuple_eq_iff m1 h5).1
    rw [h5] at h3
    have h7 := coset_elem.sub_mem h3 (hV v boolean_component_weight S hS)
    rw [← map_sub, tuple_sub m1, sub_self, sub_self, sub_self, sub_zero] at h7
    rw [reduction_coordinate_height_dichotomy]
    exact ⟨three_way_shifted_sum.1 a ha, h7⟩
  intro A hA
  obtain ⟨a, ha, v, boolean_component_weight, S, hS, e⟩ := (mk_element_membership_iff m1 three_way_shifted_sum _).1 ((spectrum_map_comp_3 (matrix_conjugate α' α A)).2 (by rwa [ad_action_mul F.mul]))
  have h1 : matrix_conjugate α α' (submodule_of_sub 0 a 0 0) ∈ coset_elem := (hn ha).2
  have h2 := coset_elem.add_mem h1 (hV v boolean_component_weight S hS)
  rwa [← map_add, tuple_add m1, add_zero, add_zero, zero_add, zero_add, ← e, ad_action_mul F.mul] at h2

theorem commuting_ad_eigenvalue_action : hypothesis_chain_c_to_parametric_algebraicity := by
  intro choice_q_H_pi_bound galois_gl_finite_fiber_3 action_preserves_subspace_and_rank c2 double_poly_map ad_J_is_idempotent_cubed g r B Γ 𝔩 𝔫 M ⟨T, hT⟩ γ hγ h4
  obtain ⟨p1, p2, two_pow_le_ack_three⟩ := M.u_range_countable γ hγ
  obtain ⟨q_bracket_bound, γ₀, -, -, pm_identity, -⟩ := (double_poly_map g r).2.2.1 γ p1
  obtain ⟨⟨hm, -⟩, -, ht, hw⟩ := M.top_divides_y0 T hT
  obtain ⟨matrix_right_inverse, -, matrix_left_inverse⟩ := (double_poly_map g r).1 ℚ
  obtain ⟨γ', h1, b, c, h2, h3⟩ := (matrix_right_inverse _).1 q_bracket_bound
  have h5 : γ' = omega_is_good γ₀.1 := by rw [← (matrix_left_inverse γ' h1 b c).1, ← h3, pm_identity]; rfl
  subst h5
  have reduction_coordinate_height_dichotomy : delta_i (multiplicative_action_instance γ.1 T) = mobius_transform_matrix_quadratic_form_bounds (omega_is_good γ₀.1) (delta_i T) := by
    obtain ⟨a1, a2, -⟩ := (ad_J_is_idempotent_cubed g r).1 T hm
    conv_lhs => rw [(choice_q_H_pi_bound _).1, h3, ← a1, ((ad_J_is_idempotent_cubed g r).2.1 _ ht.1.1 _ _ a2).2.2.2.2 _ h1 b c h2]
    ext i j
    simp [delta_i, scaled_y0]
  rw [← pm_identity] at two_pow_le_ack_three h4
  have h7 : multiplicative_action_instance γ₀.1 '' matrix_quadratic_form_bounds.shifted_set 𝔫 (delta_i T) = matrix_quadratic_form_bounds.shifted_set 𝔫 (delta_i T) := by
    rw [funext ((choice_q_H_pi_bound g).1 γ₀.1), (((action_preserves_subspace_and_rank g _ h1).2.2 _ _ two_pow_le_ack_three).2.2 _ ht.1.1).2.2.2.1, ← reduction_coordinate_height_dichotomy]
    exact ((galois_gl_finite_fiber_3 g 𝔫 _ ht.1).2.1 _ (hw _ (p2 T hT))).2.1
  have z_sub_x_ne_zero : submatrix_top_left_sum_type (coord_is_special ℂ γ) = coord_is_special ℂ γ₀ := by rw [coord_is_special, coord_is_special, pm_identity]; rfl
  rw [z_sub_x_ne_zero]
  refine ⟨fun z hz => by rw [← toC_of_equals, ← toC_mul_real_matrices, ← toC_mul_real_matrices, (c2 g 𝔫 _ γ₀ ht h7).2 h4 z hz], fun a ha => ?_⟩
  rw [norm_inv_eq_inv_norm]
  refine span_le_iff ((theta_series_lie_algebra.cons_bit 𝔫).comap (matrix_conjugate (coord_is_special ℂ γ₀) (coord_is_special ℂ γ₀⁻¹))) (fun A hA => ?_) ha
  have h_sub_ne_zero := (two_pow_le_ack_three A).1 hA
  rw [show (omega_is_good γ₀.1)⁻¹ = omega_is_good γ₀⁻¹.1 from norm_inv_eq_inv_norm ℚ γ₀] at h_sub_ne_zero
  rw [Submodule.mem_comap, ← toC_of_equals, ← toC_of_equals, ← sandwich_to_complex_commutes]
  exact toC_mem_complex_span h_sub_ne_zero

end theta_series_lie_algebra.good_uniformization_hypotheses.symmetric_maps_and_von_mangoldt_structure
