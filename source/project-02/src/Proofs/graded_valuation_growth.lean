import Proofs.generator_system_height_bounds
import Proofs.structural_transfer
import Proofs.homogeneous_vanishing_height
import Proofs.poly_coefficient_norms
import Proofs.fast_growing_iterate_bounds

namespace abelian_variety_computability

open CategoryTheory AlgebraicGeometry MonObj NumberField Module MvPolynomial valuation_height_bounds_3.derivation_height_main bounded_height_framework.V.algebraic_independence_bounding

namespace growth_function_bounds_and_valuation_monotonicity

theorem aeval_homogeneous_scaling_valuation_subring_evaluation_bounds {R S σ : Type} [CommSemiring R] [CommSemiring S] [Algebra R S]
    [Fintype σ] {p : MvPolynomial σ R} {e : ℕ} (hp : p.IsHomogeneous e) (u : S) (x : σ → S) :
    aeval (u • x) p = u ^ e * aeval x p := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have total_coeff_degree : ∑ i, d i = e := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, total_coeff_degree]
  ring

theorem aeval_rep_vanishes_iff {k : Type} [Field k] {r : ℕ} {κ : Type} {ρ : κ → MvPolynomial (Fin (r + 1)) k}
    {ω : gluing_data_structure_derivation_height_main ρ} {E L : Type} [Field E] [Field L] [Algebra k L] [Algebra E L] {P : ω.pointed_stalk_hom L}
    {x : Fin (r + 1) → L} (h : P.compatibility_condition_extension_data_boundedness x) {q : MvPolynomial (Fin (r + 1)) E} {e : ℕ} (hq : q.IsHomogeneous e) :
    aeval P.1.rep q = 0 ↔ aeval x q = 0 := by
  obtain ⟨u, hu, hx⟩ := gluing_data_structure_derivation_height_main.pointed_stalk_hom.compatibility_condition_extension_data_boundedness.kernel_eq_image_pi_smul h (gluing_data_structure_derivation_height_main.pointed_stalk_hom.representative_satisfies_representative_relation P)
  rw [hx, aeval_homogeneous_scaling_valuation_subring_evaluation_bounds hq, mul_eq_zero, or_iff_right (pow_ne_zero _ hu)]

theorem poly_degree_monotone_algebraic_independence_bounding {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : bounded_height_number_field_structure g P) :
    bounded_height_number_field_structure g' P :=
  (bounded_poly_closure_properties_holds σ σ g g' P P).1 h hP

theorem monotone_in_L {k : Type} [Field k] {r g g' : ℕ} {θ : k} {p : MvPolynomial (Fin (r + 1)) k} (h : g ≤ g')
    (hp : field_extension_data g θ p) : field_extension_data g' θ p := by
  obtain ⟨q, hq, rfl⟩ := hp
  exact ⟨q, poly_degree_monotone_algebraic_independence_bounding h hq, rfl⟩

theorem group_valuation_monotone {k : Type} [Field k] {r : ℕ} {κ : Type} {ρ : κ → MvPolynomial (Fin (r + 1)) k}
    {ω : gluing_data_structure_derivation_height_main ρ} {G : ω.group_structure_data} {g g' : ℕ} {θ : k} (h : g ≤ g') (hG : G.polynomial_evaluation_condition_derivation_height_main g θ) :
    G.polynomial_evaluation_condition_derivation_height_main g' θ := fun j l => by
  obtain ⟨q, hq, e⟩ := hG j l
  exact ⟨q, poly_degree_monotone_algebraic_independence_bounding h hq, e⟩

theorem growth_fn_self_le {G G' : ℕ → ℕ} (left_kernel_of_one_minus_eps : level_relation 1 G G') (g : ℕ) : g ≤ G g := (left_kernel_of_one_minus_eps.1.lower_tail_sup g).le

theorem growth_function_composition_bound {G G' : ℕ → ℕ} (left_kernel_of_one_minus_eps : level_relation 1 G G') (g : ℕ) : G (G g) ≤ G' g :=
  (level_relation.lift (i := 0) left_kernel_of_one_minus_eps).le (i := 2) le_rfl (by norm_num)

theorem growth_function_shifted_bound {G G' : ℕ → ℕ} (left_kernel_of_one_minus_eps : level_relation 1 G G') (g d : ℕ) : G (G g + d) ≤ G' (g + d) := by
  have hG := left_kernel_of_one_minus_eps.1
  have h1 : G g ≤ G^[1] (g + d) := hG.1 (Nat.le_add_right g d)
  have h2 : d ≤ G^[1] (g + d) := hG.up (i := 0) (Nat.le_add_left d g) (by norm_num)
  exact (level_relation.lift (i := 0) left_kernel_of_one_minus_eps).le (hG.iterate_bound_apply_g (hG.c_plus_8_le_C h1 h2)) (by norm_num)

theorem growth_function_scaled_bound {G G' : ℕ → ℕ} (left_kernel_of_one_minus_eps : level_relation 1 G G') (g d : ℕ) : d * G (G g + d) ≤ G' (g + d) := by
  have hG := left_kernel_of_one_minus_eps.1
  have h1 : G g ≤ G^[1] (g + d) := hG.1 (Nat.le_add_right g d)
  have h2 : d ≤ G^[1] (g + d) := hG.up (i := 0) (Nat.le_add_left d g) (by norm_num)
  have h3 : G (G g + d) ≤ G^[3] (g + d) := hG.iterate_bound_apply_g (hG.c_plus_8_le_C h1 h2)
  have h4 : d ≤ G^[3] (g + d) := hG.up (i := 0) (Nat.le_add_left d g) (by norm_num)
  exact (level_relation.lift (i := 0) left_kernel_of_one_minus_eps).le (hG.entropy_subadditive h4 h3) (by norm_num)

variable {K : setup_hypotheses_bundle} {A : proper_integral_group_scheme K} {r : ℕ} {c : A.chart_data_matrix_quadratic_forms (r + 1)}

theorem main_presentation_construction (model_bounded_2 : power_annihilation) (presentation : property_jacobian_ideal) (main_result_180 : liouville_zero_set_property)
    {G : ℕ → ℕ} (resize : main_structural_existence_property G) [NumberField K] {g : ℕ} {θ : K} (hc : c.setup_satisfies_conditions g θ) :
    ∃ (m : ℕ) (ρ : Fin m → MvPolynomial (Fin (r + 1)) K) (ω : gluing_data_structure_derivation_height_main ρ) (G₁ : ω.group_structure_data)
      (f : Additive (A.pointed_stalk_hom (algebraMap K hypothesis_bundle_discriminant_height_main)) ≃+ G₁.pointed_stalk_hom hypothesis_bundle_discriminant_height_main) (L : Type) (_ : Field L)
      (_ : Algebra K L) (o : Fin (r + 1)) (ζ : Fin (r + 1) → L), abelian_function_data ρ ∧ ω.basis_decomposition_data ∧ ω.ring_like_structure_on_relation ∧
      (∀ b, ω.Λ b = ∅) ∧ bounded_complexity_condition_derivation_height_main (G g) θ ρ ω ∧ G₁.polynomial_evaluation_condition_derivation_height_main g θ ∧ ω.good_point_condition_good_points_derivations o ζ ∧
      ∀ P x, (f (.ofMul P)).compatibility_condition_extension_data_boundedness x ↔ c.unit_ratio_condition P x := by
  obtain ⟨hadj, h_extra_60, m, n, ρ, law, hsize, hρ, term_nqxpzj, h_law, analyticity_hyp, h_ih_result_5⟩ := hc
  obtain ⟨n₀, ρ₀, omega_singleton, G₀, f₀, h_q_pow_le_rho, h_bound_68, h_last_component_38, le_max_left_2, hf₀⟩ :=
    implies_opaque_from_opaque.existence_of_polynomial_model model_bounded_2 presentation c
  have hirr := finite_place_norm_bounds_2.empty_set_implies main_result_180 h_q_pow_le_rho le_max_left_2 hf₀
  obtain ⟨L, _, _, o, ζ, h_eval_at_points, h_surj_prop, obtain_surj_property, hζ⟩ := finite_place_norm_bounds_2.surj_units_and_elements (E := hypothesis_bundle_discriminant_height_main) h_q_pow_le_rho hirr
  have hgen : omega_singleton.good_point_condition_good_points_derivations o ζ := finite_place_norm_bounds_2.evaluation_vector_satisfies_good_point h_q_pow_le_rho le_max_left_2 h_eval_at_points h_surj_prop obtain_surj_property
    fun q m hq => finite_place_norm_bounds_2.homogeneous_vanishing_equivalence h_q_pow_le_rho hirr h_eval_at_points hζ hq
  haveI : IsAlgClosure K hypothesis_bundle_discriminant_height_main := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) K⟩
  let S : number_field_setup := @number_field_setup.mk K _ _ r (Fin n₀) ρ₀ h_q_pow_le_rho omega_singleton G₀ h_bound_68 h_last_component_38 hypothesis_bundle_discriminant_height_main _ _ _
  have h_rk_apply : ∀ (p : G₀.pointed_stalk_hom hypothesis_bundle_discriminant_height_main) x, p.compatibility_condition_extension_data_boundedness x → c.unit_ratio_condition (f₀.symm p).toMul x := fun p x hp =>
    (hf₀ _ x).1 (by rw [ofMul_toMul, AddEquiv.apply_symm_apply]; exact hp)
  have h_ideal_membership : S.homogeneous_ideal_membership_property ρ := fun q e hq => by
    rw [← h_ih_result_5 q e hq]
    constructor
    · intro h P y hy
      exact (aeval_rep_vanishes_iff ((hf₀ P y).2 hy) hq).1 (h _)
    · intro h p
      exact h _ _ (h_rk_apply p _ (gluing_data_structure_derivation_height_main.pointed_stalk_hom.representative_satisfies_representative_relation p))
  have h_closed_bound : ∀ (P Q : S.G.pointed_stalk_hom S.E) x y, P.compatibility_condition_extension_data_boundedness x → Q.compatibility_condition_extension_data_boundedness y → (∃ j l, aeval (Sum.elim x y) (law j l) ≠ 0) ∧
      ∀ j l, aeval (Sum.elim x y) (law j l) ≠ 0 → (P - Q).compatibility_condition_extension_data_boundedness fun l => aeval (Sum.elim x y) (law j l) := by
    intro P Q x y hP hQ
    obtain ⟨h1, h2⟩ := analyticity_hyp _ _ x y (Set.subset_univ _) (Set.subset_univ _) (h_rk_apply P x hP) (h_rk_apply Q y hQ)
    refine ⟨h1, fun j l hjl => ?_⟩
    have h3 := (hf₀ _ _).2 (h2 j l hjl)
    rwa [ofMul_mul, ofMul_inv, map_add, map_neg, ofMul_toMul, ofMul_toMul, AddEquiv.apply_symm_apply,
      AddEquiv.apply_symm_apply, ← sub_eq_add_neg] at h3
  obtain ⟨ω₁, G₁, e, correlation_vanishing, h_range_nonempty_2, h_lambda1, h_condition_5, h_witness_48, base_change_poly, he⟩ :=
    resize S le_max_left_2 L o ζ hgen g m n θ ρ law hadj h_extra_60 hsize hρ h_ideal_membership term_nqxpzj h_law h_closed_bound
  exact ⟨m, ρ, ω₁, G₁, f₀.trans e, L, inferInstance, inferInstance, o, ζ, hρ, correlation_vanishing, h_range_nonempty_2, h_lambda1, h_condition_5, h_witness_48,
    base_change_poly, fun P x => (he _ x).trans (hf₀ P x)⟩

end growth_function_bounds_and_valuation_monotonicity

end abelian_variety_computability
