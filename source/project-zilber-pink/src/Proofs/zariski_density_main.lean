import Proofs.inductive_fiber_predicates
import Proofs.zariski_density_homogeneous

set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
namespace automorphic_transfer_framework.transfer_structure_and_integral_closure
open almost_complex_lattice_automorphic MvPolynomial Finset
theorem _root_.diophantine_height_bound.main_result_zariski_density_homogeneous {infinite_place_coefficient_data : ℕ} (lb : diophantine_height_bound.good_structure_bundle infinite_place_coefficient_data) (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (x : full_theorem_hypotheses) (wp : transfer_structure_congruence.separation_product_closure) (wz : transfer_structure_congruence.separation_property_transfer_structure_congruence) (st : matrix_quadratic_form_bounds.power_existence_for_subgroups) (delta_eq_difference : matrix_quadratic_form_bounds.good_uniformization_hypotheses.s_unit_equation_bound) (map_ofReal_formula : matrix_quadratic_form_bounds.good_uniformization_hypotheses.rational_point_modular_growth) (theta_specialization : automorphic_forms_lie_algebra.analytic_torsor_property) :
    diophantine_height_bound.def_zariski_dense_subset infinite_place_coefficient_data := fun g M ⟨m0, l⟩ r 𝔲 𝒟 ad_J_is_idempotent_cubed B κ _ θ 𝒯 b W c => by
  classical
  obtain ⟨_, _, G⟩ := lb.good g M ⟨m0, l⟩
  obtain ⟨Λ, k, n, H, t, ht, H0, w⟩ := transfer_structure_congruence.def_family_of_subgroups.existence_of_factorization_with_section a.G.f.diff_order_2 st a.G.f.jet_ext_local delta_eq_difference map_ofReal_formula theta_specialization x.congruence_lift_step x.lv B.pi_single_one_degree_bound ad_J_is_idempotent_cubed G.compatible_structure_canonical_family
  obtain ⟨k', w'⟩ := transfer_structure_congruence.homogeneous_polynomial_vanishing_and_lattice_decomposition.base_existence_key x.loc b m0 ad_J_is_idempotent_cubed
  obtain ⟨_, w⟩ := wp _ _ _ _ B.prod_card_bound _ _ _ _ _ _ _ _ _ w w'
  obtain ⟨T, s, e⟩ := wz _ _ _ _ _ _ w W ⟨c.1, Set.Subset.antisymm (fun _ ⟨γ, u, v⟩ => c.2.le ⟨γ, ((x.lv _ 3).1 γ).2 ((((x.lv _ M).1 γ).1 u).imp_right
    fun o i j => (Int.natCast_dvd_natCast.2 ad_J_is_idempotent_cubed).trans (o i j)), v⟩)
    fun z u => ⟨1, one_mem _, z, u, by simp [multiplicative_action_instance]⟩⟩
  have X : ∀ q ∈ B.X r, B.π (theta_series_lie_algebra.delta_i q.1) ∈ B.transfer_structure_transfer_structure_and_integral_closure.X := fun q u => B.pi_single_one_degree_bound.2.2.2.2.1.1 u.1.2
  refine ⟨{f ∈ _ | ∀ q ∈ B.X r, B.shifted_value q ∈ W → f q = 0}, Set.sep_subset _ _, Set.ext fun p => and_congr_right fun u =>
    ⟨fun v f o => o.2 p u v, fun v => e.ge ⟨(B.prod_card_bound.2.1 _ _).2 ⟨X p u, u.2⟩, fun f o => ?_⟩⟩⟩
  obtain ⟨d, P, hP, -, rfl⟩ := s o
  obtain ⟨γ, m, g_at_base, g1⟩ := 𝒟.gen p.1 u.1 (univ.image fun c => Finsupp.single (none, c) 1) (by
    simp [theta_series_lie_algebra.equivalent_quadratic_forms, theta_series_lie_algebra.fin_enum_to_poly_ring])
  choose j hj using fun c => g1 _ (mem_image_of_mem _ (mem_univ c))
  obtain ⟨i₀, i0⟩ := Function.ne_iff.1 (b.model.ne _ u.2)
  obtain ⟨a₀, a0⟩ := Function.ne_iff.1 (𝒟.model.ne _ u.1)
  have matrix_right_inverse : ∀ q ∈ B.X r, ∀ c, ∏ l, 𝒟.θ q.1 (j c l) = matrix_quadratic_form_bounds.rational_theta_series M (theta_series_lie_algebra.delta_i q.1) c * γ.prod fun k e => theta_series_lie_algebra.co M q.1 k ^ e := fun q u c => by
    rw [← (((a.b.hB1 g r).1 _ u.1).2.2.2 M (none, c)).2]
    exact (Finsupp.prod_finsetSum_index (fun _ => pow_zero _) fun _ => pow_add _).trans (by
      rw [← hj, Finsupp.prod_add_index' (fun _ => pow_zero _) fun _ => pow_add _]; simp)
  have matrix_left_inverse : ∀ q ∈ B.X r, (H (B.π (theta_series_lie_algebra.delta_i q.1)) ^ k') ^ d * eval (augmented_filter_structure.slice_by_index 𝒟.θ θ q) (aeval (fun I : (Fin k' → Fin n → _) × (Fin k → κ) =>
      ((∏ i, ∏ l, ∏ o, .X (j (I.1 i l) o, i₀)) * ∏ i, .X (a₀, I.2 i) : MvPolynomial _ ℂ)) P) =
      ((((γ.prod fun k e => theta_series_lie_algebra.co M q.1 k ^ e) * θ q.2 i₀ ^ m) ^ n) ^ k' * 𝒟.θ q.1 a₀ ^ k) ^ d * eval (transfer_structure_congruence.slice_by_index B.e (fun x (I : Fin k' → Fin n → _) =>
        ∏ i, H x * ∏ l : Fin n, matrix_quadratic_form_bounds.rational_theta_series M (t x) (I i l)) (fun x (I : Fin k → κ) => ∏ i, θ x (I i)) (B.shifted_value q)) P := fun q u => by
    rw [show ∀ x G, eval x (aeval G P) = eval (fun I => eval x (G I)) P from fun _ _ => eval₂Hom_bind₁ _ _ _ _, ← P_holds_for_algebra_map hP, ← P_holds_for_algebra_map hP]
    refine congrArg (eval · P) (funext fun I => ?_)
    simp [augmented_filter_structure.slice_by_index, transfer_structure_congruence.slice_by_index, augmented_filter_structure.shifted_value, transfer_structure_congruence.probability_x, prod_mul_distrib, matrix_right_inverse q u, show (t fun i => B.π (theta_series_lie_algebra.delta_i q.1) i) = theta_series_lie_algebra.delta_i q.1 from ht _ u.1.2]
    ring
  generalize hQ : (aeval _ P : MvPolynomial (Fin 𝒟.n × κ) ℂ) = Q at matrix_left_inverse
  have q0 : eval (augmented_filter_structure.slice_by_index 𝒟.θ θ p) Q = 0 := v (fun q => eval (augmented_filter_structure.slice_by_index 𝒟.θ θ q) Q) ⟨⟨_, Q, hQ ▸ hP.aeval _ fun I => (product_of_homogeneous_is_homogeneous fun _ => product_of_homogeneous_is_homogeneous fun _ =>
    product_of_homogeneous_is_homogeneous fun _ => isHomogeneous_X _ _).mul (product_of_homogeneous_is_homogeneous fun _ => isHomogeneous_X _ _), fun _ => trivial, rfl⟩, fun q u z => (mul_eq_zero.1
      ((matrix_left_inverse q u).trans (mul_eq_zero_of_right _ ((e.le z).2 _ o)))).resolve_left (pow_ne_zero _ (pow_ne_zero _ (H0 _ (X q u))))⟩
  exact (mul_eq_zero.1 ((matrix_left_inverse p u).symm.trans (mul_eq_zero_of_right _ q0))).resolve_left (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _
    (pow_ne_zero _ (mul_ne_zero (prod_ne_zero_iff.2 fun k v => pow_ne_zero _ (g_at_base k v)) (pow_ne_zero _ i0)))) (pow_ne_zero _ a0)))
end automorphic_transfer_framework.transfer_structure_and_integral_closure
end
