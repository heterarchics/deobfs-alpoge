import Proofs.finite_unit_generator
import Proofs.bounded_field_degree_2
import Proofs.lifting_approximation_properties
import Proofs.uniform_property_levels
import Proofs.unit_group_approximation
import Proofs.algebra_condition_levels
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [fast_growing_bounds_algebraic.bounded_field_degree_framework.sc_extended_class]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.pade_approximation_main.is_symplectic_form
open Matrix filtration_structure_module_map_teichmuller_2 filtration_structure_module_map_teichmuller_2.K filtration_structure_module_map_teichmuller_2.A filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition data_bundle_almost_complex_lattice_automorphic MvPolynomial
open Lie (is_good_transform)
open Ideal (mem_span_singleton)
def bounded_finite_set_condition_etale_adic_lifting : Prop := tower_positive_condition (term_lkhxgh := (fast_growing_bounds_algebraic.Y.tower_10_pow_100 28)) (Sₜ := fast_growing_bounds_algebraic.Y.bound_predicate.top) fun {_ _ p _} e _ => ∀ N, ∃ s : Finset (arithmetic_galois_representation_data e), ↑s ⊆ lattice_relation_data p e.H e.μ e.sigma_on_W N ∧ uniform_lift_property e (4 * N + 1) fun {L _ U _} I =>
  ∀ a' ∈ e.𝒜 L, ∀ κ (z : U.S →+* e.W) x' Γ, lifting_condition_etale_adic_lifting N a' κ (z.comp I.x) x' Γ → ∃ n ∈ s, ∃ g, IsUnit g ∧ Γ = g * n * I.e.map z
theorem establishes_bounded_finite_set_condition (w : loc_global_hypotheses) (lifting_with_ring_hom : unit_group_invertibility_property) (matrix_map_K_to_C : lift_consistency_property) (fb : teichmuller_lift_step2) (cn : existence_and_uniqueness_of_lifts) (shifted_finsupp_construction : finite_generation_property_pade_approximation_main) (lt : pair_factorization_property_pade_approximation_main_3) (scaling_factor_existence : step7_existence_of_E0) : bounded_finite_set_condition_etale_adic_lifting := almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.tower_positive_condition.up ( inductive_step_combine_two (strengthen_to_pade_approximation_main_2 lifting_with_ring_hom) <| inductive_step_combine_two matrix_map_K_to_C <|
    inductive_step_combine_two (strengthen_to_pade_approximation_main_2 (strengthen_to_pade_approximation_main_3 fb)) <| inductive_step_combine_two (strengthen_to_pade_approximation_main_2 (strengthen_to_pade_approximation_main_3 cn)) <| inductive_step_combine_two (strengthen_to_pade_approximation_main_2 shifted_finsupp_construction) <| inductive_step_combine_two (strengthen_to_pade_approximation_main_2 lt) <| inductive_step_combine_two scaling_factor_existence <|
    base_case_30_times_one fun D C p _ e _ h3 _ ⟨E₀, scaling_factor_existence⟩ _ lt _ shifted_finsupp_construction _ cn _ fb _ matrix_map_K_to_C _ lifting_with_ring_hom N => by
  obtain ⟨s, theorem_proves_level_27_condition, s2⟩ := (shifted_finsupp_construction N).2
  refine ⟨s, theorem_proves_level_27_condition, fun M c a m U φ I l _ a' m' κ z x' Γ ⟨α, y, o, t⟩ => ?_⟩
  obtain ⟨-, nat_poly_bound_growth_bound_predicates, -, card_le_g, -⟩ := w.2 p e.toLoc
  have ok := ((matrix_map_K_to_C _ a m).2 _ l).1
  obtain ⟨⟨u, -⟩, -, -, G, relation_implies_approximation_property, g2⟩ := I.fr
  obtain ⟨v, v1, v2, v3⟩ := I.ok.2.2
  obtain ⟨-, x₀, x₁, ε, ε', ν, r, hr, e1, -, hν, g_inverse_lipschitz, ⟨a1, a2, a3⟩, bound_iterated, -⟩ := double_coset_image scaling_factor_existence c m m' o t
  obtain rfl : z.comp I.x = x₀ := RingHom.ext fun f => inclusion_map_injective_pade_approximation_main _ (DFunLike.congr_fun e1 f)
  obtain rfl : Γ = ε'⁻¹ * (r * diagonal_twist p e.H e.μ N ν e.W * ε) := Matrix.map_injective (inclusion_map_injective_pade_approximation_main e.toLoc) g_inverse_lipschitz
  obtain ⟨⟨Z, q, -⟩, -⟩ := fb _ _ _ ok e.W e.sigma_on_W (z.comp I.x) nat_poly_bound_growth_bound_predicates card_le_g
  have k := (((cn _ _ _ ok e.W rfl e.sigma_on_W U (option_degree_weight w _) card_le_g).2 _ I).2 _ _ z Z nat_poly_bound_growth_bound_predicates card_le_g q).1 (relation_transfer_via_unit a1.1 a2 (diagonal_satisfies_relation _) (a3 _ ⟨_, l, q⟩))
  have ae := map_weight_support_and_adic_conditions_3 (property_z_monotone_in_R u) z
  have ar := property_z_monotone_in_R (lifting_with_ring_hom.1 r (Submonoid.mem_sup_left hr.1))
  have wn : index_type_third_coproduct p e.H e.μ ⊤ (weight_condition_commute_frobenius p e.H e.μ e.W) := ⟨1, one_weight_support_and_adic_conditions, (mul_one _).symm⟩
  have hσ := hr.2
  obtain ⟨r, rfl⟩ := torsion_element_is_diagonal hr.1
  have cm : commutes_with_all_tovs e.sigma_on_W (weight_condition_commute_frobenius p e.H e.μ e.W * ex e.H 0 * v.map z) (weight_condition_commute_frobenius p e.H e.μ e.W)
      (diagonal r * (diagonal fun i => (p : e.W) ^ (N - e.H.wt i ⬝ᵥ ν).toNat) * (ε * (I.e.map z)⁻¹)) := by
    have := isometry_composition (isometry_inverse ae.1.1 (relation_map_ring_homomorphism g2 k)) (a3 _ ⟨_, l, hasse_deriv_transport_ring_hom relation_implies_approximation_property k⟩)
    rw [v3, Matrix.map_mul, map_weight_support_and_adic_conditions_4] at this
    rw [hypothesis_structure_nonzero_weights.complex_exponential_at_zero_equals_one, mul_one]
    refine isometry_composition this ?_
    rw [commutes_with_all_tovs, Matrix.map_mul, hσ, diagonal_map (map_zero _), diagonal_mul_diagonal, diagonal_mul_diagonal]
    simp only [map_pow, map_natCast]
    exact commute_diagonal _ _
  obtain ⟨x, x1, g, c0_prime_bound, n0_times_c0_cubed_bound⟩ : ∃ x ∈ lattice_relation_data p e.H e.μ e.sigma_on_W N, ∃ g, is_good_transform e.H.L g ∧ exponent_q_P e.sigma_on_W (weight_condition_commute_frobenius p e.H e.μ e.W * ex e.H 0 * v.map z)
      (diagonal r * (diagonal fun i => (p : e.W) ^ (N - e.H.wt i ⬝ᵥ ν).toNat) * (ε * (I.e.map z)⁻¹)) N = g * x := lt e.W (.id _) e.sigma_on_W N 0 (v.map z) _ _ ⟨nat_poly_bound_growth_bound_predicates, (option_degree_weight w _).2.2.1, card_le_g, rfl, identity_is_lift⟩ (fun _ h => absurd rfl h) (map_weight_support_and_adic_conditions_3 v1 z)
    (fun i j => mem_span_singleton.2 (by
      rw [← Matrix.map_one z (map_zero z) (map_one z), ← Matrix.map_sub _ (map_sub z)]; exact computable_pred_nat_dvd z (mem_span_singleton.1 (v2 i j))))
    (unit_under_regular_and_weight_conditions (dot_product_bounded_by_one e.toapprox_condition_A) nat_poly_bound_growth_bound_predicates.1 wn (diagonal_satisfies_relation _)) ⟨⟨⟨_, property_z_monotone_in_R (map_weight_support_and_adic_conditions_3 v1 z).1, by rw [hypothesis_structure_nonzero_weights.complex_exponential_at_zero_equals_one, mul_one]⟩, wn⟩,
      conjugation_weight_support_and_adic_conditions ar (update_differentiable hν) (bounded_mul_F (property_z_monotone_in_R a1) (action_inverse_id ae)), cm⟩
  have it : ∀ N, iterate_map_multiply e.sigma_on_W (weight_condition_commute_frobenius p e.H e.μ e.W) N = weight_condition_commute_frobenius p e.H e.μ e.W ^ N := fun N => by
    induction N with
    | zero => rfl
    | succ N ih => rw [phi_galois_succ_decomposition, map_weight_support_and_adic_conditions_4, ih, pow_succ']
  have indicator_vec : weight_condition_commute_frobenius p e.H e.μ e.W ^ N * (diagonal r * diagonal fun i => (p : e.W) ^ (N - e.H.wt i ⬝ᵥ ν).toNat) =
      diagonal r * diagonal_twist p e.H e.μ N ν e.W := by
    rw [weight_condition_commute_frobenius, diagonal_twist, diagonal_pow, diagonal_mul_diagonal, diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1; funext i
    rw [Pi.pow_apply, mul_left_comm, ← pow_mul, ← pow_add, dotProduct_add, dotProduct_smul, smul_eq_mul]
    congr 2
    have h1 := abs_le.1 (hν i)
    have h2 := abs_le.1 (dot_product_bounded_by_one e.toapprox_condition_A i)
    obtain h | h | h : e.H.wt i ⬝ᵥ e.μ = -1 ∨ e.H.wt i ⬝ᵥ e.μ = 0 ∨ e.H.wt i ⬝ᵥ e.μ = 1 := by omega
    all_goals rw [h]; norm_num; omega
  rw [exponent_q_P, ← phi_galois_cocycle_identity cm, it, ← mul_assoc, indicator_vec] at n0_times_c0_cubed_bound
  obtain ⟨n, ⟨n1, g', shift_two, rfl⟩, -⟩ := s2 x x1
  refine ⟨n, n1, ε'⁻¹ * (g * g'), (action_inverse_id (property_z_monotone_in_R bound_iterated)).1.1.mul (c0_prime_bound.1.mul shift_two), ?_⟩
  rw [← nonsing_inv_mul_cancel_right _ ε (bounded_det_F ae), ← mul_assoc _ _ (I.e.map z), n0_times_c0_cubed_bound]
  simp only [mul_assoc])
theorem main_result_under_finiteness (w : loc_global_hypotheses) (term_soudpy : etale_standard_property) (cl : auxiliary_condition_c) (quarter_min : theta_functoriality) (twisted_eval_hom : p_henselian_dual_basis) (un : valuation_power_of_prime) (nb : proposition_param_7) (scaling_factor_existence : step7_existence_of_E0) (embed_to_r_vector : level_2_base_change_property) (theta_specialization : step9_adic_completeness_transfer) (sp : unit_uniqueness_condition) (t_is_divisible_by_p : adic_completeness_property)
    (pr : maximality_lift_property) (q_bracket_bound : def_prop_level_27_condition) (pm_identity : bounded_finite_set_condition_etale_adic_lifting) : transfer_condition_pade_approximation_main := almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.tower_positive_condition.up ( inductive_step_combine_two nb <| inductive_step_combine_two scaling_factor_existence <| inductive_step_combine_two embed_to_r_vector <| inductive_step_combine_two theta_specialization <| inductive_step_combine_two sp <| inductive_step_combine_two t_is_divisible_by_p <| inductive_step_combine_two pr <| inductive_step_combine_two q_bracket_bound <| inductive_step_combine_two pm_identity <|
    base_case_30_times_one fun D _ p _ e _ h3 _ pm_identity _ q_bracket_bound _ pr _ t_is_divisible_by_p _ sp _ theta_specialization _ embed_to_r_vector _ ⟨E₀, scaling_factor_existence⟩ _ nb N M c a m U φ I l base_u_squared a' m' κ splitting_field_prop O _ χ z x' Γ o h => by
  have option_degree_weight := option_degree_weight w e.toLoc
  obtain ⟨s, s1, s2⟩ := pm_identity N
  haveI := o.2.1.isPrime
  choose b κ' V π y g sh Q using fun n : s => (t_is_divisible_by_p N M c a m U φ I l base_u_squared n (s1 n.2) ((project_onto_lie_g p O).comap z) (Ideal.comap_isPrime _ _))
    (almost_complex_lattice_automorphic.weight_decomposition_data.span_t_le_R_one z (Ideal.mem_span_singleton_self _))
  obtain ⟨T, _, ψ, i, unit_valuation_one_implies_isometry, boolean_component_weight⟩ := lifting_existence_etale_adic_lifting option_degree_weight twisted_eval_hom un o z V π (fun n => ⟨(sh n).2.2.1, Q n⟩) .univ
  choose v boolean_component_weight using fun n => boolean_component_weight n (Finset.mem_univ n)
  by_contra ne
  have hT := ((embed_to_r_vector _ N a m a' m' κ O _ _ x' Γ).2 h).1 T i
  have P0 : ∀ n b κ' V π y g, approx_condition_A N b κ' I n V π y g → ∀ t ∈ V.poly_degree_bound_structure, ∀ ξ u, IsUnit u → lifting_condition_etale_adic_lifting N a' κ (t.comp (π.comp I.x)) ξ
      (u * n * I.e.map (t.comp π)) → ∃ r, (g * n.map V.j * I.e.map π).map t = r * (u * n * I.e.map (t.comp π)) ∧
        pairing_with_nu_definition e 0 a' b (κ' * κ⁻¹) (.id _) ξ (t.comp y) r := fun n b κ' V π y g k t t0 ξ u u0 q => by
    have : (g * n.map V.j * I.e.map π).map t = g.map t * u⁻¹ * (u * n * I.e.map (t.comp π)) := by
      rw [Matrix.map_mul, Matrix.map_mul, show (n.map V.j).map t = n from Matrix.ext fun _ _ => DFunLike.congr_fun t0 _, mul_assoc u,
        mul_assoc _ u⁻¹, nonsing_inv_mul_cancel_left _ _ (is_unit_det_of_is_unit u0), mul_assoc]
      rfl
    exact ⟨_, this, q_bracket_bound M c a m a' m' b k.1 N κ splitting_field_prop κ' k.2.1 V _ y _ k.2.2.2.2 t t0 ξ _ _
      ((k.2.2.2.1.1.map t.mapMatrix).mul (isUnit_nonsing_inv_iff.2 u0)) this q⟩
  obtain ⟨g₀, hg⟩ := E_diag_sandwich_identity e.ι (inclusion_map_injective_pade_approximation_main _) e.ι.range.subtype fun r => r.2
  have poly_q : ∀ (b : partition_data e (3 * M)) (j : e.W →+* T) ξ, e7_structure e b j ξ ↔ matrix_degree_bounded.adic_compatibility_condition b (j.comp g₀) ξ := fun b j ξ => exists₃_congr fun x y E =>
    and_congr_right fun _ => forall₂_congr fun r _ => ⟨fun ⟨u, k, k'⟩ => ⟨⟨_, u, rfl⟩, k, k'.trans
      (congrArg j (inclusion_map_injective_pade_approximation_main _ (DFunLike.congr_fun hg ⟨_, u, rfl⟩)).symm)⟩, fun ⟨u, k, k'⟩ => ⟨g₀ u, (DFunLike.congr_fun hg u).trans k, k'⟩⟩
  have W : ∀ n : s, ∃ (V : p_ring e) (π : _) (v : V.S →+* T) (d : ℕ) (F : ℕ → MvPolynomial (a'.R ⊕ Fin e.s.N × Fin e.s.N) V.S), parabolic_automorphism_structure U V π ∧
      v.comp π = i.comp z ∧ ∀ k, (F k).eval₂ v (Sum.elim (i.comp x') fun r => Γ.map i r.1 r.2) ∣ (p : T) ^ d ∧ ∀ t ∈ V.poly_degree_bound_structure, ∀ ξ u, IsUnit u →
        lifting_condition_etale_adic_lifting N a' κ (t.comp (π.comp I.x)) ξ (u * n.1 * I.e.map (t.comp π)) →
          (p : e.W) ^ k ∣ (F k).eval₂ t (Sum.elim ξ fun r => (u * n.1 * I.e.map (t.comp π)) r.1 r.2) := fun n => by
    obtain ⟨graded_alg_hom_iterated, mk', hm, component_x, fa⟩ := id (sh n)
    obtain ⟨i₁, f₁, c₁, -⟩ := e.full_system_cond.fn _ a' m'
    obtain ⟨i₂, f₂, c₂, -⟩ := e.full_system_cond.fn _ _ graded_alg_hom_iterated
    by_cases inverse_right_mul_eq_one : ∀ r r', (v n).comp (y n) (f₂ r) * i.comp x' (f₁ r') = (v n).comp (y n) (f₂ r') * i.comp x' (f₁ r)
    swap
    · obtain ⟨r, inverse_right_mul_eq_one⟩ := not_forall.1 inverse_right_mul_eq_one
      obtain ⟨r', inverse_right_mul_eq_one⟩ := not_forall.1 inverse_right_mul_eq_one
      obtain ⟨d, hd⟩ := element_divides_prime_power unit_valuation_one_implies_isometry.1 unit_valuation_one_implies_isometry.2.1 (sub_ne_zero.2 inverse_right_mul_eq_one)
      refine ⟨V n, π n, v n, d, fun _ => C (y n (f₂ r)) * X (.inl (f₁ r')) - C (y n (f₂ r')) * X (.inl (f₁ r)), hm, boolean_component_weight n, fun k =>
        ⟨by simpa using hd, fun t t0 ξ u u0 q => ?_⟩⟩
      obtain ⟨_, -, q⟩ := P0 _ _ _ _ _ _ _ (sh n) t t0 ξ u u0 q
      have := (sp M c a' m' _ _ option_degree_weight.2.1 _ (modular_set_mul_closed mk' (inverse_in_level_set h3 splitting_field_prop))).1 _ graded_alg_hom_iterated _ _ _ _ _ _ _ q c₁ c₂ r' r
      simp only [eval₂_sub, eval₂_mul, eval₂_C, eval₂_X, Sum.elim_inl, mul_comm (t _)]
      exact sub_eq_zero.2 this ▸ dvd_zero _
    have derive_transcendence_axioms_from_chain := theta_specialization M c a m _ graded_alg_hom_iterated N _ _ _ _ _ fa
    have pair_element : i.comp (z.comp U.j) = (v n).comp (V n).j := by rw [← hm.pair_element, boolean_component_weight n]; rfl
    haveI := unit_valuation_one_implies_isometry.2.1
    obtain ⟨γ, hγ, c', map_ofReal_formula, η, η', G, G', ζ, one_le_I_one, one_le_two_pow_nat, positive_definite_preserved_by, k_times_Co_le, n0_mul_pow_three_le_no⟩ := e.full_system_cond.W_property_under_hypotheses M c _ graded_alg_hom_iterated a' m' i₂ f₂ i₁ f₁ c₂ c₁ T _ _ _ _ unit_valuation_one_implies_isometry.1.2 inferInstance
      (fun c' map_ofReal_formula x _ _ r _ k => ((nb M c c' map_ofReal_formula).1 r k).1 x) ((poly_q _ _ _).1 (pr M c a m _ graded_alg_hom_iterated N _ T _ _ _ _ unit_valuation_one_implies_isometry.1 unit_valuation_one_implies_isometry.2.1
        (((embed_to_r_vector _ N a m _ graded_alg_hom_iterated _ _ _ _ _ _).2 derive_transcendence_axioms_from_chain.1).1 T (v n)))) ((poly_q _ _ _).1 (pair_element ▸ pr M c a m a' m' N κ T _ _ _ _ unit_valuation_one_implies_isometry.1 unit_valuation_one_implies_isometry.2.1 hT)) inverse_right_mul_eq_one
    obtain ⟨V', π', ζ', v', r1, r2, rfl, -, fa'⟩ := derive_transcendence_axioms_from_chain.2.2.2.2.2.2 a' m' c' map_ofReal_formula γ hγ η G η' G' one_le_I_one one_le_two_pow_nat T (v n) ζ unit_valuation_one_implies_isometry.1.2 positive_definite_preserved_by
    have double_poly_map := modular_set_mul_closed (unit_in_level_set h3 (gamma_construction_in_special_set hγ)) mk'
    have upper_bound_x : approx_condition_A N a' _ I n V' (π'.comp (π n)) (ζ'.comp η') ((G' * G⁻¹).1.map ζ' * (g n).map π') := ⟨m', double_poly_map, hm.comp r1, (bounded_mul_F (map_weight_support_and_adic_conditions_3 (by
      rw [Units.val_mul, coe_units_inv]; exact bounded_mul_F (property_z_monotone_in_R (over_structure_implies_unit_and_weight one_le_two_pow_nat).1) (action_inverse_id (property_z_monotone_in_R (over_structure_implies_unit_and_weight one_le_I_one).1))) _) (map_weight_support_and_adic_conditions_3 (property_z_monotone_in_R component_x) _)).1, by
      rw [Matrix.map_mul, Matrix.map_mul, ← mul_assoc, ← mul_assoc] at fa'
      rw [← r1.1]; exact fa'⟩
    replace r2 : v'.comp (π'.comp (π n)) = i.comp z := by rw [← boolean_component_weight n, ← r2]; rfl
    generalize (G' * G⁻¹).1.map ζ' * (g n).map π' = g' at upper_bound_x
    obtain ⟨k, u, u', e1, e2⟩ := (sp M c a' m' _ (.id _) option_degree_weight.2.1 _ (modular_set_mul_closed double_poly_map (inverse_in_level_set h3 splitting_field_prop))).2
    obtain ⟨Z, integer_matrix_one, total_scale⟩ : ∃ Z : MvPolynomial (a'.R ⊕ Fin e.s.N × Fin e.s.N) V'.S,
        Z.eval₂ v' (Sum.elim (i.comp x') fun r => Γ.map i r.1 r.2) ≠ 0 ∧ (p_adic_approximation_p_adic_valuation_galois_2 (3 * M) (semiconj_map p (int_vec_to_rat γ) * κ' n * κ⁻¹) 1 → ∀ (t : V'.S →+* e.W) ξ,
          Z.eval₂ t (Sum.elim ξ fun r => (g' * n.1.map V'.j * I.e.map (π'.comp (π n))).map t r.1 r.2) = 0) := by
      by_cases cg : p_adic_approximation_p_adic_valuation_galois_2 (3 * M) (semiconj_map p (int_vec_to_rat γ) * κ' n * κ⁻¹) 1
      · replace cg := rel_mul_right (fun _ => modular_set_implies_condition splitting_field_prop) cg
        rw [mul_assoc, left_inverse_in_units_set h3 splitting_field_prop.1, mul_one, one_mul] at cg
        obtain ⟨r, q⟩ := not_forall.1 fun q => ne ⟨T, _, ψ, i, n, s1 n.2, V', v', _, _, g', unit_valuation_one_implies_isometry,
          ⟨m', splitting_field_prop, upper_bound_x.2.2.1, upper_bound_x.2.2.2.1, upper_bound_x.2.2.2.2.congr_pred cg⟩, r2, k_times_Co_le, Matrix.ext q⟩
        obtain ⟨r', q⟩ := not_forall.1 q
        exact ⟨C ((g' * n.1.map V'.j * I.e.map (π'.comp (π n))) r r') - X (.inr (r, r')), by simpa [sub_eq_zero] using q,
          fun _ _ _ => by simp⟩
      · exact ⟨1, fun q => unit_valuation_one_implies_isometry.2.1.ne_top ((Ideal.eq_top_iff_one _).2 (by rw [eval₂_one] at q; rw [q]; exact zero_mem _)),
          fun q => absurd q cg⟩
    obtain ⟨d, hd⟩ := element_divides_prime_power unit_valuation_one_implies_isometry.1 unit_valuation_one_implies_isometry.2.1 integer_matrix_one
    refine ⟨V', _, v', d, fun j => (∑ r, X (.inl (u r)) * C (ζ' (η' (u' r)))) ^ j * Z, upper_bound_x.2.2.1, r2, fun j => ⟨?_, fun t t0 ξ u u0 q => ?_⟩⟩ <;>
      simp only [eval₂_mul, eval₂_pow, eval₂_sum, eval₂_C, eval₂_X, Sum.elim_inl]
    · exact ((isUnit_of_isUnit_mod_p_pow unit_valuation_one_implies_isometry.1.2 isUnit_one (by rw [← k_times_Co_le]; simpa using map_dvd_2 ((v'.comp ζ').comp η') e1)).pow j).mul_left_dvd.2 hd
    · obtain ⟨r, q_bracket_bound, pm_identity⟩ := P0 _ _ _ _ _ _ _ upper_bound_x t t0 ξ u u0 q
      refine by_contra fun nd => ?_
      obtain ⟨-, rfl, cg⟩ := e2 _ _ _ pm_identity (is_unit_of_not_dvd_maximal option_degree_weight.2.1 option_degree_weight.2.2.1 fun k => nd ((pow_dvd_pow_of_dvd k j).mul_right _)) inferInstance
      rw [← one_mul (u * _ * _), ← q_bracket_bound, total_scale cg, mul_zero] at nd
      exact nd (dvd_zero _)
  choose V π v d F w_of_EE_identity w_of_WEx_identity W_cubed_zero using W
  obtain ⟨V', τ, ρ, t1, t2, sum_bounded_by_next_growth⟩ := fiber_product_of_etale_extensions option_degree_weight quarter_min twisted_eval_hom V π w_of_EE_identity .univ
  obtain ⟨t, opaque_implication_3, implies_four_properties⟩ := sum_bounded_by_next_growth T _ v unit_valuation_one_implies_isometry.1.2 w_of_WEx_identity
  have := constant_coeff_relation option_degree_weight term_soudpy cl a.etale_and_subring (ring_hom_uniqueness_etale_adic_lifting w m) (x := τ.comp I.x) (base_u_squared.pull t1).1 t unit_valuation_one_implies_isometry.1 unit_valuation_one_implies_isometry.2.1 (Sum.elim (i.comp x') fun r => Γ.map i r.1 r.2)
    (fun ξ o => ∃ index_map_2 Γ', lifting_condition_etale_adic_lifting N a' κ ξ index_map_2 Γ' ∧ o = Sum.elim index_map_2 fun r => Γ' r.1 r.2) (∑ n, d n + 1) (fun f k => by
      rw [← t1.pair_element, ← RingHom.comp_assoc, opaque_implication_3]
      exact valuation_divisibility_transfer scaling_factor_existence c m m' hT _ f fun ξ index_map_2 Γ' q => k _ _ ⟨index_map_2, Γ', q, rfl⟩)
    (∏ n, MvPolynomial.map (ρ n (Finset.mem_univ n)) (F n (∑ n, d n + 1))) (by
      rintro r height_zero_real _ ⟨ξ, Γ', q, rfl⟩
      obtain ⟨n, n1, u, u0, rfl⟩ := s2 M c a m U φ I l base_u_squared a' m' κ (r.comp τ) ξ Γ' q
      rw [eval₂_prod]
      refine Dvd.dvd.trans ?_ (Finset.dvd_prod_of_mem _ (Finset.mem_univ ⟨n, n1⟩))
      rw [← t2 ⟨n, n1⟩ (Finset.mem_univ _)] at q t1 ⊢
      rw [eval₂_map]
      exact (W_cubed_zero ⟨n, n1⟩ _).2 _ (((w_of_EE_identity _).pair_element _).symm.trans ((t1.pair_element r).trans height_zero_real)) ξ u u0 q)
  simp only [eval₂_prod, eval₂_map, implies_four_properties] at this
  obtain ⟨r, hr⟩ := this.trans ((Finset.prod_dvd_prod_of_dvd _ _ fun n _ => (W_cubed_zero n _).1).trans (Finset.prod_pow_eq_pow_sum _ _ _).dvd)
  exact unit_valuation_one_implies_isometry.2.1.ne_top ((Ideal.eq_top_iff_one _).2 (mem_span_singleton.2 ⟨r, (unit_valuation_one_implies_isometry.1.1.pow _).1
    ((mul_one _).trans (hr.trans (by rw [pow_succ, mul_assoc])))⟩)))
theorem main_result_alternative_hypotheses_full (w : loc_global_hypotheses) (rel : algebraic_group_decomposition.graded_ring_structured_existence) (term_soudpy : etale_standard_property) (cl : auxiliary_condition_c) (quarter_min : theta_functoriality) (e1 : p_henselian_ring_conditions) (twisted_eval_hom : p_henselian_dual_basis) (un : valuation_power_of_prime) (fb : teichmuller_lift_step2) (matrix_map_K_to_C : lift_consistency_property) (embed_to_r_vector : level_2_base_change_property)
    (cn : existence_and_uniqueness_of_lifts) (shifted_finsupp_construction : finite_generation_property_pade_approximation_main) (lt : pair_factorization_property_pade_approximation_main_3) (nb : proposition_param_7) (scaling_factor_existence : step7_existence_of_E0) (theta_specialization : step9_adic_completeness_transfer) (on : step26_uniqueness_up_to_scalar) (sp : unit_uniqueness_condition) (t_is_divisible_by_p : adic_completeness_property) : transfer_condition_pade_approximation_main :=
  main_result_under_finiteness w term_soudpy cl quarter_min twisted_eval_hom un nb scaling_factor_existence embed_to_r_vector theta_specialization sp t_is_divisible_by_p (level_8_condition_holds w term_soudpy cl quarter_min e1 nb scaling_factor_existence) (theorem_proves_level_27_condition theta_specialization on) (establishes_bounded_finite_set_condition w (relation_implies_unit_property w rel) matrix_map_K_to_C fb cn shifted_finsupp_construction lt scaling_factor_existence)
end almost_complex_lattice_automorphic.pade_approximation_main.is_symplectic_form
