import Proofs.local_ring_adic_lifting
import Proofs.bounded_field_degree_2
import Proofs.unit_lift_preservation
import Proofs.complex_independence_prop
import Proofs.regular_element_congruence
import Proofs.hensel_teichmuller_lifting
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [fast_growing_bounds_algebraic.bounded_field_degree_framework.sc_extended_class]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.pade_approximation_main.adic_lifting_conditions
open Matrix filtration_structure_module_map_teichmuller_2 filtration_structure_module_map_teichmuller_2.K filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition is_symplectic_form
open Lie (is_good_transform)
open MvPowerSeries (C constantCoeff)
open Ideal.Quotient (mk)
section
variable {D : data_bundle_almost_complex_lattice_automorphic} {𝒞 : D.galois_descent_data_approximation_admissibility} {p : ℕ} [Fact p.Prime] {e : p_adic_data_structure D 𝒞 p} {L N k : ℕ} {a b : partition_data e L} {κ : sq_matrix D.n (contraction_like_map p)} {U V T : p_ring e}
  {φ : a.R →+* a.R} {I : iterated_lift_data a U φ k} {n : arithmetic_galois_representation_data e}
end
def congruence_condition_10 : Prop := tower_positive_condition (term_lkhxgh := (fast_growing_bounds_algebraic.Y.tower_10_pow_100 10)) (Sₜ := fast_growing_bounds_algebraic.Y.bound_predicate.top) fun {_ _ p _} e _ => ∀ (r : PerfectoidData e.toLoc) N, uniform_lift_property e (4 * N + 1) fun {_ _ U _} I => ∀ n ∈ lattice_relation_data p e.H e.μ e.sigma_on_W N,
  ∀ b κ V π y g, approx_condition_A N b κ I n V π y g → ∀ (f : U.S →+* filtration_structure_module_map_teichmuller_2.diophantine_approximation_data_diophantine_homogeneous_fraction_bounds 1 e.W) (F : V.S →+* r.O), f.comp U.j = C → F.comp π = r.ι.comp f →
    fixes_low_vectors r.ρ (F.comp y) → product_dimension_structure π (constantCoeff.comp f) (Set.range y ∪ {u | ∃ i j, u = g i j})
theorem congruence_condition_10_holds (w : loc_global_hypotheses) (fixed_point_neighborhood_convergence : hensel_lifting_etale) (matrix_map_K_to_C : lift_consistency_property) (embed_to_r_vector : level_2_base_change_property) (cn : existence_and_uniqueness_of_lifts) (theta_specialization : step9_adic_completeness_transfer) (hc : step1_valuation_transfer_property) (ld : complex_algebraic_independence_prop) : congruence_condition_10 := almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.tower_positive_condition.up (
  inductive_step_combine_two matrix_map_K_to_C <| inductive_step_combine_two (strengthen_to_pade_approximation_main_2 (strengthen_to_pade_approximation_main_3 almost_complex_lattice_automorphic.weight_decomposition_data.teichmuller_lifting_step_two)) <| inductive_step_combine_two embed_to_r_vector <| inductive_step_combine_two (strengthen_to_pade_approximation_main_2 (strengthen_to_pade_approximation_main_3 cn)) <| inductive_step_combine_two theta_specialization <| inductive_step_combine_two hc <| inductive_step_combine_two (strengthen_to_pade_approximation_main_2 ld) <| inductive_step_combine_two (strengthen_to_pade_approximation_main_2 (strengthen_to_pade_approximation_main_3 regular_element_condition_holds)) <|
    base_case_30_times_one fun D _ p _ e _ _ _ regular_element_condition_holds _ ld _ hc _ theta_specialization _ cn _ embed_to_r_vector _ fb _ matrix_map_K_to_C r N M countable_mv_polynomial a m U φ I l _ n hn b κ V π y g ⟨m', _, hm, property_N, F⟩ f Z hf one_point_weighted_sum_probabilistic_independence_bounds fin_sum_inclusion => by
  obtain ⟨⟨φ₁, l₁⟩, k₁⟩ := matrix_map_K_to_C _ b m'
  have ok := ((matrix_map_K_to_C _ a m).2 _ l).1
  have h_out_component := (k₁ _ l₁).1
  obtain ⟨I', pl⟩ := ((cn _ _ _ ok e.W rfl e.sigma_on_W U (option_degree_weight w _) (w.2 p _).2.2.2.1).2 _ I).1 V π hm
  obtain ⟨P, proper_subgroup_existence, cm, -⟩ := theta_specialization M countable_mv_polynomial a m b m' N κ V _ _ _ F
  obtain ⟨n1, shift_two⟩ := (regular_element_condition_holds _ (option_degree_weight w _).2.1).2 _ _ n hn
  have := galois_root_adjoin.affine_set r
  have := galois_root_adjoin.valuation_ring_char_zero r
  have i := IsFractionRing.injective r.O (FractionRing r.O)
  have := charZero_of_injective_algebraMap i
  have embed_to_r_vector := embed_to_r_vector _ N a m b m' κ _ V.j
  obtain ⟨A1, A2, -⟩ := (hc M countable_mv_polynomial a m b m' N κ).2 (FractionRing r.O) _ _ _ _
    (((embed_to_r_vector _ _ _).1 _ ((algebraMap _ _).comp Z)).1 (((embed_to_r_vector _ _ _).2 P).2.1 V.pad).1)
  have z : ∀ c, (Z.comp (π.comp I.x)) c ∈ r.ι.range := fun c => ⟨_, (DFunLike.congr_fun one_point_weighted_sum_probabilistic_independence_bounds _).symm⟩
  have fl := F.fl
  have coeff_map_ideal_image := algebraic_matrix_entries_from_det (Z := r.ι.range) (β := r.ι.comp f) (g := g.map Z) (k := n.map U.j * I.e) (fun c => ⟨_, rfl⟩) (by
    rw [det_mul, map_mul, RingHom.map_det]
    exact ((shift_two _ ((r.ι.comp f).comp U.j) r.local_ring_lift_condition.1.1).mul ((is_unit_det_of_is_unit I.fr.1.1.1).map _).isRegular).ne_zero) fun s t => by
      rw [← one_point_weighted_sum_probabilistic_independence_bounds, RingHom.coe_comp, ← Matrix.map_map, ← Matrix.map_mul, Matrix.map_mul (f := π), excluded_index hm, ← mul_assoc]
      exact algebraic_element_transfer i z (A2 s t)
  rw [← pl.2.2.1] at proper_subgroup_existence cm fl
  rw [← pl.2.1] at cm fl
  obtain ⟨⟨⟨u, -⟩, -⟩, inv_gamma_mul_eq_one, iterate_three_eq_compose, G, g1, g2⟩ := I'.fr
  have p_lifts_to_ring := I'.ok.1.pad.2
  obtain ⟨⟨G', eta2_over_eta3_cubed, -⟩, -⟩ := fb _ _ _ h_out_component V.S I'.c.φ y V.pad p_lifts_to_ring
  have q := mul_nonsing_inv_cancel_right _ (g * n.map V.j) (is_unit_det_of_is_unit u)
  exact ld r _ _ _ _ _ U V N I I' π n hn y g G' f Z ok h_out_component (fixed_point_neighborhood_convergence p _ b.R b.t ⟨b.list_to_fin_function, b.exists_compl_x⟩ b.etale_and_subring) pl property_N
    (cancel_2 (quotient_ker_map_first n1 _) (shift_two _ _ V.pad.1) (cancel_2 inv_gamma_mul_eq_one (is_unit_det_of_is_unit u).isRegular proper_subgroup_existence)) (fun d => q ▸ almost_complex_lattice_automorphic.weight_decomposition_data.flat_mul_right (hensel_lift_symmetry u (iterate_three_eq_compose d)) (fl φ φ₁ d)) eta2_over_eta3_cubed
    (q ▸ isometry_composition (isometry_inverse u g2) (g' := g * n.map V.j * I'.e) (cm V.S _ (.id _) G G' V.pad p_lifts_to_ring ⟨φ, l, g1⟩ ⟨φ₁, l₁, eta2_over_eta3_cubed⟩)) hf one_point_weighted_sum_probabilistic_independence_bounds fin_sum_inclusion
    (fun s => algebraic_element_transfer i z (A1 s)) coeff_map_ideal_image)
def ring_hom_agreement_condition_28 : Prop := tower_positive_condition (term_lkhxgh := (fast_growing_bounds_algebraic.Y.tower_10_pow_100 28)) (Sₜ := fast_growing_bounds_algebraic.Y.bound_predicate.top) fun {_ _ p _} e _ => ∀ N k, uniform_lift_property e k fun I => ∀ n b κ V π y g, approx_condition_A N b κ I n V π y g → ∀ z ∈ V.poly_degree_bound_structure,
  ∀ z' : V.S →+* e.W, z.comp π = z'.comp π → (∀ i f, matrix_degree_bounded.total_variable_type b i f → ∀ l, z (y (f l)) = z' (y (f l))) ∧
    ((∀ r, (p : e.W) ∣ z (y r) - z' (y r)) → z.comp y = z'.comp y ∧ g.map z = g.map z')
theorem ring_hom_agreement_condition_28_holds (w : loc_global_hypotheses) (quarter_min : theta_functoriality) (twisted_eval_hom : p_henselian_dual_basis) (shift_odd_indexed_linear_map : p_henselian_extension_completeness) (embed_to_r_vector : level_2_base_change_property) (theta_specialization : step9_adic_completeness_transfer) (iterated_power_tower_bounded_height_finiteness : step27_transition_ratio_property) (sp : unit_uniqueness_condition) : ring_hom_agreement_condition_28 := almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.tower_positive_condition.up (
  inductive_step_combine_two embed_to_r_vector <| inductive_step_combine_two theta_specialization <| inductive_step_combine_two iterated_power_tower_bounded_height_finiteness <| inductive_step_combine_two sp <|
    base_case_30_times_one fun D _ p _ e _ h3 _ sp _ iterated_power_tower_bounded_height_finiteness _ theta_specialization _ embed_to_r_vector N k M countable_mv_polynomial a m U φ I _ _ n b κ V π y g s z hz z' e1 => by
  obtain ⟨T, ρ, ρ', h1, h2, h4, x⟩ := prod_card_bound (option_degree_weight w _) quarter_min twisted_eval_hom s.2.2.1 s.2.2.1
  have nat_poly_bound_growth_bound_predicates := (option_degree_weight w e.toLoc).2.1
  obtain ⟨v, rfl, rfl⟩ := x _ z z' nat_poly_bound_growth_bound_predicates.2 e1.symm
  obtain ⟨-, -, -, ⟨u, -⟩, s1⟩ := structure_transfer_along_morphism_adic_lifting_conditions w shift_odd_indexed_linear_map twisted_eval_hom s h1
  obtain ⟨m', k', -, ⟨u', -⟩, s2⟩ := structure_transfer_along_morphism_adic_lifting_conditions w shift_odd_indexed_linear_map twisted_eval_hom s h2
  have q := nonsing_inv_mul_cancel_right _ (g.map ρ') (is_unit_det_of_is_unit u)
  rw [h4, ← q, mul_assoc, mul_assoc, ← mul_assoc (g.map ρ)] at s2
  have P := ((embed_to_r_vector _ 0 b m' b m' _ _ _ _ _ _).2 (iterated_power_tower_bounded_height_finiteness M countable_mv_polynomial a m b m' b m' N κ k' κ k' T _ _ _ _ _
    (u'.mul (isUnit_nonsing_inv_iff.2 u)) s1 s2)).1 _ v
  obtain ⟨q_bracket_bound, _, c, c', pm_identity, ev_negation_identity⟩ := sp M countable_mv_polynomial b m' e.W (v.comp T.j) nat_poly_bound_growth_bound_predicates _ (modular_set_mul_closed k' (inverse_in_level_set h3 k'))
  refine ⟨fun i f cf l => ?_, fun d => ?_⟩
  · have o : ∀ z ∈ V.poly_degree_bound_structure, z (y (f i)) = 1 := fun z hz => by
      obtain ⟨α, _, -, -, -, _, _, -, o, -⟩ := (theta_specialization M countable_mv_polynomial a m b m' N κ V _ _ _ s.2.2.2.2).2.2.2.2.1 _ (inclusion_comp_simplification hz)
      exact inclusion_map_injective_pade_approximation_main e.toLoc ((Subtype.ext (((cf _ _ _ o).2 i).trans (div_self (cf _ _ _ o).1.2.1))).trans (map_one _).symm)
    exact ((congrArg (_ * ·) (o _ ((h2.pair_element v).trans ((h1.pair_element v).symm.trans hz)))).trans (mul_one _)).symm.trans
      ((q_bracket_bound b m' _ _ _ i f i f P cf cf l i).trans ((congrArg (· * _) (o _ hz)).trans (one_mul _)))
  · obtain ⟨r1, r2, -⟩ := ev_negation_identity _ _ _ P (isUnit_of_isUnit_mod_p_pow nat_poly_bound_growth_bound_predicates.2 isUnit_one (unit_sum_mod_p pm_identity d)) inferInstance
    refine ⟨r1, Eq.trans ?_ (congrArg (Matrix.map · v) q)⟩
    beta_reduce
    rw [Matrix.map_mul, r2, one_mul]
    rfl)
def lifting_condition_29 : Prop := tower_positive_condition (term_lkhxgh := (fast_growing_bounds_algebraic.Y.tower_10_pow_100 29)) (Sₜ := fast_growing_bounds_algebraic.Y.bound_predicate.top) fun {_ _ p _} e _ => ∀ N, uniform_lift_property e (4 * N + 1) fun {_ _ U _} I => U.data_structure_height_bounds_and_theta_series_approximation → ∀ n ∈ lattice_relation_data p e.H e.μ e.sigma_on_W N,
  ∀ b κ V π y g, approx_condition_A N b κ I n V π y g → Nontrivial V.S → (∀ r, ∃ v, (p : V.S) ∣ y r - π v) → ∃ y g, approx_condition_A N b κ I n U (.id _) y g
theorem lifting_condition_29_holds (w : loc_global_hypotheses) (twisted_eval_hom : p_henselian_dual_basis) (shift_odd_indexed_linear_map : p_henselian_extension_completeness) (combine_tori : subfield_integral_element) (t_is_divisible_by_p : base_nonempty_property) (ar : lifting_property_def_pade_approximation_main) (matrix_map_K_to_C : lift_consistency_property) (hf : unit_preservation_property_level5) (nat_poly_bound_growth_bound_predicates : congruence_condition_10) (top_level_sigma_equals_base : ring_hom_agreement_condition_28) : lifting_condition_29 := almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.tower_positive_condition.up (
  inductive_step_combine_two (strengthen_to_pade_approximation_main_2 t_is_divisible_by_p) <| inductive_step_combine_two (strengthen_to_pade_approximation_main_2 ar) <| inductive_step_combine_two matrix_map_K_to_C <| inductive_step_combine_two hf <| inductive_step_combine_two nat_poly_bound_growth_bound_predicates <| inductive_step_combine_two top_level_sigma_equals_base <| inductive_step_combine_two (strengthen_to_pade_approximation_main_2 (strengthen_to_pade_approximation_main_3 almost_complex_lattice_automorphic.weight_decomposition_data.teichmuller_lifting_step_two)) <| inductive_step_combine_two (strengthen_to_pade_approximation_main_2 (strengthen_to_pade_approximation_main_3 regular_element_condition_holds)) <|
    base_case_30_times_one fun D _ p _ e _ _ _ regular_element_condition_holds _ fb _ top_level_sigma_equals_base _ nat_poly_bound_growth_bound_predicates _ hf _ matrix_map_K_to_C _ ar _ ⟨r⟩ N M countable_mv_polynomial a m U φ I l nb d n hn b κ V π y g s twisted_coeval_term h => by
  have W := option_degree_weight w e.toLoc
  have hm := s.2.2.1
  have st := (((shift_odd_indexed_linear_map p _ _ U W).2 V π hm).2.2.1 d twisted_coeval_term).1
  have inj := injective_of_p_regular st U.pad V.pad.1
  have key : ∀ u ∈ Set.range y ∪ {u | ∃ i j, u = g i j}, u ∈ π.range := fun u hu => (combine_tori p _ _ U W V π u hm d twisted_coeval_term).2 (fun z hz z' e1 => by
    obtain ⟨q_bracket_bound, pm_identity⟩ := (top_level_sigma_equals_base N _ M countable_mv_polynomial a m U φ I l nb n b κ V π y g s z hz z' e1).2 fun r => (h r).elim fun v c => by
      have := dvd_sub (map_dvd_2 z c) (map_dvd_2 z' c)
      rwa [map_sub, map_sub, show z (π v) = z' (π v) from DFunLike.congr_fun e1 v, sub_sub_sub_cancel_right] at this
    rcases hu with ⟨r, rfl⟩ | ⟨i, j, rfl⟩
    exacts [DFunLike.congr_fun q_bracket_bound r, congrFun₂ pm_identity i j]) fun z hz => by
      obtain ⟨f, F, f1, rfl, l_fixes_vector_c⟩ := ar r _ U V π hm d twisted_coeval_term z hz
      refine nat_plus_one_le_pow_of_two_le hu (nat_poly_bound_growth_bound_predicates r N M countable_mv_polynomial a m U φ I l nb n hn b κ V π y g s f F f1 l_fixes_vector_c (compact_in_large_ball.2 fun c => (h c).elim fun v t => ⟨f v, ?_⟩))
      have := map_dvd_2 F t
      rwa [map_sub, show F (π v) = r.ι (f v) from DFunLike.congr_fun l_fixes_vector_c v] at this
  obtain ⟨y, rfl⟩ := E_diag_sandwich_identity π inj y fun r => key _ (.inl ⟨r, rfl⟩)
  choose g₀ hg using fun i j => key _ (.inr ⟨i, j, rfl⟩)
  obtain rfl : (of g₀).map π = g := Matrix.ext hg
  obtain ⟨m', k', -, property_N, F⟩ := s
  rw [← excluded_index hm, ← Matrix.map_mul, ← Matrix.map_mul] at F
  obtain ⟨-, δ, hδ, -⟩ := twisted_eval_hom p _ _ V W
  obtain ⟨⟨⟨u, -⟩, -⟩, inv_gamma_mul_eq_one, -, G, g1, g2⟩ := I.fr
  obtain ⟨⟨⟨-, p_lifts_to_ring⟩, -⟩, -, t, t1, -, t2⟩ := I.ok
  refine ⟨y, of g₀, m', k', parabolic_automorphism_structure.identity_is_polynomial_growth, unit_norm_lift (regular_element_condition_holds _ U.pad).1 inj property_N, ⟨nb, fun ψ l' => hf _ a m U.S _ I.x G ψ U.pad p_lifts_to_ring l' ⟨φ, l, g1⟩
    (unit_under_regular_and_weight_conditions (dot_product_bounded_by_one _) U.pad.1 ((fb _ _ _ ((matrix_map_K_to_C _ a m).2 _ l).1 U.S _ I.x U.pad p_lifts_to_ring).2 G g1).1
      (relation_transfer_via_unit u inv_gamma_mul_eq_one (t2 ▸ relation_mul_limit_integral_valuation (diagonal_satisfies_relation _) (vector_x t1.2)) g2))⟩, adic_open_pullback hm st F.bounded_of_succ, fun φ φ' d => ?_⟩
  obtain ⟨d', hd⟩ := continuous_seminorm_extension W twisted_eval_hom π V.pad.2.toIsHausdorff δ (fun i l => (hm.2 l).symm ▸ (hδ i).2 l) d
  exact relation_transfer_along_injective_map inj hd (F.fl φ φ' d'))
theorem main_adic_completeness_result (w : loc_global_hypotheses) (power_series_ring_properties_hold_teichmuller_lift_and_adic_derivations : power_series_ring_properties) (el : formal_etale_algebraic_uniqueness) (ex : etale_mod_p_lifting) (quarter_min : theta_functoriality) (e1 : p_henselian_ring_conditions) (twisted_eval_hom : p_henselian_dual_basis) (shift_odd_indexed_linear_map : p_henselian_extension_completeness) (combine_tori : subfield_integral_element) (t_is_divisible_by_p : base_nonempty_property) (ar : lifting_property_def_pade_approximation_main)
    (matrix_map_K_to_C : lift_consistency_property) (cn : existence_and_uniqueness_of_lifts) (combined_gauge_map : step24_n_th_element_existence) (ch : extension_existence_condition) (nat_poly_bound_growth_bound_predicates : congruence_condition_10) (top_level_sigma_equals_base : ring_hom_agreement_condition_28) (bounded_of_succ : lifting_condition_29) : adic_completeness_property := almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.tower_positive_condition.up (
  inductive_step_combine_two (strengthen_to_pade_approximation_main_2 t_is_divisible_by_p) <| inductive_step_combine_two (strengthen_to_pade_approximation_main_2 ar) <| inductive_step_combine_two matrix_map_K_to_C <| inductive_step_combine_two (strengthen_to_pade_approximation_main_2 (strengthen_to_pade_approximation_main_3 cn)) <| inductive_step_combine_two combined_gauge_map <| inductive_step_combine_two ch <| inductive_step_combine_two nat_poly_bound_growth_bound_predicates <| inductive_step_combine_two top_level_sigma_equals_base <| inductive_step_combine_two bounded_of_succ <|
    base_case_30_times_one fun D _ p _ e _ _ _ bounded_of_succ _ top_level_sigma_equals_base _ nat_poly_bound_growth_bound_predicates _ ch _ combined_gauge_map _ cn _ matrix_map_K_to_C _ ar _ ⟨r⟩ N M countable_mv_polynomial a m U φ I l nb n hn P hP restrict_first_coords => by
  have W := option_degree_weight w e.toLoc
  obtain ⟨-, pa, -, card_le_g, -, ac, -⟩ := w.2 p e.toLoc
  have cn := fun U I => ((cn _ _ _ ((matrix_map_K_to_C _ a m).2 _ l).1 e.W rfl e.sigma_on_W U W card_le_g).2 (4 * N + 1) I).1
  have := galois_root_adjoin.affine_set r
  have := W.2.2.1.isPrime
  obtain ⟨𝔪, h_ne_top_2, le⟩ := P.exists_le_maximal hP.ne_top
  obtain ⟨z, hz, rfl⟩ := (e1 p _ _ U W).2.2.1 𝔪 h_ne_top_2
  obtain ⟨U₁, τ₁, z, a1, d1, rfl⟩ := swap_sum_components W e1 pa.2 this z
  replace hz : z ∈ U₁.poly_degree_bound_structure := (a1.pair_element z).symm.trans hz
  obtain ⟨I₁, P₁⟩ := cn U I U₁ τ₁ a1
  have h_quad_bound : sc_reaches_class a U₁ I₁.x := P₁.2.1 ▸ nb.pull a1
  obtain ⟨a', κ, V₀, π₀, x', g', s₀, d₀⟩ := combined_gauge_map N M countable_mv_polynomial a m U₁ φ I₁ l h_quad_bound d1 n hn
  obtain ⟨f, F₀, f1, rfl, l_fixes_vector_c⟩ := ar r _ U₁ V₀ π₀ s₀.2.2.1 d1 ⟨1, 0, fun t => d₀.one_notMem (t ▸ zero_mem _)⟩ z hz
  obtain ⟨V, F, b, π', y, g, h', s, rfl, fin_sum_inclusion⟩ := ch N _ M countable_mv_polynomial a m U₁ φ I₁ l h_quad_bound n a' κ V₀ π₀ x' g' s₀ r.O _ r.ρ F₀ r.local_ring_lift_condition.1 r.res.1
    (r.local_ring_lift_condition.2.2.1.eq_of_le (RingHom.ker_ne_top _) ((Ideal.span_singleton_le_iff_mem _).2 r.res.2.1)).symm
    (compact_in_large_ball.2 fun c => ⟨_, 0, (sub_eq_zero.2 (DFunLike.congr_fun l_fixes_vector_c _)).trans (mul_zero _).symm⟩)
  obtain ⟨i, c, cf, -⟩ := e.full_system_cond.fn _ b s.1
  obtain ⟨h, h1, h2⟩ := e.full_system_cond.eta _ b s.1 i c cf
  obtain ⟨h', h4⟩ := Ideal.Quotient.mk_surjective h⁻¹.1
  obtain ⟨U₂, V₂, τ, ρ, ω, f', bound_iterated, k_leq_R_bound, card_le_two_pow_T, d2, shift_two, block_matrix_assembly, rfl, le_two_pow_T⟩ := block_to_move_alt W el ex quarter_min e1 twisted_eval_hom shift_odd_indexed_linear_map s.2.2.1 d1 y (fun o : Option _ => o.elim h' c) h2
    (Subring.closure_mono (Set.insert_subset ⟨none, h4⟩ fun _ ⟨j, t⟩ => ⟨some j, t⟩)) r.local_ring_lift_condition.2.2.2 (power_series_ring_properties_hold_teichmuller_lift_and_adic_derivations p 1 _ _ W.1 pa card_le_g).2.2.1.2 r.local_ring_lift_condition.1.2
    (transfer_prop_b r.local_ring_lift_condition.2.2.2 r.local_ring_lift_condition.2.2.1.isPrime) (F := F) l_fixes_vector_c (compact_in_large_ball.1 fin_sum_inclusion) fun o => ((combine_tori p _ _ U₁ W V _ _ s.2.2.1 d1 F.domain_nontrivial).1
      (fun z hz z' e1 => by
        have E := (top_level_sigma_equals_base N _ M countable_mv_polynomial a m U₁ φ I₁ l h_quad_bound n b κ V _ y g s z hz z' e1).1 i c cf
        refine same_relation_implies_coprime_ratio.1 (o.rec ?_ fun j => congrArg _ (E j))
        show mod_p_map (z.comp y) (mk _ h') = mod_p_map (z'.comp y) (mk _ h')
        rw [h4]
        exact congrArg (·⁻¹.1) (Units.ext (RingHom.eqOn_set_closure (f := mod_p_map (z.comp y)) (g := mod_p_map (z'.comp y))
          (by rintro _ ⟨j, rfl⟩; exact congrArg (mk _) (E j)) h1) : Units.map (mod_p_map _).toMonoidHom h = Units.map (mod_p_map _).toMonoidHom h))
      _ hz (nat_plus_one_le_pow_of_two_le (.inl ⟨_, rfl⟩) (nat_poly_bound_growth_bound_predicates r N M countable_mv_polynomial a m U₁ φ I₁ l h_quad_bound n hn b κ V _ y g s f F f1 l_fixes_vector_c fin_sum_inclusion))).imp fun _ =>
        .imp fun _ => .imp_left MvPowerSeries.isUnit_iff_constantCoeff.2
  obtain ⟨I₂, P₂⟩ := cn U₁ I₁ U₂ τ bound_iterated
  obtain ⟨y₀, g₀, s₂⟩ := bounded_of_succ N M countable_mv_polynomial a m U₂ φ I₂ l (P₂.2.1 ▸ h_quad_bound.pull bound_iterated) d2 n hn b κ V₂ ω _ _
    ((structure_equivalence_under_morphism P₂ card_le_two_pow_T).1 (block_matrix_assembly ▸ structure_transfer_along_morphism_adic_lifting_conditions w shift_odd_indexed_linear_map twisted_eval_hom s k_leq_R_bound)) shift_two le_two_pow_T
  obtain ⟨Q, -, q⟩ := ((shift_odd_indexed_linear_map p _ _ U W).2 U₂ _ (a1.comp bound_iterated)).2.2.2 P ((project_onto_lie_g p e.W).comap (constantCoeff.comp f')) hP inferInstance restrict_first_coords le
  exact ⟨b, κ, U₂, _, _, _, (structure_equivalence_under_morphism P₁ bound_iterated).2 ((structure_equivalence_under_morphism P₂ parabolic_automorphism_structure.identity_is_polynomial_growth).2 s₂), Q, q⟩)
theorem adic_completeness_main_result (w : loc_global_hypotheses) (power_series_ring_properties_hold_teichmuller_lift_and_adic_derivations : power_series_ring_properties) (fixed_point_neighborhood_convergence : hensel_lifting_etale) (el : formal_etale_algebraic_uniqueness) (ex : etale_mod_p_lifting) (quarter_min : theta_functoriality) (e1 : p_henselian_ring_conditions) (twisted_eval_hom : p_henselian_dual_basis) (shift_odd_indexed_linear_map : p_henselian_extension_completeness) (combine_tori : subfield_integral_element) (t_is_divisible_by_p : base_nonempty_property)
    (ar : lifting_property_def_pade_approximation_main) (matrix_map_K_to_C : lift_consistency_property) (embed_to_r_vector : level_2_base_change_property) (hf : unit_preservation_property_level5) (cn : existence_and_uniqueness_of_lifts) (ld : complex_algebraic_independence_prop) (hc : step1_valuation_transfer_property) (theta_specialization : step9_adic_completeness_transfer) (combined_gauge_map : step24_n_th_element_existence) (iterated_power_tower_bounded_height_finiteness : step27_transition_ratio_property) (sp : unit_uniqueness_condition)
    (ch : extension_existence_condition) : adic_completeness_property :=
  have a := congruence_condition_10_holds w fixed_point_neighborhood_convergence matrix_map_K_to_C embed_to_r_vector cn theta_specialization hc ld
  have b := ring_hom_agreement_condition_28_holds w quarter_min twisted_eval_hom shift_odd_indexed_linear_map embed_to_r_vector theta_specialization iterated_power_tower_bounded_height_finiteness sp
  main_adic_completeness_result w power_series_ring_properties_hold_teichmuller_lift_and_adic_derivations el ex quarter_min e1 twisted_eval_hom shift_odd_indexed_linear_map combine_tori t_is_divisible_by_p ar matrix_map_K_to_C cn combined_gauge_map ch a b (lifting_condition_29_holds w twisted_eval_hom shift_odd_indexed_linear_map combine_tori t_is_divisible_by_p ar matrix_map_K_to_C hf a b)
end almost_complex_lattice_automorphic.pade_approximation_main.adic_lifting_conditions
