import Proofs.homogeneous_poly_separation_2
import Proofs.homogeneous_poly_separation_3
import Proofs.dim_interpolation_bound
import Proofs.ackermann_growth_bound_2

set_option autoImplicit false
noncomputable section
namespace diophantine_approximation_bounds_7.factorization_condition_graded_factorization_step
open matrix_quadratic_form_bounds theta_series_lie_algebra.lie_ideal_dimension_bounds MvPolynomial good_triples_height
open approximation_growth_bounds (E symplectic_structure Le approximate_function le_one_of_le_enum E_geq_R_monotone_lower_bound complex_structure_matrix)
open theta_series_lie_algebra.siegel_parabolic_covering (v_subset_x)
open matrix_quadratic_form_bounds.F (theta_specialization)
attribute [local irreducible] approximation_growth_bounds.E fast_growing_bounds_algebraic.A
variable {P κ : Type} [Fintype κ] {j : ℕ} {Y V : Set P} {𝒯 : Finset (Finset κ)} {θ : P → κ → ℂ}

theorem existence_of_homogeneous_vanishing_polynomial (G : theta_series_lie_algebra.composite_prop_bundle) (fx : symplectic_structure) (h_mu_property : ideal_extension_sum) (p1 : linear_recurrence_and_polynomial_bounds.poly_q) (monomial_to_poly : F.presentation_data_descent_data_frobenius_lifting Y θ 𝒯) (hV : F.is_irreducible_component_irreducible_component_dimension_3 Y (theta_specialization θ) V) {R v e w : ℕ}
    (ev : F.dim Y (theta_specialization θ) V = v) (hd : parametric_algebraic_dependence θ v e V) (h_block_diag_support : approximation_growth_bounds.growth_param_conditions R) (hw : Fintype.card κ * (e + 1) ^ (v + 1) + j * v ≤ w)
    (c1 : w + 2 + j * Fintype.card κ ≤ R) (c2 : (e + 1) ^ (v + 1) ≤ R) (abs_le_one_cases : 1 + (v + 1) * e ≤ R) (main_result_step_three : 1 + j ≤ R)
    (cc : Fin (w + 2) → Fin j → κ) : ∃ H : MvPolynomial (Fin (w + 2)) ℤ, H ≠ 0 ∧ bounded_strip_region (E 2 R) H ∧ (∃ k, H.IsHomogeneous k) ∧
      ∀ p ∈ pi_type_subset j V, aeval (nat_poly_bound_growth_bound_predicates θ p ∘ cc) H = 0 := by
  subst ev
  obtain ⟨-, c₀, I, bound_iterated, k_leq_R_bound⟩ := ext_galois_basis G monomial_to_poly hV hd
  obtain ⟨hl_bound, h_exists_13⟩ := exists_shifted monomial_to_poly j
  choose f f1 f2 l_fixes_vector_c using k_leq_R_bound
  choose y hy using f2
  have nd : ∀ c, ∃ Q : MvPolynomial κ ℂ, Q.IsHomogeneous (e + 1) ∧ (∃ T ∈ V, eval (θ T) Q ≠ 0) ∧ ∀ T, eval (θ T) Q ≠ 0 →
      θ T c₀ ≠ 0 ∧ f c (fun o => o.elim (y c none) fun l => F.proportional_entries_from θ c₀ T (I l)) ≠ 0 := fun c => by
    have e1 : ∀ {σ : Type} (g : _ → σ), matrix_entries_are_polynomials_of_degree_le e fun x : σ → ℂ => f c fun o => o.elim (y c none) fun l => x (g l) := fun g => by
      obtain ⟨R, a, b⟩ := (f1 c).sub_2 (fun o => o.elim (.inl (y c none)) fun l => .inr (g l))
      exact ⟨R, a, fun x => (congrArg (f c) (funext fun o => by cases o <;> rfl)).trans (b x)⟩
    obtain ⟨Q, q_bracket_bound, pm_identity⟩ := (e1 I).hom c₀
    obtain ⟨T, t1, t2, sum_bounded_by_next_growth⟩ := bound_iterated _ _ (e1 id) ⟨fun l => y c (some l), fun z => hy c
      ((congrArg (f c) (funext fun o => by cases o <;> rfl)).trans z)⟩
    exact ⟨Q, q_bracket_bound, ⟨T, t1, fun z => sum_bounded_by_next_growth ((pm_identity _).1 z t2)⟩, fun T z => Classical.not_imp.1 fun u => z ((pm_identity _).2 u)⟩
  choose Q q_bracket_bound pm_identity ev_negation_identity using nd
  obtain ⟨s, -, hs⟩ := finite_bounded_integer_polynomial_set (Fin (w + 2)) (E 2 R)
  obtain ⟨p, m, g⟩ := gen h_exists_13 fx (at_shifted_theta_pi_homogeneous_polynomial_separation_and_dimension_bounds_3 monomial_to_poly fun _ => hV)
    (𝒮 := (Set.range fun x : Fin j × κ => Set.univ.pi fun l => {z ∈ Y | l = x.1 → eval (θ z) (Q x.2) = 0}) ∪
      (fun H => {p ∈ pi_type_subset j Y | True → eval (nat_poly_bound_growth_bound_predicates θ p) (rename cc (map (Int.castRingHom ℂ) H)) = 0}) ''
        {H | H ∈ s ∧ ∃ k, H.IsHomogeneous k})
    ((Set.countable_range _).union ((s.countable_toSet.mono fun _ a => a.1).image _)) (by
      rintro _ (⟨x, rfl⟩ | ⟨H, ⟨-, k, h⟩, rfl⟩)
      exacts [at_shifted_theta_pi_homogeneous_polynomial_separation_and_dimension_bounds_2 monomial_to_poly fun l => zero_set_periodic_point_existence θ (q_bracket_bound _) _, zero_set_periodic_point_existence _ (h.map _).rename_isHomogeneous _])
  have def_height_bounds_and_constructions_5 := fun i => v_subset_x hV.1 (m i trivial)
  have nz : ∀ i c, eval (θ (p i)) (Q c) ≠ 0 := fun i c z =>
    let ⟨T, t1, t2⟩ := pm_identity c
    t2 ((g _ (Or.inl ⟨(i, c), rfl⟩) (fun l _ => ⟨def_height_bounds_and_constructions_5 l, fun u => u ▸ z⟩) (a := fun _ => T) (fun _ _ => t1) i trivial).2 rfl)
  have n0 := fun i => (ev_negation_identity c₀ _ (nz i c₀)).1
  obtain ⟨H, h0, h1, h2, h3⟩ := theta_proportionality h_mu_property G.f.nullstellensatz_field p1 h_block_diag_support f1 (fun c => y c none) I hw c1 c2 abs_le_one_cases main_result_step_three (y := fun i => F.proportional_entries_from θ c₀ (p i))
    (fun i c => ⟨l_fixes_vector_c c _ (m i trivial) (n0 i), (ev_negation_identity c _ (nz i c)).2⟩) cc (∏ i, θ (p i) c₀)
  have ev : ∀ q : Fin j → P, eval (nat_poly_bound_growth_bound_predicates θ q) (rename cc (map (Int.castRingHom ℂ) H)) = aeval (nat_poly_bound_growth_bound_predicates θ q ∘ cc) H := fun q =>
    (eval_rename _ _ _).trans (eval_eq_aeval_int _ _)
  refine ⟨H, h0, h1, h2, fun q hq => (ev q).symm.trans ((g _ (Or.inr ⟨H, ⟨hs H h1, h2⟩, rfl⟩)
    ⟨fun i _ => def_height_bounds_and_constructions_5 i, fun _ => (ev p).trans ((congrArg (aeval · H) (funext fun l => ?_)).trans h3)⟩ hq).2 trivial)⟩
  change ∏ i, θ (p i) (cc l i) = (∏ i, θ (p i) c₀) * ∏ i, θ (p i) (cc l i) / θ (p i) c₀
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => (mul_div_cancel₀ _ (n0 i)).symm

theorem index_type_constructor (fx : symplectic_structure) (monomial_to_poly : F.presentation_data_descent_data_frobenius_lifting Y θ 𝒯) {is_toric_image_set exists_bounded_solution_with_divisibility : Set P → Prop} (s1 : F.least_witness_exists Y (theta_specialization θ) is_toric_image_set) (s2 : F.least_witness_exists Y (theta_specialization θ) exists_bounded_solution_with_divisibility)
    {s μ ω ω' : ℕ} {nullstellensatz_hyp derivation_expansion} (h : product_dimension_structure Y θ is_toric_image_set exists_bounded_solution_with_divisibility j s nullstellensatz_hyp derivation_expansion) (hV : F.is_irreducible_component_irreducible_component_dimension_3 Y (theta_specialization θ) V) {Z : Set (Fin j → P)}
    (hj : μ + s < j) (algebraic_extension_formally_etale : diophantine_approximation_bounds_7.finite_bounded_covering (pi_type_subset j Y) (nat_poly_bound_growth_bound_predicates θ) nullstellensatz_hyp ω Z) (l : ω ≤ ω') (c0 : Fintype.card (Fin j → κ) + 2 ≤ ω') (h_linear_comb_preserves : pi_type_subset j V ⊆ Z)
    (single_derivation : ∀ W ⊆ Z, F.is_irreducible_component_irreducible_component_dimension_3 (pi_type_subset j Y) (theta_specialization (nat_poly_bound_growth_bound_predicates θ)) W → F.dim (pi_type_subset j Y) (theta_specialization (nat_poly_bound_growth_bound_predicates θ)) W ≤ μ + j * F.dim Y (theta_specialization θ) V) :
    ∃ Q : MvPolynomial κ ℂ, (∃ k ≤ ω * ω' ^ good_triples_height.A.ceil_t_pow (Fintype.card (Fin j → κ)), Q.IsHomogeneous k) ∧ (∃ p ∈ V, eval (θ p) Q ≠ 0) ∧
      ∀ W, F.is_irreducible_component_irreducible_component_dimension_3 Y (theta_specialization θ) W → W ⊆ V → F.codimension_irreducible_component_dimension_3 Y (theta_specialization θ) is_toric_image_set W < F.codimension_irreducible_component_dimension_3 Y (theta_specialization θ) is_toric_image_set V → ∀ p ∈ W, eval (θ p) Q = 0 := by
  classical
  obtain ⟨one_le_I_one, one_le_two_pow_nat, positive_definite_preserved_by⟩ := algebraic_extension_formally_etale
  obtain ⟨hl_bound, h_exists_13⟩ := exists_shifted monomial_to_poly j
  have no := (fx.dimension_equals_height _ _ _ _ _ h_exists_13).1
  have basis_product := (fx.height_bound_implies_2 _ _ _ (fx.dimension_equals_height _ _ _ _ _ monomial_to_poly).1).2.2.2.1
  have mn' := (fx.height_bound_implies_2 _ _ _ no).2.2.2.1
  have combined_gauge_map : ∀ W, F.is_irreducible_component_irreducible_component_dimension_3 (pi_type_subset j Y) (theta_specialization (nat_poly_bound_growth_bound_predicates θ)) W → ∃ p ∈ W, nullstellensatz_hyp (derivation_expansion p) ∧ W ⊆ derivation_expansion p := fun W u =>
    let ⟨p, a, b⟩ := gen h_exists_13 fx u h.finsupp_of_tuple.1 fun S m => (h.sub S m).1
    have c := (h.finsupp_of_tuple.2 p (v_subset_x u.1 a)).1
    ⟨p, a, c.1, b _ c.1 c.2⟩
  obtain ⟨U, hU⟩ := s2.2 V hV
  obtain ⟨T, hT⟩ := s1.2 U (s2.1 U hU.1.1)
  have complex_coeq_id := at_shifted_theta_pi_homogeneous_polynomial_separation_and_dimension_bounds_3 (j := j) monomial_to_poly fun _ => hV
  obtain ⟨p₀, g1, -, g2⟩ := combined_gauge_map _ complex_coeq_id
  have lo := h.low V U p₀ hV hU (fun i => g1 i trivial) g2
  have ex : ∀ W ∈ one_le_I_one.toFinset.filter fun W => p₀ ∉ W, ∃ (Q : MvPolynomial (Fin j → κ) ℂ) (k : ℕ), k ≤ ω' ^ good_triples_height.A.ceil_t_pow (Fintype.card (Fin j → κ)) ∧
      Q.IsHomogeneous k ∧ eval (nat_poly_bound_growth_bound_predicates θ p₀) Q ≠ 0 ∧ ∀ q ∈ W, eval (nat_poly_bound_growth_bound_predicates θ q) Q = 0 := fun W m => by
    obtain ⟨m1, double_poly_map⟩ := Finset.mem_filter.1 m
    have ad_J_is_idempotent_cubed := one_le_I_one.mem_toFinset.1 m1
    obtain ⟨𝒢, c1, c2⟩ := good_triples_height.A.from_degree_bound fx h_exists_13 ad_J_is_idempotent_cubed.1 c0 (good_triples_height.A.parametric_algebraic_dependence.mono (positive_definite_preserved_by W ad_J_is_idempotent_cubed) l)
    by_contra hc
    exact double_poly_map (c2.superset ⟨v_subset_x complex_coeq_id.1 g1, fun Q hQ => by_contra fun z => let ⟨⟨k, a, b⟩, _⟩ := c1 Q hQ
      hc ⟨Q, k, a, b, z, fun T hT => (c2.subset hT).2 Q hQ⟩⟩)
  choose! Θ k matrix_right_inverse matrix_left_inverse unit_shift_lemma pair_four_eq_neg_2 using ex
  obtain ⟨Q, q_bracket_bound, pm_identity, ev_negation_identity⟩ := dimension_bound_from_vanishing (IsHomogeneous.prod _ Θ k matrix_left_inverse) g1 (by rw [map_prod]; exact Finset.prod_ne_zero_iff.2 unit_shift_lemma)
    (S := {y | ∃ W, (F.is_irreducible_component_irreducible_component_dimension_3 Y (theta_specialization θ) W ∧ W ⊆ V ∧ F.codimension_irreducible_component_dimension_3 Y (theta_specialization θ) is_toric_image_set W < F.codimension_irreducible_component_dimension_3 Y (theta_specialization θ) is_toric_image_set V) ∧ y ∈ W})
    (fun _ ⟨_, a, b⟩ => a.2.1 b) fun τ hτ => by
    choose W hW hτ using fun i => hτ i trivial
    have w_is := at_shifted_theta_pi_homogeneous_polynomial_separation_and_dimension_bounds_3 monomial_to_poly fun i => (hW i).1
    obtain ⟨p, h1, h2, h3⟩ := combined_gauge_map _ w_is
    obtain ⟨W', w_of_WEx_identity, w_of_EE_identity, W_cubed_zero⟩ := exists_intermediate_subspace_bounded_codim fx.height_bound_implies_2 no nullstellensatz_hyp w_is ((Set.pi_mono fun i _ => (hW i).2.1).trans h_linear_comb_preserves)
    have mem_sup_iff_sub_mul : W' ∈ one_le_I_one.toFinset.filter fun W => p₀ ∉ W := Finset.mem_filter.2 ⟨one_le_I_one.mem_toFinset.2 w_of_EE_identity, fun m => by
      choose S hS using fun i => s1.2 _ (hW i).1
      have param_growth := hU.1.2.trans hT.1.2
      obtain ⟨p', r1, r2⟩ := h.up U S p hU.1.1 (fun i => ⟨(hS i).1.1, hU.1.2 ((hW i).2.1 (h1 i trivial)), (hS i).1.2 (h1 i trivial)⟩)
        T hT fun i => (hS i).2 ⟨hT.1.1, (hW i).2.1.trans param_growth⟩
      have minimum_exponential_sum_implies_zero_derivative := (h.finsupp_of_tuple.2 p' fun i _ => (r1 i).1).1
      have e1 := mn' _ _ ((h.finsupp_of_tuple.2 p (v_subset_x w_is.1 h1)).2 ⟨minimum_exponential_sum_implies_zero_derivative.1, membership_via_coordinate_equivalence (h.sub _ minimum_exponential_sum_implies_zero_derivative.1).1 (v_subset_x w_is.1 h1) minimum_exponential_sum_implies_zero_derivative.2 fun i => (r1 i).2⟩)
      have e2 : ∑ i, ((F.dim Y (theta_specialization θ) (S i) : ℤ) + F.dim Y (theta_specialization θ) U - F.dim Y (theta_specialization θ) T) ≤
          ∑ i, ((F.dim Y (theta_specialization θ) (W i) : ℤ) + (F.dim Y (theta_specialization θ) U - F.dim Y (theta_specialization θ) V - 1)) := Finset.sum_le_sum fun i _ => by
        obtain ⟨S', a, b, c⟩ := (codimension_dim_inequality (Y := Y) (𝓕 := theta_specialization θ) (hS i).1.1 (hS i).1.2).2
        have := basis_product _ _ ((hS i).2 ⟨a, b⟩)
        have := (codimension_dim_inequality (Y := Y) (𝓕 := theta_specialization θ) hT.1.1 param_growth).1
        have := (hW i).2.2
        omega
      rw [Finset.sum_add_distrib (f := fun i => (F.dim Y (theta_specialization θ) (W i) : ℤ)), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Nat.cast_sum, mul_sub, mul_sub, mul_one, ← Nat.cast_mul, ← Nat.cast_mul] at e2
      have g_inverse_lipschitz := dim_lower_bound_pi_product monomial_to_poly fx _ W (fun i => (hW i).1) le_rfl
      have eventually_property_c_at_top := (codimension_dim_inequality (Y := pi_type_subset j Y) (𝓕 := theta_specialization (nat_poly_bound_growth_bound_predicates θ)) h2 h3).1
      obtain ⟨q, -, a, b⟩ := combined_gauge_map _ w_of_EE_identity.1
      obtain ⟨S', a', b', bounded_height_and_index_main_implication⟩ := (codimension_dim_inequality (Y := pi_type_subset j Y) (𝓕 := theta_specialization (nat_poly_bound_growth_bound_predicates θ)) a b).2
      have nonzero_weight_existence_main_implication_chains_2 := lo.trans (mn' _ _ ((h.finsupp_of_tuple.2 p₀ (v_subset_x complex_coeq_id.1 g1)).2 ⟨a', b' m⟩))
      have h_weight_2 := single_derivation W' w_of_EE_identity.2.1 w_of_EE_identity.1
      have opaque_ten_hypothesis_implication_chain := (Nat.cast_le.2 e1).trans (r2.trans (add_le_add le_rfl e2))
      omega⟩
    rw [map_prod]
    exact Finset.prod_eq_zero mem_sup_iff_sub_mul (pair_four_eq_neg_2 W' mem_sup_iff_sub_mul _ (w_of_WEx_identity fun i _ => hτ i))
  refine ⟨Q, ⟨_, (Finset.sum_le_card_nsmul _ _ _ matrix_right_inverse).trans (Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans ?_)), q_bracket_bound⟩, pm_identity,
    fun W a b c y m => ev_negation_identity y ⟨W, ⟨a, b, c⟩, m⟩⟩
  rwa [Set.ncard_eq_toFinset_card _ one_le_I_one] at one_le_two_pow_nat

theorem E_one_le_A_one {k R : ℕ} (b : approximation_growth_bounds.growth_param_conditions R) (l : k ≤ 999 := by norm_num) : E k R ≤ fast_growing_bounds_algebraic.A 3 R :=
  have : 65536 ≤ R := b
  (ekR_bound_by_ackermann6 (by omega) (by omega)).trans ((show ack 6 R = fast_growing_bounds_algebraic.A 1 R by unfold fast_growing_bounds_algebraic.A; rfl).le.trans (ackermann_level_ordering (by norm_num) R))

theorem main_result_homogeneous_polynomial_nonvanishing (G : theta_series_lie_algebra.composite_prop_bundle) (fx : symplectic_structure) (h_mu_property : ideal_extension_sum) (p1 : linear_recurrence_and_polynomial_bounds.poly_q) (p2 : linear_recurrence_and_polynomial_bounds.lie_adjoint_and_bilinear_forms) : degree_growth_transfer := by
  intro P κ _ Y θ 𝒯 is_toric_image_set exists_bounded_solution_with_divisibility b c monomial_to_poly s1 s2 _ hb hn _ H d V hV hd
  have B : approximation_growth_bounds.growth_param_conditions (d + b) := le_trans hb le_add_self
  have a1 : ∀ {k}, Le k (d + b) (Fintype.card κ) := Le.le_of_le_R (hn.trans le_add_self)
  have a2 : ∀ {k}, Le k (d + b) (F.dim Y (theta_specialization θ) V) := Le.le_of_le_R (((ext_galois_basis G monomial_to_poly hV hd).1.trans hn).trans le_add_self)
  have a3 : ∀ {k}, Le k (d + b) d := Le.le_of_le_R le_self_add
  generalize ev : F.dim Y (theta_specialization θ) V = v at hd a2
  have a_le_t_minus_invR_times_J_with_Q : Le 3 (d + b) ((d + 1) ^ (v + 1)) := (a3.add Le.rational_num_bound).pow (a2.add Le.rational_num_bound)
  obtain ⟨μ, hμ⟩ : ∃ μ, Fintype.card κ * (d + 1) ^ (v + 1) = μ := ⟨_, rfl⟩
  have ackermann_bound_by_A : Le 4 (d + b) μ := hμ ▸ a1.mul a_le_t_minus_invR_times_J_with_Q
  obtain ⟨j, hj⟩ : ∃ j, μ + b + 1 = j := ⟨_, rfl⟩
  have iterate_ack_four_le_ack_six : Le 6 (d + b) j := hj ▸ (ackermann_bound_by_A.add (Le.le_of_le_R le_add_self)).add Le.rational_num_bound
  have a7 : Le 9 (d + b) (μ + j * v + 2) := Le.add (Le.add ackermann_bound_by_A.mono (iterate_ack_four_le_ack_six.mul a2)) Le.rational_num_bound
  have iterated_ackermann_bound_galois_descent_iterated_bounds : Fintype.card (Fin j → κ) ≤ E 1 (d + b) := le_one_of_le_enum B (by simpa using (a1.pow iterate_ack_four_le_ack_six).mono (k := 99))
  choose Φ f_i_nonzero f1 f2 l_fixes_vector_c using existence_of_homogeneous_vanishing_polynomial (j := j) (w := μ + j * v) G fx h_mu_property p1 monomial_to_poly hV ev hd (B.E 1) (hμ ▸ le_rfl)
    (le_one_of_le_enum B (Le.add a7.mono (Le.mul iterate_ack_four_le_ack_six.mono a1))) (le_one_of_le_enum B a_le_t_minus_invR_times_J_with_Q.mono) (le_one_of_le_enum B (Le.add Le.rational_num_bound (Le.mul (Le.add a2 Le.rational_num_bound) a3)))
    (le_one_of_le_enum B (Le.add Le.rational_num_bound iterate_ack_four_le_ack_six.mono))
  rw [show E 2 (E 1 (d + b)) = E 3 (d + b) from approximation_growth_bounds.E_add_cancel 2 1 _] at f1
  obtain ⟨nullstellensatz_hyp, derivation_expansion, h, algebraic_extension_formally_etale⟩ := H (fast_growing_bounds_algebraic.A 3 (d + b)) j ((le_one_of_le_enum B iterate_ack_four_le_ack_six.mono).trans (E_one_le_A_one B))
  obtain ⟨hl_bound, h_exists_13⟩ := exists_shifted monomial_to_poly j
  replace algebraic_extension_formally_etale := algebraic_extension_formally_etale (Set.range fun cc => rename (Sum.inr ∘ cc) (Φ cc)) (by
    rintro _ ⟨cc, rfl⟩
    refine ⟨fun t ρ r1 r2 => ?_, (f2 cc).imp fun k u => ?_⟩
    · rw [aeval_rename]
      refine (p2 _ _ _ (2 ^ E 3 (d + b)) (f1 cc).1 (fun m => by exact_mod_cast (f1 cc).2 m) _ ρ r1 fun i => r2 _).trans
        (mul_le_mul ?_ (pow_le_pow_right₀ r1 (E_one_le_A_one B)) (by positivity) (by positivity))
      have : (E 3 (d + b) + 1) ^ (μ + j * v + 2) * 2 ^ E 3 (d + b) ≤ 2 ^ fast_growing_bounds_algebraic.A 3 (d + b) := ((approximate_function (k := 3) B (Le.mul (Le.pow
        (Le.add (Le.le_of_le_R le_rfl) Le.rational_num_bound) (Le.le_of_le_R (approximation_growth_bounds.up (le_one_of_le_enum B a7.mono)))) (Le.pow Le.rational_num_bound (Le.le_of_le_R le_rfl)))).trans
        (E_one_le_A_one B)).trans Nat.lt_two_pow_self.le
      rw [Fintype.card_fin]
      exact_mod_cast this
    · rw [show (Sum.elim (fun _ => 0) fun _ => 1 : Fin 0 ⊕ (Fin j → κ) → ℕ) = 1 from funext (by rintro (i | i); exacts [i.elim0, rfl])]
      exact u.rename_isHomogeneous)
  beta_reduce
  generalize c (fast_growing_bounds_algebraic.A 3 (d + b)) = ω at algebraic_extension_formally_etale ⊢
  have l : d + b ≤ ω + d + b := by omega
  have B' := B.mono l
  have a_9_le_g_r := iterated_ackermann_bound_galois_descent_iterated_bounds.trans (approximation_growth_bounds.E_monotone 1 l)
  have a0 : ω ≤ E 1 (ω + d + b) := approximation_growth_bounds.le_R_implies_le_E 1 (by omega)
  have key := index_type_constructor (μ := μ) fx monomial_to_poly s1 s2 h hV (by omega) algebraic_extension_formally_etale (a0.trans le_self_add) (Nat.add_le_add_right a_9_le_g_r 2)
  rw [ev] at key
  obtain ⟨Q, ⟨k, q0, q_bracket_bound⟩, pm_identity⟩ := key (fun p m => ⟨v_subset_x (at_shifted_theta_pi_homogeneous_polynomial_separation_and_dimension_bounds_3 monomial_to_poly fun _ => hV).1 m, by
      rintro _ ⟨cc, rfl⟩
      rw [aeval_rename]
      exact l_fixes_vector_c cc p m⟩) fun W u w => dim_bound_for_special_set h_exists_13 fx w fun cc =>
    ⟨map (Int.castRingHom ℂ) (Φ cc), fun z => f_i_nonzero cc (map_injective _ Int.cast_injective (z.trans (map_zero _).symm)),
      (f2 cc).imp fun _ a => a.map _, fun p m => (eval_eq_aeval_int _ _).trans (by
        have := (u m).2 _ ⟨cc, rfl⟩
        rw [aeval_rename] at this
        exact this)⟩
  exact ⟨Q, ⟨⟨k, q0.trans ((approximate_function (k := 1) B' (Le.mul (Le.le_of_le_R a0) (Le.pow (Le.add (Le.le_of_le_R le_rfl) Le.rational_num_bound) (Le.mul (Le.pow Le.rational_num_bound
    (Le.mul (Le.add (Le.le_of_le_R a_9_le_g_r) Le.rational_num_bound) (Le.add (Le.le_of_le_R a_9_le_g_r) Le.rational_num_bound))) (Le.pow (Le.add (Le.le_of_le_R a_9_le_g_r) Le.rational_num_bound) Le.rational_num_bound))))).trans
    (E_one_le_A_one (k := 1 + 1) B' (by norm_num))), q_bracket_bound⟩, fun _ => trivial⟩, pm_identity⟩
end diophantine_approximation_bounds_7.factorization_condition_graded_factorization_step
