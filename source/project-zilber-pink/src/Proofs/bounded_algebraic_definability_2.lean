import Proofs.theta_covering_conditions
import Proofs.lie_algebra_group_action_2
import Proofs.iterate_ackermann_bounds
import Proofs.valuation_rank_monotone

set_option autoImplicit false
noncomputable section
namespace diophantine_approximation_bounds_7.Q
open Matrix almost_complex_lattice_automorphic automorphic_transfer_framework automorphic_transfer_framework.augmented_filter_structure Set MvPolynomial diophantine_approximation_bounds_7.ackermann_dominating_class
open theta_series_lie_algebra.siegel_parabolic_covering (v_subset_x F_equivalence_transfer frac_ring_poly_reflexive separation_sufficient_condition separation_elimination)
open fast_growing_bounds_algebraic.B.rational_polynomial_bounds (polynomial_nat_bounded_by_power lift_map_ring_equiv_compat)
open fast_growing_bounds_algebraic (growth_param_conditions A fast_growing_structure complex_invariance)
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds)
open matrix_quadratic_form_bounds.F (theta_specialization)
open approximation_growth_bounds (E)
theorem bound_A_monotone (k R : ℕ) : R ≤ A k R := ackermann_level_ordering (m := 0) k.zero_le R
attribute [local irreducible] approximation_growth_bounds.E fast_growing_bounds_algebraic.A
section
variable {n R R' : ℕ} {D : theta_structure_torus_fourier_theta_series n} {μ₀ : vec_2 n ℂ} {Γ : Subgroup (gl_int n)} {P κ : Type} [Fintype κ] {X Z : Set P} {Θ : P → κ → ℂ}
  {𝒯 : Finset (Finset κ)} {is_toric_image_set : Set P → Prop} {σ : vec_2 n ℂ → P}
theorem valuation_compatibility_lift (fx : approximation_growth_bounds.symplectic_structure) (embed_to_r_vector : separation_and_eigenvalue_conditions) (p : μ₀ ∈ automorphic_transfer_framework.special_mu_set D) (a : automorphic_transfer_framework.galois_scheme_definitions D μ₀ Γ) (product_height : matrix_quadratic_form_bounds.F.presentation_data_descent_data_frobenius_lifting X Θ 𝒯) (s0 : matrix_quadratic_form_bounds.F.least_witness_exists X (theta_specialization Θ) is_toric_image_set)
    (mp : compatible_embedding_structure D μ₀ Γ X Θ is_toric_image_set σ) {c} (bounded_of_succ : is_clearable_by_scaling D μ₀ Γ X Θ σ c) (up : p_adic_field_data D μ₀ Γ X Θ σ c) :
    ∀ V, matrix_quadratic_form_bounds.F.ring_like_structure_on_relation (automorphic_transfer_framework.affine_set D.bot_2 μ₀) (automorphic_transfer_framework.eval_family_on_support D.bot_2 μ₀ Γ) V → matrix_quadratic_form_bounds.F.ring_like_structure_on_relation X (theta_specialization Θ) (theta_image_set X Θ σ V) ∧
      polynomial_nat_bounded_by_power (automorphic_transfer_framework.affine_set D.bot_2 μ₀) σ (theta_image_set X Θ σ V) = V ∧ ∀ W, good_pair_relation D.bot_2 μ₀ Γ V W →
        ∃ W', matrix_quadratic_form_bounds.F.is_maximal_irreducible_in X (theta_specialization Θ) is_toric_image_set (theta_image_set X Θ σ V) W' ∧ polynomial_nat_bounded_by_power (automorphic_transfer_framework.affine_set D.bot_2 μ₀) σ W' = W := by
  have no := (fx.dimension_equals_height _ _ _ _ _ product_height).1
  have hl := fun W h => (((embed_to_r_vector _ D.bot_2 μ₀ p Γ a).1 W).1 h).2
  have key : ∀ W ⊆ automorphic_transfer_framework.affine_set D.bot_2 μ₀, theta_series_lie_algebra.relation_image_theta_series_lie_algebra (Eqv D.bot_2 Γ) W ⊆ W → polynomial_nat_bounded_by_power (automorphic_transfer_framework.affine_set D.bot_2 μ₀) σ (theta_image_set X Θ σ W) = W := fun W s h =>
    Subset.antisymm (fun x ⟨u, _, y, v, q⟩ => h ⟨y, v, equiv_iff_group_action_lie_algebra_and_group_action.2 ((mp.sep y (s v) x u).1 q)⟩)
      fun x u => ⟨s u, mp.mem (s u), x, u, frac_ring_poly_reflexive _⟩
  have period_domain_implies_product_expansion := fun W h => key W (v_subset_x h) (hl W h).le
  have variable_in_iterated_poly_has_degree_one : involutive_structure D.bot_2 μ₀ Γ 0 (automorphic_transfer_framework.affine_set D.bot_2 μ₀) := ⟨∅, empty_subset _, by simp⟩
  have sp : ∀ S, automorphic_transfer_framework.schneider_transcendence_height D.bot_2 μ₀ Γ S → S ⊆ automorphic_transfer_framework.affine_set D.bot_2 μ₀ ∧ polynomial_nat_bounded_by_power (automorphic_transfer_framework.affine_set D.bot_2 μ₀) σ (theta_image_set X Θ σ S) = S := by
    rintro _ ⟨U, -, -, -, rfl⟩
    have s : theta_series_lie_algebra.relation_image_theta_series_lie_algebra (Eqv D.bot_2 Γ) (automorphic_transfer_framework.h_omega_set D.bot_2 μ₀ U) ⊆ automorphic_transfer_framework.affine_set D.bot_2 μ₀ := fun x ⟨y, v, q⟩ => (hl _ (from_lie_algebra_and_group_action variable_in_iterated_poly_has_degree_one)).le ⟨y, v.1, q⟩
    refine ⟨s, key _ s fun x ⟨y, ⟨z, v, q⟩, q'⟩ => ⟨z, v, ?_⟩⟩
    obtain ⟨γ, u, rfl⟩ := equiv_iff_group_action_lie_algebra_and_group_action.1 q
    obtain ⟨γ', u', rfl⟩ := equiv_iff_group_action_lie_algebra_and_group_action.1 q'
    exact equiv_iff_group_action_lie_algebra_and_group_action.2 ⟨γ' * γ, mul_mem u' u, (automorphic_transfer_framework.good_tuple_structure_polynomial_representation_and_determinant_solvers.ac_mul _ _ _).symm⟩
  have sc : ∀ Y, matrix_quadratic_form_bounds.F.ring_like_structure_on_relation (automorphic_transfer_framework.affine_set D.bot_2 μ₀) (automorphic_transfer_framework.eval_family_on_support D.bot_2 μ₀ Γ) Y → matrix_quadratic_form_bounds.F.ring_like_structure_on_relation X (theta_specialization Θ) (theta_image_set X Θ σ Y) := fun Y y =>
    separation_sufficient_condition (fun _ h => h.1) fun q u n => by
      by_cases s : q ∈ theta_image_set X Θ σ (automorphic_transfer_framework.affine_set D.bot_2 μ₀)
      · obtain ⟨-, x, v, w⟩ := s
        obtain ⟨F, f, f1, f2⟩ := separation_elimination y v fun h => n ⟨u, x, h, w⟩
        obtain ⟨δ, f'⟩ := exists_delta_membership_lie_algebra_and_group_action f
        have k : involutive_structure D.bot_2 μ₀ Γ δ _ := ⟨{F}, singleton_subset_iff.2 f', rfl⟩
        have c := restrict_field_and_universe (bounded_of_succ _ _ k)
        have o : Y ⊆ {p ∈ automorphic_transfer_framework.affine_set D.bot_2 μ₀ | ∀ f ∈ ({F} : Set _), f p = 0} := fun z i => ⟨v_subset_x y i, by rintro _ rfl; exact f1 z i⟩
        exact (separation_elimination c u fun h => f2 (((period_domain_implies_product_expansion _ (from_lie_algebra_and_group_action k)).le ⟨v, (F_equivalence_transfer c (mp.mem v) u w).1 h⟩).2 F rfl)).imp fun G g =>
          ⟨g.1, fun t h => g.2.1 t (units_map_matrix o h), g.2.2⟩
      · exact (separation_elimination (restrict_field_and_universe (bounded_of_succ _ _ variable_in_iterated_poly_has_degree_one)) u s).imp fun G g => ⟨g.1, fun t h => g.2.1 t (units_map_matrix (v_subset_x y) h), g.2.2⟩
  have downward_map : ∀ Z, matrix_quadratic_form_bounds.F.ring_like_structure_on_relation X (theta_specialization Θ) Z → ∃ δ, involutive_structure D.bot_2 μ₀ Γ δ (polynomial_nat_bounded_by_power (automorphic_transfer_framework.affine_set D.bot_2 μ₀) σ Z) := fun Z z =>
    (implies_irreducible_set_rank_bounds no z).elim fun _ k => ⟨_, up _ _ k⟩
  intro V v
  have i := lift_map_ring_equiv_compat (X := automorphic_transfer_framework.affine_set D.bot_2 μ₀) (τ := σ) (compatible_subring_structure := matrix_quadratic_form_bounds.F.ring_like_structure_on_relation (automorphic_transfer_framework.affine_set D.bot_2 μ₀) (automorphic_transfer_framework.eval_family_on_support D.bot_2 μ₀ Γ))
    (multiplicative_submultiplicative := automorphic_transfer_framework.schneider_transcendence_height D.bot_2 μ₀ Γ) (ring_like_rel := matrix_quadratic_form_bounds.F.ring_like_structure_on_relation X (theta_specialization Θ)) (h_integral_nullstellensatz := is_toric_image_set) (S := theta_image_set X Θ σ (automorphic_transfer_framework.affine_set D.bot_2 μ₀))
    (fun Z z => (downward_map Z z).elim fun _ => from_lie_algebra_and_group_action) (fun Y y => ⟨_, sc Y y, units_map_matrix (v_subset_x y), period_domain_implies_product_expansion Y y⟩)
    (fun Z Z' z z' s h q u => let ⟨t, x, v, w⟩ := s u
      (F_equivalence_transfer z' (mp.mem v) t w).2 (h ⟨v, (F_equivalence_transfer z (mp.mem v) t w).1 u⟩).2) no.empty no.union
    (fun Y => ⟨fun y => ⟨_, mp.main_existence_with_rank.1 Y y, units_map_matrix (sp Y y).1, (sp Y y).2.symm⟩, fun ⟨T, t1, t2, e⟩ => by
      obtain ⟨S, s, rfl⟩ := mp.main_existence_with_rank.2 T t2 t1
      rwa [e, (sp S s).2]⟩)
    (mp.main_existence_with_rank.1 _ ⟨⊤, fun _ _ _ _ => trivial, le_top, ⟨μ₀, top_level_sigma_equals_base.ge (mem_connectedComponentIn p)⟩, by rw [top_level_sigma_equals_base, hl _ (from_lie_algebra_and_group_action variable_in_iterated_poly_has_degree_one)]⟩)
    (fun T t => (s0.1 T t).1) s0.2 (fx.height_bound_implies_2 _ _ _ no).2.2.2.1 (sc V v) (units_map_matrix (v_subset_x v))
  rw [period_domain_implies_product_expansion V v] at i
  exact ⟨sc V v, period_domain_implies_product_expansion V v, fun W w => i w⟩
theorem relation_S_monotone_in_radius {S : (κ → ℂ) → Prop} (h : complex_invariance R S) (l : R ≤ R') : complex_invariance R' S := fun w x w' x' e => h w x w' x' fun P Q u v =>
  e P Q ⟨u.1.trans l, fun m => integral_element_ring_monotone (u.2 m) l⟩ ⟨v.1.trans l, fun m => integral_element_ring_monotone (v.2 m) l⟩
omit [Fintype κ] in
theorem spectral_gap_data.up {f : MvPolynomial κ ℤ} (h : spectral_gap_data R f) (l : R ≤ R') : spectral_gap_data R' f := ⟨h.1.trans l, fun m => (h.2 m).trans (Int.ofNat_le.2 l)⟩
theorem polynomial_data_structure.up {η : ℂ} (h : polynomial_data_structure R η) (l : R ≤ R') : polynomial_data_structure R' η := h.imp fun _ u => ⟨u.1, u.2.1.up l, u.2.2⟩
omit [Fintype κ] in
theorem combinatorial_result_from_approximation_transfer {x y z : κ → ℂ} (h : valid_params_probabilistic_independence_bounds x y) (h' : valid_params_probabilistic_independence_bounds y z) : valid_params_probabilistic_independence_bounds x z := by
  obtain ⟨s, s0, rfl⟩ := h
  obtain ⟨t, t0, rfl⟩ := h'
  exact ⟨t * s, mul_ne_zero t0 s0, smul_smul _ _ _⟩
omit [Fintype κ] in
theorem membership_via_evaluation (z : matrix_quadratic_form_bounds.F.ring_like_structure_on_relation X (theta_specialization Θ) Z) {p x} (m : p ∈ X) (e : valid_params_probabilistic_independence_bounds (Θ p) x)
    (h : ∀ f : MvPolynomial κ ℂ, (∀ y, (∃ q ∈ Z, valid_params_probabilistic_independence_bounds (Θ q) y) → eval y f = 0) → eval x f = 0) : p ∈ Z := by_contra fun u => by
  obtain ⟨_, ⟨k, f, hk, -, rfl⟩, f1, f2⟩ := separation_elimination z m u
  exact f2 ((good_triples_height.P.homogeneous_eval_vanishing_equiv_lie_module_parameters hk e).1 (h f fun y ⟨q, v, w⟩ => (good_triples_height.P.homogeneous_eval_vanishing_equiv_lie_module_parameters hk w).2 (f1 q v)))
theorem bound_witness (cast_vec_int_to_rat : hilbert_irreducibility_condition) (b : growth_param_conditions R) (k : Fintype.card κ ≤ R) (m : MapsTo σ (automorphic_transfer_framework.affine_set D μ₀) X) (z : matrix_quadratic_form_bounds.F.ring_like_structure_on_relation X (theta_specialization Θ) Z) (d : local_chart_structure_nonvanishing_interpolation Θ R Z)
    (l : A 20 R ≤ R') : polynomially_definable_set D μ₀ (fun μ => Θ (σ μ)) R' (polynomial_nat_bounded_by_power (automorphic_transfer_framework.affine_set D μ₀) σ Z) := by
  obtain ⟨η, a, 𝓔, e1, e2⟩ := (cast_vec_int_to_rat κ R b k).2 _ d
  refine ⟨η, a.up l, 𝓔, fun f u => (e1 f u).up l, Set.ext fun μ => and_congr_right fun u => ⟨?_, fun h => ?_⟩⟩
  · rintro h f v x ⟨_, rfl, w⟩
    exact (e2 x).2 (fun f t => t x ⟨_, h, w⟩) f v
  · exact membership_via_evaluation z (m u) (frac_ring_poly_reflexive _) ((e2 _).1 fun f v => h f v _ ⟨μ, rfl, frac_ring_poly_reflexive _⟩)
theorem property_downward (cast_vec_int_to_rat : hilbert_irreducibility_condition) (b : growth_param_conditions R) (k : Fintype.card κ ≤ R) (d : local_chart_structure_nonvanishing_interpolation Θ R (theta_image_set X Θ σ (automorphic_transfer_framework.affine_set D μ₀))) {V}
    (v : polynomially_definable_set D μ₀ (fun μ => Θ (σ μ)) R' V) (l : R' ≤ R) : local_chart_structure_nonvanishing_interpolation Θ (A 9 R) (theta_image_set X Θ σ V) := by
  obtain ⟨η, a, 𝓔, e1, rfl⟩ := v
  rintro w x w' x' e ⟨p, ⟨m, μ, u, q⟩, t⟩
  obtain ⟨p', ⟨m', ν, u', q'⟩, t'⟩ := relation_S_monotone_in_radius d (bound_A_monotone 9 R) w x w' x' e ⟨p, ⟨m, μ, u.1, q⟩, t⟩
  have := (cast_vec_int_to_rat κ R b k).1 η 𝓔 (a.up l) (fun f u => (e1 f u).up l) w x w' x' e fun f i s s0 =>
    u.2 f i _ ⟨μ, rfl, combinatorial_result_from_approximation_transfer (combinatorial_result_from_approximation_transfer q t) ⟨s, s0, rfl⟩⟩
  refine ⟨p', ⟨m', ν, ⟨u', ?_⟩, q'⟩, t'⟩
  rintro f i _ ⟨_, rfl, s, s0, rfl⟩
  obtain ⟨s', s1, rfl⟩ := combinatorial_result_from_approximation_transfer q' t'
  have := this f i (s * s'⁻¹) (mul_ne_zero s0 (inv_ne_zero s1))
  rwa [mul_smul, inv_smul_smul₀ s1] at this
theorem exists_nonindep_polynomial (cast_vec_int_to_rat : hilbert_irreducibility_condition) (b : growth_param_conditions R) (k : Fintype.card κ + 1 ≤ R) (m : MapsTo σ (automorphic_transfer_framework.affine_set D μ₀) X) (product_height : matrix_quadratic_form_bounds.F.presentation_data_descent_data_frobenius_lifting X Θ 𝒯)
    (z : matrix_quadratic_form_bounds.F.ring_like_structure_on_relation X (theta_specialization Θ) (theta_image_set X Θ σ (automorphic_transfer_framework.affine_set D μ₀))) (d : local_chart_structure_nonvanishing_interpolation Θ R (theta_image_set X Θ σ (automorphic_transfer_framework.affine_set D μ₀))) (l : A 20 R ≤ R') :
    ∃ ζ, polynomial_data_structure R' ζ ∧ ∃ 𝓔 𝓧 : Set (MvPolynomial (Option κ) ℤ), (∀ P ∈ 𝓔 ∪ 𝓧, spectral_gap_data R' P) ∧ span_membership_set (fun μ => Θ (σ μ)) (automorphic_transfer_framework.affine_set D μ₀) =
      {x | (∀ P ∈ 𝓔, aeval (fun o => o.elim ζ x) P = 0) ∧ ∃ P ∈ 𝓧, aeval (fun o => o.elim ζ x) P ≠ 0} := by
  classical
  obtain ⟨η, a, 𝓔, e1, e2⟩ := (cast_vec_int_to_rat κ R b (by omega)).2 _ d
  have ev : ∀ (x : κ → ℂ) i (T : Finset κ), aeval (fun o : Option κ => o.elim η x)
      (MvPolynomial.X (some i) * ∏ j ∈ T, MvPolynomial.X (some j) : MvPolynomial (Option κ) ℤ) = x i * ∏ j ∈ T, x j := fun x i T => by simp
  refine ⟨η, a.up l, 𝓔, {f | ∃ i, ∃ T ∈ 𝒯, f = MvPolynomial.X (some i) * ∏ j ∈ T, MvPolynomial.X (some j)}, ?_, Set.ext fun x => ⟨?_, ?_⟩⟩
  · rintro f (u | ⟨i, T, -, rfl⟩)
    · exact (e1 f u).up l
    refine spectral_gap_data.up (R := Fintype.card κ + 1) ⟨(totalDegree_mul _ _).trans ?_, fun m => ?_⟩ (k.trans ((bound_A_monotone 20 R).trans l))
    · have := totalDegree_finset_prod (R := ℤ) T fun j => MvPolynomial.X (some j)
      simp only [totalDegree_X, Finset.sum_const, smul_eq_mul, mul_one] at this ⊢
      have := T.card_le_univ
      omega
    · simp only [MvPolynomial.X]
      rw [← monomial_sum_one, monomial_mul, coeff_monomial]
      split_ifs <;> simp <;> positivity
  · rintro ⟨μ, u, s, s0, rfl⟩
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (product_height.ne _ (m u))
    obtain ⟨T, t1, t2⟩ := product_height.Z_F_family _ (m u)
    refine ⟨(e2 _).2 fun f t => t _ ⟨_, ⟨m u, μ, u, frac_ring_poly_reflexive _⟩, s, s0, rfl⟩, _, ⟨i, T, t1, rfl⟩, ?_⟩
    rw [ev]
    exact mul_ne_zero (mul_ne_zero s0 hi) (Finset.prod_ne_zero_iff.2 fun j v => mul_ne_zero s0 (Finset.prod_ne_zero_iff.1 t2 j v))
  · rintro ⟨h, _, ⟨i, T, t, rfl⟩, u⟩
    rw [ev, mul_ne_zero_iff] at u
    obtain ⟨p, v, w⟩ := product_height.image x (Function.ne_iff.2 ⟨i, u.1⟩) ⟨T, t, u.2⟩ fun k f hk o =>
      (e2 x).1 h f fun y ⟨q, v, w⟩ => (good_triples_height.P.homogeneous_eval_vanishing_equiv_lie_module_parameters hk w).2 (o q v.1)
    obtain ⟨-, μ, m', q⟩ := membership_via_evaluation z v w ((e2 x).1 h)
    exact ⟨μ, m', combinatorial_result_from_approximation_transfer q w⟩
end
theorem extract_solution_from_related_config {F : ℕ → ℕ} (g : fast_growing_structure F) (hF : ∀ R, growth_param_conditions R → F R ≤ ack 23 R) {s Q : ℕ} (h : Q ≤ F^[12] (s + 65536)) (δ : ℕ) :
    F^[9] (δ + Q) ≤ entropy_bound_function (δ + s) := by
  have t : δ + s + 65536 + (9 + 13) ≤ ack 26 (δ + s) := by
    refine le_trans ?_ (lie_submodule_bounds.ack_monotone_add 3 (δ + s) 23)
    have := Nat.lt_two_pow_self (n := δ + s)
    rw [ack_three, add_assoc (δ + s) 23 3, pow_add]
    omega
  refine le_trans ?_ (((lie_submodule_bounds.fin g hF (Nat.le_add_left _ (δ + s)) (9 + 13)).trans (ack_le_ack (by norm_num) t)).trans (ack_succ_succ 25 _).ge)
  rw [Function.iterate_add_apply]
  exact g.mono.iterate 9 (lie_submodule_bounds.L.ad g (x := δ + s + 65536) (i := 0) (j := 12) (show δ ≤ δ + s + 65536 by omega)
    (h.trans (g.mono.iterate 12 (by omega))))

def embedding_property (F : ℕ → ℕ) : Prop := uniform_property_wrapper fun _ D μ₀ => ∀ R N, growth_param_conditions R → choice_admissibility D R → 0 < N → N ≤ R → ∃ (g r : ℕ) (B : augmented_filter_structure g) (𝔲 : theta_series_lie_algebra.Sub r)
  (e : embedding_data_automorphic_transfer_framework D μ₀ r B 𝔲), good_parameters_condition e (F R) ∧ ∀ M Λ, good_triples_height.OpSubgroupStructure 9 g M → (F R).factorial ∣ M → e.arithmetic_group_condition_automorphic_transfer_framework M Λ → ∀ γ ∈ Λ, ∀ i j, (N : ℤ) ∣ (γ.1 - 1) i j
theorem main_result_bounded_algebraic_definability (fx : approximation_growth_bounds.symplectic_structure) (embed_to_r_vector : separation_and_eigenvalue_conditions) (l1 : dimension_and_lattice_properties) (h_dim_eval : weight_inclusion) (cast_vec_int_to_rat : hilbert_irreducibility_condition) (opt : minimal_prime_finite) (lm : good_params_for_seven_diophantine_approximation_bounds_8) (auxiliary_result : period_map_analyticity) {F : ℕ → ℕ} {S : zeta_measure_structure} (to_onnf_abbrev : fast_growing_structure F)
    (hF : ∀ R, growth_param_conditions R → F R ≤ ack 23 R) (nm : fast_growing_bounds_algebraic.uniform_filtration_lift_structure F S) (emb : embedding_property F) (grp : factorial_divisibility_condition F) (from_a : bounded_growth_condition_diophantine_approximation_bounds_8 F S) (hx : evaluation_structure_derivation_wronskian_galois_invariance F S) (rat : cross_domain_galois_bound F S)
    (growth_bound_from_function : lie_ideal_nilpotent_extension F) : measure_minkowski_constructions := fun n D μ₀ N s h₀ h₁ triangular_action_conditions galois_height_and_weighted_combinations => by
  have lt := F_strictly_exceeds_identity to_onnf_abbrev
  obtain ⟨g, r, B, 𝔲, e, s1, tag_of⟩ := emb n D μ₀ h₀ (s + 65536) N (Nat.le_add_left _ _) (lie_submodule_bounds.property_R_monotone h₁ (Nat.le_add_right _ _)) triangular_action_conditions (by omega)
  have height_zero_real := (lt (s + 65536)).le
  generalize hR : F (s + 65536) = R at s1 height_zero_real tag_of
  obtain ⟨M, hM⟩ : ∃ M, M = N * (E 9 (g + 65536) + F R).factorial := ⟨_, rfl⟩
  have m0 : 0 < M := (Nat.mul_pos triangular_action_conditions (Nat.factorial_pos _)).trans_eq hM.symm
  have lv : ∀ k ≤ 9, good_triples_height.OpSubgroupStructure k g M := fun k l => ⟨m0,
    ((Nat.factorial_dvd_factorial ((approximation_growth_bounds.E_mono_left l _).trans (Nat.le_add_right _ _))).mul_left N).trans hM.symm.dvd⟩
  have galois_gl_finite_fiber_3 := lv 9 le_rfl
  have ad_J_is_idempotent_cubed : 3 ∣ M := galois_gl_finite_fiber_3.relation_energy_divides_M (by norm_num) (approximation_growth_bounds.le_R_implies_le_E 9 (by omega))
  have dvd_map : N * (F R).factorial ∣ M := (mul_dvd_mul_left N (Nat.factorial_dvd_factorial (Nat.le_add_left _ _))).trans hM.symm.dvd
  obtain ⟨Λ, gp, i_two_ge_one⟩ := grp n D μ₀ h₀ g r B 𝔲 e R s1 M m0 ((dvd_mul_left _ N).trans dvd_map)
  have derivation_mul_valuation_bound_valuation_quadratic_form_bounds := approximation_growth_bounds.E_geq_R_monotone_lower_bound 95 M
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = Fintype.card (theta_series_lie_algebra.coefficient_sum_type g r M × Fin ((S.C B.D).r M)) + 1 + (E 95 M + R) := ⟨_, rfl⟩
  have scaled_auxiliary_measure : Q ≤ F^[12] (s + 65536) := by
    have full_step_window_eq := s1.2.1
    have c0 : ∀ {y}, y ≤ s + 65536 → lie_submodule_bounds.L F (s + 65536) 0 y := id
    have c1 : ∀ {y}, y ≤ R → lie_submodule_bounds.L F (s + 65536) 1 y := fun h => h.trans hR.ge
    have matrix_M_is_positive : lie_submodule_bounds.L F (s + 65536) 6 M := hM ▸ (c0 (by omega)).filter_mul_step to_onnf_abbrev (lie_submodule_bounds.L.and_for_large_k to_onnf_abbrev (lie_submodule_bounds.L.ad to_onnf_abbrev (i := 3)
      (iterate_bound_step_diophantine_approximation_bounds_8 to_onnf_abbrev (Nat.le_add_left _ g) ((c1 (show g ≤ R by omega)).ad to_onnf_abbrev (c0 (Nat.le_add_left _ _)))) ((c1 le_rfl).up to_onnf_abbrev)))
    have a2 : lie_submodule_bounds.L F (s + 65536) 8 (E 95 M + R) := lie_submodule_bounds.L.ad to_onnf_abbrev (i := 7) (iterate_bound_step_diophantine_approximation_bounds_8 to_onnf_abbrev galois_gl_finite_fiber_3.product_with_multiplier matrix_M_is_positive) (c1 le_rfl)
    have ar := c1 (show r ≤ R by omega)
    have component_x := c1 (show g ≤ R by omega)
    have o := c0 (show 1 ≤ s + 65536 by omega)
    refine le_trans ?_ ((((((ar.filter_mul_step to_onnf_abbrev ar).ad to_onnf_abbrev o).filter_mul_step to_onnf_abbrev (matrix_M_is_positive.proj_omega_action to_onnf_abbrev (component_x.ad to_onnf_abbrev component_x))).filter_mul_step to_onnf_abbrev (a2.up to_onnf_abbrev)).ad to_onnf_abbrev o).ad to_onnf_abbrev a2)
    rw [hQ, Fintype.card_prod, Fintype.card_fin]
    exact Nat.add_le_add_right (Nat.succ_le_succ (Nat.mul_le_mul (lie_submodule_bounds.card_bound_finite_set _ _ _)
      (nm.nm _ M _ (monotone_in_rank_bound s1.2.2.1.1 (Nat.le_add_left _ _)) ⟨m0, ad_J_is_idempotent_cubed, by omega⟩).r)) _
  have proper_subgroup_existence := fun δ {i} (l : i ≤ 9) => (iterate_F_monotone_diophantine_approximation_bounds_8 to_onnf_abbrev l (δ + Q)).trans (extract_solution_from_related_config to_onnf_abbrev hF scaled_auxiliary_measure δ)
  have sq := fun y (l : Q ≤ y) => lie_submodule_bounds.property_embedding_monotone_in_R s1 (show R ≤ y by omega)
  replace hx := fun y (l : Q ≤ y) => hx g r M y B galois_gl_finite_fiber_3 ⟨by omega, (sq y l).2.1⟩ (sq y l).2.2.1
  have f_preserves_bound := fun y (l : Q ≤ y) => show growth_param_conditions y from (sq y l).2.2.1.1.1
  have L := lm g M (lv 7 (by norm_num)) r B _ _ _ ((S.C B.D).base M m0 ad_J_is_idempotent_cubed).1
  obtain ⟨group_span_via_action, mp, du⟩ := auxiliary_result n D μ₀ h₀ g r B 𝔲 e M _ _ Λ L gp
  obtain ⟨bounded_of_succ, up⟩ := du _ (from_a n D μ₀ h₀ g r B 𝔲 e Q M Λ (sq Q le_rfl) galois_gl_finite_fiber_3 (by omega) gp)
  replace rat := rat n D μ₀ h₀ g r B 𝔲 e Q M Λ (sq Q le_rfl) galois_gl_finite_fiber_3 (by omega) gp
  obtain ⟨𝒯, product_height⟩ := L.mod
  have sep := L.sep
  have alg := L.alg
  dsimp only at hx
  generalize slice_by_index (theta_series_lie_algebra.co M) ((S.C B.D).θ M) = Θ at *
  have op := valuation_compatibility_lift fx embed_to_r_vector h₀ gp.1 product_height group_span_via_action mp bounded_of_succ up
  have no := (fx.dimension_equals_height _ _ _ _ _ product_height).1
  have le : ∀ y i, y ≤ F^[i] y := fun y i => iterate_F_monotone_diophantine_approximation_bounds_8 (m := 0) (n := i) to_onnf_abbrev (Nat.zero_le _) y
  have a3 : ∀ y i, A 20 (F^[i] y) ≤ F^[3 + i] y := fun y i =>
    ((ackermann_level_ordering (by norm_num) _).trans (A_9i_le_iterated_F to_onnf_abbrev 3 _)).trans (Function.iterate_add_apply F 3 i y).ge
  have hU : ∀ y ≥ Q, ∀ U : nat_le_mul_class n, (∀ x ∈ U, ∀ y ∈ U, ad D.L ℚ x *ᵥ y ∈ U) → U ≤ Submodule.span ℚ {x ∈ U | rational_bounded_by y x} →
      matrix_quadratic_form_bounds.F.ring_like_structure_on_relation (B.X r) (theta_specialization Θ) (theta_image_set (B.X r) Θ e.σ (h_omega_set D μ₀ U)) ∧ local_chart_structure_nonvanishing_interpolation Θ (F^[2] y) (theta_image_set (B.X r) Θ e.σ (h_omega_set D μ₀ U)) := fun y l U u v => by
    rcases (h_omega_set D μ₀ U).eq_empty_or_nonempty with z | ⟨μ, m⟩
    · rw [show theta_image_set (B.X r) Θ e.σ (h_omega_set D μ₀ U) = ∅ from eq_empty_of_forall_notMem fun _ ⟨_, _, t, _⟩ => z.le t]
      exact ⟨no.empty, fun _ _ _ _ _ ⟨_, t, _⟩ => t.elim⟩
    obtain ⟨ad, -, embed_torsion⟩ := (h_dim_eval n D μ₀ h₀ g r B 𝔲 e).2.2.1 U u μ m
    have c := (alg _ _ (((l1 g r B).2 _ _).1 ad).1).1.1
    rw [show theta_image_set (B.X r) Θ e.σ (h_omega_set D μ₀ U) = jet_universe_contains_special_set M (shifted_set (e.lie_subalgebra_from_embedding U) (e.σ μ)) from Subset.antisymm
      (fun p ⟨a, ν, b, q⟩ => orbit_map_monotone (singleton_subset_iff.2 (embed_torsion.ge ⟨ν, b, rfl⟩)) ((sep _ (mp.mem b.1) _ a).1 q)) fun p a => by
        have pi_type_subset := v_subset_x c a
        obtain ⟨γ, c1, δ, c2, p₀, abs_le_one_cases, main_result_step_three⟩ := a
        obtain ⟨ν, b, rfl⟩ := embed_torsion.le abs_le_one_cases
        exact ⟨pi_type_subset, ν, b, (sep _ (mp.mem b.1) _ pi_type_subset).2 ⟨γ, c1, δ, c2, _, rfl, main_result_step_three⟩⟩]
    exact ⟨c, (hx (F y) (l.trans (lt y).le)).1 _ _ ad (growth_bound_from_function n D μ₀ h₀ g r B 𝔲 e y U (sq y l) u v ⟨μ, m⟩)⟩
  have hT := fun y (l : Q ≤ y) => hU y l ⊤ (fun _ _ _ _ => trivial) fun x _ => by
    rw [pi_eq_sum_univ' x]
    refine sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨trivial, fun j => ?_⟩)
    rw [Pi.single_apply]
    split_ifs <;> simp <;> omega
  simp only [top_level_sigma_equals_base] at hT
  have f_i_nonzero := fun {i} (l : i ≤ 9) => proper_subgroup_existence 0 l
  simp only [zero_add] at f_i_nonzero
  have f1 : F Q ≤ entropy_bound_function s := f_i_nonzero (i := 1) (by norm_num)
  refine ⟨Λ, _, inferInstance, fun μ => Θ (e.σ μ), lie_submodule_bounds.property_R_monotone_with_params i_two_ge_one ((to_onnf_abbrev.mono (by omega)).trans f1), 
    tag_of M Λ galois_gl_finite_fiber_3 ((Nat.factorial_dvd_factorial (lt R).le).trans ((dvd_mul_left _ N).trans dvd_map)) gp,
    ⟨le_trans (by omega) ((lt Q).le.trans f1), fun μ₁ m => ?_, ?_, fun μ m μ' m' h => ?_, fun V v => ?_,
      exists_nonindep_polynomial cast_vec_int_to_rat (f_preserves_bound _ (le Q 2)) (le_trans (by omega) (le Q 2)) mp.mem product_height (hT Q le_rfl).1 (hT Q le_rfl).2 ((a3 Q 2).trans (f_i_nonzero (by norm_num)))⟩,
    fun ω U u v => ?_, fun Γ l a V b v c => ?_⟩
  · obtain ⟨k, matrix_right_inverse, χ, f, matrix_left_inverse, unit_shift_lemma⟩ := rat μ₁ m
    exact ⟨k, matrix_right_inverse.trans f1, χ, f, fun i => ⟨lie_submodule_bounds.ht (matrix_left_inverse i).1 f1, (matrix_left_inverse i).2⟩, unit_shift_lemma⟩
  · rintro ⟨μ, m, t, t0, z⟩
    exact product_height.ne _ (mp.mem m) ((smul_eq_zero_iff_right t0).1 z.symm)
  · obtain ⟨_, rfl, q⟩ := h.ge ⟨μ', rfl, frac_ring_poly_reflexive _⟩
    exact (mp.sep _ m _ m').1 q
  · obtain ⟨c1, c2, -⟩ := op V (opt n D μ₀ h₀ Λ Λ V le_rfl gp.1 gp.1 v).1
    refine ⟨{f | ∀ y, (∃ q ∈ theta_image_set (B.X r) Θ e.σ V, valid_params_probabilistic_independence_bounds (Θ q) y) → eval y f = 0}, c2.symm.trans (Set.ext fun μ => and_congr_right fun u =>
      ⟨?_, fun h => membership_via_evaluation c1 (mp.mem u) (frac_ring_poly_reflexive _) fun f t => h f t _ ⟨μ, rfl, frac_ring_poly_reflexive _⟩⟩)⟩
    rintro h f t x ⟨_, rfl, w⟩
    exact t x ⟨_, h, w⟩
  · have q := (Nat.le_add_left Q ω).trans (le _ 2)
    obtain ⟨c1, c2⟩ := hU (ω + Q) (Nat.le_add_left _ _) U u (v.trans (Submodule.span_mono fun _ t => ⟨t.1, lie_submodule_bounds.ht t.2 (Nat.le_add_right _ _)⟩))
    convert bound_witness cast_vec_int_to_rat (f_preserves_bound _ q) (by omega) mp.mem c1 c2 ((a3 _ 2).trans (proper_subgroup_existence ω (by norm_num))) using 1
    refine Set.ext fun μ => ⟨?_, fun ⟨m, _, ν, t, w⟩ => let ⟨γ, i, z⟩ := (mp.sep _ t.1 _ m).1 w; ⟨γ, i, ν, t, z⟩⟩
    rintro ⟨γ, i, ν, t, rfl⟩
    have m := automorphic_transfer_framework.good_tuple_structure_polynomial_representation_and_determinant_solvers.fixed_weight_structure.lift_zero_mem (γ := γ) (gp.1.1 γ i) t.1
    exact ⟨m, mp.mem m, ν, t, (mp.sep _ t.1 _ m).2 ⟨γ, i, rfl⟩⟩
  · obtain ⟨v', o⟩ := opt n D μ₀ h₀ Λ Γ V l gp.1 a v
    obtain ⟨c1, -, abs_le_one_cases⟩ := op V v'
    have q := fun i => (Nat.le_add_left Q b).trans (le _ i)
    have pm_identity := q 2
    have four_arg_typed_product := q 4
    obtain ⟨d1, d2, d3⟩ := (hx _ (q 3)).2 _ c1 (relation_S_monotone_in_radius (property_downward cast_vec_int_to_rat (f_preserves_bound _ pm_identity) (by omega) (hT _ (Nat.le_add_left Q b)).2 c
      ((Nat.le_add_right b Q).trans (le _ 2))) ((to_onnf_abbrev.le _).trans (iterate_F_succ_bound to_onnf_abbrev le_rfl)))
    have u4 : F (F^[3] (b + Q)) ≤ F^[4] (b + Q) := iterate_F_succ_bound to_onnf_abbrev le_rfl
    have i : {W | good_pair_relation D μ₀ Γ V W} ⊆ (fun 𝒮 => polynomial_nat_bounded_by_power (automorphic_transfer_framework.affine_set D μ₀) e.σ (Set.sUnion 𝒮)) ''
        𝒫 {W | matrix_quadratic_form_bounds.F.is_maximal_irreducible_in (B.X r) (theta_specialization Θ) (is_toric_image_set M ⊥) (theta_image_set (B.X r) Θ e.σ V) W} := fun W w => by
      obtain ⟨𝒲, w_of_EE_identity, rfl⟩ := o W w
      refine ⟨{W' | matrix_quadratic_form_bounds.F.is_maximal_irreducible_in (B.X r) (theta_specialization Θ) (is_toric_image_set M ⊥) (theta_image_set (B.X r) Θ e.σ V) W' ∧ polynomial_nat_bounded_by_power (automorphic_transfer_framework.affine_set D μ₀) e.σ W' ∈ 𝒲}, fun _ t => t.1,
        Subset.antisymm (fun μ ⟨m, W', t, z⟩ => ⟨_, t.2, m, z⟩) fun μ ⟨W₀, t, z⟩ => ?_⟩
      obtain ⟨W', t1, rfl⟩ := abs_le_one_cases W₀ (w_of_EE_identity W₀ t)
      exact ⟨z.1, W', ⟨t1, t⟩, z.2⟩
    refine ⟨(d1.powerset.image _).subset i, (ncard_le_ncard i (d1.powerset.image _)).trans ((ncard_image_le d1.powerset).trans ?_), fun W w => ?_⟩
    · rw [ncard_powerset _ d1]
      exact le_trans (lie_submodule_bounds.L.proj_omega_action to_onnf_abbrev (x := b + Q) (i := 0) (j := 4) (show 2 ≤ b + Q by omega) (d2.trans u4)) (proper_subgroup_existence b (by norm_num))
    obtain ⟨𝒮, t, rfl⟩ := i w
    refine bound_witness cast_vec_int_to_rat (f_preserves_bound _ four_arg_typed_product) (by omega) mp.mem ?_ (fun w x w' x' z ⟨p, ⟨W', t1, t2⟩, sum_bounded_by_next_growth⟩ =>
      let ⟨p', opaque_implication_3, implies_four_properties⟩ := relation_S_monotone_in_radius (d3 W' (t t1)) u4 w x w' x' z ⟨p, t2, sum_bounded_by_next_growth⟩; ⟨p', ⟨W', t1, opaque_implication_3⟩, implies_four_properties⟩) ((a3 _ 4).trans (proper_subgroup_existence b (by norm_num)))
    have f := d1.subset t
    clear w
    induction 𝒮, f using Set.Finite.induction_on with
    | empty => rw [sUnion_empty]; exact no.empty
    | insert _ _ ih => rw [sUnion_insert]; exact no.union _ _ (t (mem_insert _ _)).1.1 (ih fun _ u => t (mem_insert_of_mem _ u))
end diophantine_approximation_bounds_7.Q
