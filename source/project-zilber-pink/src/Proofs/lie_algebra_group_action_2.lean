import Proofs.orbit_growth_bounds
import Proofs.ackermann_growth_bound_2
import Proofs.irreducible_rank_bounds
import Proofs.homogeneous_poly_degree_bounds
import Proofs.ring_hom_action_compat
import Proofs.zero_set_separation

set_option autoImplicit false
noncomputable section
namespace diophantine_approximation_bounds_7.ackermann_dominating_class
open Matrix almost_complex_lattice_automorphic automorphic_transfer_framework Set MvPolynomial
open theta_series_lie_algebra.siegel_parabolic_covering (v_subset_x F_equivalence_transfer frac_ring_poly_reflexive separation_sufficient_condition separation_elimination)
open fast_growing_bounds_algebraic.B.rational_polynomial_bounds (polynomial_nat_bounded_by_power lift_map_ring_equiv_compat)
open approximation_growth_bounds (definable_set_via_polynomials complex_structure_matrix Le le_one_of_le_enum)
open good_triples_height.A (monotonicity_of_fiber_count_bounds inter_polynomial_degree_bounds_2 from_degree_bound ceil_t_pow)
open matrix_quadratic_form_bounds.F (theta_specialization)

section
variable {P κ : Type} {X Y : Set P} {θ : P → κ → ℂ} {b : ℕ}
theorem restrict_field_and_universe (h : definable_set_via_polynomials X θ univ b Y) : matrix_quadratic_form_bounds.F.ring_like_structure_on_relation X (theta_specialization θ) Y := by
  obtain ⟨𝒢, a, rfl⟩ := h
  exact ⟨(fun P τ => eval (θ τ) P) '' 𝒢, image_subset_iff.2 fun P m => let ⟨⟨k, _, u⟩, v⟩ := a P m; ⟨k, P, u, v, rfl⟩,
    Set.ext fun σ => and_congr_right fun _ => by rw [forall_mem_image]⟩
theorem implies_irreducible_set_rank_bounds (no : matrix_quadratic_form_bounds.F.filter_structure_irreducible_component_dimension_3 X (theta_specialization θ)) (h : matrix_quadratic_form_bounds.F.ring_like_structure_on_relation X (theta_specialization θ) Y) : ∃ b, definable_set_via_polynomials X θ univ b Y := by
  obtain ⟨Z, ⟨⟨b, c⟩, l⟩, m⟩ := no.wf {Z | (∃ b, definable_set_via_polynomials X θ univ b Z) ∧ Y ⊆ Z} ⟨X, ⟨0, ∅, by simp, by simp⟩, v_subset_x h⟩
    fun Z z => z.1.elim fun _ => restrict_field_and_universe
  refine ⟨b, (l.antisymm fun σ u => by_contra fun n => ?_) ▸ c⟩
  obtain ⟨_, ⟨e, Q, p, q, rfl⟩, w, v⟩ := separation_elimination h (v_subset_x (restrict_field_and_universe c) u) n
  have k : definable_set_via_polynomials X θ univ (max b e) {τ ∈ X | ∀ P ∈ ({Q} : Set _), eval (θ τ) P = 0} :=
    ⟨{Q}, by rintro _ rfl; exact ⟨⟨e, le_max_right b e, p⟩, q⟩, rfl⟩
  exact v ((m ⟨⟨_, inter_polynomial_degree_bounds_2 (monotonicity_of_fiber_count_bounds c (le_max_left b e)) k⟩, fun x y => ⟨l y, v_subset_x h y, by rintro _ rfl; exact w x y⟩⟩
    inter_subset_left u).2.2 Q rfl)
end

variable {n δ : ℕ} {D : theta_structure_torus_fourier_theta_series n} {μ₀ μ μ' : vec_2 n ℂ} {Γ : Subgroup (gl_int n)} {V : Set (vec_2 n ℂ)}
theorem equiv_iff_group_action_lie_algebra_and_group_action : Eqv D.bot_2 Γ μ μ' ↔ ∃ γ ∈ Γ, μ' = γ.1.map Int.cast *ᵥ μ :=
  ⟨fun ⟨γ, u, s, v, e⟩ => ⟨γ, u, by
    rwa [show s = 0 from (Submodule.span_le (p := ⊥)).2 (forall_mem_image.2 fun x v => by
      rw [show x = 0 from v]; exact funext fun _ => Rat.cast_zero) v, almost_complex_lattice_automorphic.L.ad_zero_simultaneous_diagonalization_lie, add_zero, mul_one] at e⟩,
    fun ⟨_, u, e⟩ => e ▸ automorphic_transfer_framework.good_tuple_structure_polynomial_representation_and_determinant_solvers.box_eqv u μ⟩
theorem exists_delta_membership_lie_algebra_and_group_action {F} (h : F ∈ automorphic_transfer_framework.eval_family_on_support D μ₀ Γ) : ∃ δ, F ∈ approximation_class_diophantine_approximation_bounds_8 D μ₀ Γ δ :=
  let ⟨k, s, f, a, b⟩ := h
  ⟨k + ∑ χ ∈ s, ∑ i, ((χ i).num.natAbs + (χ i).den), k, Nat.le_add_right _ _, s, f, fun χ u => ⟨fun i => by
    have := (Finset.single_le_sum (f := fun i => (χ i).num.natAbs + (χ i).den) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
      (Finset.single_le_sum (f := fun χ : vec_2 n ℚ => ∑ i, ((χ i).num.natAbs + (χ i).den)) (fun _ _ => Nat.zero_le _) u)
    exact ⟨le_add_left (le_of_add_le_left this), le_add_left (le_of_add_le_right this)⟩, a χ u⟩, b⟩
theorem from_lie_algebra_and_group_action (h : involutive_structure D μ₀ Γ δ V) : matrix_quadratic_form_bounds.F.ring_like_structure_on_relation (automorphic_transfer_framework.affine_set D μ₀) (automorphic_transfer_framework.eval_family_on_support D μ₀ Γ) V := h.imp fun _ u =>
  ⟨fun _ v => let ⟨k, _, s, f, a, b⟩ := u.1 v; ⟨k, s, f, fun χ u => (a χ u).2, b⟩, u.2⟩
theorem top_level_sigma_equals_base : automorphic_transfer_framework.h_omega_set D μ₀ ⊤ = automorphic_transfer_framework.affine_set D μ₀ := sep_eq_self_iff_mem_true.2 fun _ _ => almost_complex_lattice_automorphic.L.span_rational_characterization.2 fun _ => trivial
theorem units_map_matrix {P κ : Type} {X : Set P} {Θ : P → κ → ℂ} {σ : vec_2 n ℂ → P} {W W'} (s : W ⊆ W') : theta_image_set X Θ σ W ⊆ theta_image_set X Θ σ W' :=
  fun _ ⟨t, x, u, q⟩ => ⟨t, x, s u, q⟩

theorem main_growth_bound_from_scalar_valuation (fx : approximation_growth_bounds.symplectic_structure) (embed_to_r_vector : separation_and_eigenvalue_conditions) : main_growth_bound_statement_diophantine_approximation_bounds_8 := by
  intro n D μ₀ p Γ P κ _ X Θ 𝒯 is_toric_image_set σ b c c' a product_height s0 mp sign_form bound_composed _ le bounded_of_succ up few_optimal_unfold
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
  refine fun V v => ⟨period_domain_implies_product_expansion V v ▸ downward_map _ (sc V v), fun δ k => ?_⟩
  obtain ⟨f1, f2, l_fixes_vector_c⟩ := few_optimal_unfold _ _ (bounded_of_succ _ _ k)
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
  have pair_set_bounded_dependence_structure : 65536 ≤ c' (c δ) + b := le_add_left sign_form
  have h : Fintype.card κ ≤ c' (c δ) + b := le_add_left bound_composed
  have nb : (c' (c δ) + b + 2) ^ ceil_t_pow (Fintype.card κ) ≤ fast_growing_bounds_algebraic.A 1 (c' (c δ) + b) := (le_one_of_le_enum pair_set_bounded_dependence_structure (Le.pow (Le.add (Le.le_of_le_R le_rfl) Le.rational_num_bound)
    (Le.mul (Le.pow Le.rational_num_bound (Le.mul (Le.add (Le.le_of_le_R h) Le.rational_num_bound) (Le.add (Le.le_of_le_R h) Le.rational_num_bound))) (Le.pow (Le.add (Le.le_of_le_R h) Le.rational_num_bound)
      Le.rational_num_bound)))).trans (ekR_bound_by_ackermann6 (by omega) (by omega))
  refine ⟨(f1.image _).subset i, (ncard_le_ncard i (f1.image _)).trans ((ncard_image_le f1).trans (f2.trans
    (((Nat.le_add_right _ b).trans (lt_ack_right 6 _).le).trans (le _)))), fun Y y => ?_⟩
  obtain ⟨W, u, rfl⟩ := i y
  exact ⟨_, up _ W (monotonicity_of_fiber_count_bounds (from_degree_bound fx product_height u.1 (by omega) (good_triples_height.A.parametric_algebraic_dependence.mono (l_fixes_vector_c W u) (by omega))) nb), ⟨y.1, subset_rfl⟩, fun _ v _ => v.2⟩
end diophantine_approximation_bounds_7.ackermann_dominating_class
