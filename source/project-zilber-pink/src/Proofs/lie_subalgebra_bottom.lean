import Proofs.lie_algebra_group_action_2
import Proofs.group_action_composition
import Proofs.cocycle_proportionality_valuation
import Proofs.countable_cover_galois

set_option autoImplicit false
noncomputable section
namespace diophantine_approximation_bounds_7.ackermann_dominating_class
open Matrix almost_complex_lattice_automorphic automorphic_transfer_framework Set
open automorphic_transfer_framework.augmented_filter_structure (good_sequence_properties compatible_tau_lie shifted_set combined_lie_algebra is_toric_image_set slice_by_index)
open theta_series_lie_algebra.siegel_parabolic_covering (v_subset_x F_equivalence_transfer frac_ring_poly_reflexive)
open matrix_quadratic_form_bounds.F (theta_specialization)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {n g r M : ℕ} {D : theta_structure_torus_fourier_theta_series n} {μ₀ : vec_2 n ℂ} {B : augmented_filter_structure g} {𝔲 : theta_series_lie_algebra.Sub r}
theorem bot_le_lie_ideal (𝔥 : matrix_quadratic_form_bounds.Lie (g + r)) : theta_series_lie_algebra.pair_well_formed g ⊥ ≤ 𝔥 := LieSubalgebra.lieSpan_le.2 (by
  rintro _ ⟨S, h, rfl⟩
  rw [(Submodule.mem_bot ℚ).1 h]; simp)
theorem sub_bot_is_bot : theta_series_lie_algebra.height_bounds_and_theta_series_approximation.automorphic_data_structure_automorphic_equivariance_bounds (⊥ : theta_series_lie_algebra.Sub r) := fun S h => by rw [(Submodule.mem_bot ℚ).1 h]; exact isSymm_zero
def extend_to_bot_rep (e : embedding_data_automorphic_transfer_framework D μ₀ r B 𝔲) : embedding_data_automorphic_transfer_framework D.bot_2 μ₀ r B ⊥ := ⟨e.ρ, e.α, e.σ, ⟨sub_bot_is_bot, fun A => ⟨fun h => ⟨0, zero_mem _,
  ((LieSubalgebra.mem_bot _).1 (bot_le_lie_ideal ⊥ h)).trans (map_zero _).symm⟩, fun ⟨x, u, h⟩ => by
    rw [h, show x = 0 from u, map_zero]; exact zero_mem _⟩⟩, e.commutator_x, e.inj, e.pt, e.col, e.energy_vector⟩

variable {κ : Type} [Fintype κ] {θ : vec_2 B.D.n ℝ → κ → ℂ}
theorem sound (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (t : local_contractibility) (l1 : dimension_and_lattice_properties) (lm : lifting_condition_integrality_embedding_bounded B r M θ) : matrix_quadratic_form_bounds.F.least_witness_exists (B.X r) (theta_specialization (slice_by_index (theta_series_lie_algebra.co M) θ)) (is_toric_image_set M ⊥) := by
  obtain ⟨𝒯, product_height⟩ := lm.mod
  obtain ⟨L1, L2⟩ := l1 g r B
  have := @automorphic_transfer_framework.good_tuple_structure_polynomial_representation_and_determinant_solvers.finsupp_of_tuple
  have : Countable (matrix_quadratic_form_bounds.matrix_over (g + r) ℚ) := inferInstanceAs (Countable (_ → _ → ℚ))
  have : Countable (matrix_quadratic_form_bounds.Lie (g + r)) := (Function.Surjective.countable (f := fun s : Finset (matrix_quadratic_form_bounds.matrix_over (g + r) ℚ) =>
    LieSubalgebra.lieSpan ℚ _ (Submodule.span ℚ (s : Set (matrix_quadratic_form_bounds.matrix_over (g + r) ℚ)))) fun U => (IsNoetherian.noetherian U.toSubmodule).imp
      fun s h => by simp only [h]; exact U.lieSpan_eq)
  refine automorphic_forms.complex_factorization.orbit_is_least_element (fun V v _ => almost_complex_lattice_automorphic.bounded_lattice_approximation.symmetric_matrix_counting_union a.G.f.lie_adjoint_bilinear_forms product_height v) ((countable_range fun l : B.L r => augmented_filter_structure.jet_universe_contains_special_set M {z | good_sequence_properties l z}).mono ?_) ?_
    fun p u => have w := (L1 ⊥ sub_bot_is_bot p u).1; ⟨_, ⟨⟨_, p, w, bot_le_lie_ideal _, rfl⟩, automorphic_transfer_framework.element_in_closure ((((L2 _ _).1 w).2 _).2 w)⟩, ?_⟩
  · rintro _ ⟨l, x, h, -, rfl⟩; exact ⟨l, congrArg _ (Set.ext ((L2 l x).1 h).2).symm⟩
  · rintro _ ⟨l, x, h, -, rfl⟩; exact (lm.alg l x ((L2 _ _).1 h).1).1
  · rintro _ ⟨⟨l, q, h, -, rfl⟩, m⟩
    obtain ⟨l', k, -⟩ := function_class_existence.exists_dominating_lie_element a t l1 lm.tag_of.2.1 h m
    exact function_class_existence.hull_idempotent_subset a ((L2 _ _).2 ((L2 _ _).1 h).1).2.1 ((function_class_existence.lie_ideal_kernel_subset (level_bound_propagation a k.1 (bot_le_lie_ideal _)) p).trans k.2)

theorem auxiliary_result (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (t : local_contractibility) (l1 : dimension_and_lattice_properties) (h_dim_eval : weight_inclusion) : period_map_analyticity := by
  intro n D μ₀ p g r B 𝔲 e M κ _ θ Γ lm gp
  have s0 := sound a t l1 lm
  obtain ⟨⟨-, ad_J_is_idempotent_cubed, -⟩, ⟨𝒯, product_height⟩, sep, -⟩ := lm
  beta_reduce
  generalize slice_by_index (theta_series_lie_algebra.co M) θ = Θ at s0 product_height sep ⊢
  obtain ⟨-, -, d3, D4_vec_mul_injective⟩ := h_dim_eval n D.bot_2 μ₀ p g r B ⊥ (extend_to_bot_rep e)
  have m : ∀ μ ∈ automorphic_transfer_framework.affine_set D μ₀, e.σ μ ∈ B.X r := fun μ u => ((e.pt μ _).1 ⟨u, rfl⟩).1
  have perm_cond_apply : ∀ μ ∈ automorphic_transfer_framework.affine_set D μ₀, ∀ μ' ∈ automorphic_transfer_framework.affine_set D μ₀, matrix_quadratic_form_bounds.valid_params_probabilistic_independence_bounds (Θ (e.σ μ)) (Θ (e.σ μ')) ↔ Eqv D.bot_2 Γ μ μ' := fun μ u μ' v =>
    (sep _ (m μ u) _ (m μ' v)).trans (gp.2.2 μ u μ' v).1
  have group_span_via_action : ∀ W ⊆ automorphic_transfer_framework.affine_set D μ₀, theta_image_set (B.X r) Θ e.σ W = augmented_filter_structure.jet_universe_contains_special_set M (e.σ '' W) := fun W s => Subset.antisymm
    (fun z ⟨u, x, v, q⟩ => automorphic_transfer_framework.orbit_map_monotone (singleton_subset_iff.2 (mem_image_of_mem _ v)) ((sep _ (m x (s v)) _ u).1 q)) (by
      rintro _ ⟨γ, u, δ, v, _, ⟨x, w, rfl⟩, rfl⟩
      obtain ⟨η, -, -, k, -⟩ := (t g r B).1 γ (theta_series_lie_algebra.bounded_element_satisfies_condition a.l u) δ (transfer_structure_congruence.set_antitone_in_M ad_J_is_idempotent_cubed v)
      have z := (k _ (m x (s w))).1
      exact ⟨z, x, w, (sep _ (m x (s w)) _ z).2 ⟨γ, u, δ, v, _, rfl, rfl⟩⟩)
  have ul : ∀ {W Z}, W ⊆ automorphic_transfer_framework.affine_set D μ₀ → matrix_quadratic_form_bounds.F.ring_like_structure_on_relation (B.X r) (theta_specialization Θ) Z → (∀ x ∈ W, e.σ x ∈ Z) → theta_image_set (B.X r) Θ e.σ W ⊆ Z :=
    fun s c h T ⟨t, x, u, q⟩ => (F_equivalence_transfer c (m x (s u)) t q).2 (h x u)
  have sU : ∀ U, automorphic_transfer_framework.good_tuple_structure_polynomial_representation_and_determinant_solvers.braid_structure D.bot_2 U → (automorphic_transfer_framework.h_omega_set D.bot_2 μ₀ U).Nonempty → is_toric_image_set M ⊥ (theta_image_set (B.X r) Θ e.σ (automorphic_transfer_framework.h_omega_set D.bot_2 μ₀ U)) ∧
      theta_image_set (B.X r) Θ e.σ (theta_series_lie_algebra.relation_image_theta_series_lie_algebra (Eqv D.bot_2 Γ) (automorphic_transfer_framework.h_omega_set D.bot_2 μ₀ U)) = theta_image_set (B.X r) Θ e.σ (automorphic_transfer_framework.h_omega_set D.bot_2 μ₀ U) := fun U u ⟨μ, v⟩ =>
    have s : is_toric_image_set M ⊥ (theta_image_set (B.X r) Θ e.σ (automorphic_transfer_framework.h_omega_set D.bot_2 μ₀ U)) := ⟨_, _, (d3 U u.1 μ v).1, bot_le_lie_ideal _,
      (group_span_via_action (automorphic_transfer_framework.h_omega_set D.bot_2 μ₀ U) fun _ x => x.1).trans (congrArg (augmented_filter_structure.jet_universe_contains_special_set M) (d3 U u.1 μ v).2.2.symm)⟩
    have c : theta_series_lie_algebra.relation_image_theta_series_lie_algebra (Eqv D.bot_2 Γ) (automorphic_transfer_framework.h_omega_set D.bot_2 μ₀ U) ⊆ automorphic_transfer_framework.affine_set D μ₀ := fun x ⟨y, q, w⟩ => by
      obtain ⟨γ, i, rfl⟩ := equiv_iff_group_action_lie_algebra_and_group_action.1 w
      exact automorphic_transfer_framework.good_tuple_structure_polynomial_representation_and_determinant_solvers.fixed_weight_structure.lift_zero_mem (γ := γ) (gp.1.1 γ i) q.1
    ⟨s, Subset.antisymm (ul c (s0.1 _ s).1 fun x v => v.elim fun y q => ⟨m x (c v), y, q.1, (perm_cond_apply _ q.1.1 _ (c v)).2 q.2⟩)
      (units_map_matrix fun x v => ⟨x, v, automorphic_transfer_framework.good_tuple_structure_polynomial_representation_and_determinant_solvers.equiv_reflexive_equivariant_group_action_invariance x⟩)⟩
  refine ⟨s0, ⟨m, fun μ u μ' v => (perm_cond_apply μ u μ' v).trans equiv_iff_group_action_lie_algebra_and_group_action, ?_, fun Z z s => ?_⟩,
    fun c h => ⟨fun δ V v => by rw [group_span_via_action V (v_subset_x (from_lie_algebra_and_group_action (D := D.bot_2) v))]; exact (h δ).1 V v, fun δ => (h δ).2⟩⟩
  · rintro _ ⟨U, u, u', v, rfl⟩
    rw [(sU U ⟨u, u'⟩ v).2]
    exact (sU U ⟨u, u'⟩ v).1
  · have := @automorphic_transfer_framework.good_tuple_structure_polynomial_representation_and_determinant_solvers.finsupp_of_tuple
    have c := s0.1 Z s
    obtain ⟨_, ⟨U, ⟨u, v, l⟩, rfl⟩, q⟩ := almost_complex_lattice_automorphic.bounded_lattice_approximation.symmetric_matrix_counting_union a.G.f.lie_adjoint_bilinear_forms product_height (𝒞 := (fun U => theta_image_set (B.X r) Θ e.σ (automorphic_transfer_framework.h_omega_set D.bot_2 μ₀ U)) ''
      {U | automorphic_transfer_framework.good_tuple_structure_polynomial_representation_and_determinant_solvers.braid_structure D.bot_2 U ∧ (automorphic_transfer_framework.h_omega_set D.bot_2 μ₀ U).Nonempty ∧ ∀ x ∈ automorphic_transfer_framework.h_omega_set D.bot_2 μ₀ U, e.σ x ∈ Z}) c ((to_countable _).image _)
      (forall_mem_image.2 fun U u => (s0.1 _ (sU U u.1 u.2.1).1).1) fun T i => by
        obtain ⟨j, x, v, q⟩ := z i
        replace i := (F_equivalence_transfer c.1 (m x v) j q).1 i
        obtain ⟨l, y, h, -, rfl⟩ := s
        obtain ⟨l', w, -⟩ := function_class_existence.exists_dominating_lie_element a t l1 ad_J_is_idempotent_cubed h i
        obtain ⟨U, u, u', k⟩ := D4_vec_mul_injective l' x v w.1 (bot_le_lie_ideal _)
        have o := k.ge ⟨v, ((((l1 g r B).2 _ _).1 w.1).2 _).2 w.1⟩
        exact ⟨_, ⟨U, ⟨⟨u, u'⟩, ⟨x, o⟩, fun y z => w.2 (k.le z).2⟩, rfl⟩, j, x, o, q⟩
    exact ⟨_, ⟨U, u.1, u.2, v, rfl⟩, (q.antisymm (ul (W := automorphic_transfer_framework.h_omega_set D.bot_2 μ₀ U) (fun _ x => x.1) c.1 l)).trans (sU U u v).2.symm⟩
end diophantine_approximation_bounds_7.ackermann_dominating_class
