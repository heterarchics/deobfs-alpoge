import Proofs.bounded_approximation_2
import Proofs.ackermann_growth_bounds_4
import Proofs.bordered_det_interpolation

set_option autoImplicit false
namespace fast_growing_bounds_algebraic.irreducible_triple_structure
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic
open matrix_determinant_diophantine_approximation (filtration_pair)
variable {F G : ℕ → ℕ} {D : data_bundle_almost_complex_lattice_automorphic} {R R' B B' j k r M : ℕ} {κ : Type}
theorem tower_additivity (j k R : ℕ) : A j (A k R) = A (j + k) R := (Function.iterate_add_apply _ _ _ _).symm
theorem ackermann_monotone_in_level (j : ℕ) : Monotone (A j) := (ack_mono_right 6).iterate j
theorem ackermann_level_ordering (h : j ≤ k) (R : ℕ) : A j R ≤ A k R := Function.monotone_iterate_of_id_le (fun n => (lt_ack_right 6 n).le) h R
theorem bound_A_monotone (j R : ℕ) : R ≤ A j R := ackermann_level_ordering j.zero_le R
theorem construct_submodule_family (b : ℕ) : (b + 3) ^ (b + 3) ≤ A 1 b := (N.approximate_function b).trans (N.tower_one_lower_bound b)
theorem property_holds_for_large_index (h : 9 ≤ j) : fast_growing_structure (A j) := ⟨ackermann_monotone_in_level j, ackermann_level_ordering h⟩
theorem eval_le_constant_bound (g : fast_growing_structure F) (R : ℕ) : R ≤ F R := (bound_A_monotone 9 R).trans (g.le R)
theorem iterate_monotone_in_steps (g : fast_growing_structure F) (h : j ≤ k) (R : ℕ) : F^[j] R ≤ F^[k] R := Function.monotone_iterate_of_id_le (eval_le_constant_bound g) h R
theorem iterate_is_monotone (g : fast_growing_structure F) (j : ℕ) : Monotone F^[j] := g.mono.iterate j
theorem iterate_positive_growth (g : fast_growing_structure F) (h : 0 < j) : fast_growing_structure F^[j] := ⟨iterate_is_monotone g j, fun R => (g.le R).trans (iterate_monotone_in_steps g (j := 1) h R)⟩
theorem iterate_bound_by_F_independence_tower (g : fast_growing_structure F) (j R : ℕ) : A (9 * j) R ≤ F^[j] R := by
  induction j with
  | zero => rfl
  | succ j h => rw [Nat.mul_succ, add_comm, ← tower_additivity, Function.iterate_succ_apply']; exact (g.le _).trans (g.mono h)
theorem iterate_eq_power_99 (F : ℕ → ℕ) (j : ℕ) : iterate_99^[j] F = F^[99 ^ j] := by
  induction j with
  | zero => rfl
  | succ j h => rw [Function.iterate_succ_apply', h, pow_succ, Function.iterate_mul]; rfl
theorem elem_pred_monotone {K : Type} [CommRing K] {z : K} (h : vanishing_ideal_cone_geometry R z) (l : R ≤ R') : vanishing_ideal_cone_geometry R' z :=
  h.imp fun _ u => ⟨u.1, u.2.1.trans l, fun i => (u.2.2.1 i).trans (Nat.cast_le.2 l), u.2.2.2⟩
theorem coordinate_integrality_monotone_in_ring {K α : Type} [Field K] [derivation_basis_structure K α] {z : α} (h : coordinate_integrality K R z) (l : R ≤ R') : coordinate_integrality K R' z := fun i => elem_pred_monotone (h i) l
theorem rho_fixes_matrix_kappa {α : Type} [derivation_basis_structure ℂ α] {S : α → Prop} (h : complex_invariance R S) (l : R ≤ R') : complex_invariance R' S := fun w a w' a' e =>
  h w a w' a' fun P Q p q => e P Q ⟨p.1.trans l, fun m => elem_pred_monotone (p.2 m) l⟩ ⟨q.1.trans l, fun m => elem_pred_monotone (q.2 m) l⟩
theorem contracted_sum_monotone_in_ring (h : bounded_integral_element_bounded_integrality D R) (l : R ≤ R') : bounded_integral_element_bounded_integrality D R' :=
  ⟨le_trans h.1 l, ⟨h.2.1.1.trans l, fun i j k => (h.2.1.2 i j k).trans (Nat.cast_le.2 l)⟩, coordinate_integrality_monotone_in_ring h.2.2 l⟩
theorem degree_bound_structure_monotone_in_ring {σ τ : Type} {α : Matrix σ τ ℚ} (h : neighborhood_structure R α) (l : R ≤ R') : neighborhood_structure R' α := fun i j => elem_pred_monotone (h i j) l
theorem good_parameters_monotone_in_ring (h : OpSubgroupStructure M R) (l : R ≤ R') : OpSubgroupStructure M R' := ⟨h.1, h.2.1, h.2.2.trans l⟩
theorem subgroup_index_bound_monotone_in_ring {Γ} (h : filtration_pair D Γ R) (l : R ≤ R') : filtration_pair D Γ R' := ⟨h.1, h.2.1, h.2.2.trans l⟩
theorem compatibility_condition_le_mono {n} {γ : gl_int n} (h : pure_shimura_bounds_composite_structure R γ) (l : R ≤ R') : pure_shimura_bounds_composite_structure R' γ :=
  fun i j => ⟨(h i j).1.trans (Nat.cast_le.2 l), (h i j).2.trans (Nat.cast_le.2 l)⟩
theorem bounded_group_generation_monotone_in_radius (h : bounded_group_generation D M R) (l : R ≤ R') : bounded_group_generation D M R' :=
  ⟨h.1.trans (Subgroup.closure_mono fun _ u => ⟨u.1, compatibility_condition_le_mono u.2 l⟩), fun γ m => (h.2 γ m).imp fun _ u => ⟨compatibility_condition_le_mono u.1 l, u.2⟩⟩
theorem contraction_like_map.mono {x : κ → ℂ} (h : contraction_like_map R x) (l : R ≤ R') : contraction_like_map R' x := ⟨h.1, h.2.imp fun _ u => ⟨u.1, fun i => elem_pred_monotone (u.2 i) l⟩⟩
theorem main_structure_valuation_subgroup_factorization.mono {y} (h : main_structure_valuation_subgroup_factorization D R y) (l : R ≤ R') : main_structure_valuation_subgroup_factorization D R' y := ⟨h.1, coordinate_integrality_monotone_in_ring h.2 l⟩
theorem transcendence_period_bounds.mono {K K' : ℂ → Prop} {η : _ → Fin r → ℂ} {f : _ → κ → ℂ} (h : transcendence_period_bounds D K j η f) (l : ∀ z, K z → K' z) : transcendence_period_bounds D K' j η f :=
  h.imp fun _ => .imp fun _ u => ⟨u.1, fun i => ⟨(u.2 i).1, fun m => l _ ((u.2 i).2.1 m), (u.2 i).2.2⟩⟩
theorem galois_descent_from_polynomial_parametrization {η : _ → Fin r → ℂ} (h : galois_descent_framework.cartan_matrix_condition M k η) : good_eta_pair D M k η := ⟨h.2.2.2.1, h.2.1, fun j f => ⟨h.2.2.2.2 j f, fun ⟨P, a, b⟩ =>
  smoothness_elimination_density.K.bounded_fn_congr (smoothness_elimination_density.K.bounded_fn_weighted_homogeneous_eval (wt := 1) (fun o => (mul_one k).symm ▸ h.2.2.1 o) a) b⟩⟩
variable (f : F ≤ G) (l : R ≤ R')
include f
theorem approximation_data_approximation_hypotheses_valuation_definitions_2.mono {Γ} {u : _ → Fin r → ℂ} (h : approximation_data_approximation_hypotheses_valuation_definitions_2 F D B Γ k u) : approximation_data_approximation_hypotheses_valuation_definitions_2 G D B Γ k u :=
  ⟨⟨subgroup_index_bound_monotone_in_ring h.sz.1 (f _), h.sz.2.1.trans (f _), fun B b y c => (h.sz.2.2 B b y c).mono (f _)⟩, h.theta_specialization, h.sep⟩
theorem pointwise_valuation_closure.mono (h : pointwise_valuation_closure F) : pointwise_valuation_closure G := fun D R y s p => ⟨(h D R y s p).1.imp fun _ u => ⟨u.1, u.2.mono (f _)⟩, fun α a b c =>
  let ⟨u, v, N, w, w'⟩ := (h D R y s p).2 α a b c
  ⟨⟨u.1, fun a z => (u.2 a z).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (f _))
    (pos_of_mul_pos_left (one_pos.trans_le ((u.2 a z).trans_eq (mul_comm _ _))) (Nat.cast_nonneg _)).le)⟩, v, N, w.trans (f _), w'⟩⟩
theorem orthogonal_decomposition_approximation_hypotheses_valuation_definitions.mono (h : orthogonal_decomposition_approximation_hypotheses_valuation_definitions F) : orthogonal_decomposition_approximation_hypotheses_valuation_definitions G := fun D R s => let ⟨m, E, π, ι, a, b⟩ := h D R s
  ⟨m, E, π, ι, fun j => ⟨contracted_sum_monotone_in_ring (a j).1 (f _), (a j).2.1, degree_bound_structure_monotone_in_ring (a j).2.2.1 (f _), degree_bound_structure_monotone_in_ring (a j).2.2.2.1 (f _), (a j).2.2.2.2⟩, b⟩
theorem galois_group_compatibility.mono (h : galois_group_compatibility F) : galois_group_compatibility G := fun H D φ z M R a b c d e i j k m =>
  (h H D φ z M R a b c d e i j k m).imp fun _ u => ⟨subgroup_index_bound_monotone_in_ring u.1 (f _), u.2⟩
theorem invertible_scaling_element_exists_approximation_hypotheses_valuation_definitions.mono (h : invertible_scaling_element_exists_approximation_hypotheses_valuation_definitions F) : invertible_scaling_element_exists_approximation_hypotheses_valuation_definitions G := fun D R c a b => (h D R c a b).imp fun _ u => ⟨degree_bound_structure_monotone_in_ring u.1 (f _), degree_bound_structure_monotone_in_ring u.2.1 (f _), u.2.2⟩
omit f in
theorem iterate_approximation_hypotheses_valuation_definitions (g : fast_growing_structure F) (h : self_referential_property F) (j : ℕ) : self_referential_property F^[j + 1] := fun D R s =>
  have e : F^[j + 1] R = F (F^[j] R) := Function.iterate_succ_apply' _ _ _
  have l := iterate_monotone_in_steps g (Nat.le_add_left 1 j) R
  ⟨e ▸ (h D _ (contracted_sum_monotone_in_ring s (iterate_monotone_in_steps g j.zero_le R))).1, fun U y N v a b c i k => ((h D R s).2.1 U y N v a b c i k).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 l) (sq_nonneg _)), fun M a b => bounded_group_generation_monotone_in_radius ((h D R s).2.2 M a b) l⟩
include l
theorem Val.mono {u : _ → κ → ℂ} (h : Val F D R u) : Val G D R' u := fun B b y c => (h B (l.trans b) y c).mono (f _)
theorem good_bound_structure_approximation_hypotheses_valuation_definitions.mono (h : good_bound_structure_approximation_hypotheses_valuation_definitions F D R) : good_bound_structure_approximation_hypotheses_valuation_definitions G D R' := ⟨contracted_sum_monotone_in_ring h.sd l, fun B b Γ k n u x y z => (h.dim B (l.trans b) Γ k n u x y z).trans
  (Nat.mul_le_mul_right _ (f _)), fun B b Γ k k' u x y z => h.bounded_vanishing_extends B (l.trans b) Γ k k' u x y fun y c => z y (c.mono (f _)),
    fun B b M m => bounded_group_generation_monotone_in_radius (h.gen B (l.trans b) M m) (f _)⟩
theorem eventually_has_approximation_data.mono (h : eventually_has_approximation_data F D R) : eventually_has_approximation_data G D R' := fun B b M m =>
  let ⟨Γ, a, k, r, u, c⟩ := h B (l.trans b) M m; ⟨Γ, a, k, r, u, c.mono f⟩
theorem compatibility_condition_extension_data_boundedness.mono {P Q : ∀ (_ _ : ℕ) {r : ℕ}, (vec_2 D.n ℝ → Fin r → ℂ) → Prop} (h : compatibility_condition_extension_data_boundedness F D P R) (q : ∀ M w r η, @P M w r η → Q M w η) :
    compatibility_condition_extension_data_boundedness G D Q R' := fun B b M m x y z => let ⟨w, r, η, a, c, d, e⟩ := h B (l.trans b) M m x y z
  ⟨w, r, η, a, c.trans (f _), q _ _ _ _ d, e.mono f le_rfl⟩
end fast_growing_bounds_algebraic.irreducible_triple_structure
