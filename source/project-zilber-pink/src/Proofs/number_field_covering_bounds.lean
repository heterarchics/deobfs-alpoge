import Proofs.analytic_fiber_lifting
import Proofs.diophantine_transfer_bounds_2
import Proofs.polynomial_field_subring

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.analytic_homogeneous_polynomial_framework.number_field_extensions_and_covering
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic MvPolynomial fast_growing_bounds_algebraic.main_structure_graded_algebra_evaluation_complex
open approximation_growth_bounds (definable_set_via_polynomials complex_structure_matrix)

open IntermediateField in
theorem field_extension_degree_bound_number_field_extensions_and_covering {d b : ℕ} {K : IntermediateField ℚ ℂ} (h : graded_finite_generation d K) {ζ : ℂ} (a : vanishing_ideal_cone_geometry b ζ) :
    0 < d ∧ ∃ K', graded_finite_generation (d * b) K' ∧ ζ ∈ K' ∧ K ≤ K' ∧ K.relrank K' ≤ b := by
  obtain ⟨m, t, L, a1, a2, a3, rfl⟩ := h
  obtain ⟨P, p0, p1, -, p2⟩ := a
  have q0 := (Polynomial.map_ne_zero_iff (algebraMap ℤ L).injective_int).2 p0
  have pm_identity := (Polynomial.aeval_map_algebraMap L ζ P).trans p2
  have i : IsIntegral L ζ := IsAlgebraic.isIntegral ⟨_, q0, pm_identity⟩
  have := adjoin.finiteDimensional i
  have := Module.Free.of_divisionRing L L⟮ζ⟯
  have := Module.Free.of_divisionRing (adjoin ℚ (Set.range t)) L
  have f : Module.finrank L L⟮ζ⟯ ≤ b := (adjoin.finrank i).trans_le
    ((Polynomial.natDegree_le_of_dvd (minpoly.dvd _ ζ pm_identity) q0).trans (Polynomial.natDegree_map_le.trans p1))
  have le : L.restrictScalars ℚ ≤ (L⟮ζ⟯.restrictScalars (adjoin ℚ (Set.range t))).restrictScalars ℚ :=
    fun z m => L⟮ζ⟯.algebraMap_mem ⟨z, m⟩
  have fd : FiniteDimensional (adjoin ℚ (Set.range t)) L⟮ζ⟯ := Module.Finite.trans L L⟮ζ⟯
  refine ⟨Module.finrank_pos.trans_le a3, _, ⟨m, t, L⟮ζ⟯.restrictScalars _, a1, fd,
    (Module.finrank_mul_finrank (adjoin ℚ (Set.range t)) L L⟮ζ⟯).ge.trans (Nat.mul_le_mul a3 f), rfl⟩, mem_adjoin_simple_self L ζ, le, ?_⟩
  rw [relrank_eq_rank_of_le le]
  exact (Module.finrank_eq_rank L L⟮ζ⟯).ge.trans (Nat.cast_le.2 f)
theorem finite_set_in_number_field_number_field_extensions_and_covering (s : Finset ℂ) : ∃ d K, graded_finite_generation d K ∧ ∀ z ∈ s, z ∈ K := by
  obtain ⟨r, e, b, hb, H⟩ := approximation_growth_bounds.modular_form_submodule.bounded_adjoin_degree_over_subfield s
  obtain ⟨a1, a2⟩ := H 1 ⊥ inferInstance IntermediateField.finrank_bot.le _ fun x hx =>
    IntermediateField.mem_bot.2 ⟨⟨x, Subfield.subset_closure hx⟩, rfl⟩
  exact ⟨_, _, ⟨r, b, _, hb, a1, a2, rfl⟩, fun z m => IntermediateField.subset_adjoin (IntermediateField.adjoin ℚ (Set.range b)) _ m⟩
theorem binomial_inequality_two_three (b : ℕ) : iterated_power_tower_bounded_height_finiteness 2 b * b ≤ iterated_power_tower_bounded_height_finiteness 3 b := by
  have h := Nat.lt_two_pow_self (n := b)
  have := Nat.mul_le_pow (a := 2) (by decide) (2 ^ b)
  exact (Nat.mul_le_mul_left _ h.le).trans ((pow_add 2 (2 ^ b) b).ge.trans
    (Nat.pow_le_pow_right two_pos (show _ ≤ 2 ^ 2 ^ b by omega)))
theorem rational_num_bound {ω c c' d b e : ℕ} (d0 : 0 < d) (index_three : 0 < b) (e0 : 0 < e) (o : (ω : ℝ) ≤ c * ((d * b : ℕ) : ℝ) ^ (1 / ((b * e : ℕ) : ℝ)))
    (l : iterated_power_tower_bounded_height_finiteness 3 b * (c + 1) ^ b ≤ c') : ((iterated_power_tower_bounded_height_finiteness 2 b * (ω + 1) ^ b : ℕ) : ℝ) ≤ c' * (d : ℝ) ^ (1 / (e : ℝ)) := by
  have x1 : 1 ≤ ((d * b : ℕ) : ℝ) ^ (1 / ((b * e : ℕ) : ℝ)) := Real.one_le_rpow (Nat.one_le_cast.2 (Nat.mul_pos d0 index_three)) (by positivity)
  have c0_prime_bound := pow_le_pow_left₀ (by positivity) ((add_le_add o x1).trans_eq (add_one_mul _ _).symm) (b * e)
  rw [mul_pow, one_div, Real.rpow_inv_natCast_pow (by positivity) (Nat.mul_pos index_three e0).ne'] at c0_prime_bound
  have n0_times_c0_cubed_bound : (ω + 1) ^ (b * e) ≤ (c + 1) ^ (b * e) * (d * b) := by exact_mod_cast c0_prime_bound
  refine approximation_growth_bounds.power_inequality_bounds_2.real_kth_root_bound e0 (le_trans ?_ (Nat.mul_le_mul_right d (Nat.pow_le_pow_left ((Nat.mul_le_mul_right _ (binomial_inequality_two_three b)).trans l) e)))
  rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul]
  refine (Nat.mul_le_mul_left _ (n0_times_c0_cubed_bound.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left d (Nat.le_self_pow e0.ne' b))))).trans_eq ?_
  ring

section
variable {D : data_bundle_almost_complex_lattice_automorphic} {κ : Type} {r k l n δ : ℕ} {θ : vec_2 D.n ℝ → κ → ℂ} {θ' : Fin r → period_domain_seminorm_axiom_bundle D.L D.y₀ → ℂ} {Θ : vec_2 D.n ℝ → Fin r → ℂ}
  {a : Fin r × Fin r → MvPolynomial κ ℂ} (h : chart_data_structure D θ θ' Θ k l a) {y : vec_2 D.n ℝ} {V : Set (vec_2 D.n ℝ)} {K K' : IntermediateField ℚ ℂ}
include h
theorem main_result_step_two (u : y ∈ D.X) (P : MvPolynomial (Fin r) ℂ) :
    (∀ x ∈ span_membership_set D.L D.y₀ θ' {y}, eval x P = 0) ↔ ∀ s : ℂ, s ≠ 0 → eval (s • Θ y) P = 0 := by
  rw [h.cone y u]
  refine ⟨fun w s z => w _ ⟨y, rfl, s, z, rfl⟩, ?_⟩
  rintro w _ ⟨_, rfl, s, z, rfl⟩
  exact w s z
theorem abs_le_one_cases (u : y ∈ D.X) {ι : Type} (c : ι → Fin r) {P : MvPolynomial ι ℂ} (v : P.IsHomogeneous n) :
    (∀ j, eval (cauchy_approximation (fun i => a (c i, j)) (θ y)) P = 0) ↔ eval (Θ y ∘ c) P = 0 := by
  obtain ⟨s, s0, e⟩ := h.par y u
  have t : ∀ j, cauchy_approximation (fun i => a (c i, j)) (θ y) = (s * Θ y j ^ l) • (Θ y ∘ c) := fun j => funext fun i =>
    (congrFun e (c i, j)).trans (by simp only [Pi.smul_apply, smul_eq_mul, Function.comp]; ring)
  obtain ⟨j, z⟩ := Function.ne_iff.1 (h.inv y u).1
  simp only [t, theta_series_lie_algebra.hom_preserves_smul v]
  exact ⟨fun w => (mul_eq_zero.1 (w j)).resolve_left (pow_ne_zero _ (mul_ne_zero s0 (pow_ne_zero _ z))),
    fun w j => mul_eq_zero_of_right _ w⟩
theorem delta_le_omega_implies_covering {ω : ℝ} (c : definable_set_via_polynomials D.X Θ K δ V) (o : δ ≤ ω) : polynomially_defined_subset D.L D.y₀ θ' K ω V := by
  obtain ⟨𝒢, g, rfl⟩ := c
  refine ⟨𝒢, fun P m => ⟨(g P m).1.elim fun n v => (Nat.cast_le.2 (v.2.totalDegree_le.trans v.1)).trans o, (g P m).2⟩,
    Set.ext fun y => and_congr_right fun u => forall₂_congr fun P m => (g P m).1.elim fun n v => .trans ?_ (main_result_step_two h u P).symm⟩
  exact ⟨fun w s _ => (theta_series_lie_algebra.hom_preserves_smul v.2 s _).trans (mul_eq_zero_of_right _ w), fun w => one_smul ℂ (Θ y) ▸ w 1 one_ne_zero⟩
theorem covering_transfer_across_k (le : K ≤ K') (matrix_compatibility_under_map : ∀ m, a m ∈ morphism_compatibility_structure κ K') (c : polynomially_defined_subset D.L D.y₀ θ' K δ V) : definable_set_via_polynomials D.X θ K' (k * δ) V := by
  obtain ⟨𝒮, g, rfl⟩ := c
  refine ⟨{Q | ∃ P ∈ 𝒮, ∃ n ≤ P.totalDegree, ∃ j, Q = bind₁ (fun i => a (i, j)) (homogeneousComponent n P)}, ?_,
    Set.ext fun y => and_congr_right fun u => ⟨fun w => ?_, fun w P m => (main_result_step_two h u P).2 ((row_update_single P _).2 fun n o =>
      (abs_le_one_cases h u id (homogeneousComponent_isHomogeneous n P)).1 fun j => (theta_series_lie_algebra.eval_bind_eval _ _ _).symm.trans (w _ ⟨P, m, n, o, j, rfl⟩))⟩⟩ <;>
    rintro _ ⟨P, m, n, o, j, rfl⟩
  · exact ⟨⟨_, Nat.mul_le_mul_left _ (o.trans (Nat.cast_le.1 (g P m).1)), (homogeneousComponent_isHomogeneous n P).aeval _
      fun i => h.hom.2 _⟩, mem_range_up_iff_coeff_in_K.1 (bind_preserves_polynomials_over_field (homogeneous_component_preserves_field n (mem_range_up_iff_coeff_in_K.2 fun i => le ((g P m).2 i))) fun i => matrix_compatibility_under_map _)⟩
  · exact (theta_series_lie_algebra.eval_bind_eval _ _ _).trans ((abs_le_one_cases h u id (homogeneousComponent_isHomogeneous n P)).2 ((row_update_single P _).1 ((main_result_step_two h u P).1 (w P m)) n o) j)
theorem vanishing_via_degree_bound (c : definable_set_via_polynomials D.X θ Set.univ δ V) : ∃ δ' d K, graded_finite_generation d K ∧ definable_set_via_polynomials D.X Θ K δ' V := by
  classical
  obtain ⟨𝒢, g1, g2⟩ := def_dense_subspace_set (θ := Θ) (Y := V) (L := Set.univ) fun _ _ v w => Submodule.subset_span ⟨v, fun _ => trivial, w⟩
  obtain ⟨𝒮, g, rfl⟩ := c
  choose! j delta_x_expansion_sum using fun G m => (g1 G m).1
  obtain ⟨d, K, matrix_right_inverse, matrix_left_inverse⟩ := finite_set_in_number_field_number_field_extensions_and_covering (𝒢.biUnion coeffs)
  refine ⟨𝒢.sup j, d, K, matrix_right_inverse, 𝒢, fun G m => ⟨⟨j G, Finset.le_sup (f := j) m, delta_x_expansion_sum G m⟩, fun ν => ?_⟩, Set.ext fun y =>
    ⟨fun w => ⟨w.1, fun G m => (g1 G m).2.2 y w⟩, fun w => ⟨w.1, fun G m => ?_⟩⟩⟩
  · by_cases z : G.coeff ν = 0
    · exact z ▸ K.zero_mem
    · exact matrix_left_inverse _ (Finset.mem_biUnion.2 ⟨G, m, coeff_mem_coeffs ν z⟩)
  obtain ⟨-, t, e, P, p1, p2, two_pow_le_ack_three⟩ := h.inv y w.1
  obtain ⟨⟨n, -, v⟩, -⟩ := g G m
  have key : ∀ x ∈ D.X, eval (Θ x) (P t) ≠ 0 → (eval (Θ x) (bind₁ P G) = 0 ↔ eval (θ x) G = 0) := fun x u z => by
    have z' := (two_pow_le_ack_three x u).2 z
    rw [theta_series_lie_algebra.eval_bind_eval, show (fun i => eval (Θ x) (P i)) = (eval (Θ x) (P t) / θ x t) • θ x from funext fun i => by
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff z', mul_comm, ← (two_pow_le_ack_three x u).1 i, mul_comm], theta_series_lie_algebra.hom_preserves_smul v]
    exact mul_eq_zero_iff_left (pow_ne_zero _ (div_ne_zero z z'))
  have := g2 _ w.2 _ _ ((v.aeval P p1).mul (p1 t)) fun x u => (map_mul _ _ _).trans
    (mul_eq_zero.2 (or_iff_not_imp_right.2 fun z => (key x u.1 z).2 (u.2 G m)))
  exact (key y w.1 p2).1 ((mul_eq_zero.1 ((map_mul _ _ _).symm.trans this)).resolve_right p2)
end

theorem dim_implies_structural_property (zero_set_degree_bound_degree_bounds_and_linear_dependence : schmidt_subspace_theorem_analytic_homogeneous_polynomial_framework) (dim : rank_transfer_property) : transfer_bounded_covering := fun D M κ _ r θ θ' Θ k l a ζ ζ' b C C' infinite_place_coefficient_data ch bound_iterated k_leq_R_bound card_le_two_pow_T block_matrix_assembly al complex_norm_bound co h le Γ u g V hV => by
  obtain ⟨⟨δ, c⟩, h⟩ := h Γ u g V hV
  refine ⟨?_, fun δ d e K e0 f z c => ?_⟩
  · obtain ⟨δ', d, K, f, 𝒢, g1, g2⟩ := vanishing_via_degree_bound ch c
    obtain ⟨d', K', f', z, o⟩ := F.intermediate_field_extension_with_algebraic_element f complex_norm_bound
    exact ⟨δ', d', K', f', z, delta_le_omega_implies_covering ch ⟨𝒢, fun P m => ⟨(g1 P m).1, fun ν => o ((g1 P m).2 ν)⟩, g2⟩ le_rfl⟩
  obtain ⟨d0, K', f', z', ceil_t_pow, rk⟩ := field_extension_degree_bound_number_field_extensions_and_covering f al
  have matrix_compatibility_under_map : ∀ m, a m ∈ morphism_compatibility_structure κ K' := fun m => mem_range_up_iff_coeff_in_K.2 fun i => IntermediateField.adjoin_simple_le_iff.2 z' (co m i)
  have index_three : 0 < b := by omega
  obtain ⟨proper_subgroup_existence, ω, o, n, h⟩ := h _ _ (b * e) K' (Nat.mul_pos index_three e0) f' z' (covering_transfer_across_k ch ceil_t_pow matrix_compatibility_under_map c)
  have o' := rational_num_bound d0 index_three e0 o ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) b)).trans (le δ e))
  refine ⟨proper_subgroup_existence, (Nat.cast_le.2 (n.trans ((ω.le_succ.trans (Nat.le_self_pow index_three.ne' _)).trans
    (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))))).trans o', fun W m => ?_⟩
  obtain ⟨⟨w, w_of_EE_identity, w_of_WEx_identity, W_cubed_zero, W_Ex_zero_if_EE_eigen⟩, S, s, A, s1, s2⟩ := h W m
  choose P p0 p1 p2 using fun c : Fin (w + 2) → Fin r => zero_set_degree_bound_degree_bounds_and_linear_dependence _ κ (Fin r) θ K K' w ω k b W (fun j i => a (c i, j)) ceil_t_pow rk k_leq_R_bound
    ((Fintype.card_fin r).trans_le card_le_two_pow_T) (w_of_EE_identity.trans k_leq_R_bound) block_matrix_assembly bound_iterated W_cubed_zero fun j i => ⟨ch.hom.2 _, mem_range_up_iff_coeff_in_K.1 (matrix_compatibility_under_map _)⟩
  refine ⟨⟨_, delta_le_omega_implies_covering ch ⟨Set.range fun c => rename c (P c), Set.forall_mem_range.2 fun c => F.rename_preserves_polynomial_condition (K := K.toSubfield) (p1 c) c, rfl⟩ o',
    W_Ex_zero_if_EE_eigen _ (fun y m => ⟨w_of_WEx_identity m, Set.forall_mem_range.2 fun c => (eval_rename _ _ _).trans
      ((p1 c).1.elim fun n v => (abs_le_one_cases ch (w_of_WEx_identity m) c v.2).1 (p2 c y m))⟩) fun Y one_le_y_x y2 => dim D κ r θ θ' Θ k l a ch Y w _ y2 fun c =>
        ⟨P c, p0 c, ⟨(p1 c).1, fun _ => trivial⟩, fun y m => (eval_rename _ _ _).symm.trans ((one_le_y_x m).2 _ ⟨c, rfl⟩)⟩⟩,
    S, s, A, fun x m i => (s1 x m i).trans ?_, s2⟩
  have : C (k * δ) 1 * (d * b) ≤ C' δ 1 * d := by
    rw [mul_comm d, ← mul_assoc, mul_comm _ b]
    exact Nat.mul_le_mul_right d ((Nat.mul_le_mul ((Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)).trans (binomial_inequality_two_three b))
      (le_trans (by omega) (Nat.le_self_pow index_three.ne' _))).trans (le δ 1))
  exact_mod_cast Nat.pow_le_pow_left this infinite_place_coefficient_data
end fast_growing_bounds_algebraic.analytic_homogeneous_polynomial_framework.number_field_extensions_and_covering
