import Proofs.definable_constructible_sets
import Proofs.bounded_lattice_approximation

set_option autoImplicit false
noncomputable section
namespace diophantine_approximation_bounds_7.cyclic_vector_property_cartan_subalgebra_spectral
open almost_complex_lattice_automorphic automorphic_transfer_framework automorphic_transfer_framework.augmented_filter_structure automorphic_transfer_framework.T automorphic_transfer_framework.J MvPolynomial Filter Topology Metric Matrix
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds smooth_decay_condition)
open matrix_quadratic_form_bounds.F (proportional_entries_from)
open theta_series_lie_algebra (fixes_low_vectors co pair_well_formed optional_ordered_pair)
open theta_series_lie_algebra.N (frac_ring_poly_relation_is_symmetric eval_monomial_eq F_equivalence_transfer subset_X)
open theta_series_lie_algebra.C (relation_trans_bounded_dependence_structure)
open theta_series_lie_algebra.lie_algebra_polynomial_separation (box lie_algebra_span_property)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M b c e N : ℕ} {B : augmented_filter_structure g} {𝔲 : theta_series_lie_algebra.Sub r} {κ : Type} [Fintype κ] {θ : vec_2 B.D.n ℝ → κ → ℂ}

def point_satisfies_conditions (b : ℕ) (p : B.P r) : Prop := good_triples_height.is_bounded_matrix p.1 ∧ fast_growing_bounds_algebraic.divisibility_structure B.D b p.2
def good_dim (l : B.L r) : Set (B.P r) := {z | good_sequence_properties l z}
theorem line_set_subset_X {l : B.L r} : good_dim l ⊆ B.X r := fun _ h => automorphic_transfer_framework.L.membership_X_r_iff h.1.1 h.2.1

theorem existence_of_commuting_projection {D : data_bundle_almost_complex_lattice_automorphic} {U : nat_le_mul_class D.n} {y v} (o : D.compatible_tau_lie U y) (h : D.projection_structure_step_filtration_projection U N v) :
    LinearMap.range (v.map (Int.cast : ℤ → ℚ)).mulVecLin = U := by
  have m : ∀ a, v.map (Int.cast : ℤ → ℚ) *ᵥ a ∈ U := bounded_lattice_approximation.membership_via_generators (W := U.comap (v.map (Int.cast : ℤ → ℚ)).mulVecLin)
    fun a => by rw [Submodule.mem_comap, mulVecLin_apply, ← bounded_lattice_approximation.embedding_mul_vec]; exact (h.2 a).1
  refine le_antisymm (by rintro _ ⟨a, rfl⟩; exact m a) fun a ha => ⟨(N : ℚ)⁻¹ • a, ?_⟩
  have z := bounded_lattice_approximation.lie_module_property o (sub_mem (U.smul_mem (N : ℚ) ha) (m a)) fun w hw => by
    have := bounded_lattice_approximation.membership_via_generators (W := LinearMap.ker ((Matrix.toLinearMap₂' ℚ (transpose_relation D.L ℚ)).flip w ∘ₗ
      ((N : ℚ) • LinearMap.id - (v.map (Int.cast : ℤ → ℚ)).mulVecLin))) (fun a => by
        have := (h.2 a).2 w hw
        rw [bounded_lattice_approximation.embedding_mul_vec] at this
        exact (Matrix.toLinearMap₂'_apply' _ _ _).trans this) a
    exact (Matrix.toLinearMap₂'_apply' _ _ _).symm.trans this
  rw [map_smul, mulVecLin_apply, ← sub_eq_zero.1 z, inv_smul_smul₀ (Nat.cast_ne_zero.2 h.1.ne')]

theorem few_optimal_unfold (x : full_theorem_hypotheses) (ms : lie_algebra_span_property g r e) {b' : ℕ} (gamma_existence_2 : ∀ y : B.P r, point_satisfies_conditions b y → fast_growing_bounds_algebraic.divisibility_structure B.E b' (B.shifted_value y)) (monomial_inverse_map : fast_growing_bounds_algebraic.lie_lattice_approximation_property B.E b' c) (N : ℕ) :
    ∃ 𝒩 : Finset (Set (B.P r)), 𝒩.card ≤ (N + 2) ^ ((2 + e) * ((g + r + (g + r)) * (g + r + (g + r)) * ((g + r + (g + r)) * (g + r + (g + r)))) +
      (2 * c + 2) * (B.E.n * B.E.n)) ∧ ∀ l y, point_satisfies_conditions b y → good_sequence_properties l y → spectral_gap_data l N → good_dim l ∈ 𝒩 := by
  classical
  refine ⟨(box (g + r) ((N + 2) ^ e) ×ˢ Fintype.piFinset fun _ : Fin B.E.n × Fin B.E.n => Finset.Icc (-((c * N ^ 2 : ℕ) : ℤ)) (c * N ^ 2 : ℕ)).image
    fun t => {z | z.1 ∈ theta_series_lie_algebra.lie_algebra_polynomial_separation.affine_set t.1 ∧ B.E.good_sequence_properties (LinearMap.range ((of fun i j => t.2 (i, j)).map (Int.cast : ℤ → ℚ)).mulVecLin) (B.shifted_value z)},
    Finset.card_image_le.trans ?_, fun l y q ad ⟨s, N', s1, s2⟩ => ?_⟩
  · rw [Finset.card_product, pow_add, Fintype.card_piFinset, Finset.prod_const, Int.card_Icc, Finset.card_univ, pow_mul _ (2 * c + 2),
      Fintype.card_prod, Fintype.card_fin]
    refine Nat.mul_le_mul (good_triples_height.S.box_monotonicity _ _ _) (Nat.pow_le_pow_left ?_ _)
    have := good_triples_height.S.nat_poly_bound_growth_bound_predicates (2 * c) N 2
    have := Nat.mul_le_mul_left c (Nat.pow_le_pow_left (N.le_add_right 2) 2)
    rw [mul_assoc] at *
    omega
  obtain ⟨h, h1, h2⟩ := ms _ _ N q.1 ad.1 s
  have n := L.strong_implies_weak_condition ad.2
  obtain ⟨v, p⟩ := ((x.le_H_plus_one_times_pi _ _ _ n).2.1 N').1 s2
  have dt : theta_series_lie_algebra.N.exists_decomposition (fun x => (h x.1 x.2.1 x.2.2 : ℂ)) = theta_series_lie_algebra.cons_bit l.1 := (congrArg (Submodule.span ℂ <| Set.range ·)
    (funext fun k => Matrix.ext fun i j => (Rat.cast_intCast _).symm)).trans h2.symm
  refine Finset.mem_image.2 ⟨(fun x => h x.1 x.2.1 x.2.2, fun x => v x.1 x.2), Finset.mem_product.2 ⟨Fintype.mem_piFinset.2 fun x =>
    Finset.mem_Icc.2 (abs_le.1 (by exact_mod_cast h1 x.1 x.2.1 x.2.2)), Fintype.mem_piFinset.2 fun x => Finset.mem_Icc.2 (abs_le.1
      ((monomial_inverse_map _ _ _ _ (gamma_existence_2 y q) n p _ _).trans (by exact_mod_cast Nat.mul_le_mul_left c (Nat.pow_le_pow_left s1 2))))⟩,
    Set.ext fun z => and_congr ?_ (iff_of_eq (congrArg (B.E.good_sequence_properties · (B.shifted_value z)) (existence_of_commuting_projection n p)))⟩
  rw [theta_series_lie_algebra.lie_algebra_polynomial_separation.affine_set, dt]
  exact ⟨fun u => ⟨u.1, ad.1.2.1, u.2⟩, fun u => ⟨u.1, u.2.2⟩⟩

def eigenvalue_bound_set (Θ : B.P r → κ → ℂ) (b K : ℕ) : Prop := ∀ (l : B.L r) V (T : Finset (B.P r)), approximation_growth_bounds.definable_set_via_polynomials (B.X r) Θ Set.univ b V →
  (∀ p ∈ T, good_triples_height.is_bounded_matrix p.1 ∧ fast_growing_bounds_algebraic.divisibility_structure B.D b p.2 ∧ good_sequence_properties l p ∧ p ∈ V) → K < T.card →
    ∃ x : ℂ → B.P r, is_good_embedding_p_adic_galois_framework x ∧ x 0 ∈ T ∧ ∀ t ∈ ball (0 : ℂ) 1, x t ∈ V ∧ good_sequence_properties l (x t)
def special_theta_set (D : theta_series_lie_algebra.cell_lifting_data g r M 𝔲) (θ : vec_2 B.D.n ℝ → κ → ℂ) {w : ℕ} (c₀ : Fin D.n × κ) (j : Fin w → Fin D.n × κ) (s : Fin w → ℂ)
    (Z : theta_series_lie_algebra.poly_degree_bound_structure g r M 𝔲) (z : B.P r) : Prop := z.1 ∈ Z.main_hypotheses_bundle_automorphic_transfer_framework_2 ∩ Z.Z ∧ slice_by_index D.θ θ z c₀ ≠ 0 ∧ proportional_entries_from (slice_by_index D.θ θ) c₀ z ∘ j = s

variable (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (x₀ : full_theorem_hypotheses) {c₁ : ℝ} {𝒯} (hg : theta_series_lie_algebra.good_function_structure_probabilistic_independence_bounds g M c₁ 𝒯) {hl_bound} (hb : B.D.Base M θ hl_bound)
include a hb
theorem finsupp_of_tuple (x₀ : full_theorem_hypotheses) (m_divisible_by_three : analytic_continuation_property_automorphic_transfer_framework_2) {K : ℕ} (cn : eigenvalue_bound_set (slice_by_index (co (r := r) M) θ) b K) {W : B.P r → Prop} (h : good_point_structure_analytic_rigidity_jet_transfer (B.X r) (slice_by_index (co M) θ) b W) (l : B.L r)
    (matrix_entry_bound_conjTranspose : {z ∈ good_dim l | W z}.Countable) (T : Finset (B.P r)) (hT : ∀ p ∈ T, point_satisfies_conditions b p ∧ good_sequence_properties l p ∧ W p) : T.card ≤ K := by
  obtain ⟨P, ι, _, U, h1, h2, h3⟩ := h
  refine not_lt.1 fun k => ?_
  have m := fun p o => (h3 p (line_set_subset_X (hT p o).2.1)).1 (hT p o).2.2
  obtain ⟨x, x1, c0_prime_bound, n0_times_c0_cubed_bound⟩ := cn l _ T h1.predicate_monotone_in_radius_v2 (fun p o => ⟨(hT p o).1.1, (hT p o).1.2, (hT p o).2.1, line_set_subset_X (hT p o).2.1, (m p o).1⟩) k
  obtain ⟨y, one_le_y_x, -, y2, -⟩ := modification_preserving_properties x₀ m_divisible_by_three x1 (P := fun z => z ∈ good_dim l ∧ W z) (by
    filter_upwards [ball_mem_nhds (0 : ℂ) one_pos, eventually_all.2 fun k => (h2 k).ev
      (fun i => (theta_series_lie_algebra.N.co_preserves_analyticity a.b x1.1 M i.1).mul (theta_composition_preserves x1 hb i.2)) (implies_range_in_ball x1) ((m _ c0_prime_bound).2 k)] with t t1 t2
    exact ⟨(n0_times_c0_cubed_bound t t1).2, (h3 _ (n0_times_c0_cubed_bound t t1).1.1).2 ⟨(n0_times_c0_cubed_bound t t1).1.2, t2⟩⟩)
  obtain ⟨t, t1, t2⟩ := one_le_y_x.2.2.2
  have z0 := mem_ball_self (x := (0 : ℂ)) one_pos
  exact t2 (injectivity_of_on_ball x₀ (implies_range_in_ball one_le_y_x t t1) (implies_range_in_ball one_le_y_x 0 z0) (funext fun i => (matrix_entry_bound_conjTranspose.image fun z => to_lex_ordering z i).isTotallyDisconnected _
    (Set.image_subset_iff.2 fun t w => ⟨_, y2 t w, rfl⟩) ((convex_ball _ _).isPreconnected.image _ (composition_preserves_integrality_and_diophantine_approximation one_le_y_x i).continuousOn)
    ⟨t, t1, rfl⟩ ⟨0, z0, rfl⟩))
include hg
theorem coordinate_map_equivalence {γ δ} (u : γ ∈ theta_series_lie_algebra.star_preserves_lie_bracket g r M) (v : δ ∈ B.D.tag_of M) {z : B.P r} (m : z ∈ B.X r) (m' : map_submodule_by_linear γ δ z ∈ B.X r) :
    valid_params_probabilistic_independence_bounds (slice_by_index (co M) θ z) (slice_by_index (co M) θ (map_submodule_by_linear γ δ z)) :=
  pairwise_product_proportional_integrality_embedding_bounded ((((a.b.ps_val_galois g r M _ _ hg).mem _).1 u).2 _ m.1) ((hb.sep _ m.2 _ m'.2).2 ⟨δ, v, rfl⟩)
section
variable {D : theta_series_lie_algebra.cell_lifting_data g r M 𝔲} {w : ℕ} (c₀ : Fin D.n × κ) (j : Fin w → Fin D.n × κ) (s : Fin w → ℂ) {Z : theta_series_lie_algebra.poly_degree_bound_structure g r M 𝔲}
  (d1 : ∀ i, (D.α i).degree < b) (d2 : ∀ i, (Z.β' i).degree < b)
include d1 d2
theorem specialization_is_well_distributed : good_point_structure_analytic_rigidity_jet_transfer (B.X r) (slice_by_index (co M) θ) b (special_theta_set D θ c₀ j s Z) := by
  have n : ∀ z ∈ B.X r, co M z.1 ≠ 0 ∧ θ z.2 ≠ 0 := fun z m => ⟨theta_series_lie_algebra.C.complement_level_set_sup (a.b.ps_val_galois g r M _ _ hg) m.1, hb.model.ne _ m.2⟩
  refine ⟨fun z => ∀ o, Sum.elim (fun i z => slice_by_index D.θ θ z (j i) = s i * slice_by_index D.θ θ z c₀)
      (fun i (z : B.P r) => theta_series_lie_algebra.monomial_two_var Z.β (co M z.1) i = theta_series_lie_algebra.monomial_two_var Z.β' (co M z.1) i) o z, _, inferInstance,
    Sum.elim (fun (_ : Unit) z => slice_by_index D.θ θ z c₀ = 0) (Sum.elim (fun i z => theta_series_lie_algebra.monomial_two_var Z.β (co M z.1) i = 0)
      fun i z => theta_series_lie_algebra.monomial_two_var Z.β' (co M z.1) i = 0), definable_by_bounded_degree_polynomials.all ?_, ?_, fun z m => ?_⟩
  · rintro (i | i)
    · refine (bilinear_form_definable n (isHomogeneous_monomial 1 (D.hom (j i).1 c₀.1).1) ((isHomogeneous_monomial 1 rfl).C_mul (s i)) (d1 c₀.1)
        (j i).2 c₀.2).congr fun z _ => ?_
      rw [map_mul, eval_C, ← eval_monomial_eq, ← eval_monomial_eq, mul_assoc]; rfl
    · refine (linear_evaluation_definable n (isHomogeneous_monomial 1 (Z.deg i)) (isHomogeneous_monomial 1 rfl) (d2 i)).congr fun z _ => ?_
      rw [← eval_monomial_eq, ← eval_monomial_eq]; rfl
  · rintro (i | i | i)
    · refine (bilinear_form_definable n (isHomogeneous_monomial 1 rfl) (isHomogeneous_zero _ _ _) (d1 c₀.1) c₀.2 c₀.2).congr fun z _ => ?_
      rw [map_zero, zero_mul, ← eval_monomial_eq]; rfl
    · refine (linear_evaluation_definable n (isHomogeneous_monomial 1 (Z.deg i)) (isHomogeneous_zero _ _ _) (d2 i)).congr fun z _ => ?_
      rw [map_zero, ← eval_monomial_eq]; rfl
    · refine (linear_evaluation_definable n (isHomogeneous_monomial 1 rfl) (isHomogeneous_zero _ _ _) (d2 i)).congr fun z _ => ?_
      rw [map_zero, ← eval_monomial_eq]; rfl
  simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr]
  exact ⟨fun ⟨⟨a1, a2⟩, a3, a_le_t_minus_invR_times_J_with_Q⟩ => ⟨⟨fun i => (div_eq_iff a3).1 (congrFun a_le_t_minus_invR_times_J_with_Q i), congrFun a2.2⟩, fun _ => a3, fun i => (a1.2 i).1,
    fun i => (a1.2 i).2⟩, fun ⟨⟨a1, a2⟩, a3, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A⟩ => ⟨⟨⟨m.1, fun i => ⟨a_le_t_minus_invR_times_J_with_Q i, ackermann_bound_by_A i⟩⟩, m.1, funext a2⟩, a3 (),
      funext fun i => (div_eq_iff (a3 ())).2 (a1 i)⟩⟩
theorem countability_transfer {S : Set (B.P r)} (approximation_step_ten : S ⊆ B.X r)
    (hc : (proportional_entries_from (slice_by_index D.θ θ) c₀ '' {τ ∈ S | slice_by_index D.θ θ τ c₀ ≠ 0 ∧ proportional_entries_from (slice_by_index D.θ θ) c₀ τ ∘ j = s}).Countable) :
    {z ∈ S | special_theta_set D θ c₀ j s Z z}.Countable := by
  refine (hc.biUnion (t := fun x _ => {T ∈ B.X r | special_theta_set D θ c₀ j s Z T ∧ proportional_entries_from (slice_by_index D.θ θ) c₀ T = x}) fun x _ => ?a).mono ?b
  case b => exact fun T h => Set.mem_iUnion₂.2 ⟨_, ⟨T, ⟨h.1, h.2.2⟩, rfl⟩, approximation_step_ten h.1, h.2, rfl⟩
  rcases Set.eq_empty_or_nonempty {T ∈ B.X r | special_theta_set D θ c₀ j s Z T ∧ proportional_entries_from (slice_by_index D.θ θ) c₀ T = x} with e | ⟨T₁, a0, a1, rfl⟩
  · rw [e]; exact Set.countable_empty
  have := product_type_countable (B := B) (r := r)
  refine ((Set.countable_univ (α := matrix_quadratic_form_bounds.multiplicative_submultiplicative (g + r) × gl_int B.D.n)).image2 ((a.b.local_analytic_stratification g r M _ _ hg 𝔲 D).2 Z T₁.1 a1.1.1).2.1
    fun γ T => map_submodule_by_linear γ.1 γ.2 (T, T₁.2)).mono fun T ⟨a3, a2, e⟩ => ?_
  obtain ⟨p1, p2⟩ := automorphic_transfer_framework.M.proportional_components_decompose (u := D.θ T₁.1) (u' := D.θ T.1) (v := θ T₁.2) (v' := θ T.2) ⟨slice_by_index D.θ θ T c₀ / slice_by_index D.θ θ T₁ c₀,
    div_ne_zero a2.2.1 a1.2.1, funext fun k => ((div_eq_iff a2.2.1).1 (congrFun e k)).trans (by
      simp only [proportional_entries_from, Pi.smul_apply, smul_eq_mul, slice_by_index, top_level_sigma_equals_base]; ring)⟩ (Function.ne_iff.2 ⟨c₀, a2.2.1⟩)
  obtain ⟨γ, bound_iterated, T', k_leq_R_bound, card_le_two_pow_T⟩ := (D.sep _ a0.1 _ a3.1).1 p1
  obtain ⟨δ, block_matrix_assembly, le_two_pow_T⟩ := (hb.sep _ a0.2 _ a3.2).1 p2
  obtain rfl : T = map_submodule_by_linear γ δ (T', T₁.2) := Prod.ext card_le_two_pow_T le_two_pow_T
  exact ⟨(γ, δ), trivial, T', ⟨k_leq_R_bound, (((specialization_is_well_distributed a hg hb c₀ j s d1 d2).theta_proportionality (z := (T', T₁.2)) ⟨k_leq_R_bound.1, a0.2⟩ a3
    (coordinate_map_equivalence a hg hb bound_iterated block_matrix_assembly ⟨k_leq_R_bound.1, a0.2⟩ a3)).2 a2).1.2⟩, rfl⟩
end

variable (trace_nonneg_from_posdef : local_contractibility) (l1 : dimension_and_lattice_properties) (h3 : 3 ∣ M) (red : ∀ z ∈ B.X r, ∃ γ, fixes_low_vectors γ ∧ ∃ δ ∈ B.D.tag_of 3, point_satisfies_conditions b (map_submodule_by_linear γ δ z))
  {G : Finset (matrix_quadratic_form_bounds.multiplicative_submultiplicative (g + r) × gl_int B.D.n)} (hG : ∀ γ, fixes_low_vectors γ → ∀ δ ∈ B.D.tag_of 3, ∃ t ∈ G, fixes_low_vectors t.1 ∧ t.2 ∈ B.D.tag_of 3 ∧
    t.1⁻¹ * γ ∈ theta_series_lie_algebra.star_preserves_lie_bracket g r M ∧ t.2⁻¹ * δ ∈ B.D.tag_of M) {𝒩 : Finset (Set (B.P r))} (h_up_result : ∀ l y, point_satisfies_conditions b y → good_sequence_properties l y → spectral_gap_data l N → good_dim l ∈ 𝒩)
include x₀ trace_nonneg_from_posdef l1 red hG h_up_result
theorem p_adic_norm_formula {S : Set (B.P r)} (h : bound_predicate M S N) {q : B.P r} (hq : q ∈ S) : ∃ t ∈ G, ∃ l y, fixes_low_vectors t.1 ∧ t.2 ∈ B.D.tag_of 3 ∧ good_dim l ∈ 𝒩 ∧ point_satisfies_conditions b y ∧
    good_sequence_properties l y ∧ valid_params_probabilistic_independence_bounds (slice_by_index (co M) θ q) (slice_by_index (co M) θ (map_submodule_by_linear t.1⁻¹ t.2⁻¹ y)) ∧ S = augmented_filter_structure.jet_universe_contains_special_set M (map_submodule_by_linear t.1⁻¹ t.2⁻¹ '' good_dim l) := by
  have L := (l1 g r B).2
  have wd : ∀ l x, good_sequence_properties l x → shifted_set l x = good_dim l := fun l x h => Set.ext ((L l x).1 h).2
  have mm : ∀ {γ δ}, γ ∈ theta_series_lie_algebra.star_preserves_lie_bracket g r M → δ ∈ B.D.tag_of M → ∀ p ∈ B.X r, map_submodule_by_linear γ δ p ∈ B.X r := fun u v p h =>
    ⟨theta_series_lie_algebra.group_action_preserves_subset a.G a.l (theta_series_lie_algebra.bounded_element_satisfies_condition a.l u) h.1, good_tuple_structure_polynomial_representation_and_determinant_solvers.group_action_preserves_subset x₀.lv v h.2⟩
  obtain ⟨l, x, a₀, z, rfl⟩ := h
  rw [wd l x a₀] at hq ⊢
  obtain ⟨ε, e1, ε', e2, x, ad, rfl⟩ := hq
  obtain ⟨γ, i, δ, d, integrality_conditions_main⟩ := red x (line_set_subset_X ad)
  obtain ⟨_, -, -, -, t⟩ := (trace_nonneg_from_posdef g r B).1 γ i δ d
  obtain ⟨l', -, -, t1, t2⟩ := t l
  obtain ⟨-, sum_bounded_by_next_growth, opaque_implication_3, -⟩ := t2 x ((L l x).1 ad).1
  rw [wd l x ad, wd l' _ (sum_bounded_by_next_growth ad)] at opaque_implication_3
  obtain ⟨t, u1, double_submodule_via_product, triple_product_of_t_minus_one_is_zero, u4, h_snd_bound⟩ := hG γ i δ d
  refine ⟨t, u1, l', map_submodule_by_linear γ δ x, double_submodule_via_product, triple_product_of_t_minus_one_is_zero, h_up_result _ _ integrality_conditions_main (sum_bounded_by_next_growth ad) (t1 N z), integrality_conditions_main, sum_bounded_by_next_growth ad, ?_, ?_⟩
  · rw [← transitivity_of a i (theta_series_lie_algebra.units_inv a.l double_submodule_via_product) _ _ (line_set_subset_X ad)]
    exact relation_trans_bounded_dependence_structure (frac_ring_poly_relation_is_symmetric (coordinate_map_equivalence a hg hb e1 e2 (line_set_subset_X ad) (mm e1 e2 _ (line_set_subset_X ad)))) (coordinate_map_equivalence a hg hb u4 h_snd_bound (line_set_subset_X ad) (mm u4 h_snd_bound _ (line_set_subset_X ad)))
  · rw [← opaque_implication_3, Set.image_image, Set.image_congr fun y (h : y ∈ good_dim l) => (transitivity_of a i (theta_series_lie_algebra.units_inv a.l double_submodule_via_product) _ _ (line_set_subset_X h)).symm]
    refine Set.Subset.antisymm ((orbit_map_monotone fun y hy => ?_).trans (hull_idempotent_subset a ?_)) ((orbit_map_monotone ?_).trans (hull_idempotent_subset a line_set_subset_X))
    · exact ⟨_, inv_mem u4, _, inv_mem h_snd_bound, _, ⟨y, hy, rfl⟩, (inverse_cancels a (theta_series_lie_algebra.bounded_element_satisfies_condition a.l u4) _ (line_set_subset_X hy)).symm⟩
    · rintro _ ⟨y, hy, rfl⟩
      exact mm u4 h_snd_bound _ (line_set_subset_X hy)
    · rintro _ ⟨y, hy, rfl⟩
      exact ⟨_, u4, _, h_snd_bound, y, hy, rfl⟩

theorem ncard_bound_by_box : {S : Set (B.P r) | is_toric_image_set M 𝔲 S ∧ bound_predicate M S N}.ncard ≤ G.card * 𝒩.card := by
  classical
  rw [← Finset.card_product]
  refine le_trans (Set.ncard_le_ncard (fun S h => ?_) (Finset.finite_toSet _)) ((Set.ncard_coe_finset _).trans_le
    (Finset.card_image_le (f := fun x => augmented_filter_structure.jet_universe_contains_special_set M (map_submodule_by_linear x.1.1⁻¹ x.1.2⁻¹ '' x.2))))
  obtain ⟨l, T, ad, -, e⟩ := id h.2
  obtain ⟨t, a1, l, -, -, -, a2, -, -, -, a3⟩ := p_adic_norm_formula a x₀ hg hb trace_nonneg_from_posdef l1 red hG h_up_result h.2
    (e.ge (element_in_closure (((((l1 g r B).2 l T).1 ad).2 T).2 ad)))
  exact Finset.mem_image.2 ⟨(t, good_dim l), Finset.mem_product.2 ⟨a1, a2⟩, a3.symm⟩

theorem main_cardinality_bound_definable_cardinality_bounds (m_divisible_by_three : analytic_continuation_property_automorphic_transfer_framework_2) {K w : ℕ} (cn : eigenvalue_bound_set (slice_by_index (co (r := r) M) θ) b K) (D : theta_series_lie_algebra.cell_lifting_data g r M 𝔲) (d1 : ∀ i, (D.α i).degree < b) (d3 : 1 < b)
    {S : Set (B.P r)} (cl : matrix_quadratic_form_bounds.F.ring_like_structure_on_relation (B.X r) (matrix_quadratic_form_bounds.F.theta_specialization (slice_by_index D.θ θ)) S) (h : bound_predicate M S N) (c₀ : Fin D.n × κ) (j : Fin w → Fin D.n × κ)
    (s : Fin w → ℂ) (hc : (proportional_entries_from (slice_by_index D.θ θ) c₀ '' {τ ∈ S | slice_by_index D.θ θ τ c₀ ≠ 0 ∧ proportional_entries_from (slice_by_index D.θ θ) c₀ τ ∘ j = s}).Countable)
    (Q : Finset (B.P r)) (h1 : ∀ p ∈ Q, p ∈ S ∧ slice_by_index D.θ θ p c₀ ≠ 0 ∧ proportional_entries_from (slice_by_index D.θ θ) c₀ p ∘ j = s)
    (h2 : ∀ p ∈ Q, ∀ q ∈ Q, valid_params_probabilistic_independence_bounds (slice_by_index D.θ θ p) (slice_by_index D.θ θ q) → p = q) :
    Q.card ≤ K * (Fintype.card (optional_ordered_pair r → matrix_quadratic_form_bounds.separating_model_data g M) * (G.card * 𝒩.card)) := by
  classical
  have graded_alg_hom_iterated := a.b.ps_val_galois g r M _ _ hg
  choose Z integer_matrix_one total_scale using theta_series_lie_algebra.C.symmetric_subgroup_cover (g := g) (M := M) D.symm
  have d2 : ∀ o i, ((Z o).β' i).degree < b := fun o i => (integer_matrix_one o i).trans_lt d3
  obtain ⟨n, hn⟩ := theta_series_lie_algebra.C.exists_uniform_degree D
  have key : ∀ p : Q, ∃ o, ∃ t ∈ G, ∃ l y, fixes_low_vectors t.1 ∧ t.2 ∈ B.D.tag_of 3 ∧ good_dim l ∈ 𝒩 ∧ point_satisfies_conditions b y ∧ good_sequence_properties l y ∧
      S = augmented_filter_structure.jet_universe_contains_special_set M (map_submodule_by_linear t.1⁻¹ t.2⁻¹ '' good_dim l) ∧ special_theta_set D θ c₀ j s (Z o) (map_submodule_by_linear t.1⁻¹ t.2⁻¹ y) ∧
        valid_params_probabilistic_independence_bounds (slice_by_index D.θ θ p) (slice_by_index D.θ θ (map_submodule_by_linear t.1⁻¹ t.2⁻¹ y)) := fun ⟨p, hp⟩ => by
    obtain ⟨a1, a2, a3⟩ := h1 p hp
    have m := subset_X cl a1
    choose o ho using (graded_alg_hom_iterated.off p.1 m.1).2
    obtain ⟨card_le_two_pow_T, -, -, _, -, block_matrix_assembly⟩ := (a.b.local_analytic_stratification g r M _ _ hg 𝔲 D).2 _ p.1 (total_scale o p.1 m.1 ho)
    obtain ⟨-, -, -, shift_two⟩ := ((a.l.orbit_stabilizer_axioms_2 g r).2.2 p.1 m.1).2.2.2.2.2 𝔲 D.symm
    obtain ⟨q, q_bracket_bound, pm_identity⟩ : ∃ q ∈ theta_series_lie_algebra.shifted_set (pair_well_formed g 𝔲) p.1, q ∈ (Z o).Z :=
      ⟨_, shift_two.ge ⟨_, (block_matrix_assembly.self_of_nhdsWithin m.1).1, rfl⟩, (block_matrix_assembly.self_of_nhdsWithin m.1).2⟩
    have secondary_hypotheses_implication : valid_params_probabilistic_independence_bounds (slice_by_index D.θ θ p) (slice_by_index D.θ θ (q, p.2)) :=
      pairwise_product_proportional_integrality_embedding_bounded ((D.sep _ m.1 q q_bracket_bound.1).2 (theta_series_lie_algebra.element_in_closure _ q_bracket_bound)) ⟨1, one_ne_zero, (one_smul _ _).symm⟩
    obtain ⟨t, ht, l, y, i, d, one_le_y_x, y2, h_zero_set_cover, def_delta_weighted_term, h_self_of_nhds_2⟩ := p_adic_norm_formula a x₀ hg hb trace_nonneg_from_posdef l1 red hG h_up_result h (F_equivalence_transfer cl a1 (b := (q, p.2)) ⟨q_bracket_bound.1, m.2⟩ secondary_hypotheses_implication)
    have m' : map_submodule_by_linear t.1⁻¹ t.2⁻¹ y ∈ B.X r := subset_X cl (h_self_of_nhds_2.ge (element_in_closure ⟨y, h_zero_set_cover, rfl⟩))
    obtain ⟨h_pred, h_growth_bound_9⟩ := automorphic_transfer_framework.M.proportional_components_decompose def_delta_weighted_term (univariate_slice_nonzero (theta_series_lie_algebra.C.complement_level_set_sup graded_alg_hom_iterated m'.1) (hb.model.ne _ m'.2))
    refine ⟨o, t, ht, l, y, i, d, one_le_y_x, y2, h_zero_set_cover, h_self_of_nhds_2, ((specialization_is_well_distributed a hg hb c₀ j s d1 (d2 o)).theta_proportionality (z := (q, p.2)) ⟨q_bracket_bound.1, m.2⟩ m' def_delta_weighted_term).1
      ⟨⟨card_le_two_pow_T q_bracket_bound, pm_identity⟩, ?_⟩, relation_trans_bounded_dependence_structure secondary_hypotheses_implication (pairwise_product_proportional_integrality_embedding_bounded (theta_series_lie_algebra.C.weighted_degree_preservation hn h_pred) h_growth_bound_9)⟩
    obtain ⟨t, t0, e⟩ := secondary_hypotheses_implication
    refine ⟨by rw [e]; exact mul_ne_zero t0 a2, Eq.trans (funext fun k => ?_) a3⟩
    simp only [Function.comp, proportional_entries_from, e, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ t0]
  choose o t matrix_right_inverse l y matrix_left_inverse unit_shift_lemma pair_four_eq_neg_2 K_difference_in_span bounded_isotropic_set_cardinality ackermann_7_realization ackermann_8_realization ackermann_9_realization using key
  rw [← Fintype.card_coe Q, ← Finset.card_univ (α := Q), ← Finset.card_univ (α := optional_ordered_pair r → matrix_quadratic_form_bounds.separating_model_data g M), ← Finset.card_product,
    ← Finset.card_product]
  refine Finset.card_le_mul_card_image_of_maps_to (f := fun p => (o p, t p, good_dim (l p))) (fun p _ => Finset.mem_product.2
    ⟨Finset.mem_univ _, Finset.mem_product.2 ⟨matrix_right_inverse p, pair_four_eq_neg_2 p⟩⟩) K fun x _ => not_lt.1 fun hC => ?_
  obtain ⟨p₁, U, hC, hU⟩ : ∃ (p₁ : Q) (U : Finset Q), K < U.card ∧ ∀ p ∈ U, o p = o p₁ ∧ t p = t p₁ ∧ good_dim (l p) = good_dim (l p₁) := by
    obtain ⟨p₁, hp₁⟩ := Finset.card_pos.1 (Nat.zero_lt_of_lt hC)
    exact ⟨p₁, _, hC, fun p hp => by
      simpa only [Prod.mk.injEq] using (Finset.mem_filter.1 hp).2.trans (Finset.mem_filter.1 hp₁).2.symm⟩
  have i := theta_series_lie_algebra.units_inv a.l (matrix_left_inverse p₁)
  have matrix_entry_bound_conjTranspose := (countability_transfer a hg hb c₀ j s d1 (d2 (o p₁)) (subset_X cl) hc).image (map_submodule_by_linear (B := B) (t p₁).1⁻¹⁻¹ (t p₁).2⁻¹⁻¹)
  replace matrix_entry_bound_conjTranspose : {z ∈ good_dim (l p₁) | special_theta_set D θ c₀ j s (Z (o p₁)) (map_submodule_by_linear (t p₁).1⁻¹ (t p₁).2⁻¹ z)}.Countable := by
    refine matrix_entry_bound_conjTranspose.mono fun z u => ?_
    exact ⟨_, ⟨(ackermann_7_realization p₁).ge (element_in_closure ⟨z, u.1, rfl⟩), u.2⟩, inverse_cancels a i _ (line_set_subset_X u.1)⟩
  have := finsupp_of_tuple a hb x₀ m_divisible_by_three cn ((specialization_is_well_distributed a hg hb c₀ j s d1 (d2 (o p₁))).pull (height_inv_real_le_two a x₀ hg.compatible_structure_canonical_family.1 (dvd_trans ⟨2, rfl⟩ hg.compatible_structure_canonical_family.2.1) hb i
    (inv_mem (unit_shift_lemma p₁)))) (l p₁) matrix_entry_bound_conjTranspose (U.image y)
    (Finset.forall_mem_image.2 fun p hp => ⟨K_difference_in_span p, (hU p hp).2.2.le (bounded_isotropic_set_cardinality p), by rw [← (hU p hp).1, ← (hU p hp).2.1]; exact ackermann_8_realization p⟩)
  rw [Finset.card_image_of_injOn fun p hp p' hp' e => Subtype.ext (h2 _ p.2 _ p'.2 (relation_trans_bounded_dependence_structure (ackermann_9_realization p) (by
    rw [e, (hU p hp).2.1, ← (hU p' hp').2.1]; exact frac_ring_poly_relation_is_symmetric (ackermann_9_realization p'))))] at this
  omega
end diophantine_approximation_bounds_7.cyclic_vector_property_cartan_subalgebra_spectral
