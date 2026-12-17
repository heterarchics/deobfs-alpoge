import Proofs.bounded_fibration
import Proofs.diophantine_approximation_6
import Proofs.polynomial_system_reduction
import Proofs.diagonalization_degree_one
import Proofs.parameter_relation_monotone
import Proofs.lie_algebra_group_action

set_option autoImplicit false
noncomputable section
namespace good_triples_height.siegel_parabolic_covering
open matrix_quadratic_form_bounds Matrix MvPolynomial
open approximation_growth_bounds (growth_param_conditions E iterated_power_tower_bounded_height_finiteness Le tower_succ_recurrence E_succ_eq E_add_cancel E_monotone E_mono_left E_geq_R_monotone_lower_bound le_R_implies_le_E le_one_of_le_enum)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem ackermann_upper_bound (k x : ℕ) : iterated_power_tower_bounded_height_finiteness k x ≤ ack 4 (x + k) := by
  induction k with
  | zero => exact (lt_ack_right 4 x).le
  | succ k ih =>
    rw [← add_assoc, show 4 = 3 + 1 from rfl, ack_succ_succ, ack_three, tower_succ_recurrence, pow_add]
    have h1 : 2 ^ iterated_power_tower_bounded_height_finiteness k x ≤ 2 ^ ack (3 + 1) (x + k) := Nat.pow_le_pow_right two_pos ih
    have h2 := Nat.two_pow_pos (ack (3 + 1) (x + k))
    generalize 2 ^ ack (3 + 1) (x + k) = y at h1 h2 ⊢
    generalize 2 ^ iterated_power_tower_bounded_height_finiteness k x = z at h1 ⊢
    omega
theorem E_ackermann5_bound (x k : ℕ) : E k x ≤ ack 5 (x + 2 * k) := by
  induction k with
  | zero => exact (lt_ack_right 5 x).le
  | succ k ih =>
    rw [show x + 2 * (k + 1) = x + 2 * k + 1 + 1 by ring, show 5 = 4 + 1 from rfl, ack_succ_succ, ack_succ_succ, E_succ_eq]
    refine (ackermann_upper_bound _ _).trans (ack_le_ack le_rfl (le_trans ?_ (ack_le_ack (show 2 ≤ 4 by norm_num) ih)))
    rw [ack_two]; omega
theorem rational_num_bound {R c x M D μ ω : ℕ} {H : ℝ} (h0 : 0 ≤ H) (bad_reduction_condition : 1 ≤ R) (hμ : μ ≤ R) (hM : M ≤ R)
    (hω : (ω : ℝ) ≤ (D + μ * H + 2) ^ c) (hx : 2 * ((R + 1) * c) + 2 * R ≤ x) :
    (ω : ℝ) ≤ (D + H + 2) ^ x ∧ ((ω * ω : ℕ) : ℝ) ≤ (D + H + 2) ^ x ∧ ((M ^ 2 * ω : ℕ) : ℝ) ≤ (D + H + 2) ^ x := by
  have d0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  have y2 : (2 : ℝ) ≤ D + H + 2 := by linarith
  have r1 : (1 : ℝ) ≤ R := by exact_mod_cast bad_reduction_condition
  have m1 : (μ : ℝ) ≤ R := by exact_mod_cast hμ
  have double_poly_map : (M : ℝ) ≤ R := by exact_mod_cast hM
  have a : D + μ * H + 2 ≤ R * (D + H + 2) := by nlinarith [mul_le_mul_of_nonneg_right m1 h0]
  have a0 : 0 ≤ D + μ * H + 2 := by positivity
  generalize D + H + 2 = y at *
  have b : (R : ℝ) ≤ y ^ R := le_trans (by exact_mod_cast Nat.lt_two_pow_self.le) (pow_le_pow_left₀ zero_le_two y2 R)
  have one_le_y_x : (1 : ℝ) ≤ y := by linarith
  have w : (ω : ℝ) ≤ y ^ ((R + 1) * c) := by
    rw [pow_mul, pow_succ]
    exact hω.trans (pow_le_pow_left₀ a0 (a.trans (mul_le_mul_of_nonneg_right b (by linarith))) c)
  refine ⟨w.trans (pow_le_pow_right₀ one_le_y_x (by omega)), ?_, ?_⟩ <;> push_cast
  · refine (mul_le_mul w w (Nat.cast_nonneg _) (by positivity)).trans ?_
    rw [← pow_add]; exact pow_le_pow_right₀ one_le_y_x (by omega)
  · refine (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) (double_poly_map.trans b) 2) w (Nat.cast_nonneg _) (by positivity)).trans ?_
    rw [← pow_mul, ← pow_add]; exact pow_le_pow_right₀ one_le_y_x (by omega)
theorem n_and_delta_power_bounded_by_E {x g r M δ n : ℕ} (pair_set_bounded_dependence_structure : growth_param_conditions x) (h1 : g ≤ x) (h2 : r ≤ x) (h3 : M ≤ x) (h4 : δ ≤ x)
    (h : n ≤ (r * r + 1) * M ^ (g + g)) : n ≤ E 1 x ∧ (δ + 1) ^ n ≤ E 1 x ∧ (δ + 1) ^ n * (δ + 1) ^ n ≤ E 1 x := by
  have c1 : Le 3 x (r * r + 1) := Le.add (j := 2) (Le.mul (j := 1) (Le.le_of_le_R h2) (Le.le_of_le_R h2)) Le.rational_num_bound
  have c2 : Le 3 x (M ^ (g + g)) := Le.pow (j := 1) (Le.le_of_le_R h3) (Le.add (j := 0) (Le.le_of_le_R h1) (Le.le_of_le_R h1))
  have cn : Le 4 x n := Le.Le_antitone h (Le.mul c1 c2)
  have cp : Le 6 x ((δ + 1) ^ n) := Le.pow (j := 4) (Le.add (j := 3) (Le.le_of_le_R h4) Le.rational_num_bound) cn
  have int_to_rat_coe : Le 7 x ((δ + 1) ^ n * (δ + 1) ^ n) := Le.mul cp cp
  exact ⟨le_one_of_le_enum pair_set_bounded_dependence_structure (Le.mono cn), le_one_of_le_enum pair_set_bounded_dependence_structure (Le.mono cp), le_one_of_le_enum pair_set_bounded_dependence_structure (Le.mono int_to_rat_coe)⟩
theorem linear_bound_by_E {R c : ℕ} (quarter_min : growth_param_conditions c) (h : R ≤ c) : 2 * ((R + 1) * c) + 2 * R ≤ E 1 c := by
  have c1 : Le 3 c (2 * ((R + 1) * c)) :=
    Le.mul (j := 2) Le.rational_num_bound (Le.mul (j := 1) (Le.add (j := 0) (Le.le_of_le_R h) Le.rational_num_bound) (Le.le_of_le_R le_rfl))
  have c2 : Le 3 c (2 * R) := Le.mul (j := 2) Le.rational_num_bound (Le.le_of_le_R h)
  exact le_one_of_le_enum quarter_min (Le.mono (Le.add c1 c2))
theorem scaling {g r M δ n : ℕ} (bM : growth_param_conditions M) (h : n ≤ (r * r + 1) * M ^ (g + g)) : ∃ R, growth_param_conditions R ∧ M + g + r + δ ≤ R ∧
    E 95 M ≤ R ∧ n ≤ R ∧ (δ + 1) ^ n ≤ R ∧ (δ + 1) ^ n * (δ + 1) ^ n ≤ R ∧
    2 * ((R + 1) * E (600 * ((g + r) ^ 2 + 3)) R) + 2 * R ≤ finsupp_of_fin_function g r M δ := by
  have e : M + g + r + δ + 2 * (1 + 600 * ((g + r) ^ 2 + 3) + 95) ≤ M + δ + 1500 * (g + r + 2) ^ 2 := by nlinarith
  obtain ⟨x, hx⟩ : ∃ x, x = M + g + r + δ := ⟨_, rfl⟩
  rw [← hx] at e ⊢
  have pair_set_bounded_dependence_structure : growth_param_conditions x := bM.mono (by omega)
  obtain ⟨a, b, c⟩ := n_and_delta_power_bounded_by_E pair_set_bounded_dependence_structure (δ := δ) (by omega) (by omega) (by omega) (by omega) h
  have u : E 1 x ≤ E 95 x := E_mono_left (by norm_num) x
  refine ⟨E 95 x, pair_set_bounded_dependence_structure.E 95, E_geq_R_monotone_lower_bound 95 x, E_monotone 95 (by omega), a.trans u, b.trans u, c.trans u,
    (linear_bound_by_E ((pair_set_bounded_dependence_structure.E 95).E _) (E_geq_R_monotone_lower_bound _ _)).trans ?_⟩
  rw [E_add_cancel, E_add_cancel]
  exact (E_ackermann5_bound _ _).trans (ack_le_ack le_rfl e)
theorem dim_and_rank_invariant_under_eq {A : Type} {X : Set A} {𝓕 𝓕' : Set (A → ℂ)} (h : F.ring_like_structure_on_relation X 𝓕 = F.ring_like_structure_on_relation X 𝓕') (is_toric_image_set : Set A → Prop) :
    F.dim X 𝓕 = F.dim X 𝓕' ∧ F.is_maximal_irreducible_in X 𝓕 is_toric_image_set = F.is_maximal_irreducible_in X 𝓕' is_toric_image_set := by
  have a : F.is_irreducible_component_irreducible_component_dimension_3 X 𝓕 = F.is_irreducible_component_irreducible_component_dimension_3 X 𝓕' := by unfold F.is_irreducible_component_irreducible_component_dimension_3; rw [h]
  have b : F.dim X 𝓕 = F.dim X 𝓕' := by unfold F.dim F.irreducible_chain_indices; rw [a]
  exact ⟨b, by unfold F.is_maximal_irreducible_in F.codimension_irreducible_component_dimension_3; rw [a, b]⟩
theorem coordinate_recovery {g r : ℕ} (M : ℕ) (T : triplet_structure (g + r)) : evaluated_family_in_kernel M T = theta_series_lie_algebra.co M (theta_series_lie_algebra.siegel_parabolic_covering.scaled_matrix (M : ℚ)⁻¹ T) := by
  have : ∀ i : Fin (g + r), theta_series_lie_algebra.siegel_parabolic_covering.specialized_vector g (M : ℚ)⁻¹ i = Fin.addCases (fun _ => 1) (fun _ => (M : ℂ)⁻¹) i := fun i => by
    induction i using Fin.addCases <;> simp [theta_series_lie_algebra.siegel_parabolic_covering.specialized_vector]
  simp only [evaluated_family_in_kernel, theta_series_lie_algebra.siegel_parabolic_covering.scaled_matrix, this]
theorem card_bound_finite_set (g r M : ℕ) : Fintype.card (theta_series_lie_algebra.coefficient_sum_type g r M) ≤ (r * r + 1) * M ^ (g + g) := by
  rw [Fintype.card_prod, Fintype.card_option]
  exact Nat.mul_le_mul (Nat.succ_le_succ ((Fintype.card_subtype_le _).trans (by simp))) (by simp)
theorem exists_homogeneous_vanishing_poly {A ι : Type} {x : A → ι → ℂ} {𝒲 : Set (Set A)} (f : 𝒲.Finite) {ω : ℕ} (c : 𝒲.ncard ≤ ω)
    (h : ∀ W ∈ 𝒲, ∃ P : MvPolynomial ι ℂ, P ≠ 0 ∧ approximation_growth_bounds.complex_structure_matrix Set.univ ω P ∧ ∀ p ∈ W, eval (x p) P = 0) :
    ∃ (e : ℕ) (P : MvPolynomial ι ℂ), e ≤ ω * ω ∧ P ≠ 0 ∧ P.IsHomogeneous e ∧ ∀ p ∈ ⋃₀ 𝒲, eval (x p) P = 0 := by
  have := f.fintype
  choose P p1 p2 two_pow_le_ack_three using fun W : 𝒲 => h W W.2
  choose k matrix_right_inverse matrix_left_inverse using fun W => (p2 W).1
  refine ⟨∑ W, k W, ∏ W, P W, (Finset.sum_le_card_nsmul _ _ ω fun W _ => matrix_right_inverse W).trans (Nat.mul_le_mul_right _ ?_),
    Finset.prod_ne_zero_iff.2 fun W _ => p1 W, IsHomogeneous.prod _ _ _ fun W _ => matrix_left_inverse W, fun p ⟨W, a, b⟩ => ?_⟩
  · rwa [Finset.card_univ, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  · rw [map_prod]; exact Finset.prod_eq_zero (Finset.mem_univ ⟨W, a⟩) (two_pow_le_ack_three _ p b)

def sl2_decomposition_existence : Prop := ∀ g M, OpSubgroupStructure 6 g M → ∀ r 𝔲 (D : theta_series_lie_algebra.cell_lifting_data g r M 𝔲),
  F.Spec (theta_series_lie_algebra.extended_siegel_domain g r) D.θ D.is_toric_image_set D.closure_transfer_across_spans D.bound_predicate (ex (1 / (2 * M ^ 2)))
end good_triples_height.siegel_parabolic_covering
namespace theta_series_lie_algebra.siegel_parabolic_covering
open matrix_quadratic_form_bounds Matrix MvPolynomial good_triples_height good_triples_height.siegel_parabolic_covering
open approximation_growth_bounds (growth_param_conditions E iterated_power_tower_bounded_height_finiteness Le E_add_cancel E_monotone E_mono_left E_geq_R_monotone_lower_bound le_R_implies_le_E le_one_of_le_enum)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem main_bound (G : composite_prop_bundle) (l : symplectic_orbit_axioms_bundle) {g r M ω : ℕ} (hM : 0 < M) (Γ : Subgroup (multiplicative_submultiplicative (g + r))) {𝔥 : Lie (g + r)}
    {T : triplet_structure (g + r)} (a : good_sequence_properties 𝔥 T) (z : spectral_gap_data 𝔥 ω) {x : ℝ} (hx : ((M ^ 2 * ω : ℕ) : ℝ) ≤ x) :
    lattice_invariant_set Γ x (relation_image_theta_series_lie_algebra (gamma_equivalence Γ) (scaled_matrix (M : ℚ) '' shifted_set 𝔥 T)) := by
  have H : derivation_basis_structure := ⟨G.f.gram_det_bounds, G.f.diff_order_2, l.seminorm_axioms_2, l.symplectic_embedding_axioms_2, l.orbit_decomposition_axioms_2, l.complex_conjugation_axioms_2⟩
  have n : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  obtain ⟨δ, p, z⟩ := z
  obtain ⟨𝔨, c⟩ := exists_equivariant_conjugate G δ 𝔥
  obtain ⟨-, a1, w_of_EE_identity, -⟩ := (approx_trace_zero G l p c).2.2 T a.1
  obtain ⟨γ₀, b, κ, d⟩ := H.c_vertex_element (units_inv l p)
  obtain ⟨γ, e, -⟩ := H.lift M d
  obtain ⟨x1, c0_prime_bound, -, -, n0_times_c0_cubed_bound⟩ := (l.rational_pullback_bounds g r r ((M : ℚ) • 1)).1 _ (a1 a).1
  obtain ⟨delta_le_v0_times_two_pow_T, n_is_positive_choice_cardinality_bounds, -⟩ := n0_times_c0_cubed_bound 𝔨 ((a1 a).top_divides_y0 l)
  have a2 : good_sequence_properties (filter_add_step ((M : ℚ) • 1 : neighborhood_structure r ℚ) 𝔨) _ := ((l.orbit_stabilizer_axioms_2 g r).2.2 _ x1).1.up
    (c0_prime_bound.le.trans (LieSubalgebra.lieSpan_mono fun _ ⟨c, a', v, S, s, t⟩ => ⟨c, a', v, S, (a1 a).point_stabilizer_le_submodule l s, t⟩)) delta_le_v0_times_two_pow_T.2.1
  refine ⟨γ, filter_add_step ((M : ℚ) • 1 : neighborhood_structure r ℚ) 𝔨, e.h_fixes_low_vectors, congrArg _ ?_, fun A hA => Submodule.span_mono ?_
    (bounded_span_after_conjugation l.seminorm_axioms_2 l.rational_pullback_bounds (ω := ω) hM (a1 a).2.1 (fun B hB => ?_) A hA)⟩
  · rw [← (((l.orbit_stabilizer_axioms_2 g r).2.2 _ x1).2.2.1 _ a2).2, ← n_is_positive_choice_cardinality_bounds, ← w_of_EE_identity, Set.image_image, Set.image_image]
    refine Set.image_congr fun y hy => ?_
    have m := group_action_preserves_subset G l p hy.1
    have := H.opaque_ext_implies_bound hM d e (H.scaling_preserves_structure_properties (M : ℚ) m).1
    rw [graded_scaling_inverse (inv_mul_cancel₀ n), action_inv_right G l p hy.1] at this
    rw [← (H.scaling_preserves_structure_properties (M : ℚ) m).2.2.2.1]
    exact (congrArg (scaled_matrix (M : ℚ)) this.symm).trans (graded_scaling_inverse (mul_inv_cancel₀ n) _)
  · rintro B ⟨bound_iterated, Z, k_leq_R_bound, card_le_two_pow_T⟩
    exact ⟨bound_iterated, Z, k_leq_R_bound, fun i j => le_trans (by exact_mod_cast card_le_two_pow_T i j) hx⟩
  · have u : IsUnit (omega_is_good δ.1).det := pade_approximation_main.positive_definite_implies_invertible_det ((l.symplectic_embedding_axioms_2 g r).2.2.1 δ p).1
    have hA := z ((c _).2 (by rwa [pade_approximation_main.conjugation_involutive_bounded_integer_lifts_and_rational_submodules u]))
    rw [← pade_approximation_main.conjugation_involutive_bounded_integer_lifts_and_rational_submodules u B]
    refine (Submodule.mem_comap (f := (LinearMap.mulRight ℚ (omega_is_good δ.1)⁻¹).comp
      (LinearMap.mulLeft ℚ (omega_is_good δ.1)))).1 (Submodule.span_le.2 ?_ hA)
    rintro A ⟨y, Z, integer_matrix_one, total_scale⟩
    exact Submodule.mem_comap.2 <| Submodule.subset_span ⟨(c A).1 y, Z, by rw [total_scale, norm_inv_unit]; rfl, integer_matrix_one⟩

theorem main_bounded_degree_covering (z : instantiated_finiteness_property) {g r M : ℕ} (lv : OpSubgroupStructure 9 g M) (D : cell_lifting_data g r M ⊥) (e : Fin D.n ≃ coefficient_sum_type g r M)
    (d1 : ∀ i, (D.α i).degree = 1) (d2 : ∀ T i, D.θ T i = co M T (e i)) {δ Dg : ℕ} {rational_bounded_by : ℝ} (h0 : 0 ≤ rational_bounded_by)
    {K : IntermediateField ℚ ℂ} [NumberField K] {𝒢 : Set (MvPolynomial (coefficient_sum_type g r M) K)} (matrix_right_inverse : Module.finrank ℚ K ≤ Dg)
    (matrix_left_inverse : ∀ P ∈ 𝒢, (∃ k ≤ δ, P.IsHomogeneous k) ∧ ∀ m, Height.logHeight₁ (P.coeff m) ≤ rational_bounded_by * Module.finrank ℚ K)
    {Z : Set (triplet_structure (g + r))} (eZ : Z = {T ∈ extended_siegel_domain g r | ∀ P ∈ 𝒢, aeval (co M T) P = 0}) : ∃ ω : ℕ,
    ((ω : ℝ) ≤ (Dg + rational_bounded_by + 2) ^ finsupp_of_fin_function g r M δ ∧ ((ω * ω : ℕ) : ℝ) ≤ (Dg + rational_bounded_by + 2) ^ finsupp_of_fin_function g r M δ ∧
      ((M ^ 2 * ω : ℕ) : ℝ) ≤ (Dg + rational_bounded_by + 2) ^ finsupp_of_fin_function g r M δ) ∧ {W | F.is_maximal_irreducible_in (extended_siegel_domain g r) D.theta_specialization D.is_toric_image_set Z W}.Finite ∧
    {W | F.is_maximal_irreducible_in (extended_siegel_domain g r) D.theta_specialization D.is_toric_image_set Z W}.ncard ≤ ω ∧ ∀ W, F.is_maximal_irreducible_in (extended_siegel_domain g r) D.theta_specialization D.is_toric_image_set Z W →
      parametric_algebraic_dependence (co M) (F.dim (extended_siegel_domain g r) D.theta_specialization W) ω W ∧ ∃ S, IsLeast {S | D.is_toric_image_set S ∧ W ⊆ S} S ∧ D.bound_predicate S ω := by
  classical
  have hM := lv.1
  obtain ⟨R, h_block_diag_support, xR, f1, f2, l_fixes_vector_c, bracket_mul_vec_commute_phi, hx⟩ := scaling (δ := δ) lv.product_with_multiplier
    (((Fintype.card_fin _).symm.trans (Fintype.card_congr e)).le.trans (card_bound_finite_set g r M))
  have bad_reduction_condition : 1 ≤ R := by omega
  obtain ⟨μ, m1, a, 𝒢', double_poly_map, ad_J_is_idempotent_cubed, galois_division_valuation⟩ := polynomial_system_reduction_bound e 𝒢 (fun P h => (matrix_left_inverse P h).1) (R := R) (by omega) l_fixes_vector_c
  obtain ⟨ω, w_is_grade_zero, w_of_EE_identity, w_of_WEx_identity, W_cubed_zero⟩ := z g M lv r ⊥ D R ⟨⟨f1, by omega⟩, f2, fun i => (d1 i).le.trans bad_reduction_condition, bot_le⟩ μ (m1.trans bracket_mul_vec_commute_phi)
    𝒢' double_poly_map (fun i => algebraMap K ℂ (a i)) Dg (μ * rational_bounded_by) ⟨K, inferInstance, a, matrix_right_inverse, fun _ => rfl, by
      have : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
      rw [height_bounds_and_theta_series_approximation.ht, div_le_iff₀ this, mul_assoc]
      refine (Finset.sum_le_card_nsmul _ _ (rational_bounded_by * Module.finrank ℚ K) fun i _ => ?_).trans (by simp)
      obtain ⟨P, p1, m, p2⟩ := ad_J_is_idempotent_cubed i
      rw [p2]; exact (matrix_left_inverse P p1).2 m⟩
  have nn := rational_num_bound (M := M) h0 bad_reduction_condition (m1.trans bracket_mul_vec_commute_phi) (by omega) w_is_grade_zero hx
  have lift_upper_half_plane : approximation_structure_probabilistic_independence_bounds (extended_siegel_domain g r) D.θ 𝒢' (fun i => algebraMap K ℂ (a i)) = Z :=
    eZ ▸ Set.ext fun T => and_congr_right fun t => by rw [funext (d2 T), galois_division_valuation]
  rw [lift_upper_half_plane] at w_of_EE_identity w_of_WEx_identity W_cubed_zero
  refine ⟨ω, nn, w_of_EE_identity, w_of_WEx_identity, fun W o => ⟨fun c => ?_, (W_cubed_zero W o).2⟩⟩
  obtain ⟨P, one_le_y_x, y2, h_zero_set_cover⟩ := (W_cubed_zero W o).1 (e.symm ∘ c)
  refine ⟨P, one_le_y_x, y2, fun T t => ?_⟩
  convert h_zero_set_cover T t; ext i; simp [d2]
theorem homogeneous_eval_invariant_under_equivalence {κ K : Type} [Field K] [Algebra K ℂ] {P : MvPolynomial κ K} {j : ℕ} (h : P.IsHomogeneous j)
    {x y : κ → ℂ} (e : valid_params_probabilistic_independence_bounds x y) (z : aeval x P = 0) : aeval y P = 0 := by
  obtain ⟨s, -, rfl⟩ := e
  rw [aeval_def, ← eval_map] at z ⊢
  rw [hom_preserves_smul (h.map _), z, mul_zero]
theorem congruence_subset {g M : ℕ} (hM : 0 < M) (hd : tag_of g ∣ M) : OpSubgroupStructure 9 g M :=
  ⟨hM, (Nat.factorial_dvd_factorial ((E_ackermann5_bound _ 9).trans (ack_le_ack le_rfl (by omega)))).trans hd⟩
end theta_series_lie_algebra.siegel_parabolic_covering
