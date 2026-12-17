import Proofs.centralizer_subgroup
import Proofs.diophantine_transfer_bounds_2
import Proofs.analytic_extension_property
import Proofs.theta_function_bounds
import Proofs.theta_series_fiber

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.B.separating_model_data.equivariance_data
open Set Pointwise
theorem scaled_y0 {G A : Type} [Group G] [MulAction G A] {Λ : Subgroup G} {T B : Finset G} {j δ : ℕ} {C C' S S' : Set A → Prop}
    {K K' : ℕ → Set A → Prop} {V Z : Set A} (q : equivariance_data Λ T j C C' S S' K K') (k : K δ V) {p : A} (l : p ∈ V)
    (h : ∀ t, t ∈ B ↔ t ∈ T ∧ p ∈ t • V) (z : Z = galois_span Λ (⋂₀ ((· • V) '' (B : Set G)))) :
    K' (j * δ) Z ∧ p ∈ Z ∧ ∀ Y, nat_le_mul_class C Y → p ∈ Y → Y ⊆ Z → Y ⊆ V := by
  subst z
  have a : ∀ γ ∈ Λ, p ∈ γ • V → γ • V ∈ (· • V) '' (B : Set G) := fun γ g l => (q.fin γ g).elim fun t m =>
    ⟨t, (h t).2 ⟨m.1, m.2 V (q.c.derivation_vanishes_on_k0 k) ▸ l⟩, (m.2 V (q.c.derivation_vanishes_on_k0 k)).symm⟩
  have o := a 1 (one_mem _) (by rwa [one_smul])
  have c := q.bound_composed (B := B) k (fun t u => ((h t).1 u).1) (o.imp fun _ => And.left)
  refine ⟨(q.preserves_mem c).2, subset_group_action_span (by rintro _ ⟨t, m, rfl⟩; exact ((h t).1 m).2), fun Y s b d => ?_⟩
  obtain ⟨μ, m', e'⟩ := q.ite_choice s (q.c.derivation_vanishes_on_k0 c) d
  refine e'.trans ((q.lift_commute_and_matrix_identity (q.t μ m') (q.c.derivation_vanishes_on_k0 c) (subset_smul_set_iff.2 (subset_sInter ?_))).trans
    ((sInter_subset_of_mem o).trans_eq (one_smul _ _)))
  rintro _ ⟨u, z, rfl⟩
  rw [← subset_smul_set_iff, ← mul_smul]
  exact sInter_subset_of_mem (a _ (mul_mem (q.t μ m') (q.t u ((h u).1 z).1))
    (((e'.trans (smul_set_mono (sInter_subset_of_mem ⟨u, z, rfl⟩))).trans_eq (mul_smul _ _ _).symm) b))
end fast_growing_bounds_algebraic.B.separating_model_data.equivariance_data

namespace fast_growing_bounds_algebraic.F
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.good_tuple_structure_polynomial_representation_and_determinant_solvers Matrix MvPolynomial fast_growing_bounds_algebraic.B.separating_model_data Pointwise
open approximation_growth_bounds (definable_set_via_polynomials complex_structure_matrix)
def prop_base_change_condition : Prop := def_inductive_property_over_bases fun D M κ' _ θ' => ∀ (κ : Type) [Fintype κ] (θ : _ → κ → ℂ) 𝒯 k 𝔉 c, D.Base 3 θ 𝒯 → (∀ i, D.symplectic_change_of_basis M k (θ' · i)) →
  dense_point_existence D θ 𝔉 c → dense_point_existence D θ' 𝔉 fun δ e => 2 ^ M ^ D.n ^ 2 * c ((M ^ D.n ^ 2) ^ 2 * (k * (δ + Fintype.card κ'))) e
variable (lv : almost_complex_lattice_automorphic.F.theta_abelian_variety_heights) {D : data_bundle_almost_complex_lattice_automorphic} {M δ : ℕ} {κ : Type} [Fintype κ] {θ : vec_2 D.n ℝ → κ → ℂ} {𝒯 : Finset (Finset κ)} {V : Set (vec_2 D.n ℝ)}
include lv
theorem index (M0 : 0 < M) : witt_eval2_map_commute D.L D.y₀ (D.tag_of M) (M ^ D.n ^ 2) := by
  classical
  have : NeZero M := ⟨M0.ne'⟩
  choose! t t1 t2 using fun (a : Fin D.n → Fin D.n → ZMod M) (h : ∃ γ, γ ∈ D.tag_of 1 ∧ ∀ i j, (γ.1 i j : ZMod M) = a i j) => h
  refine ⟨fun _ u => gamma_in_level3_implies_L_property lv u, Finset.univ.image t, Finset.card_image_le.trans (by simp [sq, pow_mul]), fun γ u => ?_⟩
  obtain ⟨a, e⟩ : ∃ a : Fin D.n → Fin D.n → ZMod M, ∀ i j, (γ.1 i j : ZMod M) = a i j := ⟨_, fun _ _ => rfl⟩
  refine ⟨t a, Finset.mem_image_of_mem t (Finset.mem_univ _), ((lv D M).1 _).2
    ⟨gamma_in_level3_implies_L_property lv (mul_mem (inv_mem (t1 a ⟨γ, congruent_implies_filtration_one lv u, e⟩)) (congruent_implies_filtration_one lv u)), fun i j => ?_⟩⟩
  rw [show ((t a)⁻¹ * γ).1 - 1 = (t a)⁻¹.1 * (γ.1 - (t a).1) by rw [mul_sub, Units.inv_mul]; rfl, mul_apply]
  exact Finset.dvd_sum fun l _ => Dvd.dvd.mul_left ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1
    ((t2 a ⟨γ, congruent_implies_filtration_one lv u, e⟩ l j).trans (e l j).symm)) _
variable (fr : realization_and_frame_condition) (ho : automorphic_function_algebra)
include fr ho
theorem sieve_transfer_to_X (embed_to_r_vector : automorphic_form_invariance_equiv) (B : D.Base M θ 𝒯) (h : involutive_structure D.L D.y₀ (D.tag_of M) δ V) : definable_set_via_polynomials D.X θ Set.univ δ V := by
  have le : D.tag_of M ≤ D.tag_of 1 := fun _ u => congruent_implies_filtration_one lv (gamma_in_level3_implies_L_property lv u)
  obtain ⟨d, d0, standard_derivative_on_ratfunc, up, -⟩ := main_structure_graded_algebra_evaluation_complex.exists_with_subfield_closure lv fr ho le
  obtain ⟨k, kappa_injective, triple_y_one_one_y_inv⟩ := B.full
  obtain ⟨T, t, rfl⟩ := h
  have : ∀ f ∈ T, ∃ P, complex_structure_matrix Set.univ δ P ∧ ∀ y F, matrix_factorization_of_submodule D.L D.y₀ y F → (f F = 0 ↔ eval (θ y) P = 0) := fun f u => by
    obtain ⟨j, l, a⟩ := t f u
    obtain ⟨φ, b, e⟩ := up f j a
    obtain ⟨P, p, c⟩ := (triple_y_one_one_y_inv j (φ ^ k)).1 ⟨(product_height D).pow_mem ((embed_to_r_vector D _ le).1 ⟨j, b⟩) k, power_preserves_weight_condition b.2.1 k⟩
    refine ⟨P, ⟨⟨j, l, p⟩, fun _ => trivial⟩, fun y F w => ?_⟩
    rw [← c y w.1, Pi.pow_apply, pow_eq_zero_iff kappa_injective.ne', ← e y F w, mul_eq_zero, or_iff_left (pow_ne_zero _ (d0 y F w))]
  choose! P p1 p2 using this
  refine ⟨P '' T, Set.forall_mem_image.2 p1, Set.ext fun y => and_congr_right fun u => ?_⟩
  rw [Set.forall_mem_image]
  exact ⟨fun h f v => (standard_derivative_on_ratfunc y u).elim fun F w => (p2 f v y F w).1 (h f v F w), fun h f v F w => (p2 f v y F w).2 (h v)⟩
theorem conjugate_sandwich_eq_id (ch : domain_topology_conditions) (nu : ackermann_growth_bounds_3) (M0 : 0 < M) (B : D.Base M θ 𝒯) {k : ℕ} (w : ∀ i, D.symplectic_change_of_basis M k (θ · i))
    (h : definable_set_via_polynomials D.X θ Set.univ δ V) : involutive_structure D.L D.y₀ (D.tag_of M) (k * (δ + Fintype.card κ)) V := by
  obtain ⟨d, d0, standard_derivative_on_ratfunc, -, bounded_of_succ⟩ := main_structure_graded_algebra_evaluation_complex.exists_with_subfield_closure lv fr ho (Γ := D.tag_of M) fun _ u => congruent_implies_filtration_one lv (gamma_in_level3_implies_L_property lv u)
  obtain ⟨𝒢, g, rfl⟩ := h
  have : ∀ p : 𝒢 × 𝒯, ∃ f, (∃ j ≤ k * (δ + Fintype.card κ), modular_form_structure D.L D.y₀ (D.tag_of M) j f) ∧ ∀ y F, matrix_factorization_of_submodule D.L D.y₀ y F →
      (f F = 0 ↔ (∏ i ∈ p.2.1, θ y i) * eval (θ y) p.1.1 = 0) := fun ⟨⟨P, u⟩, T, v⟩ => by
    obtain ⟨⟨j, l, p⟩, -⟩ := g P u
    have la : hensel_structure D (D.tag_of M) (k * (j + T.card)) fun y => (∏ i ∈ T, θ y i) * eval (θ y) P := fun γ a y b => by
      have : θ (multiplicative_action_instance γ y) = D.twisted_determinant (matrix_entrywise_analytic_complex_structure_analytic_matrices.integer_cast_bound_at_level D γ) y ^ k • θ y := funext fun i => (w i).2 γ a y b
      simp only [this, theta_series_lie_algebra.hom_preserves_smul p, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const]; ring
    obtain ⟨f, a, b⟩ := bounded_of_succ _ _ ((product_height D).mul_mem (prod_preserves_S fun i _ => B.jet_implies i) (mvpoly_eval_mem_bounded_diff_on B.jet_implies P)).1 la
      (main_structure_graded_algebra_evaluation_complex.construct_lattice_data lv ch nu M0 B v (mvpoly_eval_mem_bounded_diff_on B.jet_implies P).2 la fun _ => rfl)
    exact ⟨f, ⟨_, Nat.mul_le_mul_left k (Nat.add_le_add l T.card_le_univ), a⟩, fun y F x => by
      rw [b y F x, div_eq_zero_iff, or_iff_left (pow_ne_zero _ (d0 y F x))]; rfl⟩
  choose f f1 f2 using this
  refine ⟨Set.range f, Set.forall_mem_range.2 f1, Set.ext fun y => and_congr_right fun u => ?_⟩
  rw [Set.forall_mem_range]
  obtain ⟨T, t, n⟩ := B.model.Z_F_family y u
  obtain ⟨F, x⟩ := standard_derivative_on_ratfunc y u
  exact ⟨fun h p F x => (f2 p y F x).2 (mul_eq_zero_of_right _ (h _ p.1.2)),
    fun h P v => (mul_eq_zero.1 ((f2 (⟨P, v⟩, ⟨T, t⟩) y F x).1 (h _ F x))).resolve_left n⟩
theorem divisor_monotone_value (matrix_left_inverse : matrix_quadratic_form_bounds.F.subharmonic_constancy) (main_bounded_result : approximate_eigenvector_condition) (ch : domain_topology_conditions) (nu : ackermann_growth_bounds_3) (embed_to_r_vector : automorphic_form_invariance_equiv) (theta_specialization : analytic_torsor_property) (subgroup_finiteness_property_base : fast_growing_bounds_algebraic.B.efficient_domain_existence) (fiber_norm_scaling : fast_growing_bounds_algebraic.B.normal_subgroup_invariance) : prop_base_change_condition := by
  intro D M κ' _ θ' hl_bound M0 block_matrix_type B' κ _ θ 𝒯 k 𝔉 c B w h δ e V e0 v X S u span_of_bilinear_pair hS lt
  classical
  have le : D.tag_of M ≤ D.tag_of 1 := fun _ u => congruent_implies_filtration_one lv (gamma_in_level3_implies_L_property lv u)
  obtain ⟨T, t, q⟩ := finite_tiling_existence lv theta_specialization subgroup_finiteness_property_base fiber_norm_scaling (index lv M0) (index lv three_pos) (fun γ g => ((lv D 3).1 γ).2 ⟨gamma_in_level3_implies_L_property lv g, fun i j =>
    (Int.natCast_dvd_natCast.2 block_matrix_type).trans ((((lv D M).1 γ).1 g).2 i j)⟩) (p_adic_norm_formula lv)
  rw [show ring_like_structure_on_relation D.L D.y₀ (D.tag_of M) = matrix_quadratic_form_bounds.F.ring_like_structure_on_relation D.X (matrix_quadratic_form_bounds.F.theta_specialization θ') from funext fun W => propext
    ((theta_specialization D _ le W).trans (((embed_to_r_vector D _ le).2.1 W).trans (main_bounded_result D M _ _ _ M0 block_matrix_type B' W).symm))] at q
  let := admissible_from_relation D.n
  have a1_2 := conjugate_sandwich_eq_id lv fr ho ch nu M0 B' w v
  obtain ⟨A, -, a⟩ := Finset.exists_lt_card_fiber_of_nsmul_lt_card_of_maps_to (s := S) (t := T.powerset)
    (f := fun p => T.filter (p ∈ · • V)) (b := c ((M ^ D.n ^ 2) ^ 2 * (k * (δ + Fintype.card κ'))) e * X ^ (1 / (e : ℝ)))
    (fun _ _ => Finset.mem_powerset.2 (Finset.filter_subset _ _)) (lt_of_le_of_lt (by
      rw [Finset.card_powerset, nsmul_eq_mul, Nat.cast_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.pow_le_pow_right two_pos t)) (by positivity)) lt)
  have pt := fun p (m : p ∈ S.filter fun p => T.filter (p ∈ · • V) = A) => q.scaled_y0 (B := A) a1_2 (hS p (Finset.mem_filter.1 m).1).1
    (fun t => (Finset.mem_filter.1 m).2 ▸ Finset.mem_filter) rfl
  obtain ⟨p₀, m₀⟩ := Finset.card_pos.1 (Nat.cast_pos.1 (lt_of_le_of_lt (by positivity) a))
  obtain ⟨p, m, p', m', y, z, one_le_y_x, y2, rfl, h_zero_set_cover, def_delta_weighted_term, h_self_of_nhds_2⟩ := h _ e _ e0 (sieve_transfer_to_X lv fr ho embed_to_r_vector B (pt p₀ m₀).1) X _ u span_of_bilinear_pair
    (fun p m => ⟨(pt p m).2.1, (hS p (Finset.mem_filter.1 m).1).2⟩) a
  obtain ⟨W, w_of_EE_identity, w_of_WEx_identity, W_cubed_zero⟩ := almost_complex_lattice_automorphic.transcendence_degree.M.relation_image_theta_series_lie_algebra matrix_left_inverse B' one_le_y_x
  exact ⟨_, (Finset.mem_filter.1 m).1, p', (Finset.mem_filter.1 m').1, y, z, one_le_y_x, y2, rfl, h_zero_set_cover, def_delta_weighted_term, fun s o =>
    ⟨(pt _ m).2.2 W w_of_EE_identity (w_of_WEx_identity 0 (Metric.mem_ball_self one_pos)) (W_cubed_zero _ (q.unit_conjugate (q.c'.derivation_vanishes_on_k0 (pt _ m).1)) fun s o => (h_self_of_nhds_2 s o).1) (w_of_WEx_identity s o), (h_self_of_nhds_2 s o).2⟩⟩

end fast_growing_bounds_algebraic.F
