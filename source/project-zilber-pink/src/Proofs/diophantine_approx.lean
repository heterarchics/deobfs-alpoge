import Proofs.matrix_factorization_prop
import Proofs.sc_iterate_growth
import Proofs.bounded_complex_property
import Proofs.rational_root_height_bound
import Proofs.lie_algebra_structure
import Proofs.cartan_root_vectors

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.basis_existence_decomposition.cardinality_degree_inequality
open almost_complex_lattice_automorphic Matrix Finset tower_exp_and_integral_bounds K K.P Module IntermediateField
open almost_complex_lattice_automorphic.Lie (matrix_entrywise_bounded_analytic)
open almost_complex_lattice_automorphic.Top (filtration_structure_filtration_weight_decomposition)
open almost_complex_lattice_automorphic.LT.M (normal_basis_data)

section
variable {s : K.Sc} {i j : ℕ} {x y : ℂ}
theorem up (h : vanishing_ideal_cone_geometry (s.tower_10_pow_100 i) x) (l : i ≤ j := by omega) : vanishing_ideal_cone_geometry (s.tower_10_pow_100 j) x := denominator_monotone h (s.up l)
theorem filter_mul_step (h : vanishing_ideal_cone_geometry (s.tower_10_pow_100 j) x) (h' : vanishing_ideal_cone_geometry (s.tower_10_pow_100 j) y) : vanishing_ideal_cone_geometry (s.tower_10_pow_100 (j + 1)) (x * y) := denominator_monotone (set_closed_under_mul_representation_galois_scaled_hom h h' (iterate_R_ge_two (s.f_preserves_bound j))) (s.approx_star j 4)
theorem filter_add_step (h : vanishing_ideal_cone_geometry (s.tower_10_pow_100 j) x) (h' : vanishing_ideal_cone_geometry (s.tower_10_pow_100 j) y) : vanishing_ideal_cone_geometry (s.tower_10_pow_100 (j + 1)) (x + y) := denominator_monotone (bounded_add_tower_exp_and_integral_bounds h h' (iterate_R_ge_two (s.f_preserves_bound j))) (s.approx_star j 4)
theorem submatrix_2 {ι : Type} {t : Finset ι} {f : ι → ℂ} (c : #t ≤ s.tower_10_pow_100 j) (h : ∀ a ∈ t, vanishing_ideal_cone_geometry (s.tower_10_pow_100 j) (f a)) : vanishing_ideal_cone_geometry (s.tower_10_pow_100 (j + 1)) (∑ a ∈ t, f a) :=
  denominator_monotone (bounded_finsum c h) (s.approx_star j 4)
theorem twist_unit {c : ℤ} (h : |c| ≤ s.tower_10_pow_100 j) : vanishing_ideal_cone_geometry (s.tower_10_pow_100 j) (c : ℂ) := alpha_k_is_integer h (iterate_R_ge_two (s.f_preserves_bound j))
theorem q_nonneg {c : ℕ} (h : c ≤ s.tower_10_pow_100 j) : vanishing_ideal_cone_geometry (s.tower_10_pow_100 j) (c : ℂ) := Int.cast_natCast (R := ℂ) c ▸ twist_unit (by simpa using h)
theorem one_le_I_one : vanishing_ideal_cone_geometry (s.tower_10_pow_100 j) (1 : ℂ) := Nat.cast_one (R := ℂ) ▸ q_nonneg (iterate_R_ge_two (s.f_preserves_bound j))
theorem approx_zero_diophantine_approximation_main_3 : vanishing_ideal_cone_geometry (s.tower_10_pow_100 j) (0 : ℂ) := zero_bounded_tower_exp_and_integral_bounds (iterate_R_ge_two (s.f_preserves_bound j))
theorem block_extract_lower_right (h : vanishing_ideal_cone_geometry (s.tower_10_pow_100 j) x) (h' : vanishing_ideal_cone_geometry (s.tower_10_pow_100 j) y) : vanishing_ideal_cone_geometry (s.tower_10_pow_100 (j + 2)) (x - y) := by
  simpa [sub_eq_add_neg] using filter_add_step (up h) (filter_mul_step (twist_unit (c := -1) (by simpa using iterate_R_ge_two (s.f_preserves_bound j) (k := 1))) h')
theorem approx_star {R : ℕ} (h : vanishing_ideal_cone_geometry R x) : vanishing_ideal_cone_geometry R (star x) := algebraic_element_preserved_forward (starRingEnd ℂ) h
theorem approx_pow_diophantine_approximation_main_3 {n : ℕ} (h : vanishing_ideal_cone_geometry (s.tower_10_pow_100 j) x) (c : n ≤ s.tower_10_pow_100 j) : vanishing_ideal_cone_geometry (s.tower_10_pow_100 (j + 1)) (x ^ n) := by
  simpa using denominator_monotone (bounded_finprod (s := range n) (f := fun _ => x) ((card_range n).trans_le c) fun _ _ => h) (s.approx_star j 4)
end
variable {F G : Sc} {R : ℕ} {E : filtration_structure_filtration_weight_decomposition}
theorem fin (h : separable_property F G) (b : growth_param_conditions R) (j : ℕ) (l : j ≤ 99 := by omega) : (sc_from_growth h.1 b).tower_10_pow_100 j ≤ G R := ((sc_from_growth h.1 b).up l).trans (h.2 R)
theorem a_le_t_minus_invR_times_J (g : fast_growing_structure F) (R : ℕ) : A 1 R ≤ F R := infl_bound_via_A g (j := 1) (n := 1) (by omega) R
theorem bounded_moment_condition.up {R' : ℕ} (h : bounded_moment_condition R E) (l : R ≤ R') : bounded_moment_condition R' E := h.trans (adjoin.mono _ _ _ fun _ a => ⟨a.1, denominator_monotone a.2 l⟩)

theorem gen (b : growth_param_conditions R) (h : bounded_moment_condition R E) : ∃ ζ, vanishing_ideal_cone_geometry (A 1 R) ζ ∧ IsIntegral ℤ ζ ∧ adjoin ℚ {ζ} = E ∧ FiniteDimensional ℚ E ∧
    finrank ℚ E ≤ A 1 R := by
  obtain ⟨-, -, ζ, integer_matrix_one, total_scale, power_p_minus_one_in_closure, -, four_vector_interleave⟩ := bounded_integral_element_bounds.property_holds_for_all_S dependence_transfer.bounded_complex_number_property_holds_root_norm_and_integrality R {z ∈ E | vanishing_ideal_cone_geometry R z} b fun _ => And.right
  rw [show adjoin ℚ {z ∈ E | vanishing_ideal_cone_geometry R z} = E from le_antisymm (adjoin_le_iff.2 fun _ => And.left) h] at power_p_minus_one_in_closure four_vector_interleave
  have : FiniteDimensional ℚ E := power_p_minus_one_in_closure ▸ adjoin.finiteDimensional total_scale.tower_top
  have := NumberField.of_module_finite ℚ E
  exact ⟨ζ, integer_matrix_one, total_scale, power_p_minus_one_in_closure, inferInstance, four_vector_interleave.1⟩
theorem exists_basis_aligned_sequence [FiniteDimensional ℚ E] (β : Basis (Fin (finrank ℚ E)) ℚ E) : ∃ K : normal_basis_data E, K.d = finrank ℚ E ∧ ∀ k, ∃ j, K.a k = β j := by
  choose s hs using fun φ : E →ₐ[ℚ] ℂ =>
    (matrix_quadratic_form_bounds.F.countable_subfield_automorphism_extension_main E.toSubfield (finBasis ℚ E).equivFun.injective.countable).1 φ.toRingHom
  replace hs : ∀ φ (x : E), s φ x = φ x := hs
  let o := Fintype.equivFinOfCardEq (AlgHom.card ℚ E ℂ)
  have tr : ∀ x : E, ∑ t, s (o.symm t) x = (Algebra.trace ℚ E x : ℚ) := fun x => by
    simp only [hs]
    exact (o.symm.sum_comp fun φ => φ x).trans (trace_eq_sum_embeddings ℂ).symm
  refine ⟨⟨_, fun t => s (o.symm t), fun k => β k, fun k => β.traceDual k, fun k => ⟨(β k).2, (β.traceDual k).2⟩, fun σ =>
    ⟨o (σ.toRingHom.toRatAlgHom.comp E.val), fun x m => ?_⟩, fun x m => ⟨_, tr ⟨x, m⟩⟩, fun k l => ?_⟩, rfl, fun k => ⟨k, rfl⟩⟩
  · rw [o.symm_apply_apply]; exact (hs (σ.toRingHom.toRatAlgHom.comp E.val) ⟨x, m⟩).symm
  · simp only [← map_mul]
    refine (tr (β.traceDual k * β l)).trans ?_
    rw [β.trace_traceDual_mul]
    simp [apply_ite, eq_comm]
theorem exists_integer_coefficients_sign_condition {X : ℕ} (K : normal_basis_data E) (d : K.d ≤ X) (a : vector_weight_support X K.a) (b : vector_weight_support X K.b) (re : ∀ t, ∀ x ∈ E, (K.s t x).im = 0) (ε : Fin K.d → ℝ)
    (e : ∀ t, |ε t| = 1) : ∃ q : Fin K.d → ℤ, (∀ k, |q k| ≤ (nat_poly_bound_growth_bound_predicates (nat_poly_bound_growth_bound_predicates X) : ℕ)) ∧ ∀ t, 0 < ε t * (K.s t (∑ k, q k * K.a k)).re := by
  obtain ⟨c, h⟩ := K.surjectivity_onto_real_vectors re ε
  have fiber_norm_scaling : ∀ t z, vanishing_ideal_cone_geometry X z → ‖K.s t z‖ ≤ X + 1 := fun t z u => (dependence_transfer.bounded_complex_number_property_holds_root_norm_and_integrality X _ (algebraic_element_preserved_forward (K.s t).toRingHom u)).1
  have dX : (K.d : ℝ) ≤ X := Nat.cast_le.2 d
  have schwarz_form_and_metric_smoothness : (0 : ℝ) ≤ X := Nat.cast_nonneg X
  have sl : ∀ f : Fin K.d → ℝ, (∀ k, f k ≤ X + 1) → ∑ k, f k ≤ X * (X + 1) := fun f u =>
    (sum_le_card_nsmul _ _ _ fun k _ => u k).trans (by rw [card_univ, Fintype.card_fin, nsmul_eq_mul]; gcongr)
  have tuple_x : ∀ k, |c k| ≤ X * (X + 1) := fun k => by
    have : (c k : ℂ) = ∑ t, K.s t (K.b k) * ε t := by
      simp only [← h, mul_sum, mul_left_comm _ (c _ : ℂ)]
      rw [sum_comm]
      simp [← mul_sum, K.du]
    rw [← Real.norm_eq_abs, ← Complex.norm_real, this]
    exact (norm_sum_le _ _).trans (sl _ fun t => by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, e, mul_one]; exact fiber_norm_scaling t _ (b k))
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = X * (X + 1) + 1 := ⟨_, rfl⟩
  have triangular_action_conditions : 0 < N := by rw [hN]; positivity
  refine ⟨fun k => round (N * c k), fun k => ?_, fun t => ?_⟩
  · have u : N ≤ nat_poly_bound_growth_bound_predicates X := le_trans (by rw [hN]; push_cast; nlinarith) (Nat.cast_le.2 (sq_le_pow_three X))
    have v : ((nat_poly_bound_growth_bound_predicates X : ℝ) + 2) * (nat_poly_bound_growth_bound_predicates X + 2) ≤ nat_poly_bound_growth_bound_predicates (nat_poly_bound_growth_bound_predicates X) := by exact_mod_cast sq_le_pow_three (nat_poly_bound_growth_bound_predicates X)
    have w := abs_sub_abs_le_abs_sub (round (N * c k) : ℝ) (N * c k)
    rw [abs_sub_comm, abs_mul, abs_of_pos triangular_action_conditions] at w
    have := abs_sub_round (N * c k)
    have := mul_le_mul u ((tuple_x k).trans (by linarith : _ ≤ (nat_poly_bound_growth_bound_predicates X : ℝ))) (abs_nonneg _) (by positivity)
    refine (Int.cast_le (R := ℝ)).1 ?_
    push_cast
    nlinarith
  · have u : (K.s t (∑ k, (round (N * c k) : ℤ) * K.a k)).re = N * ε t - ∑ k, (N * c k - round (N * c k)) * (K.s t (K.a k)).re := by
      have := congrArg Complex.re (h t)
      simp only [Complex.re_sum, Complex.re_ofReal_mul, Complex.ofReal_re] at this
      simp [← this, mul_sum, sub_mul, mul_assoc]
    have v : |∑ k, (N * c k - round (N * c k)) * (K.s t (K.a k)).re| ≤ X * (X + 1) := (abs_sum_le_sum_abs _ _).trans (sl _ fun k => by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) ((abs_sub_round _).trans (by norm_num))).trans
        ((Complex.abs_re_le_norm _).trans (fiber_norm_scaling t _ (a k))))
    rw [u]
    obtain ⟨v1, v2⟩ := abs_le.1 v
    rcases eq_or_eq_neg_of_abs_eq (e t) with q | q <;> rw [q] <;> linarith

section
variable (g : fast_growing_structure F) (lin : bounded_coefficient_growth F) (b : growth_param_conditions R) {j : ℕ} (h : bounded_moment_condition ((sc_from_growth g b).tower_10_pow_100 j) E)
include lin h
theorem normal_basis_exists : ∃ K : normal_basis_data E, K.d ≤ (sc_from_growth g b).tower_10_pow_100 (j + 3) ∧ vector_weight_support ((sc_from_growth g b).tower_10_pow_100 (j + 3)) K.a ∧ vector_weight_support ((sc_from_growth g b).tower_10_pow_100 (j + 3)) K.b := by
  classical
  obtain ⟨ζ, integer_matrix_one, total_scale, rfl, _, four_vector_interleave⟩ := gen ((sc_from_growth g b).f_preserves_bound j) h
  have l : A 1 ((sc_from_growth g b).tower_10_pow_100 j) ≤ (sc_from_growth g b).tower_10_pow_100 (j + 1) := (a_le_t_minus_invR_times_J g _).trans ((sc_from_growth g b).bounded_succ_instance j).ge
  let p := adjoin.powerBasis (K := ℚ) total_scale.tower_top
  obtain ⟨K, d, a⟩ := exists_basis_aligned_sequence (p.basis.reindex (finCongr p.finrank.symm))
  replace d := d.le.trans (four_vector_interleave.trans l)
  replace a : vector_weight_support ((sc_from_growth g b).tower_10_pow_100 (j + 2)) K.a := fun k => by
    obtain ⟨i, e⟩ := a k
    rw [e, Basis.reindex_apply, p.basis_eq_pow]
    exact (congrArg _ (IntermediateField.coe_pow _ _ _)).mpr (approx_pow_diophantine_approximation_main_3 (denominator_monotone integer_matrix_one l) (i.2.le.trans (four_vector_interleave.trans l)))
  refine ⟨K, d.trans (sc_from_growth g b).up, fun k => up (a k), fun k => ?_⟩
  obtain ⟨y, one_le_y_x, y2, -⟩ := ((lin _ _ _ (of fun l t => K.s t (K.a l)) (fun l => if l = k then 1 else 0) ⊤ ((sc_from_growth g b).f_preserves_bound (j + 2))
    ((Fintype.card_fin _).trans_le (d.trans (sc_from_growth g b).up)) (fun l t => algebraic_element_preserved_forward (K.s t).toRingHom (a l))
    fun l => by dsimp only; split_ifs; exacts [one_le_I_one, approx_zero_diophantine_approximation_main_3]).1 fun _ => ⟨trivial, fun _ => trivial⟩).2 (fun t => K.s t (K.b k))
    (funext fun l => K.symm.du l k)
  have e : ∑ l, (∑ u, K.s u (K.a l) * y u) * K.s k (K.b l) = y k := K.symm.linear_combination_of_evaluations y k
  replace one_le_y_x : ∀ l, ∑ u, K.s u (K.a l) * y u = if l = k then 1 else 0 := congrFun one_le_y_x
  simp only [one_le_y_x, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, if_true] at e
  exact ((sc_from_growth g b).bounded_succ_instance (j + 2)).symm ▸ height_of_map_injective (K.s k).toRingHom (e.symm ▸ y2 k :)
theorem prop_to_sign (K : normal_basis_data E) (w : Fin K.d → ℝ) (re : ∀ t, ∀ x ∈ E, (K.s t x).im = 0) (n : ∀ t, w t ≠ 0) :
    ∃ x ∈ E, vanishing_ideal_cone_geometry ((sc_from_growth g b).tower_10_pow_100 (j + 6)) x ∧ ∀ t, 0 < w t * (K.s t x).re := by
  obtain ⟨K', d, a, a'⟩ := normal_basis_exists g lin b h
  choose c hc using fun t => K.block_to_move_alt (K'.s t)
  obtain ⟨q, q_bracket_bound, pm_identity⟩ := exists_integer_coefficients_sign_condition K' d a a' (fun t x m => hc t x m ▸ re _ x m) (fun t => w (c t) / |w (c t)|) fun t => by
    rw [abs_div, abs_abs, div_self (abs_ne_zero.2 (n _))]
  have m : ∑ k, q k * K'.a k ∈ E := sum_mem fun k _ => mul_mem (intCast_mem E _) (K'.mem k).1
  refine ⟨_, m, submatrix_2 (by simpa using d.trans (sc_from_growth g b).up) fun k _ => filter_mul_step (twist_unit ((q_bracket_bound k).trans (Int.ofNat_le.2 ((sc_from_growth g b).approx_star _ 2))))
    (up (a k)), fun t => ?_⟩
  obtain ⟨u, e⟩ := K'.block_to_move_alt (K.s t)
  obtain rfl : t = c u := normal_basis_data.relation_B_unique fun x v => (e x v).trans (hc u x v)
  have := pm_identity u
  rwa [hc u _ m, div_mul_eq_mul_div, div_pos_iff_of_pos_right (abs_pos.2 (n _))] at this
variable (cm : matrix_entrywise_bounded_analytic E)
include cm
theorem nat_literal_bound (E' : filtration_structure_filtration_weight_decomposition) (e : ∀ x, x ∈ E' ↔ x ∈ E ∧ star x = x) : bounded_moment_condition ((sc_from_growth g b).tower_10_pow_100 (j + 4)) E' := fun x m => by
  obtain ⟨K, -, a, -⟩ := normal_basis_exists g lin b h
  obtain ⟨q, -, u⟩ := K.exp ((e x).1 m).1
  have : x = ∑ k, (q k / 2 : ℚ) * (K.a k + star (K.a k)) := by
    have v := congrArg star u
    rw [((e x).1 m).2] at v
    simp only [star_sum, star_mul', star_ratCast] at v
    simp only [Rat.cast_div, Rat.cast_ofNat, div_mul_eq_mul_div, ← sum_div, mul_add, sum_add_distrib, u, v]
    ring
  rw [this]
  exact sum_mem fun k _ => mul_mem (SubfieldClass.ratCast_mem _ _) (subset_adjoin _ _ ⟨(e _).2 ⟨add_mem (K.mem k).1
    (LT.A.star_mem_x cm (K.mem k).1), by rw [star_add, star_star, add_comm]⟩, filter_add_step (a k) (approx_star (a k))⟩)
theorem index_to_variable : ∃ θ ∈ E, vanishing_ideal_cone_geometry ((sc_from_growth g b).tower_10_pow_100 (j + 7)) θ ∧ IsIntegral ℤ θ ∧ star θ = θ ∧ (∀ σ ρ : fixed_weight_structure, σ θ = ρ θ → LT.A.transcendental_witness E σ ρ) ∧
    ∃ T : Finset fixed_weight_structure, #T ≤ (sc_from_growth g b).tower_10_pow_100 (j + 7) ∧ (∀ ρ : fixed_weight_structure, ∃ σ ∈ T, σ θ = ρ θ) ∧ ∀ σ ∈ T, ∀ ρ ∈ T, σ θ = ρ θ → σ = ρ := by
  classical
  have := cm.1
  obtain ⟨E', -, e⟩ := LT.M.exists_real_form E
  have h' := nat_literal_bound g lin b h cm E' e
  obtain ⟨K, d, -⟩ := normal_basis_exists g lin b h'
  obtain ⟨θ, integer_matrix_one, total_scale, power_p_minus_one_in_closure, -⟩ := gen ((sc_from_growth g b).f_preserves_bound _) h'
  have m : θ ∈ E' := power_p_minus_one_in_closure ▸ mem_adjoin_simple_self ℚ θ
  have k : ∀ σ ρ : fixed_weight_structure, σ θ = ρ θ → ∀ x ∈ E', σ x = ρ x := fun σ ρ u => (power_p_minus_one_in_closure.ge.trans (adjoin_simple_le_iff.2 u) :
    E' ≤ (σ.toRingHom.eqLocusField ρ.toRingHom).toIntermediateField fun q => (map_ratCast σ q).trans (map_ratCast ρ q).symm)
  refine ⟨θ, ((e θ).1 m).1, up (denominator_monotone integer_matrix_one ((a_le_t_minus_invR_times_J g _).trans ((sc_from_growth g b).bounded_succ_instance _).ge)), total_scale, ((e θ).1 m).2,
    fun σ ρ u x v w => k σ ρ u x ((e x).2 ⟨v, w⟩), univ.image K.s, card_image_le.trans (by simpa using d),
    fun ρ => (K.block_to_move_alt ρ).elim fun t u => ⟨_, mem_image_of_mem _ (mem_univ t), (u θ m).symm⟩, fun σ u ρ v w => ?_⟩
  obtain ⟨⟨t, -, rfl⟩, t', -, rfl⟩ := And.intro (mem_image.1 u) (mem_image.1 v)
  exact congrArg _ (normal_basis_data.relation_B_unique (k _ _ w))
theorem algebraic_fixed_point : ∃ α ∈ E, vanishing_ideal_cone_geometry ((sc_from_growth g b).tower_10_pow_100 (j + 9)) α ∧ star α = -α ∧ ∀ σ τ : fixed_weight_structure, σ α = τ α → ∀ x ∈ E, σ x = τ x := by
  classical
  obtain ⟨K, d, a, -⟩ := normal_basis_exists g lin b h
  obtain ⟨θ, h_lift_indep, lift_component, -, h_alg_indep_2, h_inverse_in_group, -⟩ := index_to_variable g lin b h cm
  have submatrix_2 := fun x => LT.A.star_mem_x cm (a := x)
  obtain ⟨δ, d0, d1, d2, d3⟩ : ∃ δ ≠ 0, δ ∈ E ∧ star δ = -δ ∧ vanishing_ideal_cone_geometry ((sc_from_growth g b).tower_10_pow_100 (j + 5)) δ := by
    obtain ⟨x, m, n⟩ := cm.2.1
    obtain ⟨q, -, rfl⟩ := K.exp m
    obtain ⟨k, u⟩ := not_forall.1 fun u : ∀ k, K.a k - star (K.a k) = 0 => n (Complex.conj_eq_iff_im.1 (show star _ = _ by
      simp only [star_sum, star_mul', star_ratCast, ← sub_eq_zero.1 (u _)]))
    exact ⟨_, u, sub_mem (K.mem k).1 (submatrix_2 _ (K.mem k).1), by simp, block_extract_lower_right (a k) (approx_star (a k))⟩
  obtain ⟨_, u, v⟩ := exists_mem_notMem_of_card_lt_card (t := (range (K.d * K.d + 1)).image (Nat.cast : ℕ → ℂ))
    (s := univ.image fun p : Fin K.d × Fin K.d => (K.s p.1 δ * K.s p.1 θ - K.s p.2 δ * K.s p.2 θ) / (K.s p.2 δ - K.s p.1 δ))
    (card_image_le.trans_lt (by simp [card_image_of_injective _ Nat.cast_injective]))
  obtain ⟨N, n, rfl⟩ := mem_image.1 u
  refine ⟨δ * (θ + N), mul_mem d1 (add_mem h_lift_indep (_root_.natCast_mem E N)), filter_mul_step (up d3) (filter_add_step lift_component (q_nonneg ((Nat.lt_succ_iff.1 (mem_range.1 n)).trans
    ((matrix_mul_span_mem d d).trans (((sc_from_growth g b).approx_star _ 1).trans (sc_from_growth g b).up))))), by simp [d2, h_alg_indep_2], fun σ τ e x m => ?_⟩
  simp only [map_mul, map_add, map_natCast] at e
  have e1 : τ δ = σ δ := by_contra fun z => by
    obtain ⟨⟨t, p⟩, t', p'⟩ := And.intro (K.block_to_move_alt σ) (K.block_to_move_alt τ)
    refine v (mem_image.2 ⟨(t, t'), mem_univ _, ?_⟩)
    rw [← p δ d1, ← p θ h_lift_indep, ← p' δ d1, ← p' θ h_lift_indep, div_eq_iff (sub_ne_zero.2 z)]
    linear_combination e
  have z := (map_ne_zero σ).2 d0
  have p := h_inverse_in_group σ τ (add_right_cancel (mul_left_cancel₀ z (e1 ▸ e)))
  have p1 := p _ (add_mem m (submatrix_2 x m)) (by rw [star_add, star_star, add_comm])
  have p2 := p _ (mul_mem d1 (sub_mem m (submatrix_2 x m))) (by rw [star_mul', star_sub, star_star, d2]; ring)
  simp only [map_mul, map_add, map_sub, e1] at p1 p2
  linear_combination (p1 + mul_left_cancel₀ z p2) / 2
end

theorem good_rank_transfer (h : separable_property F G) (lin : bounded_coefficient_growth F) : sc_algebraic_structure_property G := fun R E b u => by
  obtain ⟨-, -, -, -, f, d⟩ := gen b u
  replace u : bounded_moment_condition ((sc_from_growth h.1 b).tower_10_pow_100 0) E := u
  refine ⟨f, d.trans ((a_le_t_minus_invR_times_J h.1 R).trans (fin h b 1)), (normal_basis_exists h.1 lin b u).imp fun K k => ⟨k.1.trans (fin h b _), fun i => denominator_monotone (k.2.1 i) (fin h b _),
    fun i => denominator_monotone (k.2.2 i) (fin h b _)⟩, fun K w p q => (prop_to_sign h.1 lin b u K w p q).imp fun x k => ⟨k.1, denominator_monotone k.2.1 (fin h b _), k.2.2⟩,
    fun cm => ⟨fun E' e => bounded_moment_condition.up (nat_literal_bound h.1 lin b u cm E' e) (fin h b _), (algebraic_fixed_point h.1 lin b u cm).imp fun x k => ⟨k.1, denominator_monotone k.2.1 (fin h b _), k.2.2⟩,
      (index_to_variable h.1 lin b u cm).imp fun x ⟨matrix_right_inverse, matrix_left_inverse, unit_shift_lemma, pair_four_eq_neg_2, K_difference_in_span, T, bounded_isotropic_set_cardinality, ackermann_7_realization⟩ => ⟨matrix_right_inverse, denominator_monotone matrix_left_inverse (fin h b _), unit_shift_lemma, pair_four_eq_neg_2, K_difference_in_span, T, bounded_isotropic_set_cardinality.trans (fin h b _), ackermann_7_realization⟩⟩⟩

theorem main_matrix_factorization_conclusion : smooth_implies_smooth_alt := fun R E K ι _ _ b u v => by
  let o := (Fintype.equivFin (ι × Fin K.d)).symm
  refine ⟨of fun p j => if p = (o j).1 then K.a (o j).2 else 0, of fun j p => if p = (o j).1 then K.b (o j).2 else 0,
    ⟨fun p j => ?_, fun j p => ?_, fun t u => Matrix.ext fun p q => (o.sum_comp fun j => K.s t (if p = j.1 then K.a j.2 else 0) *
      K.s u (if q = j.1 then K.b j.2 else 0)).trans ?_, Matrix.ext fun j l => ?_⟩, fun p j => ?_, fun j p => ?_⟩
  · rw [of_apply]; split_ifs; exacts [(K.mem _).1, zero_mem _]
  · rw [of_apply]; split_ifs; exacts [(K.mem _).2, zero_mem _]
  · by_cases d : q = p <;> simp [Fintype.sum_prod_type_right, apply_ite (K.s _), d, K.is_unit_det_of_is_unit] <;> split_ifs <;>
      simp_all [one_apply]
  · rw [one_apply, if_congr (o.apply_eq_iff_eq.symm.trans Prod.ext_iff) rfl rfl]
    by_cases d : (o l).1 = (o j).1 <;> simp [Matrix.sum_apply, mul_apply, apply_ite (K.s _), d, K.du, @eq_comm _ (o j).1 (o l).1]
  · rw [of_apply]; split_ifs; exacts [u _, zero_bounded_tower_exp_and_integral_bounds (iterate_R_ge_two b)]
  · rw [of_apply]; split_ifs; exacts [v _, zero_bounded_tower_exp_and_integral_bounds (iterate_R_ge_two b)]
end fast_growing_bounds_algebraic.basis_existence_decomposition.cardinality_degree_inequality
