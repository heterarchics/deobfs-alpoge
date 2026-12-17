module
public import Proofs.regulator_embedding_matrix
public import Proofs.subalgebra_integrality_bounds
public import Proofs.derivation_jacobian
public import Proofs.witt_vector_adjoin_bound
public import Proofs.span_nonsingular_submatrix
import Proofs.valuation_ring_hom_properties_3
import Proofs.poly_representation_theta
import Proofs.height_integrality_etale

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivations_and_power_series_independence
open NumberField Height Module MvPolynomial

namespace algebraic_independence_bounding
open bounded_height_framework.V.algebraic_independence_bounding bounded_dependence_predicates

variable {r : ℕ} {B : Finset (Fin (r + 1))}

open Classical in
theorem diophantine_approximation_bound_extension_existence_and_growth_bounds {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (h_closed_bound : size_bound_class.entropy_admissibility G) {g : ℕ} {k : Type}
    [Field k] [NumberField k] {θ : k} {ι : Type} [Fintype ι] {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    {deg : ι → ℕ} (hρ : ∀ i, (ρ i).IsHomogeneous (deg i)) (ω : gluing_data ρ)
    (h_condition : bounded_complexity_condition_derivation_height_main g θ ρ ω) {qs : MvPolynomial (Option (Fin (r + 1))) ℤ} {e : ℕ}
    (hs : (main_theorem_41 θ qs).IsHomogeneous e) {F : Type} [Field F] [Algebra k F]
    {z : Fin (r + 1) → F} (log_height_upper_bound_height_bounds_and_monotonicity : aeval z (main_theorem_41 θ qs) ≠ 0) {o : Fin (r + 1)}
    (hB : ∀ b, b ∈ B ↔ z b ≠ 0)
    {μ : MvPolynomial Unit ℤ} {m₀ : ℕ} (hm₀ : G g ≤ m₀) (group_action_orbit_separation : approximation_data_structure_extension_existence_and_growth_bounds G θ ρ μ qs e z o B m₀)
    (bounded_integral_power_and_root : Field.field_integral_bound G) :
    ∃ (N : ℕ) (𝒢 : Finset group_action_orbit_separation.Z.K) (S : Finset k) (R : ℕ), 0 < N ∧ N ≤ G^[8] group_action_orbit_separation.m ∧
      R ≤ G^[11] group_action_orbit_separation.m ∧ S.card ≤ G^[11] group_action_orbit_separation.m ∧
      (∀ c ∈ S, ∃ p : MvPolynomial Unit ℤ,
        p ≠ 0 ∧ bounded_height_number_field_structure (G^[11] group_action_orbit_separation.m) p ∧ aeval (fun _ => c) p = 0) ∧
      Field.bounded_family_operations (G^[11] group_action_orbit_separation.m) (fun t : group_action_orbit_separation.T => group_action_orbit_separation.w t) 𝒢 ∧
      ∀ φ : bounded_height_framework.V.pointed_stalk_hom group_action_orbit_separation.Z.K F, group_action_orbit_separation.Z.valuation_compatibility_condition_derivation_basis_and_jacobian 𝒢 z φ →
      (∀ i, group_action_orbit_separation.w i ∈ φ.A ∧ φ.val (group_action_orbit_separation.w i) = eval_scaled_polynomial_at_ratios θ qs e z o i) →
        (fun I => φ.val (group_action_orbit_separation.Z.cross_product_symmetry (number_field_embedding_matrix group_action_orbit_separation.Z ω) I)) ≠ 0 ∧
        ∀ (v : AbsoluteValue F ℝ) (b : Fin (r + 1)), (∀ b', v (z b') ≤ v (z b)) →
          (e : ℝ) * Real.log (⨆ l, v (z l / z o)) +
              N * Real.log (⨆ I, v (φ.val (group_action_orbit_separation.Z.cross_product_symmetry (number_field_embedding_matrix group_action_orbit_separation.Z ω) I))) -
              Real.log (v (aeval (fun l => z l / z o) (main_theorem_41 θ qs))) ≤
            N * Real.log (sup_absolute_value_extension_existence_and_growth_bounds group_action_orbit_separation.Z ω (aeval group_action_orbit_separation.Z.ξ (main_theorem_41 θ qs)) e φ v b) +
              Real.log ((if IsNonarchimedean v then 1 else (R : ℝ)) *
                max 1 (⨆ c : S, v (algebraMap k F c))) := by
  have hgm : g < group_action_orbit_separation.m := (hG.lower_tail_sup g).trans_le (hm₀.trans group_action_orbit_separation.main_hypothesis_basic_bounds)
  have hr : r + 1 ≤ group_action_orbit_separation.m := h_condition.r_plus_one_le_g.trans hgm.le
  have h_remainder_13 : ω.g ≤ group_action_orbit_separation.m := h_condition.omega_g_le_g.trans hgm.le
  have hθ := h_condition.adjoin_theta_is_top
  have hc := h_condition.every_omega_c_is_represented
  have hg : g ≤ G group_action_orbit_separation.m := hgm.le.trans (hG.lower_tail_sup _).le
  set t := aeval group_action_orbit_separation.Z.ξ (main_theorem_41 θ qs) with ht
  set W := number_field_embedding_matrix group_action_orbit_separation.Z ω with hW
  set N := G^[6] group_action_orbit_separation.m with hN
  obtain ⟨I₀, hI₀⟩ : ∃ I, group_action_orbit_separation.Z.cross_product_symmetry W I ≠ 0 :=
    exists_nonvanishing_2x2_minor W (jacobian_nondegeneracy_property_holds k r ι ρ deg hρ ω group_action_orbit_separation.Z group_action_orbit_separation.eqns).2.1
  have h_det_formula : ∀ (b : Fin (r + 1)) I, group_action_orbit_separation.Z.cross_product_symmetry W I ∈ group_action_orbit_separation.Z.candidate_roots_set W t e b := fun b I =>
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ I))
  let quot : B → group_action_orbit_separation.Z.K → (Fin group_action_orbit_separation.Z.n → Fin ω.g) → group_action_orbit_separation.Z.K := fun b f₀ I =>
    (group_action_orbit_separation.Z.cross_product_symmetry W I / f₀) ^ N / group_action_orbit_separation.w (variable_index_type_extension_existence_and_growth_bounds.variable_index_exponent b)
  have hquot : ∀ (b : B) (f₀ : group_action_orbit_separation.Z.candidate_roots_set W t e b) (I : Fin group_action_orbit_separation.Z.n → Fin ω.g),
      ∃ S : Finset group_action_orbit_separation.Z.K, f₀.1 ≠ 0 →
      Field.bounded_family_operations (G^[8] group_action_orbit_separation.m) group_action_orbit_separation.mk_indep_data.y S ∧ (∀ a ∈ S, a ∈ gen group_action_orbit_separation.constant_field_element) ∧
      ∀ (F' : Type) [Field F'] (p : bounded_height_framework.V.pointed_stalk_hom group_action_orbit_separation.Z.K F'), (∀ a ∈ S, a ∈ p.A) →
        (∀ i, group_action_orbit_separation.sum_elim_field_map ω b f₀.1 i ∈ p.A) → quot b f₀.1 I ∈ p.A →
        ∀ (w : AbsoluteValue F' ℝ) (μ' : ℝ), 1 ≤ μ' → (∀ a ∈ S, w (p.val a) ≤ μ') →
        (∀ i, w (p.val (group_action_orbit_separation.sum_elim_field_map ω b f₀.1 i)) ≤ 1) →
        w (p.val (quot b f₀.1 I)) ≤ G^[8] group_action_orbit_separation.m * μ' ∧
          (IsNonarchimedean w → w (p.val (quot b f₀.1 I)) ≤ μ') := by
    intro b f₀ I
    by_cases h0 : f₀.1 = 0
    · exact ⟨∅, fun h => absurd h0 h⟩
    · have iterate_product_le : G^[5] group_action_orbit_separation.m ≤ G^[7] group_action_orbit_separation.m := hG.lift_iterate_monotone (by norm_num) le_rfl
      obtain ⟨S, hS⟩ := bounded_integral_power_and_root group_action_orbit_separation.mk_indep_data (G^[7] group_action_orbit_separation.m) Unit _ group_action_orbit_separation.constant_field_element (group_action_orbit_separation.sum_elim_field_map ω b f₀.1)
        (quot b f₀.1 I) (monotone_in_degree_bounded_dependence_predicates iterate_product_le (group_action_orbit_separation.generator_satisfies_property_at_iterate hG hr))
        (monotone_in_degree_bounded_dependence_predicates iterate_product_le (group_action_orbit_separation.joint_bound_and_cardinality_inequality hG h_closed_bound hr hg h_remainder_13 hc hs log_height_upper_bound_height_bounds_and_monotonicity hB b f₀.2 h0).1)
        (group_action_orbit_separation.height_bound_for_ratio_power hG h_closed_bound hr hg hc hs log_height_upper_bound_height_bounds_and_monotonicity hB b f₀.2 h0 I)
        (group_action_orbit_separation.integrality_of_quotient_power hG h_closed_bound hr hθ hρ hg h_remainder_13 hc hs log_height_upper_bound_height_bounds_and_monotonicity hB b f₀.2 h0 I)
      exact ⟨S, fun _ => hS⟩
  choose sz_and_ratio_bounds h_log_ineq using hquot
  have pullback_pos_def_instance : ∀ a : group_action_orbit_separation.Z.K, ∃ c : k, a ∈ gen group_action_orbit_separation.constant_field_element → algebraMap k group_action_orbit_separation.Z.K c = a :=
    fun a => by
      by_cases ha : a ∈ gen group_action_orbit_separation.constant_field_element
      · obtain ⟨c, hc⟩ := group_action_orbit_separation.aeval_zero_implies_algebraic ha
        exact ⟨c, fun _ => hc⟩
      · exact ⟨0, fun h => absurd h ha⟩
  choose pull pullback_pos_def_instance using pullback_pos_def_instance
  let nonzero : ∀ b : B, Finset (group_action_orbit_separation.Z.candidate_roots_set W t e b) := fun b =>
    Finset.univ.filter fun f₀ => f₀.1 ≠ 0
  let S : Finset k := Finset.univ.biUnion fun b : B => (nonzero b).biUnion fun f₀ =>
    Finset.univ.biUnion fun I => (sz_and_ratio_bounds b f₀ I).image pull
  let 𝒢 : Finset group_action_orbit_separation.Z.K := insert (group_action_orbit_separation.Z.cross_product_symmetry W I₀)⁻¹ (Finset.univ.biUnion fun b : B =>
    group_action_orbit_separation.Z.candidate_roots_set W t e b ∪ (nonzero b).biUnion fun f₀ =>
      (group_action_orbit_separation.Z.candidate_roots_set W t e b).image (· / f₀.1) ∪ Finset.univ.image fun I => quot b f₀.1 I)
  have h_inv_in_g : (group_action_orbit_separation.Z.cross_product_symmetry W I₀)⁻¹ ∈ 𝒢 := Finset.mem_insert_self _ _
  have candidate_roots_in_g : ∀ (b : B) {f}, f ∈ group_action_orbit_separation.Z.candidate_roots_set W t e b → f ∈ 𝒢 := fun b f hf =>
    Finset.mem_insert_of_mem
      (Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ _, Finset.mem_union_left _ hf⟩)
  have h_nonzero_13 : ∀ (b : B) (f₀ : group_action_orbit_separation.Z.candidate_roots_set W t e b) {f}, f₀.1 ≠ 0 →
      f ∈ group_action_orbit_separation.Z.candidate_roots_set W t e b → f / f₀.1 ∈ 𝒢 :=
    fun b f₀ f h0 hf => Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ _,
      Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨f₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩,
          Finset.mem_union_left _ (Finset.mem_image_of_mem _ hf)⟩)⟩)
  have h_quot_in_g : ∀ (b : B) (f₀ : group_action_orbit_separation.Z.candidate_roots_set W t e b) (I), f₀.1 ≠ 0 → quot b f₀.1 I ∈ 𝒢 :=
    fun b f₀ I h0 => Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ _,
      Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨f₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩,
          Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ I))⟩)⟩)
  have hI : Fintype.card (Fin group_action_orbit_separation.Z.n → Fin ω.g) ≤ G group_action_orbit_separation.m := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    exact hG.two_pow_q_le_C (i := 0) h_remainder_13 ((Nat.le_succ_of_le group_action_orbit_separation.n_le_g).trans hr)
  have h_nonzero_card_le_iter : ∀ b : B, (nonzero b).card ≤ G^[3] group_action_orbit_separation.m := fun b =>
    (Finset.card_filter_le _ _).trans (by
      rw [Finset.card_univ, Fintype.card_coe]
      exact group_action_orbit_separation.cardinality_bound_iterated hG hr h_remainder_13 t b)
  have b_le_approximation : (Finset.univ : Finset B).card ≤ group_action_orbit_separation.m := by
    rw [Finset.card_univ, Fintype.card_coe]
    exact (Finset.card_le_univ B).trans (by simpa using hr)
  refine ⟨N, 𝒢, S, G^[8] group_action_orbit_separation.m, lt_of_lt_of_le (by omega) (hG.le_iterate_self 6 _),
    hG.lift_iterate_monotone (by norm_num) le_rfl, hG.lift_iterate_monotone (by norm_num) le_rfl, ?_, ?_, ?_, ?_⟩
  · have h_card_bound_35 : ∀ b f₀ I, f₀ ∈ nonzero b → (sz_and_ratio_bounds b f₀ I).card ≤ G^[8] group_action_orbit_separation.m :=
      fun b f₀ I h => (h_log_ineq b f₀ I (Finset.mem_filter.mp h).2).1.1
    have h_sub_ne_zero : G group_action_orbit_separation.m * G^[8] group_action_orbit_separation.m ≤ G^[9] group_action_orbit_separation.m :=
      hG.entropy_subadditive (hG.lift_iterate_monotone (i := 1) (by norm_num) le_rfl) le_rfl
    have eval_sum_result : G^[3] group_action_orbit_separation.m * (G group_action_orbit_separation.m * G^[8] group_action_orbit_separation.m) ≤ G^[10] group_action_orbit_separation.m :=
      hG.entropy_subadditive (hG.lift_iterate_monotone (by norm_num) le_rfl) h_sub_ne_zero
    have hd_one_one : group_action_orbit_separation.m * (G^[3] group_action_orbit_separation.m * (G group_action_orbit_separation.m * G^[8] group_action_orbit_separation.m)) ≤ G^[11] group_action_orbit_separation.m :=
      hG.entropy_subadditive (hG.le_iterate_self 10 _) eval_sum_result
    refine (Finset.card_biUnion_le_card_mul _ _ _ fun b _ => ?_).trans
      ((Nat.mul_le_mul b_le_approximation le_rfl).trans hd_one_one)
    refine (Finset.card_biUnion_le_card_mul _ _ _ fun f₀ hf₀ => ?_).trans
      (Nat.mul_le_mul (h_nonzero_card_le_iter b) le_rfl)
    refine (Finset.card_biUnion_le_card_mul _ _ _ fun I _ =>
      Finset.card_image_le.trans (h_card_bound_35 b f₀ I hf₀)).trans (Nat.mul_le_mul ?_ le_rfl)
    simpa using hI
  · intro c hc'
    simp only [S, nonzero, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_filter] at hc'
    obtain ⟨b, f₀, hf₀, I, a, ha, rfl⟩ := hc'
    obtain ⟨h_card_avoidance, hgen, -⟩ := h_log_ineq b f₀ I hf₀
    have hac := pullback_pos_def_instance a (hgen a ha)
    have halg : IsAlgebraic ℚ a :=
      hac ▸ (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (pull a)).algebraMap
    obtain ⟨p, hp0, hpb, hpa⟩ := algebraic_element_from_independent group_action_orbit_separation.indep (h_card_avoidance.2 a ha) halg
    refine ⟨p, hp0, bounded_height_number_field_structure.mono (hG.lift_iterate_monotone (by norm_num) le_rfl) hpb,
      (algebraMap k group_action_orbit_separation.Z.K).injective ?_⟩
    rw [map_zero, ← hpa]
    conv_rhs => rw [← hac]
    rw [← MvPolynomial.aeval_algebraMap_apply]
    rfl
  · have hsize := fun (b : B) {f} (hf : f ∈ group_action_orbit_separation.Z.candidate_roots_set W t e b) =>
      group_action_orbit_separation.height_bound_for_elements hG h_closed_bound hr hg hc hs log_height_upper_bound_height_bounds_and_monotonicity hB b hf
    have one_minus_s_sq : 1 ≤ G^[4] group_action_orbit_separation.m := le_trans (by omega) (hr.trans (hG.le_iterate_self 4 _))
    refine ⟨?_, fun y hy => ?_⟩
    · have h4 : G^[3] group_action_orbit_separation.m + G group_action_orbit_separation.m ≤ G^[4] group_action_orbit_separation.m :=
        hG.c_plus_8_le_C le_rfl (hG.lift_iterate_monotone (i := 1) (by norm_num) le_rfl)
      have h5 : G^[3] group_action_orbit_separation.m * G^[4] group_action_orbit_separation.m ≤ G^[5] group_action_orbit_separation.m :=
        hG.entropy_subadditive (hG.lift_iterate_monotone (by norm_num) le_rfl) le_rfl
      have reduction_coordinate_height_dichotomy : G^[3] group_action_orbit_separation.m + G^[3] group_action_orbit_separation.m * G^[4] group_action_orbit_separation.m ≤ G^[6] group_action_orbit_separation.m :=
        hG.c_plus_8_le_C (hG.lift_iterate_monotone (by norm_num) le_rfl) h5
      have h7 : group_action_orbit_separation.m * G^[6] group_action_orbit_separation.m ≤ G^[7] group_action_orbit_separation.m := hG.entropy_subadditive (hG.le_iterate_self 6 _) le_rfl
      have z_sub_x_ne_zero : G^[7] group_action_orbit_separation.m + 1 ≤ G^[11] group_action_orbit_separation.m :=
        (Nat.add_le_add_right (hG.lift_iterate_monotone (i := 7) (j := 10) (by norm_num) le_rfl) 1).trans
          ((hG.lower_tail_sup _).trans_le (by rw [← Function.iterate_succ_apply' G 10 group_action_orbit_separation.m]))
      refine (Finset.card_insert_le _ _).trans (le_trans (Nat.add_le_add_right ?_ 1) z_sub_x_ne_zero)
      refine (Finset.card_biUnion_le_card_mul _ _ _ fun b _ => ?_).trans
        ((Nat.mul_le_mul b_le_approximation le_rfl).trans h7)
      refine (Finset.card_union_le _ _).trans
        (le_trans (Nat.add_le_add (group_action_orbit_separation.cardinality_bound_iterated hG hr h_remainder_13 t b) ?_) reduction_coordinate_height_dichotomy)
      refine (Finset.card_biUnion_le_card_mul _ _ _ fun f₀ _ => ?_).trans
        (Nat.mul_le_mul (h_nonzero_card_le_iter b) le_rfl)
      refine (Finset.card_union_le _ _).trans (le_trans (Nat.add_le_add
        (Finset.card_image_le.trans (group_action_orbit_separation.cardinality_bound_iterated hG hr h_remainder_13 t b))
        (Finset.card_image_le.trans ?_)) h4)
      simpa using hI
    · simp only [𝒢, nonzero, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_union,
        Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter] at hy
      rcases hy with rfl | ⟨b, hy | ⟨f₀, rational_in_zmultiples_implies_zero, ⟨f, hf, rfl⟩ | ⟨I, rfl⟩⟩⟩
      · have h := hsize ⟨o, (hB o).mpr group_action_orbit_separation.index_o_is_nonzero⟩ (h_det_formula o I₀)
        exact bounded_dependence_with_constant.mono (hG.lift_iterate_monotone (i := 5) (by norm_num) le_rfl)
          (h_closed_bound.height_closed_under_ring_ops.mem_inv_x h)
      · exact bounded_dependence_with_constant.mono (hG.lift_iterate_monotone (by norm_num) le_rfl) (hsize b hy)
      · exact bounded_dependence_with_constant.mono (hG.lift_iterate_monotone (i := 5) (by norm_num) le_rfl)
          (ratio_of_growing_elements h_closed_bound _ one_minus_s_sq (hsize b hf) (hsize b f₀.2) rational_in_zmultiples_implies_zero)
      · exact bounded_dependence_with_constant.mono (hG.lift_iterate_monotone (by norm_num) le_rfl)
          (group_action_orbit_separation.height_bound_for_ratio_power hG h_closed_bound hr hg hc hs log_height_upper_bound_height_bounds_and_monotonicity hB b f₀.2 rational_in_zmultiples_implies_zero I)
  · intro φ h_extra_32 h_w_def_3
    have valuation_preserves_inverse := number_field_data_structure_derivations_and_power_series_independence.valuation_compatibility_condition_derivation_basis_and_jacobian.val_inverse_on_A _ h_extra_32
      (candidate_roots_in_g ⟨o, (hB o).mpr group_action_orbit_separation.index_o_is_nonzero⟩ (h_det_formula o I₀)) h_inv_in_g hI₀
    refine ⟨fun h => valuation_preserves_inverse.1 (congrFun h I₀), fun v b hb => ?_⟩
    have h_v_pos_2 : 0 < v (z o) := v.pos group_action_orbit_separation.index_o_is_nonzero
    have hzb : z b ≠ 0 := fun h => by
      have h1 := hb o
      rw [h, map_zero] at h1
      exact absurd h1 (not_le.mpr h_v_pos_2)
    let le_power_sum_bound : B := ⟨b, (hB b).mpr hzb⟩
    obtain ⟨f₀, hf₀, hmax⟩ :=
      Finset.exists_max_image (group_action_orbit_separation.Z.candidate_roots_set W t e b) (fun f => v (φ.val f)) ⟨_, h_det_formula b I₀⟩
    obtain ⟨I₁, -, h_max_valuation⟩ := Finset.exists_max_image Finset.univ
      (fun I => v (φ.val (group_action_orbit_separation.Z.cross_product_symmetry W I))) ⟨I₀, Finset.mem_univ _⟩
    have h_pos_def : 0 < v (φ.val (group_action_orbit_separation.Z.cross_product_symmetry W I₀)) := v.pos valuation_preserves_inverse.1
    have hY : 0 < v (φ.val f₀) := h_pos_def.trans_le (hmax _ (h_det_formula b I₀))
    have hX : 0 < v (φ.val (group_action_orbit_separation.Z.cross_product_symmetry W I₁)) := h_pos_def.trans_le (h_max_valuation _ (Finset.mem_univ _))
    have rational_in_zmultiples_implies_zero : f₀ ≠ 0 := fun h => by
      rw [h, bounded_height_framework.V.pointed_stalk_hom.valuation_zero_maps_zero, map_zero] at hY
      exact lt_irrefl _ hY
    obtain ⟨-, hgen, hbound⟩ := h_log_ineq le_power_sum_bound ⟨f₀, hf₀⟩ I₁ rational_in_zmultiples_implies_zero
    have hSA : ∀ a ∈ sz_and_ratio_bounds le_power_sum_bound ⟨f₀, hf₀⟩ I₁, a ∈ φ.A ∧ φ.val a = algebraMap k F (pull a) :=
      fun a ha => by
        have h := h_extra_32.2.2.2 (pull a)
        rw [pullback_pos_def_instance a (hgen a ha)] at h
        exact h
    have image_in_v : ∀ a ∈ sz_and_ratio_bounds le_power_sum_bound ⟨f₀, hf₀⟩ I₁, pull a ∈ S := fun a ha =>
      Finset.mem_biUnion.mpr ⟨le_power_sum_bound, Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨⟨f₀, hf₀⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rational_in_zmultiples_implies_zero⟩,
        Finset.mem_biUnion.mpr ⟨I₁, Finset.mem_univ _, Finset.mem_image_of_mem _ ha⟩⟩⟩
    have hζ : ∀ l, v (z l / z o) ≤ v (z b / z o) := fun l => by
      rw [map_div₀, map_div₀]
      exact div_le_div_of_nonneg_right (hb l) h_v_pos_2.le
    have zeta_nonneg : 0 < v (z b / z o) := v.pos (div_ne_zero hzb group_action_orbit_separation.index_o_is_nonzero)
    have homogeneous_poly_eval_bound_galois_valuation_analytic_structure := hbound F φ (fun a ha => (hSA a ha).1) (fun i => ?_)
      (h_extra_32.2.1 _ (h_quot_in_g le_power_sum_bound ⟨f₀, hf₀⟩ I₁ rational_in_zmultiples_implies_zero)) v (max 1 (⨆ c : S, v (algebraMap k F c)))
      (le_max_left _ _) (fun a ha => ?_) (fun i => ?_)
    rotate_left
    · rcases i with l | ⟨f, hf⟩
      · exact (h_w_def_3 _).1
      · exact h_extra_32.2.1 _ (h_nonzero_13 le_power_sum_bound ⟨f₀, hf₀⟩ rational_in_zmultiples_implies_zero hf)
    · rw [(hSA a ha).2]
      exact le_max_of_le_right (le_ciSup (f := fun c : S => v (algebraMap k F c))
        (Finite.bddAbove_range _) (⟨pull a, image_in_v a ha⟩ : S))
    · rcases i with l | ⟨f, hf⟩
      · change v (φ.val (group_action_orbit_separation.w (variable_index_type_extension_existence_and_growth_bounds.scaled_difference l le_power_sum_bound))) ≤ 1
        rw [(h_w_def_3 _).2]
        change v ((z l / z o) / (z b / z o)) ≤ 1
        rw [map_div₀]
        exact div_le_one_of_le₀ (hζ l) zeta_nonneg.le
      · change v (φ.val (f / f₀)) ≤ 1
        have h1 : φ.val (f / f₀ * f₀) = φ.val (f / f₀) * φ.val f₀ :=
          φ.valuation_preserves_multiplication_algebraic_independence_derivations_2 (h_extra_32.2.1 _ (h_nonzero_13 le_power_sum_bound ⟨f₀, hf₀⟩ rational_in_zmultiples_implies_zero hf)) (h_extra_32.2.1 _ (candidate_roots_in_g le_power_sum_bound hf₀))
        rw [div_mul_cancel₀ _ rational_in_zmultiples_implies_zero] at h1
        have h2 : v (φ.val f) ≤ v (φ.val f₀) := hmax f hf
        rw [h1, map_mul] at h2
        exact (mul_le_iff_le_one_left hY).mp h2
    have sup_val_ratio_eq : ⨆ l, v (z l / z o) = v (z b / z o) :=
      le_antisymm (ciSup_le hζ)
        (le_ciSup (f := fun l => v (z l / z o)) (Finite.bddAbove_range _) b)
    have : Nonempty (Fin group_action_orbit_separation.Z.n → Fin ω.g) := ⟨I₀⟩
    have h_sup_eq : ⨆ I, v (φ.val (group_action_orbit_separation.Z.cross_product_symmetry W I)) = v (φ.val (group_action_orbit_separation.Z.cross_product_symmetry W I₁)) :=
      le_antisymm (ciSup_le fun I => h_max_valuation I (Finset.mem_univ _))
        (le_ciSup (f := fun I => v (φ.val (group_action_orbit_separation.Z.cross_product_symmetry W I))) (Finite.bddAbove_range _) I₁)
    have cl_plus_aj_bound : sup_absolute_value_extension_existence_and_growth_bounds group_action_orbit_separation.Z ω t e φ v b = v (φ.val f₀) := by
      have : Nonempty (group_action_orbit_separation.Z.candidate_roots_set W t e b) := ⟨⟨f₀, hf₀⟩⟩
      exact le_antisymm (ciSup_le fun f => hmax f f.2)
        (le_ciSup (f := fun f : group_action_orbit_separation.Z.candidate_roots_set W t e b => v (φ.val f)) (Finite.bddAbove_range _)
          ⟨f₀, hf₀⟩)
    have hs0 := group_action_orbit_separation.weight_nonzero_on_B hs log_height_upper_bound_height_bounds_and_monotonicity hB le_power_sum_bound
    have hσ : 0 < v (aeval (fun l => z l / z o) (main_theorem_41 θ qs)) :=
      v.pos (group_action_orbit_separation.normalized_evaluation_nonzero hs log_height_upper_bound_height_bounds_and_monotonicity)
    have hxK : quot le_power_sum_bound f₀ I₁ * group_action_orbit_separation.w (variable_index_type_extension_existence_and_growth_bounds.variable_index_exponent le_power_sum_bound) * f₀ ^ N = group_action_orbit_separation.Z.cross_product_symmetry W I₁ ^ N := by
      simp only [quot]
      field_simp
      rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ rational_in_zmultiples_implies_zero)]
    have h_deriv_on_ratfunc := h_extra_32.2.1 _ (h_quot_in_g le_power_sum_bound ⟨f₀, hf₀⟩ I₁ rational_in_zmultiples_implies_zero)
    have h_power_sum_bound := h_extra_32.2.1 _ (candidate_roots_in_g le_power_sum_bound hf₀)
    have h_def_4 := h_extra_32.2.1 _ (candidate_roots_in_g le_power_sum_bound (h_det_formula b I₁))
    have integrality_under_hasse_derivative_property := h_w_def_3 (variable_index_type_extension_existence_and_growth_bounds.variable_index_exponent le_power_sum_bound)
    have h_root_eq_zero : φ.val (quot le_power_sum_bound f₀ I₁) * φ.val (group_action_orbit_separation.w (variable_index_type_extension_existence_and_growth_bounds.variable_index_exponent le_power_sum_bound)) * φ.val f₀ ^ N =
        φ.val (group_action_orbit_separation.Z.cross_product_symmetry W I₁) ^ N := by
      rw [← φ.valuation_preserves_power h_power_sum_bound, ← φ.valuation_preserves_multiplication_algebraic_independence_derivations_2 h_deriv_on_ratfunc integrality_under_hasse_derivative_property.1,
        ← φ.valuation_preserves_multiplication_algebraic_independence_derivations_2 (φ.A.mul_mem h_deriv_on_ratfunc integrality_under_hasse_derivative_property.1) (pow_mem h_power_sum_bound N), hxK, φ.valuation_preserves_power h_def_4]
    have h_zeta : eval_scaled_polynomial_at_ratios (B := B) θ qs e z o (variable_index_type_extension_existence_and_growth_bounds.variable_index_exponent le_power_sum_bound) =
        aeval (fun l => z l / z o) (main_theorem_41 θ qs) / (z b / z o) ^ e := rfl
    rw [integrality_under_hasse_derivative_property.2, h_zeta] at h_root_eq_zero
    have hrel := congrArg v h_root_eq_zero
    simp only [map_mul] at hrel
    rw [map_div₀ v (aeval (fun l => z l / z o) (main_theorem_41 θ qs)) ((z b / z o) ^ e)] at hrel
    simp only [map_pow] at hrel
    have hQ : v (φ.val (quot le_power_sum_bound f₀ I₁)) ≤ (if IsNonarchimedean v then 1 else (G^[8] group_action_orbit_separation.m : ℝ)) *
        max 1 (⨆ c : S, v (algebraMap k F c)) := by
      split_ifs with hna
      · rw [one_mul]
        exact homogeneous_poly_eval_bound_galois_valuation_analytic_structure.2 hna
      · exact homogeneous_poly_eval_bound_galois_valuation_analytic_structure.1
    rw [sup_val_ratio_eq, h_sup_eq, cl_plus_aj_bound]
    exact log_bound_from_power_relation hX hY hσ zeta_nonneg hrel hQ

end algebraic_independence_bounding

end valuation_height_bounds_4.derivations_and_power_series_independence
