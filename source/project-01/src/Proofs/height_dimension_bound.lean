import Proofs.span_submodule_heights
import Proofs.separation_tower_bounds
set_option autoImplicit false
open Set Module Matrix
open Fintype (card)
namespace theta_abelian_variety_heights.P.vanishing_separation_and_graded_rings

theorem prod_type_decidable {Z J : Type} [Fintype J] (f : J → Z → Q) (A B : Set Z) (hA : ∀ g ∈ Submodule.span Q (range f), (∀ a ∈ A, g a = 0) → g = 0)
    (hB : ∀ g ∈ Submodule.span Q (range f), (∀ a ∈ B, g a = 0) → g = 0) (p : J → Q) : (∀ z ∈ A, ∑ j, p j * f j z = 0) ↔ ∀ z ∈ B, ∑ j, p j * f j z = 0 := by
  have m : (fun z => ∑ j, p j * f j z) ∈ Submodule.span Q (range f) := (Submodule.mem_span_range_iff_exists_fun Q).2 ⟨p, funext fun z => by simp⟩
  exact ⟨fun h z _ => congrFun (hA _ m h) z, fun h z _ => congrFun (hB _ m h) z⟩

theorem height_bound_for_tensor_product (hk : tensor_extension_with_matrix_compatibility) {ι : Type} [Fintype ι] {k : irreducible_bounded_degree} {u v : ι → Q} (u0 : u ≠ 0) (v0 : v ≠ 0) (hu : CompatibleResidueMapClass k u) (ratio_le_sum_cross : CompatibleResidueMapClass k v) {c : Q} (c0 : c ≠ 0) {a b r : ℕ}
    (j : Fin r → (Fin a → ι) × (Fin b → ι)) : CompatibleResidueMapClass k (fun l => c * to_function (product_powers a u) (product_powers b v) (j l)) ∧ ht (fun l => c * to_function (product_powers a u) (product_powers b v) (j l)) ≤ a * ht u + b * ht v := by
  constructor
  · obtain ⟨y, choice_I2_lower_bound, d, d0, rfl⟩ := hu
    obtain ⟨y', choice_alpha_exponential_bound, d', h_finrank_nonneg_2, rfl⟩ := ratio_le_sum_cross
    refine ⟨fun l => to_function (product_powers a y) (product_powers b y') (j l), fun l => mul_mem (prod_mem fun s _ => choice_I2_lower_bound _) (prod_mem fun s _ => choice_alpha_exponential_bound _), c * d ^ a * d' ^ b,
      mul_ne_zero (mul_ne_zero c0 (pow_ne_zero _ d0)) (pow_ne_zero _ h_finrank_nonneg_2), funext fun l => ?_⟩
    simp only [to_function, product_powers, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    ring
  · have nz : ∀ (e : ℕ) (w : ι → Q), w ≠ 0 → product_powers e w ≠ 0 := fun e w h h0 => by
      obtain ⟨i, hi⟩ := Function.ne_iff.1 h
      exact Finset.prod_ne_zero_iff.2 (fun _ _ => hi) (congrFun h0 fun _ => i)
    have h1 := (hk _ ι (fun l => c * to_function (product_powers a u) (product_powers b v) (j l)) u).2.1 (fun l => to_function (product_powers a u) (product_powers b v) (j l)) ⟨c, c0, rfl⟩
    have h2 := (hk _ _ (to_function (product_powers a u) (product_powers b v)) fun l => to_function (product_powers a u) (product_powers b v) (j l)).2.2.2.2.2.1 fun l => Or.inr ⟨j l, 1, IsOfFinOrder.one, (one_mul _).symm⟩
    rw [(hk _ _ (product_powers a u) (product_powers b v)).2.2.2.1 (nz _ _ u0) (nz _ _ v0), (hk _ ι u u).2.2.2.2.1, (hk _ ι v v).2.2.2.2.1] at h2
    exact h1.trans_le h2

theorem den (opaque_theorem_10 : bilinear_orthogonality_extension) (logHeight_sum_bound : interpolation_basis_existence) {ι T : Type} [Fintype ι] [AddCommGroup T] {x : T → ι → Q} {L : arithmetic_geometry_heights ι} (tuple_x : additive_characteroid_structure x L) {S : Set T}
    (dense : ∀ b, b ∈ epsilon_closure x (AddSubgroup.closure S)) (e : ℕ) : ∃ W ⊆ galois_setting S ((2 * e + 1) ^ card ι), W.Finite ∧ ∀ g ∈ expressible_with_equality_constraint e x, (∀ a ∈ W, g a = 0) → g = 0 := by
  have d : ∀ g ∈ expressible_with_equality_constraint e x, (∀ a ∈ galois_setting S ((2 * e + 1) ^ card ι), g a = 0) → g = 0 := fun g hg h => by
    obtain ⟨p, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Q).1 hg
    have e1 : ∀ a, p ⬝ᵥ product_powers e (x a) = (∑ w, p w • fun z => ∏ s, x z (w s)) a := fun a => by simp [dotProduct, product_powers]
    have e2 : ∀ a, (fun J => p J.1) ⬝ᵥ to_function (product_powers e (x a)) (product_powers 0 (x a)) = p ⬝ᵥ product_powers e (x a) := fun a => by simp [dotProduct, Fintype.sum_prod_type, to_function, product_powers]
    have := opaque_theorem_10 ι ι T x x L L e 0 (fun J => p J.1) S tuple_x tuple_x fun a ha => by
      rw [e2, e1]
      exact h a (by simpa using ha)
    exact funext fun b => (e1 b).symm.trans (dense b e p fun a ha => (e2 a).symm.trans (this a ha))
  obtain ⟨r, j, z, _, -, m, d0, -, s⟩ := logHeight_sum_bound T _ _ _ univ (prod_type_decidable _ _ univ d fun g _ h => funext fun a => h a trivial)
  refine ⟨range z, range_subset_iff.2 fun i => (m i).1, finite_range z, fun g hg h => funext fun w => ?_⟩
  obtain ⟨c, hc⟩ := s g hg
  have : c = 0 := Matrix.eq_zero_of_mulVec_eq_zero d0 (funext fun i => by
    have := (hc (z i) (Or.inr trivial)).symm.trans (h _ ⟨i, rfl⟩)
    simpa [mulVec, dotProduct, mul_comm] using this)
  simpa [this] using hc w (Or.inr trivial)
end theta_abelian_variety_heights.P.vanishing_separation_and_graded_rings
open theta_abelian_variety_heights theta_abelian_variety_heights.P.vanishing_separation_and_graded_rings

theorem theta_abelian_variety_heights.P.main_theorem_16 (growack_function_properties_holds : growack_function_properties) (hk : tensor_extension_with_matrix_compatibility) (ql : frobenius_degree_bound) (mod : exists_reduction_family) (main_result_54 : approximation_height_bound_theta_abelian_variety_heights) (opaque_theorem_10 : bilinear_orthogonality_extension) (orbit_set_is_closed : transcendence_conditions) (row_inequality_extended : property_via_theta_abelian_variety_heights) (logHeight_sum_bound : interpolation_basis_existence) (rank_growth_pigeonhole_instance : rank_growth_pigeonhole) (precompose_injective : log_determinant_comparison_inequality) (uniform_height_bound_over_valuations : uniform_height_bound_over_valuations_theta_abelian_variety_heights) : theta_abelian_variety_heights.dimension_height_lower_bound := by
  intro ι T D _ _ _ k R β x ξ τ M Z S t U ⟨t0, subfield_containment_prop, hS, hU⟩ morphism_evaluation_at_points dense
  obtain ⟨L, G, eq, approx_zero_diophantine_approximation_main_3, -⟩ := mod ι T D k R β x ξ τ M
  have norm_lower_bound_4 := ql T _ (main_result_54 ι T D k R β x ξ τ M L G eq).1.2
  obtain ⟨c₀, pair_eliminate, ex⟩ := eq.exact
  have tuple_x : additive_characteroid_structure x (c₀ • L) := M.ext _ ex
  have closure_under_ops_3 : ∀ i, closure_under_ops_analytic_closure_operations k ((c₀ • L) i) := fun i j => mul_mem pair_eliminate (eq.closure_under_ops_3 i j)
  generalize c₀ • L = L' at tuple_x closure_under_ops_3
  have complexity_bound_with_sum_type : rank_approximation_property x (iterated_power_tower_bounded_height_finiteness 2 R) := row_inequality_extended ι T D k R β x ξ τ M
  have c1 := growack_function_properties_holds.2.1 2 R
  have matrix_divisibility_implies_subspace_preservation := (growack_function_properties_holds.2.2.1 2 R _ le_rfl).trans (growack_function_properties_holds.1 (2 + 1) 4 R R (by omega) le_rfl)
  generalize iterated_power_tower_bounded_height_finiteness 2 R = C at complexity_bound_with_sum_type c1 matrix_divisibility_implies_subspace_preservation
  generalize iterated_power_tower_bounded_height_finiteness 4 R = small_height_null_vector at matrix_divisibility_implies_subspace_preservation ⊢
  have four_element_fin_vector := (step_5a17_reduction (by omega)).trans matrix_divisibility_implies_subspace_preservation
  clear matrix_divisibility_implies_subspace_preservation
  have fd := M.fd
  have le := M.le
  have f1 : (1 : ℝ) ≤ finrank ℚ k := by exact_mod_cast (finrank_pos : 0 < finrank ℚ k)
  have flattening_exists : 2 ≤ Z := by exact_mod_cast (show (2 : ℝ) ≤ Z by linarith)
  have single_derivation : finrank ℚ k ≤ Z := by exact_mod_cast (show (finrank ℚ k : ℝ) ≤ Z by linarith)
  by_contra h
  obtain ⟨ν, J, A, hA, left_kernel_of_one_minus_eps, hN, hK⟩ := le_of_le_default R C Z (by omega) c1 flattening_exists
  have nat_matrix_to_real : card ι ≤ R := by omega
  obtain ⟨bilinear_rank, rank_bound_via_two_maps⟩ := rank_growth_pigeonhole_instance ι T x univ (C * 4 ^ ν) (A * 4 ^ ν) 1 J tuple_x.ne ⟨0, trivial⟩
  obtain ⟨i, hi, hr⟩ := rank_bound_via_two_maps one_pos ((Nat.pow_le_pow_right (Nat.succ_pos _) nat_matrix_to_real).trans_lt hN)
  obtain ⟨c, c0, hc⟩ := complexity_bound_with_sum_type ν ((i + 1) * A) (C * 4 ^ ν) le_rfl
  rw [show (i + 1) * A * 4 ^ ν + C * 4 ^ ν = C * 4 ^ ν + i * (A * 4 ^ ν) + A * 4 ^ ν by ring] at hc
  have s0 : 0 < 4 ^ ν := by positivity
  have lift_to_q_module_via_pi : (i + 1) * A ≤ 4 ^ ν := (Nat.mul_le_mul_right A (by omega)).trans left_kernel_of_one_minus_eps
  generalize 4 ^ ν = s at left_kernel_of_one_minus_eps hN hK hr hc s0 lift_to_q_module_via_pi
  have mul_nonneg_eisenstein : C * s + i * (A * s) + A * s ≤ C * s + J * 1 * (A * s) := by
    have := Nat.mul_le_mul_right (A * s) (show i + 1 ≤ J * 1 from hi)
    rw [add_mul, one_mul] at this
    omega
  generalize C * s + i * (A * s) = k' at hr hc mul_nonneg_eisenstein
  obtain ⟨K0, hK0⟩ : ∃ K0, 1 + K0 = k' + A * s := ⟨k' + A * s - 1, by have := Nat.mul_pos (show 0 < A by omega) s0; omega⟩
  obtain ⟨W, period_matrix_col0, period_matrix_col1, third_moment_residual⟩ := den opaque_theorem_10 logHeight_sum_bound tuple_x dense (1 + 65 * (k' + A * s))
  have n1 : (2 ^ ν * (2 * (1 + 65 * (k' + A * s)) + 1) ^ card ι) ^ 2 ≤ Z ^ small_height_null_vector :=
    (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) nat_matrix_to_real)) 2).trans ((hK _ mul_nonneg_eisenstein).trans (Nat.pow_le_pow_right (by omega) four_element_fin_vector))
  have n0 : 1 ≤ 2 ^ ν := Nat.one_le_two_pow
  generalize (2 * (1 + 65 * (k' + A * s)) + 1) ^ card ι = left_minus_right_mul at period_matrix_col0 n1
  generalize 2 ^ ν = n at hc n1 n0
  have real_combined_power_bound : ((n : ℝ) * left_minus_right_mul) ^ 2 * t ≤ 1 := (mul_le_mul_of_nonneg_right (by exact_mod_cast n1) t0).trans (not_le.1 h).le
  obtain ⟨Γ, hΓ⟩ : ∃ Γ : AddSubgroup T, ∀ a, a ∈ Γ ↔ CompatibleResidueMapClass k (x a) :=
    ⟨{ carrier := {a | CompatibleResidueMapClass k (x a)}
       add_mem' := fun a b => ((orbit_set_is_closed ι T x L' tuple_x).2 k closure_under_ops_3 _ _ a b).1
       zero_mem' := approx_zero_diophantine_approximation_main_3
       neg_mem' := fun a => by
         have := ((orbit_set_is_closed ι T x L' tuple_x).2 k closure_under_ops_3 _ _ approx_zero_diophantine_approximation_main_3 a).2
         rwa [zero_sub] at this }, fun _ => Iff.rfl⟩
  have good : ∀ a ∈ W, ∀ n' ≤ n, CompatibleResidueMapClass k (x (n' • a)) ∧ ht (x (n' • a)) ≤ 2 * Z := fun a ha n' hn => by
    have field_extension_valuation_closure := norm_lower_bound_4.2.2 S left_minus_right_mul t t0 (fun b hb => (hS b hb).2) a (period_matrix_col0 ha)
    have existence_of_t_and_pi := norm_lower_bound_4.1 n' a
    rw [natCast_zsmul, Int.cast_natCast] at existence_of_t_and_pi
    obtain ⟨l, -, hl, rfl⟩ := period_matrix_col0 ha
    refine ⟨(hΓ _).1 (Γ.nsmul_mem (Γ.list_sum_mem fun b hb => (hl b hb).elim (fun m => (hΓ _).2 (hS b m).1) fun m => neg_mem_iff.1 ((hΓ _).2 (hS _ m).1)) _), ?_⟩
    have ev_negation_identity : (n' : ℝ) ^ 2 ≤ n ^ 2 := by gcongr
    have existence_of_z_v_t_pi := (mul_le_mul_of_nonneg_left field_extension_valuation_closure (sq_nonneg (n' : ℝ))).trans (mul_le_mul_of_nonneg_right ev_negation_identity (by positivity))
    rw [← mul_assoc, ← mul_pow] at existence_of_z_v_t_pi
    linarith [hU (n' • l.sum)]
  have half_rank : bounded_integral_family_bilinear_form_shift_operator x := affine_set M.map_aeval_2.join_adjoin_refinement
  obtain ⟨i0, choice_I2_lower_bound, ne⟩ := Fintype.exists_pair_of_one_lt_card (show 1 < card ι by omega)
  have theta_nonvanishing_teichmuller_lift_congruence : (fun z => x z i0) ≠ 0 := by simpa using derivation_like_property_aeval x M.map_aeval_2.lin ne.symm 0
  have h_commutator_defect : ∀ d : Q, (fun z => x z choice_I2_lower_bound - d * x z i0) ∈ expressible_with_equality_constraint 1 x := fun d => by
    have := (expressible_with_equality_constraint 1 x).sub_mem (coordinate_in_first_product_submodule choice_I2_lower_bound) ((expressible_with_equality_constraint 1 x).smul_mem d (coordinate_in_first_product_submodule i0))
    exact this
  obtain ⟨φ, v, ratio_le_sum_cross⟩ := fin4_to_finsupp
  have power_sum_product_bound := fun d : Q => finite_set_power_finite half_rank (h_commutator_defect d) (coordinate_in_first_product_submodule i0) K0
  rw [hK0] at power_sum_product_bound
  obtain ⟨p, -, ρ, product_triple_homomorphism, bound_q_P, block_count_with_ceil⟩ := field_sum_sq_bound {a ∈ W | x a i0 ≠ 0} (period_matrix_col1.subset fun a m => m.1) (fun a => φ (x a choice_I2_lower_bound / x a i0))
    (fun Y => ∃ g ∈ expressible_with_equality_constraint (k' + A * s) x, g ≠ 0 ∧ ∀ a ∈ Y, g a = 0) (fun Y Y' sub m => m.imp fun g q => ⟨q.1, q.2.1, fun a ha => q.2.2 a (sub ha)⟩)
    ⟨_, (power_sum_product_bound 0).1, (power_sum_product_bound 0).2 (derivation_like_property_aeval x M.map_aeval_2.lin ne 0) theta_nonvanishing_teichmuller_lift_congruence, fun a ha => ha.elim⟩
    (fun p _ => ⟨_, (power_sum_product_bound (x p choice_I2_lower_bound / x p i0)).1, (power_sum_product_bound _).2 (derivation_like_property_aeval x M.map_aeval_2.lin ne _) theta_nonvanishing_teichmuller_lift_congruence, fun a ha => mul_eq_zero_of_left (by
      rw [← φ.injective ha.2]
      exact sub_eq_zero.2 (div_mul_cancel₀ _ ha.1.2).symm) _⟩) fun Y hY sub => by
    choose g g1 g2 eta2_over_eta3_cubed using hY
    have q := eval_set_finprod_mem half_rank (coordinate_in_first_product_submodule i0) Finset.univ g g1
    rw [show (Finset.univ : Finset (Option (Fin 8 × Fin 8))).card = 65 by simp] at q
    refine q.2 theta_nonvanishing_teichmuller_lift_congruence g2 (third_moment_residual _ q.1 fun a ha => ?_)
    by_cases h0 : x a i0 = 0
    · exact mul_eq_zero_of_left h0 _
    obtain ⟨o, ho⟩ := mem_iUnion.1 (sub ⟨ha, h0⟩)
    rw [Pi.mul_apply, Finset.prod_apply]
    exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ o) (eta2_over_eta3_cubed o a ho))
  replace bound_q_P := fun g m q => by_contra fun q' => bound_q_P ⟨g, m, q', q⟩
  replace block_count_with_ceil := fun g m q => by_contra fun q' => block_count_with_ceil ⟨g, m, q', q⟩
  obtain ⟨r, j, z, z', scaled_lambda, substitution_preserves_property, d1, d2, sp⟩ := logHeight_sum_bound T _ _ _ _ (prod_type_decidable (fun J z => c z * row x n ((i + 1) * A) (C * s) z J) _ _ (fun g m => bound_q_P g (hc.le m)) fun g m => block_count_with_ceil g (hc.le m))
  obtain ⟨S', T', inj, hst⟩ := succ_from_bound half_rank (k := k') (m := A * s) (fun l z => c z * row x n ((i + 1) * A) (C * s) z (j l)) _ (h_commutator_defect (x p choice_I2_lower_bound / x p i0)) (coordinate_in_first_product_submodule i0) theta_nonvanishing_teichmuller_lift_congruence (fun g m => sp g (hc.ge m))
    fun g m q => block_count_with_ceil g m fun a ha => q a (Or.inr ha)
  have ev : ∀ a, x a i0 ≠ 0 → v (((x a choice_I2_lower_bound - x p choice_I2_lower_bound / x p i0 * x a i0) / x a i0) ^ (A * s)) = ‖φ (x a choice_I2_lower_bound / x a i0) - φ (x p choice_I2_lower_bound / x p i0)‖ ^ (A * s) := fun a ha => by
    rw [map_pow, ratio_le_sum_cross, sub_div, mul_div_cancel_right₀ _ ha, map_sub]
  have lo : ∀ q, (2 * ρ) ^ (A * s) ≤ v (((x (z q) choice_I2_lower_bound - x p choice_I2_lower_bound / x p i0 * x (z q) i0) / x (z q) i0) ^ (A * s)) := fun q => by
    rw [ev _ (substitution_preserves_property q).1.1.2]
    exact pow_le_pow_left₀ (by positivity) (substitution_preserves_property q).1.2 _
  have up : ∀ q, v (((x (z' q) choice_I2_lower_bound - x p choice_I2_lower_bound / x p i0 * x (z' q) i0) / x (z' q) i0) ^ (A * s)) ≤ ρ ^ (A * s) := fun q => by
    rw [ev _ (substitution_preserves_property q).2.1.2]
    exact pow_le_pow_left₀ (norm_nonneg _) (substitution_preserves_property q).2.2 _
  have E := precompose_injective v r _ _ _ S' T' _ _ (((2 * ρ) ^ (A * s)) ^ finrank Q (expressible_with_equality_constraint k' x)) ((ρ ^ (A * s)) ^ finrank Q (expressible_with_equality_constraint k' x)) d1 d2 inj
    (fun q => v.pos_iff.1 (lt_of_lt_of_le (by positivity) (lo q))) (hst z fun q => ⟨Or.inl (substitution_preserves_property q).1, (substitution_preserves_property q).1.1.2⟩) (hst z' fun q => ⟨Or.inr (substitution_preserves_property q).2, (substitution_preserves_property q).2.1.2⟩)
    (by positivity) fun I hI => by
      have := prod_card_bound I _ _ (by positivity) lo (fun q => v.nonneg _) up
      rwa [hI] at this
  have sum_is_type_fn : ∀ y : Fin r → T, (∀ q, y q ∈ W) → (of fun q l => c (y q) * row x n ((i + 1) * A) (C * s) (y q) (j l)).det ≠ 0 →
      is_eigenform_under_fixing_subgroup v (of fun q l => c (y q) * row x n ((i + 1) * A) (C * s) (y q) (j l)) ≤ Z * (r * ((s + C * s) * (2 * Z)) + r * Real.log r) := fun y hy d => by
    have g1 := fun q => good _ (hy q) n le_rfl
    have g2 := fun q => good _ (hy q) 1 n0
    simp only [one_smul] at g2
    have eta2_over_eta3_cubed := fun q => height_bound_for_tensor_product hk (tuple_x.ne _) (tuple_x.ne _) (g1 q).1 (g2 q).1 (c0 (y q)) j
    refine ((uniform_height_bound_over_valuations k r Z _ fd single_derivation d fun q => (eta2_over_eta3_cubed q).1).2 φ v ratio_le_sum_cross).trans (mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) (Nat.cast_nonneg _))
    refine (Finset.sum_le_card_nsmul _ _ (((s : ℝ) + C * s) * (2 * Z)) fun q _ => (eta2_over_eta3_cubed q).2.trans ?_).trans_eq (by rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
    have a1 : (((i + 1) * A : ℕ) : ℝ) ≤ s := by exact_mod_cast lift_to_q_module_via_pi
    rw [add_mul (s : ℝ), Nat.cast_mul C]
    exact add_le_add ((mul_le_mul_of_nonneg_left (g1 q).2 (Nat.cast_nonneg _)).trans (mul_le_mul_of_nonneg_right a1 (by positivity)))
      (mul_le_mul_of_nonneg_left (g2 q).2 (by positivity))
  have r1 : r ≤ rank_in_subset (k' + A * s) x univ := by
    have a := project_x (fun J z => c z * row x n ((i + 1) * A) (C * s) z J) (Subtype.val : {w ∈ {a ∈ W | x a i0 ≠ 0} | ‖φ (x w choice_I2_lower_bound / x w i0) - φ (x p choice_I2_lower_bound / x p i0)‖ ≤ ρ} → T)
    rw [hc] at a
    exact (scaled_lambda.trans_le a).trans (project_x (fun w (z : (univ : Set T)) => product_powers (k' + A * s) (x z) w) fun z : T => ⟨z, trivial⟩)
  have r2 : rank_in_subset k' x univ ≤ finrank Q (expressible_with_equality_constraint k' x) := by
    have a := project_x (fun w z => product_powers k' (x z) w) (Subtype.val : ↥(univ : Set T) → T)
    exact a
  have real_inequality_convexity := (bilinear_rank k').1
  refine fin product_triple_homomorphism (real_inequality_convexity.trans_le r2) (by omega) ((r1.trans ((bilinear_rank _).2.2.trans ((Nat.pow_le_pow_right (Nat.succ_pos _) nat_matrix_to_real).trans
    (Nat.pow_le_pow_left (Nat.succ_le_succ mul_nonneg_eisenstein) R)))).trans_lt hN) left_kernel_of_one_minus_eps s0 flattening_exists hA le_rfl (sum_is_type_fn z (fun q => (substitution_preserves_property q).1.1.1) d1) (sum_is_type_fn z' (fun q => (substitution_preserves_property q).2.1.1) d2) ?_ E
  unfold wt
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl
