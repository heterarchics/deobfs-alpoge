import Proofs.lattice_approximation_construction_2

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.lattice_approximation_construction
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.weighted_triple_approximation normed_smul_metric_space

namespace extend_independent_family

theorem extend_independent_family_2 {N n : ℕ} [NeZero N] {Δ : Type} {E : product_finite_type → Fin n → ZMod N} {Z : product_finite_type → Δ} (hE : uniform_random_variable E)
    (hi : Indep E Z) : ∃ E' : product_finite_type → Fin (n + 1) → ZMod N, uniform_random_variable E' ∧ Indep E' Z ∧
      ∀ ω (a : Fin n), E' ω a.castSucc = E ω a := by
  obtain ⟨F, hF, hFi⟩ := exists_independent_surjective (ZMod N) (hE.1.computable_pair_computable_function_closure_5_2 hi.2.1)
  have hFE : Indep F E := hFi.mono (independent_family_measure.measurable_self F) (independent_family_measure.relation_left_projection E Z)
  have hu : uniform_random_variable (computable_pair_computable_function_closure_5_2 E F) := indep_pair_iff_probabilistic_independence_bounds_2.2 ⟨hE, hF, hFE.symm⟩
  have hEF : Indep (computable_pair_computable_function_closure_5_2 E F) Z := (hFi.shift_assoc hi).1.mono
    (fun ω ω' h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)) (independent_family_measure.measurable_self Z)
  let e : (Fin n → ZMod N) × ZMod N ≃ (Fin (n + 1) → ZMod N) :=
    { toFun := fun x => Fin.snoc (α := fun _ => ZMod N) x.1 x.2
      invFun := fun f => (Fin.init f, f (Fin.last n))
      left_inv := fun x => by simp
      right_inv := fun f => by simp }
  refine ⟨fun ω => e (computable_pair_computable_function_closure_5_2 E F ω), independent_family_measure.measurable_comp_equiv hu e,
    hEF.mono (fun ω ω' h => congrArg e h) (independent_family_measure.measurable_self Z), fun ω a => ?_⟩
  simp [e, computable_pair_computable_function_closure_5_2]

end extend_independent_family

theorem averaged_box_element_approximation (h_eval_restrict : evaluation_restriction_shift_and_lift_properties) (h_eval_dist_col : coefficient_perturbation_distance_bound) : extend_independent_family := by
  intro p _ _ W _ n k l θ R t J η δ D L q _ c I u i v hN hP hq norm_inv_two_rat_le_one hη hI hu hA hk hlk boolean_component_weight hinj
  have hsub : (c.box i).I ⊆ I := by
    intro x hx
    simp only [Box.I, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · rw [(c.two_element_finset i).1]
      exact hI i (by omega)
    · rw [(c.two_element_finset i).2]
      exact hI (i + 1) (by omega)
  have label : ∀ a, stabilizer_of_fixed_point (coordinate_projection_probabilistic_independence_bounds I) ((c.box i).g (v a) • u) := fun a =>
    (hu.smul _).mono fun ω ω' e => ((((c.box i).multi_poly_index_map (v a)).mono hsub).inv_2).2 ω ω' e
  have next_witness : Function.Injective fun a => ((v a : ℤ) : ZMod p) := fun a b h => hinj (by simpa using h)
  have h_alg_map_in_e : Function.Injective fun a => ((v a : ℤ) : AlgebraicClosure (ZMod p)) := fun a b h =>
    next_witness ((algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective (by simpa only [map_intCast] using h))
  refine ⟨cond_set_closed_smul (eval_preserves_valuation_condition h_alg_map_in_e label 0) _, fun E hE hi => ?_⟩
  obtain ⟨E', h_k_exists_2, hi', extended_family⟩ := extend_independent_family.extend_independent_family_2 hE hi
  have hf : measurable_wrt (fun ω (a : Fin (n + 1)) => int_to_zmod_reduction (p ^ n) (zmod_to_int_lift (c.X a)) ω) (coordinate_projection_probabilistic_independence_bounds I) := fun ω ω' e => funext fun a => by
    have h := congrFun e ⟨c.name a, hI a (Nat.lt_succ_iff.1 a.2)⟩
    simp only [int_to_zmod_reduction, zmod_to_int_lift, chain_of_boxes.X, var_image, coordinate_projection_probabilistic_independence_bounds] at h ⊢
    rw [h]
  have h_inclusion_matrix : uniform_random_variable (fun ω a => E' ω a + int_to_zmod_reduction (p ^ n) (zmod_to_int_lift (c.X a)) ω) := (sieve_projection_bounds.shift h_k_exists_2 hi' hf).1
  have hi'' : Indep (fun ω a => E' ω a + int_to_zmod_reduction (p ^ n) (zmod_to_int_lift (c.X a)) ω) (coordinate_projection_probabilistic_independence_bounds I) := (sieve_projection_bounds.shift h_k_exists_2 hi' hf).2
  have s0 : polynomial_coefficient_update E' i 0 = E := by
    funext ω a
    simp [polynomial_coefficient_update, extended_family]
  have h_coefficient_update : polynomial_coefficient_update (fun ω a => E' ω a + int_to_zmod_reduction (p ^ n) (zmod_to_int_lift (c.X a)) ω) i 0 =
      fun ω a => E ω a + int_to_zmod_reduction (p ^ n) (zmod_to_int_lift (c.X a)) ω := by
    funext ω a
    simp [polynomial_coefficient_update, extended_family]
  have ht : 0 < t := by linarith [hN.entropy_of_map.2.1]
  have one := h_eval_restrict L (c := fun a => (v a : ℤ)) (y := fun a => (c.box i).g (v a) • u) i hP ht hη hk hlk
    next_witness h_k_exists_2 hi' label
  have two := h_eval_restrict L (c := fun a => (v a : ℤ)) (y := fun a => (c.box i).g (v a) • u) i hP ht hη hk hlk
    next_witness h_inclusion_matrix hi'' label
  rw [s0] at one
  rw [h_coefficient_update] at two
  have realized_L_lipschitz := eval_lipschitz_in_z_probabilistic_independence_bounds p h_alg_map_in_e
    (fun a => g_interpolation_def L n (polynomial_coefficient_update (fun ω a => E' ω a + int_to_zmod_reduction (p ^ n) (zmod_to_int_lift (c.X a)) ω) i (v a)) ⊞₂ (c.box i).g (v a) • u)
    (fun a => g_interpolation_def L n (polynomial_coefficient_update E' i (v a)) ⊞₂ (c.box i).g (v a) • u) 0
  have sum := Finset.sum_le_card_nsmul Finset.univ _ (δ + 1 / 2) fun a _ =>
    h_eval_dist_col L c i (v a) hN hP hq norm_inv_two_rat_le_one hI hu hA (boolean_component_weight a) h_k_exists_2 hi'
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at sum
  have transition_matrix_existence : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have mid : dist ((k : ℝ≥0)⁻¹ • morphism_evaluation_at_points p (fun a => (v a : ℤ)) (fun a =>
        g_interpolation_def L n (polynomial_coefficient_update (fun ω a => E' ω a + int_to_zmod_reduction (p ^ n) (zmod_to_int_lift (c.X a)) ω) i (v a)) ⊞₂ (c.box i).g (v a) • u) 0)
      ((k : ℝ≥0)⁻¹ • morphism_evaluation_at_points p (fun a => (v a : ℤ)) (fun a =>
        g_interpolation_def L n (polynomial_coefficient_update E' i (v a)) ⊞₂ (c.box i).g (v a) • u) 0) ≤ δ + 1 / 2 := by
    rw [normed_smul_metric_space.dist_smul_eq_smul_dist_normed_cone_structure, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_le_iff₀ transition_matrix_existence]
    exact realized_L_lipschitz.trans sum
  have h2t : 2 / t ≤ 1 / 2 := by
    rw [div_le_div_iff₀ ht (by norm_num)]
    linarith [hN.entropy_of_map.2.1]
  calc _ ≤ _ := dist_triangle4 _ _ _ _
    _ ≤ 2 / t + (δ + 1 / 2) + 2 / t := add_le_add (add_le_add (by rw [dist_comm]; exact two) mid) one
    _ ≤ δ + 2 := by linarith

end bounded_height_framework.E.lattice_approximation_construction
