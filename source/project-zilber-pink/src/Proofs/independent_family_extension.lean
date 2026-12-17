import Proofs.lattice_approximation_construction_2

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.lattice_approximation_construction
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.weighted_triple_approximation normed_smul_metric_space

namespace extend_independent_family

theorem extend_independent_family_2 {N n : ℕ} [NeZero N] {Δ : Type} {E : saturation_set → Fin n → ZMod N} {Z : saturation_set → Δ} (hE : proper_analytic_action_data E)
    (hi : Indep E Z) : ∃ E' : saturation_set → Fin (n + 1) → ZMod N, proper_analytic_action_data E' ∧ Indep E' Z ∧
      ∀ ω (a : Fin n), E' ω a.castSucc = E ω a := by
  obtain ⟨F, hF, hFi⟩ := integer_module_rank_bound (ZMod N) (hE.1.pair_height_add hi.2.1)
  have hFE : Indep F E := hFi.mono (independent_family_measure.Z_independent_of_itself F) (independent_family_measure.array_satisfies_property_with_shift E Z)
  have hu : proper_analytic_action_data (pair_height_add E F) := indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨hE, hF, hFE.symm⟩
  have hEF : Indep (pair_height_add E F) Z := (hFi.shift_associativity hi).1.mono
    (fun ω ω' h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)) (independent_family_measure.Z_independent_of_itself Z)
  let e : (Fin n → ZMod N) × ZMod N ≃ (Fin (n + 1) → ZMod N) :=
    { toFun := fun x => Fin.snoc (α := fun _ => ZMod N) x.1 x.2
      invFun := fun f => (Fin.init f, f (Fin.last n))
      left_inv := fun x => by simp
      right_inv := fun f => by simp }
  refine ⟨fun ω => e (pair_height_add E F ω), independent_family_measure.equiv_preserves_valid_config hu e,
    hEF.mono (fun ω ω' h => congrArg e h) (independent_family_measure.Z_independent_of_itself Z), fun ω a => ?_⟩
  simp [e, pair_height_add]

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
  have label : ∀ a, stabilizer_of_coloring (coordinate_projection_probabilistic_independence_bounds I) ((c.box i).g (v a) • u) := fun a =>
    (hu.smul _).mono fun ω ω' e => ((((c.box i).project_all (v a)).mono hsub).action_preserves_membership).2 ω ω' e
  have next_witness : Function.Injective fun a => ((v a : ℤ) : ZMod p) := fun a b h => hinj (by simpa using h)
  have h_alg_map_in_e : Function.Injective fun a => ((v a : ℤ) : AlgebraicClosure (ZMod p)) := fun a b h =>
    next_witness ((algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective (by simpa only [map_intCast] using h))
  refine ⟨measurable_smul_closed (weighted_sum_preserves_independence h_alg_map_in_e label 0) _, fun E hE hi => ?_⟩
  obtain ⟨E', h_k_exists_3, hi', extended_family⟩ := extend_independent_family.extend_independent_family_2 hE hi
  have hf : measurable_wrt (fun ω (a : Fin (n + 1)) => real_span_lie (p ^ n) (inv_apply_2 (c.X a)) ω) (coordinate_projection_probabilistic_independence_bounds I) := fun ω ω' e => funext fun a => by
    have h := congrFun e ⟨c.name a, hI a (Nat.lt_succ_iff.1 a.2)⟩
    simp only [real_span_lie, inv_apply_2, chain_of_boxes.X, submodule_finite_support_basis, coordinate_projection_probabilistic_independence_bounds] at h ⊢
    rw [h]
  have h_inclusion_matrix : proper_analytic_action_data (fun ω a => E' ω a + real_span_lie (p ^ n) (inv_apply_2 (c.X a)) ω) := (sieve_projection_bounds.shift h_k_exists_3 hi' hf).1
  have hi'' : Indep (fun ω a => E' ω a + real_span_lie (p ^ n) (inv_apply_2 (c.X a)) ω) (coordinate_projection_probabilistic_independence_bounds I) := (sieve_projection_bounds.shift h_k_exists_3 hi' hf).2
  have s0 : equiv_torus_element E' i 0 = E := by
    funext ω a
    simp [equiv_torus_element, extended_family]
  have h_coefficient_update : equiv_torus_element (fun ω a => E' ω a + real_span_lie (p ^ n) (inv_apply_2 (c.X a)) ω) i 0 =
      fun ω a => E ω a + real_span_lie (p ^ n) (inv_apply_2 (c.X a)) ω := by
    funext ω a
    simp [equiv_torus_element, extended_family]
  have ht : 0 < t := by linarith [hN.matrix_eq_entrywise.2.1]
  have one := h_eval_restrict L (c := fun a => (v a : ℤ)) (y := fun a => (c.box i).g (v a) • u) i hP ht hη hk hlk
    next_witness h_k_exists_3 hi' label
  have two := h_eval_restrict L (c := fun a => (v a : ℤ)) (y := fun a => (c.box i).g (v a) • u) i hP ht hη hk hlk
    next_witness h_inclusion_matrix hi'' label
  rw [s0] at one
  rw [h_coefficient_update] at two
  have minimizer_stability := lipschitz_bound_probabilistic_independence_bounds p h_alg_map_in_e
    (fun a => g_interpolation_def L n (equiv_torus_element (fun ω a => E' ω a + real_span_lie (p ^ n) (inv_apply_2 (c.X a)) ω) i (v a)) ⊞₂ (c.box i).g (v a) • u)
    (fun a => g_interpolation_def L n (equiv_torus_element E' i (v a)) ⊞₂ (c.box i).g (v a) • u) 0
  have sum := Finset.sum_le_card_nsmul Finset.univ _ (δ + 1 / 2) fun a _ =>
    h_eval_dist_col L c i (v a) hN hP hq norm_inv_two_rat_le_one hI hu hA (boolean_component_weight a) h_k_exists_3 hi'
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at sum
  have transition_matrix_existence : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have mid : dist ((k : ℝ≥0)⁻¹ • one_point_weighted_sum_probabilistic_independence_bounds p (fun a => (v a : ℤ)) (fun a =>
        g_interpolation_def L n (equiv_torus_element (fun ω a => E' ω a + real_span_lie (p ^ n) (inv_apply_2 (c.X a)) ω) i (v a)) ⊞₂ (c.box i).g (v a) • u) 0)
      ((k : ℝ≥0)⁻¹ • one_point_weighted_sum_probabilistic_independence_bounds p (fun a => (v a : ℤ)) (fun a =>
        g_interpolation_def L n (equiv_torus_element E' i (v a)) ⊞₂ (c.box i).g (v a) • u) 0) ≤ δ + 1 / 2 := by
    rw [normed_smul_metric_space.dist_smul_nnreal, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_le_iff₀ transition_matrix_existence]
    exact minimizer_stability.trans sum
  have h2t : 2 / t ≤ 1 / 2 := by
    rw [div_le_div_iff₀ ht (by norm_num)]
    linarith [hN.matrix_eq_entrywise.2.1]
  calc _ ≤ _ := dist_triangle4 _ _ _ _
    _ ≤ 2 / t + (δ + 1 / 2) + 2 / t := add_le_add (add_le_add (by rw [dist_comm]; exact two) mid) one
    _ ≤ δ + 2 := by linarith

end bounded_height_framework.E.lattice_approximation_construction
