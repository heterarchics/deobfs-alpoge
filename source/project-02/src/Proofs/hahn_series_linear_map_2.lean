import Proofs.hypothesis_implication_chain_2
import Proofs.power_series_basis_span
import Proofs.hahn_series_base_change_3

noncomputable section

open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.zeta_function_structure
open integral_covering_and_lifting

variable {R : Type} [CommRing R] {g : ℕ}

private theorem laurent_series_vanishes_at_neg_infinity (y : R⸨X⸩) : ∃ N : ℕ, ∀ l ≥ N, y.coeff (-(l : ℤ)) = 0 :=
  ⟨(-y.order).toNat + 1, fun _ _ => HahnSeries.coeff_eq_zero_of_lt_order (by omega)⟩

private theorem derivation_action_expansion (p : ℕ → R) (y : R⸨X⸩) {N : ℕ} (hN : ∀ l ≥ N, y.coeff (-(l : ℤ)) = 0) :
    gen_element_of_index_schanuel_main_existence p y = ∑ l ∈ Finset.range N, y.coeff (-(l : ℤ)) * p l := by
  unfold gen_element_of_index_schanuel_main_existence
  refine finsum_eq_sum_of_support_subset _ fun l hl => ?_
  rw [Finset.mem_coe, Finset.mem_range]
  by_contra h
  exact hl (by simp [hN l (by omega)])

private theorem eval_neg_coeff_zero (p : ℕ → R) : gen_element_of_index_schanuel_main_existence p 0 = 0 := by
  simp [gen_element_of_index_schanuel_main_existence]

private theorem eval_neg_add (p : ℕ → R) (y z : R⸨X⸩) : gen_element_of_index_schanuel_main_existence p (y + z) = gen_element_of_index_schanuel_main_existence p y + gen_element_of_index_schanuel_main_existence p z := by
  obtain ⟨M, hM⟩ := laurent_series_vanishes_at_neg_infinity y
  obtain ⟨N, hN⟩ := laurent_series_vanishes_at_neg_infinity z
  rw [derivation_action_expansion p y (N := M + N) fun l hl => hM l (by omega),
    derivation_action_expansion p z (N := M + N) fun l hl => hN l (by omega),
    derivation_action_expansion p (y + z) (N := M + N) fun l hl => by
      rw [HahnSeries.coeff_add, hM l (by omega), hN l (by omega), add_zero],
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ => by rw [HahnSeries.coeff_add, add_mul]

private theorem eval_neg_smul (p : ℕ → R) (a : R) (y : R⸨X⸩) : gen_element_of_index_schanuel_main_existence p (a • y) = a * gen_element_of_index_schanuel_main_existence p y := by
  obtain ⟨N, hN⟩ := laurent_series_vanishes_at_neg_infinity y
  rw [derivation_action_expansion p y hN, derivation_action_expansion p (a • y) (N := N) fun l hl => by
      rw [HahnSeries.coeff_smul, hN l hl, smul_zero], Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by rw [HahnSeries.coeff_smul, smul_eq_mul, mul_assoc]

private def eval_neg_coeff_linear_map (p : ℕ → R) : R⸨X⸩ →ₗ[R] R where
  toFun := gen_element_of_index_schanuel_main_existence p
  map_add' := eval_neg_add p
  map_smul' := eval_neg_smul p

private theorem hahn_series_eval_basis_element {C : step_function_structure_matrix_step_filtration_foundations R g} (hC : C.good_hypotheses) {p : ℕ → R} (hp : ∀ j ∈ C.cardinality_delta_norm_bounds, p j = 0) (j : ℕ) :
    gen_element_of_index_schanuel_main_existence p (C.f j) = p j := by
  by_cases hj : j ∈ C.cardinality_delta_norm_bounds
  · rw [hC.zero j hj, hp j hj, eval_neg_coeff_zero]
  · unfold gen_element_of_index_schanuel_main_existence
    rw [finsum_eq_single _ j fun l hl => ?_]
    · rw [hC.valuation_subring_span_decomposition j hj j hj]
      simp
    · by_cases hlg : l ∈ C.cardinality_delta_norm_bounds
      · rw [hp l hlg, mul_zero]
      · rw [hC.valuation_subring_span_decomposition j hj l hlg]
        simp [hl]

private theorem eval_neg_coeff_mul {C : step_function_structure_matrix_step_filtration_foundations R g} (hC : C.good_hypotheses) {p : ℕ → R} (hp : is_cone_point C p)
    {y z : R⸨X⸩} (hy : y ∈ Submodule.span R (Set.range C.f)) (hz : z ∈ Submodule.span R (Set.range C.f)) :
    gen_element_of_index_schanuel_main_existence p (y * z) = gen_element_of_index_schanuel_main_existence p y * gen_element_of_index_schanuel_main_existence p z := by
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    induction hz using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨b, rfl⟩ := hx
      rw [← hp.2.2 a b, hahn_series_eval_basis_element hC hp.2.1, hahn_series_eval_basis_element hC hp.2.1]
    | zero => rw [mul_zero, eval_neg_coeff_zero, mul_zero]
    | add u v _ _ hu frame_derivative_formula => rw [mul_add, eval_neg_add, eval_neg_add, hu, frame_derivative_formula, mul_add]
    | smul c u _ hu =>
      rw [← HahnSeries.C_mul_eq_smul, mul_left_comm, HahnSeries.C_mul_eq_smul, eval_neg_smul,
        HahnSeries.C_mul_eq_smul, eval_neg_smul, hu, mul_left_comm]
  | zero => rw [zero_mul, eval_neg_coeff_zero, zero_mul]
  | add u v _ _ hu frame_derivative_formula => rw [add_mul, eval_neg_add, eval_neg_add, hu, frame_derivative_formula, add_mul]
  | smul c u _ hu =>
    rw [← HahnSeries.C_mul_eq_smul, mul_assoc, HahnSeries.C_mul_eq_smul, eval_neg_smul, HahnSeries.C_mul_eq_smul,
      eval_neg_smul, hu, mul_assoc]

private theorem algebra_map_hahn_series_fiber_integral_analyticity (r : R) : algebraMap R R⸨X⸩ r = HahnSeries.C r := by
  rw [HahnSeries.algebraMap_apply']
  simp

private theorem eval_algebra_map_eq_id {C : step_function_structure_matrix_step_filtration_foundations R g} (hC : C.good_hypotheses) {p : ℕ → R} (hp : is_cone_point C p) (r : R) :
    gen_element_of_index_schanuel_main_existence p (algebraMap R R⸨X⸩ r) = r := by
  rw [algebra_map_hahn_series_fiber_integral_analyticity, ← mul_one (HahnSeries.C r), HahnSeries.C_mul_eq_smul, eval_neg_smul, ← hC.one, hahn_series_eval_basis_element hC hp.2.1, hp.1, mul_one]

private def algHom_from_sequence (C : step_function_structure_matrix_step_filtration_foundations R g) (hC : C.good_hypotheses) (p : ℕ → R) (hp : is_cone_point C p) : C.ring →ₐ[R] R where
  toFun y := gen_element_of_index_schanuel_main_existence p y.1
  map_one' := by
    show gen_element_of_index_schanuel_main_existence p (1 : R⸨X⸩) = 1
    rw [← hC.one, hahn_series_eval_basis_element hC hp.2.1, hp.1]
  map_mul' y z := eval_neg_coeff_mul hC hp ((power_series_basis_span.ring_eq_span_range_f hC _).1 y.2)
    ((power_series_basis_span.ring_eq_span_range_f hC _).1 z.2)
  map_zero' := eval_neg_coeff_zero p
  map_add' y z := eval_neg_add p y.1 z.1
  commutes' r := eval_algebra_map_eq_id hC hp r

private theorem algHom_from_curve_is_evaluation {C : step_function_structure_matrix_step_filtration_foundations R g} (hC : C.good_hypotheses) (χ : C.ring →ₐ[R] R) :
    ∃ p, is_cone_point C p ∧ ∀ y, χ y = gen_element_of_index_schanuel_main_existence p y.1 := by
  let e : ℕ → C.ring := fun j => ⟨C.f j, Algebra.subset_adjoin ⟨j, rfl⟩⟩
  let p : ℕ → R := fun j => χ (e j)
  have key : ∀ y : C.ring, χ y = gen_element_of_index_schanuel_main_existence p y.1 := by
    intro y
    obtain ⟨N, hN⟩ := laurent_series_vanishes_at_neg_infinity y.1
    have hy : y = ∑ l ∈ Finset.range N, y.1.coeff (-(l : ℤ)) • e l := by
      apply Subtype.ext
      refine ((power_series_basis_span.ring_iff_finite_sum_expansion hC y.1).1 y.2).trans ?_
      rw [finsum_eq_sum_of_support_subset _ (s := Finset.range N) fun l hl => ?_]
      · simp only [e, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Algebra.smul_def, algebra_map_hahn_series_fiber_integral_analyticity, HahnSeries.C_mul_eq_smul]
      · rw [Finset.mem_coe, Finset.mem_range]
        by_contra h
        exact hl (by simp [hN l (by omega)])
    rw [derivation_action_expansion p y.1 hN]
    calc χ y = χ (∑ l ∈ Finset.range N, y.1.coeff (-(l : ℤ)) • e l) := congrArg χ hy
      _ = _ := by simp only [map_sum, map_smul, smul_eq_mul, p]
  refine ⟨p, ⟨?_, fun j hj => ?_, fun a b => ?_⟩, key⟩
  · show χ (e 0) = 1
    rw [show e 0 = 1 from Subtype.ext hC.one, map_one]
  · show χ (e j) = 0
    rw [show e j = 0 from Subtype.ext (hC.zero j hj), map_zero]
  · show χ (e a) * χ (e b) = _
    rw [← map_mul, key]
    rfl

private theorem recurrence_for_large_index {C : step_function_structure_matrix_step_filtration_foundations R g} (hC : C.good_hypotheses) {p : ℕ → R} (hp : is_cone_point C p) {j : ℕ}
    (hj : 4 * g + 1 < j) : p j = p (2 * g + 1) * p (j - (2 * g + 1)) -
      ∑ l ∈ Finset.range j, (C.f (2 * g + 1) * C.f (j - (2 * g + 1))).coeff (-(l : ℤ)) * p l := by
  have hm : leading_term_at_k j (C.f (2 * g + 1) * C.f (j - (2 * g + 1))) := by
    have h := power_series_basis_span.weierstrass_mul (power_series_basis_span.f_k_weierstrass hC (j := 2 * g + 1) (by omega))
      (power_series_basis_span.f_k_weierstrass hC (j := j - (2 * g + 1)) (by omega))
    rwa [show 2 * g + 1 + (j - (2 * g + 1)) = j by omega] at h
  rw [hp.2.2, derivation_action_expansion p _ (N := j + 1) fun l hl => hm.2 _ (by omega), Finset.sum_range_succ, hm.1, one_mul]
  ring

private theorem unique_on_finite_interval {C : step_function_structure_matrix_step_filtration_foundations R g} (hC : C.good_hypotheses) {p p' : ℕ → R} (hp : is_cone_point C p)
    (hp' : is_cone_point C p') (h : ∀ j ∈ Set.Icc 1 (4 * g + 1), p' j = p j) : p' = p := by
  funext j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rcases Nat.lt_or_ge (4 * g + 1) j with hj | hj
    · rw [recurrence_for_large_index hC hp hj, recurrence_for_large_index hC hp' hj, ih _ (by omega), ih _ (by omega)]
      exact congrArg _ (Finset.sum_congr rfl fun l hl => by rw [ih l (Finset.mem_range.1 hl)])
    · rcases Nat.eq_zero_or_pos j with rfl | hj0
      · rw [hp.1, hp'.1]
      · exact h j ⟨hj0, hj⟩

private theorem values_in_subring {C : step_function_structure_matrix_step_filtration_foundations R g} (hC : C.good_hypotheses) {p : ℕ → R} (hp : is_cone_point C p) (S : Subring R)
    (hc : ∀ j w, C.c j w ∈ S) (h : ∀ j ∈ Set.Icc 1 (4 * g + 1), p j ∈ S) (j : ℕ) : p j ∈ S := by
  have hf : ∀ i n, (C.f i).coeff n ∈ S := fun i n => by
    simpa [step_function_structure_matrix_step_filtration_foundations.c] using hc i (n + i)
  have H_product_rule : ∀ a b n, (C.f a * C.f b).coeff n ∈ S := fun a b n => by
    rw [HahnSeries.coeff_mul]
    exact S.sum_mem fun _ _ => S.mul_mem (hf _ _) (hf _ _)
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rcases Nat.lt_or_ge (4 * g + 1) j with hj | hj
    · rw [recurrence_for_large_index hC hp hj]
      exact S.sub_mem (S.mul_mem (ih _ (by omega)) (ih _ (by omega)))
        (S.sum_mem fun l hl => S.mul_mem (H_product_rule _ _ _) (ih l (Finset.mem_range.1 hl)))
    · rcases Nat.eq_zero_or_pos j with rfl | hj0
      · rw [hp.1]
        exact S.one_mem
      · exact h j ⟨hj0, hj⟩

private theorem inverse_series_map_injective {R' : Type} [CommRing R'] (ρ : R →+* R') (p : ℕ → R) (y : R⸨X⸩) :
    gen_element_of_index_schanuel_main_existence (ρ ∘ p) (y.map ρ) = ρ (gen_element_of_index_schanuel_main_existence p y) := by
  obtain ⟨N, hN⟩ := laurent_series_vanishes_at_neg_infinity y
  rw [derivation_action_expansion p y hN, derivation_action_expansion (ρ ∘ p) (y.map ρ) (N := N) fun l hl => by
      rw [HahnSeries.map_coeff, hN l hl, map_zero], map_sum]
  exact Finset.sum_congr rfl fun l _ => by rw [HahnSeries.map_coeff, map_mul, Function.comp_apply]

private theorem solution_ring_hom_map {C : step_function_structure_matrix_step_filtration_foundations R g} {p : ℕ → R} (hp : is_cone_point C p) {R' : Type} [CommRing R']
    (ρ : R →+* R') : is_cone_point (C.map ρ) (ρ ∘ p) := by
  refine ⟨by rw [Function.comp_apply, hp.1, map_one], fun j hj => ?_, fun a b => ?_⟩
  · rw [Function.comp_apply, hp.2.1 j hj, map_zero]
  · rw [Function.comp_apply, Function.comp_apply, ← map_mul, hp.2.2, ← inverse_series_map_injective]
    congr 1
    exact map_mul (BaseChange.hahn_series_map_ring_hom_hahn_series_linear_maps ρ) (C.f a) (C.f b)

private theorem eval_agrees_under_isomorphism {C C' : step_function_structure_matrix_step_filtration_foundations R g} (hC : C.good_hypotheses) (hC' : C'.good_hypotheses)
    {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hΦ : C.ring.map (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩) = C'.ring) {p p' : ℕ → R} (hp : is_cone_point C p)
    (hp' : is_cone_point C' p') (h : ∀ j, p j = gen_element_of_index_schanuel_main_existence p' (Φ (C.f j))) : ∀ y ∈ C.ring, gen_element_of_index_schanuel_main_existence p y = gen_element_of_index_schanuel_main_existence p' (Φ y) := by
  have hmem : ∀ x ∈ C.ring, Φ x ∈ C'.ring := fun x hx => hΦ ▸ Subalgebra.mem_map.2 ⟨x, hx, rfl⟩
  have h_deformation : ∀ {D : step_function_structure_matrix_step_filtration_foundations R g}, D.good_hypotheses → ∀ x ∈ D.ring, x ∈ Submodule.span R (Set.range D.f) :=
    fun hD x hx => (power_series_basis_span.ring_eq_span_range_f hD x).1 hx
  intro y hy
  have hy' : y ∈ Algebra.adjoin R (Set.range C.f) := hy
  clear hy
  induction hy' using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    rw [hahn_series_eval_basis_element hC hp.2.1, h]
  | algebraMap r => rw [AlgEquiv.commutes, eval_algebra_map_eq_id hC hp, eval_algebra_map_eq_id hC' hp']
  | add x z _ _ hx hz => rw [map_add, eval_neg_add, eval_neg_add, hx, hz]
  | mul x z hx' hz' hx hz =>
    rw [map_mul, eval_neg_coeff_mul hC hp (h_deformation hC x hx') (h_deformation hC z hz'),
      eval_neg_coeff_mul hC' hp' (h_deformation hC' _ (hmem x hx')) (h_deformation hC' _ (hmem z hz')), hx, hz]

private theorem unique_sequence_under_isomorphism {C C' : step_function_structure_matrix_step_filtration_foundations R g} (hC : C.good_hypotheses) (hC' : C'.good_hypotheses) {μ : Rˣ}
    {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hiso : C.matroid_isomorphism C' μ Φ) {p : ℕ → R} (hp : is_cone_point C p) :
    (∃! p', is_cone_point C' p' ∧ ∀ j, p j = gen_element_of_index_schanuel_main_existence p' (Φ (C.f j))) ∧
      ∀ p', is_cone_point C' p' → (∀ j, p j = gen_element_of_index_schanuel_main_existence p' (Φ (C.f j))) → ∀ y ∈ C.ring, gen_element_of_index_schanuel_main_existence p y = gen_element_of_index_schanuel_main_existence p' (Φ y) := by
  have hΦ := hiso.2
  have hmem : ∀ x ∈ C.ring, Φ x ∈ C'.ring := fun x hx => hΦ ▸ Subalgebra.mem_map.2 ⟨x, hx, rfl⟩
  let E : C.ring ≃ₐ[R] C'.ring := (Φ.subalgebraMap C.ring).trans (Subalgebra.equivOfEq _ _ hΦ)
  have hE : ∀ x (hx : x ∈ C.ring), E.symm ⟨Φ x, hmem x hx⟩ = ⟨x, hx⟩ := fun x hx => by
    rw [AlgEquiv.symm_apply_eq]
    rfl
  obtain ⟨p', hp', frame_derivative_formula⟩ := algHom_from_curve_is_evaluation hC' ((algHom_from_sequence C hC p hp).comp (E.symm : C'.ring →ₐ[R] C.ring))
  have key : ∀ x ∈ C.ring, gen_element_of_index_schanuel_main_existence p x = gen_element_of_index_schanuel_main_existence p' (Φ x) := fun x hx => by
    rw [← frame_derivative_formula ⟨Φ x, hmem x hx⟩, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, hE x hx]
    rfl
  refine ⟨⟨p', ⟨hp', fun j => ?_⟩, fun p'' ⟨hp'', h''⟩ => ?_⟩,
    fun p'' hp'' h'' => eval_agrees_under_isomorphism hC hC' hΦ hp hp'' h''⟩
  · rw [← key _ (Algebra.subset_adjoin ⟨j, rfl⟩), hahn_series_eval_basis_element hC hp.2.1]
  · have h_log_height_bound_14 := eval_agrees_under_isomorphism hC hC' hΦ hp hp'' h''
    funext j
    have hj : C'.f j ∈ C.ring.map (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩) := hΦ ▸ Algebra.subset_adjoin ⟨j, rfl⟩
    obtain ⟨y, hy, h_rxj_in_o⟩ := Subalgebra.mem_map.1 hj
    rw [AlgEquiv.coe_toAlgHom] at h_rxj_in_o
    rw [← hahn_series_eval_basis_element hC' hp''.2.1, ← hahn_series_eval_basis_element hC' hp'.2.1, ← h_rxj_in_o, ← h_log_height_bound_14 y hy, key y hy]

theorem implication_a_to_b_holds_hahn_series_coefficients_and_embeddings : main_hypotheses_imply_canonical_period_axioms := by
  intro _ R _ g C hC
  exact ⟨algHom_from_curve_is_evaluation hC, fun p hp => ⟨⟨algHom_from_sequence C hC p hp, fun _ => rfl⟩, hahn_series_eval_basis_element hC hp.2.1,
    fun _ hp' h => unique_on_finite_interval hC hp hp' h, fun S hc h => values_in_subring hC hp S hc h,
    fun _ _ ρ => ⟨solution_ring_hom_map hp ρ, fun y => inverse_series_map_injective ρ p y⟩,
    fun _ _ _ hC' hiso => unique_sequence_under_isomorphism hC hC' hiso hp⟩⟩

end bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.zeta_function_structure
