import Proofs.hypotheses_bundle_structure
import Proofs.height_jacobian_valuation_bound

noncomputable section

open NumberField Height Real Module derivation_frame_existence derivation_frame_existence.primcodable_structure.place_log_height_bound bounded_height_framework_2 ideal_saturation_main_theorems.B

namespace ideal_saturation_main_theorems.D

open height_jacobian_specialization in
theorem auxiliary_data_implies_height_bound_chain : auxiliary_data_spectral_sl2_analytic → schneider_transcendence_height.pair_nonvanishing_indexed_family → height_bound_and_finite_place_inequality → matrix_determinant_height_bound_main_implication_chain_4 → height_bound_via_frame := by
  intro o integrated_slice_measure _ fourier_coefficient E ι _ _ _ s p m x ψ τ f top ind pair_zero_eq_eq fr r₀
  classical
  obtain ⟨K, _, _, j, t, rfl, hj⟩ := sub_2 τ
  obtain ⟨prod_type_decidable, d, δ, du, hd⟩ := lift_to_extended_index o.derivation_axioms_2 j t ind fun y => (hj _).2 ⟨y, rfl⟩
  obtain ⟨c, M₀, u, J, T, T₁, exp_half_product, torus_section, left_kernel_of_one_minus_eps, h_lattice_le_t, hb⟩ := fourier_coefficient E ι s p m x ψ _ f top ind pair_zero_eq_eq fr δ du
  choose u₀ hu using fun a i => (hj _).1 ((left_kernel_of_one_minus_eps a).2.2 i)
  have u1 : ∀ a i, u a i ≠ 0 := fun a => mod_index (fun b => δ b) (u a) ((left_kernel_of_one_minus_eps a).1.symm.trans_ne (left_kernel_of_one_minus_eps a).2.1)
  have on : ∀ a, j (one_2 t a) = one_2 (j ∘ t) a := Fin.cases (map_one j) fun _ => rfl
  have one_le_I1 : ∀ a, one_2 (j ∘ t) a ≠ 0 := Fin.cases one_ne_zero ind.ne_zero
  let P : diophantine_approximation_height_bounds.Pair :=
    { K := K, M := p, x := one_2 t, x_zero := rfl, x_ne := fun a e => one_le_I1 a (by rw [← on, e, map_zero]), adjoin_eq_top_2 := prod_type_decidable
      n := p, shift_deriv := d, r := 1, g := fun _ => 1, deg := fun _ => 0
      homogeneous := fun _ => MvPolynomial.isHomogeneous_one _ _, proper := ⟨0, by simp⟩ }
  have h_wronskian_commute : ∀ a, j (P.determinant_ratio (u₀ a)) = J a := fun a =>
    (to_matrix j (fun b => d b) (fun b => δ b) hd (u₀ a)).trans (by simp only [hu]; exact (left_kernel_of_one_minus_eps a).1.symm)
  obtain ⟨G, hG⟩ := integrated_slice_measure P (Fin c) u₀ (fun a i e => u1 a i ((hu a i).symm.trans ((congrArg j e).trans (map_zero j))))
    (fun a e => (left_kernel_of_one_minus_eps a).2.1 ((h_wronskian_commute a).symm.trans ((congrArg j e).trans (map_zero j)))) (1 / (2 * (m + 1))) (by positivity)
  choose C hC using fun n => hG n (Set.mem_univ n)
  have lo : ∀ y, main_arithmetic_geometry_results (j ∘ t) (j y) := fun y =>
    isAlgebraic_algebraMap (⟨j y, (hj _).2 ⟨y, rfl⟩⟩ : IntermediateField.adjoin ℚ (Set.range (j ∘ t)))
  obtain ⟨T₀, integral_operator_analytic, term_inv, s1, s2, main_theorem_chain_2_main_implication_chains, main_theorem_chain_3_main_implication_chains, hypotheses_implication_chain, e6_weight_finset⟩ := nth_element (main_arithmetic_geometry_results (j ∘ t)) (fun _ h => IsAlgebraic.inv h) (a := one_2 (j ∘ t)) (b := J)
    (c := u) (G := Finset.image (fun y : K => j y) G) torus_section (fun a => on a ▸ lo _) (fun a => h_wronskian_commute a ▸ lo _) (fun a i => hu a i ▸ lo _) h_lattice_le_t
    fun y h => by
      obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 h
      exact lo z
  refine ⟨T₀, T₁, 2 * (m * ∑ n ∈ Finset.range (r₀ + 1), |C n| + r₀ * (m + 2) * (1 + log M₀)), integral_operator_analytic,
    fun F _ _ M B ev hr M0 algebraically_closed_height_comparison ⟨φ, h⟩ good a₀ => ?_⟩
  have n0 : ∀ y ∈ T₀, y ≠ 0 → ev y ≠ 0 := fun y k => nz h (algebraically_closed_height_comparison k) (algebraically_closed_height_comparison (term_inv y k))
  have subset_of_b : (T : Set E) ⊆ B := fun y k => algebraically_closed_height_comparison (s1 k)
  obtain ⟨a, b, tt, S, ht, hS, k⟩ := quadratic_integral_bound (m := m) (τ := fun a => ev (one_2 (j ∘ t) a)) (u := fun a i => ev (u a i))
    (J := fun a => ev (J a)) M0 exp_half_product (n0 f main_theorem_chain_2_main_implication_chains pair_zero_eq_eq) (fun a => n0 _ (main_theorem_chain_3_main_implication_chains a) (one_le_I1 a)) (fun a => n0 _ (hypotheses_implication_chain a) (left_kernel_of_one_minus_eps a).2.1)
    (fun a i => n0 _ (e6_weight_finset a i) (u1 a i)) (fun w => (hb B F ev w.1 subset_of_b ⟨φ, h⟩).1
      fun q => (w.map_ratCast q).trans (by rw [← Rat.norm_cast_real, Real.norm_eq_abs]))
    (fun w => ((hb B F ev w.1 subset_of_b ⟨φ, h⟩).2 w.add_le).1) fun w period_matrix_col0 period_matrix_col1 => by
      obtain ⟨B', eval2_vanishing_specialized, h', commutator_N_d, component_2, parameter_y_at_least_one, y2⟩ := good w period_matrix_col0
      have q := ((hb B' F eval2_vanishing_specialized w.1 (fun y k => (component_2 y (s1 k)).1) h').2 w.add_le).2 commutator_N_d period_matrix_col1 parameter_y_at_least_one y2
      simp only [(component_2 _ main_theorem_chain_2_main_implication_chains).2, fun a => (component_2 _ (main_theorem_chain_3_main_implication_chains a)).2, fun a => (component_2 _ (hypotheses_implication_chain a)).2, fun a i => (component_2 _ (e6_weight_finset a i)).2] at q
      exact q
  obtain ⟨A, χ, hA, hq, hχ⟩ := weighted_pair_construction h j
  let z : V.pointed_stalk_hom K F := ⟨A, χ⟩
  have evaluate_over_D : ∀ (y : K) {y' : E}, j y = y' → y' ∈ T₀ → z.val y = ev y' := fun y y' e k => by
    subst e
    exact (dif_pos (hA y (algebraically_closed_height_comparison k))).trans (hχ ⟨y, hA y (algebraically_closed_height_comparison k)⟩)
  have main : V.height_sum_diophantine_approximation_framework_2_2 (fun β => z.val (P.determinant_ratio (u₀ β))) (fun β i => z.val (u₀ β i)) a b ≤
      1 / (2 * (m + 1)) * logHeight (fun i => z.val (one_2 t i)) + C (finrank ℚ F) * (1 + log |(discr F : ℝ)|) :=
    hC _ F rfl z (fun g k => hA g (algebraically_closed_height_comparison (s2 (Finset.mem_image_of_mem _ k)))) hq a b
  rw [funext fun β => evaluate_over_D _ (h_wronskian_commute β) (hypotheses_implication_chain β), funext₂ fun β i => evaluate_over_D _ (hu β i) (e6_weight_finset β i), funext fun i => evaluate_over_D _ (on i) (main_theorem_chain_3_main_implication_chains i)] at main
  have fs : ∑ w : InfinitePlace F, w.mult * log (w (ev (J (a w)))) + ∑ w ∈ S, (log (w (ev (J (b w)))) - tt w) ≤
      V.height_sum_diophantine_approximation_framework_2_2 (fun β => ev (J β)) (fun β i => ev (u β i)) a b := by
    rw [V.height_sum_diophantine_approximation_framework_2_2, finsum_eq_sum_of_support_subset (s := S) _ fun w q => by
      by_contra r
      refine q ?_
      have r2 : w (ev (J (b w))) = 1 := (hS w r (b w)).1
      have real_inequality_convexity : ∀ i, w (ev (u (b w) i)) = 1 := (hS w r (b w)).2
      simp only [r2, real_inequality_convexity, log_one, ne_eq, not_true, exists_false, if_false, sub_zero]]
    refine add_le_add le_rfl (Finset.sum_le_sum fun w _ => sub_le_sub_left ?_ _)
    split_ifs with q
    · obtain e | ⟨-, e⟩ := ht w
      · exact e.ge
      · exact q.elim fun i n => (n (e i)).elim
    · obtain e | ⟨e, -⟩ := ht w
      · exact e ▸ finite_place_log_norm_nonneg w
      · exact e.ge
  exact (coeff_in_W_of_sum_mem (τ := fun a => ev (one_2 (j ∘ t) a)) ((h 1).trans (map_one φ)) a₀.succ).trans
    (height_jacobian_specialization.le_of_le_default k (fs.trans main) (Finset.single_le_sum (f := fun n => |C n|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hr))) (logHeight_nonneg _) (Nat.cast_le.2 hr) (Nat.cast_nonneg _)
      (Nat.cast_nonneg _) (safe_pair_index F) (log_natCast_nonneg _) (log_natCast_nonneg _))

end ideal_saturation_main_theorems.D
