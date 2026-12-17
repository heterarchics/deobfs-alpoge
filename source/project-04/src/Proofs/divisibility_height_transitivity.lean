import Proofs.valuation_transcendence_2
import Proofs.valuation_scalar_approximation

set_option autoImplicit false
noncomputable section
namespace transcendence_main_conjectures.valuation_scalar_approximation
open MvPolynomial E291425
open Filter hiding map
section
variable {k K ι τ τ' τ'' : Type} [Field k] [Field K] [Algebra k K] [Fintype ι] {y : ι → K}
theorem le_transitivity {g g' : ℕ} {F : MvPolynomial τ K} {G : MvPolynomial τ' K} {H : MvPolynomial τ'' K} (h : transcendence_main_conjectures.Le k y g F G) (h' : transcendence_main_conjectures.Le k y g' G H) : transcendence_main_conjectures.Le k y (g + g') F H := by
  obtain ⟨φ, phi_is_nonzero, h⟩ := h
  obtain ⟨ψ, combined_map_first_component, h'⟩ := h'
  refine ⟨ψ * φ, mul_ne_zero combined_map_first_component phi_is_nonzero, fun O o => ?_⟩
  rw [map_mul, mul_assoc, add_comm g, pow_add, ← mul_assoc (val_polynomial_sup O H)]
  exact (mul_le_mul_right (h O o) _).trans ((mul_assoc _ _ _).symm.trans_le (mul_le_mul_left (h' O o) _))
theorem le_of_dvd_2 (reduction_map_adjoin_preserved : transcendence_main_conjectures.height_multiplicative_transcendence_main_conjectures) {F G : MvPolynomial τ K} (h : F ∣ G) (quaternion_complex_linear_matrix : G ≠ 0) (g : ℕ) : transcendence_main_conjectures.Le k y g F G := by
  obtain ⟨R, rfl⟩ := h
  obtain ⟨a, ha⟩ := support_nonempty.2 (right_ne_zero_of_mul quaternion_complex_linear_matrix)
  refine ⟨R.coeff a, mem_support_iff.1 ha, fun O _ => ?_⟩
  rw [reduction_map_adjoin_preserved, mul_comm]
  exact (mul_le_mul_right (Finset.le_sup (f := fun α => O.valuation (R.coeff α)) ha) _).trans (le_mul_of_one_le_right' (one_le_pow_of_one_le' (le_max_left _ _) g))
end

theorem main_result_78 (linear_independent_valuation_bound_implies_differentiable_division : valuation_height_framework.valuation_dimension_property) (sym : transcendence_main_conjectures.factorization_decomposition) (sum_product_algebra_identity : transcendence_main_conjectures.eventual_degree_stabilization) (eval_zero_iff_dvd_coefficients_valuation_integral_closure_2 : transcendence_main_conjectures.norm_coefficient_and_degree_property) (auxiliary_degree_additivity_from_height_bound : transcendence_main_conjectures.degree_additivity_and_le_symmetry) (reduction_map_adjoin_preserved : transcendence_main_conjectures.height_multiplicative_transcendence_main_conjectures) : transcendence_main_conjectures.linear_combination_height_bound_transcendence_main_conjectures := by
  classical
  rintro k K _ _ _ _ fg ι _ _ ac ne τ y hy ν _ μ W δ x x' hX ⟨E, _, _, _, α, v, v', fatou_component, hv', hw⟩
  have sum_product_algebra_identity := sum_product_algebra_identity k K fg ι ac ne τ y hy
  have d0 (F : MvPolynomial τ K) (n : ℕ) (h : exists_nonzero_poly_vanishing_at_point k y n F) : F ≠ 0 := (eval_zero_iff_dvd_coefficients_valuation_integral_closure_2 k K fg ι ac ne τ y hy F).2.2 ⟨n, h⟩
  obtain ⟨d1, d2⟩ := auxiliary_degree_additivity_from_height_bound k K fg ι ac ne τ y hy
  obtain ⟨r1, r2, -⟩ := linear_independent_valuation_bound_implies_differentiable_division k E
  obtain ⟨κ, a, inj, sp, li⟩ := exists_linearIndependent' k μ
  have : Finite κ := .of_injective a inj
  have := Fintype.ofFinite κ
  choose c hc using fun j => (Submodule.mem_span_range_iff_exists_fun k).1 (sp.ge (Submodule.subset_span ⟨j, rfl⟩))
  clear sp
  generalize μ ∘ a = β at li hc
  let F : (κ → k) → MvPolynomial τ K := fun t => ∑ l, t l • β l
  let p : (ν → k) → κ → k := fun t l => ∑ j, c j l * t j
  let α' : κ → E := fun l => ∑ j, c j l • α j
  have F_j_maps_into_G (t) : F (p t) = ∑ j, t j • μ j := by
    simp only [F, p, ← hc, Finset.sum_smul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [mul_comm]
  let full_diophantine_data (w : surjective_valuation_structure k E) (T : κ → k) : Prop := iterated_sumset_valuation_filtration w α' T ∧ exists_nonzero_poly_vanishing_at_point k y δ (F T)
  have kernel_induced_distance (w) (t) (h : iterated_sumset_valuation_filtration w α t) : full_diophantine_data w (p t) := ⟨fun l => by
    convert surjective_valuation_structure.valuation_bound_by_exp.growth_bound_finset_sum (s := Finset.univ) fun j _ => (h j).smul (c j l) using 1
    simp only [α', p, mul_sub, Finset.sum_sub_distrib, Algebra.smul_def, map_sum, map_mul], F_j_maps_into_G t ▸ hX t (hw w t h)⟩
  have bad_place_set : {w | ¬ ∃ T, full_diophantine_data w T}.Finite := (non_algebraic_valuations_finite α).subset fun w h ⟨t, ht⟩ => h ⟨_, kernel_induced_distance w t ht⟩
  have ackermann_13 (t) (h : t ≠ 0) : F t ≠ 0 := fun e => h (funext (Fintype.linearIndependent_iff.1 li t e))
  have valuation_subring_integral {w T} (h : full_diophantine_data w T) : T ≠ 0 := fun e => d0 _ _ h.2 (by simp [F, e])
  have Fs (c : k) (t) : F (c • t) = C (algebraMap k K c) * F t := by
    refine Eq.trans ?_ (Algebra.smul_def c (F t))
    simp only [F, Finset.smul_sum, smul_smul, Pi.smul_apply, smul_eq_mul]
  have key {w T t} (h : full_diophantine_data w T) (h' : t ≠ 0 ∧ ∃ e : E, iterated_sumset_valuation_filtration w (e • α') t) : exists_nonzero_poly_vanishing_at_point k y δ (F t) ∧ F T ∣ F t ∧ F t ∣ F T := by
    obtain ⟨t0, e, he⟩ := h'
    obtain ⟨c, c0, rfl⟩ := valuation_vector_proportional h.1 he (valuation_subring_integral h) t0
    refine ⟨?_, Fs c T ▸ dvd_mul_left _ _, Dvd.intro_left _ ((Fs c⁻¹ _).symm.trans (by rw [inv_smul_smul₀ c0]))⟩
    have := (d2 _ _ δ (d1 _ ((map_ne_zero (algebraMap k K)).2 c0))).1 _ h.2
    rwa [zero_add, ← Fs] at this
  have dp {I : Type} (s : Finset I) (G : I → MvPolynomial τ K) (h : ∀ i ∈ s, exists_nonzero_poly_vanishing_at_point k y δ (G i)) : exists_nonzero_poly_vanishing_at_point k y (s.card * δ) (∏ i ∈ s, G i) := by
    induction s using Finset.cons_induction with
    | empty => simpa using d1 1 one_ne_zero
    | cons i s n ih =>
      rw [Finset.prod_cons, Finset.card_cons, add_mul, one_mul, add_comm]
      exact (d2 _ _ _ (h i (Finset.mem_cons_self _ _))).1 _ (ih fun j m => h j (Finset.mem_cons_of_mem m))
  have derivation_integer_multiple {G : MvPolynomial τ K} (h : exists_nonzero_poly_vanishing_at_point k y δ G) (n : ℕ) : exists_nonzero_poly_vanishing_at_point k y (n * δ) (G ^ n) := by simpa using dp (Finset.range n) (fun _ => G) fun _ _ => h
  have α0 : α' ≠ 0 := fun e => valuation_subring_integral (kernel_induced_distance v x fatou_component) (funext fun l => valuation_scalar_uniqueness ((kernel_induced_distance v x fatou_component).1 l) (by simp [e]))
  generalize valuation_height_framework.defect_of_curve k E = g at r1 r2
  have sup_icIci_family {P S} (hP : full_diophantine_data P S) {Z : Finset (surjective_valuation_structure k E)} (ne : Z.Nonempty) (n : P ∉ Z) {T : surjective_valuation_structure k E → κ → k} (hT : ∀ w ∈ Z, full_diophantine_data w (T w)) :
      transcendence_main_conjectures.Le k y 0 (∏ w ∈ Z, F (T w)) (F S ^ (g + Z.card)) := by
    obtain ⟨χ, c1, c2, matrix_divisibility_implies_subspace_preservation, four_element_fin_vector⟩ := alg_hom_eval (fun D D' => (r1 D).2.2 D') P Z ne n
    obtain ⟨R, hR⟩ := sym k E χ c1 κ α' α0
    choose u t e1 e2 eval_rename_sum_inr_eq_aeval_map using hR
    have bounded_rational_projection_with_lifting_main_implication_chains (c : k) : bound_scaling (algebraMap k K c) (aeval (fun o : Option κ => o.elim (X none) fun l => rename some (β l)) R) = ∏ i, F (t c i) := by
      refine (mv_polynomial_aeval_composition β c R).trans ((congrArg (aeval β) (e1 c)).trans ?_)
      simp only [F, map_prod, map_sum, map_mul, aeval_C, aeval_X, Algebra.smul_def]
    have main_implication_chain_main_implication_chains_2 (c) : ∏ i, F (t c i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => ackermann_13 _ (eval_rename_sum_inr_eq_aeval_map c i).1
    obtain ⟨m, B, box_power, box_scalar_multiple, card_le_two_pow_threshold⟩ := sum_product_algebra_identity _ fun c => bounded_rational_projection_with_lifting_main_implication_chains c ▸ main_implication_chain_main_implication_chains_2 c
    simp only [bounded_rational_projection_with_lifting_main_implication_chains] at box_scalar_multiple card_le_two_pow_threshold
    have fb (c) (i) : (u c i).valuation_bound_by_exp (χ - algebraMap k E c) 1 := (e2 c).le ⟨i, rfl⟩
    have complex_expression_le_bound : ∀ᶠ c in cofinite, ∀ i, ∃ T, full_diophantine_data (u c i) T := by
      refine (bad_place_set.biUnion (t := fun w => {c | w.valuation_bound_by_exp (χ - algebraMap k E c) 1}) fun w _ => Set.Subsingleton.finite fun c h c' h' => valuation_scalar_uniqueness h h').subset fun c h => ?_
      obtain ⟨i, hi⟩ := not_forall.1 h
      exact Set.mem_biUnion hi (fb c i)
    obtain ⟨c, bound_le_two_pow_threshold, poly_struct_invariance⟩ := (card_le_two_pow_threshold.and complex_expression_le_bound).exists
    have p_adic_quotient_comp := ((d2 _ _ _ bound_le_two_pow_threshold).2 _ _ (dp Finset.univ _ fun i _ => (poly_struct_invariance i).elim fun _ h => (key h (eval_rename_sum_inr_eq_aeval_map c i)).1) (le_of_dvd_2 reduction_map_adjoin_preserved dvd_rfl (main_implication_chain_main_implication_chains_2 c) 0)).1
    have drop_first_var_aeval (i) := key (matrix_divisibility_implies_subspace_preservation _ (fb 0 i) ▸ hP : full_diophantine_data (u 0 i) S) (eval_rename_sum_inr_eq_aeval_map 0 i)
    have h_bound_le_threshold := ((d2 _ _ _ (dp Finset.univ _ fun i _ => (drop_first_var_aeval i).1)).2 _ _ box_power (box_scalar_multiple 0)).2
    rw [Nat.sub_eq_zero_of_le p_adic_quotient_comp] at h_bound_le_threshold
    choose j hj using fun w : Z => (e2 1).ge (four_element_fin_vector w w.2)
    have left_cancel_J_mul_Jprime : Function.Injective j := fun w w' e => Subtype.ext ((hj w).symm.trans ((congrArg _ e).trans (hj w')))
    have v1 : ∏ w ∈ Z, F (T w) ∣ ∏ i, F (t 1 i) := by
      rw [← Finset.prod_coe_sort]
      refine (Finset.prod_dvd_prod_of_dvd _ (fun w => F (t 1 (j w))) fun w _ => (key ((hj w).symm ▸ hT w w.2 : full_diophantine_data (u 1 (j w)) (T w)) (eval_rename_sum_inr_eq_aeval_map 1 _)).2.1).trans ?_
      rw [← Finset.prod_image (f := fun i => F (t 1 i)) left_cancel_J_mul_Jprime.injOn]
      exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.subset_univ _)
    have v0 : ∏ i, F (t 0 i) ∣ F S ^ (g + Z.card) := (Finset.prod_dvd_prod_of_dvd _ (fun _ => F S) fun i _ => (drop_first_var_aeval i).2.2).trans (by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]; exact pow_dvd_pow _ c2)
    exact le_transitivity (g := 0) (g' := 0) (le_transitivity (g := 0) (g' := 0) (le_transitivity (g := 0) (g' := 0) (le_of_dvd_2 reduction_map_adjoin_preserved v1 (main_implication_chain_main_implication_chains_2 1) 0) (box_scalar_multiple 1)) h_bound_le_threshold) (le_of_dvd_2 reduction_map_adjoin_preserved v0 (pow_ne_zero _ (d0 _ _ hP.2)) 0)
  refine ⟨0 + g * δ + (0 + g * δ), fun J => ?_⟩
  rcases J.eq_zero_or_pos with rfl | eisenstein_lambert_series
  · exact le_of_dvd_2 reduction_map_adjoin_preserved (by simp) (by simp) _
  have := (r2 v).elim fun ζ h => negative_valuation_implies_infinite h.1.1
  obtain ⟨Z, derivation_pair_in_closure, rfl⟩ := ((bad_place_set.insert v).insert v').infinite_compl.exists_subset_card_eq J
  have total_scale (w) (h : w ∈ Z) : w ≠ v' ∧ w ≠ v ∧ ∃ T, full_diophantine_data w T := by simpa only [Set.mem_compl_iff, Set.mem_insert_iff, not_or, Set.mem_setOf_eq, not_not] using derivation_pair_in_closure h
  choose! T hT using fun w h => (total_scale w h).2.2
  have ne := Finset.card_pos.1 eisenstein_lambert_series
  have s : (g + Z.card) * δ - Z.card * δ = g * δ := by rw [add_mul, Nat.add_sub_cancel]
  have g1 := kernel_induced_distance v x fatou_component
  have g2 := kernel_induced_distance v' x' hv'
  have l {P S} (h : full_diophantine_data P S) : transcendence_main_conjectures.Le k y 0 (F S ^ Z.card) (F S ^ (g + Z.card)) := le_of_dvd_2 reduction_map_adjoin_preserved (pow_dvd_pow _ (Nat.le_add_left _ _)) (pow_ne_zero _ (d0 _ _ h.2)) 0
  rw [← F_j_maps_into_G, ← F_j_maps_into_G]
  exact le_transitivity (le_transitivity (l g2) (s ▸ ((d2 _ _ _ (dp Z _ fun w h => (hT w h).2)).2 _ _ (derivation_integer_multiple g2.2 _) (sup_icIci_family g2 ne (fun h => (total_scale _ h).1 rfl) hT)).2))
    (le_transitivity (sup_icIci_family g1 ne (fun h => (total_scale _ h).2.1 rfl) hT) (s ▸ ((d2 _ _ _ (derivation_integer_multiple g1.2 _)).2 _ _ (derivation_integer_multiple g1.2 _) (l g1)).2))

end transcendence_main_conjectures.valuation_scalar_approximation
