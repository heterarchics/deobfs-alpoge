import Proofs.witt_poly_evaluation_2

noncomputable section
namespace bounded_height_framework.D
open Polynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions

theorem weight_map_domain_formula {σ τ M : Type} [AddCommMonoid M] (f : σ → τ) (w : τ → M) (u : σ →₀ ℕ) :
    Finsupp.weight w (u.mapDomain f) = Finsupp.weight (w ∘ f) u := by
  simp only [Finsupp.weight_apply]
  exact Finsupp.sum_mapDomain_index (fun i => zero_smul ℕ (w i)) (fun i c₁ c₂ => add_smul c₁ c₂ (w i))

theorem rename_preserves_weighted_homogeneity_root_height_bounds_3_4 {R : Type} [CommRing R] (a n : ℕ) {q : MvPolynomial (Fin 2) R}
    (hq : q.IsHomogeneous n) :
    (MvPolynomial.rename ![(0 : Fin 3), 2] q).IsWeightedHomogeneous (weight_vector_root_height_bounds_3_3 a) n := by
  intro d hd
  obtain ⟨u, rfl, hu⟩ := MvPolynomial.coeff_rename_ne_zero _ _ _ hd
  have hw : weight_vector_root_height_bounds_3_3 a ∘ ![(0 : Fin 3), 2] = 1 := by
    funext i
    fin_cases i <;> rfl
  rw [weight_map_domain_formula, ← hq hu, hw]

theorem witt_polynomial_weighted_homogeneous_root_height_bounds_3 {R : Type} [CommRing R] {a N : ℕ} {G : (MvPolynomial (Fin 2) R)[X]}
    (hG : monic_homogeneous_degree_structure a N G) : (eval_substitute_x1 G).IsWeightedHomogeneous (weight_vector_root_height_bounds_3_3 a) (a * N) := by
  rw [eval_substitute_x1, Polynomial.eval₂_eq_sum_range, hG.deg]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun i hi => ?_
  have hi : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have h := (rename_preserves_weighted_homogeneity_root_height_bounds_3_4 a _ (hG.hom i hi)).mul
    ((MvPolynomial.isWeightedHomogeneous_X R (weight_vector_root_height_bounds_3_3 a) (1 : Fin 3)).pow i)
  have e : a * (N - i) + i • weight_vector_root_height_bounds_3_3 a 1 = a * N := by
    change a * (N - i) + i • a = a * N
    rw [smul_eq_mul, mul_comm i a, ← mul_add, Nat.sub_add_cancel hi]
  rw [e] at h
  exact h

theorem map_commutes_with_eval_x0 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (G : (MvPolynomial (Fin 2) R)[X]) :
    MvPolynomial.map f (eval_substitute_x1 G) = eval_substitute_x1 (G.map (MvPolynomial.map f)) := by
  simp only [eval_substitute_x1]
  rw [Polynomial.hom_eval₂, Polynomial.eval₂_map, MvPolynomial.map_X]
  congr 1
  refine RingHom.ext fun q => ?_
  simp [MvPolynomial.map_rename]

theorem witt_polynomial_rename_identity {R : Type} [CommRing R] (G : (MvPolynomial (Fin 2) R)[X]) :
    MvPolynomial.rename fin_three_to_fin_five_embedding (eval_substitute_x1 G) = extend_index_to_fin7 G := by
  simp only [eval_substitute_x1, extend_index_to_fin7]
  change (MvPolynomial.rename fin_three_to_fin_five_embedding).toRingHom (G.eval₂ _ _) = _
  rw [Polynomial.hom_eval₂]
  congr 1
  · refine RingHom.ext fun q => ?_
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.rename_rename]
    have hx : fin_three_to_fin_five_embedding ∘ ![(0 : Fin 3), 2] = ![(0 : Fin 5), 2] := by
      funext i
      fin_cases i <;> rfl
    rw [hx]
  · simp [fin_three_to_fin_five_embedding]

section lifted_filtration_result
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem witt_vector_map_frobenius_identity (j : Fin 3) :
    WittVector.map (rename_to_witt_poly K).toRingHom (witt_vector_generator_root_height_bounds_3_2 p K j) = teichm_ller_lift p uniform_degree_two K (fin_three_to_fin_five_embedding j) := by
  refine WittVector.ext fun n => ?_
  rw [WittVector.map_coeff]
  match n with
  | 0 => simp [witt_vector_generator_root_height_bounds_3_2, teichm_ller_lift, rename_to_witt_poly, index_pair_to_var]; exact MvPolynomial.rename_X _ _
  | 1 => simp [witt_vector_generator_root_height_bounds_3_2, teichm_ller_lift, rename_to_witt_poly, index_pair_to_var]; exact MvPolynomial.rename_X _ _
  | n + 2 => simp [witt_vector_generator_root_height_bounds_3_2, teichm_ller_lift]

theorem witt_vector_map_composition_of_constants :
    (WittVector.map (rename_to_witt_poly K).toRingHom).comp (WittVector.map (MvPolynomial.C : K →+* complex_p_adic_instances K)) =
      WittVector.map (p := p) (MvPolynomial.C : K →+* computable_with_exp_bound K uniform_degree_two) := by
  refine RingHom.ext fun x => WittVector.ext fun n => ?_
  simp [WittVector.map_coeff, rename_to_witt_poly]

theorem coeff_of_witt_polynomial_eq_derivative (G : (MvPolynomial (Fin 2) (WittVector p K))[X]) (m0 : WittVector p K) (i : ℕ) :
    rename_to_witt_poly K (coeff_of_eval2_result p K G i) = (eval2_witt_map_root_height_bounds_3 p K G m0 0).coeff i := by
  have h : rename_to_witt_poly K (coeff_of_eval2_result p K G i) = (WittVector.map (rename_to_witt_poly K).toRingHom
      (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (witt_vector_generator_root_height_bounds_3_2 p K) (eval_substitute_x1 G))).coeff i := by
    rw [WittVector.map_coeff]
    rfl
  have hu : WittVector.map (rename_to_witt_poly K).toRingHom ∘ witt_vector_generator_root_height_bounds_3_2 p K = teichm_ller_lift p uniform_degree_two K ∘ fin_three_to_fin_five_embedding :=
    funext fun j => witt_vector_map_frobenius_identity j
  rw [h, MvPolynomial.eval₂_comp_left, witt_vector_map_composition_of_constants, hu, eval2_witt_map_root_height_bounds_3, ← MvPolynomial.eval₂_rename,
    witt_polynomial_rename_identity]
  rfl

theorem constant_coeff_of_second_witt_poly (G : (MvPolynomial (Fin 2) (WittVector p K))[X]) (m0 : WittVector p K) :
    (eval2_witt_map_root_height_bounds_3 p K G m0 1).coeff 0 = MvPolynomial.C (witt_vector_constant_coeff m0) -
      (MvPolynomial.X (index_pair_to_var 3 0) * MvPolynomial.X (index_pair_to_var 0 0) + MvPolynomial.X (index_pair_to_var 4 0) * MvPolynomial.X (index_pair_to_var 2 0)) := by
  have hc : ∀ x : WittVector p (computable_with_exp_bound K uniform_degree_two), x.coeff 0 = WittVector.constantCoeff x := fun _ => rfl
  have hr : valuation_subring_ring_hom_quadratic_adjoin_valuation G m0 1 = MvPolynomial.C m0 - MvPolynomial.X 3 * MvPolynomial.X 0 -
      MvPolynomial.X 4 * MvPolynomial.X 2 := rfl
  rw [eval2_witt_map_root_height_bounds_3, hr]
  simp only [MvPolynomial.eval₂_sub, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, MvPolynomial.eval₂_X]
  rw [hc]
  simp only [map_sub, map_mul]
  simp only [← hc, WittVector.map_coeff]
  rw [sub_sub]
  rfl

omit [Fact p.Prime] in
theorem eval_witt_construction_via_mvpoly_eval (ζ : Fin 5 → WittVector p K) (P : complex_p_adic_instances K) :
    ev K uniform_degree_two ζ (rename_to_witt_poly K P) = MvPolynomial.eval (witt_coeff_extraction_root_height_bounds_3 ζ) P := by
  rw [ev, rename_to_witt_poly, MvPolynomial.aeval_rename]
  rfl

theorem truncate_eval_depends_only_on_truncated_inputs {R ι : Type} [CommRing R] (n : ℕ) (F : MvPolynomial ι (WittVector p R))
    (s t : ι → WittVector p R) (h : ∀ j, WittVector.truncate n (s j) = WittVector.truncate n (t j)) :
    WittVector.truncate n (MvPolynomial.eval s F) = WittVector.truncate n (MvPolynomial.eval t F) := by
  change WittVector.truncate n (MvPolynomial.eval₂ (RingHom.id _) s F) =
    WittVector.truncate n (MvPolynomial.eval₂ (RingHom.id _) t F)
  rw [MvPolynomial.eval₂_comp_left, MvPolynomial.eval₂_comp_left]
  congr 1
  funext j
  exact h j

theorem eval_of_derivative_polynomials_vanish (G : (MvPolynomial (Fin 2) (WittVector p K))[X]) (m0 : WittVector p K)
    (ζ : Fin 5 → WittVector p K) (hζ : MvPolynomial.eval ζ (valuation_subring_ring_hom_quadratic_adjoin_valuation G m0 0) = 0) (i : ℕ) (hi : i < 2) :
    MvPolynomial.eval (witt_coeff_extraction_root_height_bounds_3 ζ) (coeff_of_eval2_result p K G i) = 0 := by
  have h1 : (WittVector.map (MvPolynomial.eval (witt_coeff_extraction_root_height_bounds_3 ζ))).comp (WittVector.map (MvPolynomial.C : K →+* complex_p_adic_instances K)) =
      RingHom.id (WittVector p K) := by
    refine RingHom.ext fun x => WittVector.ext fun n => ?_
    simp [WittVector.map_coeff]
  have e1 : MvPolynomial.eval (witt_coeff_extraction_root_height_bounds_3 ζ) (coeff_of_eval2_result p K G i) = (MvPolynomial.eval
      (fun j => WittVector.map (MvPolynomial.eval (witt_coeff_extraction_root_height_bounds_3 ζ)) (witt_vector_generator_root_height_bounds_3_2 p K j)) (eval_substitute_x1 G)).coeff i := by
    rw [coeff_of_eval2_result, ← WittVector.map_coeff, MvPolynomial.eval₂_comp_left, h1]
    rfl
  have e2 : MvPolynomial.eval (ζ ∘ fin_three_to_fin_five_embedding) (eval_substitute_x1 G) = 0 := by
    rw [← MvPolynomial.eval_rename, witt_polynomial_rename_identity]
    exact hζ
  have eval_one_neg_three_sum_twelve := truncate_eval_depends_only_on_truncated_inputs 2 (eval_substitute_x1 G)
    (fun j => WittVector.map (MvPolynomial.eval (witt_coeff_extraction_root_height_bounds_3 ζ)) (witt_vector_generator_root_height_bounds_3_2 p K j)) (ζ ∘ fin_three_to_fin_five_embedding) fun j => by
      refine TruncatedWittVector.ext fun k => ?_
      rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff]
      fin_cases k <;> simp [witt_vector_generator_root_height_bounds_3_2, witt_coeff_extraction_root_height_bounds_3]
  rw [e1, ← WittVector.coeff_truncate _ ⟨i, hi⟩, eval_one_neg_three_sum_twelve, e2, WittVector.coeff_truncate]
  exact WittVector.zero_coeff _ _ _
end lifted_filtration_result

theorem weight_times_frobenius_eq_scaled_value (a p : ℕ) (hp : (p : ℝ) ≠ 0) (v : Fin 3 × Fin 2) :
    wt a (fin_three_to_fin_five_embedding v.1) * entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.monomial_weight p (index_pair_to_var (fin_three_to_fin_five_embedding v.1) v.2) = (extended_weight_root_height_bounds_3 a p v : ℝ) / p := by
  obtain ⟨j, l⟩ := v
  fin_cases j <;> fin_cases l <;> simp [wt, weight_vector_root_height_bounds_3_3, extended_weight_root_height_bounds_3, fin_three_to_fin_five_embedding, index_pair_to_var, entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.monomial_weight] <;>
    field_simp

theorem weight_times_frobenius_leq_scaled_value (a p : ℕ) (hp : (p : ℝ) ≠ 0) (ha : 1 ≤ a) (v : Fin 3 × Fin 2) :
    (1 : Fin 5 → ℝ) (fin_three_to_fin_five_embedding v.1) * entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.monomial_weight p (index_pair_to_var (fin_three_to_fin_five_embedding v.1) v.2) ≤
      (extended_weight_root_height_bounds_3 a p v : ℝ) / p := by
  rw [← weight_times_frobenius_eq_scaled_value a p hp v, Pi.one_apply]
  refine mul_le_mul_of_nonneg_right ?_ (by unfold entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.monomial_weight; positivity)
  obtain ⟨j, l⟩ := v
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  fin_cases j <;> simp [wt, fin_three_to_fin_five_embedding, ha']

theorem weighted_homogeneous_in_witt_filter {a p : ℕ} [Fact p.Prime] {K : Type} [Field K] (ω : Fin 5 → ℝ)
    (hω : ∀ v : Fin 3 × Fin 2,
      ω (fin_three_to_fin_five_embedding v.1) * entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.monomial_weight p (index_pair_to_var (fin_three_to_fin_five_embedding v.1) v.2) ≤ (extended_weight_root_height_bounds_3 a p v : ℝ) / p)
    {e : ℕ} {P : complex_p_adic_instances K} (hP : P.IsWeightedHomogeneous (extended_weight_root_height_bounds_3 a p) e) :
    rename_to_witt_poly K P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p uniform_degree_two K ω ((e : ℝ) / p) := by
  rw [weight_le_submodule_graded_ideal_witt_constructions_2, MvPolynomial.mem_restrictSupport_iff]
  intro m hm
  have hm' : (MvPolynomial.rename (fun v : Fin 3 × Fin 2 => index_pair_to_var (fin_three_to_fin_five_embedding v.1) v.2) P).coeff m ≠ 0 :=
    MvPolynomial.mem_support_iff.mp hm
  obtain ⟨u, rfl, hu⟩ := MvPolynomial.coeff_rename_ne_zero _ _ _ hm'
  rw [Set.mem_ofPred_eq, entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.degree_2, weight_map_domain_formula, ← hP hu]
  simp only [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, smul_eq_mul, Nat.cast_mul, nsmul_eq_mul,
    Finset.sum_div, Function.comp_apply]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (hω v) (Nat.cast_nonneg _)

theorem frobenius_of_variable_zero_eq_pth_power {p : ℕ} [Fact p.Prime] {K : Type} [Field K] :
    map_stab p uniform_degree_two K (MvPolynomial.X 0) = rename_to_witt_poly K (MvPolynomial.X (0, 0)) ^ p := by
  rw [map_stab, MvPolynomial.aeval_X, rename_to_witt_poly, MvPolynomial.rename_X]
  simp [teichm_ller_lift]
  rfl

theorem main_structural_result_root_height_bounds_3 : witt_polynomial_properties := by
  intro p _ K _ a N G m0 ζ hG
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  exact ⟨witt_polynomial_weighted_homogeneous_root_height_bounds_3 hG, map_commutes_with_eval_x0 witt_vector_constant_coeff G, fun i _ => coeff_of_witt_polynomial_eq_derivative G m0 i,
    constant_coeff_of_second_witt_poly G m0, eval_witt_construction_via_mvpoly_eval ζ, fun h i hi => eval_of_derivative_polynomials_vanish G m0 ζ h i hi,
    fun ha _ _ hP => ⟨weighted_homogeneous_in_witt_filter _ (fun v => (weight_times_frobenius_eq_scaled_value a p hp v).le) hP,
      weighted_homogeneous_in_witt_filter _ (weight_times_frobenius_leq_scaled_value a p hp ha) hP⟩, frobenius_of_variable_zero_eq_pth_power⟩

end bounded_height_framework.D
