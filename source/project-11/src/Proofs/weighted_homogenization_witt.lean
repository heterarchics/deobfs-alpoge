import Proofs.witt_vector_coefficient

noncomputable section
namespace multivariate_polynomial_homogeneous.heights_valuations_kahler
open Polynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions

theorem weight_map_domain_formula {σ τ M : Type} [AddCommMonoid M] (f : σ → τ) (w : τ → M) (u : σ →₀ ℕ) :
    Finsupp.weight w (u.mapDomain f) = Finsupp.weight (w ∘ f) u := by
  simp only [Finsupp.weight_apply]
  exact Finsupp.sum_mapDomain_index (fun i => zero_smul ℕ (w i)) fun i c₁ c₂ => add_smul c₁ c₂ (w i)

theorem rename_preserves_weighted_homogeneous_root_height_bound_homogenization {R : Type} [CommRing R] (a n : ℕ)
    {q : MvPolynomial (Fin 2) R}
    (hq : q.IsHomogeneous n) :
    (MvPolynomial.rename ![(0 : Fin 3), 2] q).IsWeightedHomogeneous (weight_vector_a_root_height_bound_homogenization a) n := by
  intro d hd
  obtain ⟨u, rfl, hu⟩ := MvPolynomial.coeff_rename_ne_zero _ _ _ hd
  have hw : weight_vector_a_root_height_bound_homogenization a ∘ ![(0 : Fin 3), 2] = 1 := by
    funext i
    fin_cases i <;> rfl
  rw [weight_map_domain_formula, ← hq hu, hw]

theorem specialization_weighted_homogeneous {R : Type} [CommRing R] {a N : ℕ} {G : (MvPolynomial
    (Fin 2) R)[X]}
    (hG : monic_homogeneous_coeff_structure a N G) : (eval_G_at_X1 G).IsWeightedHomogeneous (weight_vector_a_root_height_bound_homogenization a)
      (a * N) := by
  rw [eval_G_at_X1, Polynomial.eval₂_eq_sum_range, hG.natDegree_eq]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun i hi => ?_
  have hi : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have h := (rename_preserves_weighted_homogeneous_root_height_bound_homogenization a _ (hG.coeff_homogeneous i hi)).mul
    ((MvPolynomial.isWeightedHomogeneous_X R (weight_vector_a_root_height_bound_homogenization a) (1 : Fin 3)).pow i)
  convert h using 1
  change a * N = a * (N - i) + i * a
  rw [mul_comm i a, ← mul_add, Nat.sub_add_cancel hi]

theorem map_commutes_root_height_bound_homogenization {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (G :
    (MvPolynomial (Fin 2) R)[X]) :
    MvPolynomial.map f (eval_G_at_X1 G) = eval_G_at_X1 (G.map (MvPolynomial.map f)) := by
  rw [eval_G_at_X1, eval_G_at_X1, Polynomial.hom_eval₂, Polynomial.eval₂_map,
    MvPolynomial.map_X]
  congr 1
  exact RingHom.ext fun q => by simp [MvPolynomial.map_rename]

private theorem rename_specialization_identity {R : Type} [CommRing R] (G : (MvPolynomial (Fin 2) R)[X]) :
    MvPolynomial.rename fin3_to_fin5_embedding (eval_G_at_X1 G) = eval_rename_substitute_root_height_bound_homogenization G := by
  change (MvPolynomial.rename fin3_to_fin5_embedding).toRingHom (G.eval₂ _ _) = G.eval₂ _ _
  rw [Polynomial.hom_eval₂]
  congr 1
  · refine RingHom.ext fun q => ?_
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      MvPolynomial.rename_rename]
    have hx : fin3_to_fin5_embedding ∘ ![(0 : Fin 3), 2] = ![(0 : Fin 5), 2] := by
      funext i
      fin_cases i <;> rfl
    rw [hx]
  · simp [fin3_to_fin5_embedding]

section lifted_filtration_polynomial_filtration
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

private theorem witt_vector_map_C_composition_root_height_bound_homogenization :
    (WittVector.map (mv_rename_algebra_map K).toRingHom).comp
        (WittVector.map (MvPolynomial.C : K →+* mv_poly_fin3_fin2_root_height_bound_homogenization K)) =
      WittVector.map (p := p) (MvPolynomial.C : K →+* computable_with_exp_bound K constant_two_weight) :=
  RingHom.ext fun x => WittVector.ext fun n => by simp [WittVector.map_coeff, mv_rename_algebra_map]

private theorem truncate_eval_respects_truncation {R ι : Type} [CommRing R] (n : ℕ)
    (F : MvPolynomial ι (WittVector p R)) (s t : ι → WittVector p R)
    (h : ∀ j, WittVector.truncate n (s j) = WittVector.truncate n (t j)) :
    WittVector.truncate n (MvPolynomial.eval s F) =
      WittVector.truncate n (MvPolynomial.eval t F) := by
  change WittVector.truncate n (MvPolynomial.eval₂ (RingHom.id _) s F) =
    WittVector.truncate n (MvPolynomial.eval₂ (RingHom.id _) t F)
  rw [MvPolynomial.eval₂_comp_left, MvPolynomial.eval₂_comp_left]
  congr 1
  exact funext h

theorem witt_vector_map_frobenius (j : Fin 3) :
    WittVector.map (mv_rename_algebra_map K).toRingHom (witt_vector_generator_root_height_bound_homogenization p K j) = teichm_ller_lift p constant_two_weight K
      (fin3_to_fin5_embedding j) := by
  refine WittVector.ext fun n => ?_
  rw [WittVector.map_coeff]
  match n with
  | 0 =>
    simp only [witt_vector_generator_root_height_bound_homogenization, teichm_ller_lift, mv_rename_algebra_map, WittVector.coeff_mk]
    exact MvPolynomial.rename_X _ _
  | 1 =>
    simp only [witt_vector_generator_root_height_bound_homogenization, teichm_ller_lift, mv_rename_algebra_map, WittVector.coeff_mk]
    exact MvPolynomial.rename_X _ _
  | n + 2 => simp [witt_vector_generator_root_height_bound_homogenization, teichm_ller_lift]

theorem coeff_extraction_formula_root_height_bound_homogenization (G : (MvPolynomial (Fin 2) (WittVector p K))[X])
    (m0 : WittVector p K) (i : ℕ) :
    mv_rename_algebra_map K (witt_coefficient_extraction_root_height_bound_homogenization p K G i) = (witt_eval2_map p K G m0 0).coeff i := by
  have hu : WittVector.map (mv_rename_algebra_map K).toRingHom ∘ witt_vector_generator_root_height_bound_homogenization p K =
      teichm_ller_lift p constant_two_weight K ∘ fin3_to_fin5_embedding :=
    funext witt_vector_map_frobenius
  have h : mv_rename_algebra_map K (witt_coefficient_extraction_root_height_bound_homogenization p K G i) = (WittVector.map (mv_rename_algebra_map K).toRingHom
      (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (witt_vector_generator_root_height_bound_homogenization p K)
        (eval_G_at_X1 G))).coeff i := by
    rw [WittVector.map_coeff]
    rfl
  rw [h, MvPolynomial.eval₂_comp_left, witt_vector_map_C_composition_root_height_bound_homogenization, hu, witt_eval2_map,
    ← MvPolynomial.eval₂_rename, rename_specialization_identity]
  rfl

theorem zeroth_coeff_of (G : (MvPolynomial (Fin 2) (WittVector p K))[X])
    (m0 : WittVector p K) :
    (witt_eval2_map p K G m0 1).coeff 0 = MvPolynomial.C (witt_constant_coeff_ring_hom m0) -
      (MvPolynomial.X (pair_index_construction_root_height_bound_homogenization 3 0) * MvPolynomial.X (pair_index_construction_root_height_bound_homogenization 0 0) + MvPolynomial.X
        (pair_index_construction_root_height_bound_homogenization 4 0) * MvPolynomial.X (pair_index_construction_root_height_bound_homogenization 2 0)) := by
  have hc : ∀ x : WittVector p (computable_with_exp_bound K constant_two_weight), x.coeff 0 = WittVector.constantCoeff x :=
    fun _ => rfl
  have hr : pair_of_polynomials G m0 1 = MvPolynomial.C m0 - MvPolynomial.X 3 * MvPolynomial.X 0 -
      MvPolynomial.X 4 * MvPolynomial.X 2 := rfl
  rw [witt_eval2_map, hr]
  simp only [MvPolynomial.eval₂_sub, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C,
    MvPolynomial.eval₂_X]
  rw [hc]
  simp only [map_sub, map_mul]
  simp only [← hc, WittVector.map_coeff]
  rw [sub_sub]
  rfl

omit [Fact p.Prime] in
theorem ev_equals_mvPolynomial_eval (ζ : Fin 5 → WittVector p K) (P : mv_poly_fin3_fin2_root_height_bound_homogenization K) :
    ev K constant_two_weight ζ (mv_rename_algebra_map K P) = MvPolynomial.eval (witt_vector_coeff_extraction_root_height_bound_homogenization ζ) P := by
  rw [ev, mv_rename_algebra_map, MvPolynomial.aeval_rename]
  rfl

theorem eval_vanishing_preservation (G : (MvPolynomial (Fin 2) (WittVector p K))[X])
    (m0 : WittVector p K)
    (ζ : Fin 5 → WittVector p K) (hζ : MvPolynomial.eval ζ (pair_of_polynomials G m0 0) = 0) (i : ℕ)
      (hi : i < 2) :
    MvPolynomial.eval (witt_vector_coeff_extraction_root_height_bound_homogenization ζ) (witt_coefficient_extraction_root_height_bound_homogenization p K G i) = 0 := by
  have h1 : (WittVector.map (MvPolynomial.eval (witt_vector_coeff_extraction_root_height_bound_homogenization ζ))).comp
      (WittVector.map (MvPolynomial.C : K →+* mv_poly_fin3_fin2_root_height_bound_homogenization K)) = RingHom.id (WittVector p K) :=
    RingHom.ext fun x => WittVector.ext fun n => by simp [WittVector.map_coeff]
  have e1 : MvPolynomial.eval (witt_vector_coeff_extraction_root_height_bound_homogenization ζ) (witt_coefficient_extraction_root_height_bound_homogenization p K G i) = (MvPolynomial.eval
      (fun j => WittVector.map (MvPolynomial.eval (witt_vector_coeff_extraction_root_height_bound_homogenization ζ)) (witt_vector_generator_root_height_bound_homogenization p K j))
      (eval_G_at_X1 G)).coeff i := by
    rw [witt_coefficient_extraction_root_height_bound_homogenization, ← WittVector.map_coeff, MvPolynomial.eval₂_comp_left, h1]
    rfl
  have e2 : MvPolynomial.eval (ζ ∘ fin3_to_fin5_embedding) (eval_G_at_X1 G) = 0 := by
    rw [← MvPolynomial.eval_rename, rename_specialization_identity]
    exact hζ
  have eval_rename_sum_inr_eq_aeval_map := truncate_eval_respects_truncation 2 (eval_G_at_X1 G)
    (fun j => WittVector.map (MvPolynomial.eval (witt_vector_coeff_extraction_root_height_bound_homogenization ζ)) (witt_vector_generator_root_height_bound_homogenization p K j))
    (ζ ∘ fin3_to_fin5_embedding) fun j => TruncatedWittVector.ext fun k => by
      rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff]
      fin_cases k <;> simp [witt_vector_generator_root_height_bound_homogenization, witt_vector_coeff_extraction_root_height_bound_homogenization]
  rw [e1, ← WittVector.coeff_truncate _ ⟨i, hi⟩, eval_rename_sum_inr_eq_aeval_map, e2, WittVector.coeff_truncate]
  exact WittVector.zero_coeff _ _ _

end lifted_filtration_polynomial_filtration

private theorem weight_coeff_real_ratio (a p : ℕ) (hp : (p : ℝ) ≠ 0) (v : Fin 3 × Fin 2) :
    weight_vector_root_height_bound_homogenization a (fin3_to_fin5_embedding v.1) * monomial_weight p (pair_index_construction_root_height_bound_homogenization (fin3_to_fin5_embedding v.1) v.2) =
      (combined_weight a p v : ℝ) / p := by
  obtain ⟨j, l⟩ := v
  fin_cases j <;> fin_cases l <;>
    simp [weight_vector_root_height_bound_homogenization, weight_vector_a_root_height_bound_homogenization, combined_weight, fin3_to_fin5_embedding, pair_index_construction_root_height_bound_homogenization, monomial_weight] <;>
    field_simp

private theorem weight_coeff_real_inequality (a p : ℕ) (hp : (p : ℝ) ≠ 0) (ha : 1 ≤ a) (v : Fin 3 × Fin 2) :
    (1 : Fin 5 → ℝ) (fin3_to_fin5_embedding v.1) * monomial_weight p (pair_index_construction_root_height_bound_homogenization (fin3_to_fin5_embedding v.1) v.2) ≤
      (combined_weight a p v : ℝ) / p := by
  rw [← weight_coeff_real_ratio a p hp v, Pi.one_apply]
  refine mul_le_mul_of_nonneg_right ?_ (by unfold monomial_weight; positivity)
  obtain ⟨j, l⟩ := v
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  fin_cases j <;> simp [weight_vector_root_height_bound_homogenization, fin3_to_fin5_embedding, ha']

theorem weighted_homogeneous_in_witt_vectors {a p : ℕ} [Fact p.Prime] {K : Type} [Field K] (ω : Fin 5 → ℝ)
    (hω : ∀ v : Fin 3 × Fin 2,
      ω (fin3_to_fin5_embedding v.1) * entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.monomial_weight p (pair_index_construction_root_height_bound_homogenization
        (fin3_to_fin5_embedding v.1) v.2) ≤ (combined_weight a p v : ℝ) / p)
    {e : ℕ} {P : mv_poly_fin3_fin2_root_height_bound_homogenization K} (hP : P.IsWeightedHomogeneous (combined_weight a p) e) :
    mv_rename_algebra_map K P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p constant_two_weight K ω ((e : ℝ) / p) := by
  rw [weight_le_submodule_graded_ideal_witt_constructions_2, MvPolynomial.mem_restrictSupport_iff]
  intro m hm
  obtain ⟨u, rfl, hu⟩ :=
    MvPolynomial.coeff_rename_ne_zero _ _ _ (MvPolynomial.mem_support_iff.mp hm)
  rw [Set.mem_ofPred_eq, field_extension_degree, weight_map_domain_formula, ← hP hu]
  simp only [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, smul_eq_mul, Nat.cast_mul,
    nsmul_eq_mul, Finset.sum_div, Function.comp_apply]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (hω v) (Nat.cast_nonneg _)

theorem weighted_homogeneous_in_two_witt_subspaces {a p : ℕ} [Fact p.Prime] {K : Type} [Field K] (ha : 1 ≤ a)
    {e : ℕ} {P : mv_poly_fin3_fin2_root_height_bound_homogenization K} (hP : P.IsWeightedHomogeneous (combined_weight a p) e) :
    mv_rename_algebra_map K P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p constant_two_weight K (weight_vector_root_height_bound_homogenization a) ((e : ℝ) / p) ∧
      mv_rename_algebra_map K P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p constant_two_weight K 1 ((e : ℝ) / p) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  exact ⟨weighted_homogeneous_in_witt_vectors _ (fun v => (weight_coeff_real_ratio a p hp v).le) hP,
    weighted_homogeneous_in_witt_vectors _ (weight_coeff_real_inequality a p hp ha) hP⟩

theorem frobenius_on_variable_zero {p : ℕ} [Fact p.Prime] {K : Type} [Field K] :
    map_stab p constant_two_weight K (MvPolynomial.X 0) = mv_rename_algebra_map K (MvPolynomial.X (0, 0)) ^ p := by
  rw [map_stab, MvPolynomial.aeval_X, mv_rename_algebra_map, MvPolynomial.rename_X]
  simp [teichm_ller_lift]
  rfl

end multivariate_polynomial_homogeneous.heights_valuations_kahler

