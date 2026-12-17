import Proofs.bad_set_cardinality_bound
import Proofs.multivariate_poly_eval_height

section

noncomputable section
namespace multivariate_polynomial_homogeneous.witt_vector_height_assembly.matrix_word_data
open bounded_height_framework MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding witt_vector_height_assembly.step_finite_decomposition witt_vector_height_assembly.hensel_lift_transcendence
open Fintype (card)
open jacobian_degree_bound (eval_split_vars_eq_aeval aeval_pderiv_subst_eq_aeval_pderiv_inr degree_bound_monotone_jacobian_degree_bound of_zero_x
  degree_pderiv height_rename_preserves)

namespace height_and_degree_bounds

theorem degree_one_is_any (hB : polynomial_l1_norm_height) {τ : Type} (g : ℕ) : main_estimates_and_descent g (1 : MvPolynomial τ ℤ) := by
  simpa using (hB τ τ g g 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)

theorem of_X_variable (hB : polynomial_l1_norm_height) {τ : Type} (i : τ) : main_estimates_and_descent 1 (X i : MvPolynomial τ ℤ) :=
  (hB τ Empty 1 1 0 0).2.2.1 i

theorem gheight_matrix_det (hB : polynomial_l1_norm_height) {τ ι : Type} [Fintype ι] [DecidableEq ι] {g : ℕ}
    (M : Matrix ι ι (MvPolynomial τ ℤ)) (h : ∀ i j, main_estimates_and_descent g (M i j)) :
        main_estimates_and_descent (card ι * (g + card ι)) M.det :=
  (hB τ ι g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 M h

theorem upper_bound_pair_inequality (N g W D l' : ℕ) :
    aux_bound_ng N g + g + 1 ≤ height_bound_expression_height_bound_main_4 N g W D l' ∧ ∀ n ≤ N, n * (2 * g + n) ≤
        height_bound_expression_height_bound_main_4 N g W D l' := by
  have h1 : aux_bound_ng N g + g + 1 ≤ height_bound_expression_height_bound_main_4 N g W D l' := by
    unfold height_bound_expression_height_bound_main_4
    have := Nat.le_mul_of_pos_left (aux_bound_ng N g + g + 2)
      (by positivity : 0 < 100 * (aux_bound_nwdl N W D l' + aux_bound_ng N g + 3) * (N + 1) ^ 2)
    omega
  refine ⟨h1, fun n hn => ?_⟩
  have h2 : n * (2 * g + n) ≤ aux_bound_ng N g := by
    unfold aux_bound_ng
    exact Nat.mul_le_mul (by omega) (by omega)
  omega

theorem aeval_preserves_approximation (hB : polynomial_l1_norm_height) {τ : Type} {g : ℕ} (w : τ → ℚ) {P : MvPolynomial τ ℤ}
    (hP : main_estimates_and_descent g P) : bounded_rational_expression g w (aeval w P) :=
  ⟨P, 1, hP, degree_one_is_any hB g, by simp, by simp⟩

theorem height_precomposition (hB : polynomial_l1_norm_height) {τ τ' : Type} {g : ℕ} (w : τ' → ℚ) (f : τ → τ') {y : ℚ}
    (hy : bounded_rational_expression g (w ∘ f) y) : bounded_rational_expression g w y := by
  obtain ⟨a, b, ha, hb, h0, hab⟩ := hy
  exact ⟨rename f a, rename f b, height_rename_preserves hB ha f,
      height_rename_preserves hB hb f, by rwa [aeval_rename],
    by rw [aeval_rename, aeval_rename, hab]⟩

theorem height_divide_by_nonzero (hB : polynomial_l1_norm_height) {τ : Type} {g : ℕ} {w : τ → ℚ} {y : ℚ}
    (hy : bounded_rational_expression g w y) (i : τ)
    (hi : w i ≠ 0) : bounded_rational_expression (g + 1) w (y / w i) := by
  obtain ⟨a, b, ha, hb, h0, hab⟩ := hy
  refine ⟨a, b * X i, (hB τ τ g (g + 1) a a).1 (by omega) ha,
    (hB τ τ g 1 b (X i)).2.2.2.2.2.2.1 hb ((hB τ τ 1 1 b b).2.2.1 i), ?_, ?_⟩
  · simp [h0, hi]
  · rw [map_mul, aeval_X, ← hab]
    field_simp

variable {σ γ' : Type} [Fintype σ] [DecidableEq σ] {s r r' g : ℕ} (𝓛 : system_data σ r) (ε : Fin s ≃ σ)
  (c' : γ' → ℚ)
  (x : σ ⊕ Fin r → ℚ) (V : Matrix σ (σ ⊕ Fin r) ℚ) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ)
  (ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ)

theorem height_of_evaluation_map (hB : polynomial_l1_norm_height) (hT : cubic_lower_bound) (hS : 𝓛.size_parameter_class g)
    (h_extra_7 : 𝓛.good_point_structure_auxiliary_data_good_points x V A)
    (hν : ∀ b l, bounded_rational_expression g (Sum.elim c' x) (ν b l)) (k : extended_index_type_height_bound_main_4 (σ ⊕ Fin r) s 𝓛.s r') :
    bounded_rational_expression (aux_bound_ng (card σ + r) g + g + 1) (Sum.elim (Sum.elim 𝓛.c c') x)
      (build_triple (data_structure_from_components ε x V A ν) k) := by
  have hc : Sum.elim 𝓛.c x = Sum.elim (Sum.elim 𝓛.c c') x ∘ Sum.map Sum.inl id := by
    funext k; rcases k with k | l <;> rfl
  have hc' : Sum.elim c' x = Sum.elim (Sum.elim 𝓛.c c') x ∘ Sum.map Sum.inr id := by
    funext k; rcases k with k | l <;> rfl
  rcases k with l | ⟨l, a⟩ | ⟨l, a⟩ | ⟨l, a⟩
  · refine degree_bound_monotone_jacobian_degree_bound hB (g := 1) (by omega) ?_
    exact ⟨X (Sum.inr l), 1, (hB _ Empty 1 1 0 0).2.2.1 _,
        degree_one_is_any hB 1, by simp, by simp [build_triple, data_structure_from_components]⟩
  · have h := (hT σ r g 𝓛 x V A hS h_extra_7 l).1 (ε a)
    rw [hc] at h
    exact degree_bound_monotone_jacobian_degree_bound hB (by omega) (height_divide_by_nonzero hB (height_precomposition hB _ _ h) (Sum.inr l)
        (h_extra_7.ne_zero l))
  · have h := (hT σ r g 𝓛 x V A hS h_extra_7 l).2 a
    rw [hc] at h
    exact degree_bound_monotone_jacobian_degree_bound hB (by omega) (height_divide_by_nonzero hB (height_precomposition hB _ _ h) (Sum.inr l)
        (h_extra_7.ne_zero l))
  · have h := hν a l
    rw [hc'] at h
    exact degree_bound_monotone_jacobian_degree_bound hB (by omega) (height_divide_by_nonzero hB (height_precomposition hB _ _ h) (Sum.inr l)
        (h_extra_7.ne_zero l))

omit [DecidableEq σ] in
theorem card_index_type_bound (hs : s = card σ) (hs' : 𝓛.s ≤ card σ) (hr' : r' ≤ card σ) :
    card (extended_index_type_height_bound_main_4 (σ ⊕ Fin r) s 𝓛.s r') ≤ 3 * (card σ + r + 1) ^ 2 := by
  simp only [extended_index_type_height_bound_main_4, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  have h1 := Nat.mul_le_mul_left (card σ + r) hs'
  have h2 := Nat.mul_le_mul_left (card σ + r) hr'
  subst hs
  nlinarith

omit [DecidableEq σ] in
theorem card_index_type_bound_v2 (hr' : r' ≤ card σ) :
    card (index_type_for_evaluation (σ ⊕ Fin r) r' r) ≤ (card σ + r) * (card σ + r) + 4 * (card σ + r) + 2 := by
  simp only [index_type_for_evaluation, Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
  have := Nat.mul_le_mul_left (card σ + r + 1) (show r' + r ≤ card σ + r by omega)
  nlinarith

theorem height_of_rational_function (hB : polynomial_l1_norm_height) (hT : cubic_lower_bound) (hQ : rational_function_split)
    (hS : 𝓛.size_parameter_class g)
    (h_extra_7 : 𝓛.good_point_structure_auxiliary_data_good_points x V A) (hν : ∀ b l, bounded_rational_expression g (Sum.elim c' x) (ν b l)) (hr' : r' ≤ card σ)
    (W D l' b : ℕ)
    {y : ℚ} (P Q : MvPolynomial (extended_index_type_height_bound_main_4 (σ ⊕ Fin r) s 𝓛.s r') ℤ) (hP : main_estimates_and_descent b P)
    (hQb : main_estimates_and_descent b Q)
    (hb : b ≤ aux_bound_nwdl (card σ + r) W D l' + aux_bound_ng (card σ + r) g)
    (h_y_exists_2 : y = aeval (build_triple (data_structure_from_components ε x V A ν)) P / aeval (build_triple (data_structure_from_components ε x V A ν)) Q)
    (hy : y ≠ 0) :
    bounded_rational_expression (height_bound_expression_height_bound_main_4 (card σ + r) g W D l') (Sum.elim (Sum.elim 𝓛.c c') x) y := by
  subst h_y_exists_2
  have h := hQ hB b (aux_bound_ng (card σ + r) g + g + 1) _ (extended_index_type_height_bound_main_4 (σ ⊕ Fin r) s 𝓛.s r') ℚ
    (Sum.elim (Sum.elim 𝓛.c c') x) (build_triple (data_structure_from_components ε x V A ν)) (rename Sum.inr P)
        (rename Sum.inr Q)
    (height_of_evaluation_map 𝓛 ε c' x V A ν hB hT hS h_extra_7 hν) (height_rename_preserves hB hP _)
        (height_rename_preserves hB hQb _)
    (by rw [aeval_rename, Sum.elim_comp_inr]; intro h0; exact hy (by rw [h0, div_zero]))
  rw [aeval_rename, aeval_rename, Sum.elim_comp_inr] at h
  refine degree_bound_monotone_jacobian_degree_bound hB ?_ h
  have hcard := card_index_type_bound 𝓛 (by simpa using Fintype.card_congr ε)
    (by simpa using Fintype.card_le_of_embedding 𝓛.e) hr'
  generalize card (extended_index_type_height_bound_main_4 (σ ⊕ Fin r) s 𝓛.s r') = m at hcard
  unfold height_bound_expression_height_bound_main_4
  generalize card σ + r = N at *
  generalize aux_bound_nwdl N W D l' = C at *
  generalize aux_bound_ng N g = t at *
  have hM : 1 ≤ (N + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have h2 : m * (t + g + 1) + 1 ≤ 4 * (N + 1) ^ 2 * (t + g + 2) := by
    have := Nat.mul_le_mul_right (t + g + 1) hcard
    nlinarith
  have h3 : 2 * (b + 1) ≤ 2 * (C + t + 3) := by omega
  calc 2 * (b + 1) * (m * (t + g + 1) + 1) ≤ 2 * (C + t + 3) * (4 * (N + 1) ^ 2 * (t + g + 2)) :=
        Nat.mul_le_mul h3 h2
    _ = 8 * ((C + t + 3) * (N + 1) ^ 2 * (t + g + 2)) := by ring
    _ ≤ 100 * ((C + t + 3) * (N + 1) ^ 2 * (t + g + 2)) := Nat.mul_le_mul_right _ (by omega)
    _ = 100 * (C + t + 3) * (N + 1) ^ 2 * (t + g + 2) := by ring

theorem height_of_structured_values (hB : polynomial_l1_norm_height) (hT : cubic_lower_bound) (hQ : rational_function_split)
    (hN : kappa_map_commutes)
    (hC : polynomial_height_bound) (hS : 𝓛.size_parameter_class g) (h_extra_7 : 𝓛.good_point_structure_auxiliary_data_good_points x V A)
    (hν : ∀ b l, bounded_rational_expression g (Sum.elim c' x) (ν b l))
    (hr' : r' ≤ card σ) (D W l' : ℕ) (κ : reduction_problem_data σ s 𝓛.s r)
    (hκ : κ.place_good_condition (data_structure_from_components ε x V A ν) W) {y : ℚ}
    (hy0 : y ≠ 0) (hy : y = κ.sieve_main_bound (data_structure_from_components ε x V A ν) ∨
      (∃ i, y = κ.reduction_leading_minor (data_structure_from_components ε x V A ν) i) ∨ y =
      (κ.power_param (data_structure_from_components ε x V A ν) D W l').1 / (κ.power_param (data_structure_from_components ε x V A ν) D W l').2.1 ∨ ∃ i, y =
      (κ.indicator_map (data_structure_from_components ε x V A ν) i).1 / (κ.indicator_map (data_structure_from_components ε x V A ν) i).2.1) :
    bounded_rational_expression (height_bound_expression_height_bound_main_4 (card σ + r) g W D l') (Sum.elim (Sum.elim 𝓛.c c') x) y := by
  set z := data_structure_from_components ε x V A ν
  set gen := mv_polynomial_generators (σ ⊕ Fin r) s 𝓛.s r'
  have hgen : gen.map (aeval (build_triple z) : MvPolynomial _ ℤ →ₐ[ℤ] ℚ).toRingHom = z := by
    simp only [gen, matrix_data_bundle.map, mv_polynomial_generators, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X]
    rfl
  obtain ⟨h1, h2, h3, h4⟩ := hN σ s 𝓛.s r r' D W l' κ _ ℚ (aeval (build_triple z)).toRingHom gen
  rw [hgen] at h1 h2 h3 h4
  obtain ⟨exponential_size_bound, product_le_exponential, card_le_two_pow_threshold, complex_expression_le_bound, bound_le_two_pow_threshold⟩ :=
    hC hB σ s 𝓛.s r r' D W l' κ (by simpa using Fintype.card_le_of_embedding 𝓛.e) hκ.1
  have key := fun {y : ℚ} P Q hP hQb => height_of_rational_function 𝓛 ε c' x V A ν hB hT hQ hS h_extra_7 hν hr' W D
      l' _ (y := y)
    P Q hP hQb (Nat.le_add_right _ _)
  rcases hy with rfl | ⟨i, rfl⟩ | rfl | ⟨i, rfl⟩
  · exact key _ 1 product_le_exponential (degree_one_is_any hB _) (by rw [map_one, div_one]; exact h2) hy0
  · exact key _ 1 (exponential_size_bound i) (degree_one_is_any hB _) (by rw [map_one, div_one]; exact h1 i) hy0
  · exact key _ _ complex_expression_le_bound bound_le_two_pow_threshold (by rw [h4]; rfl) hy0
  · exact key _ _ (card_le_two_pow_threshold i).1 (card_le_two_pow_threshold i).2 (by rw [h3 i]; rfl) hy0

end height_and_degree_bounds

open height_and_degree_bounds in
theorem main_height_theorem_bounded_height_main_theorem : height_and_degree_bounds := by
  intro hT hQ hN hC hL hB σ γ' _ _ _ s r r' g D W l' 𝓛 ε c' x V A ν span hS h_extra_7 hr' hν P
  have hs : s = card σ := by simpa using Fintype.card_congr ε
  have hs' : 𝓛.s ≤ card σ := by simpa using Fintype.card_le_of_embedding 𝓛.e
  obtain ⟨bound_lower_result, h_lower_bound_10⟩ := upper_bound_pair_inequality (card σ + r) g W D l'
  set z := data_structure_from_components ε x V A ν with hz
  set w := Sum.elim (Sum.elim 𝓛.c c') x with hw
  have hc : Sum.elim 𝓛.c x = w ∘ Sum.map Sum.inl id := by
    funext k; rcases k with k | l <;> rfl
  have hcR : Sum.elim 𝓛.c (x ∘ Sum.inl) = w ∘ Sum.map Sum.inl Sum.inl := by
    funext k; rcases k with k | l <;> rfl
  have poly : ∀ {n : ℕ} {y : ℚ} (divisibility_constraints_full : MvPolynomial ((𝓛.γ ⊕ γ') ⊕ (σ ⊕ Fin r)) ℤ), main_estimates_and_descent n divisibility_constraints_full →
      n ≤ height_bound_expression_height_bound_main_4 (card σ + r) g W D l' → y = aeval w divisibility_constraints_full →
          bounded_rational_expression (height_bound_expression_height_bound_main_4 (card σ + r) g W D l') w y := by
    rintro n y divisibility_constraints_full hP hn rfl
    exact degree_bound_monotone_jacobian_degree_bound hB hn (aeval_preserves_approximation hB w hP)
  obtain ⟨hfin, h_factorization_4⟩ := hL σ s 𝓛.s r W
  let T : reduction_problem_data σ s 𝓛.s r → Finset ℚ := fun κ => insert (κ.sieve_main_bound z)
    (insert ((κ.power_param z D W l').1 / (κ.power_param z D W l').2.1)
      (Finset.univ.image (κ.reduction_leading_minor z) ∪ Finset.univ.image fun i =>
          (κ.indicator_map z i).1 / (κ.indicator_map z i).2.1))
  let F : Finset ℚ := (Finset.univ.image (build_triple z) ∪ {aeval x (jacobian_matrix_outside_set
      fun i => height_bound_framework_3.recursive_height_bound_chain.subst 𝓛.c (𝓛.ρ i)),
      (Matrix.of fun i j => if i ∈ Finset.univ.map 𝓛.e then (if i = j then 1 else 0)
        else mv_polynomial_eval_hom_multivariate_polynomial_homogeneous 𝓛.c (x ∘ .inl) (pderiv (.inr j) (𝓛.R i))).det,
      (Matrix.of fun i j => Sum.elim (z.A (.inl i)) (z.ν (.inl i)) (span j)).det}) ∪
          hfin.toFinset.biUnion T
  have hsub : P ⊆ ↑F := by
    rintro y ⟨-, ⟨k, rfl⟩ | rfl | rfl | rfl | ⟨κ, hκ, hy⟩⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_image_of_mem _ (Finset.mem_univ k)))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_insert_self _ _))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
    · refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨κ, hfin.mem_toFinset.2 hκ.1, ?_⟩)
      rcases hy with rfl | ⟨i, rfl⟩ | rfl | ⟨i, rfl⟩
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_union_right _ (Finset.mem_image_of_mem
            (fun i => (κ.indicator_map z i).1 / (κ.indicator_map z i).2.1) (Finset.mem_univ i))))
  have h_continuous : ∀ κ, (T κ).card ≤ card σ + r + 3 + card (index_type_for_evaluation (σ ⊕ Fin r) r' r) := by
    intro κ
    refine (Finset.card_insert_le _ _).trans ((Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
      (Nat.succ_le_succ ((Finset.card_union_le _ _).trans
        (Nat.add_le_add Finset.card_image_le Finset.card_image_le))))).trans ?_)
    simp only [Finset.card_univ, Fintype.card_fin, hs]
    omega
  have hFc : F.card ≤ card (extended_index_type_height_bound_main_4 (σ ⊕ Fin r) s 𝓛.s r') + 3 +
      hfin.toFinset.card * (card σ + r + 3 + card (index_type_for_evaluation (σ ⊕ Fin r) r' r)) :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add ((Finset.card_union_le _ _).trans
      (Nat.add_le_add Finset.card_image_le Finset.card_le_three))
      (Finset.card_biUnion_le_card_mul _ _ _ fun κ _ => h_continuous κ))
  refine ⟨F.finite_toSet.subset hsub, ?_, ?_⟩
  · refine (Set.ncard_le_ncard hsub F.finite_toSet).trans ?_
    rw [Set.ncard_coe_finset]
    refine hFc.trans ?_
    have hK : hfin.toFinset.card ≤ degree_bound_formula_height_bound_main_4 (card σ + r) 𝓛.s W := by
      rw [← Set.ncard_eq_toFinset_card _ hfin]; exact h_factorization_4
    have h1 := card_index_type_bound 𝓛 hs hs' hr'
    have h2 := card_index_type_bound_v2 (r := r) hr'
    have h3 : card σ + r + 3 + card (index_type_for_evaluation (σ ⊕ Fin r) r' r) ≤ 8 * (card σ + r + 1) ^ 2 := by
      nlinarith
    have h4 := Nat.mul_le_mul hK h3
    unfold bad_set_cardinality_bound
    generalize (card σ + r + 1) ^ 2 = M at *
    generalize degree_bound_formula_height_bound_main_4 (card σ + r) 𝓛.s W = K at *
    have h5 : 8 * M * (K + 1) = K * (8 * M) + 8 * M := by ring
    have reduction_coordinate_height_dichotomy : 1 ≤ M := by
      rcases Nat.eq_zero_or_pos M with h | h
      · simp [h] at h3
      · exact h
    omega
  · rintro y ⟨hy0, ⟨k, rfl⟩ | rfl | rfl | rfl | ⟨κ, hκ, hy⟩⟩
    · exact degree_bound_monotone_jacobian_degree_bound hB bound_lower_result (height_of_evaluation_map 𝓛 ε c' x V A ν hB hT hS h_extra_7 hν k)
    · refine poly (Matrix.of fun i j : Fin r =>
        rename (Sum.map Sum.inl id) (pderiv (Sum.inr (Sum.inr j)) (𝓛.ρ i))).det
        (gheight_matrix_det hB _ fun i j => height_rename_preserves hB (degree_pderiv hB (hS.2.2 i) _) _)
        (by simpa using h_lower_bound_10 r (by omega)) ?_
      rw [jacobian_matrix_outside_set, AlgHom.map_det, AlgHom.map_det]
      congr 1
      ext i j
      simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, aeval_rename,
          aeval_pderiv_subst_eq_aeval_pderiv_inr, ← hc]
    · refine poly (Matrix.of fun i j : σ => if i ∈ Finset.univ.map 𝓛.e then (if i = j then 1 else 0)
        else rename (Sum.map Sum.inl Sum.inl) (pderiv (Sum.inr j) (𝓛.R i)) :
          Matrix σ σ (MvPolynomial ((𝓛.γ ⊕ γ') ⊕ (σ ⊕ Fin r)) ℤ)).det
        (gheight_matrix_det hB _ fun i j => ?_) (h_lower_bound_10 _ (by omega)) ?_
      · dsimp only [Matrix.of_apply]
        split_ifs
        · exact degree_one_is_any hB _
        · exact of_zero_x hB _
        · exact height_rename_preserves hB (degree_pderiv hB (hS.2.1 i) _) _
      · rw [AlgHom.map_det]
        congr 1
        ext i j
        simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
        split_ifs <;> simp [aeval_rename, eval_split_vars_eq_aeval, ← hcR]
    · refine height_of_rational_function 𝓛 ε c' x V A ν hB hT hQ hS h_extra_7 hν hr' W D l' _
        (Matrix.of fun i j : σ => Sum.elim (fun a => X (Sum.inr (Sum.inr (Sum.inl (Sum.inl i, a)))))
          (fun b => X (Sum.inr (Sum.inr (Sum.inr (Sum.inl i, b))))) (span j) :
            Matrix σ σ (MvPolynomial (extended_index_type_height_bound_main_4 (σ ⊕ Fin r) s 𝓛.s r') ℤ)).det 1
        (gheight_matrix_det hB (g := 1) _ fun i j => ?_) (degree_one_is_any hB _) ?_ ?_ hy0
      · dsimp only [Matrix.of_apply]
        cases span j <;> exact of_X_variable hB _
      · have := Nat.mul_le_mul (show card σ ≤ card σ + r + 1 by omega)
          (show 1 + card σ ≤ 2 * g + (card σ + r) + 2 by omega)
        unfold aux_bound_ng
        omega
      · rw [map_one, div_one, AlgHom.map_det]
        congr 1
        ext i j
        simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
        cases span j <;> simp [build_triple]
    · exact height_of_structured_values 𝓛 ε c' x V A ν hB hT hQ hN hC hS h_extra_7 hν hr' D W l' κ hκ hy0 hy

end multivariate_polynomial_homogeneous.witt_vector_height_assembly.matrix_word_data
