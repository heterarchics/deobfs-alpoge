import Proofs.hensel_dvr_implications

noncomputable section

open MvPolynomial Matrix

namespace bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main

private theorem pderiv_chain_rule_aeval {R : Type} [CommRing R] (g : Fin 3 → quotient_etale_pderiv_vanishing R) (H : quotient_etale_pderiv_vanishing R)
    (i : Fin 3) : pderiv i (aeval g H) = ∑ k, aeval g (pderiv k H) * pderiv i (g k) := by
  induction H using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq, ← Finset.sum_add_distrib]
    simp [add_mul]
  | mul_X p n hp =>
    rw [map_mul, aeval_X, pderiv_mul, hp]
    simp only [pderiv_mul, map_add, map_mul, aeval_X, Fin.sum_univ_three]
    fin_cases n <;> simp <;> ring

private theorem eval2_linear_substitution {O L : Type} [CommRing O] [CommRing L] (φ : O →+* L)
    (M : Matrix (Fin 3) (Fin 3) O) (y : Fin 3 → L) (H : quotient_etale_pderiv_vanishing O) :
    eval₂ φ y (aeval (M.map C *ᵥ X) H) = eval₂ φ (M.map φ *ᵥ y) H := by
  rw [aeval_eq_bind₁, ← coe_eval₂Hom, eval₂Hom_bind₁, coe_eval₂Hom]
  congr 1
  funext r
  simp [mulVec, dotProduct]

private theorem pderiv_eval2_linear_substitution {O L : Type} [CommRing O] [CommRing L] (φ : O →+* L)
    (M : Matrix (Fin 3) (Fin 3) O) (y : Fin 3 → L) (H : quotient_etale_pderiv_vanishing O) (i : Fin 3) :
    eval₂ φ y (pderiv i (aeval (M.map C *ᵥ X) H)) =
      ∑ k, eval₂ φ (M.map φ *ᵥ y) (pderiv k H) * φ (M k i) := by
  rw [pderiv_chain_rule_aeval, ← coe_eval₂Hom, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, coe_eval₂Hom, eval2_linear_substitution]
  congr 1
  simp [mulVec, dotProduct, Fin.sum_univ_three, pderiv_X]
  fin_cases i <;> simp

private theorem homogeneous_coeff_single_variable {R : Type} [CommRing R] {δ : ℕ} {H : quotient_etale_pderiv_vanishing R}
    (hH : H.IsHomogeneous δ) : H.coeff (Finsupp.single 2 δ) = eval (Pi.single 2 1) H := by
  rw [eval_eq', Finset.sum_eq_single (Finsupp.single 2 δ)]
  · simp [Fin.prod_univ_three]
  · intro d _ hd
    by_cases total_coeff_degree : d.degree = δ
    · have height_zero_one_bound : d 0 ≠ 0 ∨ d 1 ≠ 0 := by
        by_contra h
        push Not at h
        apply hd
        rw [Finsupp.degree_eq_sum, Fin.sum_univ_three, h.1, h.2] at total_coeff_degree
        ext j
        fin_cases j <;> simp [h.1, h.2, ← total_coeff_degree]
      rcases height_zero_one_bound with h | h <;> simp [Fin.prod_univ_three, zero_pow h]
    · simp [hH.coeff_eq_zero total_coeff_degree]
  · intro h
    simp [notMem_support_iff.mp h]

private theorem exists_eval_ne_zero_charZero {k : Type} [Field k] {n : ℕ} (P : quotient_etale_pderiv_vanishing k) (hP : P ≠ 0)
    (total_coeff_degree : P.totalDegree ≤ n) (hn : (n.factorial : k) ≠ 0) : ∃ w, eval w P ≠ 0 := by
  classical
  have hinj : Set.InjOn (Nat.cast : ℕ → k) (Finset.range (n + 1)) := by
    have key : ∀ a b : ℕ, a < b → b ≤ n → (a : k) ≠ b := by
      intro a b hab hb h
      apply hn
      obtain ⟨c, hc⟩ := Nat.dvd_factorial (Nat.sub_pos_of_lt hab) ((Nat.sub_le b a).trans hb)
      rw [hc, Nat.cast_mul, Nat.cast_sub hab.le, h, sub_self, zero_mul]
    intro a ha b hb h
    simp only [Finset.coe_range, Set.mem_Iio] at ha hb
    rcases lt_trichotomy a b with hab | hab | hab
    · exact absurd h (key a b hab (by omega))
    · exact hab
    · exact absurd h.symm (key b a hab (by omega))
  by_contra h
  push Not at h
  apply hP
  refine eq_zero_of_eval_zero_at_prod_finset P (fun _ => (Finset.range (n + 1)).image Nat.cast)
    (fun i => ?_) (fun w _ => h w)
  rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  exact Nat.lt_succ_of_le ((degreeOf_le_totalDegree P i).trans total_coeff_degree)

private theorem norm_vector_existence {O : Type} [CommRing O] [IsLocalRing O] {δ : ℕ} {G : quotient_etale_pderiv_vanishing O}
    {x : Fin 3 → O} (hG : G.IsHomogeneous δ) (aeval_homogeneous_scaling_span_integrality_transcendence : nonzero_solution_implies_nonvanishing_jacobian G) (hx : eval x G = 0)
    (hunit : ∃ i, IsUnit (x i)) (hfac : IsUnit ((δ + 2).factorial : O)) :
    ∃ a v : Fin 3 → O, IsUnit (eval v G) ∧ IsUnit (∑ k, eval x (pderiv k G) * v k) ∧
      IsUnit (det ![a, x, v]) := by
  classical
  set ρ := IsLocalRing.residue O
  obtain ⟨j, l, hjl⟩ : ∃ j l : Fin 3, IsUnit ((Pi.single j (1 : O) ⨯₃ x) l) := by
    obtain ⟨i, hi⟩ := hunit
    fin_cases i
    · exact ⟨1, 2, by simpa [cross_apply] using hi.neg⟩
    · exact ⟨2, 0, by simpa [cross_apply] using hi.neg⟩
    · exact ⟨0, 1, by simpa [cross_apply] using hi.neg⟩
  set d := Pi.single j (1 : O) ⨯₃ x
  set t : Fin 3 → O := fun k => eval x (pderiv k G)
  have h_linear_map_2 : ∀ (c : Fin 3 → O) (w : Fin 3 → IsLocalRing.ResidueField O),
      eval w (∑ k, C (ρ (c k)) * X k) = ∑ k, ρ (c k) * w k := by
    intro c w
    simp
  have kernel_nonzero : ∀ c : Fin 3 → O, (∃ m, IsUnit (c m)) → (∑ k, C (ρ (c k)) * X k) ≠ 0 := by
    rintro c ⟨m, hm⟩ h
    have := h_linear_map_2 c (Pi.single m 1)
    rw [h, map_zero] at this
    simp [Pi.single_apply] at this
    exact (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr hm this.symm
  have h_last_component_33 : ∀ c : Fin 3 → O, (∑ k, C (ρ (c k)) * X k).totalDegree ≤ 1 := fun c =>
    (IsHomogeneous.sum _ _ _ fun k _ => isHomogeneous_C_mul_X _ k).totalDegree_le
  have gz_nonzero : map ρ G ≠ 0 := by
    intro h
    have := aeval_homogeneous_scaling_span_integrality_transcendence _ ρ (Pi.single 0 1) (by rw [eval₂_eq_eval_map, h, map_zero])
      (fun i => by rw [eval₂_eq_eval_map, ← pderiv_map, h, map_zero, map_zero])
    simpa using congrFun this 0
  have htne : ∃ m, IsUnit (t m) := by
    by_contra h
    push Not at h
    obtain ⟨i, hi⟩ := hunit
    have h0 := aeval_homogeneous_scaling_span_integrality_transcendence _ ρ (ρ ∘ x) (by rw [← eval₂_comp, hx, map_zero]) (fun k => by
      rw [← eval₂_comp]
      exact (IsLocalRing.residue_eq_zero_iff _).mpr (h k))
    exact (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr hi (congrFun h0 i)
  obtain ⟨w, hw⟩ := exists_eval_ne_zero_charZero (n := δ + 2)
    (map ρ G * (∑ k, C (ρ (t k)) * X k) * ∑ k, C (ρ (d k)) * X k)
    (mul_ne_zero (mul_ne_zero gz_nonzero (kernel_nonzero t htne)) (kernel_nonzero d ⟨l, hjl⟩))
    (((totalDegree_mul _ _).trans (add_le_add ((totalDegree_mul _ _).trans
      (add_le_add (hG.map ρ).totalDegree_le (h_last_component_33 t))) (h_last_component_33 d))).trans (by omega))
    (by simpa using (hfac.map ρ).ne_zero)
  choose v frame_derivative_formula using fun m => IsLocalRing.residue_surjective (w m)
  have h_scaled_variance : ρ ∘ v = w := funext frame_derivative_formula
  rw [map_mul, map_mul, h_linear_map_2, h_linear_map_2, eval_map, ← h_scaled_variance, ← eval₂_comp] at hw
  refine ⟨Pi.single j 1, v, ?_, ?_, ?_⟩
  · exact (IsLocalRing.residue_ne_zero_iff_isUnit _).mp (left_ne_zero_of_mul (left_ne_zero_of_mul hw))
  · refine (IsLocalRing.residue_ne_zero_iff_isUnit _).mp ?_
    simpa [map_sum, t] using right_ne_zero_of_mul (left_ne_zero_of_mul hw)
  · refine (IsLocalRing.residue_ne_zero_iff_isUnit _).mp ?_
    rw [← triple_product_eq_det, triple_product_permutation, triple_product_permutation,
      dotProduct_comm]
    simpa [map_sum, dotProduct] using right_ne_zero_of_mul hw

theorem hensel_subalgebra_implies_local_normalization_diophantine_approximation_main_7_2 : hensel_subalgebra_implies_local_normalization_diophantine_approximation_main_7_3 := by
  intro hB δ O _ _ G x hG aeval_homogeneous_scaling_span_integrality_transcendence hx hunit hfac
  obtain ⟨a, v, frame_derivative_formula, ht, hd⟩ := norm_vector_existence hG aeval_homogeneous_scaling_span_integrality_transcendence hx hunit hfac
  set M : Matrix (Fin 3) (Fin 3) O := (Matrix.of ![a, x, v])ᵀ with hM
  have hMdet : IsUnit M.det := by
    rw [hM, det_transpose]
    exact hd
  have h_eval_property : ∀ y : Fin 3 → O, M *ᵥ y = y 0 • a + y 1 • x + y 2 • v := by
    intro y
    funext r
    simp [hM, mulVec, dotProduct, Fin.sum_univ_three]
    ring
  have heval : ∀ (y : Fin 3 → O) (H : quotient_etale_pderiv_vanishing O), eval y (aeval (M.map C *ᵥ X) H) = eval (M *ᵥ y) H := by
    intro y H
    simpa using eval2_linear_substitution (RingHom.id O) M y H
  set c : Oˣ := frame_derivative_formula.unit⁻¹
  set G' : quotient_etale_pderiv_vanishing O := C (c : O) * aeval (M.map C *ᵥ X) G with hG'
  have hhom : G'.IsHomogeneous δ := by
    have h_linear_map_2 : ∀ r, ((M.map C *ᵥ X) r : quotient_etale_pderiv_vanishing O).IsHomogeneous 1 := fun r =>
      IsHomogeneous.sum _ _ _ fun k _ => by simpa using isHomogeneous_C_mul_X (M r k) k
    have := (isHomogeneous_C _ (c : O)).mul (hG.aeval _ h_linear_map_2)
    rwa [zero_add, one_mul] at this
  have h_smooth_frac : nonzero_solution_implies_nonvanishing_jacobian G' := by
    intro L _ φ y h0 h1
    have hc : φ c ≠ 0 := (c.isUnit.map φ).ne_zero
    have det_bound_divisibility : (M.map φ).det ≠ 0 := by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
      exact (hMdet.map φ).ne_zero
    rw [hG', eval₂_mul, eval₂_C, eval2_linear_substitution] at h0
    have log_height_eq_2 : ∀ k, eval₂ φ (M.map φ *ᵥ y) (pderiv k G) = 0 := by
      by_contra kernel_nonzero
      push Not at kernel_nonzero
      obtain ⟨k, hk⟩ := kernel_nonzero
      apply det_bound_divisibility
      rw [← exists_vecMul_eq_zero_iff]
      refine ⟨fun k => eval₂ φ (M.map φ *ᵥ y) (pderiv k G), fun h => hk (congrFun h k), ?_⟩
      funext i
      have := h1 i
      rw [hG', pderiv_C_mul, eval₂_mul, eval₂_C, pderiv_eval2_linear_substitution] at this
      simpa [vecMul, dotProduct] using (mul_eq_zero.mp this).resolve_left hc
    have y_is_n_smul_x := aeval_homogeneous_scaling_span_integrality_transcendence L φ _ ((mul_eq_zero.mp h0).resolve_left hc) log_height_eq_2
    by_contra hy
    exact det_bound_divisibility (exists_mulVec_eq_zero_iff.mp ⟨y, hy, y_is_n_smul_x⟩)
  have house_zero_eq_zero_house_function_and_theta_polynomials : eval ![0, 1, 0] G' = 0 := by
    rw [hG', eval_mul, heval, h_eval_property]
    simp [hx]
  have log_height_eq_2 : IsUnit (braid_vector G' (![0, 1, 0] : Fin 3 → O) 2) := by
    rw [braid_vector, aeval_def, Algebra.algebraMap_self, hG', pderiv_C_mul, eval₂_mul, eval₂_C,
      pderiv_eval2_linear_substitution]
    have mat_vec_eq_x : M *ᵥ ![0, 1, 0] = x := by simp [h_eval_property]
    simp only [RingHom.coe_id, Matrix.map_id, mat_vec_eq_x, id]
    simpa [hM] using c.isUnit.mul ht
  obtain ⟨Y, ρ, log_height_nonneg_4, h_r_bound_le_qy, commutator_in_r⟩ := (hB δ O G' hhom).1 house_zero_eq_zero_house_function_and_theta_polynomials log_height_eq_2
  refine ⟨Matrix.GeneralLinearGroup.mk'' M hMdet, c, Y, ?_, hhom, h_smooth_frac, ?_, log_height_nonneg_4, h_r_bound_le_qy, ρ, commutator_in_r⟩
  · change M *ᵥ ![0, 1, 0] = x
    simp [h_eval_property]
  · change G'.coeff _ = 1
    rw [homogeneous_coeff_single_variable hhom, hG', eval_mul, heval, h_eval_property]
    simp [c]
