import Proofs.adjoin_generator_embedding

noncomputable section

namespace bounded_height_framework.computable_polynomial_axioms_and_schanuel.adjoin_polynomial_representation

open MvPolynomial V.extended_scheme_height_properties

theorem ring_hom_comm_aeval {σ B B' : Type} [CommRing B] [CommRing B'] [Algebra ℤ B] [Algebra ℤ B'] (φ : B →+* B')
    (v : σ → B) (P : MvPolynomial σ ℤ) : φ (aeval v P) = aeval (φ ∘ v) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

variable {N : ℕ} {η : ℕ → ℂ} {T : List ℕ}

theorem coe_complex_commutes_with_polynomial_eval (p : signed_nat_list) (x : ℕ → adjoin_initial_segment N η) : ((p.val x : adjoin_initial_segment N η) : ℂ) = p.val fun k => (x k : ℂ) :=
  (ring_hom_commutes_with_poly_eval_alt (adjoin_initial_segment N η).val.toRingHom x p).symm

theorem complex_coe_of_basis_element (hT : ∀ i ∈ T, i < N) {i : ℕ} (hi : i < N) :
    (fun k => ((cons_nat (embed_generator N η i) (eta_T_extended N η T) k : adjoin_initial_segment N η) : ℂ)) = cons_nat (η i) (indicator_fin2 T η) := by
  funext k
  cases k with
  | zero => exact embed_generator_coe N η hi
  | succ k => exact embed_list_eval_coe N η T hT k

theorem basis_element_is_algebraic (h : eval_ring_homomorphism_properties) (hT : ∀ i ∈ T, i < N) {Q : List signed_nat_list} (hQ : covers_indices_or_vanishes N T Q η) {i : ℕ}
    (hi : i < N) : IsAlgebraic (polynomial_data_structure N η T) (embed_generator N η i) := by
  rcases hQ i hi with h_mem_subring | ⟨h0, h1⟩
  · obtain ⟨l, hl, rfl⟩ := List.getElem_of_mem h_mem_subring
    have hm : embed_generator N η T[l] ∈ polynomial_data_structure N η T := Algebra.subset_adjoin ⟨⟨l, hl⟩, rfl⟩
    exact isAlgebraic_algebraMap (⟨_, hm⟩ : polynomial_data_structure N η T)
  obtain ⟨E, hE⟩ : ∃ E, E = (Q.getD i []).val (X : ℕ → MvPolynomial ℕ ℤ) := ⟨_, rfl⟩
  have complex_sign_to_zmod2 : ∀ x : ℕ → adjoin_initial_segment N η, (Q.getD i []).val x = aeval x E := fun x => by
    rw [hE]; exact (h _ []).2.2.2.2.2.1 _ x
  have h_mv_poly_ring_hom : ∀ x : ℕ → adjoin_initial_segment N η, ((Q.getD i []).expand_by_count 0).val x = aeval x (pderiv 0 E) := fun x => by
    rw [val_X_pderiv h, hE]
  let vA : ℕ → Polynomial (polynomial_data_structure N η T) := cons_nat Polynomial.X fun k => Polynomial.C ⟨eta_T_extended N η T k, embed_list_eval_mem_adjoin N η T k⟩
  let vK : ℕ → Polynomial (adjoin_initial_segment N η) := cons_nat Polynomial.X fun k => Polynomial.C (eta_T_extended N η T k)
  have is_unit_preserved_under_ring_map : Polynomial.map (algebraMap (polynomial_data_structure N η T) (adjoin_initial_segment N η)) (aeval vA E) = aeval vK E := by
    have : ⇑(Polynomial.mapRingHom (algebraMap (polynomial_data_structure N η T) (adjoin_initial_segment N η))) ∘ vA = vK := by
      funext k
      cases k with
      | zero => simp [vA, vK]
      | succ k => simp [vA, vK]
    rw [← Polynomial.coe_mapRingHom, ring_hom_comm_aeval, this]
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ z (P : MvPolynomial ℕ ℤ), Polynomial.eval z (aeval vK P) = aeval (cons_nat z (eta_T_extended N η T)) P := by
    intro z P
    have : ⇑(Polynomial.evalRingHom z) ∘ vK = cons_nat z (eta_T_extended N η T) := by
      funext k
      cases k <;> simp [vK]
    rw [← Polynomial.coe_evalRingHom, ring_hom_comm_aeval, this]
  have homogeneous_poly_deriv_at_zero : Polynomial.derivative (aeval vK E) = aeval vK (pderiv 0 E) := by
    have := derivation_of_aeval_pderiv (Polynomial.derivative' : Derivation (adjoin_initial_segment N η) _ _) vK {0} ?_ E
    · simpa [vK] using this
    · intro k hk
      cases k with
      | zero => simp at hk
      | succ k => simp [vK]
  have hK : aeval vK E ≠ 0 := by
    intro k_nonneg
    have := congrArg (Polynomial.eval (embed_generator N η i)) (congrArg Polynomial.derivative k_nonneg)
    rw [homogeneous_poly_deriv_at_zero, homogeneous_form_eval_diophantine_approximation_main_2, Polynomial.derivative_zero, Polynomial.eval_zero, ← h_mv_poly_ring_hom] at this
    apply h1
    rw [← complex_coe_of_basis_element hT hi, ← coe_complex_commutes_with_polynomial_eval, this, ZeroMemClass.coe_zero]
  have hp0 : aeval vA E ≠ 0 := fun hp => hK (by rw [← is_unit_preserved_under_ring_map, hp, Polynomial.map_zero])
  have bounded_integral_power_and_root : (aeval vA E).eval₂ (algebraMap (polynomial_data_structure N η T) (adjoin_initial_segment N η)) (embed_generator N η i) = 0 := by
    rw [← Polynomial.eval_map, is_unit_preserved_under_ring_map, homogeneous_form_eval_diophantine_approximation_main_2, ← complex_sign_to_zmod2]
    have : (((Q.getD i []).val (cons_nat (embed_generator N η i) (eta_T_extended N η T)) : adjoin_initial_segment N η) : ℂ) = 0 := by
      rw [coe_complex_commutes_with_polynomial_eval, complex_coe_of_basis_element hT hi]
      exact h0
    exact_mod_cast this
  exact ⟨aeval vA E, hp0, bounded_integral_power_and_root⟩

theorem elements_are_algebraic_and_satisfy_condition (h : eval_ring_homomorphism_properties) (hT : ∀ i ∈ T, i < N) {Q : List signed_nat_list} (hQ : covers_indices_or_vanishes N T Q η)
    (y : adjoin_initial_segment N η) : IsAlgebraic (polynomial_data_structure N η T) y ∧ homogeneous_eval_membership_relation N η T y := by
  have hy : y ∈ IntermediateField.adjoin ℚ (Set.range fun i : Fin N => embed_generator N η i) := by
    rw [adjoin_range_is_top_adjoin_polynomial_representation]
    exact IntermediateField.mem_top
  induction hy using IntermediateField.adjoin_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    exact ⟨basis_element_is_algebraic h hT hQ i.2, ⟨1, by simp, representable_embedded_vars _ _⟩⟩
  | algebraMap q =>
    have hm : algebraMap ℚ (adjoin_initial_segment N η) q ∈ polynomial_data_structure N η T := Subalgebra.algebraMap_mem _ q
    exact ⟨isAlgebraic_algebraMap (⟨_, hm⟩ : polynomial_data_structure N η T), integral_element_is_integral hm⟩
  | add y z _ _ hy hz => exact ⟨hy.1.add hz.1, hy.2.add hz.2⟩
  | inv y _ hy => exact ⟨IsAlgebraic.inv_iff.mpr hy.1, hy.2.mem_inv_x hy.1⟩
  | mul y z _ _ hy hz => exact ⟨hy.1.mul hz.1, hy.2.mul hz.2⟩

theorem is_transcendence_basis_adjoin_polynomial_representation (h : eval_ring_homomorphism_properties) (hT : ∀ i ∈ T, i < N) (hgen : good_hypothesis T η) {Q : List signed_nat_list}
    (hQ : covers_indices_or_vanishes N T Q η) : IsTranscendenceBasis ℚ (eta_T_in_field N η T) := by
  refine isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic.mpr
    ⟨?_, ⟨fun y => (elements_are_algebraic_and_satisfy_condition h hT hQ y).1⟩⟩
  refine AlgebraicIndependent.of_comp (adjoin_initial_segment N η).val ?_
  have : ((adjoin_initial_segment N η).val ∘ eta_T_in_field N η T) = fun l => η (T.get l) := by
    funext l
    exact embed_generator_coe N η (hT _ (List.get_mem T l))
  rw [this]
  exact hgen

theorem loc_finite_support (h : eval_ring_homomorphism_properties) (hT : ∀ i ∈ T, i < N) {Q : List signed_nat_list} (hQ : covers_indices_or_vanishes N T Q η) {k : ℕ}
    (y : Fin k → adjoin_initial_segment N η) : ∃ D : MvPolynomial ℕ ℤ, aeval (eta_T_extended N η T) D ≠ 0 ∧ ∀ j, representable_by_poly N η T D (y j) := by
  choose D hD hP using fun j => (elements_are_algebraic_and_satisfy_condition h hT hQ (y j)).2
  refine ⟨∏ j, D j, by rw [map_prod]; exact Finset.prod_ne_zero_iff.mpr fun j _ => hD j, fun j => ?_⟩
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  exact (hP j).le_mul_right_mono (by rw [map_prod]; exact Finset.prod_ne_zero_iff.mpr fun i _ => hD i)

end bounded_height_framework.computable_polynomial_axioms_and_schanuel.adjoin_polynomial_representation
