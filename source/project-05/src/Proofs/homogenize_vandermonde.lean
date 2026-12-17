module
public import Proofs.derivation_height_nonvanishing
public import Proofs.algebra_map_independence
public import Proofs.coeff_sum_submultiplicative
public import Proofs.fast_growing_iterate_bounds

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main.bounded_dependence_approximation
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

private theorem monotone_growth_bound {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (M : ℕ) :
    M ≤ G M ∧ 2 * M + 1 ≤ G M ∧ (M + 1) ^ (M + 1) ≤ G M := by
  have h2 : (M + 2) ^ 2 ≤ (M + 2) ^ (M + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : (M + 1) ^ (M + 1) ≤ (M + 2) ^ (M + 2) :=
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have term_rpkfem := hG.2 M
  refine ⟨?_, ?_, h3.trans term_rpkfem⟩ <;> nlinarith

private theorem empty_index_vandermonde {E : Type} [CommRing E] {M : ℕ} {w : E}
    (h : bounded_algebraic_dependence M fun _ : Unit => w) : bounded_dependence_with_constant M (fun i : Empty => i.elim) w := by
  obtain ⟨H, hH, hb, hz⟩ := h
  have hinj : Function.Injective (fun _ : Unit => (none : Option Empty)) := fun _ _ _ => rfl
  refine ⟨rename (fun _ => none) H, fun h0 => hH (rename_injective _ hinj (by rw [h0, map_zero])),
    hb.rename _, ?_⟩
  rw [aeval_rename]
  exact hz

theorem iterated_growth_rational_vandermonde {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (hT : derivation_height_bounds G) {E : Type} [Field E] [CharZero E]
    {P : Type} (W : P → E) {M : ℕ} (hW : ∀ i, bounded_algebraic_dependence M fun _ : Unit => W i)
    {A B : MvPolynomial P ℤ}
    (hA : bounded_height_number_field_structure M A) (hB : bounded_height_number_field_structure M B) (hB0 : aeval W B ≠ 0) :
    bounded_algebraic_dependence (G^[2] M) fun _ : Unit => aeval W A / aeval W B := by
  let B₀ : alg_indep_data_algebraic_independence_bounding := @alg_indep_data_algebraic_independence_bounding.mk E _ _ Empty _ (fun i => i.elim) algebraicIndependent_empty_type
  have hx : bounded_dependence_with_constant (G M) B₀.y (aeval W A / aeval W B) :=
    (hT.1.2.1 B₀ M P).1 W _ (fun i => empty_index_vandermonde (hW i))
      ⟨A, B, hA, hB, hB0, by field_simp⟩
  exact (step_unconditional_bound_b.empty_index_transitivity hx).mono
    ((growth_hierarchy_axioms_holds G hG).2.2.2.1 1 2 M M (by norm_num) le_rfl)

private def homogenize_by_variable {A : Type} [CommRing A] {r : ℕ} (o : Fin (r + 1)) (N : ℕ)
    (q : MvPolynomial (Fin (r + 1)) A) : MvPolynomial (Fin (r + 1)) A :=
  ∑ j ∈ Finset.range (q.totalDegree + 1), X o ^ (N - j) * homogeneousComponent j q

private theorem homogenized_is_homogeneous_derivation_height_main {A : Type} [CommRing A] {r : ℕ} (o : Fin (r + 1))
    {N : ℕ} {q : MvPolynomial (Fin (r + 1)) A} (hN : q.totalDegree ≤ N) :
    (homogenize_by_variable o N q).IsHomogeneous N := by
  apply IsHomogeneous.sum
  intro j hj
  have h_power_eq : j ≤ N := le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hN
  have := ((isHomogeneous_X A o).pow (N - j)).mul (homogeneousComponent_isHomogeneous j q)
  rwa [one_mul, Nat.sub_add_cancel h_power_eq] at this

private theorem homogenize_eval_agrees {A E R : Type} [CommRing A] [CommRing E] [CommRing R]
    [Algebra E R] {r : ℕ} (φ : A →+* E) (o : Fin (r + 1)) (N : ℕ) (q : MvPolynomial (Fin (r + 1)) A)
    (x : Fin (r + 1) → R) (hx : x o = 1) :
    aeval x (map φ (homogenize_by_variable o N q)) = aeval x (map φ q) := by
  conv_rhs => rw [← sum_homogeneousComponent q]
  simp [homogenize_by_variable, map_sum, hx]

private theorem homogenize_coeff_is_original_coeff {A : Type} [CommRing A] {r : ℕ} (o : Fin (r + 1)) (N : ℕ)
    (q : MvPolynomial (Fin (r + 1)) A) (α : Fin (r + 1) →₀ ℕ) (j : ℕ) :
    (X o ^ (N - j) * homogeneousComponent j q).coeff α = 0 ∨
      ∃ β, (X o ^ (N - j) * homogeneousComponent j q).coeff α = q.coeff β := by
  classical
  rw [X_pow_eq_monomial, coeff_monomial_mul', coeff_homogeneousComponent]
  split_ifs
  · exact Or.inr ⟨_, one_mul _⟩
  · exact Or.inl (mul_zero _)
  · exact Or.inl rfl

private theorem homogenize_preserves_vandermonde {P : Type} {r : ℕ} (o : Fin (r + 1)) (N : ℕ) {M : ℕ}
    {q : MvPolynomial (Fin (r + 1)) (MvPolynomial P ℤ)} (hq : ∀ β, bounded_height_number_field_structure M (q.coeff β))
    (α : Fin (r + 1) →₀ ℕ) :
    bounded_height_number_field_structure (M + (q.totalDegree + 1)) ((homogenize_by_variable o N q).coeff α) := by
  rw [homogenize_by_variable, coeff_sum]
  have h := bounded_height_number_field_structure.finsum_x (g := M) (Finset.range (q.totalDegree + 1))
    (fun j => (X o ^ (N - j) * homogeneousComponent j q).coeff α) fun j _ => by
      rcases homogenize_coeff_is_original_coeff o N q α j with h | ⟨β, h⟩
      · rw [h]; exact height_zero_polynomial_l1_norm_height M
      · rw [h]; exact hq β
  rwa [Finset.card_range] at h

private theorem sum_alg_equiv_preserves_degree_bound {σ τ : Type} {g : ℕ} {R : MvPolynomial (σ ⊕ τ) ℤ}
    (hR : bounded_height_number_field_structure g R) :
    (sumAlgEquiv ℤ σ τ R).totalDegree ≤ g := by
  refine Finset.sup_le fun m hm => ?_
  obtain ⟨n, hn⟩ := MvPolynomial.ne_zero_iff.mp (mem_support_iff.mp hm)
  rw [size_bound_class.coefficient_norm_and_ball_containment.sumAlgEquiv_coeff_coeff_polynomial_l1_norm_height] at hn
  refine le_trans ?_ ((le_totalDegree (mem_support_iff.mpr hn)).trans hR.1)
  rw [size_bound_class.coefficient_norm_and_ball_containment.sum_elim_total_degree_add]
  exact Nat.le_add_right _ _

private theorem mv_poly_support_card_bound_height_and_support_cardinality_bounds {E : Type} [CommRing E] {r N : ℕ} {f : MvPolynomial (Fin (r + 1)) E}
    (hf : f.IsHomogeneous N) : f.support.card ≤ (N + 1) ^ (r + 1) := by
  classical
  have hsub : f.support ⊆ (Finset.univ : Finset (Fin (r + 1) → Fin (N + 1))).image
      fun v => Finsupp.equivFunOnFinite.symm fun i => (v i : ℕ) := by
    intro α hα
    refine Finset.mem_image.mpr ⟨fun i => ⟨α i, Nat.lt_succ_of_le ?_⟩, Finset.mem_univ _, ?_⟩
    · exact (monomial_le_degreeOf i hα).trans
        ((degreeOf_le_totalDegree f i).trans hf.totalDegree_le)
    · ext i; simp
  calc f.support.card ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_image_le
    _ = (N + 1) ^ (r + 1) := by simp

theorem schwarz_lemma_main_bounded_dependence_approximation {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (hT : derivation_height_bounds G) {E : Type} [Field E]
    [CharZero E] {r : ℕ} {P : Type} (W : P → E) {M : ℕ}
    (hW : ∀ i, bounded_algebraic_dependence M fun _ : Unit => W i)
    (U : Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ P) ℤ) (hU : ∀ l, bounded_height_number_field_structure M (U l))
    (hr : r + 1 ≤ M)
    {sequence_property_preservation : MvPolynomial P ℤ} (h_mul_vec_zero : bounded_height_number_field_structure M sequence_property_preservation) (hμ : aeval W sequence_property_preservation ≠ 0) (o : Fin (r + 1)) :
    ∃ (N : ℕ) (f : Fin (r + 1) → MvPolynomial (Fin (r + 1)) E) (V : Finset E),
      bounded_finset_derivation_height_main (G^[3] M) V ∧
      (∀ l α, (f l).coeff α ∈ V) ∧ (∀ l, (f l).IsHomogeneous N) ∧
      ∀ (R : Type) [CommRing R] [Algebra E R] (x : Fin (r + 1) → R), x o = 1 → ∀ l,
        aeval x (f l) = algebraMap E R (aeval W sequence_property_preservation)⁻¹ *
          aeval (Sum.elim x fun i => algebraMap E R (W i)) (U l) := by
  classical
  obtain ⟨m_le_g, h_lower_bound_5, h_lower_bound_7⟩ := monotone_growth_bound hG M
  have h_lift_5 : G M ≤ G^[3] M := (growth_hierarchy_axioms_holds G hG).2.2.2.1 1 3 M M (by norm_num) le_rfl
  have h_aeval_bound_2 : ∀ l, (sumAlgEquiv ℤ (Fin (r + 1)) P (U l)).totalDegree ≤ M := fun l =>
    sum_alg_equiv_preserves_degree_bound (hU l)
  obtain ⟨f, hfd⟩ : ∃ f : Fin (r + 1) → MvPolynomial (Fin (r + 1)) E, ∀ l, f l = C (aeval W sequence_property_preservation)⁻¹ *
      map (aeval (R := ℤ) W : MvPolynomial P ℤ →+* E)
        (homogenize_by_variable o M (sumAlgEquiv ℤ (Fin (r + 1)) P (U l))) :=
    ⟨_, fun _ => rfl⟩
  have hf : ∀ l, (f l).IsHomogeneous M := fun l => by
    rw [hfd]; exact ((homogenized_is_homogeneous_derivation_height_main o (h_aeval_bound_2 l)).map _).C_mul _
  have hcoeff : ∀ l α, bounded_algebraic_dependence (G^[3] M) fun _ : Unit => (f l).coeff α := by
    intro l α
    have hb : bounded_height_number_field_structure (G M) ((homogenize_by_variable o M (sumAlgEquiv ℤ (Fin (r + 1)) P (U l))).coeff α) :=
      (homogenize_preserves_vandermonde o M
        (fun β => size_bound_class.coefficient_norm_and_ball_containment.gheight_sumAlgEquiv_coeff (hU l) β) α).mono
        (by have := h_aeval_bound_2 l; omega)
    have boolean_component_weight : (f l).coeff α =
        aeval W ((homogenize_by_variable o M (sumAlgEquiv ℤ (Fin (r + 1)) P (U l))).coeff α) /
          aeval W sequence_property_preservation := by
      rw [hfd, coeff_C_mul, coeff_map, inv_mul_eq_div]
      rfl
    rw [boolean_component_weight]
    exact iterated_growth_rational_vandermonde hG hT W (fun i => (hW i).mono m_le_g) hb (h_mul_vec_zero.mono m_le_g) hμ
  refine ⟨M, f, insert 0 (Finset.univ.biUnion fun l => (f l).support.image fun α => (f l).coeff α),
    ⟨?_, ?_⟩, ?_, hf, ?_⟩
  · have house_pow_le_pow_house : (r + 1) * (M + 1) ^ (r + 1) + 1 ≤ (M + 1) ^ (M + 1) := by
      have h1 : 1 ≤ (M + 1) ^ M := Nat.one_le_pow _ _ (Nat.succ_pos M)
      have h2 : (M + 1) ^ (r + 1) ≤ (M + 1) ^ M := Nat.pow_le_pow_right (Nat.succ_pos M) hr
      calc (r + 1) * (M + 1) ^ (r + 1) + 1 ≤ M * (M + 1) ^ M + (M + 1) ^ M :=
            Nat.add_le_add (Nat.mul_le_mul hr h2) h1
        _ = (M + 1) ^ (M + 1) := by ring
    calc _ ≤ (Finset.univ.biUnion fun l => (f l).support.image fun α => (f l).coeff α).card + 1 :=
          Finset.card_insert_le _ _
      _ ≤ (∑ l : Fin (r + 1), ((f l).support.image fun α => (f l).coeff α).card) + 1 := by
          gcongr; exact Finset.card_biUnion_le
      _ ≤ (∑ _l : Fin (r + 1), (M + 1) ^ (r + 1)) + 1 := by
          gcongr with l; exact Finset.card_image_le.trans (mv_poly_support_card_bound_height_and_support_cardinality_bounds (hf l))
      _ = (r + 1) * (M + 1) ^ (r + 1) + 1 := by simp
      _ ≤ G^[3] M := house_pow_le_pow_house.trans (h_lower_bound_7.trans h_lift_5)
  · intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht
    · have h1 : 1 ≤ G^[3] M :=
        (Nat.lt_of_le_of_lt (Nat.zero_le M) ((growth_hierarchy_axioms_holds G hG).1 M)).trans_le h_lift_5
      exact ⟨X (), X_ne_zero (), (poly_variable_degree_bound ()).mono h1, by simp⟩
    · obtain ⟨l, -, hl⟩ := Finset.mem_biUnion.mp ht
      obtain ⟨α, -, rfl⟩ := Finset.mem_image.mp hl
      exact hcoeff l α
  · intro l α
    by_cases hα : α ∈ (f l).support
    · exact Finset.mem_insert_of_mem
        (Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ _, Finset.mem_image_of_mem _ hα⟩)
    · rw [notMem_support_iff.mp hα]
      exact Finset.mem_insert_self _ _
  · intro R _ _ x hx l
    rw [hfd, map_mul, aeval_C, homogenize_eval_agrees _ o M _ x hx,
      size_bound_class.coefficient_norm_and_ball_containment.aeval_sum_decomposition]
    rfl

end valuation_height_bounds_4.derivation_height_main.bounded_dependence_approximation
