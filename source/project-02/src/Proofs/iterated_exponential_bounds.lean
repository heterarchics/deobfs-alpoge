import Proofs.hypothesis_implication_chain_2
import Proofs.poly_coefficient_norms

noncomputable section

open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

namespace bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.zeta_function_structure
open integral_covering_and_lifting

private theorem tower_exponent_is_monotone : Monotone ex := fun a b h =>
  (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))

private theorem ex_bound_n_le_ex_n (a : ℕ) : a ≤ ex a :=
  (Nat.le_add_right a 2).trans (Nat.le_self_pow (by omega) _)

private theorem le_iterated_ex_hahn_series_coefficients_and_embeddings_3 (k a : ℕ) : a ≤ ex^[k] a := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply']; exact ih.trans (ex_bound_n_le_ex_n _)

private theorem iterated_ex_monotone_pair_hahn_series_coefficients_and_embeddings_3 {k k' a a' : ℕ} (hk : k ≤ k') (ha : a ≤ a') : ex^[k] a ≤ ex^[k'] a' := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Function.iterate_add_apply]
  exact (tower_exponent_is_monotone.iterate k ha).trans (tower_exponent_is_monotone.iterate k (le_iterated_ex_hahn_series_coefficients_and_embeddings_3 d a'))

private theorem two_sided_bound_hahn_series_coefficients_and_embeddings (g n : ℕ) :
    tower_exponential_bound_integral_covering_and_lifting g * (4 * g + 1) ^ (n * n) ≤ iterated_exponential_bound_resolution_approximation_system g n ∧ tower_exponential_bound_integral_covering_and_lifting g + n * n * 2 ≤ iterated_exponential_bound_resolution_approximation_system g n := by
  set m := tower_exponential_bound_integral_covering_and_lifting (g + n) with hm
  have hg : tower_exponential_bound_integral_covering_and_lifting g ≤ m := iterated_ex_monotone_pair_hahn_series_coefficients_and_embeddings_3 (tower_exponent_is_monotone.iterate 9 (Nat.le_add_right g n)) (Nat.le_add_right g n)
  have hn : g + n ≤ m := le_iterated_ex_hahn_series_coefficients_and_embeddings_3 _ _
  set Z := ex m with morphism_evaluation_at_points
  have hsq : (m + 2) ^ 2 ≤ Z := Nat.pow_le_pow_right (by omega) (by omega)
  have h4 : 4 * m + 1 ≤ Z := by nlinarith
  have hmm : m * m ≤ Z := by nlinarith
  have witt_map_eq_2 : m ≤ Z := by nlinarith
  have jac_det_field : 1 ≤ Z := by omega
  have h_sq_le_3 : (Z + 2) ^ 2 ≤ ex Z := Nat.pow_le_pow_right (by omega) (by omega)
  have iterated_exp_eq : iterated_exponential_bound_resolution_approximation_system g n = ex (ex Z) := rfl
  have h_ex_le_ex_ex : ex Z ≤ ex (ex Z) := ex_bound_n_le_ex_n _
  refine ⟨?_, ?_⟩
  · rw [iterated_exp_eq]
    refine le_trans ?_ h_ex_le_ex_ex
    calc tower_exponential_bound_integral_covering_and_lifting g * (4 * g + 1) ^ (n * n) ≤ Z * Z ^ Z := by
          apply Nat.mul_le_mul (hg.trans witt_map_eq_2)
          calc (4 * g + 1) ^ (n * n) ≤ Z ^ (n * n) := Nat.pow_le_pow_left (by omega) _
            _ ≤ Z ^ Z := Nat.pow_le_pow_right jac_det_field (by nlinarith)
      _ = Z ^ (Z + 1) := by ring
      _ ≤ (Z + 2) ^ (Z + 2) := (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
  · rw [iterated_exp_eq]
    refine le_trans ?_ h_ex_le_ex_ex
    have : n * n ≤ m * m := Nat.mul_le_mul (by omega) (by omega)
    nlinarith


section Bounds
variable {σ : Type}

private theorem poly_degree_monotone_algebraic_independence_bounding {a b : ℕ} {P : MvPolynomial σ ℤ} (h : a ≤ b) (hP : bounded_height_number_field_structure a P) : bounded_height_number_field_structure b P :=
  (bounded_poly_closure_properties_holds σ σ a b P P).1 h hP

private theorem zero_polynomial_satisfies_property (a : ℕ) : bounded_height_number_field_structure a (0 : MvPolynomial σ ℤ) :=
  (bounded_poly_closure_properties_holds σ σ a a 0 0).2.1

private theorem variable_difference (i i' : σ) : bounded_height_number_field_structure 2 (X i - X i' : MvPolynomial σ ℤ) := by
  have h := bounded_poly_closure_properties_holds σ σ 1 1 (X i) (-X i')
  rw [sub_eq_add_neg]
  exact h.2.2.2.2.2.1 (h.2.2.1 i) ((bounded_poly_closure_properties_holds σ σ 1 1 (X i') 0).2.2.2.2.1 (h.2.2.1 i'))

private theorem height_rename_injective_number_field_approximation_and_witt_vectors {τ : Type} {a : ℕ} {P : MvPolynomial σ ℤ} (hP : bounded_height_number_field_structure a P) (f : σ → τ) :
    bounded_height_number_field_structure a (rename f P) :=
  (bounded_poly_closure_properties_holds σ τ a a P P).2.2.2.2.2.2.2.2.2.1 hP f

private theorem valuation_mul_ball_containment_transcendence {a b : ℕ} {P Q : MvPolynomial σ ℤ} (hP : bounded_height_number_field_structure a P) (hQ : bounded_height_number_field_structure b Q) :
    bounded_height_number_field_structure (a + b) (P * Q) :=
  (bounded_poly_closure_properties_holds σ σ a b P Q).2.2.2.2.2.2.1 hP hQ

private theorem height_finset_prod_number_field_approximation_and_witt_vectors {ι : Type} {a : ℕ} (s : Finset ι) (f : ι → MvPolynomial σ ℤ)
    (h : ∀ i ∈ s, bounded_height_number_field_structure a (f i)) : bounded_height_number_field_structure (s.card * a) (∏ i ∈ s, f i) :=
  ((bounded_poly_closure_properties_holds σ ι a a 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f h).2

end Bounds

private theorem pairwise_separation_product_nonzero {L : Type} [Field L] {n k : ℕ} (x : Fin n → ℕ → L) :
    (∃ c : Fin n → Fin n → Fin (k + 1), ∏ q ∈ Finset.univ.filter (fun q : Fin n × Fin n => q.1 < q.2),
      (x q.1 ((c q.1 q.2).1 + 1) - x q.2 ((c q.1 q.2).1 + 1)) ≠ 0) ↔
      ∀ i i', i < i' → ∃ j : Fin (k + 1), x i (j.1 + 1) ≠ x i' (j.1 + 1) := by
  classical
  constructor
  · rintro ⟨c, hc⟩ i i' h
    exact ⟨c i i', sub_ne_zero.1 (Finset.prod_ne_zero_iff.1 hc (i, i') (by simp [h]))⟩
  · intro h
    refine ⟨fun i i' => if hi : i < i' then (h i i' hi).choose else 0, Finset.prod_ne_zero_iff.2 fun q hq => ?_⟩
    have hq' : q.1 < q.2 := (Finset.mem_filter.1 hq).2
    simp only [hq', ↓reduceDIte]
    exact sub_ne_zero.2 (h _ _ hq').choose_spec

private theorem determinant_injective_iff_coordinate_separation (main_hypothesis_bundle_assembled : core_hypotheses_bundle) (embedding_structure_valuation_independence_properties : embedding_structure_sieve_bilinear_intersection_axioms) {R L : Type} [CommRing R] [Field L]
    {g n : ℕ} (D : extended_curve_data R g n) (hD : D.good_hypotheses) (ρ : R →+* L) :
    Function.Injective (D.map ρ).val ↔
      ∀ i i', i < i' → ∃ j : Fin (4 * g + 1), ρ (D.val i (j.1 + 1)) ≠ ρ (D.val i' (j.1 + 1)) := by
  constructor
  · intro hinj i i' hii'
    by_contra cubic_diophantine_bound_for_helper_fn
    push Not at cubic_diophantine_bound_for_helper_fn
    have hC : (D.tostep_function_structure_matrix_step_filtration_foundations.map ρ).good_hypotheses :=
      ((main_hypothesis_bundle_assembled.cells.height_with_iff.ring_span_char R g D.tostep_function_structure_matrix_step_filtration_foundations hD.1).2.2.2.2.2.1 L ρ).1
    have hp : ∀ i, is_cone_point (D.tostep_function_structure_matrix_step_filtration_foundations.map ρ) (ρ ∘ D.val i) := fun i =>
      (((embedding_structure_valuation_independence_properties R g D.tostep_function_structure_matrix_step_filtration_foundations hD.1).2 (D.val i) (hD.2 i)).2.2.2.2.1 L ρ).1
    have heq := ((embedding_structure_valuation_independence_properties L g _ hC).2 _ (hp i)).2.2.1 (ρ ∘ D.val i') (hp i') fun j hj => by
      obtain ⟨h1, h2⟩ := Set.mem_Icc.1 hj
      have := cubic_diophantine_bound_for_helper_fn ⟨j - 1, by omega⟩
      rw [show j - 1 + 1 = j by omega] at this
      exact this.symm
    exact hii'.ne (hinj heq.symm)
  · intro h i i' heq
    by_contra kernel_nonzero
    rcases lt_or_gt_of_ne kernel_nonzero with hlt | hlt
    · obtain ⟨j, hj⟩ := h i i' hlt
      exact hj (congrFun heq (j.1 + 1))
    · obtain ⟨j, hj⟩ := h i' i hlt
      exact hj (congrFun heq (j.1 + 1)).symm

private theorem extend_exists_iff {α β γ : Type} [Zero γ] (e : α ↪ β) (f : α → γ) (φ : γ → Prop) (h0 : ¬ φ 0) :
    (∃ b, φ (Function.extend e f 0 b)) ↔ ∃ a, φ (f a) := by
  classical
  constructor
  · rintro ⟨b, hb⟩
    by_cases h : ∃ a, e a = b
    · obtain ⟨a, rfl⟩ := h
      exact ⟨a, by rwa [e.injective.extend_apply] at hb⟩
    · rw [Function.extend_apply' _ _ _ h] at hb
      exact absurd hb h0
  · rintro ⟨a, ha⟩
    exact ⟨e a, by rwa [e.injective.extend_apply]⟩


theorem implication_a_b_to_k_main : implication_a_b_to_k := by
  intro main_hypothesis_bundle_assembled embedding_structure_valuation_independence_properties g n N S co hg hS co_intertwining hrange
  classical
  set B := integral_covering_and_lifting.full_index_range g
  let fin_to_nat_int : Fin B.card → ℕ × ℤ := fun k => (B.equivFin.symm k : ℕ × ℤ)
  have co_diag_zero : Function.Injective fin_to_nat_int := Subtype.val_injective.comp B.equivFin.symm.injective
  have range_eq_b_2 : Set.range fin_to_nat_int = B := by
    ext p
    exact ⟨fun ⟨k, hk⟩ => hk ▸ (B.equivFin.symm k).2, fun hp => ⟨B.equivFin ⟨p, hp⟩, by simp [fin_to_nat_int]⟩⟩
  obtain ⟨δ₀, hδ₀, discr_bound_2⟩ := main_hypothesis_bundle_assembled.discr g B.card S fin_to_nat_int hg hS co_diag_zero range_eq_b_2
  have hmem : ∀ p ∈ full_index_range g n, ∃ k, co k = p := fun p hp => by
    rw [← Finset.mem_coe, ← hrange] at hp
    exact hp
  have inl_in_full_range : ∀ k, (Sum.inl (fin_to_nat_int k) : index_type_resolution_approximation_system n) ∈ full_index_range g n := fun k =>
    Finset.inl_mem_disjSum.2 (B.equivFin.symm k).2
  let index_map_7 : Fin B.card → Fin N := fun k => (hmem _ (inl_in_full_range k)).choose
  have co_eq_inl : ∀ k, co (index_map_7 k) = Sum.inl (fin_to_nat_int k) := fun k => (hmem _ (inl_in_full_range k)).choose_spec
  have height_product_bound_height_invariance_and_dependence : ∀ (i : Fin n) (j : Fin (4 * g + 1)), (Sum.inr (i, j.1 + 1) : index_type_resolution_approximation_system n) ∈ full_index_range g n := fun i j => by
    simp only [full_index_range, Finset.inr_mem_disjSum, Finset.mem_product, Finset.mem_univ, Finset.mem_Icc, true_and]
    omega
  let idx₁ : Fin n → Fin (4 * g + 1) → Fin N := fun i j => (hmem _ (height_product_bound_height_invariance_and_dependence i j)).choose
  have h_co_idx_mapping : ∀ i j, co (idx₁ i j) = Sum.inr (i, j.1 + 1) := fun i j => (hmem _ (height_product_bound_height_invariance_and_dependence i j)).choose_spec
  let P : Finset (Fin n × Fin n) := Finset.univ.filter fun q => q.1 < q.2
  let twisted_derivative : Fin (tower_exponential_bound_integral_covering_and_lifting g) × (Fin n → Fin n → Fin (4 * g + 1)) → MvPolynomial (Fin N) ℤ := fun t =>
    rename index_map_7 (δ₀ t.1) * ∏ q ∈ P, (X (idx₁ q.1 (t.2 q.1 q.2)) - X (idx₁ q.2 (t.2 q.1 q.2)))
  obtain ⟨h_factorization_11, hsize⟩ := two_sided_bound_hahn_series_coefficients_and_embeddings g n
  have hcard : Fintype.card (Fin (tower_exponential_bound_integral_covering_and_lifting g) × (Fin n → Fin n → Fin (4 * g + 1))) ≤ iterated_exponential_bound_resolution_approximation_system g n := by
    simpa [Fintype.card_prod, Fintype.card_fun, ← pow_mul] using h_factorization_11
  let e := (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb hcard)
  refine ⟨Function.extend e twisted_derivative 0, fun l => ?_, ?_⟩
  · by_cases h : ∃ t, e t = l
    · obtain ⟨t, rfl⟩ := h
      rw [e.injective.extend_apply]
      have hP : P.card ≤ n * n := (Finset.card_filter_le _ _).trans (by simp)
      exact poly_degree_monotone_algebraic_independence_bounding (by omega) (valuation_mul_ball_containment_transcendence (height_rename_injective_number_field_approximation_and_witt_vectors (hδ₀ t.1) index_map_7)
        (height_finset_prod_number_field_approximation_and_witt_vectors P _ fun q _ => variable_difference _ _))
    · rw [Function.extend_apply' _ _ _ h]
      exact zero_polynomial_satisfies_property _
  · intro R _ D hunit hvalid hnormal hr_intro L _ _ ρ
    have h_separation_3 : (∃ l, ρ (aeval (D.pad_with_one fin_to_nat_int) (δ₀ l)) ≠ 0) ↔ IsIntegrallyClosed (D.tostep_function_structure_matrix_step_filtration_foundations.map ρ).ring :=
      discr_bound_2 R D.tostep_function_structure_matrix_step_filtration_foundations hunit hvalid.1 hnormal hr_intro L ρ
    have heval : ∀ t, ρ (aeval (D.indicator_map ∘ co) (twisted_derivative t)) = ρ (aeval (D.pad_with_one fin_to_nat_int) (δ₀ t.1)) *
        ∏ q ∈ P, (ρ (D.val q.1 ((t.2 q.1 q.2).1 + 1)) - ρ (D.val q.2 ((t.2 q.1 q.2).1 + 1))) := fun t => by
      have h₀ : (D.indicator_map ∘ co) ∘ index_map_7 = D.pad_with_one fin_to_nat_int := funext fun k => by
        simp [co_eq_inl, extended_curve_data.indicator_map, step_function_structure_matrix_step_filtration_foundations.pad_with_one]
      simp only [twisted_derivative, map_mul, map_prod, map_sub, aeval_rename, aeval_X, h₀, Function.comp_apply, h_co_idx_mapping]
      rfl
    show (∃ l, ρ (aeval (D.indicator_map ∘ co) (Function.extend e twisted_derivative 0 l)) ≠ 0) ↔
      IsIntegrallyClosed (D.tostep_function_structure_matrix_step_filtration_foundations.map ρ).ring ∧ Function.Injective (D.map ρ).val
    refine (extend_exists_iff e twisted_derivative (fun P => ρ (aeval (D.indicator_map ∘ co) P) ≠ 0) (by simp)).trans ?_
    rw [determinant_injective_iff_coordinate_separation main_hypothesis_bundle_assembled embedding_structure_valuation_independence_properties D hvalid ρ]
    refine Iff.trans ?_ (and_congr h_separation_3 (pairwise_separation_product_nonzero (k := 4 * g) fun i j => ρ (D.val i j)))
    simp only [heval, Prod.exists, mul_ne_zero_iff]
    exact ⟨fun ⟨l, c, h₁, h₂⟩ => ⟨⟨l, h₁⟩, c, h₂⟩, fun ⟨⟨l, h₁⟩, c, h₂⟩ => ⟨l, c, h₁, h₂⟩⟩

end bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.zeta_function_structure
