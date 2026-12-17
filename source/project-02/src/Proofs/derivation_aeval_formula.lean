import Proofs.valuation_finitary_sum_properties

namespace bounded_height_framework.reduced_basis_valuation.counting_bound_axioms

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem derivative_aeval_polynomial {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] {K : IntermediateField Ω F}
    (a : Derivation ℤ F F) (e : F) (q : Polynomial K) :
    a (aeval e q) = aeval e (derivative q) * a e + q.sum (fun k c => e ^ k * a (c : F)) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, derivative_add, map_add, hp, hq, Polynomial.sum_add_index]
    · ring
    · intro i; simp
    · intro i c c'; simp [mul_add]
  | monomial n c =>
    rw [aeval_monomial, derivative_monomial, aeval_monomial,
      Polynomial.sum_monomial_index _ _ (by simp), Derivation.leibniz, Derivation.leibniz_pow]
    have hn : ((n : K) : F) = (n : F) := map_natCast (algebraMap K F) n
    simp only [IntermediateField.algebraMap_apply, smul_eq_mul, nsmul_eq_mul, IntermediateField.coe_mul, hn]
    ring

theorem instance_valuation_residue_field_approximation : local_implication_double_c := by
  intro all_evals_vanish h_iso lt_max_right bound_result_2 obtain_witness_3_2 hSE coproduct_pair_prop L Ω F _ _ _ _ _ b hb w z a hw hfin hc hz
  have : FiniteDimensional Ω⟮z⟯ F := hfin
  have log_height_rational_bound : ∀ r : Ω⟮z⟯, w (a r) ≤ w r := coproduct_pair_prop L Ω F b hb w z a hw hc hz
  have pred_trace : Transcendental Ω z := ((all_evals_vanish L Ω F b hb) w z hw).2.1
  obtain ⟨n, v, tendsto_v, v_eval_ratio_eq⟩ := bound_result_2 L Ω F b hb z pred_trace hfin
  obtain ⟨i0, kernel_preservation_bounded_height_polynomials_and_eigenform_exi⟩ := (v_eval_ratio_eq w).1 hw
  obtain ⟨r, e, h_deformation, h_witness_3⟩ := obtain_witness_3_2 L Ω F b hb z (Fin (n + 1)) v i0 hfin v_eval_ratio_eq
  have orthogonal_basis_2 : ∀ c : Fin r → Ω⟮z⟯, sup_valuation_family v (∑ i, c i • e i) = Finset.univ.sup fun i => w (c i : F) := by
    intro c
    rw [h_witness_3 c]
    simp only [Valuation.comap_apply, IntermediateField.algebraMap_apply, kernel_preservation_bounded_height_polynomials_and_eigenform_exi]
  have he1 : ∀ k, sup_valuation_family v (e k) = 1 := by
    intro k
    have h := orthogonal_basis_2 (Pi.single k 1)
    have hs : ∑ i, (Pi.single k (1 : Ω⟮z⟯) : Fin r → Ω⟮z⟯) i • e i = e k := by
      rw [Finset.sum_eq_single k]
      · simp
      · intro i _ hik; simp [hik]
      · simp
    rw [hs] at h
    rw [h]
    apply le_antisymm
    · apply Finset.sup_le
      intro i _
      by_cases hik : i = k
      · subst hik; simp
      · simp [hik]
    · have := Finset.le_sup (f := fun i => w ((Pi.single k (1 : Ω⟮z⟯) : Fin r → Ω⟮z⟯) i : F))
        (Finset.mem_univ k)
      simpa using this
  have h_bound_67 : ∀ f, w f ≤ sup_valuation_family v f := fun f => kernel_preservation_bounded_height_polynomials_and_eigenform_exi ▸ valuation_le_max_valuation_valuation_residue_field_approximation v f i0
  have hbound : ∀ C : ℝ≥0, 1 ≤ C → (∀ j, w (a (e j)) ≤ C) → ∀ f, w (a f) ≤ C * sup_valuation_family v f := by
    intro C spectrum_map_comp h_exists_10 f
    have hf : f ∈ Submodule.span Ω⟮z⟯ (Set.range e) := by rw [h_deformation]; exact Submodule.mem_top
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω⟮z⟯).1 hf
    rw [orthogonal_basis_2, map_sum]
    apply Valuation.map_sum_le
    intro k _
    have h_pair_elim : w (c k : F) ≤ Finset.univ.sup fun i => w (c i : F) :=
      Finset.le_sup (f := fun i => w (c i : F)) (Finset.mem_univ k)
    have h_div_le : w (e k) ≤ 1 := (h_bound_67 (e k)).trans (he1 k).le
    rw [Algebra.smul_def, IntermediateField.algebraMap_apply, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    apply Valuation.map_add_le
    · rw [map_mul, mul_comm C]
      exact mul_le_mul' h_pair_elim (h_exists_10 k)
    · rw [map_mul]
      calc w (e k) * w (a (c k : F)) ≤ 1 * w (c k : F) := mul_le_mul' h_div_le (log_height_rational_bound (c k))
        _ ≤ C * Finset.univ.sup fun i => w (c i : F) := by
          rw [one_mul]; exact h_pair_elim.trans (le_mul_of_one_le_left (by positivity) spectrum_map_comp)
  have cubic_diophantine_bound_for_helper_fn : ∀ j, w (a (e j)) ≤ 1 := by
    by_contra hcon
    simp only [not_forall, not_le] at hcon
    obtain ⟨aeval_ring_hom_transcendence_composite_result, hj1⟩ := hcon
    obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun j => w (a (e j))) ⟨aeval_ring_hom_transcendence_composite_result, Finset.mem_univ _⟩
    have upper_half_eq : 1 < w (a (e j)) := lt_of_lt_of_le hj1 (hj aeval_ring_hom_transcendence_composite_result (Finset.mem_univ _))
    have h_base_param_eq := hbound (w (a (e j))) upper_half_eq.le (fun k => hj k (Finset.mem_univ _))
    have h_e_s_in_j : ∀ i, v i (e j) ≤ 1 := fun i => (valuation_le_max_valuation_valuation_residue_field_approximation v (e j) i).trans (he1 j).le
    obtain ⟨q, hq⟩ := hSE L Ω F b hb z (Fin (n + 1)) v hfin v_eval_ratio_eq (e j) h_e_s_in_j
    obtain ⟨hqc, -, h_fourth_component_3⟩ := hq i0
    rw [kernel_preservation_bounded_height_polynomials_and_eigenform_exi] at hqc h_fourth_component_3
    have hsum : w (q.sum fun k c => e j ^ k * a (c : F)) ≤ 1 := by
      rw [Polynomial.sum_def]
      apply Valuation.map_sum_le
      intro k _
      rw [map_mul, map_pow]
      have w_ej_le_one : w (e j) ≤ 1 := kernel_preservation_bounded_height_polynomials_and_eigenform_exi ▸ h_e_s_in_j i0
      calc w (e j) ^ k * w (a (q.coeff k : F)) ≤ 1 * 1 :=
            mul_le_mul' (pow_le_one₀ (by positivity) w_ej_le_one) ((log_height_rational_bound _).trans (hqc k))
        _ = 1 := one_mul 1
    have log_bound_2 : w (aeval (e j) (derivative q) * a (e j)) = w (a (e j)) := by
      rw [map_mul, h_fourth_component_3, one_mul]
    have heq : w (a (aeval (e j) q)) = w (a (e j)) := by
      rw [derivative_aeval_polynomial, w.map_add_eq_of_lt_left (by rw [log_bound_2]; exact lt_of_le_of_lt hsum upper_half_eq), log_bound_2]
    have h_sup_lt_one : sup_valuation_family v (aeval (e j) q) < 1 := (max_valuation_lt_iff_all_lt one_pos).2 fun i => (hq i).2.1
    have h := h_base_param_eq (aeval (e j) q)
    rw [heq] at h
    exact absurd h (not_le.2 (mul_lt_of_lt_one_right (lt_trans one_pos upper_half_eq) h_sup_lt_one))
  have hsup : ∀ f, w (a f) ≤ sup_valuation_family v f := fun f => by
    simpa using hbound 1 le_rfl cubic_diophantine_bound_for_helper_fn f
  intro f
  by_cases hf : f = 0
  · simp [hf]
  have hwf : 0 < w f := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 hf)
  have omega1_relation : 0 < sup_valuation_family v f := lt_of_lt_of_le hwf (h_bound_67 f)
  have hs0 : 0 < w f / sup_valuation_family v f := div_pos hwf omega1_relation
  have hs1 : w f / sup_valuation_family v f ≤ 1 := div_le_one_of_le₀ (h_bound_67 f) (by positivity)
  have group_morphism_eq_of_hom_eq : ∀ i, derivation_extension_property_derivation_valuation_extension b (v i) := fun i =>
    (h_iso L Ω F b hb (v i) z ((v_eval_ratio_eq (v i)).2 ⟨i, rfl⟩)).2.2 inferInstance
  obtain ⟨u, hu⟩ := lt_max_right L Ω F b hb (Fin (n + 1)) v tendsto_v group_morphism_eq_of_hom_eq (fun i => if i = i0 then 1 else 0)
    (w f / sup_valuation_family v f) hs0
  have hu0 : w (u - 1) < 1 := by
    have := hu i0
    simp only [kernel_preservation_bounded_height_polynomials_and_eigenform_exi, ↓reduceIte] at this
    exact lt_of_lt_of_le this hs1
  have hwu : w u = 1 := by
    have := Valuation.map_eq_of_sub_lt w (x := 1) (y := u) (by rw [map_one]; exact hu0)
    rwa [map_one] at this
  have pointwise_eq_hyp : ∀ i, i ≠ i0 → v i u < w f / sup_valuation_family v f := by
    intro i hi
    have := hu i
    simpa [hi] using this
  have transcendence_basis_implies_intermediate_field_generation : sup_valuation_family v u ≤ 1 := max_valuation_le_iff_all_le.2 fun i => by
    by_cases hi : i = i0
    · rw [hi, kernel_preservation_bounded_height_polynomials_and_eigenform_exi, hwu]
    · exact (pointwise_eq_hyp i hi).le.trans hs1
  have s_prime_u_ne_zero : sup_valuation_family v (u * f) ≤ w f := max_valuation_le_iff_all_le.2 fun i => by
    by_cases hi : i = i0
    · rw [hi, kernel_preservation_bounded_height_polynomials_and_eigenform_exi, map_mul, hwu, one_mul]
    · rw [map_mul]
      calc v i u * v i f ≤ (w f / sup_valuation_family v f) * sup_valuation_family v f := mul_le_mul' (pointwise_eq_hyp i hi).le (valuation_le_max_valuation_valuation_residue_field_approximation v f i)
        _ = w f := div_mul_cancel₀ _ (ne_of_gt omega1_relation)
  have v_le_bound_expr : u * a f = a (u * f) - f * a u := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring
  have h1 : w (a (u * f)) ≤ w f := (hsup _).trans s_prime_u_ne_zero
  have h2 : w (f * a u) ≤ w f := by
    rw [map_mul]; exact mul_le_of_le_one_right (by positivity) ((hsup u).trans transcendence_basis_implies_intermediate_field_generation)
  calc w (a f) = w (u * a f) := by rw [map_mul, hwu, one_mul]
    _ = w (a (u * f) - f * a u) := by rw [v_le_bound_expr]
    _ ≤ max (w (a (u * f))) (w (f * a u)) := Valuation.map_sub _ _ _
    _ ≤ w f := max_le h1 h2

end bounded_height_framework.reduced_basis_valuation.counting_bound_axioms
