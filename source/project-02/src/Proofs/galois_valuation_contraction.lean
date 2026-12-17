import Proofs.valuation_finitary_sum_properties

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.counting_bound_axioms

open Module Polynomial IntermediateField
open scoped NNReal Classical

section Local

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {b : Valuation Ω ℝ≥0}

theorem ring_hom_approximation_element (hb : rank_one_valuation_extension L b) (γ : Ω →+* Ω) (hγ : ∀ a, b a = b (γ a))
    (hL : ∀ l : L, γ (algebraMap L Ω l) = algebraMap L Ω l) {c : Ω} (hc : b c ≤ 1) : b (γ c - c) < 1 := by
  obtain ⟨l, hl⟩ := hb.residue c hc
  have h1 : γ c - c = γ (c - algebraMap L Ω l) - (c - algebraMap L Ω l) := by
    rw [map_sub, hL]; ring
  rw [h1]
  exact b.map_sub_lt (by rwa [← hγ]) hl

theorem polynomial_coefficient_val_invariant_under_map (hK : gauss_valuation_axioms L b) (γ : Ω →+* Ω) (hγ : ∀ a, b a = b (γ a)) (p : Polynomial Ω) :
    gauss_valuation_poly b (p.map γ) = gauss_valuation_poly b p := by
  apply le_antisymm
  · obtain ⟨k, hk⟩ := hK.is_match_at (p.map γ)
    rw [hk, coeff_map, ← hγ]
    exact hK.coeff p k
  · obtain ⟨k, hk⟩ := hK.is_match_at p
    rw [hk, hγ, ← coeff_map]
    exact hK.coeff _ k

theorem polynomial_approximation_under_ring_hom (hb : rank_one_valuation_extension L b) (hK : gauss_valuation_axioms L b) (γ : Ω →+* Ω) (hγ : ∀ a, b a = b (γ a))
    (hL : ∀ l : L, γ (algebraMap L Ω l) = algebraMap L Ω l) {p : Polynomial Ω} (hp : gauss_valuation_poly b p ≤ 1) :
    gauss_valuation_poly b (p.map γ - p) < 1 := by
  obtain ⟨k, hk⟩ := hK.is_match_at (p.map γ - p)
  rw [hk, coeff_sub, coeff_map]
  exact ring_hom_approximation_element hb γ hγ hL ((hK.coeff p k).trans hp)

end Local

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {t : Ω}

theorem rho_commutes_with_polynomial_evaluation (C : derivation_interpolation_data L F t) (γ : Ω ≃ₐ[C.N.1] Ω) (p : Polynomial Ω) :
    C.ρ γ (aeval C.X.x p) = aeval C.X.x (p.map (γ : Ω →+* Ω)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, Polynomial.map_add, hp, hq]
  | monomial n a => simp [aeval_monomial, C.aeval_intertwining, C.fix]

theorem rho_fixes_base_field_embedding (C : derivation_interpolation_data L F t) (γ : Ω ≃ₐ[C.N.1] Ω) (l : L) :
    γ (algebraMap L Ω l) = algebraMap L Ω l := by
  have hy : algebraMap L Ω l ∈ L⟮t⟯ := IntermediateField.algebraMap_mem _ l
  have hz : algebraMap L Ω l ∈ C.N.1 := C.N.1.algebraMap_mem (⟨algebraMap L Ω l, hy⟩ : L⟮t⟯)
  exact γ.commutes (⟨algebraMap L Ω l, hz⟩ : C.N.1)

theorem finite_intersection_of_good_properties
    (h_witness_52 : ∀ p q : ring_hom_data L t → Prop, generic_valuation_property p → generic_valuation_property q → generic_valuation_property fun b => p b ∧ q b) :
    ∀ (n : ℕ) (p : Fin n → ring_hom_data L t → Prop), (∀ j, generic_valuation_property (p j)) → generic_valuation_property fun b => ∀ j, p j b
  | 0, _, _ => ⟨1, one_ne_zero, fun _ _ j => j.elim0⟩
  | n + 1, p, h => by
    obtain ⟨a, ha, H⟩ := h_witness_52 _ _ (h 0) (finite_intersection_of_good_properties h_witness_52 n (fun j => p j.succ) fun j => h j.succ)
    exact ⟨a, ha, fun b hb => Fin.forall_fin_succ.2 (H b hb)⟩


theorem approximation_valuation_bound {b : Valuation Ω ℝ≥0} (hb : rank_one_valuation_extension L b) (hK : gauss_valuation_axioms L b) (C : derivation_interpolation_data L F t)
    (γ : Ω ≃ₐ[C.N.1] Ω) (hγ : ∀ a, b a = b (γ a)) {w : Valuation F ℝ≥0}
    (hw : ∀ p, w (aeval C.X.x p) = gauss_valuation_poly b p) {c : F} {p q : Polynomial Ω} (hq : gauss_valuation_poly b q = 1) (hp : gauss_valuation_poly b p ≤ 1)
    (cq_ne_zero : c * aeval C.X.x q = aeval C.X.x p) : w (C.ρ γ c - c) < 1 := by
  have hL : ∀ l : L, (γ : Ω →+* Ω) (algebraMap L Ω l) = algebraMap L Ω l := rho_fixes_base_field_embedding C γ
  have hγ' : ∀ a, b a = b ((γ : Ω →+* Ω) a) := hγ
  have hρ : C.ρ γ c * aeval C.X.x (q.map (γ : Ω →+* Ω)) = aeval C.X.x (p.map (γ : Ω →+* Ω)) := by
    rw [← rho_commutes_with_polynomial_evaluation, ← rho_commutes_with_polynomial_evaluation, ← map_mul, cq_ne_zero]
  have hq' : w (aeval C.X.x (q.map (γ : Ω →+* Ω))) = 1 := by
    rw [hw, polynomial_coefficient_val_invariant_under_map hK _ hγ', hq]
  have h_teichmuller_mem : w (C.ρ γ c) ≤ 1 := by
    have h1 := congrArg w hρ
    rw [map_mul, hq', mul_one, hw, polynomial_coefficient_val_invariant_under_map hK _ hγ'] at h1
    rw [h1]
    exact hp
  have fiber_product_construction : (C.ρ γ c - c) * aeval C.X.x q =
      aeval C.X.x (p.map (γ : Ω →+* Ω) - p) - C.ρ γ c * aeval C.X.x (q.map (γ : Ω →+* Ω) - q) := by
    simp only [map_sub]
    linear_combination hρ - cq_ne_zero
  have hlt : w ((C.ρ γ c - c) * aeval C.X.x q) < 1 := by
    rw [fiber_product_construction]
    apply w.map_sub_lt
    · rw [hw]
      exact polynomial_approximation_under_ring_hom hb hK _ hγ' hL hp
    · rw [map_mul, hw]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (by positivity) h_teichmuller_mem)
        (polynomial_approximation_under_ring_hom hb hK _ hγ' hL hq.le)
  rwa [map_mul, hw, hq, mul_one] at hlt

theorem main_result_112 : galois_action_contraction_statement := by
  intro hC hA hPL all_evals_vanish bound_result_2 submatrix_inv_mul_eq_id h_surj_9 rep_zero_witness hAI hAF L Ω F _ _ _ _ _ _ t ht C
  have hML := hA.mean L Ω t ht
  have hnc : ∀ c : Ω, C.X.x ≠ algebraMap Ω F c := by
    intro c h
    have h1 := C.X.hD
    rw [h, Derivation.map_algebraMap] at h1
    exact zero_ne_one h1
  have hfd : FiniteDimensional Ω⟮C.X.x⟯ F := (hC.derivation_negativity_degree Ω F C.X.x hnc).1
  have : CharZero Ω := alg_closed_char_zero_with_transcendental_ext.char_zero_k (k := Ω) (F := F)
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap Ω F).injective
  have : CharZero Ω⟮C.X.x⟯ := inferInstance
  have pred_trace : Transcendental Ω C.X.x := not_in_base_field_implies_transcendental hnc
  let e := Module.finBasis Ω⟮C.X.x⟯ F
  let d := (Algebra.traceForm Ω⟮C.X.x⟯ F).dualBasis (traceForm_nondegenerate Ω⟮C.X.x⟯ F) e
  choose nilpotent_triple log_abs_ideal_bound using fun i => C.cont (d i)
  obtain ⟨a0, ha0, H⟩ := finite_intersection_of_good_properties hML.both _
    (fun i b => (∀ γ : Ω ≃ₐ[C.N.1] Ω, b.row_op_closed_property γ b → ∀ a ∈ (nilpotent_triple i).1, γ a = a) ∧
      (∀ w, valuation_subring_condition_Frame b.1 w C.X.x → w (d i) ≤ 1) ∧ (∀ w, valuation_subring_condition_Frame b.1 w C.X.x → w (e i) ≤ 1))
    fun i => hML.both _ _ (hAF L Ω t ht C.N (nilpotent_triple i))
      (hML.both _ _ (hAI L Ω F t ht _ _ hnc) (hAI L Ω F t ht _ _ hnc))
  refine ⟨a0, ha0, fun b hb γ hγ f hf w hw => ?_⟩
  have H' := H b hb
  have le_valuation_subring : rank_one_valuation_extension L b.1 := h_surj_9 L Ω t ht b
  have hK : gauss_valuation_axioms L b.1 := hPL L Ω b.1 le_valuation_subring
  obtain ⟨n, v, -, frame_derivative_formula⟩ := bound_result_2 L Ω F b.1 le_valuation_subring C.X.x pred_trace hfd
  obtain ⟨j, rfl⟩ := (frame_derivative_formula w).1 hw
  have h_v_maps_to_a : ∀ j', valuation_subring_condition_Frame b.1 (v j') C.X.x := fun j' => (frame_derivative_formula (v j')).2 ⟨j', rfl⟩
  have hc : ∀ i, v j (Algebra.trace Ω⟮C.X.x⟯ F (f * e i) : F) ≤ 1 := fun i =>
    (submatrix_inv_mul_eq_id L Ω F b.1 le_valuation_subring C.X.x (Fin (n + 1)) v frame_derivative_formula (f * e i)
      (fun j' => by rw [map_mul]; exact mul_le_one' (hf _ (h_v_maps_to_a j')) ((H' i).2.2 _ (h_v_maps_to_a j'))) j).1
  have exp_nilpotent_intertiner : f = ∑ i, (Algebra.trace Ω⟮C.X.x⟯ F (f * e i) : F) * d i := by
    conv_lhs => rw [← d.sum_repr f]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [LinearMap.BilinForm.dualBasis_repr_apply, Algebra.traceForm_apply, Algebra.smul_def]
    rfl
  have field_application := all_evals_vanish L Ω F b.1 le_valuation_subring (v j) C.X.x hw
  rw [exp_nilpotent_intertiner, map_sum, ← Finset.sum_sub_distrib]
  refine Valuation.map_sum_lt _ one_ne_zero fun i _ => ?_
  rw [map_mul, log_abs_ideal_bound i γ ((H' i).1 γ hγ), ← sub_mul, map_mul]
  obtain ⟨p, q, hq, hpq⟩ := field_application.2.2 Unit fun _ => Algebra.trace Ω⟮C.X.x⟯ F (f * e i)
  have hp : gauss_valuation_poly b.1 (p ()) ≤ 1 := (hpq ()).1 ▸ hc i
  exact (mul_le_of_le_one_right (by positivity) ((H' i).2.1 _ hw)).trans_lt
    (approximation_valuation_bound le_valuation_subring hK C γ hγ field_application.1 hq hp (hpq ()).2)

end bounded_height_framework.reduced_basis_valuation.counting_bound_axioms
