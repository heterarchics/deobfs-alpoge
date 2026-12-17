import Proofs.valuation_finitary_sum_properties

namespace bounded_height_framework.reduced_basis_valuation.counting_bound_axioms

open Module Polynomial IntermediateField
open scoped NNReal Classical

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]
  {b : Valuation Ω ℝ≥0} {S : galois_frame_structure L} {V : valuation_reduction_data_reduced_basis_valuation F S} {r : ℕ} {e : Fin r → F}

omit [Algebra L Ω] in
theorem bounded_linear_combination_le_one (he : orthogonal_basis b (sup_valuation_family V.v) e) {c : Fin r → Ω} (hc : ∀ j, b (c j) ≤ 1) (i : S.ι) :
    V.v i (∑ j, c j • e j) ≤ 1 := by
  have h1 : V.v i (∑ j, c j • e j) ≤ sup_valuation_family V.v (∑ j, c j • e j) :=
    Finset.le_sup (f := fun k => V.v k (∑ j, c j • e j)) (Finset.mem_univ i)
  rw [he c] at h1
  exact h1.trans (Finset.sup_le fun j _ => hc j)

theorem red_map_sum_linearity (hk : V.main_prop_structure b) (hb : rank_one_valuation_extension L b) (he : orthogonal_basis b (sup_valuation_family V.v) e) (l : Fin r → L)
    (i : S.ι) : V.red i (∑ j, algebraMap L Ω (l j) • e j) = ∑ j, l j • V.red i (e j) := by
  have he1 : ∀ j, V.v i (e j) ≤ 1 := fun j =>
    (Finset.le_sup (f := fun k => V.v k (e j)) (Finset.mem_univ i)).trans (he.apply j).le
  rw [hk.sum i (Fin r) Finset.univ _ fun j _ => by
    rw [hk.smul]; exact (mul_le_mul' (hb.sum_log_terms_bounded _) (he1 j)).trans_eq (one_mul 1)]
  exact Finset.sum_congr rfl fun j _ => hk.valuation_smul_module i _ (l j) _ (by simp) (he1 j)

theorem submodule_rank_bound_conditional_valuation_residue_field_approximation_2 : submodule_rank_bound_conditional_valuation_residue_field_approximation_3 := by
  intro hK L Ω F _ _ _ _ _ _ b S V hb hV W U hW hU hint
  have hk : V.main_prop_structure b := hK L Ω F b S V hb hV
  obtain ⟨r, e, hs, he⟩ := hW
  have hfin : finrank Ω W = r := has_orthogonal_basis.finrank_eq_span_dim he hs
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ i j, V.v i (e j) ≤ 1 := fun i j =>
    (Finset.le_sup (f := fun k => V.v k (e j)) (Finset.mem_univ i)).trans (he.apply j).le
  let y : Fin r → ∀ i, S.K i := fun j i => V.red i (e j)
  have hyU : ∀ j, y j ∈ U := fun j =>
    hint (e j) (hs ▸ Submodule.subset_span ⟨j, rfl⟩) fun i => homogeneous_form_eval_diophantine_approximation_main_2 i j
  have hli : LinearIndependent L y := by
    rw [Fintype.linearIndependent_iff]
    intro g hg ring_int_embedding
    by_contra hj
    have h_main_bound_4 : ∀ i, V.red i (∑ j, algebraMap L Ω (g j) • e j) = 0 := by
      intro i
      rw [red_map_sum_linearity hk hb he g i]
      have := congrFun hg i
      simpa [y, Finset.sum_apply] using this
    have hlt : ∀ i, V.v i (∑ j, algebraMap L Ω (g j) • e j) < 1 := fun i =>
      (hV.extend_valuation_zero i _ (bounded_linear_combination_le_one he (fun j => hb.sum_log_terms_bounded _) i)).1 (h_main_bound_4 i)
    have hsup : sup_valuation_family V.v (∑ j, algebraMap L Ω (g j) • e j) < 1 :=
      (Finset.sup_lt_iff zero_lt_one).2 fun i _ => hlt i
    have house_one_le_one_house_function_and_theta_polynomials : 1 ≤ Finset.univ.sup fun j => b (algebraMap L Ω (g j)) := by
      have h1 := Finset.le_sup (f := fun j => b (algebraMap L Ω (g j))) (Finset.mem_univ ring_int_embedding)
      rwa [hb.const (g ring_int_embedding) hj] at h1
    rw [he] at hsup
    exact absurd hsup (not_lt.2 house_one_le_one_house_function_and_theta_polynomials)
  let y' : Fin r → U := fun j => ⟨y j, hyU j⟩
  have h_ring_extension : LinearIndependent L y' := LinearIndependent.of_comp U.subtype hli
  have hle : r ≤ finrank L U := by simpa using h_ring_extension.fintype_card_le_finrank
  refine ⟨hfin ▸ hle, fun hdim z hz => ?_⟩
  have htop : Submodule.span L (Set.range y') = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card h_ring_extension, Fintype.card_fin]; omega)
  have hmem : (⟨z, hz⟩ : U) ∈ Submodule.span L (Set.range y') := htop ▸ Submodule.mem_top
  obtain ⟨l, hl⟩ := (Submodule.mem_span_range_iff_exists_fun L).1 hmem
  refine ⟨∑ j, algebraMap L Ω (l j) • e j, ?_, fun i => ⟨bounded_linear_combination_le_one he (fun j => hb.sum_log_terms_bounded _) i, ?_⟩⟩
  · rw [← hs]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · rw [red_map_sum_linearity hk hb he l i]
    have := congrArg (fun q : U => (q : ∀ i, S.K i) i) hl
    simpa [y', y, Finset.sum_apply] using this

end bounded_height_framework.reduced_basis_valuation.counting_bound_axioms
