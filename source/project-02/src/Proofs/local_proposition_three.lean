import Proofs.valuation_determinant_bounds

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.Loc

open Module reduced_basis_valuation Val
open scoped NNReal Classical

theorem local_proposition_3_holds : local_triple_implication_base_change := by
  intro T hI hm L Ω F _ _ _ _ _ _ t₀ hB X b S M hM E c C I sp p hE hc hs hM'
  have hC := T.extended_scheme_structure_instance.def_X
  refine ⟨fun β => ?_, fun e a ha => ?_⟩
  · refine congrArg₂ (· / ·) ?_ (congrArg X.D (hs.sum_map_inl_x β))
    by_cases h : β ∈ S.count_in_N
    · exact ((if_pos ((hs.nodes.1 β).mpr h)).trans (hs.sum_map_inl_x β)).trans (if_pos h).symm
    · exact (if_neg (mt (hs.nodes.1 β).mp h)).trans (if_neg h).symm
  have n1 := (hE _ e.2).1
  have shift_two_2 := (hs.nodes.1 _).mpr n1
  obtain ⟨-, -, aeval_ring_hom_transcendence_composite_result, j_cusp_form_discriminant_decay, h_main_implication, -⟩ := hI L Ω F t₀ hB X b _ _ hM' (S.sum_map_inl_x C e.1)
  have op : I.extend_system.H_dominates_image (S.sum_map_inl_x C e.1) = S.inject_extended_element C e none := I.head e
  have coefficient_true_branch := (hc e).max_distance.2 n1
  have tuple_x : b.1 (c e.1) ≠ 0 := (zero_le.trans_lt coefficient_true_branch).ne'
  have c0 : c e.1 ≠ 0 := (map_ne_zero _).mp tuple_x
  have c1 : algebraMap Ω F (c e.1) ≠ 0 := (map_ne_zero _).mpr c0
  have x0 : M.par e.1 ≠ 0 := fun h => by simpa [h] using (T.loc.coord L Ω F t₀ hB X b S M hM e.1).2.2.1
  have one_point_to_k : (M.extend_model_from_indexed_family I sp p).par (S.sum_map_inl_x C e.1) = M.par e.1 := hs.sum_map_inl_x _
  have one_point_to_pair_snd : (M.extend_model_from_indexed_family I sp p).par (I.extend_system.H_dominates_image (S.sum_map_inl_x C e.1)) = algebraMap Ω F (c e.1) / M.par e.1 := by
    rw [op]
    exact (hs.inf e).trans (by rw [(hc e).coord, inv_div])
  have psi_beta : (M.extend_model_from_indexed_family I sp p).v (I.extend_system.H_dominates_image (S.sum_map_inl_x C e.1)).1 = (C e).m := by rw [op]; rfl
  have sub : ∀ a ∈ M.computable_with_exp_bound e.1, a ∈ (M.extend_model_from_indexed_family I sp p).ring hC (S.sum_map_inl_x C e.1) := fun a h =>
    ⟨fun x hx => h.1 x ((hs.cut e none x).mp (op ▸ (M.extend_model_from_indexed_family I sp p).over_iff_conjugation_over.mpr hx)).1, h.2.1,
      psi_beta ▸ (hc e).mid.2 a h⟩
  have cs : ∀ e₀, b.1 e₀ ≤ b.1 (c e.1) → algebraMap Ω F (e₀ / c e.1) ∈ (M.extend_model_from_indexed_family I sp p).ring hC (S.sum_map_inl_x C e.1) :=
    fun e₀ h => (M.extend_model_from_indexed_family I sp p).alg_map_mem_valuation_ideal hC hM'.tocompatible_valuation_axioms _ (by
      rw [map_div₀]
      exact div_le_one_of_le₀ h zero_le)
  have up : ∀ a, par_span_condition M e.1 a → par_span_condition (M.extend_model_from_indexed_family I sp p) (S.sum_map_inl_x C e.1) a := by
    rintro _ ⟨u, hu, v, frame_derivative_formula, rfl⟩
    obtain ⟨d, -, -, d2⟩ := (hM.par e.1).2.2 n1
    have d3 := congrArg (M.v (S.H_dominates_image e.1).1) d2
    rw [map_mul, (T.loc.coord L Ω F t₀ hB X b S M hM _).2.2.1, mul_one, hM.ext] at d3
    refine ⟨u, sub u hu, _, mul_mem (cs d (d3 ▸ coefficient_true_branch.le)) (sub v frame_derivative_formula), ?_⟩
    rw [one_point_to_k, one_point_to_pair_snd, map_div₀, ← d2]
    field_simp
  obtain ⟨l, l1, q_times_H1_times_exp_le_H1_pi⟩ := hm L Ω F t₀ hB X b _ _ hM' _ shift_two_2
  have norm_ratio_bound_special : ∀ e₀, b.1 e₀ ≤ 1 → (par_span_condition (M.extend_model_from_indexed_family I sp p) (S.sum_map_inl_x C e.1) (algebraMap Ω F e₀) ↔ b.1 e₀ ≤ b.1 (c e.1)) :=
    fun e₀ h => by
    have := (hc e).mid.1.val_quotient_sub_eq_max c0 0
    rw [map_zero, sub_zero, map_zero, max_eq_left zero_le] at this
    rw [(q_times_H1_times_exp_le_H1_pi _ ((M.extend_model_from_indexed_family I sp p).alg_map_mem_valuation_ideal hC hM'.tocompatible_valuation_axioms _ h)).2, one_point_to_k, psi_beta, this, Algebra.algebraMap_eq_smul_one,
      map_smul, l1, smul_eq_mul, mul_one]
  constructor
  · intro h
    obtain ⟨e₀, h0, u, hu, v, frame_derivative_formula, e1⟩ := (T.loc.split L Ω F t₀ hB X b S M hM e.1).2 a ha
    have h2 : par_span_condition M e.1 (a - algebraMap Ω F e₀) := ⟨u, hu, v, frame_derivative_formula, by rw [e1]; ring⟩
    refine ⟨e₀, (norm_ratio_bound_special e₀ h0).mp ?_, h2⟩
    convert aeval_ring_hom_transcendence_composite_result _ _ h (j_cusp_form_discriminant_decay _ (neg_mem (one_mem ((M.extend_model_from_indexed_family I sp p).ring hC _))) _ (up _ h2)) using 1
    ring
  · rintro ⟨e₀, h0, h⟩
    simpa using aeval_ring_hom_transcendence_composite_result _ _ (up _ h) ((norm_ratio_bound_special e₀ (h0.trans (hc e).max_distance.1.le)).mpr h0)

end bounded_height_framework.scheme_height_bounds.Loc
