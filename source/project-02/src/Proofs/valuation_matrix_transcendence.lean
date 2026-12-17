import Proofs.frame_approximation_bounds
import Proofs.master_hypothesis_validity

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.main_arithmetic_geometry_results

open Module reduced_basis_valuation Val Loc
open scoped NNReal Classical

namespace alias_basic_axioms_prop

variable {k : Type} [Field k] (v : Valuation k ℝ≥0) {r : ℕ}

theorem valuation_dot_product_le_one {a w : Fin r → k} {s : ℝ≥0} (ha : ∀ j, v (a j) ≤ 1) (hw : ∀ j, v (w j) ≤ s) :
    v (∑ j, a j * w j) ≤ s :=
  v.map_sum_le fun j _ => by
    rw [map_mul]
    exact (mul_le_mul' (ha j) (hw j)).trans (one_mul s).le

theorem borel_step (w : Fin r → k) (c : k) (hc : v c ≤ 1) (hw : ∀ j, v (w j) ≤ 1) :
    ∃ δ : Matrix (Fin r) (Fin r) k, (∀ i j, v (δ i j) ≤ 1) ∧ v c ≤ v δ.det ∧ ∀ i, v (∑ j, δ i j * w j) ≤ v c := by
  have one (i j : Fin r) : v ((1 : Matrix (Fin r) (Fin r) k) i j) ≤ 1 := by
    rw [Matrix.one_apply]
    split_ifs <;> simp
  by_cases h : ∀ j, w j = 0
  · exact ⟨1, one, by simpa using hc, fun i => by simp [h]⟩
  obtain ⟨j₁, h₁⟩ := not_forall.mp h
  obtain ⟨m, -, hm⟩ := Finset.exists_max_image Finset.univ (fun j => v (w j)) ⟨j₁, Finset.mem_univ _⟩
  have m0 : v (w m) ≠ 0 := fun e => h₁ (v.zero_iff.mp (le_zero_iff.mp (e ▸ hm j₁ (Finset.mem_univ _))))
  have m1 : w m ≠ 0 := v.ne_zero_iff.mp m0
  refine ⟨Matrix.updateCol 1 m fun i => if i = m then c else -(w i / w m), fun i j => ?_, ?_, fun i => ?_⟩
  · rw [Matrix.updateCol_apply]
    split_ifs
    · exact hc
    · rw [v.map_neg, map_div₀]
      exact div_le_one_of_le₀ (hm i (Finset.mem_univ _)) zero_le
    · exact one i j
  · rw [← Matrix.cramer_apply, Matrix.cramer_one]
    simp
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m), Matrix.updateCol_self,
      Finset.sum_congr rfl (g := fun j => if i = j then w j else 0) fun j hj => by
        rw [Matrix.updateCol_ne (Finset.ne_of_mem_erase hj), Matrix.one_apply, ite_mul, one_mul, zero_mul],
      Finset.sum_ite_eq]
    by_cases e : i = m
    · subst e
      simpa using mul_le_of_le_one_right zero_le (hw i)
    · simp [e, m1]

theorem kernel {ι : Type} (E : Finset ι) (w : ι → Fin r → k) (c : ι → k) (hc : ∀ β ∈ E, v (c β) ≤ 1)
    (hw : ∀ β ∈ E, ∀ j, v (w β j) ≤ 1) : ∃ γ : Matrix (Fin r) (Fin r) k, (∀ i j, v (γ i j) ≤ 1) ∧
      ∏ β ∈ E, v (c β) ≤ v γ.det ∧ ∀ β ∈ E, ∀ i, v (∑ j, γ i j * w β j) ≤ v (c β) := by
  induction E using Finset.induction_on with
  | empty =>
    obtain ⟨δ, h1, h2, -⟩ := borel_step v (0 : Fin r → k) 1 (by simp) (by simp)
    exact ⟨δ, h1, by simpa using h2, by simp⟩
  | insert β E hβ ih =>
    obtain ⟨γ, g1, g2, galois_factor_multiplicative⟩ := ih (fun a h => hc a (Finset.mem_insert_of_mem h))
      fun a h => hw a (Finset.mem_insert_of_mem h)
    obtain ⟨δ, d1, d2, d3⟩ := borel_step v (fun i => ∑ j, γ i j * w β j) (c β) (hc β (Finset.mem_insert_self ..))
      fun i => valuation_dot_product_le_one v (g1 i) (hw β (Finset.mem_insert_self ..))
    have e (a i) : ∑ j, (δ * γ) i j * w a j = ∑ l, δ i l * ∑ j, γ l j * w a j := by
      simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    refine ⟨δ * γ, fun i j => valuation_dot_product_le_one v (d1 i) fun l => g1 l j, ?_, fun a ha i => ?_⟩
    · rw [Finset.prod_insert hβ, Matrix.det_mul, map_mul]
      exact mul_le_mul' d2 g2
    · rw [e]
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact d3 i
      · exact valuation_dot_product_le_one v (d1 i) (galois_factor_multiplicative a ha)

theorem subset_sum_bound_valuation_matrix_construction_bounds {L : Type} [Field L] (S : galois_frame_structure L) (hS : S.degree_parity_condition) (f : S.dependent_pair_type → ℝ)
    (hf : ∀ β ∈ S.count_in_N, 0 < f β ∧ f (S.H_dominates_image β) = f β) (E : Finset S.dependent_pair_type) (hE : E ⊆ S.two_element_finset) :
    ∑ β ∈ E, f β ≤ (∑ β ∈ S.count_in_N, f β) / 2 := by
  have h1 (β) (h : β ∈ E) : β ∈ S.count_in_N ∧ 0 < S.d β.1 := Finset.mem_filter.mp (hE h)
  have hd : Disjoint E (E.image S.H_dominates_image) := Finset.disjoint_left.mpr fun β h h' => by
    obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp h'
    exact (h1 γ hγ).2.ne' ((hS.2 γ (h1 γ hγ).1).mpr (h1 _ h).2)
  have h2 : ∑ β ∈ E ∪ E.image S.H_dominates_image, f β ≤ ∑ β ∈ S.count_in_N, f β := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun β h => ?_) fun β h _ => (hf β h).1.le
    rcases Finset.mem_union.mp h with h | h
    · exact (h1 β h).1
    · obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp h
      exact S.action_membership_equiv.mpr (h1 γ hγ).1
  rw [Finset.sum_union hd, Finset.sum_image fun _ _ _ _ h => S.conjugation_injective h,
    Finset.sum_congr rfl (f := fun β => f (S.H_dominates_image β)) fun β h => (hf β (h1 β h).1).2] at h2
  linarith

theorem h_vanishes_on_U (T : hypotheses) (hb : local_graded_module_axiom) (hm : valuation_zero_splitting) (hs : noncontracting_embedding) (hp : Span) : index_type_resolution_approximation_system := by
  intro L Ω F _ _ _ _ _ _ t hB hg C b r e η hη he hon
  obtain ⟨S, M, E, μ, hM, hE, hμ⟩ := hs L Ω F t hB C.X b hg (η / (2 * r + 1)) (by positivity)
  have hn (β) (h : β ∈ E) : β ∈ S.count_in_N := (Finset.mem_filter.mp (hE.pair_to_index.1 h)).1
  have hball (a : Fin r → Ω) (ha : ∀ j, b.1 (a j) ≤ 1) : ∑ j, a j • e j ∈ bounded_degree_set C.X b.1 32 :=
    ⟨he ▸ Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩),
      (hon a).trans_le (Finset.sup_le fun j _ => ha j)⟩
  have hO := (hb L Ω F t hB C.X b S M hM.pre 32).1
  have hlen (β) (h : β ∈ S.count_in_N) : 0 < M.edge_length β ∧ M.edge_length (S.H_dominates_image β) = M.edge_length β :=
    (T.loc.coord L Ω F t hB C.X b S M hM.pre β).2.2.2 h
  choose! l _ hl using hm L Ω F t hB C.X b S M hM.pre
  choose c hc using fun β : S.dependent_pair_type => hM.group (S.H_dominates_image β).1 (M.par β)
  have c0 (β) (h : β ∈ E) : b.1 (c β) ≠ 0 := fun e => by
    have := (hlen β (hn β h)).1
    rw [reduction_problem_data.edge_length, hc, e] at this
    simp [neg_log] at this
  obtain ⟨γ, g1, g2, galois_factor_multiplicative⟩ := kernel b.1 E (fun β j => l β (e j * M.gen C.X β ^ 32)) c
    (fun β _ => hc β ▸ (hM.par β).1.2.2) fun β h j => by
      have h1 : e j ∈ bounded_degree_set C.X b.1 32 := by
        simpa [Pi.single_apply] using hball (Pi.single j 1) fun i => by
          rw [Pi.single_apply]
          split_ifs <;> simp
      have h2 := (hl β (hn β h) _ ((hO _).mp h1 β)).1
      have h3 := b.1.map_add_le h2.le (b.b_algebraMap_le_one (M.ev β (e j * M.gen C.X β ^ 32)))
      rwa [sub_add_cancel] at h3
  have p0 : ∏ β ∈ E, b.1 (c β) ≠ 0 := Finset.prod_ne_zero_iff.mpr c0
  have h_gamma_nonneg : b.1 γ.det ≠ 0 := fun e => p0 (le_zero_iff.mp (e ▸ g2))
  have mu_is_nonzero : b.1 μ ≠ 0 := b.1.ne_zero_iff.mpr hE.small.1
  refine ⟨μ ^ 2 • γ, ?_, ?_, fun i => ?_⟩
  · rw [Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hE.small.1)) (b.1.ne_zero_iff.mp h_gamma_nonneg)
  · have h1 : neg_log (b.1 γ.det) ≤ ∑ β ∈ E, M.edge_length β := by
      refine (valuation_antitone_reduced_basis_valuation_2 (pos_iff_ne_zero.mpr p0) g2).trans_eq ?_
      rw [valuation_finset_prod_reduced_basis_valuation _ _ c0]
      exact Finset.sum_congr rfl fun β _ => by rw [reduction_problem_data.edge_length, hc]
    have h2 := subset_sum_bound_valuation_matrix_construction_bounds S hE.degree_parity_cond M.edge_length hlen E hE.pair_to_index.1
    have h3 : 0 < neg_log (b.1 μ) := (valuation_pos_iff_lt_one_reduced_basis_valuation mu_is_nonzero).mpr hE.small.2
    rw [le_div_iff₀ (by positivity)] at hμ
    rw [Matrix.det_smul, map_mul, map_pow, map_pow, log_mul_nonneg (pow_ne_zero _ (pow_ne_zero _ mu_is_nonzero)) h_gamma_nonneg, log_pow_nonneg, log_pow_nonneg,
      (T.extended_scheme_structure_instance.delta_lacunary_formula L Ω F t hB hg C).2.1 b S M hM hE.degree_parity_cond, reduction_problem_data.sum_phi, Fintype.card_fin]
    push_cast
    nlinarith
  · have := hp L Ω F t hB hg C.X b S M hM E μ hE _ (hball (γ i) (g1 i)) fun β h => by
      refine (hl β (hn β h) _ ((hO _).mp (hball (γ i) (g1 i)) β)).2.mpr ?_
      rw [hc, Finset.sum_mul, map_sum]
      simpa only [smul_mul_assoc, map_smul, smul_eq_mul] using galois_factor_multiplicative β h i
    simpa only [Finset.smul_sum, smul_smul, Matrix.smul_apply, smul_eq_mul] using this

end alias_basic_axioms_prop

theorem index (T : hypotheses) : index_type_resolution_approximation_system :=
  have rational_smallness_equivalence_holds := loc_main_result_localization_main_results_2 T
  have ideal := local_main_theorem_instance T
  have h_combined_condition := local_prop_imp_chain_b_holds T rational_smallness_equivalence_holds ideal (local_instance_implies_double_covering T ideal) (local_prop_imp_single_c_holds T)
  have h_loc_approx := is_localization_main_results T
  have h_nonvanishing_6 := local_quadratic_form_section_restated T
  have derivations_from_lift_and_D := local_prop_imp_triple_b_holds T h_loc_approx h_nonvanishing_6 (localization_main_result T h_loc_approx h_nonvanishing_6)
  have triangular_ramp_function := loc_instance_or_proof T rational_smallness_equivalence_holds ideal (diophantine_implies_local_division_localization_main_results T ideal) (loc_prop_6_holds T rational_smallness_equivalence_holds ideal)
  have pick := loc_main_result T rational_smallness_equivalence_holds h_combined_condition (loc_instance_localization_main_results_2 T valuation_nonvanishing_inner_product rational_smallness_equivalence_holds ideal h_combined_condition derivations_from_lift_and_D)
  alias_basic_axioms_prop.h_vanishes_on_U T rational_smallness_equivalence_holds (local_prop_double_a_instance T ideal) (hypothesis_chain_prop_seven T (local_prop_implication_single_result T) (loc_prop_1_holds T (local_prop_implies_single_g T.loc.skel)))
    (loc_main_theorem_instance T rational_smallness_equivalence_holds ideal pick (local_main_result T rational_smallness_equivalence_holds ideal triangular_ramp_function) (local_property_main_result T rational_smallness_equivalence_holds ideal))

end bounded_height_framework.scheme_height_bounds.main_arithmetic_geometry_results
