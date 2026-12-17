import Proofs.valuation_approximation_property
import Proofs.valuation_subring_comap_2

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds

open Module reduced_basis_valuation IntermediateField main_theorems_and_valuation_conditions
open scoped NNReal Classical Matrix

namespace involution_valuation_bounds

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

omit [Algebra L Ω] in
theorem module_map_invariance {S : galois_frame_structure L} (M : reduction_problem_data Ω F S) (β : S.dependent_pair_type) : M.computable_with_exp_bound (S.H_dominates_image β) = M.computable_with_exp_bound β := by
  ext a
  simp only [reduction_problem_data.computable_with_exp_bound, reduction_problem_data.Over, S.involution_is_identity]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨fun x hx => h1 x hx.symm, h3, h2⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨fun x hx => h1 x hx.symm, h3, h2⟩

theorem mem_onepoint_image_iff {S : galois_frame_structure L} (β : S.dependent_pair_type) : β ∈ S.count_in_N ↔ S.H_dominates_image β ≠ β := by
  simp [galois_frame_structure.count_in_N]

theorem action_membership_equiv {S : galois_frame_structure L} {β : S.dependent_pair_type} (h : β ∈ S.count_in_N) : S.H_dominates_image β ∈ S.count_in_N := by
  rw [mem_onepoint_image_iff] at h ⊢
  intro e
  rw [S.involution_is_identity] at e
  exact h e.symm

omit [Algebra L Ω] in
theorem valuation_quotient_membership_involution_valuation_bounds [alg_closed_char_zero_with_transcendental_ext Ω F] (hC : conjecture_bundle_reduced_basis_valuation) {S : galois_frame_structure L} {M : reduction_problem_data Ω F S} {β : S.dependent_pair_type} {c : Ω}
    {q : F} (hp : M.par β ∈ M.computable_with_exp_bound β) (hp' : M.par (S.H_dominates_image β) ∈ M.computable_with_exp_bound β)
    (hc : M.par β * M.par (S.H_dominates_image β) = algebraMap Ω F c) (hc0 : c ≠ 0) (frame_derivative_formula : M.v β.1 (M.par β) = 1)
    (hv' : M.v (S.H_dominates_image β).1 (M.par (S.H_dominates_image β)) = 1) (h1 : q * M.par β ∈ M.computable_with_exp_bound β)
    (h2 : q * M.par (S.H_dominates_image β) ∈ M.computable_with_exp_bound β) : q ∈ M.computable_with_exp_bound β := by
  have hpq : M.par β * M.par (S.H_dominates_image β) ≠ 0 := by
    rw [hc]
    exact (map_ne_zero _).2 hc0
  have hpne : M.par β ≠ 0 := left_ne_zero_of_mul hpq
  have h_par_nonzero_3 : M.par (S.H_dominates_image β) ≠ 0 := right_ne_zero_of_mul hpq
  refine ⟨fun x hx => ?_, ?_, ?_⟩
  · by_cases hq : q = 0
    · exact Or.inl hq
    have e := hC.valuation_log_index_multiplicative_height_valuation_decompositio Ω F x _ _ hpne h_par_nonzero_3
    rw [hc, hC.trivial_on_base Ω F x c hc0] at e
    have a1 := (hp.1 x hx).resolve_left hpne
    have a2 := (hp'.1 x hx).resolve_left h_par_nonzero_3
    have e2 := hC.valuation_log_index_multiplicative_height_valuation_decompositio Ω F x q (M.par β) hq hpne
    have a3 := (h1.1 x hx).resolve_left (mul_ne_zero hq hpne)
    exact Or.inr (by omega)
  · have h := h1.2.1
    rwa [map_mul, frame_derivative_formula, mul_one] at h
  · have h := h2.2.2
    rwa [map_mul, hv', mul_one] at h

theorem field_element_identity {K : Type} [Field K] {G G' A A' B B' p p' g l σ : K} (hG : G ≠ 0) (hp : p ≠ 0)
    (hp' : p' ≠ 0) (hg : g ≠ 0) (h1 : σ = G * (A * (p / g) + A' * (p' / -g)))
    (h2 : σ = G' * (B * (p' / -g) + B' * (p / g))) :
    (G' * (B * (p' / -g) * (l + g / (p * p')) + B' * (p / g) * l) -
        G * (A * (p / g) * l + A' * (p' / -g) * (l + g / (p * p')))) / G = (A' - G' / G * B) / p ∧
      (A' - G' / G * B) / p * p = A' - G' / G * B ∧ (A' - G' / G * B) / p * p' = A - G' / G * B' := by
  have e : G * (A * p - A' * p') = G' * (B' * p - B * p') := by
    have h := h1.symm.trans h2
    field_simp at h
    linear_combination h
  refine ⟨?_, ?_, ?_⟩
  · field_simp
    linear_combination (-(l * p)) * e
  · field_simp
  · field_simp
    linear_combination (-1 : K) * e

def degree_zero_divisor {ρ : ℕ} {S : galois_frame_structure L} (X : Frame Ω F) (M : reduction_problem_data Ω F S) (P : Finset S.dependent_pair_type)
    (lam : S.dependent_pair_type → Fin ρ → F) (G a a' : S.dependent_pair_type → F) (j : Fin ρ) (β : S.dependent_pair_type) : F :=
  G β * (a β * (par_or_unit M P β / M.gen X β) * lam β j +
    a' β * (par_or_unit M P (S.H_dominates_image β) / M.gen X (S.H_dominates_image β)) * lam (S.H_dominates_image β) j)

omit [Algebra L Ω] in
theorem valuation_bound_by_weight_involution_valuation_bounds {S : galois_frame_structure L} {M : reduction_problem_data Ω F S} {G : S.dependent_pair_type → F} (hG : gauss_valuation_nondegeneracy M G) (β : S.dependent_pair_type) :
    M.v β.1 (G β) ≤ gauss_valuation_supremum M G β.1 :=
  le_ciSup (f := fun P => M.v β.1 (G ⟨β.1, P⟩))
    ⟨M.v β.1 (G β), by rintro _ ⟨P', rfl⟩; exact (hG.size β.1 P' β.2).le⟩ β.2

end involution_valuation_bounds

open involution_valuation_bounds in
theorem hyperelliptic_coefficient_decomposition_implication : prop_implication_a_extended_scheme_cofinal_bounds_2 := by
  intro k valuation_extension_property_via_adjoin L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE b S M P w₀ io hP hA f lam hF n G hG σ a a' hσ
  have hpre := hP.model.pre
  have hC := k.def_X
  have h_cond_3 := k.loc.coord L Ω F t hB E.X b S M hpre
  have obtain_witness_3_2 := k.loc.cond_reduced_basis_2 L Ω F t hB E.X b S M hpre
  have h_q_2 := k.loc.eval_term L Ω F t hB E.X b S M hpre
  have hSp := k.loc.split L Ω F t hB E.X b S M hpre
  have hgen : ∀ β, M.gen E.X β ≠ 0 := fun β h0 => by
    have h := (h_q_2 β).2.1
    simp [reduction_problem_data.minimal_bound_implies_main, h0] at h
  have h_intro_vars : tree_data_validity M G ∅ :=
    ⟨fun β _ h => by simp at h, fun i hi => by simp at hi, fun i _ => by have := hG.deg i; omega⟩
  have hxx : ∀ β, M.v β.1 (par_or_unit M P β) ≤ 1 := fun β => by
    unfold par_or_unit
    split_ifs
    · exact (hpre.par β).1.2.1
    · simp
  have hxo : ∀ β, M.v β.1 (par_or_unit M P (S.H_dominates_image β)) ≤ 1 := fun β => by
    unfold par_or_unit
    split_ifs
    · have h := (hpre.par (S.H_dominates_image β)).1.2.2
      rwa [S.involution_is_identity] at h
    · simp
  have key : ∀ j, ∃ φ : F, ∀ β, (φ - degree_zero_divisor E.X M P lam G a a' j β) / G β ∈ M.computable_with_exp_bound β := by
    intro j
    refine valuation_extension_property_via_adjoin.approximation_existence_with_valuation_bound L Ω F t hB E.X b S M hpre G ∅ hG.eval_term h_intro_vars (degree_zero_divisor E.X M P lam G a a' j) ?_ ?_ ?_
    ·
      intro β
      obtain ⟨height_bound_witness_2, h_sigma_result_2, sigma_fixes_beta⟩ := hσ β
      obtain ⟨h_ball_open, h_dominates_image_witness, h_sigma_result⟩ := hσ (S.H_dominates_image β)
      rw [S.involution_is_identity] at h_sigma_result
      rw [module_map_invariance] at h_ball_open h_dominates_image_witness
      obtain ⟨R, hR⟩ := (hSp β).1
      have valuation_ring_char : ∀ z, z ∈ M.computable_with_exp_bound β ↔ z ∈ R := fun z => by rw [← hR]; rfl
      have h_level_relation := hF.iterated_99_composition β j
      unfold degree_zero_divisor
      rw [S.involution_is_identity]
      by_cases hc : (β ∈ P ∨ S.H_dominates_image β ∈ P) ∧ j = io β
      · rw [ite_eq_left hc] at h_level_relation
        have hn : β ∈ S.count_in_N := hc.1.elim (fun h => hP.sub h) fun h => by
          have h' := action_membership_equiv (hP.sub h)
          rwa [S.involution_is_identity] at h'
        have hx : par_or_unit M P β = M.par β := ite_eq_left hc.1
        have hy : par_or_unit M P (S.H_dominates_image β) = M.par (S.H_dominates_image β) := ite_eq_left (by rw [S.involution_is_identity]; exact hc.1.symm)
        obtain ⟨c, hc0, -, hpp⟩ := (hpre.par β).2.2 hn
        have hpq : M.par β * M.par (S.H_dominates_image β) ≠ 0 := by rw [hpp]; exact (map_ne_zero _).2 hc0
        rw [hx, hy, (obtain_witness_3_2 β hn).1] at sigma_fixes_beta h_sigma_result
        obtain ⟨e1, e2, eval_one_neg_three_sum_twelve⟩ := field_element_identity (l := lam β j) (hG.eval_term.ne β) (left_ne_zero_of_mul hpq)
          (right_ne_zero_of_mul hpq) (hgen β) sigma_fixes_beta h_sigma_result
        rw [h_level_relation, hx, hy, (obtain_witness_3_2 β hn).1, e1]
        have hu : G (S.H_dominates_image β) / G β ∈ R := (valuation_ring_char _).1 (hG.eval_term.H_dominates_image β)
        refine valuation_quotient_membership_involution_valuation_bounds hC (hpre.par β).1 (by rw [← module_map_invariance]; exact (hpre.par (S.H_dominates_image β)).1) hpp hc0
          (h_cond_3 β).2.2.1 (h_cond_3 (S.H_dominates_image β)).2.2.1 ?_ ?_
        · rw [e2, valuation_ring_char]
          exact R.sub_mem ((valuation_ring_char _).1 h_sigma_result_2) (R.mul_mem hu ((valuation_ring_char _).1 h_ball_open))
        · rw [eval_one_neg_three_sum_twelve, valuation_ring_char]
          exact R.sub_mem ((valuation_ring_char _).1 height_bound_witness_2) (R.mul_mem hu ((valuation_ring_char _).1 h_dominates_image_witness))
      · rw [ite_eq_right hc, add_zero] at h_level_relation
        rw [h_level_relation]
        have e : G (S.H_dominates_image β) * (a (S.H_dominates_image β) * (par_or_unit M P (S.H_dominates_image β) / M.gen E.X (S.H_dominates_image β)) * lam β j +
            a' (S.H_dominates_image β) * (par_or_unit M P β / M.gen E.X β) * lam β j) -
            G β * (a β * (par_or_unit M P β / M.gen E.X β) * lam β j +
              a' β * (par_or_unit M P (S.H_dominates_image β) / M.gen E.X (S.H_dominates_image β)) * lam β j) = 0 := by
          linear_combination lam β j * sigma_fixes_beta - lam β j * h_sigma_result
        rw [e, zero_div, valuation_ring_char]
        exact R.zero_mem
    ·
      have second : ∀ β, M.v β.1 (par_or_unit M P (S.H_dominates_image β) * ((lam (S.H_dominates_image β) j - f j) / M.gen E.X (S.H_dominates_image β))) ≤ 1 := by
        intro β
        by_cases hn : β ∈ S.count_in_N
        · have h_level_relation := hF.iterated_99_composition β j
          rw [(obtain_witness_3_2 β hn).1]
          by_cases hc : (β ∈ P ∨ S.H_dominates_image β ∈ P) ∧ j = io β
          · rw [ite_eq_left hc] at h_level_relation
            have hy : par_or_unit M P (S.H_dominates_image β) = M.par (S.H_dominates_image β) := ite_eq_left (by rw [S.involution_is_identity]; exact hc.1.symm)
            obtain ⟨c, hc0, -, hpp⟩ := (hpre.par β).2.2 hn
            have hpq : M.par β * M.par (S.H_dominates_image β) ≠ 0 := by rw [hpp]; exact (map_ne_zero _).2 hc0
            have hp := left_ne_zero_of_mul hpq
            have hp' := right_ne_zero_of_mul hpq
            have hg := hgen β
            have e : par_or_unit M P (S.H_dominates_image β) * ((lam (S.H_dominates_image β) j - f j) / -M.gen E.X β) =
                -(par_or_unit M P (S.H_dominates_image β) * ((lam β j - f j) / M.gen E.X β)) - (M.par β)⁻¹ := by
              rw [h_level_relation, hy]
              field_simp
              ring
            rw [e]
            refine ((M.v _).map_sub _ _).trans (max_le ?_ ?_)
            · rw [Valuation.map_neg, map_mul]
              exact mul_le_one' (hxo β) (hF.of_target β j)
            · rw [map_inv₀, (h_cond_3 β).2.2.1, inv_one]
          · rw [ite_eq_right hc, add_zero] at h_level_relation
            rw [h_level_relation, div_neg, mul_neg, Valuation.map_neg, map_mul]
            exact mul_le_one' (hxo β) (hF.of_target β j)
        · have ho : S.H_dominates_image β = β := by
            by_contra h
            exact hn ((mem_onepoint_image_iff β).2 h)
          have h := hxo β
          rw [ho] at h ⊢
          rw [map_mul]
          exact mul_le_one' h (hF.of_target β j)
      have hb : ∀ β, M.v β.1 (degree_zero_divisor E.X M P lam G a a' j β - σ * f j) ≤ gauss_valuation_supremum M G β.1 := by
        intro β
        obtain ⟨height_bound_witness_2, h_sigma_result_2, sigma_fixes_beta⟩ := hσ β
        have e : degree_zero_divisor E.X M P lam G a a' j β - σ * f j = G β * (a β * par_or_unit M P β *
            ((lam β j - f j) / M.gen E.X β) + a' β * (par_or_unit M P (S.H_dominates_image β) *
              ((lam (S.H_dominates_image β) j - f j) / M.gen E.X (S.H_dominates_image β)))) := by
          rw [sigma_fixes_beta]
          unfold degree_zero_divisor
          ring
        rw [e, map_mul]
        refine mul_le_of_le_of_le_one (valuation_bound_by_weight_involution_valuation_bounds hG.eval_term β) (((M.v _).map_add _ _).trans (max_le ?_ ?_))
        · rw [map_mul, map_mul]
          exact mul_le_one' (mul_le_one' height_bound_witness_2.2.1 (hxx β)) (hF.of_target β j)
        · rw [map_mul]
          exact mul_le_one' h_sigma_result_2.2.1 (second β)
      intro i P₁ P₂
      have e : degree_zero_divisor E.X M P lam G a a' j ⟨i, P₁⟩ - degree_zero_divisor E.X M P lam G a a' j ⟨i, P₂⟩ =
          (degree_zero_divisor E.X M P lam G a a' j ⟨i, P₁⟩ - σ * f j) -
            (degree_zero_divisor E.X M P lam G a a' j ⟨i, P₂⟩ - σ * f j) := by ring
      rw [e]
      exact ((M.v i).map_sub _ _).trans (max_le (hb ⟨i, P₁⟩) (hb ⟨i, P₂⟩))
    ·
      have hfin : ({x : valuation_subring_data_reduced_basis_valuation Ω F | x.to_fin_conversion (G (M.sp x)) ≠ 0} ∪
          ({x | E.X.K x ≠ 0} ∪ {x | ¬x.upper_tail_sup 0 (E.h j)})).Finite := by
        refine hG.eval_term.fin.union (E.X.K.hasFiniteSupport.union ?_)
        by_cases h0 : E.h j = 0
        · exact Set.finite_empty.subset fun x hx => hx (Or.inl h0)
        · exact (hC.valuation_finite_support_3 Ω F _ h0).subset fun x hx hx0 => hx (Or.inr (by omega))
      refine hfin.subset fun x hx => ?_
      by_contra ht_result
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at ht_result
      obtain ⟨h_min_spec, hK0, height_bound_with_discriminant_height_and_lattice_definitions⟩ := ht_result
      apply hx
      have prime_spec_base_iff : M.Over x (M.sp x) := Or.inl rfl
      have h_subring_bound_2 : M.Over x (S.H_dominates_image (M.sp x)) := Or.inr (S.involution_is_identity _).symm
      have toR : ∀ {z : F} {β'}, z ∈ M.computable_with_exp_bound β' → M.Over x β' → z ∈ x.R :=
        fun hz h => (hC.valuation_ring_char Ω F x _).2 (hz.1 x h)
      have h_submodule_base_change_4 : ∀ {z : F}, x.to_fin_conversion z = 0 → z⁻¹ ∈ x.R := fun {z} hz => by
        by_cases h0 : z = 0
        · rw [h0, inv_zero]
          exact x.R.zero_mem
        · refine (hC.valuation_ring_char Ω F x _).2 (Or.inr ?_)
          rw [x.valuation_inv_negates hC.valuation_log_index_multiplicative_height_valuation_decompositio h0, hz]
          rfl
      have all_evals_vanish_4 : G (M.sp x) ∈ x.R := (hC.valuation_ring_char Ω F x _).2 (Or.inr h_min_spec.ge)
      have h_valuation_subring_2 : E.place_product_bound x.R j ∈ x.R := by
        unfold Ext.place_product_bound
        split_ifs
        · exact x.R.zero_mem
        · exact (hC.valuation_ring_char Ω F x _).2 height_bound_with_discriminant_height_and_lattice_definitions
      have h_off_diag_in_x : ∀ β', M.Over x β' → par_or_unit M P β' ∈ x.R := fun β' h => by
        unfold par_or_unit
        split_ifs
        · exact toR (hpre.par β').1 h
        · exact x.R.one_mem
      have h_lam_eq : ∀ β', M.Over x β' → lam β' j / M.gen E.X β' ∈ x.R := fun β' h => by
        have e : lam β' j / M.gen E.X β' = E.place_product_bound x.R j * (M.gen E.X β')⁻¹ -
            (E.place_product_bound x.R j - lam β' j) / M.gen E.X β' := by ring
        rw [e]
        exact sub_mem (mul_mem h_valuation_subring_2 (h_submodule_base_change_4 (by rw [(h_q_2 β').1 x h]; exact hK0)))
          ((hC.valuation_ring_char Ω F x _).2 (hF.reg β' x h j))
      have e : degree_zero_divisor E.X M P lam G a a' j (M.sp x) = G (M.sp x) * (a (M.sp x) * par_or_unit M P (M.sp x) *
          (lam (M.sp x) j / M.gen E.X (M.sp x)) + a' (M.sp x) * par_or_unit M P (S.H_dominates_image (M.sp x)) *
            (lam (S.H_dominates_image (M.sp x)) j / M.gen E.X (S.H_dominates_image (M.sp x)))) := by
        unfold degree_zero_divisor
        ring
      rw [e]
      exact (hC.valuation_ring_char Ω F x _).1 (mul_mem all_evals_vanish_4 (add_mem
        (mul_mem (mul_mem (toR (hσ _).1 prime_spec_base_iff) (h_off_diag_in_x _ prime_spec_base_iff)) (h_lam_eq _ prime_spec_base_iff))
        (mul_mem (mul_mem (toR (hσ _).2.1 prime_spec_base_iff) (h_off_diag_in_x _ h_subring_bound_2)) (h_lam_eq _ h_subring_bound_2))))
  choose φ hφ using key
  refine ⟨φ, fun β => ⟨fun j => (φ j - degree_zero_divisor E.X M P lam G a a' j β) / G β, fun j => hφ j β, ?_⟩⟩
  have h_aeval_in_p := hG.eval_term.ne β
  refine Prod.ext (funext fun j => ?_) ?_
  · simp only [scaled_lift_vector_extended_scheme_cofinal_bounds, degree_zero_divisor, Prod.smul_mk, Prod.fst_add, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Prod.smul_fst]
    field_simp
    ring
  · simp only [scaled_lift_vector_extended_scheme_cofinal_bounds, Prod.smul_mk, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    rw [(hσ β).2.2]
    ring

end bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds
