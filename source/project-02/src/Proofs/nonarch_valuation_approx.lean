import Proofs.scaled_span_lattice
import Proofs.witt_vector_valuation_2
import Proofs.hyperelliptic_coefficients
import Proofs.local_factor_trivialization

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds.field_setup

open Module reduced_basis_valuation IntermediateField main_theorems_and_valuation_conditions
open scoped NNReal Classical Matrix

open target_witness_existence (ideal_sheaf_data_infimum)

namespace separates_points_by_algebra_maps

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {S : galois_frame_structure L} {M : reduction_problem_data Ω F S}
  {P : Finset S.dependent_pair_type} {t : Ω} {b : ring_hom_data L t} {ε : F} {β : S.dependent_pair_type} {V : ValuationSubring F}

theorem valuation_of_equals_one_valuation_approximation_existence_2 (hM : good_model b.1 M) (hP : P ⊆ S.count_in_N) (hε : ε = 1 ∨ ε = -1) (β : S.dependent_pair_type) :
    M.v β.1 (ideal_sheaf_data_infimum M P ε β) = 1 := by
  unfold ideal_sheaf_data_infimum
  split_ifs with h
  exacts [local_ideal_axiom.M_v_par_plus_omega_conj_eq_one hM (local_ideal_axiom.closed_under_conj hP h) hε, map_one _]

theorem valuation_of_equals_one_valuation_approximation_existence_3 (hM : good_model b.1 M) (β : S.dependent_pair_type) : M.v β.1 (par_or_unit M P β) = 1 := by
  unfold par_or_unit
  split_ifs
  exacts [local_ideal_axiom.M_v_par_eq_one hM β, map_one _]

theorem nonzero_valuation_approximation_existence (hM : good_model b.1 M) (β : S.dependent_pair_type) : par_or_unit M P β ≠ 0 := fun h => by simpa [h] using valuation_of_equals_one_valuation_approximation_existence_3 (P := P) hM β

theorem ratio_in_subspace (hM : good_model b.1 M) (hε : ε = 1 ∨ ε = -1) (h : solution_point_data M P β V) : ideal_sheaf_data_infimum M P ε β / par_or_unit M P β ∈ V := by
  have h0 := nonzero_valuation_approximation_existence (P := P) hM β
  have h1 := h.2
  simp only [ideal_sheaf_data_infimum, par_or_unit, local_ideal_axiom.conj_membership_equiv] at h0 h1 ⊢
  split_ifs at h0 h1 ⊢
  · rw [add_div, div_self h0, mul_div_assoc]
    exact add_mem V.one_mem (mul_mem (h.1 _ (local_ideal_axiom.one_or_neg_one_in_M M β hε)) h1)
  · exact h1

omit [Algebra L Ω] in
theorem beta_zero_in_level_one : 0 ∈ M.computable_with_exp_bound β := ⟨fun _ _ => .inl rfl, by simp, by simp⟩

variable [hF : alg_closed_char_zero_with_transcendental_ext Ω F]

theorem norm_bound_term (k : main_prop_structure) (a : F) : {x : valuation_subring_data_reduced_basis_valuation Ω F | ¬x.upper_tail_sup 0 a}.Finite := by
  by_cases h : a = 0
  · exact Set.finite_empty.subset fun x hx => hx (.inl h)
  · exact (k.def_X.valuation_finite_support_3 Ω F a h).subset fun x hx h0 => hx (.inr h0.ge)

theorem valuation_bound_by_max (k : main_prop_structure) (hM : good_model b.1 M) (h : solution_point_data M P β V) :
    V.valuation (par_or_unit M P β) ≤ max (V.valuation (ideal_sheaf_data_infimum M P 1 β)) (V.valuation (ideal_sheaf_data_infimum M P (-1) β)) := by
  have := hF.char_zero_k
  have h0 : (2 : F) ≠ 0 := by simpa [map_ofNat] using (map_ne_zero (algebraMap Ω F)).2 two_ne_zero
  have h2 : (2 : F)⁻¹ ∈ V := by
    simpa [map_ofNat] using h.1 (algebraMap Ω F (algebraMap L Ω 2⁻¹)) ⟨fun x _ => x.zero_algebraMap k.def_X.trivial_on_base _,
      (hM.ext _ _).trans_le (b.b_algebraMap_le_one _), (hM.ext _ _).trans_le (b.b_algebraMap_le_one _)⟩
  have e : par_or_unit M P β = 2⁻¹ * (ideal_sheaf_data_infimum M P 1 β + ideal_sheaf_data_infimum M P (-1) β) := by
    unfold par_or_unit ideal_sheaf_data_infimum
    split_ifs <;> field_simp <;> ring
  rw [e, map_mul]
  exact (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).2 h2)).trans (V.valuation.map_add _ _)

theorem prod_mk_2 (o : valuation_frame_bundle) (hB : transcendental_extension_setup L t) (hM : good_model b.1 M) (G : S.dependent_pair_type → F) (k : S.dependent_pair_type → ℕ)
    (h : ∀ ε : F, ε = 1 ∨ ε = -1 → gauss_valuation_nondegeneracy M (fun β => G β * ideal_sheaf_data_infimum M P ε β ^ k β) ∧
      ∀ i, S.d i + 2 < gauss_valuation_exponent M (fun β => G β * ideal_sheaf_data_infimum M P ε β ^ k β) i) : ∃ J : Finset F,
    (∀ a ∈ J, ∃ ε, (ε = 1 ∨ ε = -1) ∧ a ∈ phi_set_membership M fun β => G β * ideal_sheaf_data_infimum M P ε β ^ k β) ∧
      ∀ β V, solution_point_data M P β V → J.sup V.valuation = V.valuation (G β * par_or_unit M P β ^ k β) := by
  obtain ⟨X⟩ := o.k.nonempty_frame (Ω := Ω) (F := F)
  choose s h1 h2 using fun ε hε => o.span L Ω F t hB X b S M hM _ (h ε hε).1 (h ε hε).2
  refine ⟨s 1 (.inl rfl) ∪ s (-1) (.inr rfl), fun a ha => (Finset.mem_union.1 ha).elim
    (fun ha => ⟨_, .inl rfl, h1 _ _ a ha⟩) fun ha => ⟨_, .inr rfl, h1 _ _ a ha⟩, fun β V hV => ?_⟩
  have e : ∀ ε hε, (s ε hε).sup V.valuation = V.valuation (G β) * V.valuation (ideal_sheaf_data_infimum M P ε β) ^ k β := fun ε hε => by
    obtain ⟨a, a1, a2, a3, -⟩ := h2 ε hε β
    rw [← map_pow, ← map_mul]
    exact le_antisymm (Finset.sup_le fun a ha => (valuation_le_iff_div_mem_extended_scheme_cofinal_bounds V ((h ε hε).1.ne β)).2 (hV.1 _ (h1 ε hε a ha β)))
      (((valuation_le_iff_div_mem_extended_scheme_cofinal_bounds V a2).2 (hV.1 _ a3)).trans (Finset.le_sup a1))
  have le := fun ε hε => (valuation_le_iff_div_mem_extended_scheme_cofinal_bounds V (nonzero_valuation_approximation_existence hM β)).2 (ratio_in_subspace (ε := ε) hM hε hV)
  rw [Finset.sup_union, e, e, map_mul, map_pow]
  refine le_antisymm (sup_le (mul_le_mul_right (pow_le_pow_left' (le _ (.inl rfl)) _) _)
    (mul_le_mul_right (pow_le_pow_left' (le _ (.inr rfl)) _) _)) (le_sup_iff.2 ((le_max_iff.1 (valuation_bound_by_max o.k hM hV)).imp
      (fun h => mul_le_mul_right (pow_le_pow_left' h _) _) fun h => mul_le_mul_right (pow_le_pow_left' h _) _))

theorem approximation_existence_with_valuation_bound (o : valuation_frame_bundle) (hB : transcendental_extension_setup L t) (hM : good_model b.1 M) (hP : P ⊆ S.count_in_N) {G : S.dependent_pair_type → F} {k : S.dependent_pair_type → ℕ}
    (hR : parameter_constraints_main_result_estimates M P G k) (hε : ε = 1 ∨ ε = -1) (h : S.dependent_pair_type → F) (a : F) (h1 : ∀ β, h (S.H_dominates_image β) = h β)
    (h2 : ∀ β, M.v β.1 (h β - a) ≤ M.v β.1 (G β)) (h3 : {x : valuation_subring_data_reduced_basis_valuation Ω F | ¬x.upper_tail_sup 0 (h (M.sp x))}.Finite) :
    ∃ φ, ∀ β V, solution_point_data M P β V → (φ - h β) / (G β * par_or_unit M P β ^ k β) ∈ V := by
  obtain ⟨X⟩ := o.k.nonempty_frame (Ω := Ω) (F := F)
  obtain ⟨g1, g2⟩ := hR.2.2 ε hε (ideal_sheaf_data_infimum M P ε) fun _ => rfl
  have le := fun β => (h2 β).trans (le_of_eq_of_le (by simp [valuation_of_equals_one_valuation_approximation_existence_2 hM hP hε]) (involution_valuation_bounds.valuation_bound_by_weight_involution_valuation_bounds g1 β))
  obtain ⟨φ, hφ⟩ := o.valuation_extension_property_via_adjoin.approximation_existence_with_valuation_bound L Ω F t hB X b S M hM _ ∅ g1 ⟨fun β _ h => by simp at h, fun i hi => by simp at hi,
    fun i _ => by have := g2 i; omega⟩ h (fun β => by simpa [h1] using beta_zero_in_level_one) (fun i Q Q' => by
      rw [← sub_sub_sub_cancel_right _ _ a]
      exact ((M.v i).map_sub _ _).trans (max_le (le ⟨i, Q⟩) (le ⟨i, Q'⟩))) h3
  refine ⟨φ, fun β V hV => ?_⟩
  have := mul_mem (hV.1 _ (hφ β)) (pow_mem (ratio_in_subspace hM hε hV) (k β))
  rwa [div_pow, div_mul_div_comm, mul_right_comm, mul_div_mul_right _ _ (right_ne_zero_of_mul (g1.ne β))] at this

end separates_points_by_algebra_maps

theorem trivial_proposition_holds_integral_section_main : three_hypotheses_to_independent_valuations := by
  intro o L Ω F _ _ _ _ _ _ t hB hg X b S M hM P hP G k hR
  refine ⟨(separates_points_by_algebra_maps.prod_mk_2 o hB hM.pre G k fun ε hε => hR.2.2 ε hε _ fun _ => rfl).imp fun _ h => h.2, fun β₀ =>
    separates_points_by_algebra_maps.approximation_existence_with_valuation_bound o hB hM.pre hP.sub hR (.inl rfl) _ 0 (fun β => by simp only [S.involution_is_identity, or_comm]) (fun β => ?_)
      ((separates_points_by_algebra_maps.norm_bound_term o.k (G β₀)).subset fun x hx h => hx ?_)⟩
  · rw [sub_zero]
    split_ifs with h
    · rcases h with rfl | rfl
      · rfl
      · have := (hR.1.H_dominates_image β).2.1
        rwa [map_div₀, div_le_one₀ (by simpa [pos_iff_ne_zero] using hR.1.ne β)] at this
    · simp
  · split_ifs
    exacts [h, .inl rfl]

end bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds.field_setup
