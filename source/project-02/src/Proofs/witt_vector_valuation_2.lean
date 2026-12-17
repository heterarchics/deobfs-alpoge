import Proofs.valuation_approximation_property
import Proofs.valuation_subring_comap_2

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds

open Module reduced_basis_valuation IntermediateField main_theorems_and_valuation_conditions
open scoped NNReal Classical Matrix

namespace local_ideal_axiom

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

theorem embed_zero_is_zero {k K : Type} [Field k] [Field K] [Algebra k K] (x : valuation_subring_data_reduced_basis_valuation k K) : x.to_fin_conversion (0 : K) = 0 := by
  unfold valuation_subring_data_reduced_basis_valuation.to_fin_conversion
  rw [ite_eq_left_of_eq_true _ _ (eq_true x.R.zero_mem)]
  unfold valuation_subring_data_reduced_basis_valuation.maximal_ideal_power_membership_valuation_arithmetic_laurent_series
  have hs : {n : ℕ | ∃ h : (0 : K) ∈ x.R, (⟨0, h⟩ : x.R) ∈ (IsLocalRing.maximalIdeal x.R) ^ n} = Set.univ := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact ⟨x.R.zero_mem, Submodule.zero_mem _⟩
  rw [hs]
  simp

theorem zero_of_mem (x : valuation_subring_data_reduced_basis_valuation Ω F) {a : F} (ha : a ∈ x.R) : x.upper_tail_sup 0 a := by
  right
  unfold valuation_subring_data_reduced_basis_valuation.to_fin_conversion
  rw [ite_eq_left_of_eq_true _ _ (eq_true ha)]
  exact Nat.cast_nonneg _

omit [Algebra L Ω] in
theorem one_or_neg_one_in_M {S : galois_frame_structure L} (M : reduction_problem_data Ω F S) (β : S.dependent_pair_type) {ω : F} (hω : ω = 1 ∨ ω = -1) : ω ∈ M.computable_with_exp_bound β := by
  have frame_derivative_formula : ∀ i, M.v i ω ≤ 1 := fun i => by rcases hω with rfl | rfl <;> simp
  have hR : ∀ x : valuation_subring_data_reduced_basis_valuation Ω F, ω ∈ x.R := fun x => by
    rcases hω with rfl | rfl
    · exact x.R.one_mem
    · exact x.R.neg_mem _ x.R.one_mem
  exact ⟨fun x _ => zero_of_mem x (hR x), frame_derivative_formula _, frame_derivative_formula _⟩

theorem one_or_neg_one_sq_eq_one {ω : F} (hω : ω = 1 ∨ ω = -1) : ω * ω = 1 := by
  rcases hω with rfl | rfl <;> simp

theorem M_v_par_eq_one {b : Valuation Ω ℝ≥0} {S : galois_frame_structure L} {M : reduction_problem_data Ω F S} (hM : good_model b M) (β : S.dependent_pair_type) :
    M.v β.1 (M.par β) = 1 := by
  have hle : M.v β.1 (M.par β) ≤ 1 := (hM.par β).1.2.1
  refine le_antisymm hle (not_lt.mp fun hlt => ?_)
  have h0 : M.red β.1 (M.par β) = 0 := (hM.extend_valuation_zero β.1 _ hle).mpr hlt
  have h1 := (hM.par β).2.1
  rw [h0, embed_zero_is_zero] at h1
  exact absurd h1 zero_ne_one

theorem M_v_par_conj_lt_one {b : Valuation Ω ℝ≥0} {S : galois_frame_structure L} {M : reduction_problem_data Ω F S} (hM : good_model b M) {β : S.dependent_pair_type}
    (hβ : β ∈ S.count_in_N) : M.v β.1 (M.par (S.H_dominates_image β)) < 1 := by
  obtain ⟨c, -, hc, hpc⟩ := (hM.par β).2.2 hβ
  have h := congrArg (M.v β.1) hpc
  rw [map_mul, M_v_par_eq_one hM β, one_mul, hM.ext] at h
  rw [h]
  exact hc

theorem valuation_one_or_neg_one_eq_one (w : Valuation F ℝ≥0) {ω : F} (hω : ω = 1 ∨ ω = -1) : w ω = 1 := by
  rcases hω with rfl | rfl <;> simp

theorem M_v_par_plus_omega_conj_eq_one {b : Valuation Ω ℝ≥0} {S : galois_frame_structure L} {M : reduction_problem_data Ω F S} (hM : good_model b M) {β : S.dependent_pair_type}
    (hβ : β ∈ S.count_in_N) {ω : F} (hω : ω = 1 ∨ ω = -1) :
    M.v β.1 (M.par β + ω * M.par (S.H_dominates_image β)) = 1 := by
  have hlt : M.v β.1 (ω * M.par (S.H_dominates_image β)) < M.v β.1 (M.par β) := by
    rw [map_mul, valuation_one_or_neg_one_eq_one _ hω, one_mul, M_v_par_eq_one hM β]
    exact M_v_par_conj_lt_one hM hβ
  rw [Valuation.map_add_eq_of_lt_left _ hlt, M_v_par_eq_one hM β]

theorem M_red_par_plus_omega_conj_eq_red_par {b : Valuation Ω ℝ≥0} {S : galois_frame_structure L} {M : reduction_problem_data Ω F S} (hM : good_model b M) {β : S.dependent_pair_type}
    (hβ : β ∈ S.count_in_N) {ω : F} (hω : ω = 1 ∨ ω = -1) :
    M.red β.1 (M.par β + ω * M.par (S.H_dominates_image β)) = M.red β.1 (M.par β) := by
  have hlt : M.v β.1 (ω * M.par (S.H_dominates_image β)) < 1 := by
    rw [map_mul, valuation_one_or_neg_one_eq_one _ hω, one_mul]
    exact M_v_par_conj_lt_one hM hβ
  rw [hM.cast_zmod_add β.1 _ _ (M_v_par_eq_one hM β).le hlt.le, (hM.extend_valuation_zero β.1 _ hlt.le).mpr hlt, add_zero]

def both {S : galois_frame_structure L} (P : Finset S.dependent_pair_type) : Finset S.dependent_pair_type := P ∪ P.image S.H_dominates_image

theorem both_mem_iff {S : galois_frame_structure L} (P : Finset S.dependent_pair_type) (β : S.dependent_pair_type) : β ∈ both P ↔ β ∈ P ∨ S.H_dominates_image β ∈ P := by
  unfold both
  rw [Finset.mem_union, Finset.mem_image]
  refine or_congr Iff.rfl ⟨fun ⟨γ, hγ, h⟩ => ?_, fun h => ⟨S.H_dominates_image β, h, S.involution_is_identity β⟩⟩
  rw [← h, S.involution_is_identity]
  exact hγ

theorem mem_iff_conj_ne {S : galois_frame_structure L} (β : S.dependent_pair_type) : β ∈ S.count_in_N ↔ S.H_dominates_image β ≠ β := by
  unfold galois_frame_structure.count_in_N
  rw [Set.Finite.mem_toFinset]
  rfl

theorem closed_under_conj {S : galois_frame_structure L} {P : Finset S.dependent_pair_type} (hP : P ⊆ S.count_in_N) {β : S.dependent_pair_type} (h : β ∈ P ∨ S.H_dominates_image β ∈ P) :
    β ∈ S.count_in_N := by
  rcases h with h | h
  · exact hP h
  · have h' := (mem_iff_conj_ne _).mp (hP h)
    rw [S.involution_is_identity] at h'
    exact (mem_iff_conj_ne _).mpr fun e => h' e.symm

theorem conj_membership_equiv {S : galois_frame_structure L} {P : Finset S.dependent_pair_type} {β : S.dependent_pair_type} :
    (S.H_dominates_image β ∈ P ∨ S.H_dominates_image (S.H_dominates_image β) ∈ P) ↔ (β ∈ P ∨ S.H_dominates_image β ∈ P) := by
  rw [S.involution_is_identity, or_comm]

end local_ideal_axiom

open _root_.bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds.local_ideal_axiom in
theorem local_prop_implication_instance : main_implication_11 := by
  intro k valuation_extension_property_via_adjoin L Ω F _ _ _ _ _ _ t hB X b S M hM P hP ω hω q hq
  have hK := k.to_fiber_data hB hM
  have frame_derivative_formula : ∀ β, M.v β.1 (q β) = 1 := by
    intro β
    rw [hq]
    split_ifs with h
    · exact M_v_par_plus_omega_conj_eq_one hM (closed_under_conj hP h) hω
    · exact map_one _
  have kernel_nonzero : ∀ β, q β ≠ 0 := fun β h0 => by
    have := frame_derivative_formula β
    rw [h0, map_zero] at this
    exact zero_ne_one this
  have group_action_jet_smoothness : ∀ β, M.lift_to_pair_construction Ω β (q β) = if β ∈ both P then 1 else 0 := by
    intro β
    by_cases h : β ∈ P ∨ S.H_dominates_image β ∈ P
    · rw [ite_eq_left_of_eq_true _ _ (eq_true ((both_mem_iff P β).mpr h))]
      have h1 : M.v β.1 ((1 : Ω) • q β) = 1 := by rw [one_smul]; exact frame_derivative_formula β
      rw [hK.eq_adjoined_ideal_of_homogeneous_agreement β _ 1 h1, one_smul, hq, ite_eq_left_of_eq_true _ _ (eq_true h), M_red_par_plus_omega_conj_eq_red_par hM (closed_under_conj hP h) hω]
      exact (hM.par β).2.1
    · rw [ite_eq_right_of_eq_false _ _ (eq_false fun h' => h ((both_mem_iff P β).mp h')), hq,
        ite_eq_right_of_eq_false _ _ (eq_false h)]
      simpa using hK.has_valuation_shift_embedding β 1 one_ne_zero
  have obtain_result_3 : ∀ x : valuation_subring_data_reduced_basis_valuation Ω F, x.to_fin_conversion (1 : F) = 0 := fun x => by
    simpa using k.def_X.trivial_on_base Ω F x 1 one_ne_zero
  refine ⟨⟨kernel_nonzero, fun β => ?_, fun i P₁ P₂ => by rw [frame_derivative_formula ⟨i, P₁⟩, frame_derivative_formula ⟨i, P₂⟩], ?_⟩, fun i => ?_⟩
  ·
    rw [hq, hq]
    by_cases h : β ∈ P ∨ S.H_dominates_image β ∈ P
    · rw [ite_eq_left_of_eq_true _ _ (eq_true (conj_membership_equiv.mpr h)), ite_eq_left_of_eq_true _ _ (eq_true h), S.involution_is_identity]
      have zero_character_bounded_denominator : M.par β + ω * M.par (S.H_dominates_image β) ≠ 0 := by
        have := kernel_nonzero β
        rwa [hq, ite_eq_left_of_eq_true _ _ (eq_true h)] at this
      have he : M.par (S.H_dominates_image β) + ω * M.par β = ω * (M.par β + ω * M.par (S.H_dominates_image β)) := by
        rw [mul_add, ← mul_assoc, one_or_neg_one_sq_eq_one hω, one_mul, add_comm]
      rw [he, mul_div_assoc, div_self zero_character_bounded_denominator, mul_one]
      exact one_or_neg_one_in_M M β hω
    · rw [ite_eq_right_of_eq_false _ _ (eq_false fun h' => h (conj_membership_equiv.mp h')), ite_eq_right_of_eq_false _ _ (eq_false h),
        div_one]
      exact one_or_neg_one_in_M M β (Or.inl rfl)
  ·
    have hfin : ∀ β, {x : valuation_subring_data_reduced_basis_valuation Ω F | x.to_fin_conversion (q β) ≠ 0}.Finite := fun β => by
      simpa using ((valuation_extension_property_via_adjoin.mul L Ω F t hB X b S M hM).1 (q β) (kernel_nonzero β)).1.fin
    refine (Set.Finite.biUnion (Finset.finite_toSet (both P)) fun β _ => hfin β).subset ?_
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Finset.mem_coe]
    refine ⟨M.sp x, ?_, hx⟩
    by_contra h
    rw [hq, ite_eq_right_of_eq_false _ _ (eq_false fun h' => h ((both_mem_iff P _).mpr h')), obtain_result_3] at hx
    exact hx rfl
  ·
    set D := gauss_valuation_on_field_extension M q i with hD
    have h_divisor_2 : ∀ P' : valuation_subring_data_reduced_basis_valuation L (S.K i), D P' = 0 ∨ (D P' = -1 ∧ (⟨i, P'⟩ : S.dependent_pair_type) ∈ both P) := by
      intro P'
      rw [hD]
      unfold gauss_valuation_on_field_extension divisor_data.witt_vector_curry
      split_ifs with hf
      · rw [Finsupp.ofSupportFinite_coe, group_action_jet_smoothness ⟨i, P'⟩]
        split_ifs with hm
        · exact Or.inr ⟨rfl, hm⟩
        · exact Or.inl (by simp)
      · exact Or.inl rfl
    have total_coeff_degree : gauss_valuation_exponent M q i = ∑ P' ∈ D.support, D P' := rfl
    have hsum : ∑ P' ∈ D.support, D P' = ∑ P' ∈ D.support, (-1 : ℤ) := by
      refine Finset.sum_congr rfl fun P' hP' => ?_
      rcases h_divisor_2 P' with h | h
      · exact absurd h (Finsupp.mem_support_iff.mp hP')
      · exact h.1
    have hcard : D.support.card ≤ S.val i := by
      unfold galois_frame_structure.val
      refine Finset.card_le_card_of_injOn (fun P' => (⟨i, P'⟩ : S.dependent_pair_type)) ?_ ?_
      · intro P' hP'
        rcases h_divisor_2 P' with h | h
        · exact absurd h (Finsupp.mem_support_iff.mp hP')
        · rw [Finset.mem_coe, Finset.mem_filter]
          exact ⟨closed_under_conj hP ((both_mem_iff P _).mp h.2), rfl⟩
      · intro P₁ _ P₂ _ h
        exact eq_of_heq (Sigma.mk.inj_iff.mp h).2
    rw [total_coeff_degree, hsum, Finset.sum_const, nsmul_eq_mul, mul_neg, mul_one, neg_le_neg_iff]
    exact_mod_cast hcard

end bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds
