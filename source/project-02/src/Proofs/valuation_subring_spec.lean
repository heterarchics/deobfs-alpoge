import Proofs.ultrametric_valuation_frame
import Proofs.valuation_extension_2

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.main_theorems_and_valuation_conditions

open Module reduced_basis_valuation IntermediateField
open scoped NNReal Classical Matrix

namespace valuation_subring_specialization

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

def scaled_valuation_subring (b : Valuation Ω ℝ≥0) (V : ValuationSubring F) (hV : adjoin_simple_condition b V) :
    ValuationSubring F where
  carrier := {f | ∃ c : Ω, c ≠ 0 ∧ algebraMap Ω F c * f ∈ V}
  mul_mem' := by
    rintro f g ⟨c, hc, hf⟩ ⟨c', hc', hg⟩
    refine ⟨c * c', mul_ne_zero hc hc', ?_⟩
    have e : algebraMap Ω F (c * c') * (f * g) =
        (algebraMap Ω F c * f) * (algebraMap Ω F c' * g) := by
      rw [map_mul]; ring
    rw [e]
    exact mul_mem hf hg
  one_mem' := ⟨1, one_ne_zero, by simp⟩
  add_mem' := by
    have key : ∀ (f g : F) (c c' : Ω), c ≠ 0 → c' ≠ 0 → b c ≤ b c' →
        algebraMap Ω F c * f ∈ V → algebraMap Ω F c' * g ∈ V →
          algebraMap Ω F c * (f + g) ∈ V := by
      intro f g c c' hc hc' hle hf hg
      have hq : algebraMap Ω F (c / c') ∈ V := hV _ (by
        rw [map_div₀]
        exact div_le_one_of_le₀ hle (by positivity))
      have e : algebraMap Ω F (c / c') * algebraMap Ω F c' = algebraMap Ω F c := by
        rw [← map_mul, div_mul_cancel₀ c hc']
      have hg' : algebraMap Ω F c * g ∈ V := by
        rw [← e, mul_assoc]
        exact mul_mem hq hg
      rw [mul_add]
      exact add_mem hf hg'
    rintro f g ⟨c, hc, hf⟩ ⟨c', hc', hg⟩
    rcases le_total (b c) (b c') with hle | hle
    · exact ⟨c, hc, key f g c c' hc hc' hle hf hg⟩
    · refine ⟨c', hc', ?_⟩
      rw [add_comm]
      exact key g f c' c hc' hc hle hg hf
  zero_mem' := ⟨1, one_ne_zero, by simp⟩
  neg_mem' := by
    rintro f ⟨c, hc, hf⟩
    exact ⟨c, hc, by rw [mul_neg]; exact neg_mem hf⟩
  mem_or_inv_mem' := by
    intro f
    rcases V.mem_or_inv_mem f with h | h
    · exact Or.inl ⟨1, one_ne_zero, by simpa using h⟩
    · exact Or.inr ⟨1, one_ne_zero, by simpa using h⟩

def mapped_sub {S : galois_frame_structure L} (M : reduction_problem_data Ω F S) (i : S.ι) (b : Valuation Ω ℝ≥0)
    (hM : compatible_valuation_axioms b M.tovaluation_reduction_data_reduced_basis_valuation) (V : ValuationSubring F) (hle : ∀ f ∈ V, M.v i f ≤ 1) :
    ValuationSubring (S.K i) where
  carrier := M.red i '' (V : Set F)
  mul_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f * g, mul_mem hf hg, hM.cast_zmod_mul i f g (hle f hf) (hle g hg)⟩
  one_mem' := ⟨1, V.one_mem, hM.red_one_eq_one i⟩
  add_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f + g, add_mem hf hg, hM.cast_zmod_add i f g (hle f hf) (hle g hg)⟩
  zero_mem' := ⟨0, V.zero_mem, hM.red_zero_eq_zero i⟩
  neg_mem' := by
    rintro _ ⟨f, hf, rfl⟩
    exact ⟨-f, neg_mem hf, hM.red_neg (hle f hf)⟩
  mem_or_inv_mem' := by
    intro y
    obtain ⟨f, hf1, rfl⟩ := hM.reduced_surjective i y
    by_cases h0 : M.red i f = 0
    · exact Or.inl ⟨0, V.zero_mem, by rw [hM.red_zero_eq_zero i, h0]⟩
    have frame_derivative_formula : M.v i f = 1 := (hM.red_ne_zero_iff_val_eq_one hf1).2 h0
    rcases V.mem_or_inv_mem f with h | h
    · exact Or.inl ⟨f, h, rfl⟩
    · exact Or.inr ⟨f⁻¹, h, hM.red_inv_val_eq_one frame_derivative_formula⟩

variable [alg_closed_char_zero_with_transcendental_ext Ω F] {t : Ω}

theorem specialization_preserves_valuation_subring (k : main_prop_structure) (h : transcendental_extension_setup L t) (X : Frame Ω F) {b : ring_hom_data L t} {S : galois_frame_structure L}
    {M : reduction_problem_data Ω F S} (hM : good_model b.1 M) {V : ValuationSubring F} (hV : adjoin_simple_condition b.1 V)
    (x : valuation_subring_data_reduced_basis_valuation Ω F) (hx : ∀ g, x.upper_tail_sup 1 g → g ∈ V) : ∀ a ∈ M.computable_with_exp_bound (M.sp x), a ∈ V := by
  intro a ha
  have hx0 : x.upper_tail_sup 0 a := ha.1 x (M.over_sp_valuation x)
  have h1 := x.val_reduction_step k.def_X hx0
  have frame_derivative_formula := ((k.int_valuation h X hM).value (M.sp x) a ha).2 x (M.over_sp_valuation x)
  have hb : b.1 (x.val a) ≤ 1 := (k.implies_scheme_height_bounds_3 h b).le_of_tendsto_const frame_derivative_formula
  have e : a = (a - algebraMap Ω F (x.val a)) + algebraMap Ω F (x.val a) := by ring
  rw [e]
  exact add_mem (hx _ h1) (hV _ hb)

theorem exists_specialization_in_valuation_subring (k : main_prop_structure) (h : transcendental_extension_setup L t) (X : Frame Ω F) {b : ring_hom_data L t} {S : galois_frame_structure L}
    {M : reduction_problem_data Ω F S} (hM : good_model b.1 M) {V : ValuationSubring F} (hV : adjoin_simple_condition b.1 V) (i : S.ι)
    (hle : ∀ f ∈ V, M.v i f ≤ 1) (hlt : ∀ f, M.v i f < 1 → f ∈ V) :
    ∃ β, ∀ a ∈ M.computable_with_exp_bound β, a ∈ V := by
  have h_good_limit_4 := hM.tocompatible_valuation_axioms
  have key : ∀ a, M.v i a ≤ 1 → M.red i a ∈ mapped_sub M i b.1 h_good_limit_4 V hle → a ∈ V := by
    rintro a ha ⟨f, hf, bilinear_form_add_left_pointwise_product_bilinear_shift⟩
    have hlt' : M.v i (a - f) < 1 := (h_good_limit_4.cast_zmod_eq_iff_dvd ha (hle f hf)).1 bilinear_form_add_left_pointwise_product_bilinear_shift.symm
    have := add_mem (hlt _ hlt') hf
    simpa using this
  by_cases hT : mapped_sub M i b.1 h_good_limit_4 V hle = ⊤
  · obtain ⟨P⟩ : Nonempty (valuation_subring_data_reduced_basis_valuation L (S.K i)) := by
      have := k.def_X.infinitely_many_valuations_2 L (S.K i)
      exact inferInstance
    refine ⟨⟨i, P⟩, fun a ha => key a ha.2.1 ?_⟩
    rw [hT]
    exact ValuationSubring.mem_top _
  · let P : valuation_subring_data_reduced_basis_valuation L (S.K i) := ⟨mapped_sub M i b.1 h_good_limit_4 V hle,
      fun c => ⟨_, hV _ ((k.implies_scheme_height_bounds_3 h b).sum_log_terms_bounded c), h_good_limit_4.extend_valuation_algebra_map i c⟩, hT⟩
    refine ⟨⟨i, P⟩, fun a ha => key a ha.2.1 ?_⟩
    have h0 := ((k.int_valuation h X hM).value ⟨i, P⟩ a ha).1
    exact (k.def_X.valuation_ring_char L (S.K i) P _).2 h0

end valuation_subring_specialization

theorem valuation_subring_specialization : approximation_classification_chain := by
  intro k hU hR _ L Ω F _ _ _ _ _ _ t h X b S M hM V hV
  by_cases sym_implies : ∀ a : Ω, algebraMap Ω F a ∈ V
  · by_cases hT : V = ⊤
    · obtain ⟨i⟩ := S.pos
      obtain ⟨P⟩ : Nonempty (valuation_subring_data_reduced_basis_valuation L (S.K i)) := by
        have := k.def_X.infinitely_many_valuations_2 L (S.K i)
        exact inferInstance
      exact ⟨⟨i, P⟩, fun a _ => hT ▸ ValuationSubring.mem_top a⟩
    · let x : valuation_subring_data_reduced_basis_valuation Ω F := ⟨V, sym_implies, hT⟩
      refine ⟨M.sp x, valuation_subring_specialization.specialization_preserves_valuation_subring k h X hM hV x fun g hg => ?_⟩
      exact (k.def_X.valuation_ring_char Ω F x g).2 (x.val_mono_valuation_algebraic_properties_3 (by norm_num) hg)
  have hiff : ∀ a, algebraMap Ω F a ∈ V ↔ b.1 a ≤ 1 :=
    ((hU L Ω t h F V).2 b hV).resolve_left sym_implies
  by_cases hW : valuation_subring_specialization.scaled_valuation_subring b.1 V hV = ⊤
  · have eval2_homogeneous_scaling_compatible_embedding_lifting : ∀ f : F, ∃ c : Ω, c ≠ 0 ∧ c • f ∈ V := fun f => by
      have hf : f ∈ valuation_subring_specialization.scaled_valuation_subring b.1 V hV := hW ▸ ValuationSubring.mem_top f
      obtain ⟨c, hc, hcf⟩ := hf
      exact ⟨c, hc, by rwa [Algebra.smul_def]⟩
    obtain ⟨w, hw1, hw⟩ := hR L Ω F b.1 (k.implies_scheme_height_bounds_3 h b) V hiff eval2_homogeneous_scaling_compatible_embedding_lifting
    obtain ⟨β, hβ⟩ := hM.centre w hw1
    rcases k.loc.inside L Ω F t h X b S M hM β w hw1 hβ with hw' | hw' | ⟨h1, h2⟩
    · rw [hw'] at hw
      exact valuation_subring_specialization.exists_specialization_in_valuation_subring k h X hM hV β.1 (fun f hf => (hw f).2 hf) (fun f hf => (hw f).1 hf)
    · rw [hw'] at hw
      exact valuation_subring_specialization.exists_specialization_in_valuation_subring k h X hM hV (S.H_dominates_image β).1 (fun f hf => (hw f).2 hf)
        (fun f hf => (hw f).1 hf)
    · refine ⟨β, fun a ha => ?_⟩
      obtain ⟨e, he, a', ha', a'', ha'', rfl⟩ := (k.loc.split L Ω F t h X b S M hM β).2 a ha
      refine add_mem (add_mem (hV e he) ?_) ?_
      · apply (hw _).1
        rw [map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' (hβ a' ha')) h1
      · apply (hw _).1
        rw [map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' (hβ a'' ha'')) h2
  · have omega_eq_scalar_smul : ∀ c : Ω, algebraMap Ω F c ∈ valuation_subring_specialization.scaled_valuation_subring b.1 V hV := by
      intro c
      by_cases hc : c = 0
      · rw [hc, map_zero]
        exact (valuation_subring_specialization.scaled_valuation_subring b.1 V hV).zero_mem
      · refine ⟨c⁻¹, inv_ne_zero hc, ?_⟩
        rw [← map_mul, inv_mul_cancel₀ hc, map_one]
        exact V.one_mem
    let x : valuation_subring_data_reduced_basis_valuation Ω F := ⟨valuation_subring_specialization.scaled_valuation_subring b.1 V hV, omega_eq_scalar_smul, hW⟩
    refine ⟨M.sp x, valuation_subring_specialization.specialization_preserves_valuation_subring k h X hM hV x fun g hg => ?_⟩
    by_contra hg'
    have hg0 : g ≠ 0 := fun e => hg' (e ▸ V.zero_mem)
    have hinv : g⁻¹ ∈ V := (V.mem_or_inv_mem g).resolve_left hg'
    have hx : x.upper_tail_sup 0 g⁻¹ := (k.def_X.valuation_ring_char Ω F x _).1 ⟨1, one_ne_zero, by simpa using hinv⟩
    rw [x.iff_le_valuation (inv_ne_zero hg0), x.valuation_inv_negates k.def_X.valuation_log_index_multiplicative_height_valuation_decompositio hg0] at hx
    rw [x.iff_le_valuation hg0] at hg
    omega

end bounded_height_framework.scheme_height_bounds.main_theorems_and_valuation_conditions
