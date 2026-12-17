import Proofs.valuation_finset_chains

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.Inter

open Module reduced_basis_valuation IntermediateField
open scoped NNReal Classical Matrix

set_option linter.unusedSectionVars false

namespace prime_sum_bounded_measurable

variable {Ω K : Type} [Field Ω] [Field K] [Algebra Ω K] {x : K}

theorem trans (hx : transcendental_extension_setup Ω x) (C : Sub Ω x) : Transcendental Ω C.y :=
  (transcendental_algebraMap_iff (algebraMap C.F K).injective).1 (by rw [C.hy]; exact hx.trans)

theorem fin (k : main_prop_structure) (hx : transcendental_extension_setup Ω x) (C : Sub Ω x) : FiniteDimensional Ω⟮C.y⟯ C.F :=
  (k.def_X.derivation_negativity_degree Ω C.F C.y fun c hc => trans hx C (hc ▸ isAlgebraic_algebraMap c)).1

theorem step_three (k : main_prop_structure) (hx : transcendental_extension_setup Ω x) (T : Finset K) : ∃ N : finite_intermediate_fields Ω x, alg_closed_char_zero_with_transcendental_ext Ω N.1 ∧ ∀ a ∈ T, a ∈ N.1 := by
  obtain ⟨N, -, h, -⟩ := (k.local_existence_main hx).level finite_intermediate_fields.app_bot T
  exact ⟨N, ((k.local_existence_main hx).nonempty_extension_existence_valuation_ideal_multiplicative_properties N).1, h⟩

theorem eval_term (k : main_prop_structure) (hx : transcendental_extension_setup Ω x) (C : Sub Ω x) : ∃ T : Finset K, ∀ N : finite_intermediate_fields Ω x, (∀ a ∈ T, a ∈ N.1) →
    ∀ a, algebraMap C.F K a ∈ N.1 := by
  obtain ⟨T, hT⟩ := (fin k hx C).fg_top
  refine ⟨T.image (algebraMap C.F K), fun N h a => ?_⟩
  have ha : a ∈ Submodule.span Ω⟮C.y⟯ (T : Set C.F) := hT ▸ trivial
  induction ha using Submodule.span_induction with
  | mem a ha => exact h _ (Finset.mem_image_of_mem _ ha)
  | zero => simp
  | add a a' _ _ h1 h2 => exact map_add (algebraMap C.F K) a a' ▸ add_mem h1 h2
  | smul c a _ h1 =>
    have h2 : algebraMap C.F K c ∈ Ω⟮x⟯ := by
      have := IntermediateField.adjoin_map Ω {C.y} (IsScalarTower.toAlgHom Ω C.F K)
      rw [Set.image_singleton, IsScalarTower.coe_toAlgHom', C.hy] at this
      exact this.le ⟨c, c.2, rfl⟩
    rw [Algebra.smul_def, map_mul]
    exact mul_mem (N.1.algebraMap_mem ⟨_, h2⟩) h1

def sub_2 (N : finite_intermediate_fields Ω x) (h : alg_closed_char_zero_with_transcendental_ext Ω N.1) : Sub Ω x :=
  @Sub.mk Ω K _ _ _ x N.1 _ _ _ (.of_algebraMap_eq fun _ => rfl) h ⟨x, N.1.algebraMap_mem (AdjoinSimple.gen Ω x)⟩ rfl

def hahn_series_algebra_map_eventual_arithmetic_properties (N : finite_intermediate_fields Ω x) (h : alg_closed_char_zero_with_transcendental_ext Ω N.1) (C : Sub Ω x) (hC : ∀ a, algebraMap C.F K a ∈ N.1) :
    C.F →ₐ[Ω] (sub_2 N h).F :=
  { (algebraMap C.F K).codRestrict N.1 hC with
    commutes' := fun c => Subtype.ext (IsScalarTower.algebraMap_apply Ω C.F K c).symm }

end prime_sum_bounded_measurable

theorem main_result_inter_section_integral_section_main : base_and_condition_implies_result := by
  intro k Ω K _ _ _ x hx
  refine ⟨?_, fun C => ⟨prime_sum_bounded_measurable.trans hx C, ?_⟩, fun C₁ C₂ T => ?_⟩
  · obtain ⟨N, h, -⟩ := prime_sum_bounded_measurable.step_three k hx ∅
    exact ⟨prime_sum_bounded_measurable.sub_2 N h⟩
  · have := prime_sum_bounded_measurable.fin k hx C
    exact finrank_pos
  obtain ⟨T₁, h₁⟩ := prime_sum_bounded_measurable.eval_term k hx C₁
  obtain ⟨T₂, h₂⟩ := prime_sum_bounded_measurable.eval_term k hx C₂
  obtain ⟨N, h, hN⟩ := prime_sum_bounded_measurable.step_three k hx (T ∪ (T₁ ∪ T₂))
  exact ⟨prime_sum_bounded_measurable.sub_2 N h, prime_sum_bounded_measurable.hahn_series_algebra_map_eventual_arithmetic_properties N h C₁ (h₁ N fun a ha => hN a (by simp [ha])),
    prime_sum_bounded_measurable.hahn_series_algebra_map_eventual_arithmetic_properties N h C₂ (h₂ N fun a ha => hN a (by simp [ha])), fun a ha => ⟨⟨a, hN a (by simp [ha])⟩, rfl⟩,
    fun _ => rfl, fun _ => rfl⟩

end bounded_height_framework.scheme_height_bounds.Inter
