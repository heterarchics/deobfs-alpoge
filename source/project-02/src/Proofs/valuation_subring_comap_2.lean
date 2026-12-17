import Proofs.incremental_valuation_approximation
import Proofs.ultrametric_valuation_frame
import Proofs.valuation_group_divisor

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds

open Module reduced_basis_valuation IntermediateField
open scoped NNReal Classical Matrix

set_option linter.unusedSectionVars false

variable {L Ω F K : Type} [Field L] [Field Ω] [Field F] [Field K] [Algebra L Ω] [Algebra Ω F] {t : Ω}

theorem valuation_le_iff_div_mem_extended_scheme_cofinal_bounds (V : ValuationSubring F) {a b : F} (hb : b ≠ 0) : V.valuation a ≤ V.valuation b ↔ a / b ∈ V := by
  rw [← V.valuation_le_one_iff, map_div₀, div_le_one₀ (zero_lt_iff.2 (by simpa using hb))]

theorem comap_valuation_le_iff_extended_scheme_cofinal_bounds (V : ValuationSubring K) (f : F →+* K) (a b : F) :
    (V.comap f).valuation a ≤ (V.comap f).valuation b ↔ V.valuation (f a) ≤ V.valuation (f b) := by
  by_cases hb : b = 0
  · simp [hb]
  · rw [valuation_le_iff_div_mem_extended_scheme_cofinal_bounds _ hb, valuation_le_iff_div_mem_extended_scheme_cofinal_bounds _ (by simpa using hb), ValuationSubring.mem_comap, map_div₀]

theorem comap_valuation_eq_iff_extended_scheme_cofinal_bounds (V : ValuationSubring K) (f : F →+* K) (a b : F) :
    (V.comap f).valuation a = (V.comap f).valuation b ↔ V.valuation (f a) = V.valuation (f b) := by
  simp only [le_antisymm_iff, comap_valuation_le_iff_extended_scheme_cofinal_bounds]

theorem comap_valuation_sup_achieved (V : ValuationSubring K) (f : F →+* K) {ι : Type} (s : Finset ι) (g : ι → F) :
    ∃ a, (a = 0 ∨ ∃ i ∈ s, a = g i) ∧ s.sup (fun i => (V.comap f).valuation (g i)) = (V.comap f).valuation a ∧
      s.sup (fun i => V.valuation (f (g i))) = V.valuation (f a) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · exact ⟨0, .inl rfl, by simp [bot_eq_zero], by simp [bot_eq_zero]⟩
  obtain ⟨i, hi, h⟩ := s.exists_max_image (fun i => V.valuation (f (g i))) hs
  exact ⟨g i, .inr ⟨i, hi, rfl⟩,
    le_antisymm (Finset.sup_le fun j hj => (comap_valuation_le_iff_extended_scheme_cofinal_bounds V f _ _).2 (h j hj))
      (Finset.le_sup (f := fun i => (V.comap f).valuation (g i)) hi),
    le_antisymm (Finset.sup_le h) (Finset.le_sup (f := fun i => V.valuation (f (g i))) hi)⟩

theorem mem_valuation_ideal_iff (V : ValuationSubring F) (s : Finset F) (a : F) :
    a ∈ energy_vector s V ↔ V.valuation a ≤ s.sup V.valuation := by
  constructor
  · intro h
    induction h using Submodule.span_induction with
    | mem x hx => exact Finset.le_sup hx
    | zero => simp
    | add x y _ _ hx hy => exact (V.valuation.map_add x y).trans (max_le hx hy)
    | smul c x _ hx =>
      have : c • x = (c : F) * x := rfl
      rw [this, map_mul]
      exact (mul_le_of_le_one_left' (V.valuation_le_one c)).trans hx
  · intro h
    rcases s.eq_empty_or_nonempty with rfl | hs
    · have : a = 0 := by simpa [bot_eq_zero] using h
      simp [this]
    obtain ⟨i, hi, e⟩ := s.exists_mem_eq_sup hs V.valuation
    obtain ⟨c, rfl⟩ := (V.valuation_le_iff _ _).1 (e ▸ h)
    exact Submodule.smul_mem _ c (Submodule.subset_span hi)

theorem valuation_ring_smul_mem {W : Type} [AddCommGroup W] [Module F W] {V : ValuationSubring F} {U : Submodule V W} {c : F}
    (hc : c ∈ V) {w : W} (hw : w ∈ U) : c • w ∈ U := U.smul_mem ⟨c, hc⟩ hw

theorem valuation_subring_trivial_or_special {V : ValuationSubring F} (h : ∀ a, algebraMap Ω F a ∈ V) : V = ⊤ ∨ ∃ y : valuation_subring_data_reduced_basis_valuation Ω F, y.R = V :=
  (em _).imp id fun h' => ⟨⟨V, h, h'⟩, rfl⟩

theorem valuation_le_iff_relation [alg_closed_char_zero_with_transcendental_ext Ω F] (hC : conjecture_bundle_reduced_basis_valuation) (y : valuation_subring_data_reduced_basis_valuation Ω F) {a b : F} (hb : b ≠ 0) :
    y.R.valuation a ≤ y.R.valuation b ↔ y.upper_tail_sup (y.to_fin_conversion b) a := by
  rw [valuation_le_iff_div_mem_extended_scheme_cofinal_bounds _ hb, hC.valuation_ring_char]
  by_cases ha : a = 0
  · simp [ha, valuation_subring_data_reduced_basis_valuation.upper_tail_sup]
  · rw [y.iff_le_valuation ha, y.iff_le_valuation (div_ne_zero ha hb), y.valuation_div_subtracts hC.valuation_log_index_multiplicative_height_valuation_decompositio ha hb, sub_nonneg]

theorem over_valuation_subring_extended_scheme_cofinal_bounds {b : ring_hom_data L t} {V : ValuationSubring F} (h : adjoin_simple_condition b.1 V) : Over L Ω V :=
  fun c => h _ (b.b_algebraMap_le_one c)

theorem nonempty_prop_monotone {p q : ring_hom_data L t → Prop} (h : generic_valuation_property p) (hpq : ∀ b, p b → q b) : generic_valuation_property q :=
  let ⟨a, h0, ha⟩ := h
  ⟨a, h0, fun b hb => hpq b (ha b hb)⟩

theorem generic_filter_finite_conj (extended_model : integral_valuation_structure L t) {ι : Type} (s : Finset ι) {p : ι → ring_hom_data L t → Prop}
    (h : ∀ i ∈ s, generic_valuation_property (p i)) : generic_valuation_property fun b => ∀ i ∈ s, p i b := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, by simp⟩
  | insert i s _ ih =>
    exact nonempty_prop_monotone (extended_model.both _ _ (h i (by simp)) (ih fun j hj => h j (by simp [hj]))) fun b hb => by
      simpa using hb

theorem valuation_bound_on_transcendental (extended_model : integral_valuation_structure L t) (s : Finset Ω) :
    generic_valuation_property fun b : ring_hom_data L t => ∀ a ∈ s, b.1 a ≤ 1 ∧ (a ≠ 0 → b.1 a = 1) :=
  generic_filter_finite_conj extended_model s fun a _ => by
    by_cases h : a = 0
    · exact ⟨1, one_ne_zero, by simp [h]⟩
    · exact ⟨a, h, fun b hb => ⟨hb.le, fun _ => hb⟩⟩

theorem nonempty_measurable_set (k : main_prop_structure) (h : transcendental_extension_setup L t) {p : ring_hom_data L t → Prop} (hp : generic_valuation_property p) : ∃ b, p b := by
  obtain ⟨s, hs⟩ := (k.local_existence_main h).finite finite_intermediate_fields.app_bot p hp
  obtain ⟨hc, π, hπ, hs', -⟩ := (k.local_existence_main h).nonempty_extension_existence_valuation_ideal_multiplicative_properties finite_intermediate_fields.app_bot
  obtain ⟨P, hP⟩ := @Infinite.exists_notMem_finset _ (@k.def_X.infinitely_many_valuations_2 L _ _ _ _ hc) (s.image π)
  obtain ⟨b, rfl⟩ := hπ P
  exact ⟨b, (hs b).resolve_right fun ⟨b', hb', e⟩ => hP (Finset.mem_image.2 ⟨b', hb', ((hs' b b').2 e).symm⟩)⟩

def quadratic_integral_bound {N N' : finite_intermediate_fields L t} (h : N.1 ≤ N'.1) (γ : Ω ≃ₐ[N'.1] Ω) : Ω ≃ₐ[N.1] Ω :=
  { γ.toRingEquiv with commutes' := fun a => γ.commutes ⟨a.1, h a.2⟩ }

theorem coercion_compat_galois_action {N N' : finite_intermediate_fields L t} (h : N.1 ≤ N'.1) (γ : Ω ≃ₐ[N'.1] Ω) (a : Ω) : quadratic_integral_bound h γ a = γ a := rfl

theorem bracketing_existence_bound (extended_model : integral_valuation_structure L t) {ι : Type} (s : Finset ι) (N : ι → finite_intermediate_fields L t) (N₀ : finite_intermediate_fields L t)
    (A : Finset Ω) : ∃ N' : finite_intermediate_fields L t, N₀.1 ≤ N'.1 ∧ (∀ i ∈ s, (N i).1 ≤ N'.1) ∧ (∀ a ∈ A, a ∈ N'.1) ∧
      IsGalois L⟮t⟯ N'.1 := by
  have : ∃ N₁ : finite_intermediate_fields L t, N₀.1 ≤ N₁.1 ∧ ∀ i ∈ s, (N i).1 ≤ N₁.1 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨N₀, le_rfl, by simp⟩
    | insert i s _ ih =>
      obtain ⟨N₁, h0, h1⟩ := ih
      have := N₁.2
      have := (N i).2
      refine ⟨⟨N₁.1 ⊔ (N i).1, inferInstance⟩, h0.trans le_sup_left, fun j hj => ?_⟩
      rcases Finset.mem_insert.1 hj with rfl | hj
      · exact le_sup_right
      · exact (h1 j hj).trans le_sup_left
  obtain ⟨N₁, h0, h1⟩ := this
  obtain ⟨N', h2, h3, h4⟩ := extended_model.level N₁ A
  exact ⟨N', h0.trans h2, fun i hi => (h1 i hi).trans h2, h3, h4⟩

def linear_map_from_kappa {ρ : ℕ} (κ : Fin ρ → Ω) : multiplicative_submultiplicative F ρ →ₗ[F] F × F where
  toFun := valuation_subring_ring_hom_quadratic_adjoin_valuation κ
  map_add' g g' := by simp [valuation_subring_ring_hom_quadratic_adjoin_valuation, Finset.sum_add_distrib]
  map_smul' c g := by simp [valuation_subring_ring_hom_quadratic_adjoin_valuation, Finset.mul_sum]

theorem linear_map_from_kappa_apply {ρ : ℕ} (κ : Fin ρ → Ω) (g : multiplicative_submultiplicative F ρ) : linear_map_from_kappa κ g = valuation_subring_ring_hom_quadratic_adjoin_valuation κ g := rfl

end bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds
