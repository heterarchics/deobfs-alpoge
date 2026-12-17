import Proofs.ultrametric_valuation_frame
import Proofs.valuation_extension_2

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.main_theorems_and_valuation_conditions

open Module reduced_basis_valuation IntermediateField
open scoped NNReal Classical Matrix

namespace main_result_holds_5

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

def tag_of (h : transcendental_extension_setup L t) (s : Finset Ω) : finite_intermediate_fields L t :=
  ⟨IntermediateField.adjoin L⟮t⟯ (s : Set Ω), by
    have := h.alg
    exact IntermediateField.finiteDimensional_adjoin fun x _ =>
      (Algebra.IsAlgebraic.isAlgebraic x).isIntegral⟩

theorem mem_adjoin_finset (h : transcendental_extension_setup L t) {s : Finset Ω} {x : Ω} (hx : x ∈ s) : x ∈ (tag_of h s).1 :=
  IntermediateField.subset_adjoin _ _ hx

theorem adjoin_finset_le (h : transcendental_extension_setup L t) {s : Finset Ω} {N : finite_intermediate_fields L t} (hs : ∀ x ∈ s, x ∈ N.1) :
    (tag_of h s).1 ≤ N.1 :=
  IntermediateField.adjoin_le_iff.mpr fun x hx => hs x hx

theorem frame_R_characterization (k : main_prop_structure) (h : transcendental_extension_setup L t) (N : finite_intermediate_fields L t) (π : ring_hom_data L t → valuation_subring_data_reduced_basis_valuation L N.1)
    (add_order_eq_n : ∀ b (a : N.1), neg_log (b.1 a) = (π b).to_fin_conversion a * b.stdBasis_x N) [alg_closed_char_zero_with_transcendental_ext L N.1] (b : ring_hom_data L t)
    (x : N.1) : x ∈ (π b).R ↔ b.1 x ≤ 1 := by
  rw [k.def_X.valuation_ring_char L N.1 (π b) x]
  unfold valuation_subring_data_reduced_basis_valuation.upper_tail_sup
  by_cases hx : x = 0
  · subst hx
    simp
  have hx' : (x : Ω) ≠ 0 := fun h0 => hx (Subtype.ext h0)
  have hb : 0 < b.1 (x : Ω) := by
    rw [pos_iff_ne_zero]
    exact (Valuation.ne_zero_iff _).mpr hx'
  have hu := ((k.local_existence_main h).pair_AD_satisfies N b).1
  have hl := add_order_eq_n b x
  unfold neg_log at hl
  simp only [hx, false_or]
  have hb' : (0 : ℝ) < (b.1 (x : Ω) : ℝ) := by exact_mod_cast hb
  constructor
  · intro ho
    have h1 : (0 : ℝ) ≤ ((π b).to_fin_conversion x : ℝ) * b.stdBasis_x N :=
      mul_nonneg (by exact_mod_cast ho) hu.le
    have h2 : Real.log (b.1 (x : Ω) : ℝ) ≤ 0 := by linarith
    have h3 : (b.1 (x : Ω) : ℝ) ≤ 1 := (Real.log_nonpos_iff hb'.le).mp h2
    exact_mod_cast h3
  · intro hle
    have h3 : (b.1 (x : Ω) : ℝ) ≤ 1 := by exact_mod_cast hle
    have h2 : Real.log (b.1 (x : Ω) : ℝ) ≤ 0 := (Real.log_nonpos_iff hb'.le).mpr h3
    have h1 : (0 : ℝ) ≤ ((π b).to_fin_conversion x : ℝ) * b.stdBasis_x N := by linarith
    have h4 : (0 : ℝ) ≤ ((π b).to_fin_conversion x : ℝ) := nonneg_of_mul_nonneg_left h1 hu
    exact_mod_cast h4

theorem eq_of_radius_eq {k F : Type} [Field k] [Field F] [Algebra k F] (P Q : valuation_subring_data_reduced_basis_valuation k F)
    (hPQ : P.R = Q.R) : P = Q := by
  cases P
  cases Q
  cases hPQ
  rfl

theorem equivalent_bounded_elements (k : main_prop_structure) (h : transcendental_extension_setup L t) (N : finite_intermediate_fields L t) (b b' : ring_hom_data L t)
    (h_place_height_2 : ∀ x ∈ N.1, b.1 x ≤ 1 ↔ b'.1 x ≤ 1) : ring_hom_data.equivalent_characters N b b' := by
  obtain ⟨hc, π, -, hiff, add_order_eq_n, -⟩ := (k.local_existence_main h).nonempty_extension_existence_valuation_ideal_multiplicative_properties N
  have := hc
  rw [← hiff]
  apply eq_of_radius_eq
  ext x
  rw [frame_R_characterization k h N π add_order_eq_n, frame_R_characterization k h N π add_order_eq_n]
  exact h_place_height_2 x x.2

theorem nonempty_scheme_height_bounds (k : main_prop_structure) (h : transcendental_extension_setup L t) {K : Type} [Field K] [Algebra Ω K]
    (V : ValuationSubring K) (hV : Over L Ω V) (N : finite_intermediate_fields L t) (a : Ω) (ha : a ∈ N.1)
    (vars_subset_v : algebraMap Ω K a ∉ V) : ∃ b : ring_hom_data L t, ∀ x ∈ N.1, b.1 x ≤ 1 ↔ algebraMap Ω K x ∈ V := by
  obtain ⟨hc, π, hsurj, -, add_order_eq_n, -⟩ := (k.local_existence_main h).nonempty_extension_existence_valuation_ideal_multiplicative_properties N
  have := hc
  let R : ValuationSubring N.1 := V.comap ((algebraMap Ω K).comp (algebraMap N.1 Ω))
  have hR : ∀ x : N.1, x ∈ R ↔ algebraMap Ω K x ∈ V := fun x => Iff.rfl
  let P : valuation_subring_data_reduced_basis_valuation L N.1 :=
    { R := R
      h_algebra_map_mem_3 := fun c => by
        rw [hR]
        exact hV c
      ne_top := fun htop => vars_subset_v (by
        have : (⟨a, ha⟩ : N.1) ∈ R := by rw [htop]; exact ValuationSubring.mem_top _
        exact (hR _).mp this) }
  obtain ⟨b, hb⟩ := hsurj P
  refine ⟨b, fun x hx => ?_⟩
  have := frame_R_characterization k h N π add_order_eq_n b ⟨x, hx⟩
  rw [hb] at this
  exact this.symm.trans (hR ⟨x, hx⟩)

end main_result_holds_5

namespace main_result_holds_5

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

theorem exists_global_bounded_element_for_valuation (k : main_prop_structure) (h : transcendental_extension_setup L t) {K : Type} [Field K] [Algebra Ω K]
    (V : ValuationSubring K) (hV : Over L Ω V) (a : Ω) (vars_subset_v : algebraMap Ω K a ∉ V) :
    ∃ b : ring_hom_data L t, ∀ x, b.1 x ≤ 1 ↔ algebraMap Ω K x ∈ V := by
  have hD : ∀ s : Finset Ω, ∃ b : ring_hom_data L t,
      ∀ x ∈ (tag_of h (insert a s)).1, b.1 x ≤ 1 ↔ algebraMap Ω K x ∈ V := fun s =>
    nonempty_scheme_height_bounds k h V hV _ a (mem_adjoin_finset h (Finset.mem_insert_self a s)) vars_subset_v
  choose B hB using hD
  let f : Ω → ℝ≥0 := fun x => (B {x}).1 x
  have hf : ∀ s x, x ∈ (tag_of h (insert a s)).1 → f x = (B s).1 x := by
    intro s x hx
    have hle : (tag_of h (insert a {x})).1 ≤ (tag_of h (insert a s)).1 := by
      apply adjoin_finset_le
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact mem_adjoin_finset h (Finset.mem_insert_self _ _)
      · rw [Finset.mem_singleton.mp hy]
        exact hx
    have hs := equivalent_bounded_elements k h (tag_of h (insert a {x})) (B {x}) (B s) fun y hy =>
      (hB {x} y hy).trans (hB s y (hle hy)).symm
    exact hs x (mem_adjoin_finset h (by simp))
  have opaque_X_property_from_group_data : ∀ s x, x ∈ s → x ∈ (tag_of h (insert a s)).1 := fun s x hx =>
    mem_adjoin_finset h (Finset.mem_insert_of_mem hx)
  let v : Valuation Ω ℝ≥0 :=
    { toFun := f
      map_zero' := by
        show (B {0}).1 0 = 0
        exact map_zero _
      map_one' := by
        show (B {1}).1 1 = 1
        exact map_one _
      map_mul' := fun x y => by
        have hx := opaque_X_property_from_group_data {x, y} x (by simp)
        have hy := opaque_X_property_from_group_data {x, y} y (by simp)
        show f (x * y) = f x * f y
        rw [hf {x, y} x hx, hf {x, y} y hy, hf {x, y} (x * y) (mul_mem hx hy), map_mul]
      map_add_le_max' := fun x y => by
        have hx := opaque_X_property_from_group_data {x, y} x (by simp)
        have hy := opaque_X_property_from_group_data {x, y} y (by simp)
        show f (x + y) ≤ max (f x) (f y)
        rw [hf {x, y} x hx, hf {x, y} y hy, hf {x, y} (x + y) (add_mem hx hy)]
        exact Valuation.map_add _ _ _ }
  have frame_derivative_formula : ∀ x, v x = f x := fun _ => rfl
  have hcst : ∀ (N : finite_intermediate_fields L t) (c : L), algebraMap L Ω c ∈ N.1 := fun N c =>
    N.1.algebraMap_mem ⟨algebraMap L Ω c, L⟮t⟯.algebraMap_mem c⟩
  have ht : ∀ N : finite_intermediate_fields L t, t ∈ N.1 := fun N =>
    N.1.algebraMap_mem ⟨t, IntermediateField.mem_adjoin_simple_self L t⟩
  have homogeneous_submodule_as_span : (∀ c : L, c ≠ 0 → v (algebraMap L Ω c) = 1) ∧
      (neg_log (v t) = -1 ∨ ∃ c : L, neg_log (v (t - algebraMap L Ω c)) = 1) := by
    refine ⟨fun c hc => ?_, ?_⟩
    · rw [frame_derivative_formula, hf ∅ _ (hcst _ c)]
      exact (B ∅).2.1 c hc
    · have h2 := (B ∅).2.2
      rw [frame_derivative_formula, hf ∅ t (ht _)]
      simp only [frame_derivative_formula]
      rcases h2 with h2 | ⟨c, hc⟩
      · exact Or.inl h2
      · refine Or.inr ⟨c, ?_⟩
        rw [hf ∅ _ (sub_mem (ht _) (hcst _ c))]
        exact hc
  refine ⟨⟨v, homogeneous_submodule_as_span⟩, fun x => ?_⟩
  show f x ≤ 1 ↔ _
  exact hB {x} x (opaque_X_property_from_group_data {x} x (by simp))

end main_result_holds_5

theorem main_result_holds_5 : main_theorem_statement_a := by
  intro k L Ω _ _ _ t h K _ _ V
  refine ⟨⟨fun hV => ?_, fun ⟨b, hb⟩ c => ?_⟩, fun b hb => ?_⟩
  · by_cases cubic_diophantine_bound_for_helper_fn : ∀ a : Ω, algebraMap Ω K a ∈ V
    · obtain ⟨b⟩ := k.nonempty_scheme_height_bounds h
      exact ⟨b, fun a _ => cubic_diophantine_bound_for_helper_fn a⟩
    · push Not at cubic_diophantine_bound_for_helper_fn
      obtain ⟨a, vars_subset_v⟩ := cubic_diophantine_bound_for_helper_fn
      obtain ⟨b, hb⟩ := main_result_holds_5.exists_global_bounded_element_for_valuation k h V hV a vars_subset_v
      exact ⟨b, fun x hx => (hb x).mp hx⟩
  · show algebraMap Ω K (algebraMap L Ω c) ∈ V
    apply hb
    by_cases hc : c = 0
    · simp [hc]
    · exact (b.2.1 c hc).le
  · by_cases cubic_diophantine_bound_for_helper_fn : ∀ a : Ω, algebraMap Ω K a ∈ V
    · exact Or.inl cubic_diophantine_bound_for_helper_fn
    refine Or.inr fun c => ⟨fun hc => ?_, hb c⟩
    by_contra hbc
    push Not at hbc
    apply cubic_diophantine_bound_for_helper_fn
    intro d
    have hc0 : c ≠ 0 := by
      rintro rfl
      simp at hbc
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (b.1 d) hbc
    have hpos : 0 < b.1 c ^ n := pow_pos (lt_trans zero_lt_one hbc) n
    have hq : b.1 (d / c ^ n) ≤ 1 := by
      rw [map_div₀, map_pow]
      exact (div_le_one₀ hpos).mpr hn.le
    have hd : d = c ^ n * (d / c ^ n) := by
      field_simp
    rw [hd, map_mul, map_pow]
    exact V.mul_mem _ _ (V.pow_mem hc n) (hb _ hq)

end bounded_height_framework.scheme_height_bounds.main_theorems_and_valuation_conditions
