import Proofs.sigma_embedding_bounds
import Proofs.valuation_subring_comap_2

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds.mordell_heights_and_laurent_derivatives

open reduced_basis_valuation
open scoped Classical

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]
  {ι : Type} [Fintype ι]

variable (Ω) in
def bounded_hull (s : ι → F) (l : ι → L) : F := ∑ i, card_le_pow_self Ω (l i) * s i

lemma construction_additive (s : ι → F) (l l' : ι → L) : bounded_hull Ω s (l + l') = bounded_hull Ω s l + bounded_hull Ω s l' := by
  simp [bounded_hull, card_le_pow_self, add_mul, Finset.sum_add_distrib]

lemma negative_part_smul (s : ι → F) (c : L) (l : ι → L) : bounded_hull Ω s (c • l) = card_le_pow_self Ω c * bounded_hull Ω s l := by
  simp [bounded_hull, card_le_pow_self, Finset.mul_sum, mul_assoc]

lemma fst_divisor_height_single (s : ι → F) (j : ι) : bounded_hull Ω s (Pi.single j (1 : L)) = s j := by
  simp [bounded_hull, card_le_pow_self, Pi.single_apply]

variable (L Ω) in
def submodule_of_predicate (s : ι → F) (P : F → Prop) (h0 : P 0) (bound_add_diophantine_approximation_bounds_7 : ∀ a b, P a → P b → P (a + b))
    (aeval_scaling_homogeneous_norm_and_integral_dependence : ∀ (c : L) a, P a → P (card_le_pow_self Ω c * a)) : Submodule L (ι → L) where
  carrier := {l | P (bounded_hull Ω s l)}
  zero_mem' := by simpa [bounded_hull, card_le_pow_self] using h0
  add_mem' := fun {a b} ha hb => by
    show P (bounded_hull Ω s (a + b))
    rw [construction_additive]
    exact bound_add_diophantine_approximation_bounds_7 _ _ ha hb
  smul_mem' := fun c l hl => by
    show P (bounded_hull Ω s (c • l))
    rw [negative_part_smul]
    exact aeval_scaling_homogeneous_norm_and_integral_dependence c _ hl

lemma not_predicate_yields_complement (s : ι → F) (P : F → Prop) (h0 : P 0) (bound_add_diophantine_approximation_bounds_7 : ∀ a b, P a → P b → P (a + b))
    (aeval_scaling_homogeneous_norm_and_integral_dependence : ∀ (c : L) a, P a → P (card_le_pow_self Ω c * a)) (v : ι → L) (frame_derivative_formula : ¬ P (bounded_hull Ω s v)) :
    almost_every_def L Ω s fun q => ¬ P q := by
  obtain ⟨f, hfv, hle⟩ :=
    Submodule.exists_le_ker_of_notMem (p := submodule_of_predicate L Ω s P h0 bound_add_diophantine_approximation_bounds_7 aeval_scaling_homogeneous_norm_and_integral_dependence) (v := v) frame_derivative_formula
  set z : ι → L := fun i => f fun j => if i = j then 1 else 0
  have hf : ∀ l, f l = l ⬝ᵥ z := fun l => by
    rw [LinearMap.pi_apply_eq_sum_univ f l]
    simp [dotProduct, z]
  refine ⟨{z}, fun h => hfv ?_, fun l hl hP => hl z (Finset.mem_singleton_self z) ?_⟩
  · rw [hf, ← Finset.mem_singleton.mp h, dotProduct_zero]
  · rw [← hf]
    exact LinearMap.mem_ker.mp (hle (show l ∈ submodule_of_predicate L Ω s P h0 bound_add_diophantine_approximation_bounds_7 aeval_scaling_homogeneous_norm_and_integral_dependence from hP))

variable (L) in
lemma universal_predicate_in_filter (s : ι → F) (p : F → Prop) (h : ∀ l : ι → L, p (bounded_hull Ω s l)) : almost_every_def L Ω s p :=
  ⟨∅, by simp, fun l _ => h l⟩

lemma filter_and_x {s : ι → F} {p p' : F → Prop} (h : almost_every_def L Ω s p) (h' : almost_every_def L Ω s p') :
    almost_every_def L Ω s fun q => p q ∧ p' q := by
  obtain ⟨Z, morphism_evaluation_at_points, hp⟩ := h
  obtain ⟨Z', hZ', hp'⟩ := h'
  refine ⟨Z ∪ Z', by simp [morphism_evaluation_at_points, hZ'], fun l hl => ⟨hp l fun z hz => hl z ?_, hp' l fun z hz => hl z ?_⟩⟩
  · exact Finset.mem_union_left _ hz
  · exact Finset.mem_union_right _ hz

lemma siege_monotone {s : ι → F} {p p' : F → Prop} (h : almost_every_def L Ω s p) (hp : ∀ q, p q → p' q) :
    almost_every_def L Ω s p' := by
  obtain ⟨Z, morphism_evaluation_at_points, h⟩ := h
  exact ⟨Z, morphism_evaluation_at_points, fun l hl => hp _ (h l hl)⟩

lemma filter_finset_and {α : Type} (s : ι → F) (𝒱 : Finset α) (p : α → F → Prop)
    (h : ∀ V ∈ 𝒱, almost_every_def L Ω s (p V)) : almost_every_def L Ω s fun q => ∀ V ∈ 𝒱, p V q := by
  induction 𝒱 using Finset.induction_on with
  | empty => exact universal_predicate_in_filter L s _ fun l V hV => absurd hV (Finset.notMem_empty V)
  | insert a S _ ih =>
    refine siege_monotone (filter_and_x (h a (Finset.mem_insert_self a S))
      (ih fun V hV => h V (Finset.mem_insert_of_mem hV))) fun q hq V hV => ?_
    rcases Finset.mem_insert.mp hV with rfl | hV
    · exact hq.1
    · exact hq.2 V hV

variable (L) in
def orthogonal_complement_submodule_weighted_sum_generic_filter (z : ι → L) : Submodule L (ι → L) where
  carrier := {l | l ⬝ᵥ z = 0}
  zero_mem' := by simp
  add_mem' := fun {a b} (ha : a ⬝ᵥ z = 0) (hb : b ⬝ᵥ z = 0) => by
    show (a + b) ⬝ᵥ z = 0
    rw [add_dotProduct, ha, hb, add_zero]
  smul_mem' := fun c l (hl : l ⬝ᵥ z = 0) => by
    show (c • l) ⬝ᵥ z = 0
    rw [smul_dotProduct, hl, smul_zero]

lemma filter_nonempty_witness [Infinite L] (s : ι → F) (p : F → Prop) (h : almost_every_def L Ω s p) :
    ∃ l : ι → L, p (bounded_hull Ω s l) := by
  obtain ⟨Z, morphism_evaluation_at_points, hp⟩ := h
  have htop : ⊤ ∉ Z.image (orthogonal_complement_submodule_weighted_sum_generic_filter L) := by
    simp only [Finset.mem_image, not_exists, not_and]
    intro z hz he
    obtain ⟨j, hj⟩ := Function.ne_iff.mp (ne_of_mem_of_not_mem hz morphism_evaluation_at_points)
    have hmem : Pi.single j (1 : L) ∈ orthogonal_complement_submodule_weighted_sum_generic_filter L z := he ▸ Submodule.mem_top
    exact hj (by simpa [orthogonal_complement_submodule_weighted_sum_generic_filter, single_dotProduct] using hmem)
  obtain ⟨l, hl⟩ := (Set.ne_univ_iff_exists_notMem _).mp
    (Subspace.biUnion_ne_univ_of_top_notMem htop)
  refine ⟨l, hp l fun z hz h0 => hl ?_⟩
  simp only [Set.mem_iUnion]
  exact ⟨orthogonal_complement_submodule_weighted_sum_generic_filter L z, Finset.mem_image_of_mem _ hz, h0⟩

end bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds.mordell_heights_and_laurent_derivatives

namespace bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds

open reduced_basis_valuation mordell_heights_and_laurent_derivatives
open scoped Classical

theorem valuation_subring_linear_dependence_criterion_extended_scheme_cofinal_bounds_2 : prop_alias := by
  intro L Ω F _ _ _ _ _ _ ι _ s
  refine ⟨fun p hp => filter_nonempty_witness s p hp, fun hs 𝒱 over_field => ?_⟩
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hs
  have kernel_nonzero : almost_every_def L Ω s fun q => q ≠ 0 :=
    not_predicate_yields_complement (Ω := Ω) s (fun q => q = 0) rfl (fun a b ha hb => by rw [ha, hb, add_zero])
      (fun c a ha => by rw [ha, mul_zero]) (Pi.single j 1) (by rw [fst_divisor_height_single]; exact hj)
  refine siege_monotone (filter_and_x kernel_nonzero (filter_finset_and s 𝒱 _ fun V hV => ?_)) fun q hq => hq
  set m := Finset.univ.sup fun i => V.valuation (s i) with hm
  have hc : ∀ c : L, V.valuation (card_le_pow_self Ω c : F) ≤ 1 := fun c =>
    (V.valuation_le_one_iff _).mpr (over_field V hV c)
  have hjm : V.valuation (s j) ≤ m := Finset.le_sup (f := fun i => V.valuation (s i))
    (Finset.mem_univ j)
  have hm0 : 0 < m := lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hj)) hjm
  obtain ⟨i0, -, kernel_preservation_bounded_height_polynomials_and_eigenform_exi⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨j, Finset.mem_univ j⟩
    fun i => V.valuation (s i)
  have hlt : almost_every_def L Ω s fun q => ¬ V.valuation q < m :=
    not_predicate_yields_complement s (fun q => V.valuation q < m) (by simpa using hm0)
      (fun a b ha hb => Valuation.map_add_lt _ ha hb)
      (fun c a ha => by
        rw [Valuation.map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' (hc c)) ha)
      (Pi.single i0 1) (by rw [fst_divisor_height_single, ← kernel_preservation_bounded_height_polynomials_and_eigenform_exi]; exact lt_irrefl _)
  have hle : almost_every_def L Ω s fun q => V.valuation q ≤ m :=
    universal_predicate_in_filter L s _ fun l => Valuation.map_sum_le _ fun i _ => by
      rw [Valuation.map_mul]
      exact (mul_le_of_le_one_left' (hc (l i))).trans
        (Finset.le_sup (f := fun i => V.valuation (s i)) (Finset.mem_univ i))
  exact siege_monotone (filter_and_x hle hlt) fun q hq => le_antisymm hq.1 (not_lt.mp hq.2)

end bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds
