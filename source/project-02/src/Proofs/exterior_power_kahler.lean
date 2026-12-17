import Proofs.schanuel_main_implications

noncomputable section

namespace bounded_height_framework.schanuel_main

open bounded_height_framework.height_valuation_transfer

namespace wedge_product_well_defined

variable {L K : Type} [Field L] [Field K] [Algebra L K]

def ev {p : ℕ} (D : Fin p → Derivation L K K) : Module.Dual K (⋀[K]^p Ω[K⁄L]) :=
  exteriorPower.alternatingMapToDual K Ω[K⁄L] p fun a => (D a).liftKaehlerDifferential

lemma ev_on_wedge_element {p : ℕ} (D : Fin p → Derivation L K K) (y : Fin p → K) :
    ev D (bounded_height_framework.V.extended_scheme_height_properties.kaehler_differential_wedge L p y) = reindexed_matrix_det D y := by
  rw [ev, bounded_height_framework.V.extended_scheme_height_properties.kaehler_differential_wedge, exteriorPower.alternatingMapToDual_apply_ιMulti, reindexed_matrix_det,
    ← Matrix.det_transpose]
  congr 1
  ext i j
  simp

lemma ev_on_linear_combination {t p : ℕ} (D : Fin p → Derivation L K K) (c : Fin t → K) (y : Fin t → Fin p → K) :
    ev D (submodule_2 L c y) = ∑ a, c a * reindexed_matrix_det D (y a) := by
  simp [submodule_2, map_sum, map_smul, ev_on_wedge_element]

lemma zmodq_module_extension {p : ℕ} (ω : ⋀[K]^p Ω[K⁄L]) :
    ∃ (t : ℕ) (c : Fin t → K) (y : Fin t → Fin p → K), ω = submodule_2 L c y := by
  have h_deformation := exteriorPower.ιMulti_span_of_span (R := K) (n := p)
    (hs := KaehlerDifferential.span_range_derivation L K)
  have hω : ω ∈ Submodule.span K (exteriorPower.ιMulti K p ''
      {a | Set.range a ⊆ Set.range (KaehlerDifferential.D L K)}) := by
    rw [h_deformation]; trivial
  induction hω using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    choose y hy using fun i => ha ⟨i, rfl⟩
    have : a = fun i => KaehlerDifferential.D L K (y i) := funext fun i => (hy i).symm
    subst this
    exact ⟨1, fun _ => 1, fun _ => y, by simp [submodule_2, bounded_height_framework.V.extended_scheme_height_properties.kaehler_differential_wedge]⟩
  | zero => exact ⟨0, Fin.elim0, Fin.elim0, by simp [submodule_2]⟩
  | add x w _ _ hx hw =>
    obtain ⟨t, c, y, rfl⟩ := hx
    obtain ⟨t', c', y', rfl⟩ := hw
    refine ⟨t + t', Fin.append c c', Fin.append y y', ?_⟩
    simp [submodule_2, Fin.sum_univ_add, Fin.append_left, Fin.append_right]
  | smul r x _ hx =>
    obtain ⟨t, c, y, rfl⟩ := hx
    exact ⟨t, fun a => r * c a, y, by simp [submodule_2, Finset.smul_sum, mul_smul]⟩

def basis_from_derivations {n : ℕ} {D : Fin n → Derivation L K K} {z : Fin n → K} (h : lattice_pairing_integer_def D z) :
    Module.Basis (Fin n) K Ω[K⁄L] :=
  Module.Basis.mk (v := fun i => KaehlerDifferential.D L K (z i))
    (by
      rw [Fintype.linearIndependent_iff]
      intro g hg k
      have := congrArg (D k).liftKaehlerDifferential hg
      simpa [map_sum, h.1] using this)
    (by
      refine le_trans (le_of_eq (KaehlerDifferential.span_range_derivation L K).symm) ?_
      rw [Submodule.span_le]
      rintro _ ⟨w, rfl⟩
      rw [h.2 w]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))

lemma basis_repr_gives_derivations {n : ℕ} {D : Fin n → Derivation L K K} {z : Fin n → K} (h : lattice_pairing_integer_def D z)
    (w : K) (k : Fin n) : (basis_from_derivations h).repr (KaehlerDifferential.D L K w) k = D k w := by
  have e : KaehlerDifferential.D L K w = ∑ i, D i w • basis_from_derivations h i := by
    rw [h.2 w]; simp [basis_from_derivations]
  rw [e, Module.Basis.repr_sum_self]

lemma basis_repr_of_aeval {t p n : ℕ} {D : Fin n → Derivation L K K} {z : Fin n → K} (h : lattice_pairing_integer_def D z)
    (c : Fin t → K) (y : Fin t → Fin p → K) (s : Set.powersetCard (Fin n) p) :
    ((basis_from_derivations h).exteriorPower p).repr (submodule_2 L c y) s =
      ∑ a, c a * reindexed_matrix_det (D ∘ ⇑(Set.powersetCard.ofFinEmbEquiv.symm s)) (y a) := by
  rw [exteriorPower.basis_repr_apply]
  simp only [submodule_2, map_sum, map_smul, smul_eq_mul, bounded_height_framework.V.extended_scheme_height_properties.kaehler_differential_wedge,
    exteriorPower.ιMultiDual_apply_ιMulti, Module.Basis.coord_apply, basis_repr_gives_derivations, reindexed_matrix_det]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Matrix.det_transpose]
  rfl

end wedge_product_well_defined

theorem wedge_product_well_defined : wedge_well_defined_property := by
  intro L K _ _ _ _ p
  refine ⟨fun ω => wedge_product_well_defined.zmodq_module_extension ω,
    fun t t' c y c' y' => ⟨fun hf D => ?_, fun n D z h left_kernel_of_one_minus_eps => ?_⟩⟩
  · have := congrArg (wedge_product_well_defined.ev D) hf
    simpa [wedge_product_well_defined.ev_on_linear_combination] using this
  · refine ((wedge_product_well_defined.basis_from_derivations h).exteriorPower p).ext_elem_iff.mpr fun s => ?_
    rw [wedge_product_well_defined.basis_repr_of_aeval, wedge_product_well_defined.basis_repr_of_aeval]
    exact left_kernel_of_one_minus_eps _ (Set.powersetCard.ofFinEmbEquiv.symm s).injective

end bounded_height_framework.schanuel_main
