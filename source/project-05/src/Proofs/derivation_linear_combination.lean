module
public import Proofs.valuation_height_bound_2
public import Proofs.derivation_extension_kernel

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main
namespace growth_derivations_and_transcendence
open MvPolynomial

variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
  {ω : gluing_data_structure_derivation_height_main ρ} {K : Type} [Field K] [Algebra k K] {o : Fin (r + 1)} {ξ : Fin (r + 1) → K}

private theorem sum_derivations_apply_pointwise_growth_derivations_and_transcendence {n : ℕ} (f : Fin n → Derivation k K K) (y : K) :
    (∑ j, f j) y = ∑ j, f j y :=
  map_sum (AddMonoidHom.mk' (fun D : Derivation k K K => D y) fun _ _ => rfl) f Finset.univ

private theorem valuation_additive_on_ideal {n : ℕ} (a : Fin ω.g) (c : Fin n → K) (D : Fin n → Derivation k K K) :
    ω.gen_element_of_index_schanuel_main_existence a o ξ ⇑(∑ s, c s • D s) = ∑ s, c s * ω.gen_element_of_index_schanuel_main_existence a o ξ ⇑(D s) := by
  simp only [gluing_data_structure_derivation_height_main.gen_element_of_index_schanuel_main_existence, sum_derivations_apply_pointwise_growth_derivations_and_transcendence, Derivation.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun l _ => by ring

theorem existence_of_standard_basis (Φ₀ : ω.good_basis_structure_derivation_height_main o ξ) :
    ∃ (Φ : ω.good_basis_structure_derivation_height_main o ξ) (a : Fin Φ.n → Fin ω.g), ∀ i j, Φ.e i (a j) = if i = j then 1 else 0 := by
  classical
  obtain ⟨m, e', σ, hmem, h_height_bound_24, hrep⟩ := derivation_extension_and_kernel_structure.submodule_dual_basis_decomposition (Submodule.span k (Set.range Φ₀.e))
  choose β hβ using fun s => (Submodule.mem_span_range_iff_exists_fun k).mp (hmem s)
  have hγ : ∀ i j, ∑ s, Φ₀.e i (σ s) * β s j = if i = j then 1 else 0 := by
    intro i j
    have hi := hrep (Φ₀.e i) (Submodule.subset_span ⟨i, rfl⟩)
    refine sub_eq_zero.mp (Fintype.linearIndependent_iff.mp Φ₀.independent
      (fun j => ∑ s, Φ₀.e i (σ s) * β s j - if i = j then 1 else 0) ?_ j)
    simp only [sub_smul, Finset.sum_sub_distrib, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
      Finset.mem_univ, if_true, sub_eq_zero]
    conv_rhs => rw [hi]
    simp only [← hβ, Finset.smul_sum, smul_smul, Finset.sum_smul]
    exact Finset.sum_comm
  obtain ⟨D', hD'⟩ : ∃ D' : Fin m → Derivation k K K, ∀ s, D' s = ∑ i, algebraMap k K (β s i) • Φ₀.D i :=
    ⟨_, fun _ => rfl⟩
  have complex_sign_to_zmod2 : ∀ s a, ω.gen_element_of_index_schanuel_main_existence a o ξ (D' s) = algebraMap k K (e' s a) := by
    intro s a
    have h1 : e' s a = ∑ i, β s i * Φ₀.e i a := by
      rw [← hβ s]
      simp [Finset.sum_apply]
    rw [hD', valuation_additive_on_ideal, h1]
    simp [Φ₀.coloring_product_expansion]
  have hli : LinearIndependent K D' := by
    rw [Fintype.linearIndependent_iff]
    intro c hc t
    have h := congrArg (fun D : Derivation k K K => ω.gen_element_of_index_schanuel_main_existence (σ t) o ξ D) hc
    simp only [valuation_additive_on_ideal, complex_sign_to_zmod2, h_height_bound_24] at h
    simpa [gluing_data_structure_derivation_height_main.gen_element_of_index_schanuel_main_existence] using h
  have homogeneous_submodule_as_span : ⊤ ≤ Submodule.span K (Set.range D') := by
    rw [← Φ₀.D.span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have h : Φ₀.D i = ∑ s, algebraMap k K (Φ₀.e i (σ s)) • D' s := by
      simp only [hD', Finset.smul_sum, smul_smul, ← map_mul]
      rw [Finset.sum_comm]
      simp only [← Finset.sum_smul, ← map_sum, hγ]
      simp [apply_ite (algebraMap k K), ite_smul]
    rw [h]
    exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
  refine ⟨⟨Φ₀.rename_to_expanded_vars_extension_existence_and_growth_bounds, Φ₀.adjoin, m, Module.Basis.mk hli homogeneous_submodule_as_span, e', ?_, ?_, ?_⟩, σ, h_height_bound_24⟩
  · refine Fintype.linearIndependent_iff.mpr fun c hc t => ?_
    have h := congrFun hc (σ t)
    simpa [Finset.sum_apply, h_height_bound_24] using h
  · intro s a
    simpa using complex_sign_to_zmod2 s a
  · intro b hb s l
    simp only [Module.Basis.mk_apply, hD', sum_derivations_apply_pointwise_growth_derivations_and_transcendence, Derivation.smul_apply, smul_eq_mul]
    exact Subalgebra.sum_mem _ fun i _ =>
      Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (Φ₀.regular b hb i l)

end growth_derivations_and_transcendence
end valuation_height_bounds_4.derivation_height_main
