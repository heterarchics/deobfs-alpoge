module
public import Proofs.algebraic_independence_bounding
public import Proofs.fast_growing_dependence_bounds

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main.transcendence_derivation_height
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

private theorem matrix_det_in_valuation_subring_derivation_logarithmic_matrix {K : Type} [Field K] [CharZero K] (L : IntermediateField ℚ K)
    {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n K) (h : ∀ i j, A i j ∈ L) : A.det ∈ L := by
  rw [Matrix.det_apply]
  refine sum_mem fun π _ => ?_
  rw [Units.smul_def]
  exact zsmul_mem (prod_mem fun i _ => h _ _) _

private theorem evaluation_divisibility_monotone {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (hg : g ≤ g')
    (h : bounded_dependence_with_constant g y x) : bounded_dependence_with_constant g' y x := by
  obtain ⟨H, hH, ⟨hd, hc⟩, h0⟩ := h
  exact ⟨H, hH, ⟨hd.trans hg, hc.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩, h0⟩

theorem dual_basis_height_bound_transcendence_derivation_height {G : ℕ → ℕ} (hG : size_bound_class.entropy_admissibility G) (h_thousand_le : good_function_structure_probabilistic_independence_bounds G) {K : Type} [Field K] [CharZero K]
    {τ : Type} [Fintype τ] {y : τ → K} (hy : AlgebraicIndependent ℚ y) {m : ℕ} (L : IntermediateField ℚ K)
    {ι : Type} [Fintype ι] {d q : ℕ} (V : ι → Fin d → K) (hn : Fintype.card ι ≤ m) (hV : ∀ t a, V t a ∈ L ∧ bounded_dependence_with_constant m y (V t a))
    (e : Fin q → Fin d → K) (σ : Fin q → Fin d) (he : ∀ s, e s ∈ Submodule.span K (Set.range V))
    (hδ : ∀ s s', e s (σ s') = if s = s' then 1 else 0)
    (h_deformation : ∀ v ∈ Submodule.span K (Set.range V), v = ∑ s, v (σ s) • e s) :
    (∀ s, ∃ c : ι → K, (∀ t, c t ∈ L) ∧ e s = ∑ t, c t • V t) ∧
      ∀ s a, e s a ∈ L ∧ bounded_dependence_with_constant (G^[3] m) y (e s a) := by
  classical
  let E : alg_indep_data_algebraic_independence_bounding := { K := K, τ := τ, y := y, indep := hy }
  obtain ⟨h_extra_34, h_intro_var_38, -⟩ := hG
  let p : ι → Fin q → K := fun t k => V t (σ k)
  have hp : Submodule.span K (Set.range p) = ⊤ := by
    refine eq_top_iff.2 ?_
    rw [← (Pi.basisFun K (Fin q)).span_eq]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨s, rfl⟩
    have hm := Submodule.mem_map_of_mem (f := LinearMap.funLeft K K σ) (he s)
    rw [Submodule.map_span, ← Set.range_comp] at hm
    have hbs : (Pi.basisFun K (Fin q)) s = LinearMap.funLeft K K σ (e s) := by
      funext k
      simp [LinearMap.funLeft_apply, hδ, Pi.single_apply, eq_comm]
    have hr : (⇑(LinearMap.funLeft K K σ) ∘ V) = p := rfl
    rw [hr] at hm
    show _ ∈ Submodule.span K (Set.range p)
    rw [hbs]
    exact hm
  obtain ⟨κ, a, ha, homogeneous_submodule_as_span, hli⟩ := exists_linearIndependent' K p
  let b : Module.Basis κ K (Fin q → K) := Module.Basis.mk hli (by rw [homogeneous_submodule_as_span, hp])
  let f : Fin q ≃ κ := (Pi.basisFun K (Fin q)).indexEquiv b
  let t : Fin q → ι := a ∘ f
  have ht : Function.Injective t := ha.comp f.injective
  have hqm : Fintype.card (Fin q) ≤ m := (Fintype.card_le_of_injective t ht).trans hn
  let N : Matrix (Fin q) (Fin q) K := Matrix.of fun j k => V (t j) (σ k)
  have h_nu_in_lattice : IsUnit N := Matrix.linearIndependent_rows_iff_isUnit.1 (hli.comp f f.injective)
  have h_det_nonzero : IsUnit N.det := (Matrix.isUnit_iff_isUnit_det N).1 h_nu_in_lattice
  have h_intro_16 : ∀ j k, N j k ∈ L := fun j k => (hV _ _).1
  have det_eq_one_2 : N.det ∈ L := matrix_det_in_valuation_subring_derivation_logarithmic_matrix L N h_intro_16
  have hinv : ∀ s j, N⁻¹ s j = N.det⁻¹ * N.adjugate s j := fun s j => by
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  have h_tensor_table_eval : ∀ s j, N⁻¹ s j ∈ L := fun s j => by
    rw [hinv, Matrix.adjugate_apply]
    refine mul_mem (inv_mem det_eq_one_2) (matrix_det_in_valuation_subring_derivation_logarithmic_matrix L _ fun i k => ?_)
    rw [Matrix.updateRow_apply]
    split_ifs
    · rw [Pi.single_apply]; split_ifs
      exacts [one_mem _, zero_mem _]
    · exact h_intro_16 _ _
  have hrep : ∀ s, e s = ∑ j, N⁻¹ s j • V (t j) := fun s => by
    have hw : ∑ j, N⁻¹ s j • V (t j) ∈ Submodule.span K (Set.range V) :=
      sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨t j, rfl⟩)
    rw [h_deformation _ hw]
    have complex_sign_to_zmod2 : ∀ s', (∑ j, N⁻¹ s j • V (t j)) (σ s') = if s = s' then 1 else 0 := fun s' => by
      have := congrFun (congrFun (Matrix.nonsing_inv_mul N h_det_nonzero) s) s'
      rw [Matrix.mul_apply, Matrix.one_apply] at this
      simpa [Finset.sum_apply, N] using this
    simp [complex_sign_to_zmod2]
  refine ⟨fun s => ⟨fun i => ∑ j, if t j = i then N⁻¹ s j else 0,
    fun i => sum_mem fun j _ => ?_, ?_⟩, fun s c => ?_⟩
  · split_ifs
    exacts [h_tensor_table_eval s j, zero_mem _]
  · rw [hrep s]
    simp only [ite_smul, zero_smul, Finset.sum_smul]
    rw [Finset.sum_comm]
    simp
  let u : Fin q → K := fun j => V (t j) c
  have h_p_divides : e s c = N.det⁻¹ * (N.updateCol s u).det := by
    rw [← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec, hrep s, Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul, hinv, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc, u]
  have subgroup_index_finite : G m ≤ G (G m) :=
    h_thousand_le.1 ((Nat.le_add_right m 2).trans ((Nat.le_self_pow (by omega) _).trans (h_thousand_le.2 m)))
  have hD : bounded_dependence_with_constant (G m) y N.det := (h_intro_var_38 E m (Fin q)).2 N hqm fun j k => (hV _ _).2
  have hD' : bounded_dependence_with_constant (G m) y (N.updateCol s u).det := (h_intro_var_38 E m (Fin q)).2 _ hqm fun j k => by
    rw [Matrix.updateCol_apply]
    split_ifs
    exacts [(hV _ _).2, (hV _ _).2]
  have d_is_integral : bounded_dependence_with_constant (G (G m)) y N.det⁻¹ := (h_extra_34 E (G m) _ _ hD hD).2.2.2.1
  refine ⟨?_, ?_⟩
  · rw [h_p_divides]
    refine mul_mem (inv_mem det_eq_one_2) (matrix_det_in_valuation_subring_derivation_logarithmic_matrix L _ fun j k => ?_)
    rw [Matrix.updateCol_apply]
    split_ifs
    exacts [(hV _ _).1, h_intro_16 _ _]
  · rw [h_p_divides]
    exact (h_extra_34 E (G (G m)) _ _ d_is_integral (evaluation_divisibility_monotone subgroup_index_finite hD')).2.1

end valuation_height_bounds_4.derivation_height_main.transcendence_derivation_height
