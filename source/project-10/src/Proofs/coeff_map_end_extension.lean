module

public import Mathlib

@[expose] public section

open Filter Finsupp
open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.matrix_row_operations_rref

section Reduction
variable {R K : Type} [CommRing R] [CommRing K] (φ : R →+* K)

def map_stab (a : ℕ →₀ R) : ℕ →₀ K := a.mapRange φ φ.map_zero
def end_extension (f : Module.End R (ℕ →₀ R)) : Module.End K (ℕ →₀ K) :=
  linearCombination K fun l => map_stab φ (f (single l 1))

theorem coeff_map_add_matrix_row_operations_rref (a b : ℕ →₀ R) : map_stab φ (a + b) = map_stab φ a + map_stab φ b := by ext; simp [map_stab]
theorem coeff_map_smul_matrix_row_operations_rref (c : R) (a : ℕ →₀ R) : map_stab φ (c • a) = φ c • map_stab φ a := by ext; simp [map_stab]
theorem coeff_map_single_matrix_row_operations_rref (l : ℕ) (c : R) : map_stab φ (single l c) = single l (φ c) := mapRange_single
theorem end_extension_on_basis (f : Module.End R (ℕ →₀ R)) (l : ℕ) : end_extension φ f (single l 1) = map_stab φ (f (single l 1)) := by
  simp [end_extension]
theorem end_extension_commutes (f : Module.End R (ℕ →₀ R)) (a : ℕ →₀ R) : end_extension φ f (map_stab φ a) = map_stab φ (f a) := by
  induction a using Finsupp.induction_linear with
  | zero => simp [map_stab]
  | add a b ha hb => rw [coeff_map_add_matrix_row_operations_rref, map_add, ha, hb, map_add, coeff_map_add_matrix_row_operations_rref]
  | single l c =>
    rw [coeff_map_single_matrix_row_operations_rref, ← smul_single_one, map_smul, end_extension_on_basis, ← smul_single_one l c, map_smul, coeff_map_smul_matrix_row_operations_rref]
theorem end_extension_preserves_id : end_extension φ 1 = 1 := by
  ext l : 2
  simp [end_extension_on_basis, coeff_map_single_matrix_row_operations_rref]
theorem end_extension_mul (f f' : Module.End R (ℕ →₀ R)) : end_extension φ (f * f') = end_extension φ f * end_extension φ f' := by
  ext l : 2
  simp [end_extension_on_basis, end_extension_commutes]
theorem end_extension_invertible {f f' : Module.End R (ℕ →₀ R)} (h : f ∘ₗ f' = LinearMap.id) :
    end_extension φ f ∘ₗ end_extension φ f' = LinearMap.id :=
  (end_extension_mul φ f f').symm.trans ((congrArg (end_extension φ) h).trans (end_extension_preserves_id φ))
def equiv_extension (g : (ℕ →₀ R) ≃ₗ[R] (ℕ →₀ R)) : (ℕ →₀ K) ≃ₗ[K] (ℕ →₀ K) :=
  LinearEquiv.ofLinearMap (end_extension φ g.toLinearMap) (end_extension φ g.symm.toLinearMap)
    (end_extension_invertible φ g.comp_symm) (end_extension_invertible φ g.symm_comp)
theorem equiv_extension_coe (g : (ℕ →₀ R) ≃ₗ[R] (ℕ →₀ R)) (a : ℕ →₀ K) : equiv_extension φ g a = end_extension φ g.toLinearMap a := rfl

structure section_data where
  sec : K → R
  sec_zero_eq_zero : sec 0 = 0
  one_in_unit_filtered_set : sec 1 = 1
  phi_sec_eq_id : ∀ c, φ (sec c) = c
  π : R
  nil : IsNilpotent π
  dvd : ∀ x, φ x = 0 → π ∣ x

variable {φ} (T : section_data φ)
def section_data.lift (a : ℕ →₀ K) : ℕ →₀ R := a.mapRange T.sec T.sec_zero_eq_zero
theorem section_data.lift_then_map_is_id (a : ℕ →₀ K) : map_stab φ (T.lift a) = a := by ext; simp [map_stab, section_data.lift, T.phi_sec_eq_id]
theorem section_data.lift_single_is_single (l : ℕ) : T.lift (single l 1) = single l 1 := by simp [section_data.lift, T.one_in_unit_filtered_set]
theorem section_data.lift_support_subset_matrix_row_operations_rref_2 (a : ℕ →₀ K) : (T.lift a).support ⊆ a.support := support_mapRange

theorem section_data.kernel_eq_image_pi_smul {a : ℕ →₀ R} (h : map_stab φ a = 0) : ∃ b, a = T.π • b := by
  have dvd : ∀ l, ∃ c, a l = T.π * c := fun l => T.dvd _ (by simpa [map_stab] using DFunLike.congr_fun h l)
  choose c hc using dvd
  classical
  refine ⟨onFinset a.support (fun l => if l ∈ a.support then c l else 0) fun l hl => by_contra fun h =>
    hl (ite_eq_right h), Finsupp.ext fun l => ?_⟩
  rw [Finsupp.smul_apply, onFinset_apply]
  split_ifs with hl
  · exact hc l
  · rw [smul_zero, notMem_support_iff.1 hl]

include T in
theorem section_data.unit_if_phi_eq_one {f : Module.End R (ℕ →₀ R)} (h : end_extension φ f = 1) : IsUnit f := by
  have step : ∀ a, ∃ b, (f - 1) a = T.π • b := fun a => T.kernel_eq_image_pi_smul <| by
    have := end_extension_commutes φ f a
    rw [h] at this
    ext l
    simpa [map_stab, sub_eq_zero] using (DFunLike.congr_fun this l).symm
  have pow : ∀ k a, ∃ b, ((f - 1) ^ k) a = T.π ^ k • b := fun k a => by
    induction k with
    | zero => exact ⟨a, by simp⟩
    | succ k ih =>
      obtain ⟨b, hb⟩ := ih
      obtain ⟨c, hc⟩ := step b
      exact ⟨c, by rw [pow_succ', Module.End.mul_apply, hb, map_smul, hc, smul_smul, pow_succ]⟩
  obtain ⟨k, hk⟩ := T.nil
  have nil : IsNilpotent (f - 1) := ⟨k, LinearMap.ext fun a => by
    obtain ⟨b, hb⟩ := pow k a
    rw [hb, hk, zero_smul, LinearMap.zero_apply]⟩
  simpa using nil.isUnit_add_one

include T in
theorem section_data.lift_equiv_from_images (h : (ℕ →₀ K) ≃ₗ[K] (ℕ →₀ K)) (v : ℕ → ℕ →₀ R) (boolean_component_weight : ∀ l, map_stab φ (v l) = h (single l 1)) :
    ∃ g : (ℕ →₀ R) ≃ₗ[R] (ℕ →₀ R), equiv_extension φ g = h ∧ ∀ l, g (single l 1) = v l := by
  let f : Module.End R (ℕ →₀ R) := linearCombination R v
  let f' : Module.End R (ℕ →₀ R) := linearCombination R fun l => T.lift (h.symm (single l 1))
  have hf : end_extension φ f = h.toLinearMap := by
    ext l : 2
    simp [end_extension_on_basis, f, boolean_component_weight]
  have hf' : end_extension φ f' = h.symm.toLinearMap := by
    ext l : 2
    simp [end_extension_on_basis, f', T.lift_then_map_is_id]
  have right : IsUnit (f * f') := T.unit_if_phi_eq_one (by rw [end_extension_mul, hf, hf']; ext; simp)
  have left : IsUnit (f' * f) := T.unit_if_phi_eq_one (by rw [end_extension_mul, hf, hf']; ext; simp)
  rw [Module.End.isUnit_iff] at right left
  have bij : Function.Bijective f := ⟨.of_comp (f := f') left.1, .of_comp (g := f') right.2⟩
  refine ⟨LinearEquiv.ofBijective f bij, LinearEquiv.toLinearMap_injective hf, fun l => by simp [f]⟩
end Reduction

theorem equiv_agreeing_at_top_on_embedding {K σ : Type} [Field K] [Finite σ] (a : σ → ℕ →₀ K) (h : LinearIndependent K a)
    (i : σ ↪ ℕ) : ∃ g : (ℕ →₀ K) ≃ₗ[K] (ℕ →₀ K), (∀ᶠ n in atTop, g (single n 1) = single n 1) ∧
      ∀ l, g (single (i l) 1) = a l := by
  obtain ⟨s, hs⟩ : ∃ s : Finset ℕ, ∀ l, (a l).support ⊆ s ∧ i l ∈ s := by
    cases nonempty_fintype σ
    refine ⟨Finset.univ.biUnion fun l => insert (i l) (a l).support, fun l => ⟨fun k hk => ?_, ?_⟩⟩
    · exact Finset.mem_biUnion.2 ⟨l, Finset.mem_univ l, Finset.mem_insert_of_mem hk⟩
    · exact Finset.mem_biUnion.2 ⟨l, Finset.mem_univ l, Finset.mem_insert_self _ _⟩
  let V := supported K K (s : Set ℕ)
  let C := supported K K (s : Set ℕ)ᶜ
  have compl : IsCompl V C := ⟨disjoint_supported_supported disjoint_compl_right, by
    rw [codisjoint_iff, ← supported_union, Set.union_compl_self, supported_univ]⟩
  let v : σ → V := fun l => ⟨single (i l) 1, single_mem_supported K 1 (hs l).2⟩
  let w : σ → V := fun l => ⟨a l, (hs l).1⟩
  have boolean_component_weight : LinearIndependent K v :=
    .of_comp V.subtype ((linearIndependent_single_one K ℕ).comp i i.injective)
  have hw : LinearIndependent K w := .of_comp V.subtype h
  have : FiniteDimensional K (Submodule.span K (Set.range v)) := .span_of_finite _ (Set.finite_range v)
  obtain ⟨g₀, hg₀⟩ := Submodule.exists_linearEquiv_restrict_eq
    ((Module.Basis.span boolean_component_weight).equiv (Module.Basis.span hw) (Equiv.refl σ))
  have move : ∀ l, g₀ (v l) = w l := fun l => by
    have := hg₀ (Module.Basis.span boolean_component_weight l)
    rw [Module.Basis.equiv_apply, Module.Basis.span_apply, Module.Basis.span_apply] at this
    exact this.symm
  let E := V.prodEquivOfIsCompl C compl
  refine ⟨E.symm ≪≫ₗ g₀.prodCongr (.refl K C) ≪≫ₗ E, ?_, fun l => ?_⟩
  · filter_upwards [s.eventually_cofinite_notMem.filter_mono Nat.cofinite_eq_atTop.ge] with n hn
    have := Submodule.prodEquivOfIsCompl_symm_apply_right V C compl ⟨single n 1, single_mem_supported K 1 hn⟩
    simp only [LinearEquiv.trans_apply, E]
    rw [this]
    simp
  · have := Submodule.prodEquivOfIsCompl_symm_apply_left V C compl (v l)
    simp only [LinearEquiv.trans_apply, E]
    rw [this]
    simp [move, w]

end entropy_decomposition_determinant.probabilistic_independence_bounds.matrix_row_operations_rref
