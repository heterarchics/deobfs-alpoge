module

public import Mathlib

@[expose] public section

open Filter Finsupp

open scoped BigOperators

noncomputable section

namespace entropy_decomposition_determinant.probabilistic_independence_bounds.matrix_row_operations_rref

section Reduction

variable {R K : Type} [CommRing R] [CommRing K] (φ : R →+* K)

def stab_preserved_under (a : ℕ →₀ R) : ℕ →₀ K := a.mapRange φ φ.map_zero

def end_extension (f : Module.End R (ℕ →₀ R)) : Module.End K (ℕ →₀ K) :=
  linearCombination K fun l => stab_preserved_under φ (f (single l 1))

theorem map_finsupp_additive (a b : ℕ →₀ R) : stab_preserved_under φ (a + b) = stab_preserved_under φ a + stab_preserved_under φ b := by ext; simp [stab_preserved_under]

theorem map_finsupp_smul (c : R) (a : ℕ →₀ R) : stab_preserved_under φ (c • a) = φ c • stab_preserved_under φ a := by
  ext; simp [stab_preserved_under]

theorem map_finsupp_single (l : ℕ) (c : R) : stab_preserved_under φ (single l c) = single l (φ c) := by
  simp [stab_preserved_under]

theorem commute_end_single (f : Module.End R (ℕ →₀ R)) (l : ℕ) :
    end_extension φ f (single l 1) = stab_preserved_under φ (f (single l 1)) := by
  simp [end_extension]

theorem commute_end_finsupp (f : Module.End R (ℕ →₀ R)) (a : ℕ →₀ R) :
    end_extension φ f (stab_preserved_under φ a) = stab_preserved_under φ (f a) := by
  induction a using Finsupp.induction_linear with
  | zero => simp [stab_preserved_under]
  | add x y hx hy => rw [map_finsupp_additive, map_add, hx, hy, map_add, map_finsupp_additive]
  | single l c =>
    rw [map_finsupp_single, ← smul_single_one, map_smul, commute_end_single, ← smul_single_one _ c, map_smul,
      map_finsupp_smul]

theorem commute_end_identity : end_extension φ 1 = 1 :=
  Finsupp.basisSingleOne.ext fun l => by simp [commute_end_single, map_finsupp_single]

theorem base_change_preserves_composition (f f' : Module.End R (ℕ →₀ R)) : end_extension φ (f * f') = end_extension φ f * end_extension φ f' :=
  Finsupp.basisSingleOne.ext fun l => by simp [commute_end_single, commute_end_finsupp]

theorem base_change_preserves_inverse {f f' : Module.End R (ℕ →₀ R)} (h : f ∘ₗ f' = LinearMap.id) :
    end_extension φ f ∘ₗ end_extension φ f' = LinearMap.id :=
  (base_change_preserves_composition φ f f').symm.trans (by rw [show f * f' = 1 from h, commute_end_identity]; rfl)

def base_change_linear_equiv (g : (ℕ →₀ R) ≃ₗ[R] (ℕ →₀ R)) : (ℕ →₀ K) ≃ₗ[K] (ℕ →₀ K) :=
  LinearEquiv.ofLinearMap (end_extension φ g.toLinearMap) (end_extension φ g.symm.toLinearMap)
    (base_change_preserves_inverse φ g.comp_symm) (base_change_preserves_inverse φ g.symm_comp)

theorem base_change_linear_equiv_coe (g : (ℕ →₀ R) ≃ₗ[R] (ℕ →₀ R)) (a : ℕ →₀ K) :
    base_change_linear_equiv φ g a = end_extension φ g.toLinearMap a := by
  rfl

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

theorem section_data.lift_is_left_inverse (a : ℕ →₀ K) : stab_preserved_under φ (T.lift a) = a := by
  ext; simp [stab_preserved_under, section_data.lift, T.phi_sec_eq_id]

theorem section_data.lift_single_eq_single (l : ℕ) : T.lift (single l 1) = single l 1 := by
  simp [section_data.lift, T.one_in_unit_filtered_set]

theorem section_data.lift_support_subset_matrix_row_operations_rref_3 (a : ℕ →₀ K) : (T.lift a).support ⊆ a.support :=
  support_mapRange

theorem section_data.scaling_approximation_existence {a : ℕ →₀ R} (h : stab_preserved_under φ a = 0) : ∃ b, a = T.π • b := by
  choose c hc using fun n => T.dvd (a n) (by simpa [stab_preserved_under] using congr(($h) n))
  refine ⟨a.sum fun n _ => single n (c n), ?_⟩
  conv_lhs => rw [← a.sum_single]
  rw [Finsupp.smul_sum]; exact Finsupp.sum_congr fun n _ => by rw [smul_single, hc n, smul_eq_mul]

include T in
theorem section_data.base_change_unit_implies_is_unit {f : Module.End R (ℕ →₀ R)} (h : end_extension φ f = 1) : IsUnit f := by
  choose g hg using fun a => T.scaling_approximation_existence (a := (f - 1) a) <| by
    have e := commute_end_finsupp φ f a; rw [h] at e; ext n; simpa [stab_preserved_under, sub_eq_zero] using congr($e n).symm
  have e : f - 1 = T.π • linearCombination R fun l => g (single l 1) :=
    Finsupp.basisSingleOne.ext fun l => (hg _).trans (by simp)
  simpa using (show IsNilpotent (f - 1) by
    rw [e, Algebra.smul_def]
    exact (Algebra.commute_algebraMap_left _ _).isNilpotent_mul_right (T.nil.map _)).isUnit_one_add

include T in
theorem section_data.lift_linear_equiv_existence (h : (ℕ →₀ K) ≃ₗ[K] (ℕ →₀ K)) (v : ℕ → ℕ →₀ R)
    (boolean_component_weight : ∀ l, stab_preserved_under φ (v l) = h (single l 1)) :
    ∃ g : (ℕ →₀ R) ≃ₗ[R] (ℕ →₀ R), base_change_linear_equiv φ g = h ∧ ∀ l, g (single l 1) = v l := by
  let F := linearCombination R v
  let G := linearCombination R fun l => T.lift (h.symm (single l 1))
  have hF : end_extension φ F = h.toLinearMap :=
    Finsupp.basisSingleOne.ext fun l => by simp [commute_end_single, F, boolean_component_weight]
  have hG : end_extension φ G = h.symm.toLinearMap :=
    Finsupp.basisSingleOne.ext fun l => by simp [commute_end_single, G, T.lift_is_left_inverse]
  have u1 := T.base_change_unit_implies_is_unit (f := G * F) (by rw [base_change_preserves_composition, hG, hF]; ext; simp)
  have primrec_snd_unpair := T.base_change_unit_implies_is_unit (f := F * G) (by rw [base_change_preserves_composition, hG, hF]; ext; simp)
  rw [Module.End.isUnit_iff] at u1 primrec_snd_unpair
  let g := LinearEquiv.ofBijective F ⟨Function.Injective.of_comp (f := ⇑G) u1.injective,
    Function.Surjective.of_comp (g := ⇑G) primrec_snd_unpair.surjective⟩
  exact ⟨g, LinearEquiv.ext fun a => congr($hF a), fun l => show F (single l 1) = v l by simp [F]⟩

end Reduction

private theorem basis_sum_extend_inl {K V ι : Type} [Field K] [AddCommGroup V] [Module K V] {v : ι → V}
    (hs : LinearIndependent K v) (l : ι) : Module.Basis.sumExtend hs (Sum.inl l) = v l := by
  simp [Module.Basis.sumExtend]; rfl

theorem eventually_identity_linear_equiv {K σ : Type} [Field K] [Finite σ] (a : σ → ℕ →₀ K)
    (h : LinearIndependent K a) (i : σ ↪ ℕ) : ∃ g : (ℕ →₀ K) ≃ₗ[K] (ℕ →₀ K),
      (∀ᶠ n in atTop, g (single n 1) = single n 1) ∧ ∀ l, g (single (i l) 1) = a l := by
  classical
  obtain ⟨M, hM⟩ :=
    (Set.finite_iUnion fun l => ((a l).support.finite_toSet).insert (i l)).bddAbove
  set W := supported K K (Set.Iic M)
  set U := supported K K (Set.Iic M)ᶜ
  have : Module.Finite K W := by
    have := (Set.finite_Iic M).to_subtype
    exact Module.Finite.equiv (supportedEquivFinsupp _).symm
  have hWU : IsCompl W U := ⟨disjoint_supported_supported disjoint_compl_right,
    codisjoint_iff.2 (by rw [← supported_union, Set.union_compl_self, supported_univ])⟩
  let A : σ → W := fun l => ⟨a l, (mem_supported _ _).2 fun n hn =>
    hM (Set.mem_iUnion.2 ⟨l, Set.mem_insert_of_mem _ hn⟩)⟩
  let B : σ → W := fun l => ⟨single (i l) 1,
    single_mem_supported K 1 (hM (Set.mem_iUnion.2 ⟨l, Set.mem_insert ..⟩))⟩
  have hA : LinearIndependent K A := .of_comp W.subtype h
  have hB : LinearIndependent K B := .of_comp W.subtype
    (Finsupp.basisSingleOne.linearIndependent.comp i i.injective)
  let A_j_is_valid_bound := Module.Basis.sumExtend hA
  let le_power_sum_bound := Module.Basis.sumExtend hB
  have := Module.Finite.finite_basis A_j_is_valid_bound; have := Module.Finite.finite_basis le_power_sum_bound
  have := Finite.sum_right σ (β := Module.Basis.sumExtendIndex hA)
  have := Finite.sum_right σ (β := Module.Basis.sumExtendIndex hB)
  have hc := Nat.card_congr (le_power_sum_bound.indexEquiv A_j_is_valid_bound)
  rw [Nat.card_sum, Nat.card_sum, Nat.add_left_cancel_iff] at hc
  obtain ⟨τ⟩ := Finite.card_eq.1 hc
  let P := W.prodEquivOfIsCompl U hWU
  let f := le_power_sum_bound.equiv A_j_is_valid_bound ((Equiv.refl σ).sumCongr τ)
  refine ⟨P.symm.trans ((f.prodCongr (LinearEquiv.refl K U)).trans P),
    eventually_atTop.2 ⟨M + 1, fun n hn => ?_⟩, fun l => ?_⟩
  · have e := Submodule.prodEquivOfIsCompl_symm_apply_right W U hWU
      ⟨single n 1, single_mem_supported K 1 (by simp; omega)⟩
    simp only [LinearEquiv.trans_apply] at e ⊢; rw [e]; simp [P]
  · have e := Submodule.prodEquivOfIsCompl_symm_apply_left W U hWU (B l)
    have hf : f (B l) = A l := by
      rw [← basis_sum_extend_inl hB, Module.Basis.equiv_apply]; exact basis_sum_extend_inl _ l
    simp only [LinearEquiv.trans_apply] at e ⊢; rw [e]; simp [P, hf, A]

end entropy_decomposition_determinant.probabilistic_independence_bounds.matrix_row_operations_rref
