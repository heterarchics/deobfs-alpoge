module

public import Proofs.height_bound_conjecture

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding.height_bound_implication_chain
open diophantine_approximation_height_bounds MvPolynomial Module

namespace main_auxiliary_statement

variable {K : Type} [Field K] [CharZero K]

theorem algebraic_element_in_adjoin_transcendence_basis_growth_transfer {ι : Type} {g : ℕ} {y : ι → K} (hy : AlgebraicIndependent ℚ y) {a : K}
    (ha : bounded_dependence_with_constant g y a) : IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) a := by
  obtain ⟨H, h_alg_indep_apply, -, hH⟩ := ha
  by_contra hna
  have hind : AlgebraicIndependent ℚ fun o : Option ι => o.elim a y :=
    AlgebraicIndependent.option_iff.2 ⟨hy, hna⟩
  have is_unit_preserved_under_ring_map : MvPolynomial.map (algebraMap ℤ ℚ) H = 0 :=
    (algebraicIndependent_iff.1 hind) _ (by rw [MvPolynomial.aeval_map_algebraMap]; exact hH)
  exact h_alg_indep_apply (MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int (by simpa using is_unit_preserved_under_ring_map))

theorem pair_gives_transcendence_basis {g : ℕ} (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (hP : pair_good_condition g P T) :
    IsTranscendenceBasis ℚ (P.x ∘ T) := by
  obtain ⟨-, hind, halg, -⟩ := hP
  refine hind.isTranscendenceBasis_iff_isAlgebraic.2 ?_
  rw [← IntermediateField.isAlgebraic_adjoin_iff_top]
  set L := IntermediateField.adjoin ℚ (Set.range (P.x ∘ T))
  set E := IntermediateField.adjoin L (Set.range P.x)
  have hE : Algebra.IsAlgebraic L E := by
    refine (IntermediateField.isAlgebraic_adjoin_iff_isAlgebraic L P.K).2 ?_
    rintro _ ⟨b, rfl⟩
    exact IntermediateField.isAlgebraic_adjoin_iff.2 (algebraic_element_in_adjoin_transcendence_basis_growth_transfer hind (halg b))
  have hle : IntermediateField.adjoin ℚ (Set.range P.x) ≤ E.restrictScalars ℚ :=
    IntermediateField.adjoin_le_iff.2 (IntermediateField.subset_adjoin L _)
  refine ⟨fun z => ?_⟩
  have hz : z ∈ E := (IntermediateField.mem_restrictScalars ℚ).1 (hle (P.adjoin_eq_top ▸ IntermediateField.mem_top))
  exact (hE.isAlgebraic ⟨z, hz⟩).algHom E.val

theorem sum_derivation_apply {n : ℕ} (c : Fin n → K) (D : Fin n → Derivation ℚ K K) (z : K) :
    (∑ l, c l • D l) z = ∑ l, c l * D l z := by
  simp

theorem dual_basis_derivations_exist_transcendence_basis_derivations_5 (hD : dual_derivations_exist_diophantine_approximation_framework_2) (hE : derivation_logarithmic_matrix.derivation_uniqueness_from_basis_derivation_logarithmic_matrix_3) {n : ℕ} {t : Fin n → K}
    (ht : IsTranscendenceBasis ℚ t) : ∃ b : Basis (Fin n) K (Derivation ℚ K K),
      (∀ i j, b i (t j) = if i = j then 1 else 0) ∧ ∀ d : Derivation ℚ K K, d = ∑ l, d (t l) • b l := by
  have hbot := (Algebra.IsIntegral.isTranscendenceBasis_iff ℚ (⊥ : IntermediateField ℚ K)).1 ht
  obtain ⟨D, -, h_diff_det⟩ := hD K ⊥ n t hbot
  have hsum : ∀ d : Derivation ℚ K K, d = ∑ l, d (t l) • D l := by
    intro d
    refine (sub_eq_zero.1 (hE K ⊥ K (Fin n) t hbot _ (fun z hz => ?_) fun j => ?_))
    · obtain ⟨r, rfl⟩ := IntermediateField.mem_bot.1 hz
      rw [Derivation.sub_apply, sum_derivation_apply]
      simp only [Derivation.map_algebraMap, mul_zero, Finset.sum_const_zero, sub_zero]
    · simp [h_diff_det]
  have hli : LinearIndependent K D := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    simpa [sum_derivation_apply, h_diff_det] using congrArg (fun d : Derivation ℚ K K => d (t i)) hc
  have homogeneous_submodule_as_span : ⊤ ≤ Submodule.span K (Set.range D) := fun d _ => by
    rw [hsum d]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  refine ⟨Basis.mk hli homogeneous_submodule_as_span, fun i j => by rw [Basis.mk_apply]; exact h_diff_det i j, fun d => ?_⟩
  simp only [Basis.mk_apply]
  exact hsum d

theorem one_point_matrix_det_ne_zero {n : ℕ} {t : Fin n → K} (shift_deriv b : Basis (Fin n) K (Derivation ℚ K K))
    (hbt : ∀ i j, b i (t j) = if i = j then 1 else 0) : (Matrix.of fun l j => shift_deriv j (t l)).det ≠ 0 := by
  intro h0
  have hmul : (Matrix.of fun l j => shift_deriv.repr (b l) j) * Matrix.transpose (Matrix.of fun l j => shift_deriv j (t l)) = 1 := by
    ext l i
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, Matrix.one_apply]
    rw [← hbt l i, ← sum_derivation_apply, shift_deriv.sum_repr]
  have := congrArg Matrix.det hmul
  rw [Matrix.det_mul, Matrix.det_transpose, h0, mul_zero, Matrix.det_one] at this
  exact zero_ne_one this

theorem determinant_change_of_basis_formula {n : ℕ} {t : Fin n → K} (shift_deriv b : Basis (Fin n) K (Derivation ℚ K K))
    (hb : ∀ d : Derivation ℚ K K, d = ∑ l, d (t l) • b l) (u : Fin n → K) :
    (Matrix.of fun i j => shift_deriv j (u i) / u i).det =
      (Matrix.of fun i j => b j (u i) / u i).det * (Matrix.of fun l j => shift_deriv j (t l)).det := by
  rw [← Matrix.det_mul]
  congr 1
  ext i j
  simp only [Matrix.of_apply, Matrix.mul_apply]
  rw [DFunLike.congr_fun (hb (shift_deriv j)) (u i), sum_derivation_apply, Finset.sum_div]
  exact Finset.sum_congr rfl fun l _ => by ring

end main_auxiliary_statement

theorem property_implies_parametrized_height_bound_height_bound_implication_chain_2 : property_implies_bound := by
  intro hD hE G hV g P T m k N f 𝒞 p q hP h𝒞 hp hq F _ _ y hy
  obtain ⟨b, hbt, hb⟩ := main_auxiliary_statement.dual_basis_derivations_exist_transcendence_basis_derivations_5 hD hE (main_auxiliary_statement.pair_gives_transcendence_basis P T hP)
  have hδ := main_auxiliary_statement.one_point_matrix_det_ne_zero P.shift_deriv b hbt
  set δ := (Matrix.of fun l j => P.shift_deriv j ((P.x ∘ T) l)).det
  let P' : Pair := { P with shift_deriv := b }
  have det_ratio_eq : ∀ u, P.determinant_ratio u = P'.determinant_ratio u * δ := fun u => main_auxiliary_statement.determinant_change_of_basis_formula P.shift_deriv b hb u
  let 𝒞' : height_bound_specialization.auxiliary_decomposition_data_height_bound_specialization P' m k fun i => f i / δ ^ m :=
    { finsupp_from_box := 𝒞.finsupp_from_box, closure_set := 𝒞.closure_set, adjoin_subalgebra := 𝒞.adjoin_subalgebra, s := 𝒞.s, r := 𝒞.r, den := 𝒞.den,
      den_pos := 𝒞.den_pos, partition := 𝒞.partition, c := 𝒞.c, u := 𝒞.u, unit := 𝒞.unit,
      expand := fun t i => by
        have h := 𝒞.expand t i
        simp only [det_ratio_eq, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
        change height_bound_specialization.eval_ratio_polynomial P (𝒞.adjoin_subalgebra t) (𝒞.s t) * (f i / δ ^ m / P.x (𝒞.adjoin_subalgebra t) ^ k) = _
        rw [show height_bound_specialization.eval_ratio_polynomial P (𝒞.adjoin_subalgebra t) (𝒞.s t) * (f i / δ ^ m / P.x (𝒞.adjoin_subalgebra t) ^ k) =
          height_bound_specialization.eval_ratio_polynomial P (𝒞.adjoin_subalgebra t) (𝒞.s t) * (f i / P.x (𝒞.adjoin_subalgebra t) ^ k) / δ ^ m by ring, h, Finset.sum_div]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← mul_assoc, mul_div_assoc, div_self (pow_ne_zero _ hδ), mul_one]
        rfl }
  refine hV g P' T m k N _ 𝒞' p (q * δ ^ m) (fun i j => ?_) hP h𝒞 hp (fun i => ?_) F y hy
  · change b j (P.x (T i)) = _
    rw [show P.x (T i) = (P.x ∘ T) i from rfl, hbt]
    exact if_congr eq_comm rfl rfl
  · change q * δ ^ m * (f i / δ ^ m) = aeval P.x (p i)
    rw [← hq i]
    field_simp

end bounded_height_framework.V.algebraic_independence_bounding.height_bound_implication_chain
