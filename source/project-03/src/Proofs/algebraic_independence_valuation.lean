module
public import Proofs.residue_valuation_independence
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.Valuation.Integral
public import Mathlib.Algebra.Polynomial.Lifts

@[expose] public section

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.valuation_independence_main_theorems.residue_map_valuation_subring
open Dual
open scoped NNReal

variable {Φ : Type} [Field Φ]

variable (Φ) in
private abbrev fraction_ring_of_polynomial : Type := FractionRing (MvPolynomial (Fin 1) Φ)

variable (Φ) in
private def image_of_X : fraction_ring_of_polynomial Φ := algebraMap (MvPolynomial (Fin 1) Φ) (fraction_ring_of_polynomial Φ) (MvPolynomial.X 0)

private theorem aeval_eq_algebra_map (P : MvPolynomial (Fin 1) Φ) :
    MvPolynomial.aeval ![image_of_X Φ] P = algebraMap (MvPolynomial (Fin 1) Φ) (fraction_ring_of_polynomial Φ) P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.aeval_C, IsScalarTower.algebraMap_apply Φ (MvPolynomial (Fin 1) Φ) (fraction_ring_of_polynomial Φ),
      MvPolynomial.algebraMap_eq]
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | mul_X p i hp =>
    obtain rfl := Subsingleton.elim i 0
    rw [map_mul, map_mul, hp, MvPolynomial.aeval_X]
    rfl

private theorem algebraic_independence_of_X : AlgebraicIndependent Φ ![image_of_X Φ] := by
  have h : ![image_of_X Φ] = IsScalarTower.toAlgHom Φ (MvPolynomial (Fin 1) Φ) (fraction_ring_of_polynomial Φ) ∘ MvPolynomial.X := by
    funext i
    obtain rfl := Subsingleton.elim i 0
    rfl
  rw [h]
  exact (MvPolynomial.algebraicIndependent_X (Fin 1) Φ).map' (IsFractionRing.injective _ _)

private theorem adjoin_is_top_residue_map_valuation_subring_2 : IntermediateField.adjoin Φ (Set.range ![image_of_X Φ]) = ⊤ := by
  have hm : ∀ P : MvPolynomial (Fin 1) Φ,
      MvPolynomial.aeval ![image_of_X Φ] P ∈ IntermediateField.adjoin Φ (Set.range ![image_of_X Φ]) := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C a =>
      rw [MvPolynomial.aeval_C]
      exact IntermediateField.algebraMap_mem _ a
    | add p q hp hq =>
      rw [map_add]
      exact add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul, MvPolynomial.aeval_X]
      exact mul_mem hp (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin 1) Φ) x
  rw [← aeval_eq_algebra_map, ← aeval_eq_algebra_map]
  exact div_mem (hm a) (hm b)

private theorem valuation_preserved_on_base (w : Valuation Φ ℝ≥0) (v : Valuation (fraction_ring_of_polynomial Φ) ℝ≥0) (boolean_component_weight : Dual.valuation_subring_condition_Frame w v ![image_of_X Φ])
    (a : Φ) : v (algebraMap Φ (fraction_ring_of_polynomial Φ) a) = w a := by
  classical
  have h := boolean_component_weight (MvPolynomial.C a)
  rw [MvPolynomial.aeval_C] at h
  rw [h]
  by_cases ha : a = 0 <;> simp [ha, MvPolynomial.support_C]

private theorem valuation_of_polynomial_in_value_group (s : ultrametric_data) (w : Valuation Φ ℝ≥0) (hw : ∀ x, ∃ c, w x = s.v c)
    (v : Valuation (fraction_ring_of_polynomial Φ) ℝ≥0) (boolean_component_weight : Dual.valuation_subring_condition_Frame w v ![image_of_X Φ]) (P : MvPolynomial (Fin 1) Φ) :
    ∃ c, v (algebraMap _ (fraction_ring_of_polynomial Φ) P) = s.v c := by
  rw [← aeval_eq_algebra_map, boolean_component_weight P]
  rcases P.support.eq_empty_or_nonempty with he | kernel_nonzero
  · exact ⟨0, by simp [he]⟩
  · obtain ⟨d, -, hd⟩ := Finset.exists_mem_eq_sup _ kernel_nonzero fun d => w (P.coeff d)
    obtain ⟨c, hc⟩ := hw (P.coeff d)
    exact ⟨c, hd.trans hc⟩

private theorem valuation_of_element_in_value_group (s : ultrametric_data) (w : Valuation Φ ℝ≥0) (hw : ∀ x, ∃ c, w x = s.v c)
    (v : Valuation (fraction_ring_of_polynomial Φ) ℝ≥0) (boolean_component_weight : Dual.valuation_subring_condition_Frame w v ![image_of_X Φ]) (y : fraction_ring_of_polynomial Φ) : ∃ c, v y = s.v c := by
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin 1) Φ) y
  obtain ⟨c₁, h₁⟩ := valuation_of_polynomial_in_value_group s w hw v boolean_component_weight a
  obtain ⟨c₂, h₂⟩ := valuation_of_polynomial_in_value_group s w hw v boolean_component_weight b
  exact ⟨c₁ / c₂, by rw [map_div₀, map_div₀, h₁, h₂]⟩

private theorem zero_sum_valuation_coincidence {Ω ι : Type} [Field Ω] (w : Valuation Ω ℝ≥0) (s : Finset ι) (y : ι → Ω)
    (hs : ∑ i ∈ s, y i = 0) (kernel_nonzero : ∃ i ∈ s, y i ≠ 0) :
    ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ y i ≠ 0 ∧ w (y i) = w (y j) := by
  classical
  obtain ⟨k, hk, hyk⟩ := kernel_nonzero
  obtain ⟨i, hi, hmax⟩ := s.exists_max_image (fun i => w (y i)) ⟨k, hk⟩
  have hyi : y i ≠ 0 := by
    intro h0
    have h1 := hmax k hk
    rw [h0, map_zero] at h1
    exact hyk ((Valuation.zero_iff w).1 (le_antisymm h1 zero_le))
  have tendsto_v : w (y i) ≠ 0 := (Valuation.ne_zero_iff w).2 hyi
  by_contra hcon
  push_neg at hcon
  have hlt : ∀ j ∈ s.erase i, w (y j) < w (y i) := fun j hj =>
    lt_of_le_of_ne (hmax j (Finset.mem_of_mem_erase hj))
      (fun h => hcon i hi j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj).symm hyi h.symm)
  have hsum := w.map_sum_lt tendsto_v hlt
  rw [← Finset.add_sum_erase s y hi, add_eq_zero_iff_eq_neg] at hs
  have h2 := congrArg w hs
  rw [Valuation.map_neg] at h2
  rw [← h2] at hsum
  exact lt_irrefl _ hsum

private theorem ratio_in_value_group (s : ultrametric_data) {A B r : ℝ≥0} {i j : ℕ} (hij : i < j) (hB : B ≠ 0) (hr : r ≠ 0)
    (h : A * r ^ i = B * r ^ j) (hA' : ∃ c, A = s.v c) (hB' : ∃ c, B = s.v c) : ∃ c, r = s.v c := by
  obtain ⟨a, rfl⟩ := hA'
  obtain ⟨b, rfl⟩ := hB'
  have hn : 0 < j - i := Nat.sub_pos_of_lt hij
  have hj : r ^ j = r ^ (j - i) * r ^ i := by rw [← pow_add, Nat.sub_add_cancel hij.le]
  have house_pow_le_pow_house : r ^ (j - i) = s.v (a / b) := by
    rw [map_div₀, eq_div_iff hB]
    apply mul_right_cancel₀ (pow_ne_zero i hr)
    rw [h, hj]
    ring
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (a / b) hn
  refine ⟨z, (pow_left_inj₀ zero_le zero_le hn.ne').1 ?_⟩
  rw [house_pow_le_pow_house, ← hz, map_pow]

private theorem valuation_surjectivity_onto_extension {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω]
    (s : ultrametric_data) (v : Valuation K ℝ≥0) (boolean_component_weight : ∀ y, ∃ c, v y = s.v c) (w₀ : Valuation Ω ℝ≥0)
    (hw₀ : ∀ y, w₀ (algebraMap K Ω y) = v y) (x : Ω) : ∃ c, w₀ x = s.v c := by
  by_cases hx : x = 0
  · exact ⟨0, by simp [hx]⟩
  obtain ⟨p, hp, hpx⟩ := Algebra.IsAlgebraic.isAlgebraic (R := K) x
  rw [Polynomial.aeval_eq_sum_range] at hpx
  obtain ⟨i, -, j, -, hij, hyi, heq⟩ := zero_sum_valuation_coincidence w₀ _ _ hpx
    ⟨p.natDegree, Finset.self_mem_range_succ _, by
      rw [Algebra.smul_def]
      exact mul_ne_zero ((map_ne_zero _).2 (Polynomial.leadingCoeff_ne_zero.2 hp)) (pow_ne_zero _ hx)⟩
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_mul, map_pow, map_pow, hw₀, hw₀] at heq
  have hr : w₀ x ≠ 0 := (Valuation.ne_zero_iff w₀).2 hx
  have hA : v (p.coeff i) ≠ 0 :=
    (Valuation.ne_zero_iff v).2 fun h => hyi (by rw [h, zero_smul])
  have hB : v (p.coeff j) ≠ 0 := fun h0 => by
    rw [h0, zero_mul] at heq
    exact mul_ne_zero hA (pow_ne_zero _ hr) heq
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · exact ratio_in_value_group s hlt hB hr heq (boolean_component_weight _) (boolean_component_weight _)
  · exact ratio_in_value_group s hlt hA hr heq.symm (boolean_component_weight _) (boolean_component_weight _)

private theorem residue_field_alg_closed_dual_hensel_bounded_subring {Ω : Type} [Field Ω] [IsAlgClosed Ω] (w₀ : Valuation Ω ℝ≥0) :
    IsAlgClosed (IsLocalRing.ResidueField w₀.valuationSubring) := by
  refine IsAlgClosed.of_exists_root _ fun p hp hirr => ?_
  obtain ⟨q, h_lifts_degree, -, q_exists_2⟩ := Polynomial.lifts_and_degree_eq_and_monic
    ((Polynomial.mem_lifts p).2 (Polynomial.map_surjective (f := IsLocalRing.residue w₀.valuationSubring)
      IsLocalRing.residue_surjective p)) hp
  have total_coeff_degree : (q.map (algebraMap w₀.valuationSubring Ω)).degree ≠ 0 := by
    rw [Polynomial.degree_map_eq_of_leadingCoeff_ne_zero _ (by rw [q_exists_2.leadingCoeff, map_one]; exact one_ne_zero)]
    intro h0
    have h1 := Polynomial.degree_pos_of_irreducible hirr
    rw [← h_lifts_degree, Polynomial.degree_map_eq_of_leadingCoeff_ne_zero _
      (by rw [q_exists_2.leadingCoeff, map_one]; exact one_ne_zero), h0] at h1
    exact lt_irrefl _ h1
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root _ total_coeff_degree
  have hint : IsIntegral w₀.valuationSubring z := ⟨q, q_exists_2, by rw [← Polynomial.eval_map]; exact hz⟩
  have coordinate_satisfies_H : w₀ z ≤ 1 := (Valuation.valuationSubring.integers (v := w₀)).isIntegral_iff_v_le_one.1 hint
  set z' : w₀.valuationSubring := ⟨z, (w₀.mem_valuationSubring_iff z).2 coordinate_satisfies_H⟩
  have h0 : q.eval z' = 0 := by
    apply Subtype.ext
    change algebraMap w₀.valuationSubring Ω (q.eval z') = 0
    rw [← Polynomial.eval₂_at_apply, ← Polynomial.eval_map]
    exact hz
  refine ⟨IsLocalRing.residue w₀.valuationSubring z', ?_⟩
  rw [← h_lifts_degree, Polynomial.eval_map, Polynomial.eval₂_at_apply, h0, map_zero]

theorem valuation_extension_to_alg_closed_conclusion : valuation_extension_to_alg_closed := by
  intro h_norm_bound_13 hGE Φ _ _ s w hw
  obtain ⟨v, boolean_component_weight⟩ := hGE Φ (fraction_ring_of_polynomial Φ) 1 ![image_of_X Φ] w algebraic_independence_of_X adjoin_is_top_residue_map_valuation_subring_2
  obtain ⟨w₀, hw₀⟩ := h_norm_bound_13 (fraction_ring_of_polynomial Φ) (AlgebraicClosure (fraction_ring_of_polynomial Φ)) v
  let ι : Φ →+* AlgebraicClosure (fraction_ring_of_polynomial Φ) :=
    (algebraMap (fraction_ring_of_polynomial Φ) (AlgebraicClosure (fraction_ring_of_polynomial Φ))).comp (algebraMap Φ (fraction_ring_of_polynomial Φ))
  letI : Algebra dual_algebraic_closure_Q (AlgebraicClosure (fraction_ring_of_polynomial Φ)) := (ι.comp (algebraMap dual_algebraic_closure_Q Φ)).toAlgebra
  let l : Φ →ₐ[dual_algebraic_closure_Q] AlgebraicClosure (fraction_ring_of_polynomial Φ) := { ι with commutes' := fun _ => rfl }
  have h_edge : edge_point w₀ l = w :=
    Valuation.ext fun a => (hw₀ (algebraMap Φ (fraction_ring_of_polynomial Φ) a)).trans (valuation_preserved_on_base w v boolean_component_weight a)
  refine ⟨AlgebraicClosure (fraction_ring_of_polynomial Φ), inferInstance, inferInstance, inferInstance, w₀, l,
    algebraMap (fraction_ring_of_polynomial Φ) (AlgebraicClosure (fraction_ring_of_polynomial Φ)) (image_of_X Φ), ⟨fun c => ?_, fun x => ?_⟩, h_edge,
    residue_field_alg_closed_dual_hensel_bounded_subring w₀, ?_⟩
  · change w₀ (algebraMap (fraction_ring_of_polynomial Φ) _ (algebraMap Φ (fraction_ring_of_polynomial Φ) (algebraMap dual_algebraic_closure_Q Φ c))) = s.v c
    rw [hw₀, valuation_preserved_on_base w v boolean_component_weight, hw.1]
  · exact valuation_surjectivity_onto_extension s v (valuation_of_element_in_value_group s w hw.2 v boolean_component_weight) w₀ hw₀ x
  · intro P
    have hg : (algebraMap (fraction_ring_of_polynomial Φ) (AlgebraicClosure (fraction_ring_of_polynomial Φ)) ∘ ![image_of_X Φ]) =
        ![algebraMap (fraction_ring_of_polynomial Φ) (AlgebraicClosure (fraction_ring_of_polynomial Φ)) (image_of_X Φ)] := by
      funext i
      obtain rfl := Subsingleton.elim i 0
      rfl
    change w₀ (MvPolynomial.eval₂ ι ![algebraMap (fraction_ring_of_polynomial Φ) (AlgebraicClosure (fraction_ring_of_polynomial Φ)) (image_of_X Φ)] P) = _
    rw [← hg, ← MvPolynomial.eval₂_comp_left, ← MvPolynomial.aeval_def, hw₀, boolean_component_weight P, h_edge]

end bounded_height_framework.gaussian_theta_transformations.valuation_independence_main_theorems.residue_map_valuation_subring
