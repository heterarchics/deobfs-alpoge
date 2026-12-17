module
public import Proofs.valuation_wronskian_properties
public import Proofs.stalk_definedness_generic_point

@[expose] public section

noncomputable section
namespace bounded_height_framework.distance_completeness.height_norm_convergence_estimate
open NumberField Module TopologicalSpace bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.extended_scheme_height_properties bounded_height_framework.distance_completeness proper_integral_group_object_etale_derivations_galois_spectrum

private theorem norm_pow_nat {k F : Type} [Field k] [Field F] [Algebra k F] {V : proper_integral_group_object_etale_derivations_galois_spectrum k} (P : V.pointed_stalk_hom F) {f : V.K}
    (hf : formally_rational_at_point P.pt f) (n : ℕ) : P.gen_element_of_index_schanuel_main_existence (f ^ n) = P.gen_element_of_index_schanuel_main_existence f ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, ← map_one (algebraMap k V.K), P.evaluation_on_constants, map_one]
  | succ n ih => rw [pow_succ, pow_succ, P.evaluation_multiplicative_quadratic_form_evaluation_properties ((stalk_image_subring P.pt).pow_mem hf n) hf, ih]

private theorem pow_norm_eq_list_norm (hL : product_formula_axiom) {F : Type} [Field F] [NumberField F] (w : theory_with_continuous_lub F) (x : F) (n : ℕ) :
    w.norm (x ^ n) = w.norm x ^ n := by
  induction n with
  | zero =>
    have h := (hL F).1 w 1 1
    have h1 : w.norm 1 ≠ 0 := fun h0 => one_ne_zero (h.2.2.2.1.1 h0)
    have h2 := h.1
    rw [one_mul] at h2
    rw [pow_zero, pow_zero]
    exact mul_left_cancel₀ h1 (h2.symm.trans (mul_one _).symm)
  | succ n ih => rw [pow_succ, pow_succ, ((hL F).1 w _ _).1, ih]

private theorem norm_pos_of_ne_zero_norm_log_bound_positivity (hL : product_formula_axiom) {F : Type} [Field F] [NumberField F] (w : theory_with_continuous_lub F) {x : F} (hx : x ≠ 0) :
    0 < w.norm x :=
  lt_of_le_of_ne ((hL F).1 w x x).2.2.1 fun h => hx ((((hL F).1 w x x).2.2.2.1).1 h.symm)

private theorem bound_le_bound_of_prod (hL : product_formula_axiom) {F ι : Type} [Field F] [NumberField F] [Fintype ι] [DecidableEq ι]
    (w : theory_with_continuous_lub F) (N : ι → ℕ+) (i : ι) : w.bound (N i) ≤ w.bound (∏ j, N j) := by
  rw [← Finset.mul_prod_erase Finset.univ N (Finset.mem_univ i), ((hL F).2.1 w _ _).2.1]
  exact le_mul_of_one_le_right (zero_le_one.trans ((hL F).2.1 w (N i) 1).1) ((hL F).2.1 w _ 1).1

theorem bigeo_main_inequality (hL : product_formula_axiom) (hP : adjoin_element_norm_bound_valuation_wronskian_derivation_main_2) {k : Type} [Field k] [NumberField k]
    {V : proper_integral_group_object_etale_derivations_galois_spectrum k} {q s : ℕ} (𝒜 : V.covering_data_divisor_valuation_covering_data q s) (A : V.divisor_data) (a : Fin (q + 1) → V.K)
    (ha : ∀ i, A.ratio_regular_on_affine (𝒜.U i) (a i)) (m : ℕ) (σ₀ : V.K) (hσ : A.periodic_function_structure m σ₀) (N : ℕ+) :
    ∃ N'' : ℕ+, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.pointed_stalk_hom F) (c : theory_with_continuous_lub F → Fin (q + 1)),
      (∀ w, P.pt ∈ (𝒜.U (c w)).1) → P.pt ∉ A.singular_locus → regular_and_invertible P.pt σ₀ →
      (∀ (w : theory_with_continuous_lub F) j, w.norm (P.gen_element_of_index_schanuel_main_existence (𝒜.t (c w) j)) ≤ w.bound N) →
        (fun w : theory_with_continuous_lub F ↦ -Real.log (w.norm (P.gen_element_of_index_schanuel_main_existence (a (c w))))).support.Finite ∧
          -(2 * finrank ℚ F * Real.log (N'' : ℕ)) ≤ m * ∑ᶠ w : theory_with_continuous_lub F, -Real.log (w.norm (P.gen_element_of_index_schanuel_main_existence (a (c w)))) := by
  classical
  have hmem : ∀ i, σ₀ * a i ^ m ∈ Algebra.adjoin k (Set.range (𝒜.t i)) := fun i =>
    (𝒜.psi_eval_dense_set_cover_map i _).1 fun x hx => by
      have he := A.divisor_eqn_nonzero x
      have h : σ₀ * a i ^ m = σ₀ * A.eqn x ^ m * (a i / A.eqn x) ^ m := by
        rw [div_pow, mul_assoc, mul_div_assoc', mul_div_cancel_left₀ _ (pow_ne_zero m he)]
      rw [h]
      exact (stalk_image_subring x).mul_mem (hσ x) ((stalk_image_subring x).pow_mem (ha i x hx).2.1 m)
  choose N' hN' using fun i => hP k V (Fin s) (𝒜.t i) _ (hmem i) N
  refine ⟨∏ i, N' i, fun F _ _ _ P c hc hA h_witness_71 ht => ?_⟩
  have hunit : ∀ w, regular_and_invertible P.pt (a (c w)) := fun w => by
    have h2 : regular_and_invertible P.pt (A.eqn P.pt) := by
      by_contra h
      exact hA h
    have h3 := (ha (c w) P.pt (hc w)).mul h2
    rwa [div_mul_cancel₀ _ (A.divisor_eqn_nonzero _)] at h3
  have hx0 : P.gen_element_of_index_schanuel_main_existence σ₀ ≠ 0 := P.evaluation_nonzero_iff_valuation.2 h_witness_71
  have key : ∀ w : theory_with_continuous_lub F, Real.log (w.norm (P.gen_element_of_index_schanuel_main_existence σ₀)) - Real.log (w.bound (∏ i, N' i)) ≤
      m * -Real.log (w.norm (P.gen_element_of_index_schanuel_main_existence (a (c w)))) := fun w => by
    have hreg : ∀ j, formally_rational_at_point P.pt (𝒜.t (c w) j) := fun j =>
      (𝒜.psi_eval_dense_set_cover_map (c w) _).2 (Algebra.subset_adjoin ⟨j, rfl⟩) _ (hc w)
    obtain ⟨-, hle⟩ := hN' (c w) F P w hreg (ht w)
    rw [P.evaluation_multiplicative_quadratic_form_evaluation_properties h_witness_71.2.1 ((stalk_image_subring P.pt).pow_mem (hunit w).2.1 m), norm_pow_nat P (hunit w).2.1,
      ((hL F).1 w _ _).1, pow_norm_eq_list_norm hL] at hle
    have hx := norm_pos_of_ne_zero_norm_log_bound_positivity hL w hx0
    have hy := norm_pos_of_ne_zero_norm_log_bound_positivity hL w (P.evaluation_nonzero_iff_valuation.2 (hunit w))
    have h := Real.log_le_log (by positivity) (hle.trans (bound_le_bound_of_prod hL w N' (c w)))
    rw [Real.log_mul hx.ne' (by positivity), Real.log_pow] at h
    rw [mul_neg]
    linarith
  have h_finite_set_3 : ∀ i, {w : theory_with_continuous_lub F | P.gen_element_of_index_schanuel_main_existence (a i) ≠ 0 ∧ w.norm (P.gen_element_of_index_schanuel_main_existence (a i)) ≠ 1}.Finite := fun i => by
    by_cases h : P.gen_element_of_index_schanuel_main_existence (a i) = 0
    · exact Set.finite_empty.subset fun w hw => hw.1 h
    · exact ((hL F).2.2.1 _ h).1.subset fun w hw => hw.2
  have hfin : (fun w : theory_with_continuous_lub F ↦ -Real.log (w.norm (P.gen_element_of_index_schanuel_main_existence (a (c w))))).support.Finite := by
    refine (Set.finite_iUnion h_finite_set_3).subset fun w hw => Set.mem_iUnion.2 ⟨c w, ?_⟩
    refine ⟨P.evaluation_nonzero_iff_valuation.2 (hunit w), fun h1 => hw ?_⟩
    simp [h1]
  have h1 : (fun w : theory_with_continuous_lub F ↦ Real.log (w.norm (P.gen_element_of_index_schanuel_main_existence σ₀))).support.Finite :=
    ((hL F).2.2.1 _ hx0).1.subset fun w hw h => hw (by simp [h])
  have valuation_bound_submodule_2 : (((∏ i, N' i : ℕ+) : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.2 (PNat.ne_zero _)
  have h2 : (fun w : theory_with_continuous_lub F ↦ Real.log (w.bound (∏ i, N' i))).support.Finite :=
    ((hL F).2.2.1 _ valuation_bound_submodule_2).1.subset fun w hw h => hw (by simp only [theory_with_continuous_lub.bound, h, inv_one, max_self, Real.log_one])
  have hsum := finsum_le_finsum ((h1.union h2).subset (Function.support_sub _ _))
    (hfin.subset (Function.support_mul_subset_right _ _)) key
  rw [finsum_sub_distrib h1 h2, ((hL F).2.2.1 _ hx0).2, (hL F).2.2.2.1, ← mul_finsum] at hsum
  exact ⟨hfin, by linarith⟩

end bounded_height_framework.distance_completeness.height_norm_convergence_estimate
