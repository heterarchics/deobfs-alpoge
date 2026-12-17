import Mathlib
import Proofs.fin_prefix_degree_bounds
import Proofs.formally_etale_derivations
import Proofs.coeff_nat_abs_sum_bounds
import Proofs.valuation_integral_closure_4
import Proofs.place_height_bounds

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture.E.derivation_chain_rule_and_partial_derivatives

open MvPolynomial

noncomputable section

variable {slash_automatic_continuation_factor : Type} [Field slash_automatic_continuation_factor] [CharZero slash_automatic_continuation_factor]

theorem parametrized_family_existence {R : Type*} [CommSemiring R] [Algebra R slash_automatic_continuation_factor] (d : Derivation ℚ slash_automatic_continuation_factor slash_automatic_continuation_factor)
    (hd : ∀ r : R, d (algebraMap R slash_automatic_continuation_factor r) = 0) (η : Fin 10 → slash_automatic_continuation_factor) (G : MvPolynomial (Fin 10) R) :
    d (aeval η G) = ∑ j, aeval η (pderiv j G) * d (η j) := by
  classical
  induction G using MvPolynomial.induction_on with
  | C a => simp [hd]
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p n hp =>
    have h1 : ∀ j, aeval η (pderiv j (p * X n)) * d (η j) =
        η n * (aeval η (pderiv j p) * d (η j)) + aeval η p * (if n = j then d (η j) else 0) := by
      intro j
      rw [pderiv_mul, pderiv_X, map_add, map_mul, map_mul, aeval_X, Pi.single_apply]
      split_ifs <;> simp only [map_one, map_zero] <;> ring
    rw [Finset.sum_congr rfl (fun j _ => h1 j), Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, ← hp, Finset.sum_ite_eq, if_pos (Finset.mem_univ _), map_mul, aeval_X,
      Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    ring

theorem derivation_kills_integer_algebra_map_derivation_chain_rule_and_partial_derivatives (d : Derivation ℚ slash_automatic_continuation_factor slash_automatic_continuation_factor) (r : ℤ) : d (algebraMap ℤ slash_automatic_continuation_factor r) = 0 := by
  rw [eq_intCast]; exact d.map_intCast r

theorem pderiv_vars_subset_iterated_derivative_bounds_3 {R : Type*} [CommSemiring R] (k : Fin 10) (p : MvPolynomial (Fin 10) R) :
    (pderiv k p).vars ⊆ p.vars := by
  classical
  intro i hi
  rw [mem_vars_iff_mem_support] at hi ⊢
  obtain ⟨β, hβ, h_beta⟩ := hi
  refine ⟨β + Finsupp.single k 1, ?_, ?_⟩
  · rw [mem_support_iff, coeff_pderiv] at hβ
    rw [mem_support_iff]
    intro h0; exact hβ (by rw [h0, zero_mul])
  · rw [Finsupp.mem_support_iff] at h_beta ⊢
    rw [Finsupp.add_apply]; omega

theorem dual_expansion (z : ℕ) (η : Fin 10 → slash_automatic_continuation_factor) (d : Derivation ℚ slash_automatic_continuation_factor slash_automatic_continuation_factor) (k : Fin 10) (hk : k.val < z)
    (hd : integer_symplectic_pairing z η d k) (p : MvPolynomial (Fin 10) ℤ) (hp : p.vars ⊆ fin_lt_prefix_10 z) :
    d (aeval η p) = aeval η (pderiv k p) := by
  classical
  rw [parametrized_family_existence d (derivation_kills_integer_algebra_map_derivation_chain_rule_and_partial_derivatives d) η p, Finset.sum_eq_single k]
  · rw [hd k hk, if_pos rfl, mul_one]
  · intro j _ hjk
    by_cases hj : j ∈ p.vars
    · have eval2_eq_upper_half : j.val < z := by
        have := hp hj; simp only [fin_lt_prefix_10, Finset.mem_filter] at this; exact this.2
      rw [hd j eval2_eq_upper_half, if_neg hjk, mul_zero]
    · rw [pderiv_eq_zero_of_notMem_vars hj, map_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_univ k) h

theorem derivation_uniqueness_derivation_chain_rule_and_partial_derivatives (z δ : ℕ) {F : Type*} [Field F] [CharZero F] (ξ : Fin 10 → F)
    (m : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → slash_automatic_continuation_factor) (hG : global_witt_condition z δ ξ m η) (i : Fin 10)
    (d d' : Derivation ℚ slash_automatic_continuation_factor slash_automatic_continuation_factor) (hd : integer_symplectic_pairing z η d i) (hd' : integer_symplectic_pairing z η d' i) : d = d' := by
  obtain ⟨-, -, -, -, hfin, -, -⟩ := hG
  haveI := hfin
  haveI : Algebra.IsSeparable (adjoin_intermediate_field_field_extension_existence_3 z η) slash_automatic_continuation_factor := Algebra.IsAlgebraic.isSeparable_of_perfectField
  haveI := Algebra.FormallyEtale.of_isSeparable (adjoin_intermediate_field_field_extension_existence_3 z η) slash_automatic_continuation_factor
  apply elliptic_torsion_conjecture.G.formally_etale_derivation_extension.formally_unramified_derivation_uniqueness ℚ (adjoin_intermediate_field_field_extension_existence_3 z η) slash_automatic_continuation_factor d d'
  rintro ⟨a, ha⟩
  show d a = d' a
  have ha' : a ∈ IntermediateField.adjoin ℚ (η '' fin_lt_set_10 z) := ha
  clear ha
  induction ha' using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨j, hj, rfl⟩ := hx
    rw [hd j hj, hd' j hj]
  | algebraMap x => exact (d.map_algebraMap x).trans (d'.map_algebraMap x).symm
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | inv x _ hx => rw [Derivation.leibniz_inv, Derivation.leibniz_inv, hx]
  | mul x y _ _ hx hy => rw [Derivation.leibniz, Derivation.leibniz, hx, hy]

omit [Field slash_automatic_continuation_factor] [CharZero slash_automatic_continuation_factor] in
theorem range_subtype_eq_image (z : ℕ) (η : Fin 10 → slash_automatic_continuation_factor) :
    Set.range (fun i : {i : Fin 10 // i.val < z} => η i.1) = η '' fin_lt_set_10 z := by
  ext x; simp [fin_lt_set_10]

theorem derivation_kills_rational_algebra_map (D : Derivation ℤ slash_automatic_continuation_factor slash_automatic_continuation_factor) (q : ℚ) : D (algebraMap ℚ slash_automatic_continuation_factor q) = 0 := by
  have hden : ((q.den : ℕ) : slash_automatic_continuation_factor) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have h1 : ((q.den : ℕ) : slash_automatic_continuation_factor) * algebraMap ℚ slash_automatic_continuation_factor q = ((q.num : ℤ) : slash_automatic_continuation_factor) := by
    rw [eq_ratCast, Rat.cast_def, mul_div_cancel₀ _ hden]
  have h2 := congrArg D h1
  rw [Derivation.leibniz, D.map_natCast, smul_zero, add_zero, D.map_intCast, smul_eq_mul] at h2
  exact (mul_eq_zero.mp h2).resolve_left hden

def int_to_rat_matrix (D : Derivation ℤ slash_automatic_continuation_factor slash_automatic_continuation_factor) : Derivation ℚ slash_automatic_continuation_factor slash_automatic_continuation_factor :=
  Derivation.mk'
    { toFun := D
      map_add' := D.map_add
      map_smul' := fun q x => by
        rw [Algebra.smul_def, D.leibniz, derivation_kills_rational_algebra_map D q, smul_zero, add_zero, smul_eq_mul,
          RingHom.id_apply, Algebra.smul_def] }
    (fun a b => D.leibniz a b)

theorem extend_derivation_to_rat_apply (D : Derivation ℤ slash_automatic_continuation_factor slash_automatic_continuation_factor) (x : slash_automatic_continuation_factor) : int_to_rat_matrix D x = D x := rfl

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem derivation_existence_derivation_chain_rule_and_partial_derivatives (z δ : ℕ) {F : Type} [Field F] [CharZero F] (ξ : Fin 10 → F)
    (m : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → slash_automatic_continuation_factor) (hG : global_witt_condition z δ ξ m η) (i : Fin 10)
    (hi : i.val < z) : ∃ d : Derivation ℚ slash_automatic_continuation_factor slash_automatic_continuation_factor, integer_symplectic_pairing z η d i := by
  classical
  obtain ⟨-, hind, -, -, hfin, -, -⟩ := hG
  let ι := {i : Fin 10 // i.val < z}
  let x : ι → slash_automatic_continuation_factor := fun i => η i.1
  let lattice_structure := Algebra.adjoin ℚ (Set.range x)
  let has_unit_determinant_submatrix := IntermediateField.adjoin ℚ (Set.range x)
  have h_frobenius_2 : FiniteDimensional has_unit_determinant_submatrix slash_automatic_continuation_factor := by
    show FiniteDimensional (IntermediateField.adjoin ℚ (Set.range x)) slash_automatic_continuation_factor
    rw [range_subtype_eq_image]; exact hfin
  let e : MvPolynomial ι ℚ ≃ₐ[ℚ] lattice_structure := hind.aevalEquiv
  let structure_compatibility_and_submodule_decomposition : Derivation ℚ lattice_structure lattice_structure :=
    Derivation.mk' (e.toLinearMap ∘ₗ (pderiv ⟨i, hi⟩ : Derivation ℚ _ _).toLinearMap ∘ₗ
        e.symm.toLinearMap) (fun a b => by
      show e (pderiv ⟨i, hi⟩ (e.symm (a * b))) =
        a • e (pderiv ⟨i, hi⟩ (e.symm b)) + b • e (pderiv ⟨i, hi⟩ (e.symm a))
      rw [map_mul, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul,
        AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply, smul_eq_mul, smul_eq_mul])
  obtain ⟨D1, hD1, -⟩ := elliptic_torsion_conjecture.G.derivation_extension_localization_result ℤ lattice_structure has_unit_determinant_submatrix (nonZeroDivisors lattice_structure) (structure_compatibility_and_submodule_decomposition.restrictScalars ℤ)
  obtain ⟨ring_hom_valuation_descend, valuation_descend, -⟩ := elliptic_torsion_conjecture.G.derivation_uniqueness_finite_dim_result ℤ has_unit_determinant_submatrix slash_automatic_continuation_factor D1
  refine ⟨int_to_rat_matrix ring_hom_valuation_descend, fun j hj => ?_⟩
  rw [extend_derivation_to_rat_apply]
  have eta_algebra_map_eq : η j = algebraMap has_unit_determinant_submatrix slash_automatic_continuation_factor (algebraMap lattice_structure has_unit_determinant_submatrix (e (X ⟨j, hj⟩))) := by
    show η j = ((e (X ⟨j, hj⟩) : lattice_structure) : slash_automatic_continuation_factor)
    rw [AlgebraicIndependent.aevalEquiv_apply_coe, aeval_X]
  rw [eta_algebra_map_eq, valuation_descend, hD1]
  have h2 : (structure_compatibility_and_submodule_decomposition.restrictScalars ℤ) (e (X ⟨j, hj⟩)) = e (pderiv ⟨i, hi⟩ (X ⟨j, hj⟩)) := by
    show e (pderiv ⟨i, hi⟩ (e.symm (e _))) = _
    rw [AlgEquiv.symm_apply_apply]
  rw [h2]
  show ((e (pderiv ⟨i, hi⟩ (X ⟨j, hj⟩)) : lattice_structure) : slash_automatic_continuation_factor) = _
  rw [AlgebraicIndependent.aevalEquiv_apply_coe, pderiv_X, Pi.single_apply]
  by_cases hji : j = i
  · subst hji; simp
  · have : (⟨j, hj⟩ : ι) ≠ ⟨i, hi⟩ := fun h => hji (congrArg Subtype.val h)
    simp [this, hji]

end

end elliptic_torsion_conjecture.E.derivation_chain_rule_and_partial_derivatives

namespace elliptic_torsion_conjecture.E

theorem unique_derivation_existence_field_extension_existence_3_3 : unique_derivation_existence_field_extension_existence_3_2 := by
  intro F _ _ slash_automatic_continuation_factor _ _ z δ ξ m η hG i hi
  obtain ⟨d, hd⟩ := derivation_chain_rule_and_partial_derivatives.derivation_existence_derivation_chain_rule_and_partial_derivatives z δ ξ m η hG i hi
  exact ⟨d, hd, fun d' hd' => derivation_chain_rule_and_partial_derivatives.derivation_uniqueness_derivation_chain_rule_and_partial_derivatives z δ ξ m η hG i d' d hd' hd⟩

end elliptic_torsion_conjecture.E

namespace elliptic_torsion_conjecture.E.derivation_chain_rule_and_partial_derivatives

open MvPolynomial

noncomputable section

variable {slash_automatic_continuation_factor : Type} [Field slash_automatic_continuation_factor] [CharZero slash_automatic_continuation_factor]

abbrev split_matrix_action (p : MvPolynomial (Fin 10) ℤ) : MvPolynomial (Fin 10) ℚ := map (algebraMap ℤ ℚ) p

theorem aeval_map_int_to_rat_eq (η : Fin 10 → slash_automatic_continuation_factor) (p : MvPolynomial (Fin 10) ℤ) : aeval η (split_matrix_action p) = aeval η p :=
  aeval_map_algebraMap ℚ η p

theorem total_degree_preserved_under_int_to_rat (p : MvPolynomial (Fin 10) ℤ) : (split_matrix_action p).totalDegree = p.totalDegree := by
  unfold totalDegree
  rw [support_map_of_injective p (algebraMap ℤ ℚ).injective_int]

theorem pderiv_total_degree_bound_algebraic_independence_transcendence {R : Type} [CommSemiring R] (i : Fin 10) (f : MvPolynomial (Fin 10) R) :
    (pderiv i f).totalDegree ≤ f.totalDegree := by
  have e : pderiv i f = ∑ m ∈ f.support,
      monomial (m - Finsupp.single i 1) (f.coeff m * (m i : R)) := by
    conv_lhs => rw [as_sum f]
    rw [map_sum]
    simp only [pderiv_monomial]
  rw [e]
  refine totalDegree_finsetSum_le fun m hm => ?_
  exact (totalDegree_monomial_le _ _).trans
    ((elliptic_torsion_conjecture.G.elliptic_curve_lattice_period.sub_total_degree_le_total_degree m (Finsupp.single i 1)).trans (le_totalDegree hm))

def eigenvector_equation (m : Fin 10 → MvPolynomial (Fin 10) ℤ) (S : Finset (Fin 10)) : MvPolynomial (Fin 10) ℤ :=
  ∏ j ∈ S, pderiv j (m j)

theorem partial_derivative_product_subset_split (m : Fin 10 → MvPolynomial (Fin 10) ℤ) {S T : Finset (Fin 10)} (h : S ⊆ T) :
    eigenvector_equation m T = eigenvector_equation m (T \ S) * eigenvector_equation m S := by
  classical
  unfold eigenvector_equation; rw [Finset.prod_sdiff h]

theorem partial_derivative_product_degree_bound (z δ : ℕ) (m : Fin 10 → MvPolynomial (Fin 10) ℤ) (hT : derivation_on_polynomial_ring z δ m)
    (S : Finset (Fin 10)) (hS : S ⊆ fin_ge_suffix z) : (eigenvector_equation m S).totalDegree ≤ δ * S.card := by
  unfold eigenvector_equation
  refine (totalDegree_finset_prod _ _).trans ?_
  rw [mul_comm, ← smul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun j hj => ?_
  have hz : z ≤ j.val := by
    have := hS hj; simp only [fin_ge_suffix, Finset.mem_filter] at this; exact this.2
  exact (pderiv_total_degree_bound_algebraic_independence_transcendence j (m j)).trans (hT j hz).2.1

theorem derivation_partial_derivative_relation (d : Derivation ℚ slash_automatic_continuation_factor slash_automatic_continuation_factor) (η : Fin 10 → slash_automatic_continuation_factor) (j : Fin 10)
    (p : MvPolynomial (Fin 10) ℤ) (hp : p.vars ⊆ fin_le_prefix j) (h0 : aeval η p = 0) :
    aeval η (pderiv j p) * d (η j) =
      -∑ k ∈ Finset.univ.filter (· < j), aeval η (pderiv k p) * d (η k) := by
  classical
  have h := parametrized_family_existence d (derivation_kills_integer_algebra_map_derivation_chain_rule_and_partial_derivatives d) η p
  rw [h0, d.map_zero, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· < j)] at h
  have h2 : ∑ k ∈ Finset.univ.filter (fun k => ¬ k < j), aeval η (pderiv k p) * d (η k) =
      aeval η (pderiv j p) * d (η j) := by
    refine Finset.sum_eq_single_of_mem j (by simp) fun k hk hkj => ?_
    have hjk : j < k := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hk
      exact lt_of_le_of_ne hk (Ne.symm hkj)
    have hkv : k ∉ p.vars := fun hkv => by
      have := hp hkv; simp only [fin_le_prefix, Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact absurd this (not_le.mpr hjk)
    rw [pderiv_eq_zero_of_notMem_vars hkv, map_zero, zero_mul]
  rw [h2] at h
  linear_combination -h

theorem derivation_product_representable (z δ : ℕ) (m : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → slash_automatic_continuation_factor)
    (d : Derivation ℚ slash_automatic_continuation_factor slash_automatic_continuation_factor) (i : Fin 10) (hT : derivation_on_polynomial_ring z δ m)
    (hm : ∀ j : Fin 10, z ≤ j.val → aeval η (m j) = 0) (hd : integer_symplectic_pairing z η d i) :
    ∀ j : Fin 10, ∃ G : MvPolynomial (Fin 10) ℚ,
      G.totalDegree ≤ δ * ((fin_ge_suffix z).filter (· ≤ j)).card ∧
      aeval η (eigenvector_equation m ((fin_ge_suffix z).filter (· ≤ j))) * d (η j) = aeval η G := by
  classical
  have key : ∀ n, ∀ j : Fin 10, j.val = n → ∃ G : MvPolynomial (Fin 10) ℚ,
      G.totalDegree ≤ δ * ((fin_ge_suffix z).filter (· ≤ j)).card ∧
      aeval η (eigenvector_equation m ((fin_ge_suffix z).filter (· ≤ j))) * d (η j) = aeval η G := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro j hjn
    by_cases eval2_eq_upper_half : j.val < z
    · have hS : (fin_ge_suffix z).filter (· ≤ j) = ∅ := by
        ext k
        simp only [fin_ge_suffix, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_and, not_le]
        intro hk
        by_contra hkj
        push_neg at hkj
        have : k.val ≤ j.val := hkj
        omega
      refine ⟨C (if j = i then 1 else 0), by rw [totalDegree_C]; exact Nat.zero_le _, ?_⟩
      rw [hS, eigenvector_equation, Finset.prod_empty, map_one, one_mul, hd j eval2_eq_upper_half, aeval_C]
      split_ifs <;> simp
    · push_neg at eval2_eq_upper_half
      set T := (fin_ge_suffix z).filter (· < j) with ht_def
      have h_j_not_mem_t : j ∉ T := by simp [T]
      have h_sum_def : (fin_ge_suffix z).filter (· ≤ j) = insert j T := by
        ext k
        simp only [T, fin_ge_suffix, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · rintro ⟨from_membership, transfer_prop_a⟩
          rcases lt_or_eq_of_le transfer_prop_a with h | h
          · exact Or.inr ⟨from_membership, h⟩
          · exact Or.inl h
        · rintro (h | ⟨from_membership, transfer_prop_a⟩)
          · subst h; exact ⟨eval2_eq_upper_half, le_refl _⟩
          · exact ⟨from_membership, le_of_lt transfer_prop_a⟩
      have hsub : ∀ k : Fin 10, k < j → (fin_ge_suffix z).filter (· ≤ k) ⊆ T := by
        intro k hkj x hx
        simp only [T, fin_ge_suffix, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact ⟨hx.1, lt_of_le_of_lt hx.2 hkj⟩
      have h_bounded_growth_3 : ∀ k : Fin 10, k < j → ∃ G : MvPolynomial (Fin 10) ℚ,
          G.totalDegree ≤ δ * ((fin_ge_suffix z).filter (· ≤ k)).card ∧
          aeval η (eigenvector_equation m ((fin_ge_suffix z).filter (· ≤ k))) * d (η k) = aeval η G :=
        fun k hk => ih k.val (by rw [← hjn]; exact hk) k rfl
      choose! compatible_valuation_subring_valuation_subring_evaluation_3 h_chart chart_bound using h_bounded_growth_3
      have hrel := derivation_partial_derivative_relation d η j (m j) (hT j eval2_eq_upper_half).1.1.1 (hm j eval2_eq_upper_half)
      refine ⟨-∑ k ∈ Finset.univ.filter (· < j),
        split_matrix_action (pderiv k (m j)) * split_matrix_action (eigenvector_equation m (T \ (fin_ge_suffix z).filter (· ≤ k))) * compatible_valuation_subring_valuation_subring_evaluation_3 k, ?_, ?_⟩
      · rw [totalDegree_neg, h_sum_def, Finset.card_insert_of_notMem h_j_not_mem_t]
        refine totalDegree_finsetSum_le fun k hk => ?_
        have hkj : k < j := by simpa using hk
        have h1 := partial_derivative_product_degree_bound z δ m hT (T \ (fin_ge_suffix z).filter (· ≤ k))
          (fun x hx => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).1)
        have h2 : δ * (T \ (fin_ge_suffix z).filter (· ≤ k)).card + δ * ((fin_ge_suffix z).filter (· ≤ k)).card =
            δ * T.card := by
          rw [← Nat.mul_add, Finset.card_sdiff_add_card_eq_card (hsub k hkj)]
        have h3 := (pderiv_total_degree_bound_algebraic_independence_transcendence k (m j)).trans (hT j eval2_eq_upper_half).2.1
        refine (totalDegree_mul _ _).trans ?_
        refine (Nat.add_le_add_right (totalDegree_mul _ _) _).trans ?_
        rw [total_degree_preserved_under_int_to_rat, total_degree_preserved_under_int_to_rat]
        have h4 := h_chart k hkj
        nlinarith
      · rw [h_sum_def, eigenvector_equation, Finset.prod_insert h_j_not_mem_t, ← eigenvector_equation, map_mul, mul_comm (aeval η (pderiv j (m j))),
          mul_assoc, hrel, map_neg, map_sum, mul_neg, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkj : k < j := by simpa using hk
        rw [partial_derivative_product_subset_split m (hsub k hkj), map_mul, map_mul, map_mul, aeval_map_int_to_rat_eq, aeval_map_int_to_rat_eq, ← chart_bound k hkj]
        ring
  exact fun j => key j.val j rfl

end

end elliptic_torsion_conjecture.E.derivation_chain_rule_and_partial_derivatives

namespace elliptic_torsion_conjecture.E

open MvPolynomial

theorem derivation_represented_by_polynomial_field_extension_existence_3_3 : derivation_represented_by_polynomial_field_extension_existence_3_2 := by
  classical
  intro F _ _ slash_automatic_continuation_factor _ _ z δ ξ m η d i _ hT hG _ _ hd j
  obtain ⟨G, wronskian_valuation_bounds, term_wlvqbu⟩ := derivation_chain_rule_and_partial_derivatives.derivation_product_representable z δ m η d i hT hG.2.2.2.1 hd j
  have hsub : (fin_ge_suffix z).filter (· ≤ j) ⊆ fin_ge_suffix z := Finset.filter_subset _ _
  refine ⟨derivation_chain_rule_and_partial_derivatives.split_matrix_action (derivation_chain_rule_and_partial_derivatives.eigenvector_equation m (fin_ge_suffix z \ (fin_ge_suffix z).filter (· ≤ j))) * G, ?_, ?_⟩
  · refine (totalDegree_mul _ _).trans ?_
    rw [derivation_chain_rule_and_partial_derivatives.total_degree_preserved_under_int_to_rat]
    have h1 := derivation_chain_rule_and_partial_derivatives.partial_derivative_product_degree_bound z δ m hT (fin_ge_suffix z \ (fin_ge_suffix z).filter (· ≤ j)) Finset.sdiff_subset
    have h2 : δ * (fin_ge_suffix z \ (fin_ge_suffix z).filter (· ≤ j)).card + δ * ((fin_ge_suffix z).filter (· ≤ j)).card =
        δ * (fin_ge_suffix (n := 10) z).card := by
      rw [← Nat.mul_add, Finset.card_sdiff_add_card_eq_card hsub]
    have h3 : (fin_ge_suffix (n := 10) z).card ≤ 10 := by
      simpa using Finset.card_le_univ (fin_ge_suffix (n := 10) z)
    have h4 : δ * (fin_ge_suffix (n := 10) z).card ≤ 10 * δ := by nlinarith
    omega
  · show aeval η (derivation_chain_rule_and_partial_derivatives.eigenvector_equation m (fin_ge_suffix z)) * d (η j) = _
    rw [derivation_chain_rule_and_partial_derivatives.partial_derivative_product_subset_split m hsub, map_mul, map_mul, derivation_chain_rule_and_partial_derivatives.aeval_map_int_to_rat_eq, mul_assoc, term_wlvqbu]

end elliptic_torsion_conjecture.E

namespace elliptic_torsion_conjecture.E.derivation_chain_rule_and_partial_derivatives

open MvPolynomial

noncomputable section

variable {slash_automatic_continuation_factor : Type} [Field slash_automatic_continuation_factor] [CharZero slash_automatic_continuation_factor]

theorem base_polynomial_degree_at_most_3 : (elliptic_torsion_conjecture.second_deriv_exists_at ℤ).totalDegree ≤ 3 := by
  unfold elliptic_torsion_conjecture.second_deriv_exists_at elliptic_torsion_conjecture.x3 elliptic_torsion_conjecture.x4
  refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
  · rw [totalDegree_X_pow]
  · rw [totalDegree_X_pow]; norm_num

def split_base_polynomial_product (lam : Fin 10 → MvPolynomial (Fin 10) ℤ) : MvPolynomial (Fin 10) ℤ :=
  bind₁ (fun i => lam (Fin.castAdd 5 i)) (elliptic_torsion_conjecture.second_deriv_exists_at ℤ) * bind₁ (fun i => lam (Fin.natAdd 5 i)) (elliptic_torsion_conjecture.second_deriv_exists_at ℤ)

def le_pow_two (z : ℕ) (lam m : Fin 10 → MvPolynomial (Fin 10) ℤ) : MvPolynomial (Fin 10) ℤ :=
  distance_approximation_bounds z m * split_base_polynomial_product lam

theorem split_base_polynomial_degree_bound (δ : ℕ) (lam mu : Fin 10 → MvPolynomial (Fin 10) ℤ) (hL : inverse_polynomial_pair δ lam mu) :
    (split_base_polynomial_product lam).totalDegree ≤ 6 := by
  have h1 : ∀ i, (lam i).totalDegree ≤ 1 := fun i => (hL.1 i).1.totalDegree_le
  refine (totalDegree_mul _ _).trans ?_
  have a := (elliptic_torsion_conjecture.G.bind1_bound_coeff_and_degree_height_bounds_and_derivations_3 (Fin 5) (Fin 10) (elliptic_torsion_conjecture.second_deriv_exists_at ℤ) (fun i => lam (Fin.castAdd 5 i))).2
    (fun i => h1 _)
  have b := (elliptic_torsion_conjecture.G.bind1_bound_coeff_and_degree_height_bounds_and_derivations_3 (Fin 5) (Fin 10) (elliptic_torsion_conjecture.second_deriv_exists_at ℤ) (fun i => lam (Fin.natAdd 5 i))).2
    (fun i => h1 _)
  have c := base_polynomial_degree_at_most_3
  omega

theorem degree_bound_derivation_chain_rule_and_partial_derivatives (z δ : ℕ) (m : Fin 10 → MvPolynomial (Fin 10) ℤ) (hT : derivation_on_polynomial_ring z δ m) :
    (distance_approximation_bounds z m).totalDegree ≤ 10 * δ := by
  have h := partial_derivative_product_degree_bound z δ m hT (fin_ge_suffix z) (subset_refl _)
  have h3 : (fin_ge_suffix (n := 10) z).card ≤ 10 := by simpa using Finset.card_le_univ (fin_ge_suffix (n := 10) z)
  have h4 : δ * (fin_ge_suffix (n := 10) z).card ≤ 10 * δ := by nlinarith
  exact h.trans h4

theorem combined_polynomial_degree_bound_derivation_chain_rule_and_partial_derivatives (z δ : ℕ) (lam mu m : Fin 10 → MvPolynomial (Fin 10) ℤ) (hL : inverse_polynomial_pair δ lam mu)
    (hT : derivation_on_polynomial_ring z δ m) : (le_pow_two z lam m).totalDegree ≤ 10 * δ + 6 :=
  (totalDegree_mul _ _).trans (add_le_add (degree_bound_derivation_chain_rule_and_partial_derivatives z δ m hT) (split_base_polynomial_degree_bound δ lam mu hL))

theorem evaluation_of_combined_polynomial (z : ℕ) (lam m : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → slash_automatic_continuation_factor) :
    psi_alpha z lam m η = aeval η (le_pow_two z lam m) := by
  unfold psi_alpha le_pow_two split_base_polynomial_product
  rw [map_mul, map_mul, aeval_bind₁, aeval_bind₁, mul_assoc]
  rfl

theorem mul_totalDegree_le_add (z δ : ℕ) {F : Type} [Field F] [CharZero F] (ξ : Fin 10 → F)
    (m : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → slash_automatic_continuation_factor) (d : Derivation ℚ slash_automatic_continuation_factor slash_automatic_continuation_factor) (i : Fin 10)
    (hδ : 1 ≤ δ) (hT : derivation_on_polynomial_ring z δ m) (hG : global_witt_condition z δ ξ m η) (hΔ : aeval η (distance_approximation_bounds z m) ≠ 0)
    (hi : i.val < z) (hd : integer_symplectic_pairing z η d i) (X : MvPolynomial (Fin 10) ℚ) :
    ∃ A : MvPolynomial (Fin 10) ℚ, A.totalDegree ≤ X.totalDegree + 10 * δ ∧
      aeval η (distance_approximation_bounds z m) * d (aeval η X) = aeval η A := by
  choose h_derivation_5 h_represented h_torsion_derivation using elliptic_torsion_conjecture.E.derivation_represented_by_polynomial_field_extension_existence_3_3 F slash_automatic_continuation_factor z δ ξ m η d i hδ hT hG hΔ hi hd
  refine ⟨∑ j, pderiv j X * h_derivation_5 j, ?_, ?_⟩
  · exact totalDegree_finsetSum_le fun j _ =>
      (totalDegree_mul _ _).trans (add_le_add (pderiv_total_degree_bound_algebraic_independence_transcendence j X) (h_represented j))
  · rw [parametrized_family_existence d (fun r => d.map_algebraMap r) η X, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, ← h_torsion_derivation j]; ring

end

end elliptic_torsion_conjecture.E.derivation_chain_rule_and_partial_derivatives

namespace elliptic_torsion_conjecture.E

open MvPolynomial

theorem filtered_ideal_structure_field_extension_existence_3_3 : filtered_ideal_structure_field_extension_existence_3_2 := by
  intro F _ _ slash_automatic_continuation_factor _ _ z δ ξ lam mu m η hδ hL hT hG hu
  have hu' : aeval η (derivation_chain_rule_and_partial_derivatives.le_pow_two z lam m) ≠ 0 := by rwa [← derivation_chain_rule_and_partial_derivatives.evaluation_of_combined_polynomial]
  have hΔ : aeval η (distance_approximation_bounds z m) ≠ 0 := by
    intro h; apply hu'; rw [derivation_chain_rule_and_partial_derivatives.le_pow_two, map_mul, h, zero_mul]
  have pairwise_disjoint_x := derivation_chain_rule_and_partial_derivatives.combined_polynomial_degree_bound_derivation_chain_rule_and_partial_derivatives z δ lam mu m hL hT
  refine ⟨fun k => ⟨⟨0, by simp, by simp⟩, fun φ ψ hφ hψ => ?_⟩, ?_, ?_, ?_⟩
  · obtain ⟨ideal_dimension_formula, h1, rfl⟩ := hφ
    obtain ⟨G2, h2, rfl⟩ := hψ
    exact ⟨⟨ideal_dimension_formula + G2, (totalDegree_add _ _).trans (max_le h1 h2), by rw [map_add, add_div]⟩,
      ⟨-ideal_dimension_formula, by rw [totalDegree_neg]; exact h1, by rw [map_neg, neg_div]⟩⟩
  · intro k k' φ ψ hφ hψ
    obtain ⟨ideal_dimension_formula, h1, rfl⟩ := hφ
    obtain ⟨G2, h2, rfl⟩ := hψ
    refine ⟨ideal_dimension_formula * G2, (totalDegree_mul _ _).trans ?_, by rw [map_mul, pow_add, div_mul_div_comm]⟩
    rw [Nat.mul_add]; exact add_le_add h1 h2
  · intro k k' hkk' φ hφ
    obtain ⟨G, h1, rfl⟩ := hφ
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hkk'
    refine ⟨G * derivation_chain_rule_and_partial_derivatives.split_matrix_action (derivation_chain_rule_and_partial_derivatives.le_pow_two z lam m) ^ c, (totalDegree_mul _ _).trans ?_, ?_⟩
    · have := totalDegree_pow (derivation_chain_rule_and_partial_derivatives.split_matrix_action (derivation_chain_rule_and_partial_derivatives.le_pow_two z lam m)) c
      rw [derivation_chain_rule_and_partial_derivatives.total_degree_preserved_under_int_to_rat] at this
      have h2 : c * (derivation_chain_rule_and_partial_derivatives.le_pow_two z lam m).totalDegree ≤ c * (30 * δ) :=
        Nat.mul_le_mul_left _ (by omega)
      nlinarith
    · rw [map_mul, map_pow, derivation_chain_rule_and_partial_derivatives.aeval_map_int_to_rat_eq, ← derivation_chain_rule_and_partial_derivatives.evaluation_of_combined_polynomial, pow_add]
      field_simp
  · intro d i hi hd k φ hφ
    obtain ⟨G, h1, rfl⟩ := hφ
    obtain ⟨matrix_quadratic_form_bounds, h_degree_bound_38, total_degree_bound_3⟩ := derivation_chain_rule_and_partial_derivatives.mul_totalDegree_le_add z δ ξ m η d i hδ hT hG hΔ hi hd G
    obtain ⟨theta_series_lie_algebra, mul_total_degree_le, h_total_degree_bound_4⟩ := derivation_chain_rule_and_partial_derivatives.mul_totalDegree_le_add z δ ξ m η d i hδ hT hG hΔ hi hd
      (derivation_chain_rule_and_partial_derivatives.split_matrix_action (derivation_chain_rule_and_partial_derivatives.le_pow_two z lam m))
    rw [derivation_chain_rule_and_partial_derivatives.total_degree_preserved_under_int_to_rat] at mul_total_degree_le
    rw [derivation_chain_rule_and_partial_derivatives.aeval_map_int_to_rat_eq, ← derivation_chain_rule_and_partial_derivatives.evaluation_of_combined_polynomial] at h_total_degree_bound_4
    have deriv_norm_bound := derivation_chain_rule_and_partial_derivatives.split_base_polynomial_degree_bound δ lam mu hL
    refine ⟨derivation_chain_rule_and_partial_derivatives.split_matrix_action (derivation_chain_rule_and_partial_derivatives.le_pow_two z lam m) * derivation_chain_rule_and_partial_derivatives.split_matrix_action (derivation_chain_rule_and_partial_derivatives.split_base_polynomial_product lam) * matrix_quadratic_form_bounds -
      C (k : ℚ) * G * derivation_chain_rule_and_partial_derivatives.split_matrix_action (derivation_chain_rule_and_partial_derivatives.split_base_polynomial_product lam) * theta_series_lie_algebra, ?_, ?_⟩
    · refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
      · refine (totalDegree_mul _ _).trans ?_
        refine (Nat.add_le_add_right (totalDegree_mul _ _) _).trans ?_
        rw [derivation_chain_rule_and_partial_derivatives.total_degree_preserved_under_int_to_rat, derivation_chain_rule_and_partial_derivatives.total_degree_preserved_under_int_to_rat]
        nlinarith
      · refine (totalDegree_mul _ _).trans ?_
        refine (Nat.add_le_add_right (totalDegree_mul _ _) _).trans ?_
        refine (Nat.add_le_add_right (Nat.add_le_add_right (totalDegree_mul _ _) _) _).trans ?_
        rw [derivation_chain_rule_and_partial_derivatives.total_degree_preserved_under_int_to_rat, totalDegree_C]
        nlinarith
    · have hUV : psi_alpha z lam m η = aeval η (distance_approximation_bounds z m) * aeval η (derivation_chain_rule_and_partial_derivatives.split_base_polynomial_product lam) := by
        rw [derivation_chain_rule_and_partial_derivatives.evaluation_of_combined_polynomial, derivation_chain_rule_and_partial_derivatives.le_pow_two, map_mul]
      set u := psi_alpha z lam m η with h_u_exists_2
      set a := aeval η G
      set Δ' := aeval η (distance_approximation_bounds z m)
      set v := aeval η (derivation_chain_rule_and_partial_derivatives.split_base_polynomial_product lam)
      rw [map_sub, map_mul, map_mul, map_mul, map_mul, map_mul, derivation_chain_rule_and_partial_derivatives.aeval_map_int_to_rat_eq,
        derivation_chain_rule_and_partial_derivatives.aeval_map_int_to_rat_eq, ← derivation_chain_rule_and_partial_derivatives.evaluation_of_combined_polynomial, aeval_C, ← total_degree_bound_3, ← h_total_degree_bound_4, Derivation.leibniz_div,
        Derivation.leibniz_pow]
      simp only [smul_eq_mul, nsmul_eq_mul]
      have ratio_le_sum_cross : v ≠ 0 := by intro h; apply hu; rw [hUV, h, mul_zero]
      have h_discriminant_eq : Δ' ≠ 0 := hΔ
      rcases k with _ | k
      · simp only [pow_zero, Nat.cast_zero, zero_mul, sub_zero, inv_one, one_pow, one_mul,
          zero_add, mul_zero]
        rw [← h_u_exists_2, hUV]
        simp only [map_zero, zero_mul, sub_zero]
        field_simp
        ring
      · rw [Nat.add_sub_cancel]
        rw [← h_u_exists_2, hUV]
        simp only [algebraMap_eq, map_natCast]
        field_simp
        ring

end elliptic_torsion_conjecture.E

namespace elliptic_torsion_conjecture.E.derivation_chain_rule_and_partial_derivatives

open MvPolynomial

noncomputable section

variable {slash_automatic_continuation_factor : Type} [Field slash_automatic_continuation_factor] [CharZero slash_automatic_continuation_factor]

theorem valuation_of_rational_map_is_zero (z : ℕ) (η : Fin 10 → slash_automatic_continuation_factor) (w : Fin 10) (nu : AddValuation slash_automatic_continuation_factor (WithTop ℤ)) (π : slash_automatic_continuation_factor)
    (hP : elliptic_torsion_conjecture.G.valuation_admissibility_height_bounds_and_derivations (κ := adjoin_intermediate_field_strict z η) (η w) nu π) (c : ℚ) (hc : c ≠ 0) :
    nu (algebraMap ℚ slash_automatic_continuation_factor c) = 0 := by
  rw [IsScalarTower.algebraMap_apply ℚ (adjoin_intermediate_field_strict z η) slash_automatic_continuation_factor]
  exact hP.1 _ ((map_ne_zero_iff _ (algebraMap ℚ (adjoin_intermediate_field_strict z η)).injective).mpr hc)

theorem valuation_nonneg_rational (z : ℕ) (η : Fin 10 → slash_automatic_continuation_factor) (w : Fin 10) (nu : AddValuation slash_automatic_continuation_factor (WithTop ℤ))
    (π : slash_automatic_continuation_factor) (hP : elliptic_torsion_conjecture.G.valuation_admissibility_height_bounds_and_derivations (κ := adjoin_intermediate_field_strict z η) (η w) nu π) (c : ℚ) :
    0 ≤ nu (algebraMap ℚ slash_automatic_continuation_factor c) := by
  by_cases hc : c = 0
  · simp [hc]
  · rw [valuation_of_rational_map_is_zero z η w nu π hP c hc]

theorem valuation_nonneg_on_ideal_derivation_chain_rule_and_partial_derivatives (z : ℕ) (η : Fin 10 → slash_automatic_continuation_factor) (w : Fin 10) (hw : w.val + 1 = z)
    (nu : AddValuation slash_automatic_continuation_factor (WithTop ℤ)) (π : slash_automatic_continuation_factor) (hP : elliptic_torsion_conjecture.G.valuation_admissibility_height_bounds_and_derivations (κ := adjoin_intermediate_field_strict z η) (η w) nu π) :
    ∀ x ∈ adjoin_subalgebra_field_extension_existence_3 z η, 0 ≤ nu x := by
  intro x hx
  have hx' : x ∈ Algebra.adjoin ℚ (η '' fin_lt_set_10 z) := hx
  clear hx
  induction hx' using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨j, hj, rfl⟩ := hx
    have hj' : j.val < z := hj
    by_cases h_nilpotent_3 : j.val + 1 = z
    · have : j = w := Fin.ext (by omega)
      subst this; exact hP.2.1
    · have hk : η j ∈ adjoin_intermediate_field_strict z η :=
        IntermediateField.subset_adjoin ℚ _ ⟨j, show j.val + 1 < z by omega, rfl⟩
      exact elliptic_torsion_conjecture.G.valuation_nonnegativity_and_derivations.valuation_nonneg_on_residue_field (κ := adjoin_intermediate_field_strict z η) nu hP.1 ⟨η j, hk⟩
  | algebraMap r => exact valuation_nonneg_rational z η w nu π hP r
  | add x y _ _ hx hy => exact AddValuation.map_le_add nu hx hy
  | mul x y _ _ hx hy => rw [AddValuation.map_mul]; exact add_nonneg hx hy

theorem valuation_nonneg_aeval (z δ : ℕ) {F : Type} [Field F] [CharZero F] (ξ : Fin 10 → F)
    (m : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → slash_automatic_continuation_factor) (hG : global_witt_condition z δ ξ m η) (w : Fin 10)
    (hw : w.val + 1 = z) (nu : AddValuation slash_automatic_continuation_factor (WithTop ℤ)) (π : slash_automatic_continuation_factor)
    (hP : elliptic_torsion_conjecture.G.valuation_admissibility_height_bounds_and_derivations (κ := adjoin_intermediate_field_strict z η) (η w) nu π) (G : MvPolynomial (Fin 10) ℚ) :
    0 ≤ nu (aeval η G) := by
  have hη : ∀ i, 0 ≤ nu (η i) := fun i =>
    elliptic_torsion_conjecture.G.valuation_nonnegativity_and_derivations.valuation_nonneg_on_integral_elements nu (adjoin_subalgebra_field_extension_existence_3 z η) (valuation_nonneg_on_ideal_derivation_chain_rule_and_partial_derivatives z η w hw nu π hP) (hG.2.2.1 i)
  induction G using MvPolynomial.induction_on with
  | C a => rw [aeval_C]; exact valuation_nonneg_rational z η w nu π hP a
  | add p q hp hq => rw [map_add]; exact AddValuation.map_le_add nu hp hq
  | mul_X p n hp => rw [map_mul, aeval_X, AddValuation.map_mul]; exact add_nonneg hp (hη n)

theorem clear_denominator_polynomial_derivation_chain_rule_and_partial_derivatives (G : MvPolynomial (Fin 10) ℚ) :
    ∃ b : ℤ, b ≠ 0 ∧ ∃ gl_int : MvPolynomial (Fin 10) ℤ, split_matrix_action gl_int = C (b : ℚ) * G ∧
      gl_int.totalDegree ≤ G.totalDegree := by
  classical
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors ℤ) G.coeffs
  have corollary_Q : (b : ℤ) ≠ 0 := nonZeroDivisors.coe_ne_zero b
  have hmem : C ((b : ℤ) : ℚ) * G ∈ Set.range (map (algebraMap ℤ ℚ)) := by
    rw [mem_range_map_iff_coeffs_subset]
    intro c hc
    obtain ⟨n, hn, rfl⟩ := mem_coeffs_iff.mp hc
    rw [coeff_C_mul]
    have hn' : G.coeff n ∈ G.coeffs := by
      refine mem_coeffs_iff.mpr ⟨n, ?_, rfl⟩
      rw [mem_support_iff] at hn ⊢
      rw [coeff_C_mul] at hn
      exact right_ne_zero_of_mul hn
    obtain ⟨r, hr⟩ := hb _ hn'
    refine ⟨r, ?_⟩
    rw [hr, Algebra.smul_def]
    rfl
  obtain ⟨gl_int, h_gl_int_membership⟩ := hmem
  refine ⟨b, corollary_Q, gl_int, h_gl_int_membership, ?_⟩
  rw [← total_degree_preserved_under_int_to_rat]
  show (map (algebraMap ℤ ℚ) gl_int).totalDegree ≤ _
  rw [h_gl_int_membership]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]

end

end elliptic_torsion_conjecture.E.derivation_chain_rule_and_partial_derivatives

namespace elliptic_torsion_conjecture.E

open MvPolynomial

theorem valuation_bound_on_filtered_level_field_extension_existence_3_3 (h5 : valuation_bound_on_evaluation_field_extension_existence_3) : valuation_bound_on_filtered_level_field_extension_existence_3_2 := by
  intro F _ _ slash_automatic_continuation_factor _ _ z δ ξ lam mu m η w hw hδ hL hT hG hu nu π hP φ hφ phi_bound
  obtain ⟨G, h_log_height_bound_17, rfl⟩ := hφ
  have hδ1 : 1 ≤ δ := by omega
  have hu' : aeval η (derivation_chain_rule_and_partial_derivatives.le_pow_two z lam m) ≠ 0 := by rwa [← derivation_chain_rule_and_partial_derivatives.evaluation_of_combined_polynomial]
  have ha0 : aeval η G ≠ 0 := by intro h; apply phi_bound; rw [h, zero_div]
  obtain ⟨b, corollary_Q, gl_int, h_gl_int_membership, h_clear_denom⟩ := derivation_chain_rule_and_partial_derivatives.clear_denominator_polynomial_derivation_chain_rule_and_partial_derivatives G
  have h_aeval_eq_14 : aeval η gl_int = (b : slash_automatic_continuation_factor) * aeval η G := by
    rw [← derivation_chain_rule_and_partial_derivatives.aeval_map_int_to_rat_eq, h_gl_int_membership, map_mul, aeval_C]; simp
  have aeval_ne_zero : aeval η gl_int ≠ 0 := by
    rw [h_aeval_eq_14]; exact mul_ne_zero (Int.cast_ne_zero.mpr corollary_Q) ha0
  have hnb : nu (b : slash_automatic_continuation_factor) = 0 := by
    have := derivation_chain_rule_and_partial_derivatives.valuation_of_rational_map_is_zero z η w nu π hP (b : ℚ) (Int.cast_ne_zero.mpr corollary_Q)
    simpa using this
  have hA := h5 F slash_automatic_continuation_factor z δ (30 * δ * 20) ξ m η gl_int w hw hδ (by omega) hT hG (h_clear_denom.trans h_log_height_bound_17) aeval_ne_zero nu π hP
  rw [h_aeval_eq_14, AddValuation.map_mul, hnb, zero_add] at hA
  obtain ⟨a, ha⟩ := elliptic_torsion_conjecture.G.valuation_nonnegativity_and_derivations.val_equals_phi nu ha0
  have imaginary_part_inequality : 0 ≤ a := by
    have := derivation_chain_rule_and_partial_derivatives.valuation_nonneg_aeval z δ ξ m η hG w hw nu π hP G
    rw [ha] at this; exact_mod_cast this
  have main_implication_one_holds_number_theoretic_transfer : a ≤ ((δ ^ 24 * (30 * δ * 20) : ℕ) : ℤ) := by rw [ha] at hA; exact_mod_cast hA
  have hB := h5 F slash_automatic_continuation_factor z δ (10 * δ + 6) ξ m η (derivation_chain_rule_and_partial_derivatives.le_pow_two z lam m) w hw hδ (by omega) hT hG
    (derivation_chain_rule_and_partial_derivatives.combined_polynomial_degree_bound_derivation_chain_rule_and_partial_derivatives z δ lam mu m hL hT) hu' nu π hP
  rw [← derivation_chain_rule_and_partial_derivatives.evaluation_of_combined_polynomial] at hB
  obtain ⟨c, hc⟩ := elliptic_torsion_conjecture.G.valuation_nonnegativity_and_derivations.val_equals_phi nu hu
  have hc1 : 0 ≤ c := by
    have := derivation_chain_rule_and_partial_derivatives.valuation_nonneg_aeval z δ ξ m η hG w hw nu π hP (derivation_chain_rule_and_partial_derivatives.split_matrix_action (derivation_chain_rule_and_partial_derivatives.le_pow_two z lam m))
    rw [derivation_chain_rule_and_partial_derivatives.aeval_map_int_to_rat_eq, ← derivation_chain_rule_and_partial_derivatives.evaluation_of_combined_polynomial, hc] at this; exact_mod_cast this
  have norm_inv_two_complex_le_one : c ≤ ((δ ^ 24 * (10 * δ + 6) : ℕ) : ℤ) := by rw [hc] at hB; exact_mod_cast hB
  have h_nu_eval : nu (psi_alpha z lam m η ^ 20) = ((20 * c : ℤ) : WithTop ℤ) := by
    rw [AddValuation.map_pow, hc, ← WithTop.coe_nsmul, nsmul_eq_mul]; norm_num
  rw [elliptic_torsion_conjecture.G.valuation_nonnegativity_and_derivations.valuation_div_quotient nu ha h_nu_eval (pow_ne_zero _ hu)]
  have modular_difference_expression_derivative : 600 ≤ δ ^ 2 := by nlinarith
  have n1 : δ ^ 24 * (30 * δ * 20) ≤ δ ^ 27 := by
    have : 30 * δ * 20 ≤ δ ^ 3 := by
      rw [show δ ^ 3 = δ * δ ^ 2 by ring]; nlinarith
    calc δ ^ 24 * (30 * δ * 20) ≤ δ ^ 24 * δ ^ 3 := Nat.mul_le_mul_left _ this
      _ = δ ^ 27 := by ring
  have real_combined_power_bound : 20 * (δ ^ 24 * (10 * δ + 6)) ≤ δ ^ 27 := by
    have : 20 * (10 * δ + 6) ≤ δ ^ 3 := by
      rw [show δ ^ 3 = δ * δ ^ 2 by ring]; nlinarith
    calc 20 * (δ ^ 24 * (10 * δ + 6)) = δ ^ 24 * (20 * (10 * δ + 6)) := by ring
      _ ≤ δ ^ 24 * δ ^ 3 := Nat.mul_le_mul_left _ this
      _ = δ ^ 27 := by ring
  have h_self_of_nhds : (((δ ^ 24 * (30 * δ * 20) : ℕ) : ℤ)) ≤ ((degree_bound_exponent_field_extension_existence_3 δ : ℕ) : ℤ) := by
    unfold degree_bound_exponent_field_extension_existence_3; exact_mod_cast n1
  have degree_bound_lower : 20 * (((δ ^ 24 * (10 * δ + 6) : ℕ) : ℤ)) ≤ ((degree_bound_exponent_field_extension_existence_3 δ : ℕ) : ℤ) := by
    unfold degree_bound_exponent_field_extension_existence_3; exact_mod_cast real_combined_power_bound
  constructor
  · exact_mod_cast (show -((degree_bound_exponent_field_extension_existence_3 δ : ℕ) : ℤ) ≤ a - 20 * c by omega)
  · exact_mod_cast (show a - 20 * c ≤ ((degree_bound_exponent_field_extension_existence_3 δ : ℕ) : ℤ) by omega)

end elliptic_torsion_conjecture.E

namespace elliptic_torsion_conjecture.E.derivation_chain_rule_and_partial_derivatives

open MvPolynomial

noncomputable section

variable {slash_automatic_continuation_factor : Type} [Field slash_automatic_continuation_factor] [CharZero slash_automatic_continuation_factor]

def iterated_partial_deriv_derivation_chain_rule_and_partial_derivatives (L : List (Fin 10)) (p : MvPolynomial (Fin 10) ℤ) : MvPolynomial (Fin 10) ℤ :=
  L.foldr (fun k q => pderiv k q) p

theorem iterated_deriv_cons_derivation_chain_rule_and_partial_derivatives (k : Fin 10) (L : List (Fin 10)) (p : MvPolynomial (Fin 10) ℤ) :
    iterated_partial_deriv_derivation_chain_rule_and_partial_derivatives (k :: L) p = pderiv k (iterated_partial_deriv_derivation_chain_rule_and_partial_derivatives L p) := rfl

theorem iterated_deriv_sum (L : List (Fin 10)) {ι : Type} (s : Finset ι) (f : ι → MvPolynomial (Fin 10) ℤ) :
    iterated_partial_deriv_derivation_chain_rule_and_partial_derivatives L (∑ x ∈ s, f x) = ∑ x ∈ s, iterated_partial_deriv_derivation_chain_rule_and_partial_derivatives L (f x) := by
  induction L with
  | nil => rfl
  | cons k L ih => rw [iterated_deriv_cons_derivation_chain_rule_and_partial_derivatives, ih, map_sum]; rfl

theorem iterated_deriv_vars_subset_derivation_chain_rule_and_partial_derivatives (L : List (Fin 10)) (p : MvPolynomial (Fin 10) ℤ) : (iterated_partial_deriv_derivation_chain_rule_and_partial_derivatives L p).vars ⊆ p.vars := by
  induction L with
  | nil => exact subset_refl _
  | cons k L ih => exact (pderiv_vars_subset_iterated_derivative_bounds_3 k _).trans ih

def list_to_monomial_exponent (L : List (Fin 10)) : Fin 10 →₀ ℕ := L.foldr (fun k s => Finsupp.single k 1 + s) 0

theorem list_to_monomial_exponent_eq_count (L : List (Fin 10)) (k : Fin 10) : list_to_monomial_exponent L k = L.count k := by
  induction L with
  | nil => rfl
  | cons j L ih =>
    show (Finsupp.single j 1 + list_to_monomial_exponent L : Fin 10 →₀ ℕ) k = _
    rw [Finsupp.add_apply, ih, List.count_cons, Finsupp.single_apply]
    by_cases h : j = k <;> simp [h, add_comm]

def weight_data (L : List (Fin 10)) (β : Fin 10 →₀ ℕ) : ℤ :=
  ∏ k : Fin 10, (((β k).descFactorial (L.count k) : ℕ) : ℤ)

theorem falling_factorial_cons (k : Fin 10) (L : List (Fin 10)) (β : Fin 10 →₀ ℕ) :
    weight_data (k :: L) β = weight_data L β * (((β k - L.count k : ℕ) : ℤ)) := by
  classical
  have h : ∀ j, (((β j).descFactorial ((k :: L).count j) : ℕ) : ℤ) =
      (((β j).descFactorial (L.count j) : ℕ) : ℤ) *
        (if j = k then (((β k - L.count k : ℕ) : ℤ)) else 1) := by
    intro j
    rw [List.count_cons]
    by_cases hj : j = k
    · subst hj; simp [Nat.descFactorial_succ, mul_comm]
    · have : (k == j) = false := by simpa using Ne.symm hj
      simp [this, hj]
  unfold weight_data
  rw [Finset.prod_congr rfl (fun j _ => h j), Finset.prod_mul_distrib, Finset.prod_ite_eq',
    if_pos (Finset.mem_univ _)]

theorem iterated_deriv_monomial (L : List (Fin 10)) (β : Fin 10 →₀ ℕ) (c : ℤ) :
    iterated_partial_deriv_derivation_chain_rule_and_partial_derivatives L (monomial β c) = monomial (β - list_to_monomial_exponent L) (c * weight_data L β) := by
  induction L with
  | nil =>
    show monomial β c = monomial (β - 0) (c * ∏ k : Fin 10, (((β k).descFactorial 0 : ℕ) : ℤ))
    simp
  | cons k L ih =>
    rw [iterated_deriv_cons_derivation_chain_rule_and_partial_derivatives, ih, pderiv_monomial, falling_factorial_cons]
    have he : β - list_to_monomial_exponent L - Finsupp.single k 1 = β - list_to_monomial_exponent (k :: L) := by
      ext j
      show β j - list_to_monomial_exponent L j - (Finsupp.single k 1 : Fin 10 →₀ ℕ) j = β j - list_to_monomial_exponent (k :: L) j
      rw [list_to_monomial_exponent_eq_count, list_to_monomial_exponent_eq_count, List.count_cons, Finsupp.single_apply]
      by_cases h : k = j
      · subst h; simp; omega
      · have : (k == j) = false := by simpa using h
        simp [h, this]
    rw [he, Finsupp.tsub_apply, list_to_monomial_exponent_eq_count]
    congr 1
    ring

def iterated_derivation_apply_derivation_chain_rule_and_partial_derivatives (d : Fin 10 → Derivation ℚ slash_automatic_continuation_factor slash_automatic_continuation_factor) (L : List (Fin 10)) (x : slash_automatic_continuation_factor) : slash_automatic_continuation_factor :=
  L.foldr (fun k y => d k y) x

theorem iterated_derivation_zero_derivation_chain_rule_and_partial_derivatives (d : Fin 10 → Derivation ℚ slash_automatic_continuation_factor slash_automatic_continuation_factor) (L : List (Fin 10)) : iterated_derivation_apply_derivation_chain_rule_and_partial_derivatives d L 0 = 0 := by
  induction L with
  | nil => rfl
  | cons k L ih => show d k (iterated_derivation_apply_derivation_chain_rule_and_partial_derivatives d L 0) = 0; rw [ih, map_zero]

theorem derivation_aeval_list_sum_commute (z : ℕ) (η : Fin 10 → slash_automatic_continuation_factor) (d : Fin 10 → Derivation ℚ slash_automatic_continuation_factor slash_automatic_continuation_factor)
    (h_matrix_identity_2 : ∀ i : Fin 10, i.val < z → integer_symplectic_pairing z η (d i) i) (lv : slash_automatic_continuation_factor)
    (existence_of_differentiable_determinant_function : ∀ i : Fin 10, i.val < z → d i lv = 0) (L : List (Fin 10)) (hL : ∀ k ∈ L, k.val < z)
    {n : ℕ} (p : Fin n → MvPolynomial (Fin 10) ℤ) (hp : ∀ i, (p i).vars ⊆ fin_lt_prefix_10 z) :
    iterated_derivation_apply_derivation_chain_rule_and_partial_derivatives d L (∑ i, aeval η (p i) * lv ^ i.val) = ∑ i, aeval η (iterated_partial_deriv_derivation_chain_rule_and_partial_derivatives L (p i)) * lv ^ i.val := by
  induction L with
  | nil => rfl
  | cons k L ih =>
    have hk : k.val < z := hL k (by simp)
    show d k (iterated_derivation_apply_derivation_chain_rule_and_partial_derivatives d L _) = _
    rw [ih (fun j hj => hL j (by simp [hj])), map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Derivation.leibniz, Derivation.leibniz_pow, existence_of_differentiable_determinant_function k hk]
    simp only [smul_zero, mul_zero, zero_mul, zero_add, smul_eq_mul]
    rw [dual_expansion z η (d k) k hk (h_matrix_identity_2 k hk) _ ((iterated_deriv_vars_subset_derivation_chain_rule_and_partial_derivatives L _).trans (hp i)), iterated_deriv_cons_derivation_chain_rule_and_partial_derivatives, mul_comm]

end

end elliptic_torsion_conjecture.E.derivation_chain_rule_and_partial_derivatives

namespace elliptic_torsion_conjecture.E.derivation_chain_rule_and_partial_derivatives

theorem final_inequality (z δ : ℕ) (hz : z ≤ 10) (hδ : 1024 ≤ δ) :
    height_bound_definition δ + 1 + auxiliary_nat_expression_field_extension_existence_3 z δ 1 * (2 * (δ ^ 2 * height_bound_definition δ) + auxiliary_nat_expression_field_extension_existence_3 z δ 1) + height_bound_definition δ ≤ δ ^ 20000 := by
  have h1 : 1 ≤ δ := by omega
  have hp : ∀ a b : ℕ, a ≤ b → δ ^ a ≤ δ ^ b := fun a b h => Nat.pow_le_pow_right h1 h
  have h_main_step : ∀ a b : ℕ, b = a + 1 → δ ^ a + δ ^ a ≤ δ ^ b := fun a b hb => by
    rw [hb, pow_succ]
    have := Nat.mul_le_mul_left (δ ^ a) (show 2 ≤ δ by omega)
    omega
  have hK : height_bound_definition δ ≤ δ ^ 14 := by
    unfold height_bound_definition sq_2
    have : 11 ^ 10 ≤ δ ^ 4 := le_trans (by norm_num) (Nat.pow_le_pow_left hδ 4)
    calc 11 ^ 10 * δ ^ 10 ≤ δ ^ 4 * δ ^ 10 := Nat.mul_le_mul_right _ this
      _ = δ ^ 14 := by ring
  have one_minus_s_sq : δ ^ 14 + 1 ≤ δ ^ 15 := by
    have := h_main_step 14 15 rfl
    have : 1 ≤ δ ^ 14 := Nat.one_le_pow _ _ (by omega)
    omega
  have hK1 : height_bound_definition δ + 1 ≤ δ ^ 15 := by omega
  have eval_sum_result : 10 ≤ δ ^ 15 := le_trans (by omega : 10 ≤ δ) (by simpa using hp 1 15 (by norm_num))
  have hN : auxiliary_nat_expression_field_extension_existence_3 z δ 1 ≤ δ ^ 166 := by
    unfold auxiliary_nat_expression_field_extension_existence_3
    have a1 : (height_bound_definition δ * 1 + 1) ^ z ≤ δ ^ 150 :=
      calc (height_bound_definition δ * 1 + 1) ^ z ≤ (δ ^ 15) ^ z := Nat.pow_le_pow_left (by omega) z
        _ ≤ (δ ^ 15) ^ 10 := Nat.pow_le_pow_right (Nat.one_le_pow _ _ (by omega)) hz
        _ = δ ^ 150 := by ring
    have a2 : (height_bound_definition δ * 1 + 1) ^ z * (height_bound_definition δ + 1) ≤ δ ^ 165 :=
      calc _ ≤ δ ^ 150 * δ ^ 15 := Nat.mul_le_mul a1 hK1
        _ = δ ^ 165 := by ring
    have a3 : 10 * (δ ^ 14 * 1 + 1) ^ 10 ≤ δ ^ 165 :=
      calc 10 * (δ ^ 14 * 1 + 1) ^ 10 ≤ δ ^ 15 * (δ ^ 15) ^ 10 :=
            Nat.mul_le_mul eval_sum_result (Nat.pow_le_pow_left (by omega) 10)
        _ = δ ^ 165 := by ring
    have := h_main_step 165 166 rfl
    omega
  have hM : 2 * (δ ^ 2 * height_bound_definition δ) + auxiliary_nat_expression_field_extension_existence_3 z δ 1 ≤ δ ^ 167 := by
    have box_power : δ ^ 2 * height_bound_definition δ ≤ δ ^ 16 :=
      calc δ ^ 2 * height_bound_definition δ ≤ δ ^ 2 * δ ^ 14 := Nat.mul_le_mul_left _ hK
        _ = δ ^ 16 := by ring
    have box_scalar_multiple := h_main_step 16 17 rfl
    have card_le_two_pow_threshold := hp 17 166 (by norm_num)
    have complex_expression_le_bound := h_main_step 166 167 rfl
    omega
  have hE : auxiliary_nat_expression_field_extension_existence_3 z δ 1 * (2 * (δ ^ 2 * height_bound_definition δ) + auxiliary_nat_expression_field_extension_existence_3 z δ 1) ≤ δ ^ 333 :=
    calc _ ≤ δ ^ 166 * δ ^ 167 := Nat.mul_le_mul hN hM
      _ = δ ^ 333 := by ring
  have c1 := hp 15 333 (by norm_num)
  have c2 := hp 14 333 (by norm_num)
  have matrix_divisibility_implies_subspace_preservation := h_main_step 333 334 rfl
  have four_element_fin_vector := h_main_step 334 335 rfl
  have shifted_cl_index := hp 335 20000 (by norm_num)
  omega

end elliptic_torsion_conjecture.E.derivation_chain_rule_and_partial_derivatives

namespace elliptic_torsion_conjecture.E.derivation_chain_rule_and_partial_derivatives

open MvPolynomial

theorem existence_bounded_nonzero_polynomial_root (h5 : polynomial_decomposition_existence_field_extension_existence_3) (F : Type) [Field F] [CharZero F] (y q : Fin 5 → F) (z δ : ℕ)
    (ξ : Fin 10 → F) (lam mu m : Fin 10 → MvPolynomial (Fin 10) ℤ) (slash_automatic_continuation_factor : Type) [Field slash_automatic_continuation_factor]
    [CharZero slash_automatic_continuation_factor] (η : Fin 10 → slash_automatic_continuation_factor) (d : Fin 10 → Derivation ℚ slash_automatic_continuation_factor slash_automatic_continuation_factor)
    (hδ : 1024 ≤ δ) (hS : full_solution_conditions (append_five y q) z δ ξ lam mu m) (hG : global_witt_condition z δ ξ m η)
    (h_matrix_identity_2 : ∀ i : Fin 10, i.val < z → integer_symplectic_pairing z η (d i) i)
    (existence_of_differentiable_determinant_function : ∀ i : Fin 10, i.val < z → d i (evaluate_lam_first_half lam η 0) = 0) :
    ∃ transcendence_degree_inequalities : Polynomial ℤ, transcendence_degree_inequalities ≠ 0 ∧ Polynomial.aeval (y 0) transcendence_degree_inequalities = 0 ∧ transcendence_degree_inequalities.natDegree ≤ height_bound_definition δ ∧
      ∀ n, (transcendence_degree_inequalities.coeff n).natAbs ≤ coefficient_bound_power z δ 1 (δ ^ 2) := by
  classical
  obtain ⟨hz, hL, hx, hT, -⟩ := hS
  have hδ2 : 1 ≤ δ ^ 2 := Nat.one_le_pow _ _ (by omega)
  obtain ⟨b, ⟨i0, kernel_preservation_bounded_height_polynomials_and_eigenform_exi⟩, hb, A, -, hrel⟩ := h5 z δ 1 (δ ^ 2) m 1 (lam 0) hz hδ le_rfl hδ2 hT
    (by rw [totalDegree_one]; exact Nat.zero_le _) (hL.1 0).1.totalDegree_le
    (elliptic_torsion_conjecture.G.elliptic_curve_lattice_period.nat_abs_sum_one_le.trans Nat.one_le_two_pow) (hL.1 0).2
  set lv := aeval η (lam 0) with hlv
  have additive_surjective_kernel_lattice : ∀ i : Fin 10, i.val < z → d i lv = 0 := fun i hi => existence_of_differentiable_determinant_function i hi
  have hsum : ∑ i : Fin (height_bound_definition δ + 1), aeval η (b i) * lv ^ i.val = 0 := by
    have h := congrArg (aeval η) hrel
    simp only [map_sum, map_mul, map_pow, map_one, one_pow, mul_one] at h
    rw [h]
    refine Finset.sum_eq_zero fun j hj => ?_
    have eval2_eq_upper_half : z ≤ j.val := (Finset.mem_filter.mp hj).2
    rw [hG.2.2.2.1 j eval2_eq_upper_half, mul_zero]
  set U := Finset.univ.biUnion (fun i => (b i).support) with hU
  have kernel_nonzero : (b i0).support.Nonempty := Finset.nonempty_iff_ne_empty.mpr (by rwa [Ne, support_eq_empty])
  obtain ⟨h_beta_4, beta_ne_zero⟩ := kernel_nonzero
  obtain ⟨α, h_max_degree_exists, h_max_degree⟩ := Finset.exists_max_image U (fun β => Finsupp.degree β)
    ⟨h_beta_4, Finset.mem_biUnion.mpr ⟨i0, Finset.mem_univ _, beta_ne_zero⟩⟩
  obtain ⟨choice_I2_lower_bound, -, h_mem_bunion⟩ := Finset.mem_biUnion.mp h_max_degree_exists
  have hmax : ∀ i, ∀ β ∈ (b i).support, α ≤ β → β = α := by
    intro i β hβ hle
    have h1 := h_max_degree β (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hβ⟩)
    have h2 : Finsupp.degree β = Finsupp.degree α + Finsupp.degree (β - α) := by
      rw [← map_add, add_tsub_cancel_of_le hle]
    have h3 : β - α = 0 := (Finsupp.degree_eq_zero_iff _).mp (by omega)
    exact le_antisymm (tsub_eq_zero_iff_le.mp h3) hle
  have alpha_vanishes : ∀ k, α k ≠ 0 → k.val < z := by
    intro k hk
    have hkv : k ∈ (b choice_I2_lower_bound).vars := by
      rw [mem_vars_iff_mem_support]; exact ⟨α, h_mem_bunion, Finsupp.mem_support_iff.mpr hk⟩
    have := (hb choice_I2_lower_bound).1 hkv
    simpa [fin_lt_prefix_10] using this
  set L := (Finsupp.toMultiset α).toList with hessian_def
  have h_factorization_13 : ∀ k, L.count k = α k := by
    intro k; rw [← Multiset.coe_count, Multiset.coe_toList, Finsupp.count_toMultiset]
  have ps_eq_z : ∀ k ∈ L, k.val < z := by
    intro k hk; apply alpha_vanishes; rw [← h_factorization_13]; exact (List.count_pos_iff.mpr hk).ne'
  have base_result_concludes_main_package := derivation_aeval_list_sum_commute z η d h_matrix_identity_2 lv additive_surjective_kernel_lattice L ps_eq_z b (fun i => (hb i).1)
  rw [hsum, iterated_derivation_zero_derivation_chain_rule_and_partial_derivatives] at base_result_concludes_main_package
  have hpd : ∀ i, iterated_partial_deriv_derivation_chain_rule_and_partial_derivatives L (b i) = C ((b i).coeff α * weight_data L α) := by
    intro i
    conv_lhs => rw [as_sum (b i)]
    rw [iterated_deriv_sum, Finset.sum_eq_single α]
    · rw [iterated_deriv_monomial, show α - list_to_monomial_exponent L = 0 by ext k; simp [list_to_monomial_exponent_eq_count, h_factorization_13]]
      rfl
    · intro β hβ kernel_nonzero
      have hW : weight_data L β = 0 := by
        by_contra hcon
        apply kernel_nonzero (hmax i β hβ ?_)
        intro k
        by_contra hk
        push_neg at hk
        apply hcon
        unfold weight_data
        refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
        rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by rw [h_factorization_13]; exact hk)]; rfl
      rw [iterated_deriv_monomial, hW, mul_zero, monomial_zero]
    · intro hα
      rw [iterated_deriv_monomial, notMem_support_iff.mp hα, zero_mul, monomial_zero]
  have h_w_nonneg : weight_data L α ≠ 0 := by
    unfold weight_data
    rw [Finset.prod_ne_zero_iff]
    intro k _
    rw [h_factorization_13 k, Nat.descFactorial_self]
    exact_mod_cast Nat.factorial_ne_zero _
  have height_sum_bound_5 : ∑ i : Fin (height_bound_definition δ + 1), (((b i).coeff α : ℤ) : slash_automatic_continuation_factor) * lv ^ i.val = 0 := by
    simp only [hpd, aeval_C, algebraMap_int_eq, eq_intCast, Int.cast_mul, map_mul, map_intCast] at base_result_concludes_main_package
    have h' : ∑ i : Fin (height_bound_definition δ + 1), (((b i).coeff α : ℤ) : slash_automatic_continuation_factor) * ((weight_data L α : ℤ) : slash_automatic_continuation_factor) * lv ^ i.val =
        ((weight_data L α : ℤ) : slash_automatic_continuation_factor) * ∑ i : Fin (height_bound_definition δ + 1), (((b i).coeff α : ℤ) : slash_automatic_continuation_factor) * lv ^ i.val := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [← base_result_concludes_main_package] at h'
    exact ((mul_eq_zero.mp h'.symm).resolve_left (Int.cast_ne_zero.mpr h_w_nonneg))
  have h_g_bound : aeval η (∑ i : Fin (height_bound_definition δ + 1), C (((b i).coeff α : ℤ) : ℚ) * split_matrix_action (lam 0) ^ i.val) = 0 := by
    simp only [map_sum, map_mul, map_pow, aeval_C, aeval_map_int_to_rat_eq, eq_ratCast, Rat.cast_intCast]
    exact height_sum_bound_5
  have h_growth_apply := hG.2.2.2.2.2.2 _ h_g_bound
  have hy0 : aeval ξ (lam 0) = y 0 := by
    rw [hx 0]; exact Fin.append_left y q (0 : Fin 5)
  simp only [map_sum, map_mul, map_pow, aeval_C, aeval_map_int_to_rat_eq, hy0, eq_ratCast, Rat.cast_intCast] at h_growth_apply
  refine ⟨∑ i : Fin (height_bound_definition δ + 1), Polynomial.C ((b i).coeff α) * Polynomial.X ^ i.val, ?_, ?_, ?_, ?_⟩
  · intro h0
    have h := congrArg (fun P : Polynomial ℤ => P.coeff choice_I2_lower_bound.val) h0
    simp only [Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at h
    rw [Finset.sum_eq_single choice_I2_lower_bound (fun j _ hj => if_neg (fun h' => hj (Fin.ext h'.symm)))
      (fun h' => absurd (Finset.mem_univ _) h'), if_pos rfl] at h
    exact (mem_support_iff.mp h_mem_bunion) h
  · simp only [map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, eq_intCast,
      map_intCast]
    exact h_growth_apply
  · exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ =>
      (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp i.2)
  · intro n
    simp only [Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow]
    by_cases hn : n < height_bound_definition δ + 1
    · rw [Finset.sum_eq_single ⟨n, hn⟩ (fun j _ hj => if_neg (fun h' => hj (Fin.ext h'.symm)))
        (fun h' => absurd (Finset.mem_univ _) h'), if_pos rfl]
      have := (hb ⟨n, hn⟩).2.2 α
      rw [Int.abs_eq_natAbs] at this
      exact_mod_cast this
    · rw [Finset.sum_eq_zero (fun j _ => if_neg (fun h' => hn (by rw [h']; exact j.2)))]
      simp

end elliptic_torsion_conjecture.E.derivation_chain_rule_and_partial_derivatives

namespace elliptic_torsion_conjecture.E

theorem main_theorem_wrapper_field_extension_existence_3 (h5 : polynomial_decomposition_existence_field_extension_existence_3) : height_bound_main_field_extension_existence_3 := by
  intro F _ _ y q z δ ξ lam mu m slash_automatic_continuation_factor _ _ η d hδ hS hG h_matrix_identity_2 existence_of_differentiable_determinant_function
  have hz : z ≤ 10 := hS.1
  obtain ⟨transcendence_degree_inequalities, transcendence_degree_bound, hPz, total_coeff_degree, hcb⟩ :=
    derivation_chain_rule_and_partial_derivatives.existence_bounded_nonzero_polynomial_root h5 F y q z δ ξ lam mu m slash_automatic_continuation_factor η d hδ hS hG h_matrix_identity_2 existence_of_differentiable_determinant_function
  have hh := elliptic_torsion_conjecture.G.algebraic_element_height_bound_height_bounds_and_derivations_2 F transcendence_degree_inequalities (y 0) transcendence_degree_bound hPz
  set K := height_bound_definition δ with hK
  set E := auxiliary_nat_expression_field_extension_existence_3 z δ 1 * (2 * (δ ^ 2 * K) + auxiliary_nat_expression_field_extension_existence_3 z δ 1) with hE
  have coeff_bound_power_eq : coefficient_bound_power z δ 1 (δ ^ 2) = 2 ^ E := by unfold coefficient_bound_power; rfl
  have hnorm : elliptic_torsion_conjecture.G.mv_poly_eval_sup transcendence_degree_inequalities ≤ 2 ^ (K + 1 + E) := by
    unfold elliptic_torsion_conjecture.G.mv_poly_eval_sup
    calc ∑ i ∈ transcendence_degree_inequalities.support, (transcendence_degree_inequalities.coeff i).natAbs ≤ ∑ i ∈ transcendence_degree_inequalities.support, coefficient_bound_power z δ 1 (δ ^ 2) :=
          Finset.sum_le_sum fun n _ => hcb n
      _ = transcendence_degree_inequalities.support.card * coefficient_bound_power z δ 1 (δ ^ 2) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (K + 1) * coefficient_bound_power z δ 1 (δ ^ 2) := Nat.mul_le_mul_right _
          ((Finset.card_le_card (Polynomial.supp_subset_range_natDegree_succ.trans
            (Finset.range_mono (by omega)))).trans (Finset.card_range _).le)
      _ ≤ 2 ^ (K + 1) * 2 ^ E := by rw [coeff_bound_power_eq]; exact Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
      _ = 2 ^ (K + 1 + E) := by rw [← pow_add]
  have log_bound_3 : Real.log (elliptic_torsion_conjecture.G.mv_poly_eval_sup transcendence_degree_inequalities) ≤ ((K + 1 + E : ℕ) : ℝ) := by
    have h1 : (1 : ℝ) ≤ elliptic_torsion_conjecture.G.mv_poly_eval_sup transcendence_degree_inequalities := elliptic_torsion_conjecture.G.height_and_place_bounds.univariate_coeff_norm_ge_one transcendence_degree_inequalities transcendence_degree_bound
    have h2 : (elliptic_torsion_conjecture.G.mv_poly_eval_sup transcendence_degree_inequalities : ℝ) ≤ (2 : ℝ) ^ (K + 1 + E) := by exact_mod_cast hnorm
    have h3 := Real.log_two_lt_d9
    have h4 : (0 : ℝ) ≤ ((K + 1 + E : ℕ) : ℝ) := Nat.cast_nonneg _
    calc Real.log _ ≤ Real.log ((2 : ℝ) ^ (K + 1 + E)) := Real.log_le_log (by linarith) h2
      _ = ((K + 1 + E : ℕ) : ℝ) * Real.log 2 := by rw [Real.log_pow]
      _ ≤ ((K + 1 + E : ℕ) : ℝ) := by nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  have h_log_nonneg_15 : Real.log (transcendence_degree_inequalities.natDegree : ℝ) ≤ (K : ℝ) :=
    (Real.log_le_self (Nat.cast_nonneg _)).trans (by exact_mod_cast total_coeff_degree)
  have hfin : K + 1 + E + K ≤ V_sum δ := by
    unfold V_sum; exact derivation_chain_rule_and_partial_derivatives.final_inequality z δ hz hδ
  calc weighted_sum_sieve_parameters_and_approximation (y 0) ≤ _ := hh
    _ ≤ ((K + 1 + E : ℕ) : ℝ) + (K : ℝ) := add_le_add log_bound_3 h_log_nonneg_15
    _ ≤ (V_sum δ : ℝ) := by exact_mod_cast hfin

end elliptic_torsion_conjecture.E
