import Mathlib
import Proofs.derivation_extension_norms
import Proofs.formally_etale_derivations
import Proofs.cross_product_omega_span

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ideal_geometry_conjectures.S.derivation_kernel_intermediate_fields

open Polynomial

noncomputable def value_function_pullback_along_sigma {A : Type} [CommRing A] (D : A → A) (p : A[X]) : A[X] :=
  p.sum fun n a => C (D a) * X ^ n

theorem coeff_of_apply_endomorphism {A : Type} [CommRing A] (D : A → A) (hD : D 0 = 0) (p : A[X]) (m : ℕ) :
    (value_function_pullback_along_sigma D p).coeff m = D (p.coeff m) := by
  classical
  simp only [value_function_pullback_along_sigma, Polynomial.sum_def, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · simp only [Polynomial.mem_support_iff, not_not] at h
    rw [h, hD]

theorem derivation_aeval_chain_rule_derivation_kernel_intermediate_fields {R A B : Type} [CommRing R] [CommRing A] [CommRing B] [Algebra A B] [Algebra R B]
    (D' : Derivation R B B) (D : A → A)
    (group_morphism_eq_of_hom_eq : ∀ a, D' (algebraMap A B a) = algebraMap A B (D a)) (p : A[X]) (z : B) :
    D' (aeval z p) = aeval z (value_function_pullback_along_sigma D p) + aeval z (derivative p) * D' z := by
  have h1 : aeval z p = ∑ n ∈ p.support, algebraMap A B (p.coeff n) * z ^ n := by
    rw [aeval_def, eval₂_eq_sum, Polynomial.sum_def]
  have h2 : aeval z (value_function_pullback_along_sigma D p) = ∑ n ∈ p.support, algebraMap A B (D (p.coeff n)) * z ^ n := by
    simp only [value_function_pullback_along_sigma, Polynomial.sum_def, map_sum, map_mul, aeval_C, map_pow, aeval_X]
  have h3 : aeval z (derivative p) =
      ∑ n ∈ p.support, algebraMap A B (p.coeff n) * (n : B) * z ^ (n - 1) := by
    rw [derivative_apply, Polynomial.sum_def, map_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [map_mul, aeval_C, map_pow, aeval_X, map_natCast]
  rw [h1, h2, h3, map_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Derivation.leibniz, Derivation.leibniz_pow, group_morphism_eq_of_hom_eq]
  simp only [smul_eq_mul, nsmul_eq_mul]
  ring

def kernel_of_derivation_derivation_kernel_intermediate_fields {K F : Type} [Field K] [Field F] [Algebra K F] (δ : Derivation K F F) :
    IntermediateField K F where
  carrier := {f | δ f = 0}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at *
    rw [Derivation.leibniz, ha, hb, smul_zero, smul_zero, add_zero]
  one_mem' := by simp
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at *
    rw [map_add, ha, hb, add_zero]
  zero_mem' := by simp
  algebraMap_mem' c := by simp
  inv_mem' a ha := by
    simp only [Set.mem_ofPred_eq] at *
    rw [Derivation.leibniz_inv, ha, smul_zero]

def derivation_stabilizer {C F : Type} [Field C] [Field F] [Algebra C F] (δ : Derivation C F F)
    (E : IntermediateField C F) : IntermediateField C F where
  carrier := {f | f ∈ E ∧ δ f ∈ E}
  mul_mem' {a b} ha hb := by
    obtain ⟨imaginary_part_inequality, main_implication_one_holds_number_theoretic_transfer⟩ := ha
    obtain ⟨hb1, hb2⟩ := hb
    refine ⟨mul_mem imaginary_part_inequality hb1, ?_⟩
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem imaginary_part_inequality hb2) (mul_mem hb1 main_implication_one_holds_number_theoretic_transfer)
  one_mem' := ⟨one_mem E, by rw [Derivation.map_one_eq_zero]; exact zero_mem E⟩
  add_mem' {a b} ha hb := by
    obtain ⟨imaginary_part_inequality, main_implication_one_holds_number_theoretic_transfer⟩ := ha
    obtain ⟨hb1, hb2⟩ := hb
    exact ⟨add_mem imaginary_part_inequality hb1, by rw [map_add]; exact add_mem main_implication_one_holds_number_theoretic_transfer hb2⟩
  zero_mem' := ⟨zero_mem E, by rw [map_zero]; exact zero_mem E⟩
  algebraMap_mem' c := ⟨E.algebraMap_mem c, by rw [Derivation.map_algebraMap]; exact zero_mem E⟩
  inv_mem' a ha := by
    obtain ⟨imaginary_part_inequality, main_implication_one_holds_number_theoretic_transfer⟩ := ha
    refine ⟨inv_mem imaginary_part_inequality, ?_⟩
    rw [Derivation.leibniz_inv, smul_eq_mul]
    exact mul_mem (neg_mem (pow_mem (inv_mem imaginary_part_inequality) 2)) main_implication_one_holds_number_theoretic_transfer

def analytic_subset {C F : Type} [Field C] [Field F] [Algebra C F] (δ : Derivation C F F)
    (E : IntermediateField C F) (hE : ∀ f ∈ E, δ f ∈ E) : Derivation C E E where
  toFun f := ⟨δ f, hE f f.2⟩
  map_add' x y := Subtype.ext (by simp)
  map_smul' c x := Subtype.ext (by simp)
  map_one_eq_zero' := Subtype.ext (by simp)
  leibniz' a b := Subtype.ext (by simp [Derivation.leibniz])

def derivation_map_equiv {R A B : Type} [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    (e : A ≃ₐ[R] B) (D : Derivation R A A) : Derivation R B B where
  toFun b := e (D (e.symm b))
  map_add' x y := by simp
  map_smul' r x := by simp
  map_one_eq_zero' := by simp
  leibniz' a b := by simp [Derivation.leibniz, smul_eq_mul]

theorem power_product_in {K F : Type} [Field K] [Field F] [CharZero K] [Algebra K F]
    (E : IntermediateField K F) (δ : Derivation K F F) (hE : ∀ e ∈ E, δ e = 0) (a : F)
    (ha : IsAlgebraic E a) : δ a = 0 := by
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap K E).injective
  have hint : IsIntegral E a := ha.isIntegral
  have hsep : (minpoly E a).Separable := (minpoly.irreducible hint).separable
  have h := derivation_aeval_chain_rule_derivation_kernel_intermediate_fields δ (fun _ : E => (0 : E)) (fun e => by rw [map_zero]; exact hE e e.2)
    (minpoly E a) a
  have h0 : value_function_pullback_along_sigma (fun _ : E => (0 : E)) (minpoly E a) = 0 := by
    simp [value_function_pullback_along_sigma, Polynomial.sum_def]
  simp only [h0, minpoly.aeval, map_zero, zero_add] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (hsep.aeval_derivative_ne_zero (minpoly.aeval E a))

theorem algebraic_adjoin_set_to_field {K F : Type} [Field K] [Field F] [Algebra K F] (B : Set F) (a : F)
    (h : IsAlgebraic (Algebra.adjoin K B) a) : IsAlgebraic (IntermediateField.adjoin K B) a :=
  h.tower_top_of_subalgebra_le (IntermediateField.algebra_adjoin_le_adjoin K B)

end ideal_geometry_conjectures.S.derivation_kernel_intermediate_fields

namespace ideal_geometry_conjectures.S

open Polynomial ideal_geometry_conjectures.S.derivation_kernel_intermediate_fields

theorem derivation_vanishes_on_algebraic_elements_derivation_bracket_main_results : ideal_geometry_conjectures.S.derivation_vanishes_on_algebraic_derivation_bracket_main_results := by
  intro K F _ _ _ _ δ y hy
  have hint : IsIntegral K y := hy.isIntegral
  have hsep : (minpoly K y).Separable := (minpoly.irreducible hint).separable
  have h := δ.map_aeval (minpoly K y) y
  rw [minpoly.aeval, map_zero, smul_eq_mul] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (hsep.aeval_derivative_ne_zero (minpoly.aeval K y))

theorem derivation_restricts_to_adjoin_derivation_bracket_main_results_2 : ideal_geometry_conjectures.S.derivation_restricts_to_adjoin_derivation_bracket_main_results_3 := by
  intro C F _ _ _ δ S hS
  have hle : IntermediateField.adjoin C S ≤ derivation_stabilizer δ (IntermediateField.adjoin C S) :=
    IntermediateField.adjoin_le_iff.mpr fun y hy =>
      ⟨IntermediateField.subset_adjoin C S hy, hS y hy⟩
  have hE : ∀ f ∈ IntermediateField.adjoin C S, δ f ∈ IntermediateField.adjoin C S :=
    fun f hf => (hle hf).2
  exact ⟨analytic_subset δ _ hE, fun f => rfl⟩

theorem derivation_algebraic_element_in_adjoin : ideal_geometry_conjectures.S.derivation_algebraic_in_adjoin := by
  intro C F _ _ _ _ δ L hL y hy
  have : CharZero L := ⟨fun m n h => by simpa using congrArg (algebraMap L F) h⟩
  have hint : IsIntegral L y := hy.isIntegral
  have hsep : (minpoly L y).Separable := (minpoly.irreducible hint).separable
  have h := derivation_aeval_chain_rule_derivation_kernel_intermediate_fields δ (analytic_subset δ L hL) (fun a => rfl) (minpoly L y) y
  rw [minpoly.aeval, map_zero] at h
  have kernel_nonzero := hsep.aeval_derivative_ne_zero (minpoly.aeval L y)
  have hmem : ∀ q : L[X], aeval y q ∈ IntermediateField.adjoin L {y} := fun q =>
    IntermediateField.algebra_adjoin_le_adjoin L {y} (Polynomial.aeval_mem_adjoin_singleton L y)
  have key : δ y = -(aeval y (value_function_pullback_along_sigma (analytic_subset δ L hL) (minpoly L y))) /
      aeval y (derivative (minpoly L y)) := by
    rw [eq_div_iff kernel_nonzero]
    linear_combination (-1 : F) * h
  rw [key]
  exact div_mem (neg_mem (hmem _)) (hmem _)

theorem derivation_extension_over_alg_closed (hG : elliptic_torsion_conjecture.G.unique_extension_of_derivation_finite_dim) : ideal_geometry_conjectures.S.derivation_extension_alg_closed := by
  intro C F F' _ _ _ _ _ _ _ _ _ _ D hD
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap C F).injective
  obtain ⟨D', hD', -⟩ := hG C F F' D
  refine ⟨D', hD', fun f' hf' => ?_⟩
  have hint : IsIntegral F f' := Algebra.IsIntegral.isIntegral f'
  have h := derivation_aeval_chain_rule_derivation_kernel_intermediate_fields D' D hD' (minpoly F f') f'
  rw [hf', mul_zero, add_zero, minpoly.aeval, map_zero] at h
  have h_dvd_discr : value_function_pullback_along_sigma D (minpoly F f') = 0 := by
    by_contra kernel_nonzero
    have h1 := minpoly.degree_le_of_ne_zero F f' kernel_nonzero h.symm
    have h2 : (value_function_pullback_along_sigma D (minpoly F f')).degree < (minpoly F f').degree := by
      rw [Polynomial.degree_eq_natDegree (minpoly.ne_zero hint),
        Polynomial.degree_lt_iff_coeff_zero]
      intro m hm
      rw [coeff_of_apply_endomorphism D (map_zero D)]
      rcases hm.lt_or_eq with hlt | heq
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, map_zero]
      · rw [← heq, (minpoly.monic hint).coeff_natDegree, Derivation.map_one_eq_zero]
    exact absurd h1 (not_le.mpr h2)
  have hc : ∀ n, (minpoly F f').coeff n ∈ Set.range (algebraMap C F) := fun n => by
    have := congrArg (fun q => q.coeff n) h_dvd_discr
    simp only [coeff_of_apply_endomorphism D (map_zero D), Polynomial.coeff_zero] at this
    obtain ⟨c, hc⟩ := hD _ this
    exact ⟨c, hc⟩
  obtain ⟨q, hq⟩ := (Polynomial.mem_lifts (f := algebraMap C F) (minpoly F f')).mp
    ((Polynomial.lifts_iff_coeff_lifts (f := algebraMap C F) (minpoly F f')).mpr hc)
  have zero_character_bounded_denominator : q ≠ 0 := by
    rintro rfl
    rw [Polynomial.map_zero] at hq
    exact minpoly.ne_zero hint hq.symm
  have hqa : aeval f' q = 0 := by
    rw [← Polynomial.aeval_map_algebraMap F, hq, minpoly.aeval]
  have h_structure_instance : IsIntegral C f' := IsAlgebraic.isIntegral (show IsAlgebraic C f' from ⟨q, zero_character_bounded_denominator, hqa⟩)
  have total_coeff_degree := IsAlgClosed.degree_eq_one_of_irreducible C (minpoly.irreducible h_structure_instance)
  obtain ⟨c, hc⟩ := RingHom.mem_range.mp ((minpoly.degree_eq_one_iff).mp total_coeff_degree)
  exact ⟨c, hc⟩

theorem derivation_extension_alg_closed_unconditional : ideal_geometry_conjectures.S.derivation_extension_alg_closed := derivation_extension_over_alg_closed elliptic_torsion_conjecture.G.derivation_uniqueness_finite_dim_result

theorem derivation_space_finite_dimensional : ideal_geometry_conjectures.S.derivation_space_finite_dim_bound := by
  classical
  intro K F _ _ _ _ hfg
  obtain ⟨S, hS⟩ := hfg
  obtain ⟨B, hB⟩ := (AlgebraicIndependent.matroid K F).exists_isBasis (↑S : Set F) (by simp)
  obtain ⟨h_basis_2, hBS, h_is_basis⟩ := AlgebraicIndependent.matroid_isBasis_iff.mp hB
  have h_b_finite : B.Finite := S.finite_toSet.subset hBS
  have : Fintype B := h_b_finite.fintype
  let φ : Derivation K F F →ₗ[F] (B → F) :=
    { toFun := fun δ b => δ b
      map_add' := fun δ₁ δ₂ => by ext b; simp
      map_smul' := fun c δ => by ext b; simp }
  have hinj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro δ hδ
    have hB0 : ∀ b ∈ B, δ b = 0 := fun b hb => by
      simpa [φ] using congrFun hδ ⟨b, hb⟩
    have hle : IntermediateField.adjoin K B ≤ kernel_of_derivation_derivation_kernel_intermediate_fields δ := IntermediateField.adjoin_le_iff.mpr hB0
    have hS0 : ∀ a ∈ (↑S : Set F), δ a = 0 := fun a ha =>
      power_product_in (IntermediateField.adjoin K B) δ (fun e he => hle he) a (algebraic_adjoin_set_to_field B a (h_is_basis a ha))
    have htop : (⊤ : IntermediateField K F) ≤ kernel_of_derivation_derivation_kernel_intermediate_fields δ := by
      rw [← hS]
      exact IntermediateField.adjoin_le_iff.mpr hS0
    ext f
    rw [Derivation.zero_apply]
    exact htop IntermediateField.mem_top
  have : Module.Finite F (Derivation K F F) := Module.Finite.of_injective φ hinj
  refine ⟨inferInstance, ?_⟩
  have h1 : Module.finrank F (Derivation K F F) ≤ Fintype.card B := by
    have := LinearMap.finrank_le_finrank_of_injective hinj
    rwa [Module.finrank_fintype_fun_eq_card] at this
  have h2 : (Fintype.card B : ℕ∞) = rank_in_subset K B := by
    unfold ideal_geometry_conjectures.rank_in_subset
    rw [(AlgebraicIndependent.matroid_indep_iff.mpr h_basis_2).eRk_eq_encard,
      Set.encard_eq_coe_toFinset_card, Set.toFinset_card]
  have h3 : rank_in_subset K B ≤ rank_in_subset K (Set.univ : Set F) :=
    (AlgebraicIndependent.matroid K F).eRk_mono (Set.subset_univ B)
  calc (Module.finrank F (Derivation K F F) : ℕ∞) ≤ Fintype.card B := by exact_mod_cast h1
    _ = rank_in_subset K B := h2
    _ ≤ rank_in_subset K (Set.univ : Set F) := h3

theorem derivation_nonzero_on_transcendental_element (wronskian_valuation_bounds : elliptic_torsion_conjecture.G.unique_extension_of_derivation_localization) (term_wlvqbu : elliptic_torsion_conjecture.G.unique_extension_of_derivation_finite_dim) : ideal_geometry_conjectures.S.derivation_nonzero_on_transcendental_derivation_bracket_main_results := by
  classical
  intro K F _ _ _ _ hfg y hy
  obtain ⟨S, hS⟩ := hfg
  have h_alg_ind_indep : (AlgebraicIndependent.matroid K F).Indep {y} := by
    rw [AlgebraicIndependent.matroid_indep_iff]
    exact (algebraicIndependent_singleton_iff (⟨y, Set.mem_singleton y⟩ : ({y} : Set F))).mpr hy
  obtain ⟨B, hB, h_choose_7⟩ := h_alg_ind_indep.subset_isBasis_of_subset
    (Set.singleton_subset_iff.mpr (Set.mem_insert y (↑S : Set F))) (by simp)
  obtain ⟨h_basis_2, hBX, h_is_basis⟩ := AlgebraicIndependent.matroid_isBasis_iff.mp hB
  have h_y_in_b : y ∈ B := h_choose_7 (Set.mem_singleton y)
  let x : B → F := fun b => (b : F)
  have hx : AlgebraicIndependent K x := h_basis_2
  have hrange : Set.range x = B := Subtype.range_coe
  have h_all_algebraic : ∀ a ∈ insert y (↑S : Set F), IsAlgebraic (Algebra.adjoin K (Set.range x)) a := by
    rw [hrange]; exact h_is_basis
  let E := IntermediateField.adjoin K (Set.range x)
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap K E).injective
  have forall_omega : ∀ a ∈ insert y (↑S : Set F), IsIntegral E a := fun a ha =>
    (algebraic_adjoin_set_to_field (Set.range x) a (h_all_algebraic a ha)).isIntegral
  have h_intro_110 : IntermediateField.adjoin E (↑S : Set F) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hz : z ∈ IntermediateField.adjoin K (↑S : Set F) := by
      rw [hS]; exact IntermediateField.mem_top
    have hle : IntermediateField.adjoin K (↑S : Set F) ≤
        (IntermediateField.adjoin E (↑S : Set F)).restrictScalars K :=
      IntermediateField.adjoin_le_iff.mpr fun s hs => IntermediateField.subset_adjoin E _ hs
    exact hle hz
  have : FiniteDimensional E (IntermediateField.adjoin E (↑S : Set F)) :=
    IntermediateField.finiteDimensional_adjoin fun a ha => forall_omega a (Set.mem_insert_of_mem y ha)
  have : FiniteDimensional E F :=
    ((IntermediateField.equivOfEq h_intro_110).trans IntermediateField.topEquiv).toLinearEquiv.finiteDimensional
  let e := hx.aevalEquivField
  let norm_quotient_bound : Derivation K (MvPolynomial B K) (MvPolynomial B K) := MvPolynomial.pderiv ⟨y, h_y_in_b⟩
  obtain ⟨D1, hD1, -⟩ := wronskian_valuation_bounds K (MvPolynomial B K) (FractionRing (MvPolynomial B K))
    (nonZeroDivisors _) norm_quotient_bound
  obtain ⟨ring_hom_valuation_descend, valuation_descend, -⟩ := term_wlvqbu K E F (derivation_map_equiv e D1)
  refine ⟨ring_hom_valuation_descend, ?_⟩
  have h_y_witness_2 : y ∈ E := IntermediateField.subset_adjoin K (Set.range x) (⟨⟨y, h_y_in_b⟩, rfl⟩ : y ∈ Set.range x)
  have he : e (algebraMap (MvPolynomial B K) (FractionRing (MvPolynomial B K))
      (MvPolynomial.X ⟨y, h_y_in_b⟩)) = (⟨y, h_y_witness_2⟩ : E) := by
    apply Subtype.ext
    rw [hx.aevalEquivField_algebraMap_apply_coe, MvPolynomial.aeval_X]
  have hsymm : e.symm (⟨y, h_y_witness_2⟩ : E) =
      algebraMap (MvPolynomial B K) (FractionRing (MvPolynomial B K))
        (MvPolynomial.X ⟨y, h_y_in_b⟩) :=
    e.symm_apply_eq.mpr he.symm
  have complex_sign_to_zmod2 : derivation_map_equiv e D1 (⟨y, h_y_witness_2⟩ : E) = 1 := by
    show e (D1 (e.symm (⟨y, h_y_witness_2⟩ : E))) = 1
    rw [hsymm, hD1]
    simp [norm_quotient_bound]
  have h1 : ring_hom_valuation_descend y = ring_hom_valuation_descend (algebraMap E F (⟨y, h_y_witness_2⟩ : E)) := rfl
  rw [h1, valuation_descend, complex_sign_to_zmod2, map_one]

theorem derivation_nonzero_on_transcendental_unconditional : ideal_geometry_conjectures.S.derivation_nonzero_on_transcendental_derivation_bracket_main_results := derivation_nonzero_on_transcendental_element elliptic_torsion_conjecture.G.derivation_extension_localization_result elliptic_torsion_conjecture.G.derivation_uniqueness_finite_dim_result

end ideal_geometry_conjectures.S
