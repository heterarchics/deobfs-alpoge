module

public import Proofs.transcendental_monic_polynomial_bound
public import Proofs.homogeneous_poly_transcendence
public import Proofs.monic_homogeneity
public import Proofs.transcendence_cone_existence
public import Proofs.monic_poly_growth_bound
public import Proofs.mv_poly_height_bounds
public import Mathlib.FieldTheory.RatFunc.AsPolynomial

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data.transcendence_cone_existence

open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.bounded_integral_presentation Fintype

namespace approximation_cone_lift

theorem approx_lift_to_algebra {τ K L : Type} [CommRing K] [CommRing L] [Algebra K L] {y : τ → K} {x : K}
    {g : ℕ} (Z : L) (hx : bounded_dependence_with_constant g y x) :
    bounded_dependence_with_constant g (fun o : Option τ => o.elim Z fun i => algebraMap K L (y i)) (algebraMap K L x) := by
  obtain ⟨H, hH, hb, boolean_component_weight⟩ := hx
  refine ⟨rename (Option.map some) H, fun h => hH ?_, (bounded_poly_closure_properties_holds _ _ g g H H).2.2.2.2.2.2.2.2.2.1 hb _, ?_⟩
  · exact rename_injective _ (Option.map_injective (Option.some_injective _)) (by simpa using h)
  · rw [aeval_rename]
    have hc : ((fun o : Option (Option τ) => o.elim (algebraMap K L x) fun o =>
        o.elim Z fun i => algebraMap K L (y i)) ∘ Option.map some) =
        (algebraMap K L) ∘ (fun o : Option τ => o.elim x y) := by
      funext o; cases o <;> rfl
    rw [hc]
    have h1 := MvPolynomial.eval₂_comp_left (algebraMap K L) (algebraMap ℤ K) (fun o : Option τ => o.elim x y) H
    have h2 : (algebraMap K L).comp (algebraMap ℤ K) = algebraMap ℤ L := RingHom.ext_int _ _
    rw [h2] at h1
    change eval₂ (algebraMap ℤ L) _ H = 0
    rw [← h1]
    change algebraMap K L (aeval (fun o : Option τ => o.elim x y) H) = 0
    rw [boolean_component_weight, map_zero]

theorem integral_over_adjoin_approximation_cone_lift {L : Type} [Field L] [CharZero L] {r : ℕ} (t : Fin r → L)
    (W : Polynomial (MvPolynomial (Fin r) ℤ)) (hW : W.Monic) (z : L) (hz : W.eval₂ (aeval t).toRingHom z = 0) :
    IsIntegral (Algebra.adjoin (gen (Empty.elim : Empty → L)) (Set.range t)) z := by
  let S := Algebra.adjoin (gen (Empty.elim : Empty → L)) (Set.range t)
  let φ : MvPolynomial (Fin r) ℤ →+* S :=
    (aeval fun j => (⟨t j, Algebra.subset_adjoin ⟨j, rfl⟩⟩ : S)).toRingHom
  have hφ : (algebraMap S L).comp φ = (aeval t).toRingHom := MvPolynomial.ringHom_ext (fun _ => by simp)
    (fun j => by simp [φ])
  refine ⟨W.map φ, hW.map φ, ?_⟩
  rw [Polynomial.eval₂_map, hφ, hz]

theorem degree_bound_aeval_2 {G : ℕ → ℕ} (h_intro_var_52 : size_bound_class.number_field_p_adic_transfer G) (E : alg_indep_data_algebraic_independence_bounding) {ι : Type} (v : ι → E.K) {g : ℕ}
    (boolean_component_weight : ∀ o, bounded_dependence_with_constant g E.y (v o)) (p : MvPolynomial ι ℤ) (hp : main_estimates_and_descent g p) :
    bounded_dependence_with_constant (G g) E.y (aeval v p) := by
  refine (h_intro_var_52 E g ι).1 v _ boolean_component_weight ⟨p, 1, hp, ?_, by simp, by simp⟩
  simpa using mv_poly_height_constant (σ := ι) (g := g) 1 (by simp [Nat.one_le_two_pow])

theorem cone_existence_approximation_cone_lift (hA : transcendental_algebraic_independence_condition) (hB : homogeneous_degree_bounds) (hC : monic_polynomial_homogeneity)
    (hD : iterated_bound_on_monic_polynomial) {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (hT : bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data.combined_conclusion_height_bound_roth_theorem G) (E : alg_indep_data_algebraic_independence_bounding) (s ρ : ℕ)
    {ι α β : Type} [Fintype ι] [Fintype α] [Fintype β] [Nonempty E.τ] (w : ι → E.K) (θ : α → ι) (u : β → ι)
    (T : E.τ → α) (hw : E.good_tuple_structure_truncated_gauge_approximation s w) (hcard : card α + card β + ρ ≤ s) (h_eventually_3 : w ∘ θ ∘ T = E.y)
    (house_one_le_one_house_function_and_theta_polynomials : ∃ a, w (θ a) = 1) (hu : w ∘ u ≠ 0) (L : Type) [Field L] [CharZero L] [Algebra E.K L] (Z : L)
    (morphism_evaluation_at_points : Transcendental E.K Z) : ∃ n, Nonempty (Cone (G^[99 ^ 2] s) ρ w θ u Z n) := by
  classical
  obtain ⟨a₀, ha₀⟩ := house_one_le_one_house_function_and_theta_polynomials
  obtain ⟨⟨⟨-, h_intro_var_52, -, closed_under_d, h_extra_param, -, -, -, -, -, hInt, -⟩, -⟩, -, -, h_contradiction, hPL, -⟩ := id hT
  obtain ⟨i₀, hi₀⟩ : ∃ i, w (u i) ≠ 0 := by
    by_contra h; push_neg at h; exact hu (funext h)
  obtain ⟨hind, hbasis⟩ := hA E L Z morphism_evaluation_at_points
  let E' : alg_indep_data_algebraic_independence_bounding := alg_indep_data_algebraic_independence_bounding.mk L (Option E.τ) (fun o => o.elim Z fun i => algebraMap E.K L (E.y i)) hind
  set lt : Option ι → L := cone_target_map Z w with hlt
  have hs1 : 1 ≤ s := by have := Fintype.card_pos_iff.mpr ⟨a₀⟩; omega
  have tuple_product_eq : ∀ o, bounded_dependence_with_constant s E'.y (lt o) := by
    rintro (_ | l)
    · exact approx_bound_monotone_degree hs1 (bounded_dependence_degree_one_base_case E'.y none)
    · exact approx_lift_to_algebra Z (hw.2.2 l)
  have hX1 : ∀ o : Option ι, main_estimates_and_descent 1 (X o : MvPolynomial (Option ι) ℤ) := fun o =>
    (bounded_poly_closure_properties_holds (Option ι) (Option ι) 1 1 0 0).2.2.1 o
  have h_bounded_height_10 : ∀ g : ℕ, main_estimates_and_descent g (1 : MvPolynomial (Option ι) ℤ) := fun g => by
    simpa using mv_poly_height_constant (σ := Option ι) (g := g) 1 (by simp [Nat.one_le_two_pow])
  set pr : β × α × α → L := weighted_product_term ρ θ u lt with hpr
  set sp : β × α × α → MvPolynomial (Option ι) ℤ := weighted_product_term ρ θ u (X : Option ι → MvPolynomial (Option ι) ℤ)
    with h_aeval_sp
  have homogeneous_submodule_as_span : ∀ q, main_estimates_and_descent (s + 3) (sp q) := fun q =>
    mv_poly_height_mono (by omega) (isDiv_mul (isDiv_mul (isDiv_mul (hX1 _) (hX1 _))
      (isDiv_pow (hX1 _) ρ)) (hX1 _))
  have aeval_eq_pr : ∀ q, aeval lt (sp q) = pr q := fun q => by simp [h_aeval_sp, hpr, weighted_product_term]
  set single_element_monomial : Option ι → MvPolynomial (Option ι) ℤ := fun o => o.elim (X none) fun l => X none * X (some l)
    with h_simp_lemma
  have bounded_height_2 : ∀ o, main_estimates_and_descent (s + 3) (single_element_monomial o) := by
    rintro (_ | l)
    · exact mv_poly_height_mono (by omega) (hX1 none)
    · exact mv_poly_height_mono (by omega) (isDiv_mul (hX1 none) (hX1 (some l)))
  set c : Option ι → E.K := fun o => o.elim 1 w with h_c_def
  set xs : Option ι → L := fun o => Z * algebraMap E.K (L) (c o) with xs_definition
  have h_aeval_monomial : ∀ o, aeval lt (single_element_monomial o) = xs o := by
    rintro (_ | l) <;> simp [h_simp_lemma, xs_definition, h_c_def, hlt, cone_target_map]
  have h_bounded_dep_5 : ∀ o, bounded_dependence_with_constant (s + 3) E'.y (lt o) := fun o => approx_bound_monotone_degree (by omega) (tuple_product_eq o)
  have hquot : ∀ (p : MvPolynomial (Option ι) ℤ), main_estimates_and_descent (s + 3) p → bounded_dependence_with_constant (G (s + 3)) E'.y (aeval lt p) :=
    fun p hp => degree_bound_aeval_2 h_intro_var_52 E' lt h_bounded_dep_5 p hp
  set g1 := G^[4] s with hg1
  have h_iterate_bound_7 : G (s + 3) ≤ g1 := good_function_structure_probabilistic_independence_bounds.apply_G_le_next_iterate hG (i := 3) (good_function_structure_probabilistic_independence_bounds.iterate_G_sum_bound hG 3 s)
  have h_iterate_bound_31 : s ≤ g1 := good_function_structure_probabilistic_independence_bounds.le_iterate_self hG 4 s
  have witness_6 : Fintype.card E'.τ ≤ g1 := by
    change Fintype.card (Option E.τ) ≤ g1
    rw [Fintype.card_option]
    exact (Nat.succ_le_succ hw.1).trans ((good_function_structure_probabilistic_independence_bounds.iterate_G_sum_bound hG 1 s).trans (good_function_structure_probabilistic_independence_bounds.lift_iterate_monotone hG (by norm_num) le_rfl))
  have h_card_bound_13 : Fintype.card (β × α × α) ≤ g1 := by
    rw [Fintype.card_prod, Fintype.card_prod, ← mul_assoc]
    have h1 : Fintype.card β * Fintype.card α ≤ G^[1] s :=
      good_function_structure_probabilistic_independence_bounds.dual_scalar_mul_le hG (i := 0) (by simp; omega) (by simp; omega)
    have h2 : Fintype.card β * Fintype.card α * Fintype.card α ≤ G^[2] s :=
      good_function_structure_probabilistic_independence_bounds.dual_scalar_mul_le hG h1 (by have := good_function_structure_probabilistic_independence_bounds.le_iterate_self hG 1 s; omega)
    exact h2.trans (good_function_structure_probabilistic_independence_bounds.lift_iterate_monotone hG (by norm_num) le_rfl)
  have h_bound_property : Fintype.card (Option ι) ≤ g1 := by
    rw [Fintype.card_option]
    exact (Nat.succ_le_succ hw.2.1).trans ((good_function_structure_probabilistic_independence_bounds.iterate_G_sum_bound hG 1 s).trans (good_function_structure_probabilistic_independence_bounds.lift_iterate_monotone hG (by norm_num) le_rfl))
  have h_good_tuple : E'.good_tuple_structure_truncated_gauge_approximation g1 pr := ⟨witness_6, h_card_bound_13, fun q => approx_bound_monotone_degree h_iterate_bound_7 (by rw [← aeval_eq_pr]; exact hquot _ (homogeneous_submodule_as_span q))⟩
  have truncated_gauge_approx : ∀ k, g1 ≤ k → E'.good_tuple_structure_truncated_gauge_approximation k xs := fun k hk => ⟨witness_6.trans hk, h_bound_property.trans hk, fun o =>
    approx_bound_monotone_degree (h_iterate_bound_7.trans hk) (by rw [← h_aeval_monomial]; exact hquot _ (bounded_height_2 o))⟩
  obtain ⟨r, ℓ, hℓ, chi_in_weighted_set, h_result_5, h_last_component_11⟩ := h_contradiction E' g1 Empty (β × α × α) Empty.elim pr
    ⟨witness_6, by simp, fun e => e.elim⟩ h_good_tuple
  set t : Fin r → L := fun k => ∑ q, (ℓ k q : L) * pr q with ht
  have alg_indep : AlgebraicIndependent ℚ t := algebraic_independence_over_q h_result_5
  have h_pr_eq : pr (i₀, a₀, a₀) = Z * algebraMap E.K (L) (w (u i₀)) := by
    simp [hpr, weighted_product_term, hlt, cone_target_map, ha₀]
  have pr_eq_all : ∀ i, pr (i₀, a₀, T i) =
      Z * algebraMap E.K (L) (w (u i₀)) * algebraMap E.K (L) (E.y i) := by
    intro i
    have h : w (θ (T i)) = E.y i := congrFun h_eventually_3 i
    simp [hpr, weighted_product_term, hlt, cone_target_map, ha₀, h]
  obtain ⟨norm_inv_two_real_le_one, norm_bound_6, h_basis_bound⟩ := hbasis s ι w (u i₀) r t (fun l => hw.2.2 l) hi₀ alg_indep
    (by rw [← h_pr_eq]; exact h_last_component_11 _) (fun i => by rw [← pr_eq_all]; exact h_last_component_11 _)
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 2 := ⟨r - 2, by omega⟩
  set a : Fin (n + 2) → E.K := fun j => ∑ q, (ℓ j q : E.K) * (w (u q.1) * w (θ q.2.1) ^ ρ * w (θ q.2.2))
    with a_norm_sq
  have hypotheses_imply_all_satisfying : t = fun j => Z * algebraMap E.K L (a j) := by
    funext j
    simp only [ht, a_norm_sq, hpr, weighted_product_term, hlt, cone_target_map, map_sum, map_mul, map_pow, map_intCast, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [Option.elim]
    ring
  have h_alg_independent_3 : AlgebraicIndependent ℚ (fun j => Z * algebraMap E.K L (a j)) := hypotheses_imply_all_satisfying ▸ alg_indep
  have gen_is_alg : ∀ o, IsAlgebraic (gen t) (xs o) := by
    rintro (_ | l)
    · simpa [xs_definition, h_c_def] using norm_bound_6
    · exact h_basis_bound l
  have h_nonzero_conductor : ∀ o, ∃ (e : ℕ) (h : MvPolynomial (Fin (n + 2)) ℤ) (W : Polynomial (MvPolynomial (Fin (n + 2)) ℤ)),
      e ≤ G (G g1) ∧ h.IsHomogeneous e ∧ main_estimates_and_descent (G (G g1)) h ∧ aeval t h ≠ 0 ∧ W.Monic ∧
        bounded_univariate_poly_of_mv ((G (G g1) + 1) ^ 2) W ∧ W.eval₂ (aeval t).toRingHom (aeval t h * xs o) = 0 := by
    intro o
    have hnot : ¬ AlgebraicIndependent (gen t) fun _ : Unit => xs o := by
      rw [algebraicIndependent_unique_type_iff]
      exact fun h => h (gen_is_alg o)
    obtain ⟨P, hPb, hP0, i, hPi⟩ := closed_under_d E' (G g1) (Fin (n + 2)) Unit t (fun _ => xs o) chi_in_weighted_set
      ⟨chi_in_weighted_set.1, by rw [Fintype.card_unit]; have := good_function_structure_probabilistic_independence_bounds.lower_tail_sup hG g1; omega, fun _ => ((truncated_gauge_approx (G g1) (good_function_structure_probabilistic_independence_bounds.lower_tail_sup hG g1).le).2.2 o)⟩ hnot
    cases i
    rw [hypotheses_imply_all_satisfying] at hP0 hPi ⊢
    exact hB E.K L Z morphism_evaluation_at_points (n + 2) (G (G g1)) a (c o) P h_alg_independent_3 hPb hP0 hPi
  choose e h W he hhom h_bounded_poly_2 height_bound_with_discriminant_height_and_lattice_definitions h_int_structure h_bound_91 hWr using h_nonzero_conductor
  set d : MvPolynomial (Fin (n + 2)) ℤ := ∏ o, h o with d_finrank
  set finset_product_norm_ratio : ℕ := ∑ o, e o with h_norm_ratio_def
  have h_prod_homogeneous : d.IsHomogeneous finset_product_norm_ratio := IsHomogeneous.prod _ _ _ fun o _ => hhom o
  have moller_character_formula : aeval t d ≠ 0 := by
    rw [d_finrank, map_prod]; exact Finset.prod_ne_zero_iff.mpr fun o _ => height_bound_with_discriminant_height_and_lattice_definitions o
  set cof : Option ι → MvPolynomial (Fin (n + 2)) ℤ := fun o => ∏ o' ∈ Finset.univ.erase o, h o' with h_product_bound_4
  have h_factorization_7 : ∀ o, d = cof o * h o := fun o => (Finset.prod_erase_mul _ _ (Finset.mem_univ o)).symm
  set x' : Option ι → L := fun o => aeval t d * xs o with hx'
  have hQ : ∀ o, ((W o).scaleRoots (cof o)).Monic ∧
      ((W o).scaleRoots (cof o)).eval₂ (aeval t).toRingHom (x' o) = 0 := by
    intro o
    refine ⟨(Polynomial.monic_scaleRoots_iff _).2 (h_int_structure o), ?_⟩
    have h1 := Polynomial.scaleRoots_eval₂_mul (p := W o) (aeval t).toRingHom (aeval t (h o) * xs o) (cof o)
    rw [hWr o, mul_zero] at h1
    have h2 : x' o = (aeval t).toRingHom (cof o) * (aeval t (h o) * xs o) := by
      simp only [hx', AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [h_factorization_7 o, map_mul, mul_assoc]
    rw [h2, h1]
  obtain ⟨nn, hnn, hprim⟩ := hPL E' (G g1) (Fin (n + 2)) (Option ι) t xs chi_in_weighted_set
    (truncated_gauge_approx (G g1) (good_function_structure_probabilistic_independence_bounds.lower_tail_sup hG g1).le) gen_is_alg
  obtain ⟨F, h_measurable, h_maximal_chain⟩ := minimal_poly_linear_combination alg_indep x' nn (fun o => (W o).scaleRoots (cof o))
    (fun o => (hQ o).1) (fun o => (hQ o).2)
  set y : L := ∑ o, (nn o : L) * x' o with hy
  have h_y_expand : y = aeval t d * ∑ o, (nn o : L) * xs o := by
    rw [hy, Finset.mul_sum]; refine Finset.sum_congr rfl fun o _ => ?_; simp only [hx']; ring
  set b : E.K := aeval a d * ∑ o, (nn o : E.K) * c o with hb
  have hyb : y = Z ^ (finset_product_norm_ratio + 1) * algebraMap E.K L b := by
    rw [h_y_expand, hypotheses_imply_all_satisfying, homogeneous_degree_bounds.aeval_homogeneous_scaling_weighted_dehomogenization_cone h_prod_homogeneous Z a, hb, map_mul, map_sum, Finset.mul_sum,
      Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun o _ => ?_
    simp only [xs_definition, map_mul, map_intCast]
    ring
  have morphism_eval_result := hC E.K L Z morphism_evaluation_at_points (n + 2) (finset_product_norm_ratio + 1) a b F h_measurable (by intro P; rw [← hyb, ← hypotheses_imply_all_satisfying]; exact h_maximal_chain P)
  obtain ⟨N, divisibility_constraints_full, valuation_bound_submodule_2, h_factorial_bound_3, sup_tangent_det_pos⟩ := integral_element_height_bound_bounded_integral_presentation hG hInt h_extra_param E' (G g1) (n + 2) t chi_in_weighted_set pr
    (h_card_bound_13.trans (good_function_structure_probabilistic_independence_bounds.lower_tail_sup hG g1).le) (fun q => approx_bound_monotone_degree (good_function_structure_probabilistic_independence_bounds.lower_tail_sup hG g1).le (h_good_tuple.2.2 q)) h_last_component_11
  set partial_sum_mul_element : Fin (n + 2) → MvPolynomial (Option ι) ℤ := fun j => ∑ q, C (ℓ j q) * sp q with hfp
  have aeval_partial_sum_eq_t : ∀ j, aeval lt (partial_sum_mul_element j) = t j := fun j => by simp [hfp, ht, aeval_eq_pr, map_sum]
  set Y : MvPolynomial (Option ι) ℤ := aeval partial_sum_mul_element d * ∑ o, C (nn o : ℤ) * single_element_monomial o with hY
  have hcomp : ∀ p : MvPolynomial (Fin (n + 2)) ℤ, aeval lt (aeval partial_sum_mul_element p) = aeval t p := fun p => by
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval,
      show (fun i => aeval lt (partial_sum_mul_element i)) = t from funext aeval_partial_sum_eq_t]
  have h_aeval_eq_y : aeval lt Y = y := by
    rw [hY, map_mul, hcomp, h_y_expand, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun o _ => ?_
    rw [map_mul, h_aeval_monomial]
    simp
  have hgen : ∀ p : MvPolynomial (Fin (n + 2)) ℤ, aeval t p ∈ gen t := fun p => by
    induction p using MvPolynomial.induction_on with
    | C m => simpa using intCast_mem (gen t) m
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p j hp =>
      rw [map_mul, aeval_X]
      exact mul_mem hp (IntermediateField.subset_adjoin ℚ _ ⟨j, rfl⟩)
  have lt_in_adjoin : ∀ o, lt o ∈ IntermediateField.adjoin (gen t) {y} := by
    have hdm : aeval t d ∈ IntermediateField.adjoin (gen t) {y} :=
      IntermediateField.algebraMap_mem _ (⟨aeval t d, hgen d⟩ : gen t)
    have h_threshold_pos : ∑ o, (nn o : L) * xs o ∈ IntermediateField.adjoin (gen t) {y} := by
      have : ∑ o, (nn o : L) * xs o = y / aeval t d := by rw [h_y_expand]; field_simp
      rw [this]
      exact div_mem (IntermediateField.mem_adjoin_simple_self _ _) hdm
    have hle := (IntermediateField.adjoin_simple_le_iff).2 h_threshold_pos
    have h_mem_adjoin_6 : ∀ o, xs o ∈ IntermediateField.adjoin (gen t) {y} := fun o => hle (hprim o)
    rintro (_ | l)
    · simpa [xs_definition, h_c_def, hlt, cone_target_map] using h_mem_adjoin_6 none
    · have : lt (some l) = xs (some l) / xs none := by
        simp only [xs_definition, h_c_def, hlt, cone_target_map, Option.elim, map_one, mul_one]
        field_simp [morphism_evaluation_at_points.ne_zero]
      rw [this]
      exact div_mem (h_mem_adjoin_6 _) (h_mem_adjoin_6 _)
  have it : ∀ k, G (G^[k] s) = G^[k + 1] s := fun k => (Function.iterate_succ_apply' G k s).symm
  have up : ∀ {x i j : ℕ}, x ≤ G^[i] s → i ≤ j → x ≤ G^[j] s := fun hx hij => good_function_structure_probabilistic_independence_bounds.up hG hx hij
  have sum_bound_by_pow_T : ∀ k, s ≤ G^[k] s := fun k => good_function_structure_probabilistic_independence_bounds.le_iterate_self hG k s
  have main_theorem_chain_2_main_implication_chains : s + 3 ≤ G^[3] s := good_function_structure_probabilistic_independence_bounds.iterate_G_sum_bound hG 3 s
  have wronskian_valuation_bounds_2 : G g1 = G^[5] s := it 4
  have term_juztjx : G (G g1) = G^[6] s := by rw [wronskian_valuation_bounds_2, it]
  have h_bounded_height_12 : ∀ j, main_estimates_and_descent (G^[7] s) (partial_sum_mul_element j) := fun j => by
    have log_height_bound_2 : ∀ q ∈ (Finset.univ : Finset (β × α × α)), main_estimates_and_descent (G^[5] s + (s + 3)) (C (ℓ j q) * sp q) :=
      fun q _ => isDiv_mul (mv_poly_height_constant _ ((hℓ j q).trans (by rw [wronskian_valuation_bounds_2]; exact Nat.lt_two_pow_self.le))) (homogeneous_submodule_as_span q)
    refine mv_poly_height_mono ?_ (mv_poly_height_sum_prod Finset.univ _ log_height_bound_2).1
    rw [Finset.card_univ]
    exact good_function_structure_probabilistic_independence_bounds.norm_add_le_of_le_padic_norm_bounds_and_embeddings hG (good_function_structure_probabilistic_independence_bounds.norm_add_le_of_le_padic_norm_bounds_and_embeddings hG (i := 5) le_rfl (up main_theorem_chain_2_main_implication_chains (by norm_num))) (up h_card_bound_13 (by norm_num))
  have hdb : main_estimates_and_descent (G^[7] s) d := by
    refine mv_poly_height_mono ?_ (mv_poly_height_sum_prod Finset.univ h fun o _ => h_bounded_poly_2 o).2
    rw [Finset.card_univ, term_juztjx]
    exact good_function_structure_probabilistic_independence_bounds.dual_scalar_mul_le hG (up h_bound_property (by norm_num)) le_rfl
  have h_bounded_height_struct : main_estimates_and_descent (G^[9] s) (aeval partial_sum_mul_element d) := by
    refine mv_poly_height_mono ?_ ((bounded_poly_closure_properties_holds (Fin (n + 2)) (Option ι) (G^[7] s) (G^[7] s) d 0).2.2.2.2.2.2.2.2.2.2.2.1
      hdb partial_sum_mul_element h_bounded_height_12)
    exact good_function_structure_probabilistic_independence_bounds.norm_add_le_of_le_padic_norm_bounds_and_embeddings hG (i := 8) (up le_rfl (by norm_num)) (good_function_structure_probabilistic_independence_bounds.dual_scalar_mul_le hG le_rfl le_rfl)
  have quadratic_form_bound_by_rank : main_estimates_and_descent (G^[8] s) (∑ o, C (nn o : ℤ) * single_element_monomial o) := by
    have log_height_bound_2 : ∀ o ∈ (Finset.univ : Finset (Option ι)), main_estimates_and_descent (G^[6] s + (s + 3)) (C (nn o : ℤ) * single_element_monomial o) :=
      fun o _ => isDiv_mul (mv_poly_height_constant _ ((hnn o).trans (by rw [term_juztjx]; exact Nat.lt_two_pow_self.le))) (bounded_height_2 o)
    refine mv_poly_height_mono ?_ (mv_poly_height_sum_prod Finset.univ _ log_height_bound_2).1
    rw [Finset.card_univ]
    exact good_function_structure_probabilistic_independence_bounds.norm_add_le_of_le_padic_norm_bounds_and_embeddings hG (good_function_structure_probabilistic_independence_bounds.norm_add_le_of_le_padic_norm_bounds_and_embeddings hG (i := 6) le_rfl (up main_theorem_chain_2_main_implication_chains (by norm_num))) (up h_bound_property (by norm_num))
  have h_kappa_prop : main_estimates_and_descent (G^[10] s) Y :=
    mv_poly_height_mono (good_function_structure_probabilistic_independence_bounds.norm_add_le_of_le_padic_norm_bounds_and_embeddings hG (i := 9) le_rfl (up le_rfl (by norm_num))) (isDiv_mul h_bounded_height_struct quadratic_form_bound_by_rank)
  have h_param_ge_one_2 : bounded_dependence_with_constant (G^[11] s) E'.y y := by
    rw [← h_aeval_eq_y, ← it]
    exact degree_bound_aeval_2 h_intro_var_52 E' lt (fun o => approx_bound_monotone_degree (sum_bound_by_pow_T 10) (tuple_product_eq o)) Y h_kappa_prop
  have mono_tuple_approx : E'.good_tuple_structure_truncated_gauge_approximation (G^[11] s) t := alg_indep_data_algebraic_independence_bounding.good_tuple_structure_truncated_gauge_approximation.mono' chi_in_weighted_set (by rw [wronskian_valuation_bounds_2]; exact up le_rfl (by norm_num))
  have h_decomp_2 := integral_over_adjoin_approximation_cone_lift t F h_measurable y ((h_maximal_chain F).2 dvd_rfl)
  have h_norm_bound_2 : bounded_univariate_poly_of_mv (G^[51] s) F := by
    have := hD G hG hT E' (G^[11] s) (n + 2) t y mono_tuple_approx alg_indep h_param_ge_one_2 h_decomp_2 F h_measurable h_maximal_chain
    rwa [← Function.iterate_add_apply] at this
  have hn : n + 2 ≤ G^[5] s := by have := chi_in_weighted_set.2.1; simp only [Fintype.card_fin] at this; rwa [wronskian_valuation_bounds_2] at this
  have hed : finset_product_norm_ratio + 1 ≤ G^[8] s := by
    have h1 : finset_product_norm_ratio ≤ Fintype.card (Option ι) * G^[6] s := by
      rw [h_norm_ratio_def, ← term_juztjx]
      simpa [Finset.card_univ] using Finset.sum_le_card_nsmul Finset.univ e _ fun o _ => he o
    exact good_function_structure_probabilistic_independence_bounds.norm_add_le_of_le_padic_norm_bounds_and_embeddings hG (h1.trans (good_function_structure_probabilistic_independence_bounds.dual_scalar_mul_le hG (up h_bound_property (by norm_num)) le_rfl))
      (up (hs1.trans (sum_bound_by_pow_T 0)) (by norm_num))
  have hN : N ≤ G^[14] s := by have := h_factorial_bound_3; rwa [wronskian_valuation_bounds_2, ← Function.iterate_add_apply] at this
  have bounded_univariate_poly : ∀ q, bounded_univariate_poly_of_mv (G^[14] s) (divisibility_constraints_full q) := fun q => by
    have := (sup_tangent_det_pos q).2.1; rwa [wronskian_valuation_bounds_2, ← Function.iterate_add_apply] at this
  have toS : ∀ {x k : ℕ}, x ≤ G^[k] s → k ≤ 99 ^ 2 → x ≤ G^[99 ^ 2] s := fun hx hk => up hx hk
  have hsize : n + (finset_product_norm_ratio + 1) + N ≤ G^[99 ^ 2] s :=
    toS (good_function_structure_probabilistic_independence_bounds.norm_add_le_of_le_padic_norm_bounds_and_embeddings hG (i := 14) (good_function_structure_probabilistic_independence_bounds.norm_add_le_of_le_padic_norm_bounds_and_embeddings hG (i := 13) (up (i := 5) (by omega) (by norm_num))
      (up hed (by norm_num))) hN) (by norm_num)
  refine ⟨n, ⟨⟨finset_product_norm_ratio + 1, F, ℓ, N, y, Y, 1,
    ⟨hsize, poly_mv_height_mono (toS le_rfl (by norm_num)) h_norm_bound_2,
      fun j q => (hℓ j q).trans (toS (le_of_eq wronskian_valuation_bounds_2) (by norm_num)),
      mv_poly_height_mono (toS le_rfl (by norm_num)) h_kappa_prop, mv_poly_height_constant 1 (by rw [Int.natAbs_one]; exact Nat.one_le_two_pow)⟩,
    ⟨Nat.succ_pos _, valuation_bound_submodule_2, by rw [map_one]; exact one_ne_zero⟩, h_measurable, morphism_eval_result, alg_indep, h_maximal_chain,
    fun q => ⟨divisibility_constraints_full q, (sup_tangent_det_pos q).1, poly_mv_height_mono (toS le_rfl (by norm_num)) (bounded_univariate_poly q), (sup_tangent_det_pos q).2.2⟩,
    ⟨by rw [map_one, map_one, one_mul]; exact h_aeval_eq_y.symm, lt_in_adjoin⟩⟩⟩⟩

public theorem main_result_conditional_approximation_cone_lift (hA : transcendental_algebraic_independence_condition) (hB : homogeneous_degree_bounds) (hC : monic_polynomial_homogeneity)
    (hD : iterated_bound_on_monic_polynomial) : approximation_cone_lift := by
  intro G hG hT E s ρ ι α β _ _ _ _ w θ u T hw hcard h_eventually_3 house_one_le_one_house_function_and_theta_polynomials hu
  obtain ⟨n, hn⟩ := cone_existence_approximation_cone_lift hA hB hC hD hG hT E s ρ w θ u T hw hcard h_eventually_3 house_one_le_one_house_function_and_theta_polynomials hu
    (RatFunc E.K) RatFunc.X RatFunc.transcendental_X
  exact ⟨RatFunc E.K, inferInstance, inferInstance, inferInstance, RatFunc.X, n, RatFunc.transcendental_X, hn⟩


end approximation_cone_lift

open approximation_cone_lift in
public theorem unconditional_cone_existence : approximation_cone_lift :=
  main_result_conditional_approximation_cone_lift transcendental_algebraic_independence_main_result transcendental_derivative_nonvanishing_main monic_polynomial_homogeneity_holds iterated_monic_polynomial_growth_bound

end bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data.transcendence_cone_existence
