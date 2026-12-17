module
public import Proofs.approximation_data_extension
public import Proofs.degree_bound_extension
public import Proofs.valuation_extension_growth
public import Proofs.fast_growing_iterate_bounds
import Proofs.homogeneous_aeval_scaling_3
import Proofs.mv_polynomial_l1_norm_2
import Proofs.valuation_ring_hom_properties_3
import Proofs.height_integrality_etale

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivations_and_power_series_independence
open NumberField Height Module MvPolynomial

namespace algebraic_independence_bounding
open bounded_height_framework.V.algebraic_independence_bounding

variable {r : ℕ}

section Values
variable {K F : Type} [Field K] [Field F] (φ : bounded_height_framework.V.pointed_stalk_hom K F)

private theorem val_rat [CharZero K] [CharZero F] (q : ℚ) (hq : (q : K) ∈ φ.A) :
    φ.val (q : K) = q := by
  have hd : ((q.den : ℤ) : K) ∈ φ.A := intCast_mem φ.A _
  have hnum : ((q.den : ℤ) : K) * (q : K) = (q.num : K) := by
    rw [Int.cast_natCast, Rat.cast_def, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr q.den_ne_zero)]
  have hmul : ((q.den : ℤ) : F) * φ.val (q : K) = q.num := by
    rw [← φ.val_int (q.den : ℤ), ← φ.valuation_val_mul hd hq, hnum, φ.val_int]
  have hden : ((q.den : ℤ) : F) ≠ 0 := by exact_mod_cast q.den_ne_zero
  apply mul_left_cancel₀ hden
  rw [hmul, Int.cast_natCast, Rat.cast_def,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr q.den_ne_zero)]

private theorem val_respects_polynomial_eval [CharZero K] [CharZero F] (hq : ∀ q : ℚ, (q : K) ∈ φ.A)
    {a : K} (ha : a ∈ φ.A) (P : Polynomial ℚ) :
    Polynomial.aeval a P ∈ φ.A ∧ φ.val (Polynomial.aeval a P) = Polynomial.aeval (φ.val a) P := by
  induction P using Polynomial.induction_on' with
  | add p p' hp hp' =>
    simp only [map_add]
    exact ⟨add_mem hp.1 hp'.1, by rw [φ.val_add_height_bound_valuation_framework hp.1 hp'.1, hp.2, hp'.2]⟩
  | monomial n c =>
    simp only [Polynomial.aeval_monomial, eq_ratCast]
    exact ⟨mul_mem (hq c) (pow_mem ha n),
      by rw [φ.valuation_val_mul (hq c) (pow_mem ha n), val_rat φ c (hq c), φ.ring_hom_preserves_pow_discriminant_height_main ha]⟩

end Values

section Field

private theorem root_of_int_poly_is_algebraic {K : Type} [Field K] [CharZero K] {μ : MvPolynomial Unit ℤ}
    (hμ : μ ≠ 0) {t : K} (ht : aeval (fun _ => t) μ = 0) : IsAlgebraic ℚ t := by
  have key : (Polynomial.aeval t).comp (uniqueAlgEquiv ℤ Unit).toAlgHom = aeval fun _ : Unit => t :=
    MvPolynomial.algHom_ext fun _ => by simp
  have morphism_evaluation_at_points : IsAlgebraic ℤ t := ⟨uniqueAlgEquiv ℤ Unit μ,
    fun h => hμ ((uniqueAlgEquiv ℤ Unit).injective (h.trans (map_zero _).symm)), by
    rw [← ht, ← key]; rfl⟩
  exact morphism_evaluation_at_points.extendScalars (IsFractionRing.injective ℤ ℚ)

private theorem aeval_minpoly_eq_zero_from_specialization {k K F σ : Type} [Field k] [NumberField k] [Field K]
    [CharZero K] [Field F] [CharZero F] [Algebra k F] (θ : k) (w : σ → K) (x : σ → F)
    (hspec : zero_preserving_map w x) (i : σ) (hx : x i = algebraMap k F θ)
    (halg : IsAlgebraic ℚ (w i)) : Polynomial.aeval (w i) (minpoly ℚ θ) = 0 := by
  have hint : IsIntegral ℚ (w i) := halg.isIntegral
  obtain ⟨b, bm_def, hb⟩ :=
    IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) (minpoly ℚ (w i))
  set h_common_zero := IsLocalization.integerNormalization (nonZeroDivisors ℤ) (minpoly ℚ (w i))
  have h0 : Polynomial.aeval (w i) h_common_zero = 0 :=
    IsLocalization.integerNormalization_aeval_eq_zero _ _ (minpoly.aeval ℚ (w i))
  have hw : aeval w (Polynomial.aeval (X i : MvPolynomial σ ℤ) h_common_zero) = 0 := by
    rw [← Polynomial.aeval_algHom_apply, aeval_X, h0]
  have hF : Polynomial.aeval (algebraMap k F θ) h_common_zero = 0 := by
    have := hspec _ hw
    rwa [← Polynomial.aeval_algHom_apply, aeval_X, hx] at this
  have hQ : Polynomial.aeval (algebraMap k F θ) (minpoly ℚ (w i)) = 0 := by
    have h1 : Polynomial.aeval (algebraMap k F θ) (h_common_zero.map (algebraMap ℤ ℚ)) = 0 := by
      rwa [Polynomial.aeval_map_algebraMap]
    rw [hb] at h1
    have corollary_Q : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (nonZeroDivisors.ne_zero bm_def)
    rw [← IsScalarTower.algebraMap_smul ℚ b, map_smul, smul_eq_zero] at h1
    exact h1.resolve_left corollary_Q
  have h_siegel_exists : Polynomial.aeval θ (minpoly ℚ (w i)) = 0 := by
    apply (algebraMap k F).injective
    rw [map_zero, ← Polynomial.aeval_algebraMap_apply]
    exact hQ
  rw [← minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hint) h_siegel_exists (minpoly.monic hint)]
  exact minpoly.aeval ℚ (w i)

private theorem algebra_adjoin_extension {k K : Type} [Field k] [NumberField k] [Field K] [CharZero K] {θ : k}
    (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) {t : K} (ht : Polynomial.aeval t (minpoly ℚ θ) = 0) :
    ∃ ψ : k →ₐ[ℚ] K, ψ θ = t := by
  have hint : IsIntegral ℚ θ := Algebra.IsIntegral.isIntegral θ
  let pb := IntermediateField.adjoin.powerBasis hint
  have hgen : minpoly ℚ pb.gen = minpoly ℚ θ := by simp [pb, IntermediateField.minpoly_gen]
  let e : k ≃ₐ[ℚ] IntermediateField.adjoin ℚ {θ} :=
    IntermediateField.topEquiv.symm.trans (IntermediateField.equivOfEq hθ.symm)
  have ht' : Polynomial.aeval t (minpoly ℚ pb.gen) = 0 := by rw [hgen]; exact ht
  refine ⟨(pb.lift t ht').comp e.toAlgHom, ?_⟩
  have he : e θ = pb.gen := Subtype.ext rfl
  change pb.lift t ht' (e θ) = t
  rw [he, PowerBasis.lift_gen]

private theorem jacobian_determinant_nonzero_extension_existence_and_growth_bounds {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K]
    {T : Finset ι} {ρ : ι → MvPolynomial ι ℤ} {w : ι → K} (h : jacobian_nondegeneracy_algebraic_independence_bounding T ρ w) :
    (Matrix.of fun i j : {l // l ∉ T} => aeval w (pderiv (j : ι) (ρ i))).det ≠ 0 := by
  intro det_bound_divisibility
  obtain ⟨v, frame_derivative_formula, h_eval_property⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr det_bound_divisibility
  let V : ι → K := fun l => if hl : l ∈ T then 0 else v ⟨l, hl⟩
  have hV : V = 0 := by
    refine h.2 V (fun l hl => by simp [V, hl]) fun i hi => ?_
    have hi' := congrFun h_eval_property ⟨i, hi⟩
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at hi'
    rw [← hi', ← Fintype.sum_subtype_add_sum_subtype (· ∈ T)]
    rw [Finset.sum_eq_zero (fun l _ => by simp [V, l.2]), zero_add]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp [V, l.2, mul_comm]
  apply frame_derivative_formula
  funext j
  simpa [V, j.2] using congrFun hV j.1

end Field

theorem main_growth_lemma {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (h_closed_bound : has_nat_size.entropy_admissibility G)
    (hlift : Field.existence_field_extension_field_extension_transfer) (hgen : Field.transfer_property_field_extension_transfer) (htan : Field.field_jacobian_criterion)
    (h_point_eq : Field.field_nonvanishing_polynomial G) {g : ℕ} {k : Type} [Field k] [NumberField k] {θ : k}
    (hθ : IntermediateField.adjoin ℚ {θ} = ⊤)
    (hμ : ∃ μ : MvPolynomial Unit ℤ, μ ≠ 0 ∧ bounded_height_number_field_structure g μ ∧ aeval (fun _ => θ) μ = 0)
    (hr : r + 1 ≤ g) {ι : Type} (ρ : ι → MvPolynomial (Fin (r + 1)) k) (deg : ι → ℕ)
    (hρ : ∀ i, (ρ i).IsHomogeneous (deg i)) (h_rho_le_q : ∀ i, ∃ q, bounded_height_number_field_structure g q ∧ eval_poly_ring_hom θ q = ρ i)
    (qs : MvPolynomial (Option (Fin (r + 1))) ℤ) (hq : bounded_height_number_field_structure g qs) {e : ℕ} (he : e ≤ g)
    {F : Type} [Field F] [NumberField F] [Algebra k F] (z : Fin (r + 1) → F)
    (hz : ∀ i, aeval z (ρ i) = 0) (o : Fin (r + 1)) (ho : z o ≠ 0) (B : Finset (Fin (r + 1)))
    (hB : ∀ b, b ∈ B ↔ z b ≠ 0) :
    ∃ μ' : MvPolynomial Unit ℤ, bounded_height_number_field_structure (G g) μ' ∧ aeval (fun _ => θ) μ' = 0 ∧
      Nonempty (approximation_data_structure_extension_existence_and_growth_bounds G θ ρ μ' qs e z o B (G g)) := by
  classical
  have hnorm : has_nat_size.polynomial_restriction_existence G := h_closed_bound.norm
  have h_jacobian_val_bounds : has_nat_size.unramified_condition G := h_closed_bound.etale_composition_result
  have w_div_nonzero : ∀ b ∈ B, z b / z o ≠ 0 := fun b hb => div_ne_zero ((hB b).1 hb) ho
  obtain ⟨μ', derivative_nonvanishing_2, h_nonzero_poly, jacobian_nondegenerate, homogeneous_poly_eval_bound_galois_valuation_analytic_structure, hcard⟩ := main_degree_bound_theorem_extension_existence_and_growth_bounds (B := B) hG hμ qs hq he hr
    (fun l => z l / z o) o (div_self ho) w_div_nonzero
  refine ⟨μ', derivative_nonvanishing_2, h_nonzero_poly, ?_⟩
  obtain ⟨S⟩ := extension_existence_extension_existence_and_growth_bounds (iterate_sixteen G) hlift hgen htan h_jacobian_val_bounds jacobian_nondegenerate homogeneous_poly_eval_bound_galois_valuation_analytic_structure hcard
  set x : variable_index_type_extension_existence_and_growth_bounds r B → F := eval_scaled_polynomial_at_ratios θ qs e z o with hx
  have hrel : ∀ i ∉ linear_vars_excluding (B := B) o, aeval S.w (system_polynomials_extension_existence_and_growth_bounds μ' qs e o i) = 0 := fun i hi => by
    rw [← S.keep i hi]
    exact S.rel i fun h => hi (S.sub h)
  have theta_series_linear : (variable_index_type_extension_existence_and_growth_bounds.root_element : variable_index_type_extension_existence_and_growth_bounds r B) ∉ linear_vars_excluding (B := B) o := by
    simp [linear_vars_excluding, variable_index_type_extension_existence_and_growth_bounds.root_element, variable_index_type_extension_existence_and_growth_bounds.mv_polynomial_var_image]
  have nonzero_poly_exists : μ' ≠ 0 := by
    rintro rfl
    exact jacobian_determinant_nonzero_extension_existence_and_growth_bounds jacobian_nondegenerate
      (Matrix.det_eq_zero_of_row_eq_zero ⟨variable_index_type_extension_existence_and_growth_bounds.root_element, theta_series_linear⟩ fun j => by
        simp [system_polynomials_extension_existence_and_growth_bounds, variable_index_type_extension_existence_and_growth_bounds.root_element])
  have h_theta_prop : IsAlgebraic ℚ (S.w variable_index_type_extension_existence_and_growth_bounds.root_element) := root_of_int_poly_is_algebraic nonzero_poly_exists (by
    simpa [system_polynomials_extension_existence_and_growth_bounds, variable_index_type_extension_existence_and_growth_bounds.root_element, aeval_rename, Function.comp_def] using hrel _ theta_series_linear)
  obtain ⟨ψ, hψ⟩ := algebra_adjoin_extension (K := S.K) hθ
    (aeval_minpoly_eq_zero_from_specialization θ S.w x S.spec variable_index_type_extension_existence_and_growth_bounds.root_element rfl h_theta_prop)
  let _ : Algebra k S.K := ψ.toRingHom.toAlgebra
  have h_gen_4 : algebraMap k S.K θ = S.w variable_index_type_extension_existence_and_growth_bounds.root_element := hψ
  have hwB : ∀ b : B, S.w (variable_index_type_extension_existence_and_growth_bounds.mv_polynomial_var_image b) ≠ 0 := fun b h0 => by
    have := S.spec (X (variable_index_type_extension_existence_and_growth_bounds.mv_polynomial_var_image b)) (by simpa using h0)
    simp only [aeval_X] at this
    exact w_div_nonzero b b.2 this
  have hquot : ∀ l (b : B),
      S.w (variable_index_type_extension_existence_and_growth_bounds.derivation_quotient_rule_derivation_quotient_extension l b) = S.w (variable_index_type_extension_existence_and_growth_bounds.mv_polynomial_var_image l) / S.w (variable_index_type_extension_existence_and_growth_bounds.mv_polynomial_var_image b) := fun l b => by
    have h := hrel (variable_index_type_extension_existence_and_growth_bounds.derivation_quotient_rule_derivation_quotient_extension l b) (by simp [linear_vars_excluding, variable_index_type_extension_existence_and_growth_bounds.derivation_quotient_rule_derivation_quotient_extension, variable_index_type_extension_existence_and_growth_bounds.mv_polynomial_var_image])
    simp only [system_polynomials_extension_existence_and_growth_bounds, variable_index_type_extension_existence_and_growth_bounds.derivation_quotient_rule_derivation_quotient_extension, map_sub, map_mul, aeval_X, sub_eq_zero] at h
    exact eq_div_of_mul_eq (hwB b) h
  have hshift : ∀ l (b : B), S.w (variable_index_type_extension_existence_and_growth_bounds.shift l b) = 1 + S.w (variable_index_type_extension_existence_and_growth_bounds.derivation_quotient_rule_derivation_quotient_extension l b) := fun l b => by
    have h := hrel (variable_index_type_extension_existence_and_growth_bounds.shift l b) (by simp [linear_vars_excluding, variable_index_type_extension_existence_and_growth_bounds.shift, variable_index_type_extension_existence_and_growth_bounds.mv_polynomial_var_image])
    simp only [system_polynomials_extension_existence_and_growth_bounds, variable_index_type_extension_existence_and_growth_bounds.shift, variable_index_type_extension_existence_and_growth_bounds.derivation_quotient_rule_derivation_quotient_extension, map_sub, map_one, aeval_X] at h
    simp only [variable_index_type_extension_existence_and_growth_bounds.shift, variable_index_type_extension_existence_and_growth_bounds.derivation_quotient_rule_derivation_quotient_extension]
    linear_combination h
  have gauss_valuation_on_polynomials : ∀ b : B,
      S.w (variable_index_type_extension_existence_and_growth_bounds.variable_index_exponent b) = aeval S.w (rename_to_expanded_vars_extension_existence_and_growth_bounds qs) / S.w (variable_index_type_extension_existence_and_growth_bounds.mv_polynomial_var_image b) ^ e := fun b => by
    have h := hrel (variable_index_type_extension_existence_and_growth_bounds.variable_index_exponent b) (by simp [linear_vars_excluding, variable_index_type_extension_existence_and_growth_bounds.variable_index_exponent, variable_index_type_extension_existence_and_growth_bounds.mv_polynomial_var_image])
    simp only [system_polynomials_extension_existence_and_growth_bounds, variable_index_type_extension_existence_and_growth_bounds.variable_index_exponent, map_sub, map_mul, map_pow, aeval_X, sub_eq_zero] at h
    exact eq_div_of_mul_eq (pow_ne_zero _ (hwB b)) h
  have house_one_le_one_house_function_and_theta_polynomials : S.w (variable_index_type_extension_existence_and_growth_bounds.mv_polynomial_var_image o) = 1 := by
    have h := hrel (variable_index_type_extension_existence_and_growth_bounds.mv_polynomial_var_image o) (by simp [linear_vars_excluding, variable_index_type_extension_existence_and_growth_bounds.mv_polynomial_var_image])
    simpa [system_polynomials_extension_existence_and_growth_bounds, variable_index_type_extension_existence_and_growth_bounds.mv_polynomial_var_image, sub_eq_zero] using h
  have hadj : IntermediateField.adjoin k (Set.range fun l => S.w (variable_index_type_extension_existence_and_growth_bounds.mv_polynomial_var_image l)) = ⊤ := by
    set L := IntermediateField.adjoin k (Set.range fun l => S.w (variable_index_type_extension_existence_and_growth_bounds.mv_polynomial_var_image l))
    have hypothesis_name : ∀ l, S.w (variable_index_type_extension_existence_and_growth_bounds.mv_polynomial_var_image l) ∈ L := fun l =>
      IntermediateField.subset_adjoin k _ ⟨l, rfl⟩
    have coeff_mul_hull : S.w variable_index_type_extension_existence_and_growth_bounds.root_element ∈ L := h_gen_4 ▸ L.algebraMap_mem θ
    have hmem : ∀ i, S.w i ∈ L := by
      rintro (⟨⟩ | l | ⟨l, b⟩ | ⟨l, b⟩ | b)
      · exact coeff_mul_hull
      · exact hypothesis_name l
      · exact (hquot l b).symm ▸ div_mem (hypothesis_name l) (hypothesis_name b)
      · exact (hshift l b).symm ▸ (hquot l b).symm ▸
          add_mem (one_mem L) (div_mem (hypothesis_name l) (hypothesis_name b))
      · refine (gauss_valuation_on_polynomials b).symm ▸ div_mem ?_ (pow_mem (hypothesis_name b) e)
        rw [aeval_rename_commutes_extension_existence_and_growth_bounds]
        exact eval₂_mem (f := algebraMap ℤ S.K)
          (fun _ _ => by rw [eq_intCast]; exact intCast_mem L _)
          fun o' => by cases o' <;> simp [coeff_mul_hull, hypothesis_name]
    have hle : gen S.w ≤ L.restrictScalars ℚ :=
      IntermediateField.adjoin_le_iff.mpr (by rintro _ ⟨i, rfl⟩; exact hmem i)
    rw [S.gen_eq_top_2] at hle
    exact eq_top_iff.mpr fun y _ => (IntermediateField.mem_restrictScalars ℚ).mp (hle trivial)
  let Z : number_field_data_structure_derivations_and_power_series_independence k r :=
    { K := S.K, algebra := ψ.toRingHom.toAlgebra, ξ := fun l => S.w (variable_index_type_extension_existence_and_growth_bounds.mv_polynomial_var_image l), o := o,
      one := house_one_le_one_house_function_and_theta_polynomials, adjoin := hadj, n := S.T.card, D := S.D.reindex S.T.equivFin }
  have hinj : Function.Injective
      fun o' : Option (Fin (r + 1)) => o'.elim (variable_index_type_extension_existence_and_growth_bounds.root_element : variable_index_type_extension_existence_and_growth_bounds r B) variable_index_type_extension_existence_and_growth_bounds.mv_polynomial_var_image := by
    rintro (_ | a) (_ | a') h <;> simp_all [variable_index_type_extension_existence_and_growth_bounds.root_element, variable_index_type_extension_existence_and_growth_bounds.mv_polynomial_var_image]
  have h_iterate_le_8 : G^[1 + 3] S.m ≤ iterate_sixteen G S.m := hG.lift_iterate_monotone (by norm_num) le_rfl
  have h_iterate_mono_3 : G^[12 + 3] S.m ≤ iterate_sixteen G S.m := hG.lift_iterate_monotone (by norm_num) le_rfl
  have hgm : g ≤ G^[1 + 1] S.m :=
    (hG.le_iterate_self 1 g).trans (S.main_hypothesis_basic_bounds.trans (hG.le_iterate_self 2 S.m))
  have h_aeval_zero_8 : ∀ i, aeval Z.ξ (ρ i) = 0 := fun i => by
    obtain ⟨q, hqb, h_q_norm_lt_rho⟩ := h_rho_le_q i
    have hζ : aeval x (rename_to_expanded_vars_extension_existence_and_growth_bounds q) = 0 := by
      rw [aeval_rename_commutes_extension_existence_and_growth_bounds]
      have h1 : aeval (fun l => z l / z o) (ρ i) = 0 := by
        have := (hρ i).aeval_homogeneous_scaling_aeval_scaling (z o)⁻¹ z
        simp only [hz i, mul_zero] at this
        simpa [div_eq_inv_mul] using this
      rw [← h_q_norm_lt_rho, aeval_option_map θ q (fun l => z l / z o)] at h1
      exact h1
    have h_c0 := S.system_aeval_vanishing hG 1 h_iterate_le_8 hnorm h_jacobian_val_bounds hgen hcard (rename_to_expanded_vars_extension_existence_and_growth_bounds q)
      ((hqb.rename _).mono hgm) hζ
    rw [aeval_rename_commutes_extension_existence_and_growth_bounds] at h_c0
    change aeval (fun l => S.w (variable_index_type_extension_existence_and_growth_bounds.mv_polynomial_var_image l)) (ρ i) = 0
    rw [← h_q_norm_lt_rho, aeval_option_map θ q (fun l => S.w (variable_index_type_extension_existence_and_growth_bounds.mv_polynomial_var_image l)), h_gen_4]
    exact h_c0
  have h_roots : ∀ 𝒢 : Finset Z.K, Field.uniform_measure_bound (G^[12] S.m) (fun t : S.T => S.w t) 𝒢 →
      ∃ φ : bounded_height_framework.V.pointed_stalk_hom Z.K F, Z.valuation_compatibility_condition_derivation_basis_and_jacobian 𝒢 z φ ∧ ∀ i, S.w i ∈ φ.A ∧ φ.val (S.w i) = x i := by
    intro 𝒢 h𝒢
    obtain ⟨φ, h_g_in_a, h_w_ne_zero, bounded_section_degree⟩ :=
      S.chart_hom_existence hG 12 (by norm_num) h_iterate_mono_3 hnorm h_jacobian_val_bounds hgen h_point_eq hcard 𝒢 h𝒢
    refine ⟨φ, ⟨ho, h_g_in_a, fun l => h_w_ne_zero (variable_index_type_extension_existence_and_growth_bounds.mv_polynomial_var_image l), fun c => ?_⟩, h_w_ne_zero⟩
    have htop : Algebra.adjoin ℚ {θ} = ⊤ :=
      (IntermediateField.adjoin_simple_eq_top_iff_of_isAlgebraic
        (Algebra.IsAlgebraic.isAlgebraic θ)).mp hθ
    obtain ⟨P, rfl⟩ : ∃ P : Polynomial ℚ, Polynomial.aeval θ P = c := by
      have hc : c ∈ Algebra.adjoin ℚ {θ} := htop ▸ Algebra.mem_top
      rw [Algebra.adjoin_singleton_eq_range_aeval] at hc
      exact (AlgHom.mem_range _).mp hc
    have psi_not_in_p :
        algebraMap k Z.K (Polynomial.aeval θ P) = Polynomial.aeval (S.w variable_index_type_extension_existence_and_growth_bounds.root_element) P := by
      rw [← hψ]
      exact (Polynomial.aeval_algHom_apply ψ θ P).symm
    rw [psi_not_in_p, ← Polynomial.aeval_algebraMap_apply]
    obtain ⟨theta_le_ssup, aeval_eq_theta⟩ := h_w_ne_zero variable_index_type_extension_existence_and_growth_bounds.root_element
    obtain ⟨shift_span_pair_third, h_matrix_identity⟩ := val_respects_polynomial_eval φ bounded_section_degree theta_le_ssup P
    exact ⟨shift_span_pair_third, h_matrix_identity.trans (by rw [aeval_eq_theta]; rfl)⟩
  exact ⟨⟨Z, rfl, S.T, S.ρ, S.m, S.le, S.main_hypothesis_basic_bounds, S.sub, S.keep, S.etale, S.bounded,
    S.not_bounded_dependence, S.w, fun l => rfl, h_gen_4.symm, S.spec, S.rel, S.indep, S.T.equivFin.symm,
    fun s t => by
      simp only [Z, Basis.reindex_apply]
      rw [S.dual]
      simp [(Equiv.injective _).eq_iff], S.size, h_aeval_zero_8, h_roots⟩⟩

end algebraic_independence_bounding

end valuation_height_bounds_3.derivations_and_power_series_independence
