import Proofs.bivariate_transcendence
import Proofs.splitting_field_axioms

noncomputable section
namespace bounded_height_framework.smooth_proper_integral_curve.admissible_growth
open Polynomial IntermediateField KaehlerDifferential NumberField Height height_bound_conjectures_2 Module
open smooth_proper_integral_curve.extended_curve_data smooth_proper_integral_curve.extended_curve_data.main_theorems_and_valuation_conditions

private theorem finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation.move {F K : Type} [Field F] [Field K] [Algebra F K] {σ : F →+* ℂ} {m M N : ℕ} {s t T d : K}
    (h : finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation σ m M N s t) (hd : d ≠ 0) (finset_product_norm_ratio : D F K t = d • D F K T) : finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation σ m M N (s * d ^ m) T := by
  classical
  obtain ⟨Z, morphism_evaluation_at_points, hs, hχ⟩ := h
  refine ⟨Z.image fun z => (z.1, z.2 * d), Finset.card_image_le.trans morphism_evaluation_at_points, fun w hw => ?_, fun χ => ?_⟩
  · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hw
    exact ⟨by rw [(hs z hz).1, finset_product_norm_ratio, smul_smul], mul_ne_zero (hs z hz).2.1 hd, (hs z hz).2.2⟩
  · obtain ⟨z, hz, le⟩ := hχ χ
    refine ⟨_, Finset.mem_image_of_mem _ hz, le_of_eq_of_le ?_ le⟩
    have := (hs z hz).2.1
    congr 2
    rw [mul_assoc, ← mul_pow]
    congr 2
    field_simp

private theorem borel_springer_main_bound (b : derivation_interpolation_data.main_structure) {F : Type} [Field F] [NumberField F] {C : smooth_proper_integral_curve F} {x : C.pointed_stalk_hom}
    {n m M N κ : ℕ} (hκ : 0 < κ) (line : ∀ (σ : F →+* ℂ) (T s : C.field) (n e : ℕ) (β : Fin n → F) (p : F[X]) (R : ℝ),
      Transcendental F T → F⟮T⟯ = ⊤ → 0 < R → (∀ j, ‖σ (β j)‖ ≤ R) →
      s * (∏ j, (1 - algebraMap F _ (β j) * T)) ^ e = aeval T p → finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation σ m M N s T → ‖σ (p.coeff 0)‖ ≤ κ * R ^ m)
    {y : Fin n → C.X} {U : C.field} {α : Fin n → F} {i j : Fin n} (hα : α j ≠ α i) (hm : 0 < m) (hU : F⟮U⟯ = ⊤)
    (hx : U ∉ stalk_image_subring x.sequence_term) (hy : ∀ l, integral_element_at_point (y l) (U - algebraMap F _ (α l))) :
    height_bound_condition_hahn_series_laurent_diophantine_approximation x (Set.range y) m M N (m * pairwise_difference_log_height α + finrank ℚ F * Real.log κ) := by
  obtain ⟨e, he, frame_derivative_formula, hp, -, ht⟩ := valuation_subring_bijection_existence b C
  intro t s a s' a' par hs hs' fin
  have hW := (e x.sequence_term).2
  have h0 : U - algebraMap F _ (α i) ∉ (e x.sequence_term).1 := fun c => hx ((he _ _).1 (by simpa using add_mem c (hW (α i))))
  have h1 : U - algebraMap F _ (α i) ≠ 0 := fun c => h0 (c ▸ zero_mem _)
  have h_lattice_le_t := not_mem_implies_inverse_valuation_lt_one h0
  have hT : Transcendental F (U - algebraMap F _ (α i))⁻¹ := fun c =>
    ht _ _ (mt (he _ _).2 h0) (IsAlgebraic.inv_iff.1 c)
  have hg : F⟮(U - algebraMap F _ (α i))⁻¹⟯ = ⊤ := adjoin_theta_is_top hU (by
    simpa using add_mem (inv_mem (mem_adjoin_simple_self F (U - algebraMap F _ (α i))⁻¹))
      (_root_.algebraMap_mem _ (α i)))
  have hβ (l) : aeval (U - algebraMap F _ (α i))⁻¹ (1 - .C (α l - α i) * .X : F[X]) =
      (U - algebraMap F _ (α i))⁻¹ * (U - algebraMap F _ (α l)) := by
    simp only [map_sub, map_one, map_mul, aeval_C, aeval_X]; field_simp; ring
  generalize (U - algebraMap F _ (α i))⁻¹ = T at h_lattice_le_t hT hg hβ
  have image_in_domain := (ValuationSubring.valuation_le_one_iff _ _).1 h_lattice_le_t.le
  obtain ⟨inj, -⟩ := (b.transcendental_periodicity_condition_holds F C m).2 T hT
  have lt := (frame_derivative_formula _ _).1 ((par t).2 ⟨1, one_mem _, (mul_one t).symm⟩)
  obtain ⟨d, hd, finset_product_norm_ratio⟩ := nonvanishing_j_bound hg hW image_in_domain ((ValuationSubring.valuation_le_one_iff _ _).1 lt.le)
  obtain ⟨ε, hε⟩ := (hp x).2 d hd
  have ε0 : ε ≠ 0 := by
    rintro rfl
    obtain ⟨c, hc, e_map_i_idempotent⟩ := (par T).1 ((frame_derivative_formula _ _).2 h_lattice_le_t)
    exact valuation_discriminant_nonnegativity hg hW hm inj.1 lt ((he _ _).2 hc) e_map_i_idempotent finset_product_norm_ratio (by simpa using hε)
  have eq (s : C.field) : s • omega_tprod F m (D F _ t) = (s * d ^ m) • omega_tprod F m (D F _ T) := by
    rw [finset_product_norm_ratio, kaehler_differential_smul_height_kahler_differential_bounds, mul_smul]
  have key {s a} (h : periodic_function_structure x (Set.range y) m t s a) : ∃ (p : F[X]) (N : ℕ),
      s * d ^ m * aeval T (den (fun l => α l - α i) ^ N) = aeval T p ∧ p.coeff 0 = a * ε ^ m := by
    obtain ⟨p, N, poly_range_in_domain⟩ := is_special_scaling (g := s * d ^ m) (q := den fun l => α l - α i) hT hg fun W hW threshold_max_approximation_framework => by
      obtain ⟨z, hz⟩ := e.surjective ⟨W, hW⟩
      obtain rfl : (e z).1 = W := congrArg _ hz
      by_cases c : z ∈ Set.range y
      · obtain ⟨l, rfl⟩ := c
        rw [den, ← Finset.prod_erase_mul _ _ (Finset.mem_univ l), map_mul, hβ]
        exact .inr (valuation_mul_lt_one_bivariate_polynomial_evaluation (aeval_fin_bot_in_adjoin hW threshold_max_approximation_framework _) (valuation_mul_lt_one_bivariate_polynomial_evaluation threshold_max_approximation_framework ((frame_derivative_formula _ _).1 (hy l))))
      · have := (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 h.1 z) c
        obtain ⟨c, hc, e_map_i_idempotent⟩ := monomials_span_adjoin hg hW threshold_max_approximation_framework
          (by rwa [show ((e z).1 : Set C.field) = stalk_image_subring z from Set.ext (he z)])
        exact .inl (inj.1 ((eq s).symm.trans e_map_i_idempotent) ▸ hc)
    exact ⟨p, N, poly_range_in_domain, constant_coeff_eq_scalar hW h_lattice_le_t poly_range_in_domain (valuation_approximation_multiplicative hW ((frame_derivative_formula _ _).1 h.2.1) hε m)⟩
  have d0 : d ≠ 0 := by
    rintro rfl
    obtain ⟨c, hc, e_map_i_idempotent⟩ := (par T).1 ((frame_derivative_formula _ _).2 h_lattice_le_t)
    exact valuation_discriminant_nonnegativity hg hW hm inj.1 lt ((he _ _).2 hc) e_map_i_idempotent finset_product_norm_ratio (by simp)
  have kappa_witness : (κ : F) ≠ 0 := Nat.cast_ne_zero.2 hκ.ne'
  have h_kappa_witness : (0 : ℝ) < κ := Nat.cast_pos.2 hκ
  have v_fixes_kappa (v : InfinitePlace F) : v κ = κ := by rw [← v.norm_embedding_eq, map_natCast, Complex.norm_natCast]
  have main := (norm_sum_le_sup (x := fun p : Fin n × Fin n => ε⁻¹ * (α p.1 - α p.2)) (a := fun v => a v / κ) (m := m)
    (fun c => mul_ne_zero (inv_ne_zero ε0) (sub_ne_zero.2 hα) (congrFun c (j, i)))
    (fun v => ⟨div_ne_zero (hs v).1.2.2 kappa_witness, absolute_value_of_a_bound hα ε0 v.1 fun R hR le => ?_⟩)
    (fun v => ⟨(hs' v).1.2.2, absolute_value_of_a_bound hα ε0 v.1 fun R hR le => ?_⟩) fin).trans_eq
    (congrArg _ (logHeight_smul_eq_logHeight _ (inv_ne_zero ε0)))
  · have h2 : ∑ v : InfinitePlace F, v.mult * Real.log (v (a v)) =
        ∑ v : InfinitePlace F, v.mult * Real.log (v (a v / κ)) + finrank ℚ F * Real.log κ := by
      rw [← InfinitePlace.sum_mult_eq, Nat.cast_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [map_div₀, v_fixes_kappa, Real.log_div (InfinitePlace.pos_iff.2 (hs v).1.2.2).ne' h_kappa_witness.ne']
      ring
    rw [h2, add_right_comm]
    exact add_le_add_left main _
  · obtain ⟨p, N', poly_range_in_domain, e0⟩ := key (hs v).1
    have := line v.embedding T _ n N' _ p R hT hg hR (fun l => (v.norm_embedding_eq _).trans_le (le l))
      (by rw [← poly_range_in_domain]; simp [den, map_prod]) (((hs v).2 _ v.mk_embedding).move d0 finset_product_norm_ratio)
    rw [v.norm_embedding_eq, e0] at this
    change v (a v / κ * ε ^ m) ≤ _
    rwa [div_mul_eq_mul_div, map_div₀, v_fixes_kappa, div_le_iff₀' h_kappa_witness]
  · obtain ⟨p, N, poly_range_in_domain, e0⟩ := key (hs' v).1
    rw [← e0]
    exact multilinear_map_adelic_bound hT hg v.add_le hR le poly_range_in_domain inj.1 (by rw [← eq]; exact (hs' v).2)

theorem opaque_implication_chain_hahn_series_laurent_diophantine_approximation : verification_structure_A → polynomial_evaluation_bound_hahn_series_laurent_diophantine_approximation → zero_genus_height_bound := by
  intro hK line n hn m M N hm
  have b := hK.tomain_structure
  obtain ⟨c, hc1, hc⟩ := line m M N
  have ne : (⟨1, hn⟩ : Fin n) ≠ ⟨0, two_pos.trans_le hn⟩ := by simp
  refine ⟨Real.log (⌈c⌉₊ : ℕ), fun F E _ _ _ _ _ P σ h g hh => ?_⟩
  obtain ⟨u, f, hf⟩ := ((b.separable_polynomial_pair_statement_theorem F).1 P).1.1 g
  obtain ⟨U, α, e, inj, hU, hx, hy⟩ := monic_splits_has_roots b σ hf
  have le := hh.1 E u f n α hf e
  intro t s a s' a' h1 h2 h3 h4
  rw [σ.divisor] at h2 h3
  refine (borel_springer_main_bound b (κ := ⌈c⌉₊) (Nat.ceil_pos.2 (by linarith)) (fun ρ T s n e β p R ceiling_quotient_formula degree_formula_local_embedding_approximation unit_shift_lemma pair_four_eq_neg_2 pair_five_eq_inv bounded_isotropic_set_cardinality =>
    (hc E _ (b.words' E σ.C).1 ρ T s n e β p R ceiling_quotient_formula degree_formula_local_embedding_approximation unit_shift_lemma pair_four_eq_neg_2 pair_five_eq_inv bounded_isotropic_set_cardinality).trans
      (mul_le_mul_of_nonneg_right (Nat.le_ceil c) (by positivity)))
    (inj.ne ne) hm hU hx hy t s a s' a' h1 h2 h3 h4).trans ?_
  have := mul_le_mul_of_nonneg_left le (Nat.cast_nonneg (α := ℝ) m)
  linarith

end bounded_height_framework.smooth_proper_integral_curve.admissible_growth
