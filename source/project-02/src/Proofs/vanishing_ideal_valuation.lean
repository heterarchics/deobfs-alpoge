import Proofs.aeval_regularity
import Proofs.frame_derivative_root

namespace bounded_height_framework.reduced_basis_valuation.derivation_extension_lattice_reduction.valuation_lattice_point_counting

open bounded_height_framework.reduced_basis_valuation

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem vanishing_ideal_element_valuation [alg_closed_char_zero_with_transcendental_ext k F] (hL : conjecture_bundle_reduced_basis_valuation) {P : valuation_subring_data_reduced_basis_valuation k F} {E : divisor_data k F}
    (hE : ∀ Q, Q ≠ P → E Q = 0) {h : F} (hh : h ∈ bounded_element_submodule k E) {Q : valuation_subring_data_reduced_basis_valuation k F} (hQ : Q ≠ P) :
    Q.upper_tail_sup 0 h := by
  have := (hL.valuation_ring_membership k F E h).mp hh Q
  rwa [hE Q hQ, neg_zero] at this

theorem val_zero_iff_degree_one [alg_closed_char_zero_with_transcendental_ext k F] (hL : conjecture_bundle_reduced_basis_valuation) (Q : valuation_subring_data_reduced_basis_valuation k F) {h : F} (hh : Q.upper_tail_sup 1 h) :
    Q.val h = 0 :=
  Q.val_one_eq hL.valuation_log_index_multiplicative_height_valuation_decompositio hL.multiplicative_to_additive_valuation hL.trivial_on_base hL.val_residue_approx (by simpa using hh)

theorem reduce_valuation_by_algebra_element [alg_closed_char_zero_with_transcendental_ext k F] (hL : conjecture_bundle_reduced_basis_valuation) (Q : valuation_subring_data_reduced_basis_valuation k F) {h : F} {c : k} {m : ℤ}
    (hm : 0 ≤ m) (hh : Q.upper_tail_sup m (h - algebraMap k F c)) : Q.upper_tail_sup 0 h := by
  have e : h = (h - algebraMap k F c) + algebraMap k F c := by ring
  rw [e]
  exact hL.multiplicative_to_additive_valuation k F Q 0 _ _ (Q.val_mono_valuation_algebraic_properties_3 hm hh) (Q.zero_algebraMap hL.trivial_on_base c)

theorem divide_valuation_by_unit [alg_closed_char_zero_with_transcendental_ext k F] (hL : conjecture_bundle_reduced_basis_valuation) (Q : valuation_subring_data_reduced_basis_valuation k F) {z h : F} (hz : Q.to_fin_conversion z = 1) {m : ℤ}
    (hh : Q.upper_tail_sup (m + 1) h) : Q.upper_tail_sup m (h / z) := by
  have norm_nonneg_z : z ≠ 0 := by
    rintro rfl
    rw [Q.valuation_alt_zero_maps_to_zero] at hz
    exact absurd hz (by norm_num)
  have hi : Q.upper_tail_sup (-1) z⁻¹ := Or.inr (by rw [Q.valuation_inv_negates hL.valuation_log_index_multiplicative_height_valuation_decompositio norm_nonneg_z, hz])
  have := Q.field_valuation_mul hL.valuation_log_index_multiplicative_height_valuation_decompositio hh hi
  rw [div_eq_mul_inv]
  simpa using this

theorem existence_of_separating_linear_functional [alg_closed_char_zero_with_transcendental_ext k F] (hL : conjecture_bundle_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation k F) (v : Fin 2 → F) (p : Fin 2 → k)
    (box_extension_bound : (∃ Q : valuation_subring_data_reduced_basis_valuation k F, ∀ i, Q.upper_tail_sup 1 (v i - algebraMap k F (p i))) ∧
      ∀ Q : valuation_subring_data_reduced_basis_valuation k F, (∀ i, Q.upper_tail_sup 1 (v i - algebraMap k F (p i))) →
        (∀ Q' : valuation_subring_data_reduced_basis_valuation k F, (∀ i, Q'.upper_tail_sup 1 (v i - algebraMap k F (p i))) → Q' = Q) →
        ∀ i, Q.upper_tail_sup 2 (v i - algebraMap k F (p i)))
    (hP : ∀ Q : valuation_subring_data_reduced_basis_valuation k F, (∀ i, Q.upper_tail_sup 1 (v i - algebraMap k F (p i))) → Q ≠ P) :
    ∃ (S : Finset (valuation_subring_data_reduced_basis_valuation k F)) (τ : valuation_subring_data_reduced_basis_valuation k F → F),
      (∀ Q ∈ S, ∀ i, Q.upper_tail_sup 1 (v i - algebraMap k F (p i))) ∧ (∀ Q ∈ S, Q.upper_tail_sup 0 (τ Q)) ∧
      ∀ E : divisor_data k F, (∀ Q, Q ≠ P → E Q = 0) → ∃ lam : bounded_element_submodule k E →ₗ[k] k,
        (∀ h : bounded_element_submodule k E, (∃ g : MvPolynomial (Fin 2) k, (h : F) = MvPolynomial.aeval v g) →
          lam h = 0) ∧
        (∀ h : bounded_element_submodule k E, (∀ Q ∈ S, Q.upper_tail_sup 2 (h : F)) → lam h = 0) ∧
        (∀ h : bounded_element_submodule k E, (∀ Q ∈ S, Q.upper_tail_sup 2 ((h : F) - τ Q)) → lam h = 1) := by
  classical
  obtain ⟨⟨Q, hQ⟩, huniq⟩ := box_extension_bound
  have hM := hL.valuation_log_index_multiplicative_height_valuation_decompositio
  have hA := hL.multiplicative_to_additive_valuation
  have hC := hL.trivial_on_base
  have hV := hL.val_residue_approx
  have coefficients_realizable_as_mvpolynomials : ∀ R : valuation_subring_data_reduced_basis_valuation k F, (∀ i, R.upper_tail_sup 1 (v i - algebraMap k F (p i))) →
      ∀ g : MvPolynomial (Fin 2) k, R.val (MvPolynomial.aeval v g) = MvPolynomial.eval p g :=
    fun R hR g => R.val_one_eq hM hA hC hV
      (aeval_eval_difference_regularity hL R v p (fun i => reduce_valuation_by_algebra_element hL R zero_le_one (hR i)) hR g)
  by_cases h2 : ∃ Q' : valuation_subring_data_reduced_basis_valuation k F, (∀ i, Q'.upper_tail_sup 1 (v i - algebraMap k F (p i))) ∧ Q' ≠ Q
  · obtain ⟨Q', hQ', kernel_nonzero⟩ := h2
    refine ⟨{Q, Q'}, fun R => if R = Q then 1 else 0, ?_, ?_, ?_⟩
    · intro R hR
      rcases Finset.mem_insert.mp hR with rfl | hR
      · exact hQ
      · rw [Finset.mem_singleton.mp hR]; exact hQ'
    · intro R _
      show R.upper_tail_sup 0 (if R = Q then (1 : F) else 0)
      split_ifs
      · simpa using R.zero_algebraMap hC 1
      · exact Or.inl rfl
    intro E hE
    have hreg : ∀ R : valuation_subring_data_reduced_basis_valuation k F, (∀ i, R.upper_tail_sup 1 (v i - algebraMap k F (p i))) →
        ∀ h : bounded_element_submodule k E, R.upper_tail_sup 0 (h : F) := fun R hR h => vanishing_ideal_element_valuation hL hE h.2 (hP R hR)
    refine ⟨{ toFun := fun h => Q.val (h : F) - Q'.val (h : F), map_add' := ?_, map_smul' := ?_ },
      ?_, ?_, ?_⟩
    · intro h h'
      simp only [Submodule.coe_add]
      rw [Q.val_add_height_bound_valuation_framework hM hA hC hV (hreg Q hQ h) (hreg Q hQ h'),
        Q'.val_add_height_bound_valuation_framework hM hA hC hV (hreg Q' hQ' h) (hreg Q' hQ' h')]
      ring
    · intro c h
      simp only [Submodule.coe_smul, Algebra.smul_def, RingHom.id_apply]
      rw [Q.valuation_val_mul hM hA hC hV (Q.zero_algebraMap hC c) (hreg Q hQ h),
        Q'.valuation_val_mul hM hA hC hV (Q'.zero_algebraMap hC c) (hreg Q' hQ' h),
        Q.val_algebraMap_eq_id hM hA hC hV, Q'.val_algebraMap_eq_id hM hA hC hV]
      simp only [Algebra.algebraMap_self, RingHom.id_apply]
      ring
    · rintro h ⟨g, hg⟩
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [hg, coefficients_realizable_as_mvpolynomials Q hQ g, coefficients_realizable_as_mvpolynomials Q' hQ' g, sub_self]
    · intro h hh
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [val_zero_iff_degree_one hL Q (Q.val_mono_valuation_algebraic_properties_3 (by norm_num) (hh Q (by simp))),
        val_zero_iff_degree_one hL Q' (Q'.val_mono_valuation_algebraic_properties_3 (by norm_num) (hh Q' (by simp))), sub_self]
    · intro h hh
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      have h1 := hh Q (by simp)
      have h0 := hh Q' (by simp)
      simp only [ite_true] at h1
      simp only [kernel_nonzero, ite_false, sub_zero] at h0
      rw [Q.val_one_eq hM hA hC hV (c := 1) (by simpa using Q.val_mono_valuation_algebraic_properties_3 (by norm_num) h1),
        val_zero_iff_degree_one hL Q' (Q'.val_mono_valuation_algebraic_properties_3 (by norm_num) h0), sub_zero]
  · push Not at h2
    have card_lower_bound_3 := huniq Q hQ h2
    have hz := Q.valuation_uniformizer_val hL.h_val_surjective
    have norm_nonneg_z := Q.valuation_uniformizer_is_nonzero hL.h_val_surjective
    refine ⟨{Q}, fun _ => Q.frame_K_of_other_place, ?_, ?_, ?_⟩
    · intro R hR
      rw [Finset.mem_singleton.mp hR]
      exact hQ
    · intro R hR
      rw [Finset.mem_singleton.mp hR]
      show Q.upper_tail_sup 0 Q.frame_K_of_other_place
      exact Or.inr (by rw [hz]; norm_num)
    intro E hE
    have hreg : ∀ h : bounded_element_submodule k E, Q.upper_tail_sup 0 (h : F) := fun h => vanishing_ideal_element_valuation hL hE h.2 (hP Q hQ)
    have hq : ∀ h : F, Q.upper_tail_sup 0 h → Q.upper_tail_sup 0 ((h - algebraMap k F (Q.val h)) / Q.frame_K_of_other_place) :=
      fun h hh => divide_valuation_by_unit hL Q hz (by simpa using Q.val_residue_exists hV hh)
    let addition_formula_slope : F → k := fun h => Q.val ((h - algebraMap k F (Q.val h)) / Q.frame_K_of_other_place)
    refine ⟨{ toFun := fun h => addition_formula_slope h, map_add' := ?_, map_smul' := ?_ }, ?_, ?_, ?_⟩
    · intro h h'
      simp only [Submodule.coe_add, addition_formula_slope]
      have e : ((h : F) + h' - algebraMap k F (Q.val ((h : F) + h'))) / Q.frame_K_of_other_place =
          ((h : F) - algebraMap k F (Q.val h)) / Q.frame_K_of_other_place +
            ((h' : F) - algebraMap k F (Q.val h')) / Q.frame_K_of_other_place := by
        rw [Q.val_add_height_bound_valuation_framework hM hA hC hV (hreg h) (hreg h'), map_add]
        ring
      rw [e, Q.val_add_height_bound_valuation_framework hM hA hC hV (hq _ (hreg h)) (hq _ (hreg h'))]
    · intro c h
      simp only [Submodule.coe_smul, Algebra.smul_def, RingHom.id_apply, addition_formula_slope]
      have e : (algebraMap k F c * h - algebraMap k F (Q.val (algebraMap k F c * h))) / Q.frame_K_of_other_place =
          algebraMap k F c * (((h : F) - algebraMap k F (Q.val h)) / Q.frame_K_of_other_place) := by
        rw [Q.valuation_val_mul hM hA hC hV (Q.zero_algebraMap hC c) (hreg h), Q.val_algebraMap_eq_id hM hA hC hV, map_mul]
        ring
      rw [e, Q.valuation_val_mul hM hA hC hV (Q.zero_algebraMap hC c) (hq _ (hreg h)), Q.val_algebraMap_eq_id hM hA hC hV]
      simp only [Algebra.algebraMap_self, RingHom.id_apply]
    · rintro h ⟨g, hg⟩
      simp only [LinearMap.coe_mk, AddHom.coe_mk, addition_formula_slope]
      rw [hg, coefficients_realizable_as_mvpolynomials Q hQ g]
      refine val_zero_iff_degree_one hL Q (divide_valuation_by_unit hL Q hz ?_)
      simpa using aeval_eval_difference_regularity hL Q v p (fun i => reduce_valuation_by_algebra_element hL Q zero_le_one (hQ i)) card_lower_bound_3 g
    · intro h hh
      simp only [LinearMap.coe_mk, AddHom.coe_mk, addition_formula_slope]
      have h2' := hh Q (by simp)
      rw [val_zero_iff_degree_one hL Q (Q.val_mono_valuation_algebraic_properties_3 (by norm_num) h2'), map_zero, sub_zero]
      exact val_zero_iff_degree_one hL Q (divide_valuation_by_unit hL Q hz (by simpa using h2'))
    · intro h hh
      simp only [LinearMap.coe_mk, AddHom.coe_mk, addition_formula_slope]
      have h2' := hh Q (by simp)
      have coordinate_satisfies_H : Q.upper_tail_sup 1 Q.frame_K_of_other_place := Or.inr (by rw [hz])
      have h1 : Q.upper_tail_sup 1 (h : F) := by
        have e : (h : F) = ((h : F) - Q.frame_K_of_other_place) + Q.frame_K_of_other_place := by ring
        rw [e]
        exact hA k F Q 1 _ _ (Q.val_mono_valuation_algebraic_properties_3 (by norm_num) h2') coordinate_satisfies_H
      rw [val_zero_iff_degree_one hL Q h1, map_zero, sub_zero]
      apply Q.val_one_eq hM hA hC hV
      have e : (h : F) / Q.frame_K_of_other_place - algebraMap k F 1 = ((h : F) - Q.frame_K_of_other_place) / Q.frame_K_of_other_place := by
        rw [map_one, sub_div, div_self norm_nonneg_z]
      rw [e]
      exact divide_valuation_by_unit hL Q hz (by simpa using h2')

end bounded_height_framework.reduced_basis_valuation.derivation_extension_lattice_reduction.valuation_lattice_point_counting
