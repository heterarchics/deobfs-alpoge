import Proofs.hahn_series_algebra_map
import Proofs.laurent_pole_approximation

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main_3

open MeasureTheory Set Filter Topology Metric Polynomial
open scoped LaurentSeries ENNReal ComplexOrder
open integral_covering_and_lifting discriminant_fiber_algebra
open main_multivariable_approximation (lifting_data_valuation_ring_axioms squared_norm_sum_main_multivariable_approximation)
open integral_covering_and_lifting discriminant_fiber_algebra
open main_multivariable_approximation (lifting_data_valuation_ring_axioms squared_norm_sum_main_multivariable_approximation)

namespace implication_chain_e_holds

def bounded_function_subalgebra (P : Type) : Subalgebra ℂ (P → ℂ) where
  carrier := {f | ∃ M, ∀ p, ‖f p‖ ≤ M}
  mul_mem' := by
    rintro f h ⟨M, hM⟩ ⟨N, hN⟩
    refine ⟨M * N, fun p => ?_⟩
    rw [Pi.mul_apply, norm_mul]
    exact mul_le_mul (hM p) (hN p) (norm_nonneg _) ((norm_nonneg _).trans (hM p))
  add_mem' := by
    rintro f h ⟨M, hM⟩ ⟨N, hN⟩
    exact ⟨M + N, fun p => (norm_add_le _ _).trans (add_le_add (hM p) (hN p))⟩
  algebraMap_mem' := fun c => ⟨‖c‖, fun p => by simp⟩

def transition_coefficient_transition_coefficients {g : ℕ} (C : step_function_structure_matrix_step_filtration_foundations ℂ g) (q l : ℕ) : ℂ := (if l = q then 1 else 0) - (C.f l).coeff (-(q : ℤ))

theorem coeff_shift_identity_transition_coefficients {g : ℕ} (C : step_function_structure_matrix_step_filtration_foundations ℂ g) (a : Fin g) (l : ℕ) (hl : 1 ≤ l) :
    (inv_sq C a).coeff ((l : ℤ) - 1) = transition_coefficient_transition_coefficients C (to_nat_primrec C a) l := by
  obtain ⟨n, rfl⟩ : ∃ n, l = n + 1 := ⟨l - 1, by omega⟩
  have : ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) := by push_cast; ring
  rw [this, inv_sq, HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_mk]
  rfl

theorem transition_sum_vanishes (orbit_separation : conjecture_bundle_reduced_basis_valuation) {g : ℕ} (C : step_function_structure_matrix_step_filtration_foundations ℂ g) (hC : C.good_hypotheses) (y : ℂ⸨X⸩) (hy : y ∈ C.ring)
    (k : ℕ) (hk : ∀ n < -(k : ℤ), y.coeff n = 0) (q : ℕ) :
    ∑ l ∈ Finset.range (k + 1), y.coeff (-(l : ℤ)) * transition_coefficient_transition_coefficients C q l = 0 := by
  have h := (orbit_separation g ℂ C hC).2.1 y hy k hk
  have hq : y.coeff (-(q : ℤ)) =
      ∑ l ∈ Finset.range (k + 1), y.coeff (-(l : ℤ)) * (C.f l).coeff (-(q : ℤ)) := by
    conv_lhs => rw [h]
    rw [HahnSeries.coeff_sum]
    simp [HahnSeries.coeff_smul]
  simp only [transition_coefficient_transition_coefficients, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq', ← hq]
  split_ifs with hq'
  · ring
  · rw [hk (-(q : ℤ)) (by simp at hq'; omega)]
    ring

theorem iso_composition_transitive (h_module_ext : integral_covering_and_lifting.chart_compatibility_under_jacobian) {g : ℕ} {C C' C'' : step_function_structure_matrix_step_filtration_foundations ℂ g} {μ ν : ℂˣ}
    {Φ Ψ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩} (h1 : C.matroid_isomorphism C' μ Φ) (h2 : C'.matroid_isomorphism C'' ν Ψ) :
    C.matroid_isomorphism C'' (μ * ν) (Φ.trans Ψ) := by
  refine ⟨(((h_module_ext ℂ).2 μ).2 Φ h1.1).2.1 ν Ψ h2.1, ?_⟩
  rw [← h2.2, ← h1.2, Subalgebra.map_map]
  rfl

theorem iso_inverse_symm (h_module_ext : integral_covering_and_lifting.chart_compatibility_under_jacobian) {g : ℕ} {C C' : step_function_structure_matrix_step_filtration_foundations ℂ g} {μ : ℂˣ}
    {Φ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩} (h1 : C.matroid_isomorphism C' μ Φ) : C'.matroid_isomorphism C μ⁻¹ Φ.symm := by
  refine ⟨(((h_module_ext ℂ).2 μ).2 Φ h1.1).1, ?_⟩
  rw [← h1.2, Subalgebra.map_map]
  have : ((Φ.symm : ℂ⸨X⸩ →ₐ[ℂ] ℂ⸨X⸩).comp (Φ : ℂ⸨X⸩ →ₐ[ℂ] ℂ⸨X⸩)) = AlgHom.id ℂ ℂ⸨X⸩ :=
    AlgHom.ext fun x => Φ.symm_apply_apply x
  rw [this, Subalgebra.map_id]

theorem hahn_coeff_vanishing (orbit_separation : conjecture_bundle_reduced_basis_valuation) {g : ℕ} (C : step_function_structure_matrix_step_filtration_foundations ℂ g) (hC : C.good_hypotheses) (hE : C.global_zeta_properties)
    (z : ℂ⸨X⸩) (hz : z ∈ C.ring) (k : ℕ) (hk : ∀ n < -(k : ℤ), z.coeff n = 0) (h_alg_map_mem : k ∈ C.cardinality_delta_norm_bounds) :
    z.coeff (-(k : ℤ)) = 0 := by
  have h := (orbit_separation g ℂ C hC).2.1 z hz k hk
  rw [h, HahnSeries.coeff_sum]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [HahnSeries.coeff_smul]
  rcases eq_or_ne j k with rfl | hjk
  · rw [hC.zero j h_alg_map_mem]; simp
  · have hj' : j < k := by simp at hj; omega
    have : (C.f j).coeff (-(k : ℤ)) = C.c j (-(k : ℤ) + j) := by simp [step_function_structure_matrix_step_filtration_foundations.c]
    rw [this, hE j _ (by omega)]; simp

end implication_chain_e_holds

namespace implication_chain_e_holds

theorem index_set_is_image_of_injective_map (h_norm_bound_4 : bundled_prop_structure_with_evaluation_and_reduction) {g : ℕ} (C : step_function_structure_matrix_step_filtration_foundations ℂ g) (hC : C.good_hypotheses) :
    C.cardinality_delta_norm_bounds = Finset.univ.image (to_nat_primrec C) ∧ Function.Injective (to_nat_primrec C) := by
  obtain ⟨-, hmono, hrange⟩ := (h_norm_bound_4 g C hC).2.2.1
  refine ⟨?_, hmono.injective⟩
  ext l
  have := congrArg (l ∈ ·) hrange
  simp only [Set.mem_range, Finset.mem_coe] at this
  simp [this]

theorem index_set_invariant_under_iso (orbit_separation : conjecture_bundle_reduced_basis_valuation) (h_module_ext : integral_covering_and_lifting.chart_compatibility_under_jacobian) {g : ℕ} {C C' E : step_function_structure_matrix_step_filtration_foundations ℂ g} {μ : ℂˣ}
    {Φ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩} (h_proportionality : C.good_hypotheses) (hCe : C.global_zeta_properties) (hiso : C.matroid_isomorphism C' μ Φ)
    (h_eval_eq_15 : E.good_hypotheses) (sorted_enumeration_tail : E.global_zeta_properties) (mv_poly_bounded : E.ring = C'.ring) : E.cardinality_delta_norm_bounds = C.cardinality_delta_norm_bounds := by
  have hsub : C.cardinality_delta_norm_bounds ⊆ E.cardinality_delta_norm_bounds := by
    intro k hk
    by_contra hk'
    have hy : E.f k ∈ C'.ring := mv_poly_bounded ▸ Algebra.subset_adjoin ⟨k, rfl⟩
    rw [← hiso.2] at hy
    obtain ⟨z, hz, hzy⟩ := Subalgebra.mem_map.1 hy
    have hyk : ∀ n < -(k : ℤ), (E.f k).coeff n = 0 := fun n hn => by
      have := sorted_enumeration_tail k (n + k) (by omega)
      simpa [step_function_structure_matrix_step_filtration_foundations.c] using this
    have hch := (((h_module_ext ℂ).2 μ).2 Φ hiso.1).1 (-(k : ℤ)) (E.f k) hyk
    have hzs : Φ.symm (E.f k) = z := by
      rw [← hzy]; exact Φ.symm_apply_apply z
    rw [hzs] at hch
    have h1 : (E.f k).coeff (-(k : ℤ)) = 1 := by
      rw [h_eval_eq_15.valuation_subring_span_decomposition k hk' k hk']; simp
    have h0 := hahn_coeff_vanishing orbit_separation C h_proportionality hCe z hz k hch.1 hk
    rw [hch.2, h1, mul_one] at h0
    exact Units.ne_zero _ h0
  exact (Finset.eq_of_subset_of_card_le hsub (by rw [h_eval_eq_15.card, h_proportionality.card])).symm

theorem coeff_sum_decomposition_transition_coefficients {g : ℕ} (E : step_function_structure_matrix_step_filtration_foundations ℂ g) (h_eval_eq_15 : E.good_hypotheses) (sorted_enumeration_tail : E.global_zeta_properties) (section_map_morphism_pullback : Fin g → ℕ)
    (hG : E.cardinality_delta_norm_bounds = Finset.univ.image section_map_morphism_pullback) (hinj : Function.Injective section_map_morphism_pullback) (k : ℕ) (hk : k ∉ E.cardinality_delta_norm_bounds)
    (F : ℕ → ℂ) : ∑ l ∈ Finset.range (k + 1), (E.f k).coeff (-(l : ℤ)) * F l =
      F k + ∑ b, (E.f k).coeff (-(section_map_morphism_pullback b : ℤ)) * F (section_map_morphism_pullback b) := by
  have h1 : ∀ l ∈ Finset.range (k + 1), (E.f k).coeff (-(l : ℤ)) * F l =
      (if l = k then F l else 0) + (if l ∈ E.cardinality_delta_norm_bounds then (E.f k).coeff (-(l : ℤ)) * F l else 0) := by
    intro l _
    by_cases hl : l ∈ E.cardinality_delta_norm_bounds
    · have : l ≠ k := by rintro rfl; exact hk hl
      simp [hl, this]
    · rw [h_eval_eq_15.valuation_subring_span_decomposition k hk l hl]
      by_cases hlk : l = k
      · subst hlk; simp [hl]
      · simp [hl, hlk]
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib,
    Finset.sum_ite_eq' (Finset.range (k + 1)) k F,
    if_pos (by simp), ← Finset.sum_filter]
  congr 1
  rw [Finset.sum_subset (s₂ := E.cardinality_delta_norm_bounds) (fun l hl => (Finset.mem_filter.1 hl).2)]
  · rw [hG, Finset.sum_image (fun a _ b _ h => hinj h)]
  · intro l hl hl'
    have hlk : k < l := by
      by_contra h
      exact hl' (Finset.mem_filter.2 ⟨by simp; omega, hl⟩)
    have := sorted_enumeration_tail k (-(l : ℤ) + k) (by omega)
    simp only [step_function_structure_matrix_step_filtration_foundations.c] at this
    rw [show -(l : ℤ) + k - k = -(l : ℤ) by ring] at this
    rw [this, zero_mul]

theorem coeff_correction_formula (orbit_separation : conjecture_bundle_reduced_basis_valuation) {g : ℕ} (E C' : step_function_structure_matrix_step_filtration_foundations ℂ g) (h_eval_eq_15 : E.good_hypotheses) (sorted_enumeration_tail : E.global_zeta_properties)
    (hC' : C'.good_hypotheses) (mv_poly_bounded : E.ring = C'.ring) (section_map_morphism_pullback : Fin g → ℕ)
    (hG : E.cardinality_delta_norm_bounds = Finset.univ.image section_map_morphism_pullback) (hinj : Function.Injective section_map_morphism_pullback) (k : ℕ) (hk : k ∉ E.cardinality_delta_norm_bounds)
    (n : ℤ) : (E.f k).coeff n =
      (C'.f k).coeff n + ∑ b, (E.f k).coeff (-(section_map_morphism_pullback b : ℤ)) * (C'.f (section_map_morphism_pullback b)).coeff n := by
  have hy : E.f k ∈ C'.ring := mv_poly_bounded ▸ Algebra.subset_adjoin ⟨k, rfl⟩
  have hyk : ∀ n < -(k : ℤ), (E.f k).coeff n = 0 := fun n hn => by
    have := sorted_enumeration_tail k (n + k) (by omega)
    simpa [step_function_structure_matrix_step_filtration_foundations.c] using this
  have h := (orbit_separation g ℂ C' hC').2.1 _ hy k hyk
  conv_lhs => rw [h]
  rw [HahnSeries.coeff_sum]
  simp only [HahnSeries.coeff_smul, smul_eq_mul]
  exact coeff_sum_decomposition_transition_coefficients E h_eval_eq_15 sorted_enumeration_tail section_map_morphism_pullback hG hinj k hk _

theorem transition_coefficient_orthogonality (orbit_separation : conjecture_bundle_reduced_basis_valuation) {g : ℕ} (E C' : step_function_structure_matrix_step_filtration_foundations ℂ g) (h_eval_eq_15 : E.good_hypotheses) (sorted_enumeration_tail : E.global_zeta_properties)
    (hC' : C'.good_hypotheses) (mv_poly_bounded : E.ring = C'.ring) (section_map_morphism_pullback : Fin g → ℕ)
    (hG : E.cardinality_delta_norm_bounds = Finset.univ.image section_map_morphism_pullback) (hinj : Function.Injective section_map_morphism_pullback) (k : ℕ) (hk : k ∉ E.cardinality_delta_norm_bounds)
    (q : ℕ) : transition_coefficient_transition_coefficients C' q k + ∑ b, (E.f k).coeff (-(section_map_morphism_pullback b : ℤ)) * transition_coefficient_transition_coefficients C' q (section_map_morphism_pullback b) = 0 := by
  have hy : E.f k ∈ C'.ring := mv_poly_bounded ▸ Algebra.subset_adjoin ⟨k, rfl⟩
  have hyk : ∀ n < -(k : ℤ), (E.f k).coeff n = 0 := fun n hn => by
    have := sorted_enumeration_tail k (n + k) (by omega)
    simpa [step_function_structure_matrix_step_filtration_foundations.c] using this
  rw [← coeff_sum_decomposition_transition_coefficients E h_eval_eq_15 sorted_enumeration_tail section_map_morphism_pullback hG hinj k hk]
  exact transition_sum_vanishes orbit_separation C' hC' _ hy k hyk q

theorem det_ne_zero_2 (orbit_separation : conjecture_bundle_reduced_basis_valuation) (h_norm_bound_4 : bundled_prop_structure_with_evaluation_and_reduction) {g : ℕ} (E C' : step_function_structure_matrix_step_filtration_foundations ℂ g) (h_eval_eq_15 : E.good_hypotheses)
    (sorted_enumeration_tail : E.global_zeta_properties) (hC' : C'.good_hypotheses) (mv_poly_bounded : E.ring = C'.ring) (section_map_morphism_pullback : Fin g → ℕ)
    (hG : E.cardinality_delta_norm_bounds = Finset.univ.image section_map_morphism_pullback) (hinj : Function.Injective section_map_morphism_pullback) :
    (Matrix.of fun a b : Fin g => transition_coefficient_transition_coefficients C' (to_nat_primrec C' a) (section_map_morphism_pullback b)).det ≠ 0 := by
  intro det_bound_divisibility
  obtain ⟨c, hc0, hcM⟩ := Matrix.exists_vecMul_eq_zero_iff.2 det_bound_divisibility
  set ω : ℕ → ℂ := fun l => ∑ a, c a * transition_coefficient_transition_coefficients C' (to_nat_primrec C' a) l with hω
  have omega_section_zero : ∀ b, ω (section_map_morphism_pullback b) = 0 := fun b => by
    have := congrFun hcM b
    simpa [Matrix.vecMul, dotProduct, hω] using this
  have h_orthogonal_nilpotent : ∀ l, ω l = 0 := by
    intro l
    by_cases hl : l ∈ E.cardinality_delta_norm_bounds
    · rw [hG] at hl
      obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hl
      exact omega_section_zero b
    · have h := fun a => transition_coefficient_orthogonality orbit_separation E C' h_eval_eq_15 sorted_enumeration_tail hC' mv_poly_bounded section_map_morphism_pullback hG hinj l hl (to_nat_primrec C' a)
      have hsum : ∑ a, c a * (transition_coefficient_transition_coefficients C' (to_nat_primrec C' a) l +
          ∑ b, (E.f l).coeff (-(section_map_morphism_pullback b : ℤ)) * transition_coefficient_transition_coefficients C' (to_nat_primrec C' a) (section_map_morphism_pullback b)) = 0 := by
        simp [h]
      rw [show (∑ a, c a * (transition_coefficient_transition_coefficients C' (to_nat_primrec C' a) l +
          ∑ b, (E.f l).coeff (-(section_map_morphism_pullback b : ℤ)) * transition_coefficient_transition_coefficients C' (to_nat_primrec C' a) (section_map_morphism_pullback b))) =
          ω l + ∑ b, (E.f l).coeff (-(section_map_morphism_pullback b : ℤ)) * ω (section_map_morphism_pullback b) by
        simp only [hω, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring] at hsum
      simpa [omega_section_zero] using hsum
  apply hc0
  funext a'
  have sieve_nonzero_cond : to_nat_primrec C' a' ∈ C'.cardinality_delta_norm_bounds := by
    rw [(index_set_is_image_of_injective_map h_norm_bound_4 C' hC').1]; simp
  have := h_orthogonal_nilpotent (to_nat_primrec C' a')
  simp only [hω, transition_coefficient_transition_coefficients, hC'.zero _ sieve_nonzero_cond, HahnSeries.coeff_zero, sub_zero] at this
  have coeff_zero_injective := (index_set_is_image_of_injective_map h_norm_bound_4 C' hC').2
  simpa [coeff_zero_injective.eq_iff, eq_comm] using this

end implication_chain_e_holds

namespace implication_chain_e_holds

open scoped Matrix

theorem evaluation_2 (orbit_separation : conjecture_bundle_reduced_basis_valuation) (h_norm_bound_4 : bundled_prop_structure_with_evaluation_and_reduction) (h_module_ext : integral_covering_and_lifting.chart_compatibility_under_jacobian) (h_remainder_17 : automorphism_extension_field)
    (h_alg_indep_basis : ring_span_characterization) {g : ℕ} {C C' : step_function_structure_matrix_step_filtration_foundations ℂ g} {μ : ℂˣ} {Φ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩}
    (h_proportionality : C.good_hypotheses) (hCe : C.global_zeta_properties) (hiso : C.matroid_isomorphism C' μ Φ) (orbit_separation_bound : C'.good_hypotheses)
    (q section_map_morphism_pullback : Fin g → ℕ) (G : Finset ℕ) (hq : to_nat_primrec C' = q) (hp : to_nat_primrec C = section_map_morphism_pullback) (const_fn_bound : C.cardinality_delta_norm_bounds = G) :
    ∃ det_bound_divisibility : (Matrix.of fun a b : Fin g => transition_coefficient_transition_coefficients C' (q a) (section_map_morphism_pullback b)).det ≠ 0,
      ∃ (E : step_function_structure_matrix_step_filtration_foundations ℂ g) (Ψ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩), E.good_hypotheses ∧ E.global_zeta_properties ∧ E.cardinality_delta_norm_bounds = G ∧
        C.matroid_isomorphism E (μ * Units.mk0 _ det_bound_divisibility) Ψ ∧ (∀ k w, k ∈ G → E.c k w = 0) ∧
        (∀ k w, w < 0 → E.c k w = 0) ∧ (∀ k, k ∉ G → E.c k 0 = 1) ∧
        ∀ k (n : ℕ), k ∉ G → E.c k ((n + 1 : ℕ) : ℤ) =
          (Matrix.of fun a b : Fin g => transition_coefficient_transition_coefficients C' (q a) (section_map_morphism_pullback b)).det ^ (n + 1) *
            C'.c k ((n + 1 : ℕ) : ℤ) -
          (Matrix.of fun a b : Fin g => transition_coefficient_transition_coefficients C' (q a) (section_map_morphism_pullback b)).det ^ n *
            ∑ b, ((Matrix.of fun a b : Fin g => transition_coefficient_transition_coefficients C' (q a) (section_map_morphism_pullback b)).adjugate *ᵥ
              fun a => transition_coefficient_transition_coefficients C' (q a) k) b * (C'.f (section_map_morphism_pullback b)).coeff (((n + 1 : ℕ) : ℤ) - k) := by
  subst hq hp const_fn_bound
  obtain ⟨schwarz_lemma_monotonicity, h_monotonicity, schwarz_cond, h_last_component_22⟩ := (h_remainder_17 ℂ g C' 1 orbit_separation_bound).2.1 AlgEquiv.refl (h_module_ext ℂ).1
  have mv_poly_bounded : schwarz_lemma_monotonicity.ring = C'.ring := by
    rw [← h_last_component_22.2]
    have : ((AlgEquiv.refl : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩) : ℂ⸨X⸩ →ₐ[ℂ] ℂ⸨X⸩) = AlgHom.id ℂ _ :=
      AlgHom.ext fun _ => rfl
    rw [this, Subalgebra.map_id]
  have hr_intro := index_set_invariant_under_iso orbit_separation h_module_ext h_proportionality hCe hiso h_monotonicity schwarz_cond mv_poly_bounded
  obtain ⟨coeff_zero_ne, hinj⟩ := index_set_is_image_of_injective_map h_norm_bound_4 C h_proportionality
  have hG : schwarz_lemma_monotonicity.cardinality_delta_norm_bounds = Finset.univ.image (to_nat_primrec C) := hr_intro.trans coeff_zero_ne
  have det_bound_divisibility := det_ne_zero_2 orbit_separation h_norm_bound_4 schwarz_lemma_monotonicity C' h_monotonicity schwarz_cond orbit_separation_bound mv_poly_bounded (to_nat_primrec C) hG hinj
  set M := Matrix.of fun a b : Fin g => transition_coefficient_transition_coefficients C' (to_nat_primrec C' a) (to_nat_primrec C b) with matrix_def_proof
  obtain ⟨E, h_embedding_lift, h_eval_eq_15, eval2_homogeneous_scaling_compatible_embedding_lifting, h_is_iso_5, -, -, -, hex⟩ := (h_alg_indep_basis ℂ g schwarz_lemma_monotonicity h_monotonicity).2.2.2.2.1 (Units.mk0 _ det_bound_divisibility)
  have h_iso_transitive := iso_composition_transitive h_module_ext (iso_composition_transitive h_module_ext hiso h_last_component_22) h_is_iso_5
  rw [mul_one] at h_iso_transitive
  refine ⟨det_bound_divisibility, E, _, h_eval_eq_15, hex schwarz_cond, eval2_homogeneous_scaling_compatible_embedding_lifting.1.trans hr_intro, h_iso_transitive, ?_, ?_, ?_, ?_⟩
  · intro k w hk
    rw [eval2_homogeneous_scaling_compatible_embedding_lifting.2, step_function_structure_matrix_step_filtration_foundations.c, h_monotonicity.zero k (hr_intro ▸ hk)]
    simp
  · intro k w hw
    rw [eval2_homogeneous_scaling_compatible_embedding_lifting.2, schwarz_cond k w hw, mul_zero]
  · intro k hk
    rw [eval2_homogeneous_scaling_compatible_embedding_lifting.2, step_function_structure_matrix_step_filtration_foundations.c]
    have := h_monotonicity.valuation_subring_span_decomposition k (hr_intro ▸ hk) k (hr_intro ▸ hk)
    simp only [zero_sub, zpow_zero, Units.val_one, one_mul]
    rw [this, if_pos rfl]
  · intro k n hk
    have transition_matrix_existence : k ∉ schwarz_lemma_monotonicity.cardinality_delta_norm_bounds := hr_intro ▸ hk
    set x : Fin g → ℂ := fun b => (schwarz_lemma_monotonicity.f k).coeff (-(to_nat_primrec C b : ℤ)) with hx
    set u : Fin g → ℂ := fun a => transition_coefficient_transition_coefficients C' (to_nat_primrec C' a) k with hu
    have h_eval_eq_zero : M *ᵥ x = -u := by
      funext a
      have := transition_coefficient_orthogonality orbit_separation schwarz_lemma_monotonicity C' h_monotonicity schwarz_cond orbit_separation_bound mv_poly_bounded (to_nat_primrec C) hG hinj k transition_matrix_existence (to_nat_primrec C' a)
      simp only [Matrix.mulVec, dotProduct, matrix_def_proof, Matrix.of_apply, Pi.neg_apply, hx, hu]
      rw [eq_neg_iff_add_eq_zero, add_comm]
      rw [← this]
      congr 1
      exact Finset.sum_congr rfl fun b _ => mul_comm _ _
    have hdx : M.det • x = -(M.adjugate *ᵥ u) := by
      rw [← Matrix.mulVec_neg, ← h_eval_eq_zero, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
        Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [eval2_homogeneous_scaling_compatible_embedding_lifting.2, step_function_structure_matrix_step_filtration_foundations.c, coeff_correction_formula orbit_separation schwarz_lemma_monotonicity C' h_monotonicity schwarz_cond orbit_separation_bound mv_poly_bounded (to_nat_primrec C) hG hinj k transition_matrix_existence]
    rw [Units.val_zpow_eq_zpow_val, zpow_natCast, Units.val_mk0]
    have hb : ∀ b, M.det * x b = -(M.adjugate *ᵥ u) b := fun b => by
      have := congrFun hdx b
      simpa using this
    rw [mul_add, pow_succ, Finset.mul_sum]
    have hsum : ∀ b ∈ Finset.univ, M.det ^ n * M.det * ((schwarz_lemma_monotonicity.f k).coeff (-(to_nat_primrec C b : ℤ)) *
        (C'.f (to_nat_primrec C b)).coeff (((n + 1 : ℕ) : ℤ) - k)) =
        -(M.det ^ n * ((M.adjugate *ᵥ u) b * (C'.f (to_nat_primrec C b)).coeff (((n + 1 : ℕ) : ℤ) - k))) :=
      fun b _ => by
        have := hb b
        simp only [hx] at this
        linear_combination (M.det ^ n * (C'.f (to_nat_primrec C b)).coeff (((n + 1 : ℕ) : ℤ) - k)) * this
    rw [Finset.sum_congr rfl hsum, Finset.sum_neg_distrib, step_function_structure_matrix_step_filtration_foundations.c, Finset.mul_sum]
    ring

end implication_chain_e_holds

namespace implication_chain_e_holds

open scoped Matrix

theorem index_map_determined_by_index_set {g : ℕ} {C D : step_function_structure_matrix_step_filtration_foundations ℂ g} (h : C.cardinality_delta_norm_bounds = D.cardinality_delta_norm_bounds) : to_nat_primrec C = to_nat_primrec D := by
  funext a
  simp only [to_nat_primrec, h]

theorem wedge_product_as_determinant {g : ℕ} (C' C0 : step_function_structure_matrix_step_filtration_foundations ℂ g) (h : ∀ b, 1 ≤ to_nat_primrec C0 b) :
    reindexed_matrix_det C' C0 = (Matrix.of fun a b : Fin g => transition_coefficient_transition_coefficients C' (to_nat_primrec C' a) (to_nat_primrec C0 b)).det := by
  unfold reindexed_matrix_det
  congr 1
  ext a b
  simp only [Matrix.of_apply]
  exact coeff_shift_identity_transition_coefficients C' a _ (h b)

theorem constant_function_in_set {P : Type} (c : ℂ) : (fun _ : P => c) ∈ bounded_function_subalgebra P := ⟨‖c‖, fun _ => le_rfl⟩

theorem finite_sum_in_algebroid_closure {P ι : Type} (s : Finset ι) (f : ι → P → ℂ) (h : ∀ i ∈ s, f i ∈ bounded_function_subalgebra P) :
    (fun p => ∑ i ∈ s, f i p) ∈ bounded_function_subalgebra P := by
  rw [← Finset.sum_fn]
  exact Subalgebra.sum_mem _ h

theorem finite_prod_in_algebroid_closure {P ι : Type} (s : Finset ι) (f : ι → P → ℂ) (h : ∀ i ∈ s, f i ∈ bounded_function_subalgebra P) :
    (fun p => ∏ i ∈ s, f i p) ∈ bounded_function_subalgebra P := by
  rw [← Finset.prod_fn]
  exact Subalgebra.prod_mem _ h

theorem det_in_algebroid_closure {P n : Type} [Fintype n] [DecidableEq n] (M : P → Matrix n n ℂ)
    (h : ∀ a b, (fun p => M p a b) ∈ bounded_function_subalgebra P) : (fun p => (M p).det) ∈ bounded_function_subalgebra P := by
  simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  exact finite_sum_in_algebroid_closure _ (fun σ p => ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, M p (σ i) i) fun σ _ =>
    (bounded_function_subalgebra P).mul_mem (constant_function_in_set _) (finite_prod_in_algebroid_closure _ (fun i p => M p (σ i) i) fun i _ => h _ _)

theorem adjugate_in_algebroid_closure {P n : Type} [Fintype n] [DecidableEq n] (M : P → Matrix n n ℂ)
    (h : ∀ a b, (fun p => M p a b) ∈ bounded_function_subalgebra P) (i j : n) : (fun p => (M p).adjugate i j) ∈ bounded_function_subalgebra P := by
  simp only [Matrix.adjugate_apply]
  apply det_in_algebroid_closure
  intro a b
  by_cases hab : a = j
  · simp only [Matrix.updateRow_apply, hab, if_true]
    exact constant_function_in_set _
  · simp only [Matrix.updateRow_apply, hab, if_false]
    exact h a b

abbrev tree_truncation_data (ε : ℝ) : Type := {s : ℂ // s ∈ ball (0 : ℂ) ε ∧ s ≠ 0}

end implication_chain_e_holds

theorem implication_chain_e_holds : main_bound_proposal := by
  intro e h_norm_bound_4 g C C' μ j w hg hdisc homogeneous_form_eval_diophantine_approximation_main_2
  have orbit_separation := e.lattice_reduction_axioms
  have h_module_ext := e.jacobian_groupoid_props
  obtain ⟨r, hr, hdiff, weighted_monomial_function⟩ := hdisc
  obtain ⟨ε₁, hε₁, hsub⟩ := Metric.mem_nhdsWithin_iff.1 homogeneous_form_eval_diophantine_approximation_main_2
  set ε := min ε₁ (r / 2) with set_eps
  have hε : 0 < ε := lt_min hε₁ (by linarith)
  have existence_special_eigenvector : ∀ s : ℂ, s ∈ ball (0 : ℂ) ε → s ≠ 0 → (C s).good_hypotheses ∧ (C s).global_zeta_properties ∧ (C s).sub_equiv_mapped_inductive ∧
      (C s).cardinality_delta_norm_bounds = (C 0).cardinality_delta_norm_bounds ∧ ∃ Φ, (C s).matroid_isomorphism (C' s) (μ s) Φ :=
    fun s hs hs0 => hsub ⟨ball_subset_ball (min_le_left _ _) hs, hs0⟩
  have h_lt_cssup : ∀ s ∈ ball (0 : ℂ) ε, s ∈ ball (0 : ℂ) r := fun s hs =>
    ball_subset_ball ((min_le_right _ _).trans (by linarith)) hs
  have ball_subset_closed : ∀ s ∈ ball (0 : ℂ) ε, s ∈ closedBall (0 : ℂ) (r / 2) := fun s hs =>
    ball_subset_closedBall (ball_subset_ball (min_le_right _ _) hs)
  have hs0 : ((ε / 2 : ℝ) : ℂ) ∈ ball (0 : ℂ) ε ∧ ((ε / 2 : ℝ) : ℂ) ≠ 0 := by
    constructor
    · rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
      linarith
    · exact_mod_cast (show (ε / 2 : ℝ) ≠ 0 by positivity)
  set G := (C 0).cardinality_delta_norm_bounds with h_zero
  set q := to_nat_primrec (C' 0) with hq_def
  set section_map_morphism_pullback := to_nat_primrec (C 0) with section_map_def
  have h_section_map_bound : ∀ b, 1 ≤ section_map_morphism_pullback b := by
    obtain ⟨frame_derivative_formula, -, -, hg0, -⟩ := existence_special_eigenvector _ hs0.1 hs0.2
    intro b
    have hmem : to_nat_primrec (C ((ε / 2 : ℝ) : ℂ)) b ∈ (C ((ε / 2 : ℝ) : ℂ)).cardinality_delta_norm_bounds := by
      rw [(implication_chain_e_holds.index_set_is_image_of_injective_map h_norm_bound_4 _ frame_derivative_formula).1]; simp
    rw [implication_chain_e_holds.index_map_determined_by_index_set hg0] at hmem
    exact (frame_derivative_formula.range _ hmem).1
  have h_det_formula : ∀ s ∈ ball (0 : ℂ) r,
      reindexed_matrix_det (C' s) (C 0) =
        (Matrix.of fun a b : Fin g => implication_chain_e_holds.transition_coefficient_transition_coefficients (C' s) (q a) (section_map_morphism_pullback b)).det := by
    intro s hs
    rw [implication_chain_e_holds.wedge_product_as_determinant _ _ h_section_map_bound, implication_chain_e_holds.index_map_determined_by_index_set (weighted_monomial_function s hs).1]
  have h_analytic_at_8 : ∀ a b, AnalyticAt ℂ (fun s => implication_chain_e_holds.transition_coefficient_transition_coefficients (C' s) (q a) (section_map_morphism_pullback b)) 0 := by
    intro a b
    have : (fun s => implication_chain_e_holds.transition_coefficient_transition_coefficients (C' s) (q a) (section_map_morphism_pullback b)) = fun s =>
        (if section_map_morphism_pullback b = q a then (1 : ℂ) else 0) - (C' s).c (section_map_morphism_pullback b) (-(q a : ℤ) + section_map_morphism_pullback b) := by
      funext s; simp [implication_chain_e_holds.transition_coefficient_transition_coefficients, step_function_structure_matrix_step_filtration_foundations.c]
    rw [this]
    exact analyticAt_const.sub ((hdiff _ _).analyticAt (ball_mem_nhds 0 hr))
  have det_analytic : AnalyticAt ℂ
      (fun s =>
        (Matrix.of fun a b : Fin g => implication_chain_e_holds.transition_coefficient_transition_coefficients (C' s) (q a) (section_map_morphism_pullback b)).det) 0 := by
    simp only [Matrix.det_apply, Matrix.of_apply, Units.smul_def, zsmul_eq_mul]
    apply Finset.analyticAt_fun_sum
    intro σ _
    exact analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _ => h_analytic_at_8 _ _)
  refine ⟨det_analytic.congr (Filter.eventually_of_mem (ball_mem_nhds 0 hr)
    fun s hs => (h_det_formula s hs).symm), ?_⟩
  have hcb : ∀ (l : ℕ) (n : ℤ), (fun p : implication_chain_e_holds.tree_truncation_data ε => (C' p.1).c l n) ∈
      implication_chain_e_holds.bounded_function_subalgebra (implication_chain_e_holds.tree_truncation_data ε) := by
    intro l n
    have hcont : ContinuousOn (fun s => (C' s).c l n) (closedBall (0 : ℂ) (r / 2)) :=
      (hdiff l n).continuousOn.mono (closedBall_subset_ball (by linarith))
    obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) (r / 2)).exists_bound_of_continuousOn hcont
    exact ⟨B, fun p => hB p.1 (ball_subset_closed _ p.2.1)⟩
  have hcf : ∀ (l : ℕ) (n : ℤ), (fun p : implication_chain_e_holds.tree_truncation_data ε => ((C' p.1).f l).coeff n) ∈
      implication_chain_e_holds.bounded_function_subalgebra (implication_chain_e_holds.tree_truncation_data ε) := by
    intro l n
    have : (fun p : implication_chain_e_holds.tree_truncation_data ε => ((C' p.1).f l).coeff n) =
        fun p => (C' p.1).c l (n + l) := by
      funext p; simp [step_function_structure_matrix_step_filtration_foundations.c]
    rw [this]
    exact hcb _ _
  have h_bounded_entropy : ∀ (q' l : ℕ),
      (fun p : implication_chain_e_holds.tree_truncation_data ε => implication_chain_e_holds.transition_coefficient_transition_coefficients (C' p.1) q' l) ∈
      implication_chain_e_holds.bounded_function_subalgebra (implication_chain_e_holds.tree_truncation_data ε) := fun q' l =>
    (implication_chain_e_holds.bounded_function_subalgebra _).sub_mem (implication_chain_e_holds.constant_function_in_set _) (hcf _ _)
  have : Nonempty (implication_chain_e_holds.tree_truncation_data ε) := ⟨⟨_, hs0⟩⟩
  have hP : ∀ p : implication_chain_e_holds.tree_truncation_data ε,
      ∃ det_bound_divisibility : (Matrix.of fun a b : Fin g => implication_chain_e_holds.transition_coefficient_transition_coefficients (C' p.1) (q a) (section_map_morphism_pullback b)).det ≠ 0,
      ∃ (E : step_function_structure_matrix_step_filtration_foundations ℂ g) (Ψ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩), E.good_hypotheses ∧ E.global_zeta_properties ∧ E.cardinality_delta_norm_bounds = G ∧
        (C p.1).matroid_isomorphism E (μ p.1 * Units.mk0 _ det_bound_divisibility) Ψ ∧ (∀ k w, k ∈ G → E.c k w = 0) ∧
        (∀ k w, w < 0 → E.c k w = 0) ∧ (∀ k, k ∉ G → E.c k 0 = 1) ∧
        ∀ k (n : ℕ), k ∉ G → E.c k ((n + 1 : ℕ) : ℤ) =
          (Matrix.of fun a b : Fin g => implication_chain_e_holds.transition_coefficient_transition_coefficients (C' p.1) (q a) (section_map_morphism_pullback b)).det ^ (n + 1) *
            (C' p.1).c k ((n + 1 : ℕ) : ℤ) -
          (Matrix.of fun a b : Fin g => implication_chain_e_holds.transition_coefficient_transition_coefficients (C' p.1) (q a) (section_map_morphism_pullback b)).det ^ n *
            ∑ b, ((Matrix.of fun a b : Fin g =>
              implication_chain_e_holds.transition_coefficient_transition_coefficients (C' p.1) (q a) (section_map_morphism_pullback b)).adjugate.mulVec
              fun a => implication_chain_e_holds.transition_coefficient_transition_coefficients (C' p.1) (q a) k) b *
                ((C' p.1).f (section_map_morphism_pullback b)).coeff (((n + 1 : ℕ) : ℤ) - k) := fun p => by
    obtain ⟨h_proportionality, hCe, -, strong_kernel_prop, Φ, hΦ⟩ := existence_special_eigenvector p.1 p.2.1 p.2.2
    exact implication_chain_e_holds.evaluation_2 orbit_separation h_norm_bound_4 h_module_ext e.automorphism_ext_field e.ring_span_char h_proportionality hCe hΦ
      (weighted_monomial_function p.1 (h_lt_cssup _ p.2.1)).2 q section_map_morphism_pullback G (implication_chain_e_holds.index_map_determined_by_index_set (weighted_monomial_function _ (h_lt_cssup _ p.2.1)).1)
      (implication_chain_e_holds.index_map_determined_by_index_set strong_kernel_prop) strong_kernel_prop
  choose det_bound_divisibility E Ψ hE using hP
  have h_matrix_def_2 : ∀ a b, (fun p : implication_chain_e_holds.tree_truncation_data ε =>
      (Matrix.of fun a b : Fin g => implication_chain_e_holds.transition_coefficient_transition_coefficients (C' p.1) (q a) (section_map_morphism_pullback b)) a b) ∈
      implication_chain_e_holds.bounded_function_subalgebra (implication_chain_e_holds.tree_truncation_data ε) := fun a b => h_bounded_entropy _ _
  have hdm := implication_chain_e_holds.det_in_algebroid_closure _ h_matrix_def_2
  have h_bounded_set : ∀ k (w : ℤ),
      (fun p => (E p).c k w) ∈ implication_chain_e_holds.bounded_function_subalgebra (implication_chain_e_holds.tree_truncation_data ε) := by
    intro k w
    by_cases hk : k ∈ G
    · have : (fun p => (E p).c k w) = fun _ => 0 := funext fun p => (hE p).2.2.2.2.1 k w hk
      rw [this]; exact implication_chain_e_holds.constant_function_in_set 0
    rcases lt_trichotomy w 0 with hw | rfl | hw
    · have : (fun p => (E p).c k w) = fun _ => 0 := funext fun p => (hE p).2.2.2.2.2.1 k w hw
      rw [this]; exact implication_chain_e_holds.constant_function_in_set 0
    · have : (fun p => (E p).c k 0) = fun _ => 1 := funext fun p => (hE p).2.2.2.2.2.2.1 k hk
      rw [this]; exact implication_chain_e_holds.constant_function_in_set 1
    · obtain ⟨n, rfl⟩ : ∃ n : ℕ, w = ((n + 1 : ℕ) : ℤ) := ⟨w.toNat - 1, by omega⟩
      have := funext fun p => (hE p).2.2.2.2.2.2.2 k n hk
      rw [this]
      refine (implication_chain_e_holds.bounded_function_subalgebra _).sub_mem ((implication_chain_e_holds.bounded_function_subalgebra _).mul_mem
        ((implication_chain_e_holds.bounded_function_subalgebra _).pow_mem hdm _) (hcb _ _)) ((implication_chain_e_holds.bounded_function_subalgebra _).mul_mem
        ((implication_chain_e_holds.bounded_function_subalgebra _).pow_mem hdm _) (implication_chain_e_holds.finite_sum_in_algebroid_closure _ _ fun b _ =>
          (implication_chain_e_holds.bounded_function_subalgebra _).mul_mem ?_ (hcf _ _)))
      simp only [Matrix.mulVec, dotProduct]
      exact implication_chain_e_holds.finite_sum_in_algebroid_closure _ _ fun a _ => (implication_chain_e_holds.bounded_function_subalgebra _).mul_mem
        (implication_chain_e_holds.adjugate_in_algebroid_closure _ h_matrix_def_2 _ _) (h_bounded_entropy _ _)
  obtain ⟨C₀, h_evaluation_sum, is_unit_preserved_under_ring_map⟩ := e.family g (implication_chain_e_holds.tree_truncation_data ε) (implication_chain_e_holds.bounded_function_subalgebra _) G E
    (fun p => ⟨(hE p).1, (hE p).2.2.1⟩) h_bounded_set
  have unitary_inverse_product : ∀ (D : step_function_structure_matrix_step_filtration_foundations (implication_chain_e_holds.bounded_function_subalgebra (implication_chain_e_holds.tree_truncation_data ε)) g) p k w,
      (D.map ((Pi.evalRingHom (fun _ => ℂ) p).comp (implication_chain_e_holds.bounded_function_subalgebra _).val.toRingHom)).c k w =
        (D.c k w : implication_chain_e_holds.tree_truncation_data ε → ℂ) p := fun _ _ _ _ => rfl
  have h_generalize_c0 : C₀.global_zeta_properties := fun k w hw => by
    apply Subtype.ext
    funext p
    have := (hE p).2.1 k w hw
    rw [← is_unit_preserved_under_ring_map p, unitary_inverse_product] at this
    simpa using this
  have aeval_homogeneous_scaling_span_integrality_transcendence : (small g : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have alg_geom_smooth : IsUnit (small g : implication_chain_e_holds.bounded_function_subalgebra (implication_chain_e_holds.tree_truncation_data ε)) := by
    rw [← map_natCast (algebraMap ℂ (implication_chain_e_holds.bounded_function_subalgebra (implication_chain_e_holds.tree_truncation_data ε)))]
    exact (IsUnit.mk0 _ aeval_homogeneous_scaling_span_integrality_transcendence).map _
  obtain ⟨-, ⟨b, N, ⟨⟨-, norm_times_unit, h_param_bound_5, h_witness_42, h_witness_84, -⟩, h_n_inl, -⟩, -⟩, -⟩ :=
    e.normalForm (implication_chain_e_holds.bounded_function_subalgebra (implication_chain_e_holds.tree_truncation_data ε)) g C₀ hg alg_geom_smooth h_evaluation_sum h_generalize_c0
  obtain ⟨B, hB⟩ : ∃ B, ∀ p, ‖(N.c j w : implication_chain_e_holds.tree_truncation_data ε → ℂ) p‖ ≤ B := (N.c j w).2
  refine ⟨B, ?_⟩
  filter_upwards [Metric.mem_nhdsWithin_iff.2 ⟨ε, hε, subset_rfl⟩] with s hs
  obtain ⟨hs, h_derivation_7⟩ := hs
  have hs0 : s ≠ 0 := h_derivation_7
  set p : implication_chain_e_holds.tree_truncation_data ε := ⟨s, hs, hs0⟩ with poly_map_exists
  rw [h_det_formula s (h_lt_cssup s hs)]
  refine ⟨det_bound_divisibility p, ?_⟩
  set ρ := (Pi.evalRingHom (fun _ => ℂ) p).comp
    (implication_chain_e_holds.bounded_function_subalgebra (implication_chain_e_holds.tree_truncation_data ε)).val.toRingHom
  obtain ⟨Φ', h_phi_exists_3, endomorphism_result⟩ := (((h_module_ext (implication_chain_e_holds.bounded_function_subalgebra (implication_chain_e_holds.tree_truncation_data ε))).2 1).2 h_witness_42
    h_witness_84.1).2.2.1 ℂ ρ
  have hI := ((e.ring_span_char _ g C₀ h_evaluation_sum).2.2.2.2.2.1 ℂ ρ).2.2.2.2 N 1 h_witness_42 Φ' norm_times_unit h_witness_84 h_phi_exists_3 endomorphism_result
  rw [map_one, is_unit_preserved_under_ring_map p] at hI
  obtain ⟨h_block_exists, -, h_blocks_property, -, -⟩ := (e.ring_span_char _ g N norm_times_unit).2.2.2.2.2.1 ℂ ρ
  obtain ⟨h_proportionality, hCe, hc_le_n, strong_kernel_prop, -⟩ := existence_special_eigenvector s hs hs0
  have hchain := implication_chain_e_holds.iso_composition_transitive h_module_ext (hE p).2.2.2.1 hI
  obtain ⟨D, h_disc_bound, h_etale_chart_2, hDs, d_is_integral, -, -, h_clearable_product, h_sigma_eval_sub⟩ :=
    (e.ring_span_char ℂ g (C s) h_proportionality).2.2.2.2.1 (μ s * Units.mk0 _ (det_bound_divisibility p) * 1)
  have h1 := implication_chain_e_holds.iso_composition_transitive h_module_ext (implication_chain_e_holds.iso_inverse_symm h_module_ext d_is_integral) hchain
  rw [inv_mul_cancel] at h1
  have h_g_d_bound : (N.map ρ).cardinality_delta_norm_bounds = D.cardinality_delta_norm_bounds := by
    show N.cardinality_delta_norm_bounds = D.cardinality_delta_norm_bounds
    rw [h_param_bound_5, hDs.1, strong_kernel_prop]
    exact (congrArg step_function_structure_matrix_step_filtration_foundations.cardinality_delta_norm_bounds (is_unit_preserved_under_ring_map p)).trans (hE p).2.2.1
  have h_nonneg_product_9 := ((e.normalForm ℂ g D hg (IsUnit.mk0 _ aeval_homogeneous_scaling_span_integrality_transcendence) h_etale_chart_2 (h_sigma_eval_sub hCe)).2.2 (N.map ρ) _ (h_clearable_product hc_le_n)
    h_block_exists (h_blocks_property h_n_inl) h_g_d_bound h1).1
  have hc := hDs.2 j (w : ℤ)
  rw [← h_nonneg_product_9, unitary_inverse_product] at hc
  have d_pow_d_pos := hB p
  rw [hc] at d_pow_d_pos
  have complex_sign_to_zmod2 : (((μ s * Units.mk0 _ (det_bound_divisibility p) * 1) ^ (w : ℤ) : ℂˣ) : ℂ) =
      ((μ s : ℂ) *
        (Matrix.of fun a b : Fin g => implication_chain_e_holds.transition_coefficient_transition_coefficients (C' s) (q a) (section_map_morphism_pullback b)).det) ^ w := by
    rw [Units.val_zpow_eq_zpow_val, zpow_natCast, Units.val_mul, Units.val_mul, Units.val_one,
      mul_one,
      Units.val_mk0]
  rw [← complex_sign_to_zmod2]
  exact d_pow_d_pos

end bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main_3
