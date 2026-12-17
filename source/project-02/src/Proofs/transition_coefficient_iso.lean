import Proofs.bounded_growth_main_bundle

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.has_nat_size

open Set Filter Topology Metric
open integral_covering_and_lifting (small integrally_closed_curve_properties)
open diophantine_approximation_main_3 (reindexed_matrix_det to_nat_primrec positive_definite_integral_identity)
open integral_covering_and_lifting (small integrally_closed_curve_properties)
open diophantine_approximation_main_3 (reindexed_matrix_det to_nat_primrec positive_definite_integral_identity)

namespace namespace_main_theorem

open integral_covering_and_lifting (step_function_structure_matrix_step_filtration_foundations automorphism_extension_field ring_span_characterization)
open discriminant_fiber_algebra (conjecture_bundle_reduced_basis_valuation)
open diophantine_approximation_main_3 (bundled_prop_structure_with_evaluation_and_reduction inv_sq)
open scoped LaurentSeries Matrix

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


theorem evaluation_2 (orbit_separation : conjecture_bundle_reduced_basis_valuation) (h_norm_bound_4 : bundled_prop_structure_with_evaluation_and_reduction) (h_module_ext : integral_covering_and_lifting.chart_compatibility_under_jacobian) (h_remainder_17 : automorphism_extension_field)
    (h_alg_indep_basis : ring_span_characterization) {g : ℕ} {C C' : step_function_structure_matrix_step_filtration_foundations ℂ g} {μ : ℂˣ} {Φ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩}
    (h_proportionality : C.good_hypotheses) (hCe : C.global_zeta_properties) (hiso : C.matroid_isomorphism C' μ Φ) (orbit_separation_bound : C'.good_hypotheses)
    (q section_map_morphism_pullback : Fin g → ℕ) (G : Finset ℕ) (hq : to_nat_primrec C' = q) (hp : to_nat_primrec C = section_map_morphism_pullback) (const_fn_bound : C.cardinality_delta_norm_bounds = G) :
    ∃ det_bound_divisibility : (Matrix.of fun a b : Fin g => transition_coefficient_transition_coefficients C' (q a) (section_map_morphism_pullback b)).det ≠ 0,
      ∃ (E : step_function_structure_matrix_step_filtration_foundations ℂ g) (Ψ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩), E.good_hypotheses ∧ E.global_zeta_properties ∧ E.cardinality_delta_norm_bounds = G ∧
        C'.matroid_isomorphism E (Units.mk0 _ det_bound_divisibility) Ψ ∧
        (∀ y n, (Ψ y).coeff n = ((Units.mk0 _ det_bound_divisibility ^ n : ℂˣ) : ℂ) * y.coeff n) ∧
        (∀ k w, k ∈ G → E.c k w = 0) ∧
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
  obtain ⟨E, h_embedding_lift, h_eval_eq_15, eval2_homogeneous_scaling_compatible_embedding_lifting, h_is_iso_5, obtain_embedding, -, -, hex⟩ := (h_alg_indep_basis ℂ g schwarz_lemma_monotonicity h_monotonicity).2.2.2.2.1 (Units.mk0 _ det_bound_divisibility)
  have h_iso_transitive := iso_composition_transitive h_module_ext h_last_component_22 h_is_iso_5
  rw [one_mul] at h_iso_transitive
  refine ⟨det_bound_divisibility, E, _, h_eval_eq_15, hex schwarz_cond, eval2_homogeneous_scaling_compatible_embedding_lifting.1.trans hr_intro, h_iso_transitive, fun y n => obtain_embedding y n,
    ?_, ?_, ?_, ?_⟩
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

theorem derivation_action_expansion {R : Type} [CommRing R] (p : ℕ → R) (y : R⸨X⸩) (k : ℕ)
    (hk : ∀ n < -(k : ℤ), y.coeff n = 0) :
    gen_element_of_index_schanuel_main_existence p y = ∑ l ∈ Finset.range (k + 1), y.coeff (-(l : ℤ)) * p l := by
  unfold gen_element_of_index_schanuel_main_existence
  apply finsum_eq_sum_of_support_subset
  intro l hl
  simp only [Function.mem_support] at hl
  simp only [Finset.coe_range, Set.mem_Iio]
  by_contra h
  exact hl (by rw [hk _ (by omega), zero_mul])

theorem laurent_series_bounded_below {R : Type} [CommRing R] (y : R⸨X⸩) :
    ∃ k : ℕ, ∀ n < -(k : ℤ), y.coeff n = 0 :=
  ⟨(-y.order).toNat, fun n hn => HahnSeries.coeff_eq_zero_of_lt_order (by omega)⟩

theorem inverse_series_map_injective {R R' : Type} [CommRing R] [CommRing R'] (ρ : R →+* R') (p : ℕ → R)
    (y : R⸨X⸩) : ρ (gen_element_of_index_schanuel_main_existence p y) = gen_element_of_index_schanuel_main_existence (ρ ∘ p) (y.map ρ) := by
  obtain ⟨k, hk⟩ := laurent_series_bounded_below y
  rw [derivation_action_expansion p y k hk, derivation_action_expansion _ _ k (fun n hn => by simp [hk n hn]), map_sum]
  simp [map_mul]

theorem map_mul' {R R' : Type} [CommRing R] [CommRing R'] (ρ : R →+* R') (x y : R⸨X⸩) :
    (x * y).map ρ = x.map ρ * y.map ρ :=
  HahnSeries.map_mul (ρ : R →ₙ+* R')

theorem invariance_under_scaling {d : ℂˣ} {Ψ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩} (y : ℂ⸨X⸩)
    (hΨ : ∀ n, (Ψ y).coeff n = ((d ^ n : ℂˣ) : ℂ) * y.coeff n) (p : ℕ → ℂ) :
    gen_element_of_index_schanuel_main_existence (fun l => (d : ℂ) ^ l * p l) (Ψ y) = gen_element_of_index_schanuel_main_existence p y := by
  unfold gen_element_of_index_schanuel_main_existence
  refine finsum_congr fun l => ?_
  rw [hΨ, Units.val_zpow_eq_zpow_val, zpow_neg, zpow_natCast]
  have h : (d : ℂ) ^ l ≠ 0 := pow_ne_zero _ d.ne_zero
  rw [show ((d : ℂ) ^ l)⁻¹ * y.coeff (-(l : ℤ)) * ((d : ℂ) ^ l * p l) =
    ((d : ℂ) ^ l)⁻¹ * (d : ℂ) ^ l * (y.coeff (-(l : ℤ)) * p l) by ring, inv_mul_cancel₀ h, one_mul]

theorem isomorphism_transfer_coefficients (hPL : embedding_structure_sieve_bilinear_intersection_axioms) {g : ℕ} {C C' E : step_function_structure_matrix_step_filtration_foundations ℂ g} {μ d : ℂˣ}
    {Φ Ψ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩} (orbit_separation_bound : C'.good_hypotheses) (h_eval_eq_15 : E.good_hypotheses) (hiso : C.matroid_isomorphism C' μ Φ)
    (h_iso_transitive : C'.matroid_isomorphism E d Ψ) (hΨ : ∀ y n, (Ψ y).coeff n = ((d ^ n : ℂˣ) : ℂ) * y.coeff n)
    (p p' : ℕ → ℂ) (hp' : is_cone_point C' p') (hrel : ∀ j, p j = gen_element_of_index_schanuel_main_existence p' (Φ (C.f j))) :
    ∃ q, is_cone_point E q ∧ (∀ j, p j = gen_element_of_index_schanuel_main_existence q ((Φ.trans Ψ) (C.f j))) ∧
      ∀ k, q k = gen_element_of_index_schanuel_main_existence (fun l => (d : ℂ) ^ l * p' l) (E.f k) := by
  have hL := ((hPL ℂ g C' orbit_separation_bound).2 p' hp').2.2.2.2.2 E d Ψ h_eval_eq_15 h_iso_transitive
  obtain ⟨q, ⟨hq, h_q_property⟩, -⟩ := hL.1
  have cubic_diophantine_bound_for_helper_fn := hL.2 q hq h_q_property
  refine ⟨q, hq, fun j => ?_, fun k => ?_⟩
  · rw [hrel j, AlgEquiv.trans_apply]
    apply cubic_diophantine_bound_for_helper_fn
    rw [← hiso.2]
    exact Subalgebra.mem_map.2 ⟨C.f j, Algebra.subset_adjoin ⟨j, rfl⟩, rfl⟩
  · have hk : E.f k ∈ E.ring := Algebra.subset_adjoin ⟨k, rfl⟩
    rw [← h_iso_transitive.2] at hk
    obtain ⟨y, hy, hyk⟩ := Subalgebra.mem_map.1 hk
    have h_psi_y_eq : Ψ y = E.f k := hyk
    have h1 : q k = gen_element_of_index_schanuel_main_existence q (E.f k) := (((hPL ℂ g E h_eval_eq_15).2 q hq).2.1 k).symm
    rw [h1, ← h_psi_y_eq, ← cubic_diophantine_bound_for_helper_fn y hy, invariance_under_scaling y (hΨ y)]

theorem pointwise_to_subalgebra_coefficient {P : Type} {g : ℕ} (S : Subalgebra ℂ (P → ℂ)) (C₀ : step_function_structure_matrix_step_filtration_foundations S g) (q : ℕ → S)
    (qp : P → ℕ → ℂ)
    (hp : ∀ x, is_cone_point (C₀.map ((Pi.evalRingHom (fun _ => ℂ) x).comp S.val.toRingHom)) (qp x))
    (hq : ∀ x l, (q l : P → ℂ) x = qp x l) : is_cone_point C₀ q := by
  refine ⟨?_, fun l hl => ?_, fun a b => ?_⟩
  · apply Subtype.ext; funext x
    rw [hq]; exact (hp x).1
  · apply Subtype.ext; funext x
    rw [hq]; exact (hp x).2.1 l hl
  · apply Subtype.ext; funext x
    have h := (hp x).2.2 a b
    set ρ := (Pi.evalRingHom (fun _ => ℂ) x).comp S.val.toRingHom with hρ
    have h_rho_le_q : (ρ ∘ q) = qp x := funext fun l => hq x l
    show (q a : P → ℂ) x * (q b : P → ℂ) x = ρ (gen_element_of_index_schanuel_main_existence q (C₀.f a * C₀.f b))
    rw [inverse_series_map_injective, h_rho_le_q, hq, hq, h, map_mul']
    rfl


theorem h_vanishes_on_U (e : core_hypotheses_bundle) : eval_bound_degree_k := by
  intro g n M M' μ r i j hg hr hdiff weighted_monomial_function homogeneous_form_eval_diophantine_approximation_main_2
  have orbit_separation := e.blocks.lattice_reduction_axioms
  have h_module_ext := e.blocks.jacobian_groupoid_props
  have h_norm_bound_4 := e.cone_bound_implication_2
  have hPL := e.points
  have h_forall_l_w : ∀ (l : ℕ) (w : ℤ),
      DifferentiableOn ℂ (fun s => (M' s).tostep_function_structure_matrix_step_filtration_foundations.c l w) (ball 0 r) :=
    fun l w => hdiff (Sum.inl (l, w))
  have h_diff_on_ball_2 : ∀ l : ℕ, DifferentiableOn ℂ (fun s => (M' s).val i l) (ball 0 r) :=
    fun l => hdiff (Sum.inr (i, l))
  have hz1 : ∀ s ∈ ball (0 : ℂ) r,
      (M' s).tostep_function_structure_matrix_step_filtration_foundations.cardinality_delta_norm_bounds = (M' 0).tostep_function_structure_matrix_step_filtration_foundations.cardinality_delta_norm_bounds ∧ (M' s).tostep_function_structure_matrix_step_filtration_foundations.good_hypotheses :=
    fun s hs => ⟨(weighted_monomial_function s hs).1, (weighted_monomial_function s hs).2.1⟩
  obtain ⟨ε₁, hε₁, hsub⟩ := Metric.mem_nhdsWithin_iff.1 homogeneous_form_eval_diophantine_approximation_main_2
  set ε := min ε₁ (r / 2) with set_eps
  have hε : 0 < ε := lt_min hε₁ (by linarith)
  have existence_special_eigenvector : ∀ s : ℂ, s ∈ ball (0 : ℂ) ε → s ≠ 0 → (M s).period_matrix_structure (M 0).cardinality_delta_norm_bounds ∧
      ∃ Φ, (M s).matroid_isomorphism (M' s) (μ s) Φ :=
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
  set G := (M 0).tostep_function_structure_matrix_step_filtration_foundations.cardinality_delta_norm_bounds with h_zero
  set q := to_nat_primrec (M' 0).tostep_function_structure_matrix_step_filtration_foundations with hq_def
  set section_map_morphism_pullback := to_nat_primrec (M 0).tostep_function_structure_matrix_step_filtration_foundations with section_map_def
  have h_section_map_bound : ∀ b, 1 ≤ section_map_morphism_pullback b := by
    obtain ⟨⟨⟨frame_derivative_formula, -, -, hg0⟩, -⟩, -⟩ := existence_special_eigenvector _ hs0.1 hs0.2
    intro b
    have hmem : to_nat_primrec (M ((ε / 2 : ℝ) : ℂ)).tostep_function_structure_matrix_step_filtration_foundations b ∈ (M ((ε / 2 : ℝ) : ℂ)).tostep_function_structure_matrix_step_filtration_foundations.cardinality_delta_norm_bounds := by
      rw [(index_set_is_image_of_injective_map h_norm_bound_4 _ frame_derivative_formula).1]; simp
    rw [index_map_determined_by_index_set hg0] at hmem
    exact (frame_derivative_formula.range _ hmem).1
  have h_det_formula : ∀ s ∈ ball (0 : ℂ) r,
      reindexed_matrix_det (M' s).tostep_function_structure_matrix_step_filtration_foundations (M 0).tostep_function_structure_matrix_step_filtration_foundations =
        (Matrix.of fun a b : Fin g => transition_coefficient_transition_coefficients (M' s).tostep_function_structure_matrix_step_filtration_foundations (q a) (section_map_morphism_pullback b)).det := by
    intro s hs
    rw [wedge_product_as_determinant _ _ h_section_map_bound, index_map_determined_by_index_set (hz1 s hs).1]
  have hcb : ∀ (l : ℕ) (w : ℤ), (fun p : tree_truncation_data ε => (M' p.1).tostep_function_structure_matrix_step_filtration_foundations.c l w) ∈ bounded_function_subalgebra (tree_truncation_data ε) := by
    intro l w
    have hcont : ContinuousOn (fun s => (M' s).tostep_function_structure_matrix_step_filtration_foundations.c l w) (closedBall (0 : ℂ) (r / 2)) :=
      (h_forall_l_w l w).continuousOn.mono (closedBall_subset_ball (by linarith))
    obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) (r / 2)).exists_bound_of_continuousOn hcont
    exact ⟨B, fun p => hB p.1 (ball_subset_closed _ p.2.1)⟩
  have hvb : ∀ l : ℕ, (fun p : tree_truncation_data ε => (M' p.1).val i l) ∈ bounded_function_subalgebra (tree_truncation_data ε) := by
    intro l
    have hcont : ContinuousOn (fun s => (M' s).val i l) (closedBall (0 : ℂ) (r / 2)) :=
      (h_diff_on_ball_2 l).continuousOn.mono (closedBall_subset_ball (by linarith))
    obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) (r / 2)).exists_bound_of_continuousOn hcont
    exact ⟨B, fun p => hB p.1 (ball_subset_closed _ p.2.1)⟩
  have hcf : ∀ (l : ℕ) (w : ℤ), (fun p : tree_truncation_data ε => ((M' p.1).tostep_function_structure_matrix_step_filtration_foundations.f l).coeff w) ∈ bounded_function_subalgebra (tree_truncation_data ε) := by
    intro l w
    have : (fun p : tree_truncation_data ε => ((M' p.1).tostep_function_structure_matrix_step_filtration_foundations.f l).coeff w) =
        fun p => (M' p.1).tostep_function_structure_matrix_step_filtration_foundations.c l (w + l) := by
      funext p; simp [step_function_structure_matrix_step_filtration_foundations.c]
    rw [this]
    exact hcb _ _
  have h_bounded_entropy : ∀ (q' l : ℕ), (fun p : tree_truncation_data ε => transition_coefficient_transition_coefficients (M' p.1).tostep_function_structure_matrix_step_filtration_foundations q' l) ∈ bounded_function_subalgebra (tree_truncation_data ε) :=
    fun q' l => (bounded_function_subalgebra _).sub_mem (constant_function_in_set _) (hcf _ _)
  have : Nonempty (tree_truncation_data ε) := ⟨⟨_, hs0⟩⟩
  have hP : ∀ p : tree_truncation_data ε,
      ∃ det_bound_divisibility : (Matrix.of fun a b : Fin g => transition_coefficient_transition_coefficients (M' p.1).tostep_function_structure_matrix_step_filtration_foundations (q a) (section_map_morphism_pullback b)).det ≠ 0,
      ∃ (E : step_function_structure_matrix_step_filtration_foundations ℂ g) (Ψ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩) (option_elim_nat : ℕ → ℂ), E.good_hypotheses ∧ E.global_zeta_properties ∧ E.cardinality_delta_norm_bounds = G ∧
        (M p.1).tostep_function_structure_matrix_step_filtration_foundations.matroid_isomorphism E (μ p.1 * Units.mk0 _ det_bound_divisibility) Ψ ∧ (∀ k w, k ∈ G → E.c k w = 0) ∧
        (∀ k w, w < 0 → E.c k w = 0) ∧ (∀ k, k ∉ G → E.c k 0 = 1) ∧
        (∀ k (m : ℕ), k ∉ G → E.c k ((m + 1 : ℕ) : ℤ) =
          (Matrix.of fun a b : Fin g => transition_coefficient_transition_coefficients (M' p.1).tostep_function_structure_matrix_step_filtration_foundations (q a) (section_map_morphism_pullback b)).det ^ (m + 1) *
            (M' p.1).tostep_function_structure_matrix_step_filtration_foundations.c k ((m + 1 : ℕ) : ℤ) -
          (Matrix.of fun a b : Fin g => transition_coefficient_transition_coefficients (M' p.1).tostep_function_structure_matrix_step_filtration_foundations (q a) (section_map_morphism_pullback b)).det ^ m *
            ∑ b, ((Matrix.of fun a b : Fin g => transition_coefficient_transition_coefficients (M' p.1).tostep_function_structure_matrix_step_filtration_foundations (q a) (section_map_morphism_pullback b)).adjugate *ᵥ
              fun a => transition_coefficient_transition_coefficients (M' p.1).tostep_function_structure_matrix_step_filtration_foundations (q a) k) b *
                ((M' p.1).tostep_function_structure_matrix_step_filtration_foundations.f (section_map_morphism_pullback b)).coeff (((m + 1 : ℕ) : ℤ) - k)) ∧
        is_cone_point E option_elim_nat ∧ (∀ j, (M p.1).val i j = gen_element_of_index_schanuel_main_existence option_elim_nat (Ψ ((M p.1).tostep_function_structure_matrix_step_filtration_foundations.f j))) ∧
        ∀ k, option_elim_nat k = gen_element_of_index_schanuel_main_existence (fun l =>
          ((Matrix.of fun a b : Fin g => transition_coefficient_transition_coefficients (M' p.1).tostep_function_structure_matrix_step_filtration_foundations (q a) (section_map_morphism_pullback b)).det) ^ l *
          (M' p.1).val i l) (E.f k) := fun p => by
    obtain ⟨⟨⟨h_proportionality, hCe, -, strong_kernel_prop⟩, -⟩, Φ, hΦ⟩ := existence_special_eigenvector p.1 p.2.1 p.2.2
    have hM' := weighted_monomial_function p.1 (h_lt_cssup _ p.2.1)
    obtain ⟨det_bound_divisibility, E, ker_cod_restrict, h_eval_eq_15, sorted_enumeration_tail, h_eval_factorization, i1_heq_i2, h_psi_2, h1, h2, h3, h4⟩ :=
      evaluation_2 orbit_separation h_norm_bound_4 h_module_ext e.blocks.automorphism_ext_field e.blocks.ring_span_char h_proportionality hCe hΦ.1 hM'.2.1 q section_map_morphism_pullback G
        (index_map_determined_by_index_set hM'.1) (index_map_determined_by_index_set strong_kernel_prop) strong_kernel_prop
    obtain ⟨option_elim_nat, hqv, hrel, group_convolution_form⟩ := isomorphism_transfer_coefficients hPL hM'.2.1 h_eval_eq_15 hΦ.1 i1_heq_i2 h_psi_2 _ _
      (hM'.2.2 i) (fun j => hΦ.2 i j)
    exact ⟨det_bound_divisibility, E, Φ.trans ker_cod_restrict, option_elim_nat, h_eval_eq_15, sorted_enumeration_tail, h_eval_factorization, iso_composition_transitive h_module_ext hΦ.1 i1_heq_i2, h1, h2, h3, h4, hqv,
      hrel, group_convolution_form⟩
  choose det_bound_divisibility E Ψ option_elim_nat hE using hP
  have h_matrix_def_2 : ∀ a b, (fun p : tree_truncation_data ε =>
      (Matrix.of fun a b : Fin g => transition_coefficient_transition_coefficients (M' p.1).tostep_function_structure_matrix_step_filtration_foundations (q a) (section_map_morphism_pullback b)) a b) ∈ bounded_function_subalgebra (tree_truncation_data ε) :=
    fun a b => h_bounded_entropy _ _
  have hdm := det_in_algebroid_closure _ h_matrix_def_2
  have h_bounded_set : ∀ k (w : ℤ), (fun p => (E p).c k w) ∈ bounded_function_subalgebra (tree_truncation_data ε) := by
    intro k w
    by_cases hk : k ∈ G
    · have : (fun p => (E p).c k w) = fun _ => 0 := funext fun p => (hE p).2.2.2.2.1 k w hk
      rw [this]; exact constant_function_in_set 0
    rcases lt_trichotomy w 0 with hw | rfl | hw
    · have : (fun p => (E p).c k w) = fun _ => 0 := funext fun p => (hE p).2.2.2.2.2.1 k w hw
      rw [this]; exact constant_function_in_set 0
    · have : (fun p => (E p).c k 0) = fun _ => 1 := funext fun p => (hE p).2.2.2.2.2.2.1 k hk
      rw [this]; exact constant_function_in_set 1
    · obtain ⟨m, rfl⟩ : ∃ m : ℕ, w = ((m + 1 : ℕ) : ℤ) := ⟨w.toNat - 1, by omega⟩
      have := funext fun p => (hE p).2.2.2.2.2.2.2.1 k m hk
      rw [this]
      refine (bounded_function_subalgebra _).sub_mem ((bounded_function_subalgebra _).mul_mem ((bounded_function_subalgebra _).pow_mem hdm _) (hcb _ _))
        ((bounded_function_subalgebra _).mul_mem ((bounded_function_subalgebra _).pow_mem hdm _) (finite_sum_in_algebroid_closure _ _ fun b _ =>
          (bounded_function_subalgebra _).mul_mem ?_ (hcf _ _)))
      simp only [Matrix.mulVec, dotProduct]
      exact finite_sum_in_algebroid_closure _ _ fun a _ => (bounded_function_subalgebra _).mul_mem (adjugate_in_algebroid_closure _ h_matrix_def_2 _ _) (h_bounded_entropy _ _)
  have h_prod_mem : ∀ k, (fun p : tree_truncation_data ε => ∑ l ∈ Finset.range (k + 1), (E p).c k (-(l : ℤ) + k) *
      ((Matrix.of fun a b : Fin g => transition_coefficient_transition_coefficients (M' p.1).tostep_function_structure_matrix_step_filtration_foundations (q a) (section_map_morphism_pullback b)).det ^ l *
        (M' p.1).val i l)) ∈ bounded_function_subalgebra (tree_truncation_data ε) :=
    fun k => finite_sum_in_algebroid_closure _ _ fun l _ =>
      (bounded_function_subalgebra _).mul_mem (h_bounded_set _ _) ((bounded_function_subalgebra _).mul_mem ((bounded_function_subalgebra _).pow_mem hdm _) (hvb l))
  let rat_matrix_to_real_matrix : ℕ → bounded_function_subalgebra (tree_truncation_data ε) := fun k => ⟨_, h_prod_mem k⟩
  have q_ne_zero_x : ∀ p k, (rat_matrix_to_real_matrix k : tree_truncation_data ε → ℂ) p = option_elim_nat p k := by
    intro p k
    rw [(hE p).2.2.2.2.2.2.2.2.2.2 k, derivation_action_expansion _ _ k]
    · show (∑ l ∈ Finset.range (k + 1), (E p).c k (-(l : ℤ) + k) *
          ((Matrix.of fun a b : Fin g => transition_coefficient_transition_coefficients (M' p.1).tostep_function_structure_matrix_step_filtration_foundations (q a) (section_map_morphism_pullback b)).det ^ l *
            (M' p.1).val i l)) = _
      simp only [step_function_structure_matrix_step_filtration_foundations.c, add_sub_cancel_right]
    · intro m hm
      have := (hE p).2.1 k (m + k) (by omega)
      simpa [step_function_structure_matrix_step_filtration_foundations.c] using this
  obtain ⟨C₀, h_evaluation_sum, is_unit_preserved_under_ring_map⟩ := e.blocks.family g (tree_truncation_data ε) (bounded_function_subalgebra _) G E
    (fun p => ⟨(hE p).1, (hE p).2.2.1⟩) h_bounded_set
  have unitary_inverse_product : ∀ (D : step_function_structure_matrix_step_filtration_foundations (bounded_function_subalgebra (tree_truncation_data ε)) g) p k w,
      (D.map ((Pi.evalRingHom (fun _ => ℂ) p).comp (bounded_function_subalgebra _).val.toRingHom)).c k w =
        (D.c k w : tree_truncation_data ε → ℂ) p := fun _ _ _ _ => rfl
  have h_generalize_c0 : C₀.global_zeta_properties := fun k w hw => by
    apply Subtype.ext
    funext p
    have := (hE p).2.1 k w hw
    rw [← is_unit_preserved_under_ring_map p, unitary_inverse_product] at this
    simpa using this
  have aeval_homogeneous_scaling_span_integrality_transcendence : (small g : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have alg_geom_smooth : IsUnit (small g : bounded_function_subalgebra (tree_truncation_data ε)) := by
    rw [← map_natCast (algebraMap ℂ (bounded_function_subalgebra (tree_truncation_data ε)))]
    exact (IsUnit.mk0 _ aeval_homogeneous_scaling_span_integrality_transcendence).map _
  have h_ideal_saturation : is_cone_point C₀ rat_matrix_to_real_matrix := pointwise_to_subalgebra_coefficient _ C₀ rat_matrix_to_real_matrix option_elim_nat
    (fun p => by rw [is_unit_preserved_under_ring_map p]; exact (hE p).2.2.2.2.2.2.2.2.1) q_ne_zero_x
  obtain ⟨-, ⟨b, N, ⟨⟨-, norm_times_unit, h_param_bound_5, h_witness_42, h_witness_84, -⟩, h_n_inl, -⟩, -⟩, -⟩ :=
    e.blocks.normalForm (bounded_function_subalgebra (tree_truncation_data ε)) g C₀ hg alg_geom_smooth h_evaluation_sum h_generalize_c0
  obtain ⟨transform_neg_I_smul_composition, ⟨h_prime_contains, h_transform_bound⟩, -⟩ := (((hPL _ g C₀ h_evaluation_sum).2 rat_matrix_to_real_matrix h_ideal_saturation).2.2.2.2.2 N 1 h_witness_42 norm_times_unit h_witness_84).1
  set z : bounded_function_subalgebra (tree_truncation_data ε) := ∑ l ∈ Finset.range (j + 1), (N.f j).coeff (-(l : ℤ)) * transform_neg_I_smul_composition l with hz
  obtain ⟨B, hB⟩ : ∃ B, ∀ p, ‖(z : tree_truncation_data ε → ℂ) p‖ ≤ B := z.2
  refine ⟨B, ?_⟩
  filter_upwards [Metric.mem_nhdsWithin_iff.2 ⟨ε, hε, subset_rfl⟩] with s hs
  obtain ⟨hs, h_derivation_7⟩ := hs
  have hs0 : s ≠ 0 := h_derivation_7
  set p : tree_truncation_data ε := ⟨s, hs, hs0⟩ with poly_map_exists
  set ρ := (Pi.evalRingHom (fun _ => ℂ) p).comp (bounded_function_subalgebra (tree_truncation_data ε)).val.toRingHom with hρ
  obtain ⟨Φ', h_phi_exists_3, endomorphism_result⟩ := (((h_module_ext (bounded_function_subalgebra (tree_truncation_data ε))).2 1).2 h_witness_42 h_witness_84.1).2.2.1 ℂ ρ
  have hI := ((e.blocks.ring_span_char _ g C₀ h_evaluation_sum).2.2.2.2.2.1 ℂ ρ).2.2.2.2 N 1 h_witness_42 Φ' norm_times_unit h_witness_84
    h_phi_exists_3 endomorphism_result
  rw [map_one, is_unit_preserved_under_ring_map p] at hI
  obtain ⟨h_block_exists, -, h_blocks_property, -, -⟩ := (e.blocks.ring_span_char _ g N norm_times_unit).2.2.2.2.2.1 ℂ ρ
  obtain ⟨⟨⟨h_proportionality, hCe, hc_le_n, strong_kernel_prop⟩, -⟩, -⟩ := existence_special_eigenvector s hs hs0
  have h_eval_eq_15 : (E p).good_hypotheses := (hE p).1
  have h_eisenstein_data : (M s).tostep_function_structure_matrix_step_filtration_foundations.matroid_isomorphism (E p) (μ s * Units.mk0 _ (det_bound_divisibility p)) (Ψ p) := (hE p).2.2.2.1
  have q_exists : is_cone_point (E p) (option_elim_nat p) := (hE p).2.2.2.2.2.2.2.2.1
  have h_local_bound_5 : ∀ j, (M s).val i j = gen_element_of_index_schanuel_main_existence (option_elim_nat p) (Ψ p ((M s).tostep_function_structure_matrix_step_filtration_foundations.f j)) :=
    (hE p).2.2.2.2.2.2.2.2.2.1
  obtain ⟨h_neg_i_smul, transform_neg_smul⟩ := ((hPL _ g N norm_times_unit).2 transform_neg_I_smul_composition h_prime_contains).2.2.2.2.1 ℂ ρ
  have q_in_weight_submodule : ∀ k, option_elim_nat p k = gen_element_of_index_schanuel_main_existence (ρ ∘ transform_neg_I_smul_composition) (Φ' ((E p).f k)) := by
    intro k
    have h1 : option_elim_nat p k = ρ (rat_matrix_to_real_matrix k) := (q_ne_zero_x p k).symm
    rw [h1, h_transform_bound k, ← transform_neg_smul, ← endomorphism_result, ← is_unit_preserved_under_ring_map p]
    rfl
  have cubic_diophantine_bound_for_helper_fn := (((hPL ℂ g (E p) h_eval_eq_15).2 (option_elim_nat p) q_exists).2.2.2.2.2 (N.map ρ) 1 Φ' h_block_exists hI).2
    (ρ ∘ transform_neg_I_smul_composition) h_neg_i_smul q_in_weight_submodule
  have complex_sign_to_zmod2 : (M s).val i j = gen_element_of_index_schanuel_main_existence (ρ ∘ transform_neg_I_smul_composition) (Φ' (Ψ p ((M s).tostep_function_structure_matrix_step_filtration_foundations.f j))) := by
    rw [h_local_bound_5 j]
    apply cubic_diophantine_bound_for_helper_fn
    rw [← h_eisenstein_data.2]
    exact Subalgebra.mem_map.2 ⟨_, Algebra.subset_adjoin ⟨j, rfl⟩, rfl⟩
  have hchain := iso_composition_transitive h_module_ext h_eisenstein_data hI
  obtain ⟨D, h_disc_bound, h_etale_chart_2, hDs, d_is_integral, hdc_2, -, h_clearable_product, h_sigma_eval_sub⟩ :=
    (e.blocks.ring_span_char ℂ g (M s).tostep_function_structure_matrix_step_filtration_foundations h_proportionality).2.2.2.2.1 (μ s * Units.mk0 _ (det_bound_divisibility p) * 1)
  have h1 := iso_composition_transitive h_module_ext (iso_inverse_symm h_module_ext d_is_integral) hchain
  rw [inv_mul_cancel] at h1
  have h_g_d_bound : (N.map ρ).cardinality_delta_norm_bounds = D.cardinality_delta_norm_bounds := by
    show N.cardinality_delta_norm_bounds = D.cardinality_delta_norm_bounds
    rw [h_param_bound_5, hDs.1, strong_kernel_prop]
    exact (congrArg step_function_structure_matrix_step_filtration_foundations.cardinality_delta_norm_bounds (is_unit_preserved_under_ring_map p)).trans (hE p).2.2.1
  have h_nonneg_product_9 := ((e.blocks.normalForm ℂ g D hg (IsUnit.mk0 _ aeval_homogeneous_scaling_span_integrality_transcendence) h_etale_chart_2 (h_sigma_eval_sub hCe)).2.2 (N.map ρ) _
    (h_clearable_product hc_le_n) h_block_exists (h_blocks_property h_n_inl) h_g_d_bound h1)
  have h_isometric_emb : ∀ y, Φ' (Ψ p y) = h_disc_bound y := by
    intro y
    have := congrArg (fun F : LaurentSeries ℂ ≃ₐ[ℂ] LaurentSeries ℂ => F (h_disc_bound y)) h_nonneg_product_9.2
    simpa using this
  rw [h_isometric_emb] at complex_sign_to_zmod2
  set lam := μ s * Units.mk0 _ (det_bound_divisibility p) * 1 with is_homogeneous_2
  have hfin : (lam : ℂ) ^ j * (M s).val i j = ρ z := by
    rw [complex_sign_to_zmod2, derivation_action_expansion _ _ j]
    · rw [hz, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      have hc : ρ ((N.f j).coeff (-(l : ℤ))) = (D.f j).coeff (-(l : ℤ)) := by
        rw [← h_nonneg_product_9.1]; rfl
      have h_coeff_zero_5 : (D.f j).coeff (-(l : ℤ)) =
          ((lam ^ (-(l : ℤ) + j) : ℂˣ) : ℂ) * ((M s).tostep_function_structure_matrix_step_filtration_foundations.f j).coeff (-(l : ℤ)) := by
        have := hDs.2 j (-(l : ℤ) + j)
        simp only [step_function_structure_matrix_step_filtration_foundations.c, add_sub_cancel_right] at this
        exact this
      have hu : (lam : ℂ) ^ j * ((lam ^ (-(l : ℤ)) : ℂˣ) : ℂ) =
          ((lam ^ (-(l : ℤ) + j) : ℂˣ) : ℂ) := by
        rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast, ← zpow_add, add_comm]
      rw [map_mul, hc, h_coeff_zero_5, hdc_2, ← mul_assoc, ← mul_assoc, hu]
      rfl
    · intro m hm
      rw [hdc_2]
      have := hCe j (m + j) (by omega)
      simp only [step_function_structure_matrix_step_filtration_foundations.c, add_sub_cancel_right] at this
      rw [this, mul_zero]
  have hlv : ((lam : ℂˣ) : ℂ) =
      μ s * (Matrix.of fun a b : Fin g => transition_coefficient_transition_coefficients (M' s).tostep_function_structure_matrix_step_filtration_foundations (q a) (section_map_morphism_pullback b)).det := by
    have h : ((lam : ℂˣ) : ℂ) =
        μ s * (Matrix.of fun a b : Fin g => transition_coefficient_transition_coefficients (M' p.1).tostep_function_structure_matrix_step_filtration_foundations (q a) (section_map_morphism_pullback b)).det := by
      rw [is_homogeneous_2, Units.val_mul, Units.val_mul, Units.val_one, mul_one, Units.val_mk0]
    exact h
  rw [h_det_formula s (h_lt_cssup s hs), ← hlv, hfin]
  exact hB p

end namespace_main_theorem

theorem namespace_main_theorem : block_structure_implies_eval_bound := by
  exact namespace_main_theorem.h_vanishes_on_U

end bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.has_nat_size
