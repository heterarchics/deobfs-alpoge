import Proofs.norm_bound_approximation
import Proofs.valuation_subring_comap_2

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds

open Module reduced_basis_valuation
open scoped NNReal Matrix

namespace sup_norm_on_module

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} {s : ℕ}

def sup_norm (b : ring_hom_data L t) (w : Fin s → Ω) : ℝ≥0 := Finset.univ.sup fun a => b.1 (w a)

theorem sum_single_eq_self (a : Fin s → Ω) : (∑ i, a i • (Pi.single i 1 : Fin s → Ω)) = a := by
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

theorem norm_witnessed_by_basis (b : ring_hom_data L t) :
    orthogonal_basis b.1 (sup_norm b) (fun i : Fin s => (Pi.single i 1 : Fin s → Ω)) := by
  intro a
  rw [sum_single_eq_self]
  rfl

theorem standard_basis_spans : Submodule.span Ω (Set.range fun i : Fin s => (Pi.single i 1 : Fin s → Ω)) = ⊤ := by
  have h := (Pi.basisFun Ω (Fin s)).span_eq
  convert h using 3
  funext i
  exact (Pi.basisFun_apply Ω (Fin s) i).symm

theorem norm_is_seminorm_on_full_module : admissible_norm (sup_norm (L := L) (t := t) (s := s)) (⊤ : Submodule Ω (Fin s → Ω)) := by
  refine ⟨fun b => ⟨s, _, standard_basis_spans, norm_witnessed_by_basis b⟩, finite_intermediate_fields.app_bot, s, _, standard_basis_spans, ?_,
    ⟨1, one_ne_zero, fun b _ => norm_witnessed_by_basis b⟩⟩
  intro γ b b' hm a
  rw [sum_single_eq_self, sum_single_eq_self]
  exact Finset.sup_congr rfl fun j _ => hm (a j)

theorem norm_nonpositive_on_nonzero (extended_model : integral_valuation_structure L t) {v : Fin s → Ω} (h0 : v ≠ 0) (hs : finite_dg_structure fun b : ring_hom_data L t => neg_log (sup_norm b v)) : norm_of_vector (sup_norm (L := L) (t := t)) v ≤ 0 := by
  obtain ⟨a, ha⟩ : ∃ a, v a ≠ 0 := by simpa using Function.ne_iff.1 h0
  obtain ⟨hsa, integrality_from_condition⟩ := extended_model.product (v a) ha
  have hle : (fun b : ring_hom_data L t => neg_log (sup_norm b v)) ≤ fun b => neg_log (b.1 (v a)) := fun b =>
    valuation_antitone_reduced_basis_valuation_2 (zero_lt_iff.2 ((map_ne_zero b.1).2 ha))
      (Finset.le_sup (f := fun a => b.1 (v a)) (Finset.mem_univ a))
  have := extended_model.integral_axioms_2.mono extended_model.both hs hsa hle
  unfold norm_of_vector
  linarith

theorem optimal_center_energy_bound (k : main_prop_structure) (hB : transcendental_extension_setup L t) {U : Submodule Ω (Fin s → Ω)} :
    volume_of_submodule (sup_norm (L := L) (t := t)) U ≤ 0 := by
  have extended_model := k.local_existence_main hB
  have dl := k.combined_axioms.degree L Ω t hB (Fin s → Ω) (Fin s → Ω) (Fin s → Ω)
  have hU : admissible_norm sup_norm U := dl.sub _ ⊤ U norm_is_seminorm_on_full_module le_top
  by_cases hb : U = ⊥
  · subst hb
    have : IsEmpty (Fin (finrank Ω (⊥ : Submodule Ω (Fin s → Ω)))) := by
      rw [finrank_bot]
      infer_instance
    have h1 : ∀ b : ring_hom_data L t, neg_log (atom_2 Ω (sup_norm b) (lift_to_extended_index (⊥ : Submodule Ω (Fin s → Ω)))) = 0 := fun b => by
      simp [atom_2, valuation_one_eq_zero_reduced_basis_valuation]
    unfold volume_of_submodule
    simp only [h1]
    exact (extended_model.integral_axioms_2.zero_2).le
  have : FiniteDimensional Ω U := inferInstance
  have hn : (0 : ℝ) < finrank Ω U := by
    have := (Submodule.finrank_eq_zero (S := U)).not.2 hb
    positivity
  have key : ∀ ε : ℝ, 0 < ε → volume_of_submodule (sup_norm (L := L) (t := t)) U / finrank Ω U - ε ≤ 0 := fun ε hε => by
    obtain ⟨v, frame_derivative_formula, h0, hle⟩ := dl.small _ U ε hU hb hε
    exact hle.trans (norm_nonpositive_on_nonzero extended_model h0 (dl.line _ U v hU frame_derivative_formula h0).1)
  have hq : volume_of_submodule (sup_norm (L := L) (t := t)) U / finrank Ω U ≤ 0 := by
    by_contra h
    push Not at h
    have := key _ (half_pos h)
    linarith
  have := (div_le_iff₀ hn).1 hq
  linarith

end sup_norm_on_module

open sup_norm_on_module in
theorem final_implication_result : determinant_bound_implies_submodule_image_norm_bound := by
  intro k h_intro_27 L Ω _ _ _ t hB r ν hν s Ξ U hU
  have extended_model := k.local_existence_main hB
  have dl := k.combined_axioms.degree L Ω t hB (Fin r → Ω) (Fin s → Ω) (Fin s → Ω)
  obtain ⟨h_first_obtained, h_contour_integral_eq, -⟩ := h_intro_27 L Ω t hB r ν hν s Ξ
  set f := Ξ.mulVecLin with hf
  set nu_prime : ring_hom_data L t → (Fin r → Ω) → ℝ≥0 := fun b => ν b ⊔ fun v => Finset.univ.sup fun a => b.1 ((Ξ *ᵥ v) a)
    with h_main_17
  set U' := U.comap f with u_comap_eq
  have u_le_u_sq : U'.map f = U := Submodule.map_comap_eq_of_le (by simpa [Submodule.map_top] using hU)
  have admissible_norm_proof : admissible_norm ν U' := dl.sub _ ⊤ U' hν le_top
  have h_admissible_norm_3 : admissible_norm nu_prime U' := dl.sub _ ⊤ U' h_first_obtained le_top
  have h1 : volume_of_submodule (fun b => derivation_quotient_rule_derivation_quotient_extension (ν b) f ⊤) U = volume_of_submodule (fun b => derivation_quotient_rule_derivation_quotient_extension (ν b) f U') U := by
    refine valuation_cong_on_submodule fun b y hy => ?_
    unfold derivation_quotient_rule_derivation_quotient_extension
    congr 1
    ext x
    constructor
    · rintro ⟨v, -, frame_derivative_formula, rfl⟩
      exact ⟨v, show f v ∈ U from frame_derivative_formula ▸ hy, frame_derivative_formula, rfl⟩
    · rintro ⟨v, -, frame_derivative_formula, rfl⟩
      exact ⟨v, trivial, frame_derivative_formula, rfl⟩
  have h2 := (dl.derivation_quotient_well_defined_derivation_quotient_extension ν f U' admissible_norm_proof).2
  rw [u_le_u_sq] at h2
  have h3 := dl.map_le nu_prime sup_norm f U' (fun _ => 1) h_admissible_norm_3 (u_le_u_sq ▸ (k.combined_axioms.degree L Ω t hB (Fin s → Ω) (Fin s → Ω) (Fin s → Ω)).sub _ ⊤ U norm_is_seminorm_on_full_module le_top)
    (fun _ => one_pos) (by simp only [valuation_one_eq_zero_reduced_basis_valuation]; exact zero_satisfies_reduced_basis_valuation)
    (fun b v _ => by
      rw [one_mul]
      exact le_sup_right (a := ν b v))
  have hm1 : step_mean (fun _ : ring_hom_data L t => neg_log 1) = 0 := by
    simp only [valuation_one_eq_zero_reduced_basis_valuation]
    exact extended_model.integral_axioms_2.zero_2
  rw [hm1, mul_zero, add_zero, u_le_u_sq] at h3
  have h4 := optimal_center_energy_bound (L := L) (t := t) k hB (U := U)
  have h5 : volume_of_submodule nu_prime (U' ⊓ LinearMap.ker f) = volume_of_submodule ν (U' ⊓ LinearMap.ker f) := by
    refine valuation_cong_on_submodule fun b v frame_derivative_formula => ?_
    have cons_le_sum_pairs : Ξ *ᵥ v = 0 := by simpa [hf] using frame_derivative_formula.2
    simp [h_main_17, cons_le_sum_pairs]
  obtain ⟨theorem_aux, hde⟩ := dl.drop_eq ν nu_prime U' admissible_norm_proof h_admissible_norm_3
  have reduction_coordinate_height_dichotomy : (fun b => drop (ν b) (nu_prime b) U') ≤ lift_scale_factor ν Ξ := fun b => by
    have := (k.combined_axioms.norm Ω (Fin r → Ω) (Fin s → Ω) b.1).lattice_valuation_bound (nu_prime b) (ν b) ⊤ U' 1
      (h_first_obtained.1 b) (hν.1 b) le_top one_pos fun v _ => by
        rw [one_mul]
        exact le_sup_left
    rw [valuation_one_eq_zero_reduced_basis_valuation, mul_zero, sub_zero] at this
    show drop (ν b) (nu_prime b) U' ≤ drop (ν b) (nu_prime b) ⊤
    unfold drop at this ⊢
    linarith
  have h7 := extended_model.integral_axioms_2.mono extended_model.both theorem_aux h_contour_integral_eq reduction_coordinate_height_dichotomy
  rw [h1, h2]
  linarith


end bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds
