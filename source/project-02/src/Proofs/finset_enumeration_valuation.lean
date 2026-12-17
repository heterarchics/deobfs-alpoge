import Proofs.norm_bound_approximation
import Proofs.valuation_subring_comap_2

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds

namespace norm_existence_from_finset

open Module reduced_basis_valuation
open scoped NNReal Classical

variable {Ω F : Type} {ρ : ℕ}

def enumerate_finset_elements (d : Finset (ExtData Ω F ρ)) : Fin (e_image_finset d).card → Fin ρ → Ω := fun j => ((e_image_finset d).equivFin.symm j : Fin ρ → Ω)

theorem enumerate_mem_finset (d : Finset (ExtData Ω F ρ)) (j : Fin (e_image_finset d).card) : enumerate_finset_elements d j ∈ (e_image_finset d : Set (Fin ρ → Ω)) :=
  ((e_image_finset d).equivFin.symm j).2

theorem enumerate_range_eq_finset (d : Finset (ExtData Ω F ρ)) : Set.range (enumerate_finset_elements d) = (e_image_finset d : Set (Fin ρ → Ω)) := by
  ext v
  constructor
  · rintro ⟨j, rfl⟩
    exact enumerate_mem_finset d j
  · intro frame_derivative_formula
    exact ⟨(e_image_finset d).equivFin ⟨v, frame_derivative_formula⟩, by simp [enumerate_finset_elements]⟩

variable {L : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} {n : ℕ}

def matrix_max_abs_entry (d : Finset (ExtData Ω F ρ)) (b : Valuation Ω ℝ≥0) (a : Fin n → Ω) : ℝ≥0 :=
  (d.sup fun i => b i.c) * Finset.univ.sup fun j => b (a j)

theorem sum_single_eq_self (a : Fin n → Ω) : ∑ j, a j • (Pi.single j 1 : Fin n → Ω) = a := by
  funext k
  simp [Finset.sum_apply, Pi.single_apply]

theorem sum_smul_pi_single_eq_mul (c : Ω) (a : Fin n → Ω) :
    ∑ j, a j • (c • Pi.single j 1 : Fin n → Ω) = fun k => a k * c := by
  funext k
  simp [Finset.sum_apply, Pi.single_apply]

theorem maximal_faithful_subring_exists (b : Valuation Ω ℝ≥0) {d : Finset (ExtData Ω F ρ)} (hc : ∃ i ∈ d, i.c ≠ 0) :
    ∃ i ∈ d, (d.sup fun i => b i.c) = b i.c ∧ i.c ≠ 0 := by
  obtain ⟨i₁, hi₁, hc₁⟩ := hc
  obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_sup d ⟨i₁, hi₁⟩ fun i => b i.c
  refine ⟨i, hi, he, fun h0 => ?_⟩
  have h1 : b i₁.c ≤ d.sup fun i => b i.c := Finset.le_sup (f := fun i => b i.c) hi₁
  rw [he, h0, map_zero, nonpos_iff_eq_zero, Valuation.zero_iff] at h1
  exact hc₁ h1

theorem valuation_of_max_val_eq_top (b : Valuation Ω ℝ≥0) {d : Finset (ExtData Ω F ρ)} (hc : ∃ i ∈ d, i.c ≠ 0) :
    has_orthogonal_basis b (matrix_max_abs_entry (n := n) d b) ⊤ := by
  obtain ⟨i, -, he, hi⟩ := maximal_faithful_subring_exists b hc
  refine ⟨n, fun j => i.c⁻¹ • Pi.single j 1, ?_, ?_⟩
  · refine Submodule.eq_top_iff'.2 fun a => (Submodule.mem_span_range_iff_exists_fun Ω).2
      ⟨fun j => a j * i.c, ?_⟩
    rw [sum_smul_pi_single_eq_mul]
    funext k
    simp [mul_assoc, mul_inv_cancel₀ hi]
  · intro a
    rw [sum_smul_pi_single_eq_mul, matrix_max_abs_entry, he, NNReal.mul_finset_sup]
    refine Finset.sup_congr rfl fun j _ => ?_
    rw [map_mul, map_inv₀, mul_left_comm, mul_inv_cancel₀ ((Valuation.ne_zero_iff b).2 hi), mul_one]

theorem valuation_map_eq_top (extended_model : integral_valuation_structure L t) {d : Finset (ExtData Ω F ρ)} (hc : ∃ i ∈ d, i.c ≠ 0) :
    admissible_norm (fun b : ring_hom_data L t => matrix_max_abs_entry (n := n) d b.1) ⊤ := by
  refine ⟨fun b => valuation_of_max_val_eq_top b.1 hc, ?_⟩
  obtain ⟨N, -, hN, -⟩ := extended_model.level finite_intermediate_fields.app_bot (d.image ExtData.c)
  refine ⟨N, n, fun j => Pi.single j 1, ?_, ?_, ?_⟩
  · exact Submodule.eq_top_iff'.2 fun a => (Submodule.mem_span_range_iff_exists_fun Ω).2 ⟨a, sum_single_eq_self a⟩
  · intro γ b b' hm a
    simp only [sum_single_eq_self, matrix_max_abs_entry]
    congr 1
    · refine Finset.sup_congr rfl fun i hi => ?_
      rw [show b'.1 i.c = b.1 (γ i.c) from hm i.c,
        show γ i.c = i.c from γ.commutes ⟨i.c, hN _ (Finset.mem_image_of_mem _ hi)⟩]
    · exact Finset.sup_congr rfl fun j _ => hm (a j)
  · refine nonempty_prop_monotone (valuation_bound_on_transcendental extended_model (d.image ExtData.c)) fun b hb a => ?_
    obtain ⟨i, hi, -, kernel_preservation_bounded_height_polynomials_and_eigenform_exi⟩ := maximal_faithful_subring_exists b.1 hc
    have h2 : b.1 i.c = 1 := (hb _ (Finset.mem_image_of_mem _ hi)).2 kernel_preservation_bounded_height_polynomials_and_eigenform_exi
    have h1 : (d.sup fun i => b.1 i.c) = 1 := le_antisymm
      (Finset.sup_le fun i' hi' => (hb _ (Finset.mem_image_of_mem _ hi')).1)
      (h2.symm.le.trans (Finset.le_sup (f := fun i => b.1 i.c) hi))
    simp only [sum_single_eq_self, matrix_max_abs_entry, h1, one_mul]

theorem seminorm_map_le_original {V V' : Type} [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] (ν : V → ℝ≥0)
    (f : V →ₗ[Ω] V') (a : V) : derivation_quotient_rule_derivation_quotient_extension ν f ⊤ (f a) ≤ ν a :=
  csInf_le (OrderBot.bddBelow _) ⟨a, Submodule.mem_top, rfl, rfl⟩

end norm_existence_from_finset

open reduced_basis_valuation norm_existence_from_finset in
theorem extended_scheme_to_norm_existence_proof : scheme_structure_implies_norm_existence := by
  intro k
  unfold norm_existence_from_finset main_theorems_and_valuation_conditions.implies_for_all_valuation_extensions
  intro L Ω _ _ _ t hb F ρ d hc hs
  have extended_model := k.local_existence_main hb
  set f := Fintype.linearCombination Ω (enumerate_finset_elements d) with hf
  have hr : (⊤ : Submodule Ω (Fin (e_image_finset d).card → Ω)).map f = ⊤ := by
    rw [Submodule.map_top, hf, Fintype.range_linearCombination, enumerate_range_eq_finset, hs]
  have hμ : admissible_norm (fun b : ring_hom_data L t => matrix_max_abs_entry (n := (e_image_finset d).card) d b.1) ⊤ := valuation_map_eq_top extended_model hc
  have hq := ((k.combined_axioms.degree L Ω t hb (Fin (e_image_finset d).card → Ω) (Fin ρ → Ω) (Fin ρ → Ω)).derivation_quotient_well_defined_derivation_quotient_extension _ f ⊤ hμ).1
  rw [hr] at hq
  refine ⟨fun b => derivation_quotient_rule_derivation_quotient_extension (matrix_max_abs_entry d b.1) f ⊤, hq, fun b v => ?_⟩
  constructor
  · intro (h : derivation_quotient_rule_derivation_quotient_extension (matrix_max_abs_entry d b.1) f ⊤ v ≤ 1) i hi
    obtain ⟨a, -, ha, he⟩ := ((k.combined_axioms.norm Ω _ (Fin ρ → Ω) b.1).valuation_preserved_2 (matrix_max_abs_entry d b.1) f ⊤
      (hμ.1 b)).2 v (hr ▸ Submodule.mem_top)
    have hle : ∀ j, b.1 (i.c * a j) ≤ 1 := fun j => by
      refine le_trans ?_ (he ▸ h)
      rw [map_mul, matrix_max_abs_entry]
      exact mul_le_mul' (Finset.le_sup (f := fun i => b.1 i.c) hi)
        (Finset.le_sup (f := fun j => b.1 (a j)) (Finset.mem_univ j))
    have frame_derivative_formula : i.c • v = ∑ j, (⟨i.c * a j, hle j⟩ : b.1.integer) • enumerate_finset_elements d j := by
      rw [← ha, hf, Fintype.linearCombination_apply, Finset.smul_sum]
      simp [Subring.smul_def, smul_smul]
    rw [frame_derivative_formula]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span (enumerate_mem_finset d j))
  · intro h
    obtain ⟨i, hi, he, kernel_preservation_bounded_height_polynomials_and_eigenform_exi⟩ := maximal_faithful_subring_exists b.1 hc
    have hm := h i hi
    rw [← enumerate_range_eq_finset, Submodule.mem_span_range_iff_exists_fun] at hm
    obtain ⟨o, ho⟩ := hm
    simp only [Subring.smul_def] at ho
    have bilinear_form_add_left_pointwise_product_bilinear_shift : f (fun j => i.c⁻¹ * o j) = v := by
      rw [hf, Fintype.linearCombination_apply]
      simp_rw [← smul_smul]
      rw [← Finset.smul_sum, ho, smul_smul, inv_mul_cancel₀ kernel_preservation_bounded_height_polynomials_and_eigenform_exi, one_smul]
    have hC : b.1 i.c ≠ 0 := (Valuation.ne_zero_iff _).2 kernel_preservation_bounded_height_polynomials_and_eigenform_exi
    rw [← bilinear_form_add_left_pointwise_product_bilinear_shift]
    refine (seminorm_map_le_original _ f _).trans ?_
    rw [matrix_max_abs_entry, he]
    calc b.1 i.c * Finset.univ.sup (fun j => b.1 (i.c⁻¹ * o j)) ≤ b.1 i.c * (b.1 i.c)⁻¹ := by
          refine mul_le_mul' le_rfl (Finset.sup_le fun j _ => ?_)
          rw [map_mul, map_inv₀]
          exact mul_le_of_le_one_right' ((Valuation.mem_integer_iff _ _).1 (o j).2)
      _ = 1 := mul_inv_cancel₀ hC

end bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds
