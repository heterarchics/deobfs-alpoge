import Proofs.valuation_order_transfer

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.mordell_heights_and_laurent_derivatives

open NumberField Module Polynomial MeasureTheory Height IntermediateField Filter
open scoped LaurentSeries ENNReal Real
open bounded_height_framework.height_bound_conjectures_2.Field bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting

theorem valuation_subring_root_closed_mordell_heights_and_laurent_derivatives {K : Type} [Field K] (P : ValuationSubring K) (a : K) (m : ℕ)
    (hm : m ≠ 0) (ha : a ^ m ∈ P) : a ∈ P := by
  rw [← ValuationSubring.valuation_le_one_iff] at ha ⊢
  rwa [map_pow, pow_le_one_iff hm] at ha

theorem tower_finite_dimensional_mordell_heights_and_laurent_derivatives {κ K K' : Type} [Field κ] [Field K] [Field K'] [Algebra κ K]
    [Algebra K K'] [Algebra κ K'] [IsScalarTower κ K K'] (G : κ[X]) (x y f : K) (w : K') (n : ℕ)
    (hn : 0 < n) (hxy : IntermediateField.adjoin κ {x, y} = ⊤) (hy : y ^ 2 = aeval x G)
    (hw : w ^ n = algebraMap K K' f) (hgen : K⟮w⟯ = ⊤) :
    FiniteDimensional κ⟮algebraMap K K' x⟯ K' := by
  set ι : K →ₐ[κ] K' := IsScalarTower.toAlgHom κ K K' with hι
  set φ := algebraMap K K' x with hφ
  set E := κ⟮φ⟯ with hE
  have galois_root : φ ∈ E := IntermediateField.mem_adjoin_simple_self κ φ
  have h_coord_eq : ι x = φ := rfl
  have iota_eq_self : ι y = algebraMap K K' y := rfl
  have hyI : IsIntegral E (algebraMap K K' y) := by
    refine IsIntegral.of_pow (n := 2) two_pos ?_
    have h1 : algebraMap E K' (aeval (⟨φ, galois_root⟩ : E) G) = aeval φ G := by
      rw [IntermediateField.algebraMap_apply]
      exact (aeval_algHom_apply E.val (⟨φ, galois_root⟩ : E) G).symm
    have h2 : algebraMap K K' y ^ 2 = aeval φ G := by
      rw [← iota_eq_self, ← map_pow, hy, ← aeval_algHom_apply, h_coord_eq]
    rw [h2, ← h1]
    exact isIntegral_algebraMap
  have is_unit_preserved_under_ring_map : ∀ z : K, algebraMap K K' z ∈ IntermediateField.adjoin κ {φ, algebraMap K K' y} := by
    intro z
    have hz : z ∈ IntermediateField.adjoin κ {x, y} := hxy ▸ IntermediateField.mem_top
    have h3 : ι z ∈ (IntermediateField.adjoin κ {x, y}).map ι := ⟨z, hz, rfl⟩
    rwa [IntermediateField.adjoin_map, Set.image_pair, h_coord_eq, iota_eq_self] at h3
  have hfI : IsIntegral E (algebraMap K K' f) := by
    have h_adjoin_finite := IntermediateField.adjoin.finiteDimensional hyI
    have hle : IntermediateField.adjoin κ {φ, algebraMap K K' y} ≤
        (E⟮algebraMap K K' y⟯).restrictScalars κ := by
      rw [IntermediateField.adjoin_le_iff]
      rintro z (rfl | rfl)
      · exact IntermediateField.algebraMap_mem _ (⟨φ, galois_root⟩ : E)
      · exact IntermediateField.mem_adjoin_simple_self E _
    have hm : algebraMap K K' f ∈ E⟮algebraMap K K' y⟯ := hle (is_unit_preserved_under_ring_map f)
    have h4 : IsIntegral E (⟨_, hm⟩ : E⟮algebraMap K K' y⟯) := IsIntegral.of_finite E _
    exact IntermediateField.isIntegral_iff.1 h4
  have hwI : IsIntegral E w := IsIntegral.of_pow hn (hw ▸ hfI)
  have hfd : FiniteDimensional E E⟮algebraMap K K' y, w⟯ :=
    IntermediateField.finiteDimensional_adjoin_pair hyI hwI
  have cubic_diophantine_bound_for_helper_fn : ∀ z : K', z ∈ E⟮algebraMap K K' y, w⟯ := by
    let M : IntermediateField K K' :=
      ((E⟮algebraMap K K' y, w⟯).restrictScalars κ).toSubfield.toIntermediateField (fun z => by
        have hle : IntermediateField.adjoin κ {φ, algebraMap K K' y} ≤
            (E⟮algebraMap K K' y, w⟯).restrictScalars κ := by
          rw [IntermediateField.adjoin_le_iff]
          rintro u (rfl | rfl)
          · exact IntermediateField.algebraMap_mem _ (⟨φ, galois_root⟩ : E)
          · exact IntermediateField.subset_adjoin E _ (by simp)
        exact hle (is_unit_preserved_under_ring_map z))
    have h_bound_result_3 : w ∈ M := IntermediateField.subset_adjoin E _ (by simp)
    have hle : K⟮w⟯ ≤ M := IntermediateField.adjoin_simple_le_iff.2 h_bound_result_3
    intro z
    have hz : z ∈ M := hle (hgen ▸ IntermediateField.mem_top)
    exact hz
  have htop : E⟮algebraMap K K' y, w⟯ = ⊤ := eq_top_iff.2 fun z _ => cubic_diophantine_bound_for_helper_fn z
  rw [htop] at hfd
  exact IntermediateField.topEquiv.toLinearEquiv.finiteDimensional

theorem master_full_chain_implies_result : master_full_chain_implies := by
  intro b exists_isomorphism_data eval_exponential_tensor character_action_scalar_multiplication_gauss_sum_identities cardinality_of_function_space κ K K' _ _ _ _ _ _ _ n t x y h_trace_hyp hn hnd hH
  have reduction_coordinate_height_dichotomy : (6 : κ) ≠ 0 := left_ne_zero_of_mul hnd
  have ht : t * (t + 1) * (3 * t - 1) * (t - 3) ≠ 0 := right_ne_zero_of_mul hnd
  have hK : transcendental_growth_condition κ K 2 := b.hahn_series_order_valuation κ K 2 (combined_field_map t) x y ((b.h_genus_two_property κ t reduction_coordinate_height_dichotomy).1 ht) hH
  obtain ⟨⟨i, j, gauss_valuation_on_polynomials, hoff⟩, q, ⟨s, hs⟩, zero_character_bounded_denominator, integral_valued_implies_bounded_denominator⟩ := cardinality_of_function_space κ K t x y hnd hH
  set f := rational_function (algebraMap κ K t) x y with hf
  have quadratic_form_real_part_nonnegativity : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
  refine ⟨?_, fun w hw => ?_⟩
  · obtain ⟨hi1, -, -, hif, differentiability_of_specific_matrix_map, twisted_steps_complement_2, height_division_bound⟩ := gauss_valuation_on_polynomials
    have rational_in_zmultiples_implies_zero : f ≠ 0 := by
      intro h0
      rw [h0, map_zero, HahnSeries.order_zero] at hif
      norm_num at hif
    intro d h hd hdn heq
    have height_bound_with_discriminant_height_and_lattice_definitions : h ≠ 0 := by
      rintro rfl
      rw [zero_pow (by omega)] at heq
      exact rational_in_zmultiples_implies_zero (pow_eq_zero_iff (by omega) |>.1 heq.symm)
    have add_order_eq_n : ∀ l : K →ₐ[κ] κ⸨X⸩, (2 * n : ℕ) * (l h).order = (2 * d : ℕ) * (l f).order := by
      intro l
      rw [← nsmul_eq_mul, ← nsmul_eq_mul, ← HahnSeries.order_pow, ← HahnSeries.order_pow, ← map_pow,
        ← map_pow, heq]
    have h_applied_30 := add_order_eq_n j
    have open_immersion_iso := add_order_eq_n i
    rw [differentiability_of_specific_matrix_map] at h_applied_30
    rw [hif] at open_immersion_iso
    push_cast at h_applied_30 open_immersion_iso
    set embed_index_succ := (j h).order
    set search_elimination := (i h).order
    have hnz : (0 : ℤ) < n := by exact_mod_cast quadratic_form_real_part_nonnegativity
    have det_nonzero_2 : (0 : ℤ) < d := by exact_mod_cast hd
    have d_lt_n : (d : ℤ) < n := by exact_mod_cast hdn
    have h_n_embed_eq : (n : ℤ) * embed_index_succ = -4 * d := by linarith
    have h_n_mul_eq : (n : ℤ) * search_elimination = 4 * d := by linarith
    have hsum : search_elimination = -embed_index_succ := by
      have : (n : ℤ) * (search_elimination + embed_index_succ) = 0 := by linarith
      rcases mul_eq_zero.1 this with h1 | h1
      · omega
      · omega
    have hneg : embed_index_succ < 0 := by nlinarith
    have hgt : -4 < embed_index_succ := by nlinarith
    have hPf : ∀ P : ValuationSubring K, (∀ a, algebraMap κ K a ∈ P) → (∃ y ∈ P, (i y).order < 0) →
        (∃ y ∈ P, (j y).order < 0) → h ∈ P ∧ h⁻¹ ∈ P := by
      intro P hP hPi h_coset_prop
      refine ⟨valuation_subring_root_closed_mordell_heights_and_laurent_derivatives P h (2 * n) (by omega) ?_,
        valuation_subring_root_closed_mordell_heights_and_laurent_derivatives P h⁻¹ (2 * n) (by omega) ?_⟩
      · rw [heq]; exact P.pow_mem (twisted_steps_complement_2 P hP hPi h_coset_prop) _
      · rw [inv_pow, heq, ← inv_pow]; exact P.pow_mem (height_division_bound P hP hPi h_coset_prop) _
    have hPL := (b.main_hypotheses_bundle κ K 2 i hK hi1).2
    have h_field_membership_4 : field_membership_via_valuation_subring j h := by
      intro P hP h_coset_prop
      by_cases hPi : ∃ z ∈ P, (i z).order < 0
      · exact (hPf P hP hPi h_coset_prop).1
      · push Not at hPi
        exact hPL P hP hPi h (by omega)
    obtain ⟨h1, h2⟩ := hoff h h_field_membership_4
    have h3 : embed_index_succ = -3 := by omega
    have hg : field_membership_via_valuation_subring j (f * h⁻¹) := by
      intro P hP h_coset_prop
      by_cases hPi : ∃ z ∈ P, (i z).order < 0
      · exact mul_mem (twisted_steps_complement_2 P hP hPi h_coset_prop) (hPf P hP hPi h_coset_prop).2
      · push Not at hPi
        refine hPL P hP hPi _ ?_
        have := HahnSeries.order_mul ((map_ne_zero i).2 (mul_ne_zero rational_in_zmultiples_implies_zero (inv_ne_zero height_bound_with_discriminant_height_and_lattice_definitions)))
          ((map_ne_zero i).2 height_bound_with_discriminant_height_and_lattice_definitions)
        rw [← map_mul, inv_mul_cancel_right₀ height_bound_with_discriminant_height_and_lattice_definitions, hif] at this
        push_cast at this
        omega
    have := HahnSeries.order_mul ((map_ne_zero j).2 (mul_ne_zero rational_in_zmultiples_implies_zero (inv_ne_zero height_bound_with_discriminant_height_and_lattice_definitions)))
      ((map_ne_zero j).2 height_bound_with_discriminant_height_and_lattice_definitions)
    rw [← map_mul, inv_mul_cancel_right₀ height_bound_with_discriminant_height_and_lattice_definitions, differentiability_of_specific_matrix_map] at this
    push_cast at this
    exact (hoff _ hg).1 (by omega)
  · obtain ⟨j', term_yhyhmr, -, -⟩ := eval_exponential_tensor κ K K' n f w q 1 hn hw one_ne_zero zero_character_bounded_denominator (by rw [integral_valued_implies_bounded_denominator, one_pow])
    have hunif : ∃ s', (j' s').order = 1 := ⟨algebraMap K K' s, by rw [term_yhyhmr, hs]⟩
    have hfd := tower_finite_dimensional_mordell_heights_and_laurent_derivatives (combined_field_map t) x y f w n quadratic_form_real_part_nonnegativity hH.2.2 hH.2.1 hw.1 hw.2.1
    obtain ⟨g', hg'⟩ := exists_isomorphism_data κ K' (algebraMap K K' x) j' hfd hunif
    have he := character_action_scalar_multiplication_gauss_sum_identities κ K K' 2 g' n 4 f w i j h_trace_hyp hn hK gauss_valuation_on_polynomials hw hg'
    have e : 2 * n + 1 - n.gcd 4 = g' := by omega
    rwa [e]

end bounded_height_framework.height_bound_conjectures_2.mordell_heights_and_laurent_derivatives
