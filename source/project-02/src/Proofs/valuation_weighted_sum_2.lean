import Proofs.height_divisor_axioms
import Proofs.bounded_submodule_norm
import Proofs.integral_value_algebra

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.integral_element_structure

open Module reduced_basis_valuation IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

set_option linter.unusedSectionVars false

namespace full_equivalence_data

variable {L Ω F ι : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [Fintype ι] {t : Ω}

theorem beta_one_in_level_one (b : ring_hom_data L t) {s : ι → F} (hs : s ≠ 0) (l : ι → L) : ∃ c : Ω, c ≠ 0 ∧ b.1 c = 1 ∧
    ∀ V : ValuationSubring F, (∀ a, b.1 a ≤ 1 → algebraMap Ω F a ∈ V) →
      ∃ i, ∃ a ∈ V, ∑ i, card_le_pow_self Ω (l i) * s i = c • (a * s i ^ 1) := by
  refine ⟨1, one_ne_zero, map_one _, fun V hV => ?_⟩
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 hs
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun i => V.valuation (s i)) ⟨i₀, Finset.mem_univ _⟩
  have hp : s i ≠ 0 :=
    (map_ne_zero _).1 (lt_of_lt_of_le (zero_lt_iff.2 ((map_ne_zero _).2 hi₀)) (hi i₀ (Finset.mem_univ _))).ne'
  refine ⟨i, ∑ e, card_le_pow_self Ω (l e) * (s e / s i), sum_mem fun e _ => mul_mem (hV _ (b.b_algebraMap_le_one _))
    ((V.valuation_le_one_iff _).1 ?_), by simp [Finset.sum_mul, mul_assoc, hp]⟩
  rw [map_div₀]
  exact div_le_one_of_le₀ (hi e (Finset.mem_univ _)) zero_le'

theorem finsupp_single_weighted_sum (Z : Finset (valuation_subring_data_reduced_basis_valuation Ω F)) (g : valuation_subring_data_reduced_basis_valuation Ω F → ℝ) :
    (∑ P ∈ Z, Finsupp.single P 1 : divisor_data Ω F).sum (fun P k => (k : ℝ) * g P) = ∑ P ∈ Z, g P := by
  rw [← Finsupp.sum_finset_sum_index (by simp) (by simp [add_mul])]
  simp

end full_equivalence_data

theorem main_result_262 : base_implies_conjecture_7 := by
  intro ⟨hC, hA⟩ h_measure_bound_4 hK hG L Ω K _ _ _ _ _ t x ht hx B hB F _ _ _ _ _ y hy E l hL S hS hd J _ R hR
  have := hx.closed
  have hm := hA.mean L Ω t ht
  choose Q q_bracket_bound pm_identity using fun j => (hB.def_X F y hy _ _ hS.map_ne_x).psi_fibre_iff _ _ (hR j).map_ne_x
  obtain ⟨c, a, Z, c1, rfl, matrix_divisibility_implies_subspace_preservation, four_element_fin_vector⟩ := hG L Ω K t x ht hx F S hS hd (Finset.univ.biUnion Q) (by simp [q_bracket_bound])
  obtain ⟨s1, -, s2⟩ := (h_measure_bound_4 Ω F).1 S hS
  have h1 : ∀ b : ring_hom_data L t, inf_coefficient_bound (fun s : S => (s : F)) 1 b.1 (∑ s : S, card_le_pow_self Ω (c s) * (s : F)) = 1 := fun b => by
    refine IsLeast.csInf_eq ⟨full_equivalence_data.beta_one_in_level_one b hS.map_ne_x c, ?_⟩
    rintro _ ⟨e, -, rfl, he⟩
    obtain ⟨P, hP⟩ := four_element_fin_vector b
    obtain ⟨V, v1, v2⟩ := hK L Ω K t x ht hx F P b
    obtain ⟨i, u, hu, e1⟩ := he (V.comap (algebraMap F K)) fun a ha => by
      have := v1 a ha
      rwa [IsScalarTower.algebraMap_apply Ω F K] at this
    obtain ⟨u1, primrec_snd_unpair⟩ := (v2 u).1 hu
    have witt_vector_generator_root_height_bounds_3_2 := valuation_divisibility_coeff hC (s1 i i.2) P
    have u4 : b.1 (P.val (i * P.frame_K_of_other_place ^ monomial_weight Ω S P)) ≤ center_subring (fun s : S => (s : F)) P b.1 := by
      rw [(s2 P).1, zpow_neg, ← div_eq_mul_inv]
      exact Finset.le_sup (f := fun s : S => b.1 (P.val (s / P.frame_K_of_other_place ^ low (fun s : S => (s : F)) P)))
        (Finset.mem_univ i)
    rw [e1, pow_one, smul_mul_assoc, mul_assoc, P.smul_fst_commutes hC e (by simpa using P.field_valuation_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio u1 witt_vector_generator_root_height_bounds_3_2),
      P.valuation_val_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx u1 witt_vector_generator_root_height_bounds_3_2, map_mul, map_mul] at hP
    have h0 := (hL.size _ (integral_closure_is_integral_element hS) P).to_nat_primrec b
    rw [(hL.cl S hS).2] at h0
    refine le_of_mul_le_mul_right ?_ h0
    rw [one_mul]
    exact hP.symm.trans_le (mul_le_mul_right ((mul_le_of_le_one_left' primrec_snd_unpair).trans u4) _)
  have h2 : ∀ j, scaled_finrank_bilinear_form Ω y B (norm_of_finset K (R j)) (norm_of_finset K S) = -∑ P ∈ Z, step_mean fun b => neg_log (l (norm_of_finset K (R j)) P b) := fun j => by
    have := (pm_identity j c (fun z hz => c1 z (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, hz⟩)) _ rfl).2.2
    rw [show neg_low_s Ω (fun s : S => (s : F)) = monomial_weight Ω S from rfl, matrix_divisibility_implies_subspace_preservation.2.2, full_equivalence_data.finsupp_single_weighted_sum] at this
    simp only [norm_of_vector, h1, valuation_one_eq_zero_reduced_basis_valuation, mass_zero hA ht, zero_mul, add_zero, weighted_sum_sieve_parameters_and_approximation, ← (hL.cl _ (hR j)).2,
      Finset.sum_neg_distrib] at this
    exact this
  refine ⟨_, Z, matrix_divisibility_implies_subspace_preservation, fun α => ?_⟩
  have h3 : ∀ P, (step_mean fun b => neg_log (l (norm_of_finset K (∏ j, R j ^ α j)) P b)) =
      ∑ j, α j * step_mean fun b => neg_log (l (norm_of_finset K (R j)) P b) := fun P => by
    have mul : ∀ T T' : Finset F, finset_nontrivial T → finset_nontrivial T' → (step_mean fun b => neg_log (l (norm_of_finset K (T * T')) P b)) =
        (step_mean fun b => neg_log (l (norm_of_finset K T) P b)) + step_mean fun b => neg_log (l (norm_of_finset K T') P b) := fun T T' h h' => by
      have z := hL.size _ (integral_closure_is_integral_element h) P
      have z' := hL.size _ (integral_closure_is_integral_element h') P
      rw [(hL.add _ _ _ (integral_closure_is_integral_element h) (integral_closure_is_integral_element h') fun V _ => by rw [valuation_of_integral_closure_mul h h', S_bound_add_le_shift]).2,
        ← hm.integral_axioms_2.add _ _ z.2 z'.2]
      exact congrArg _ (funext fun b => log_mul_nonneg (z.to_nat_primrec b).ne' (z'.to_nat_primrec b).ne')
    have one : (step_mean fun b => neg_log (l (norm_of_finset K (1 : Finset F)) P b)) = 0 := by simpa using mul 1 1 finset_one_satisfies_predicate finset_one_satisfies_predicate
    have pow : ∀ T : Finset F, finset_nontrivial T → ∀ n : ℕ, (step_mean fun b => neg_log (l (norm_of_finset K (T ^ n)) P b)) =
        n * step_mean fun b => neg_log (l (norm_of_finset K T) P b) := fun T h n => by
      induction n with
      | zero => simpa using one
      | succ n ih => rw [pow_succ, mul _ _ (h.pow n) h, ih]; push_cast; ring
    induction (Finset.univ : Finset J) using Finset.induction_on with
    | empty => simpa using one
    | insert j A hj ih =>
      rw [Finset.prod_insert hj, Finset.sum_insert hj, mul _ _ ((hR j).pow _) (finset_nontrivial.finprod_2 _ fun i _ => (hR i).pow _),
        ih, pow _ (hR j)]
  simp only [h3]
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib, scaled_finrank_bilinear_form, mono, map_sum, LinearMap.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_sum, ← mul_neg, ← h2, scaled_finrank_bilinear_form, map_smul, LinearMap.smul_apply, Rat.smul_def, Rat.cast_natCast]
  ring

end bounded_height_framework.scheme_height_bounds.integral_element_structure
