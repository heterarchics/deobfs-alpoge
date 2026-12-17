import Proofs.height_divisor_axioms
import Proofs.bounded_submodule_norm

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.integral_element_structure

open Module reduced_basis_valuation IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem single_element_approximation {L : Type} [Infinite L] {p : L → Prop} (h : {c | ¬p c}.Finite) :
    ∃ c : ℕ → L, Function.Injective c ∧ ∀ n, p (c n) :=
  ⟨fun n => h.infinite_compl.natEmbedding _ n, fun _ _ e => (h.infinite_compl.natEmbedding _).injective (Subtype.ext e),
    fun n => not_not.mp (h.infinite_compl.natEmbedding _ n).2⟩

set_option maxHeartbeats 800000 in
theorem axioms_step_to_global_bound : base_implies_global_bound := by
  intro ⟨hC, hA⟩ h_witness_91 h_eval_eq_15 h_extra_35 h_integrality_bounds h_fiber_count h_gen_result L Ω K _ _ _ _ _ t x ht hx B hB F _ _ _ _ _ y hy N u hP hm
  have := hx.closed
  have := ht.l_alg_closed
  obtain ⟨E, l, hL⟩ := h_integrality_bounds L Ω K t x ht hx B hB F y hy
  have hfin := h_fiber_count L Ω K t x ht hx B hB F y hy E l hL N u hP hm
  have hD := h_gen_result L Ω K t x ht hx B hB F y hy E l hL
  obtain ⟨-, hmul, row_op_closed⟩ := h_extra_35 Ω F
  set A := norm_of_finset K ({1, u} : Finset F) with hA'
  have dA : norm_decomposition L Ω F A := integral_closure_is_integral_element (finset_pair_satisfies_predicate u)
  have E_le_A : E A = monomial_weight Ω {1, u} := (hL.cl _ (finset_pair_satisfies_predicate u)).1
  obtain ⟨c, ci, hc⟩ := single_element_approximation hfin
  choose Z h1 h2 h3 using hc
  have frame_derivative_formula : ∀ n n', n ≠ n' → ∀ P ∈ Z n', P.upper_tail_sup 1 (u - card_le_pow_self Ω (c n) - algebraMap Ω F (algebraMap L Ω (c n' - c n))) :=
    fun n n' _ P hP => by
      have : u - card_le_pow_self Ω (c n) - algebraMap Ω F (algebraMap L Ω (c n' - c n)) = u - card_le_pow_self Ω (c n') := by
        simp only [card_le_pow_self, map_sub]; ring
      rw [this]; exact Or.inr (h2 n' P hP).1.ge
  have kernel_nonzero : ∀ n n', n ≠ n' → algebraMap L Ω (c n' - c n) ≠ 0 := fun n n' h =>
    (map_ne_zero _).mpr (sub_ne_zero.mpr fun e => h (ci e).symm)
  have hdis : ∀ s : Finset ℕ, (s : Set ℕ).PairwiseDisjoint Z := fun s n _ n' _ h => by
    refine Finset.disjoint_left.mpr fun P p1 p2 => kernel_nonzero n n' h (P.valuation_algebra_map_one_iff_zero hC.trivial_on_base ?_)
    have := P.val_sub_valuation_algebraic_properties_3 hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation (Or.inr (h2 n P p1).1.ge) (frame_derivative_formula n n' h P p2)
    rwa [sub_sub_cancel] at this
  have hcard : ∀ s : Finset ℕ, ((s.biUnion Z).card : ℤ) = s.card * (monomial_weight Ω ({1, u} : Finset F)).degree_2 := fun s => by
    rw [Finset.card_biUnion (hdis s)]
    push_cast
    rw [Finset.sum_congr rfl fun n _ => (h1 n).card hC]; simp
  have hδ := (row_op_closed u hm).2
  have total_coeff_degree := hL.deg N hP.1
  have hg : 2 * (genus_2 Ω F : ℤ) ≤ (E N).degree_2 := by have := hP.2; rw [total_coeff_degree] at this; exact_mod_cast this
  obtain ⟨k, hk⟩ : ∃ k, k = (E N).degree_2.toNat + 1 := ⟨_, rfl⟩
  obtain ⟨eval2_vanishing_specialized, v1, v2, -, bound_g_by_beta_J⟩ := h_eval_eq_15 Ω F (E N) ((Finset.range k).biUnion Z)
  have scaled_partial_sum_probabilistic_independence_bounds_2 := hL.size N hP.1
  refine ⟨volume_of_submodule (const_map_witt_vector_valuation_filtration_2 fun P : (Finset.range k).biUnion Z => l N P) ((bounded_element_submodule Ω (E N)).map eval2_vanishing_specialized), fun j ν U hI hr => ?_⟩
  obtain ⟨e1, e2⟩ := hL.nat_smul hP.1 dA j
  rw [E_le_A] at e1
  have diagonal_twist := hP.1.add (dA.nat_smul j)
  have hd' : (E (N + (j : ℚ) • A)).degree_2 = (E N).degree_2 + j * (monomial_weight Ω ({1, u} : Finset F)).degree_2 := by
    rw [e1, divisor_data.add_is_additive, degree_nsmul]
  have hP' : nonneg_pairing_def_lipschitz_homomorphism_fiber_function_2 L t y B (N + (j : ℚ) • A) := ⟨diagonal_twist, by
    rw [hL.deg _ diagonal_twist, hd']
    have : 0 ≤ j * (monomial_weight Ω ({1, u} : Finset F)).degree_2 := by positivity
    exact_mod_cast by omega⟩
  obtain ⟨d1, d2⟩ := hD _ hP'
  obtain ⟨d3, two_le_W3_two_pow_2⟩ := d2 ν U hI
  have := hC.h_finite_dim_7 Ω F (E (N + (j : ℚ) • A))
  have nat_equiv_unit_finsupp : U = bounded_element_submodule Ω (E (N + (j : ℚ) • A)) := Submodule.eq_of_le_of_finrank_eq d3 (by exact_mod_cast hr.trans d1.symm)
  have complex_sum_le : ∀ n, ∀ P ∈ Z n, ∀ b, ∀ a ∈ U, b.1 (P.val (a * P.frame_K_of_other_place ^ E N P)) ≤ l N P b * ν b a := fun n P hP b a ha => by
    have := two_le_W3_two_pow_2 b a ha P
    rwa [e1, e2, Finsupp.add_apply, Finsupp.smul_apply, (h2 n P hP).2.1, smul_zero, add_zero, Pi.mul_apply,
      Pi.mul_apply, Pi.pow_apply, Pi.pow_apply, (h2 n P hP).2.2 b, one_pow, mul_one] at this
  obtain ⟨s, hs⟩ : ∃ s, s = Finset.Ico k (k + j) := ⟨_, rfl⟩
  have sc : s.card = j := by simp [hs]
  obtain ⟨ev, period_matrix_col0, between_points_inequality, weight_vector_root_height_bounds_3_3, -⟩ := h_eval_eq_15 Ω F (E (N + (j : ℚ) • A)) (s.biUnion Z)
  have torsion_setup_w_four_eq_zero := weight_vector_root_height_bounds_3_3 (by rw [hcard, sc, hd']; omega)
  rw [← nat_equiv_unit_finsupp] at period_matrix_col0 between_points_inequality torsion_setup_w_four_eq_zero
  obtain ⟨g1, g2⟩ := h_witness_91 L Ω t ht (s.biUnion Z) (fun P => l N P) fun P => scaled_partial_sum_probabilistic_independence_bounds_2 P
  have ceiling_quotient_formula := bounded_norm_inequality_via_kernel hA ht ev hI.1 (by rw [torsion_setup_w_four_eq_zero]; exact g1) fun b v frame_derivative_formula =>
      (norm_le_iff_componentwise fun P : s.biUnion Z => scaled_partial_sum_probabilistic_independence_bounds_2 P.1).mpr fun P => by
    obtain ⟨n, -, hn⟩ := Finset.mem_biUnion.mp P.2
    rw [period_matrix_col0 v frame_derivative_formula, e1, Finsupp.add_apply, Finsupp.smul_apply, (h2 n P hn).2.1, smul_zero, add_zero]
    exact complex_sum_le n P hn b v frame_derivative_formula
  rw [torsion_setup_w_four_eq_zero, g2, Finset.sum_coe_sort (s.biUnion Z) (fun P => step_mean fun b => neg_log (l N P b)),
    Finset.sum_biUnion (hdis s), ← Finset.sum_neg_distrib] at ceiling_quotient_formula
  have degree_formula_local_embedding_approximation := Finset.sum_le_sum (s := s) fun n _ => h3 n
  rw [Finset.sum_const, sc, nsmul_eq_mul] at degree_formula_local_embedding_approximation
  obtain ⟨p, hp⟩ : ∃ p, p = ∏ n ∈ s, (u - card_le_pow_self Ω (c n)) := ⟨_, rfl⟩
  have p0 : p ≠ 0 := hp ▸ Finset.prod_ne_zero_iff.mpr fun n _ => (h1 n).1
  have eval2_hom_from_base : U ⊓ LinearMap.ker ev = bounded_element_submodule Ω (E N - property_closed_under_division Ω p) := by
    rw [between_points_inequality, e1, hp, valuation_finset_prod_valuation_module_main_theorems hC s fun n _ => (h1 n).1, Finset.sum_biUnion (hdis s),
      ← Finset.sum_congr rfl fun n _ => (h1 n).2.2, Finset.sum_add_distrib, Finset.sum_const, sc]
    congr 1; abel
  have hq : ∀ φ, φ ∈ bounded_element_submodule Ω (E N - property_closed_under_division Ω p) ↔ p⁻¹ * φ ∈ bounded_element_submodule Ω (E N) := fun φ => by
    rw [← hmul p (E N) p0, mul_inv_cancel_left₀ p0]
  have em : (U ⊓ LinearMap.ker ev).map (eval2_vanishing_specialized ∘ₗ LinearMap.mulLeft Ω p⁻¹) = (bounded_element_submodule Ω (E N)).map eval2_vanishing_specialized := by
    rw [Submodule.map_comp, eval2_hom_from_base]
    congr 1
    ext ψ
    exact ⟨fun ⟨φ, h, e⟩ => e ▸ (hq φ).mp h, fun h => ⟨p * ψ, (hmul p _ p0 ψ).mpr h, inv_mul_cancel_left₀ p0 ψ⟩⟩
  have unit_shift_lemma := bounded_norm_injective_inequality hA ht (ν' := const_map_witt_vector_valuation_filtration_2 fun P : (Finset.range k).biUnion Z => l N P)
    (eval2_vanishing_specialized ∘ₗ LinearMap.mulLeft Ω p⁻¹) (bounded_submodule_sub hA ht hI.1 (inf_le_left (b := LinearMap.ker ev)))
    (bounded_submodule_sub hA ht (h_witness_91 L Ω t ht _ _ fun P : (Finset.range k).biUnion Z => scaled_partial_sum_probabilistic_independence_bounds_2 P.1).1 le_top) (fun b v hv' => ?_) fun v hv' h0 => ?_
  · rw [em] at unit_shift_lemma; linarith
  · have m := (hq v).mp (eval2_hom_from_base ▸ hv')
    refine (norm_le_iff_componentwise fun P : (Finset.range k).biUnion Z => scaled_partial_sum_probabilistic_independence_bounds_2 P.1).mpr fun P => ?_
    obtain ⟨n', hn', hn⟩ := Finset.mem_biUnion.mp P.2
    have hpP : P.1.upper_tail_sup 0 p ∧ b.1 (P.1.val p) = 1 := by
      rw [hp]
      refine Finset.prod_induction _ (fun z => P.1.upper_tail_sup 0 z ∧ b.1 (P.1.val z) = 1) (fun a a' q q' =>
        ⟨by simpa using P.1.field_valuation_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio q.1 q'.1, by
          rw [P.1.valuation_val_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx q.1 q'.1, map_mul, q.2, q'.2, one_mul]⟩)
        ⟨Or.inr (P.1.height_one_valuation_one hC.valuation_log_index_multiplicative_height_valuation_decompositio).ge, ?_⟩ fun n hns => ?_
      · rw [← map_one (algebraMap Ω F), P.1.val_algebraMap_eq_id hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx, map_one]
      · have nn : n ≠ n' := by
          have := Finset.mem_range.mp hn'
          have := (Finset.mem_Ico.mp (hs ▸ hns)).1
          omega
        have q := frame_derivative_formula n n' nn P hn
        refine ⟨?_, ?_⟩
        · have := hC.multiplicative_to_additive_valuation Ω F P.1 0 _ _ (P.1.val_mono_valuation_algebraic_properties_3 zero_le_one q)
            (P.1.zero_algebraMap hC.trivial_on_base (algebraMap L Ω (c n' - c n)))
          rwa [sub_add_cancel] at this
        · rw [P.1.val_one_eq hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx q]
          exact b.2.1 _ (sub_ne_zero.mpr fun e => nn (ci e).symm)
    have := complex_sum_le n' P hn b v hv'.1
    rw [← mul_inv_cancel_left₀ p0 v, mul_assoc, P.1.valuation_val_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx hpP.1
      (valuation_divisibility_coeff hC m P), map_mul, hpP.2, one_mul, mul_inv_cancel_left₀ p0] at this
    rwa [LinearMap.comp_apply, LinearMap.mulLeft_apply, v1 _ m]
  · have m : p⁻¹ * v ∈ bounded_element_submodule Ω (E N) ⊓ LinearMap.ker eval2_vanishing_specialized := ⟨(hq v).mp (eval2_hom_from_base ▸ hv'), h0⟩
    rw [v2, hC.neg_degree_trivial Ω F _ (by
      rw [bound_g_by_beta_J, hcard, Finset.card_range]
      have : (E N).degree_2 < k := by omega
      nlinarith)] at m
    exact (mul_eq_zero.mp m).resolve_left (inv_ne_zero p0)

end bounded_height_framework.scheme_height_bounds.integral_element_structure
