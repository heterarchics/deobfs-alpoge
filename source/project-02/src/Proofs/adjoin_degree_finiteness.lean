import Proofs.divisor_valuation_additivity

noncomputable section
namespace bounded_height_framework.algebraic_independence_bounding.polynomial_evaluation_bounds_3
open reduced_basis_valuation IntermediateField valuation_bounds_and_frames transcendence_and_valuation
open scoped Classical

variable {k K : Type} [Field k] [Field K] [Algebra k K] [alg_closed_char_zero_with_transcendental_ext k K] (L : conjecture_bundle_reduced_basis_valuation)

omit [alg_closed_char_zero_with_transcendental_ext k K] in
theorem add_is_additive (A B : divisor_data k K) : (A + B).degree_2 = A.degree_2 + B.degree_2 := by
  unfold divisor_data.degree_2; exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

omit [alg_closed_char_zero_with_transcendental_ext k K] in
theorem finrank_mono_2 {S T : Submodule k K} [FiniteDimensional k T] (h : S ≤ T) :
    Module.finrank k S ≤ Module.finrank k T :=
  LinearMap.finrank_le_finrank_of_injective (f := Submodule.inclusion h)
    (Submodule.inclusion_injective h)

include L

theorem ratio_def {x y : K} (hP : height_axioms_hold_transcendence_main_implications) (hxc : ∀ c : k, x ≠ algebraMap k K c)
    (htop : adjoin k ({x, y} : Set K) = ⊤) (n : ℕ) (hN : Module.finrank k⟮x⟯ K ≤ n)
    (hy : element_degree_as_nat k y ≤ n) (f : K) (D : ℕ) (hD : element_degree_as_nat k f + (n + 1) ^ 2 ≤ D) :
    ∃ c c' : Fin (D + 1) × Fin (Module.finrank k⟮x⟯ K) → k,
      (∑ p, c' p • (x ^ (p.1 : ℕ) * y ^ (p.2 : ℕ))) ≠ 0 ∧
      f = (∑ p, c p • (x ^ (p.1 : ℕ) * y ^ (p.2 : ℕ))) /
        ∑ p, c' p • (x ^ (p.1 : ℕ) * y ^ (p.2 : ℕ)) := by
  have hPl := hP k K
  obtain ⟨hrk, hpos⟩ := hPl.rank x hxc
  set N := Module.finrank k⟮x⟯ K with card_def_2
  have hN1 : 0 < N := by omega
  let v : Fin (D + 1) × Fin N → K := fun p => x ^ (p.1 : ℕ) * y ^ (p.2 : ℕ)
  by_cases hf : f = 0
  · refine ⟨0, fun p => if p = (0, ⟨0, hN1⟩) then 1 else 0, ?_, ?_⟩
    · simp
    · simp [hf]
  obtain ⟨search_witness, root_system_nonneg, h_degree_le_5, hxE⟩ := (hPl.le x (element_degree_as_nat k x)).mp le_rfl
  obtain ⟨diophantine_approximation_structure_galois_descent_iterated_boun, h_iterated_bounds_2, approx_bound, h_y_witness⟩ := (hPl.le y (element_degree_as_nat k y)).mp le_rfl
  obtain ⟨valuation_subring_integrality_condition_def, h_integrality, term_zwkoud, hfE⟩ := (hPl.le f (element_degree_as_nat k f)).mp le_rfl
  have h_weighted_sum_nonneg_3 := derivation_nonneg search_witness root_system_nonneg
  have term_picqaf := derivation_nonneg diophantine_approximation_structure_galois_descent_iterated_boun h_iterated_bounds_2
  have h_weighted_sum_5 := derivation_nonneg valuation_subring_integrality_condition_def h_integrality
  let E : divisor_data k K := (D : ℤ) • search_witness + ((N : ℤ) - 1) • diophantine_approximation_structure_galois_descent_iterated_boun + valuation_subring_integrality_condition_def
  have h_deg_le_e : E.degree_2 = (D : ℤ) * search_witness.degree_2 + ((N : ℤ) - 1) * diophantine_approximation_structure_galois_descent_iterated_boun.degree_2 + valuation_subring_integrality_condition_def.degree_2 := by
    simp only [E]; rw [add_is_additive, valuation_additivity_transcendence_and_valuation]
  have h_conjugation : ∀ P, E P = (D : ℤ) * search_witness P + ((N : ℤ) - 1) * diophantine_approximation_structure_galois_descent_iterated_boun P + valuation_subring_integrality_condition_def P := by
    intro P; simp [E]
  have a3 : ∀ P, 0 ≤ valuation_subring_integrality_condition_def P := fun P => by simpa using Finsupp.le_def.mp h_integrality P
  have mono : ∀ (p : Fin (D + 1) × Fin N) (P : valuation_subring_data_reduced_basis_valuation k K),
      P.upper_tail_sup (-((D : ℤ) * search_witness P + ((N : ℤ) - 1) * diophantine_approximation_structure_galois_descent_iterated_boun P)) (v p) := by
    intro p P
    have hx := (L.valuation_ring_membership k K search_witness x).mp hxE P
    have hy' := (L.valuation_ring_membership k K diophantine_approximation_structure_galois_descent_iterated_boun y).mp h_y_witness P
    have h1 := field_valuation_mul L (valuation_pow_multiple L hx p.1) (valuation_pow_multiple L hy' p.2)
    apply val_mono_valuation_algebraic_properties_3 L h1
    have a1 : 0 ≤ search_witness P := by simpa using Finsupp.le_def.mp root_system_nonneg P
    have a2 : 0 ≤ diophantine_approximation_structure_galois_descent_iterated_boun P := by simpa using Finsupp.le_def.mp h_iterated_bounds_2 P
    have exponential_size_bound : ((p.1 : ℕ) : ℤ) ≤ D := by have := p.1.2; omega
    have product_le_exponential : ((p.2 : ℕ) : ℤ) ≤ (N : ℤ) - 1 := by have := p.2.2; omega
    nlinarith
  let V := Submodule.span k (Set.range v)
  have h_norm_bound_13 : V ≤ bounded_element_submodule k E := by
    rw [Submodule.span_le]
    rintro _ ⟨p, rfl⟩
    rw [SetLike.mem_coe, L.valuation_ring_membership k K]
    intro P
    exact val_mono_valuation_algebraic_properties_3 L (mono p P) (by rw [h_conjugation]; linarith [a3 P])
  let W := V.map (LinearMap.mulLeft k f)
  have h_w_le_lift : W ≤ bounded_element_submodule k E := by
    rw [Submodule.map_le_iff_le_comap, Submodule.span_le]
    rintro _ ⟨p, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.mulLeft_apply, L.valuation_ring_membership k K]
    intro P
    have := field_valuation_mul L ((L.valuation_ring_membership k K valuation_subring_integrality_condition_def f).mp hfE P) (mono p P)
    exact val_mono_valuation_algebraic_properties_3 L this (by rw [h_conjugation]; linarith)
  haveI := L.h_finite_dim_7 k K E
  have hli : LinearIndependent k v := (monomials_in_x_y_linearly_independent L hxc htop).comp
    (fun p : Fin (D + 1) × Fin N => ((p.1 : ℕ), p.2))
    (by intro a b h; simp only [Prod.mk.injEq] at h; exact Prod.ext (Fin.ext h.1) h.2)
  have hV : Module.finrank k V = (D + 1) * N := by
    rw [finrank_span_eq_card hli]; simp
  haveI : FiniteDimensional k V := Submodule.finiteDimensional_of_le h_norm_bound_13
  have hW : Module.finrank k W = (D + 1) * N := by
    rw [← hV]
    exact (LinearEquiv.finrank_eq
      (Submodule.equivMapOfInjective _ (mul_right_injective₀ hf) V)).symm
  haveI : FiniteDimensional k W := Submodule.finiteDimensional_of_le h_w_le_lift
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq V W
  have hsup : Module.finrank k ↥(V ⊔ W) ≤ Module.finrank k (bounded_element_submodule k E) :=
    finrank_mono_2 (sup_le h_norm_bound_13 h_w_le_lift)
  have h_e_eq_zero : 0 ≤ E.degree_2 := by
    rw [h_deg_le_e]
    have : (0 : ℤ) ≤ (N : ℤ) - 1 := by omega
    positivity
  have hdim := L.rank_upper_bound_2 k K E h_e_eq_zero
  have hinf : V ⊓ W ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hsum
    rw [h_deg_le_e] at hdim
    have c1 : search_witness.degree_2 ≤ N := by omega
    have c2 : diophantine_approximation_structure_galois_descent_iterated_boun.degree_2 ≤ n := by omega
    have matrix_divisibility_implies_subspace_preservation : (N : ℤ) ≤ n := by exact_mod_cast hN
    have four_element_fin_vector : valuation_subring_integrality_condition_def.degree_2 + ((n : ℤ) + 1) ^ 2 ≤ D := by
      have : (element_degree_as_nat k f : ℤ) + ((n : ℤ) + 1) ^ 2 ≤ D := by exact_mod_cast hD
      linarith
    have shifted_cl_index : (((D + 1) * N : ℕ) : ℤ) + ((D + 1) * N : ℕ) ≤ Module.finrank k (bounded_element_submodule k E) := by
      have := hsup; omega
    push_cast at shifted_cl_index
    nlinarith
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hinf
  obtain ⟨hwV, hz_2⟩ := Submodule.mem_inf.mp hw
  obtain ⟨u, hu, hfu⟩ := Submodule.mem_map.mp hz_2
  rw [LinearMap.mulLeft_apply] at hfu
  have hu0 : u ≠ 0 := by rintro rfl; rw [mul_zero] at hfu; exact hw0 hfu.symm
  obtain ⟨c', hc'⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp hu
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp hwV
  refine ⟨c, c', ?_, ?_⟩
  · show ∑ p, c' p • v p ≠ 0
    rw [hc']; exact hu0
  · show f = (∑ p, c p • v p) / ∑ p, c' p • v p
    rw [hc, hc', ← hfu, mul_div_cancel_right₀ f hu0]

end bounded_height_framework.algebraic_independence_bounding.polynomial_evaluation_bounds_3
