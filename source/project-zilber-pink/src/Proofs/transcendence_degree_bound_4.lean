import Mathlib
import Proofs.ideal_transcendence_geometry
import Proofs.germ_transcendence_foundation
import Proofs.analytic_foundation_beta
import Proofs.modular_form_representation
import Proofs.discriminant_cusp_form
import Proofs.sl2_matrix_divisibility
import Proofs.hecke_algebraicity
import Proofs.cross_product_omega_span

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ideal_geometry_conjectures.Z.combined_six_hypotheses_bundle

open abc_analytic_foundation (j_related_by_hecke j_invariant_of_algebraic_tau complex_affine_variety)
open Classical

theorem inductive_step_inductive_transcendence_bound {A : ℝ} {B : ℕ} (hA : 1 ≤ A) (hU : elliptic_torsion_conjecture.height_bound_property_elliptic_torsion_conjecture A B) (h_meromorphic_entries : counting_to_analytic_path)
    (h_deriv_bound_5 : ideal_geometry_conjectures.derivation_algebraic_independence_bound) (hK2 : subharmonic_constancy) (h_one_le_pow : base_case_prop) (residue_ring_hom : residue_ring_homomorphism) (n : ℕ) (ih : ∀ n' < n, main_theorem_statement_general n') :
    transcendence_degree_bound_w0 n := by
  intro K0 hK0 x r construction_bound halg
  by_cases hrn : r < n
  · obtain ⟨x', T, main_structure_valuation_subgroup_factorization, a, quadratic_form_bound_span, -, valuation_cond, hrk, hT, h_q_2, homogeneous_form_eval_diophantine_approximation_main_2⟩ :=
      hK2 A B hA hU h_meromorphic_entries n K0 hK0 x r hrn construction_bound halg
    rw [← hrk]
    refine residue_ring_hom h_deriv_bound_5 n ih K0 hK0 x' r valuation_cond T main_structure_valuation_subgroup_factorization a quadratic_form_bound_span hT h_q_2 ?_
    filter_upwards [homogeneous_form_eval_diophantine_approximation_main_2] with m hm
    obtain ⟨h_approx_cond_3, g, z, h_intro_b, norm_nonneg_z⟩ := hm
    exact ⟨h_approx_cond_3, g, z, h_intro_b, norm_nonneg_z, h_one_le_pow h_deriv_bound_5 n K0 hK0 T main_structure_valuation_subgroup_factorization a (extend_polynomials_to_complex quadratic_form_bound_span) g z (x' m) h_approx_cond_3 h_intro_b norm_nonneg_z⟩
  · have h1 : (n : ℕ∞) ≤ (r : ℕ∞) := by exact_mod_cast (not_lt.mp hrn)
    exact le_trans h1 le_self_add

theorem strong_induction_conclusion {A : ℝ} {B : ℕ} (hA : 1 ≤ A) (hU : elliptic_torsion_conjecture.height_bound_property_elliptic_torsion_conjecture A B) (h_meromorphic_entries : counting_to_analytic_path)
    (h_deriv_bound_5 : ideal_geometry_conjectures.derivation_algebraic_independence_bound) (hK1 : adjoin_range_T) (hK2 : subharmonic_constancy) (h_one_le_pow : base_case_prop) (residue_ring_hom : residue_ring_homomorphism) : ∀ n, main_theorem_statement_general n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih => exact hK1 n (inductive_step_inductive_transcendence_bound hA hU h_meromorphic_entries h_deriv_bound_5 hK2 h_one_le_pow residue_ring_hom n ih)

theorem combined_hypotheses_main_result : combined_hypotheses_germ_foundation := by
  intro h_deriv_bound_5 hK1 hK2 h_one_le_pow residue_ring_hom A B hA hU h_meromorphic_entries n
  exact strong_induction_conclusion hA hU h_meromorphic_entries h_deriv_bound_5 hK1 hK2 h_one_le_pow residue_ring_hom n

theorem hecke_j_relation_base_case (z : ℂ) : j_related_by_hecke 1 z z := by
  obtain ⟨τ, hτ⟩ := abc_analytic_foundation.J.j_hecke_relation_j_invariant_3 z
  exact ⟨τ, τ, by simp, hτ.symm, hτ.symm⟩

theorem bounded_coordinate_growth_for_sets {n : ℕ} (Y : Set (Fin n → ℂ)) : ideal_geometry_conjectures.bounded_coordinate_growth Y n :=
  ⟨Finset.univ, by simp, fun i =>
    Or.inr ⟨i, Finset.mem_univ i, 1, fun x _ => hecke_j_relation_base_case (x i)⟩⟩

theorem ideal_transcendence_degree_at_most_n {n : ℕ} (q : Ideal (MvPolynomial (Fin n) ℂ)) : ideal_geometry_conjectures.ideal_transcendence_degree q ≤ n := by
  unfold ideal_geometry_conjectures.ideal_transcendence_degree
  have h1 : Algebra.trdeg ℂ (MvPolynomial (Fin n) ℂ ⧸ q) ≤
      Algebra.trdeg ℂ (MvPolynomial (Fin n) ℂ) :=
    trdeg_le_of_surjective (Ideal.Quotient.mkₐ ℂ q) Ideal.Quotient.mk_surjective
  have h2 : Algebra.trdeg ℂ (MvPolynomial (Fin n) ℂ) = n := by
    rw [MvPolynomial.trdeg_of_isDomain]
    simp
  rw [h2] at h1
  have h3 := Cardinal.toNat_le_toNat h1 Cardinal.natCast_lt_aleph0
  simpa using h3

theorem ideal_defect_bounded_by_n {n : ℕ} (q : Ideal (MvPolynomial (Fin n) ℂ)) :
    -(n : ℤ) ≤ ideal_geometry_conjectures.codimension_irreducible_component_dimension_3 q ∧ ideal_geometry_conjectures.codimension_irreducible_component_dimension_3 q ≤ n := by
  unfold ideal_geometry_conjectures.codimension_irreducible_component_dimension_3
  have h1 : sInf {r : ℕ | ideal_geometry_conjectures.bounded_coordinate_growth (complex_affine_variety q) r} ≤ n := Nat.sInf_le (bounded_coordinate_growth_for_sets _)
  have h2 := ideal_transcendence_degree_at_most_n q
  generalize sInf {r : ℕ | ideal_geometry_conjectures.bounded_coordinate_growth (complex_affine_variety q) r} = s at h1 ⊢
  generalize ideal_geometry_conjectures.ideal_transcendence_degree q = d at h2 ⊢
  constructor <;> omega

theorem coarsening_implies_minimal_finiteness_inductive_transcendence_bound : ideal_geometry_conjectures.Z.operator_trace_invariance := by
  intro one_point_weighted_sum_probabilistic_independence_bounds n p hp
  choose Qs hQs hcov using fun e : ℤ => one_point_weighted_sum_probabilistic_independence_bounds n p hp e
  refine Set.Finite.subset ((Finset.Icc (-(n : ℤ) + 1) (n + 1)).finite_toSet.biUnion
    fun e _ => (Qs e).finite_toSet) ?_
  rintro q ⟨hq, hpq, h_alg_independent_2⟩
  have hb := ideal_defect_bounded_by_n q
  obtain ⟨q', h_cov_2, approximation_bound_4⟩ := hcov (ideal_geometry_conjectures.codimension_irreducible_component_dimension_3 q + 1) q hq hpq (by omega)
  have q_eq_q : q' = q := by
    by_contra kernel_nonzero
    have hlt : q' < q := lt_of_le_of_ne approximation_bound_4 kernel_nonzero
    have h1 := h_alg_independent_2 q' (hQs _ q' h_cov_2).1 (hQs _ q' h_cov_2).2.1 hlt
    have h2 := (hQs _ q' h_cov_2).2.2
    omega
  rw [q_eq_q] at h_cov_2
  exact Set.mem_biUnion (x := ideal_geometry_conjectures.codimension_irreducible_component_dimension_3 q + 1)
    (by rw [Finset.coe_Icc, Set.mem_Icc]; constructor <;> omega) (Finset.mem_coe.mpr h_cov_2)


theorem algebraic_dependence_transitive_inductive_transcendence_bound {N M : ℕ} {x y w : ℂ} (h1 : j_related_by_hecke N x y) (h2 : j_related_by_hecke M y w) :
    ∃ K : ℕ, j_related_by_hecke K x w :=
  abc_analytic_foundation.J.hecke_relation_transitivity N M x y w h1 h2

theorem algebraic_dependence_preserves_transcendental {N : ℕ} {x y : ℂ} (h : j_related_by_hecke N x y) (hx : j_invariant_of_algebraic_tau x) : j_invariant_of_algebraic_tau y :=
  (abc_analytic_foundation.J.hecke_relation_preserves_algebraic_conjugacy_hecke_relation_j_invariant N x y h).1 hx

theorem self_dependence_implies_transcendental {N : ℕ} {x : ℂ} (hN : 2 ≤ N) (h : j_related_by_hecke N x x) : j_invariant_of_algebraic_tau x :=
  (abc_analytic_foundation.J.lattice_pair_existence_for_algebraic_conjugates x).2 ⟨N, hN, h⟩

theorem transcendental_implies_not_algebraic {x : ℂ} (hx : j_invariant_of_algebraic_tau x) : x ∈ algebraicClosure ℚ ℂ := by
  obtain ⟨N, hN, h⟩ := (abc_analytic_foundation.J.lattice_pair_existence_for_algebraic_conjugates x).1 hx
  exact abc_analytic_foundation.C.solutions_are_algebraic_abc_hecke_algebraicity_2 N hN x h

theorem adjoin_finset_countable (s : Finset ℂ) :
    Countable (IntermediateField.adjoin ℚ (s : Set ℂ)) := by
  rw [← Cardinal.mk_le_aleph0_iff]
  refine (IntermediateField.cardinalMk_adjoin_le (F := ℚ) (s : Set ℂ)).trans ?_
  exact sup_le (sup_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl

theorem adjoin_finset_finitely_generated (s : Finset ℂ) : (IntermediateField.adjoin ℚ (s : Set ℂ)).FG := ⟨s, rfl⟩

theorem transcendence_basis_characterization_inductive_transcendence_bound {n : ℕ} (x : Fin n → ℂ) (r : ℕ) :
    tuple_relation_property_singleton x r ↔ ∃ T : Finset (Fin n), T.card ≤ r ∧
      ∀ i, j_invariant_of_algebraic_tau (x i) ∨ ∃ a ∈ T, ∃ N : ℕ, j_related_by_hecke N (x a) (x i) := by
  unfold tuple_relation_property_singleton ideal_geometry_conjectures.bounded_coordinate_growth
  constructor
  · rintro ⟨T, hT, h⟩
    refine ⟨T, hT, fun i => ?_⟩
    rcases h i with ⟨c, hc, hcx⟩ | ⟨a, ha, N, hN⟩
    · left
      rw [hcx x (Set.mem_singleton x)]
      exact hc
    · exact Or.inr ⟨a, ha, N, hN x (Set.mem_singleton x)⟩
  · rintro ⟨T, hT, h⟩
    refine ⟨T, hT, fun i => ?_⟩
    rcases h i with hc | ⟨a, ha, N, hN⟩
    · exact Or.inl ⟨x i, hc, fun y hy => by rw [Set.mem_singleton_iff.mp hy]⟩
    · exact Or.inr ⟨a, ha, N, fun y hy => by rw [Set.mem_singleton_iff.mp hy]; exact hN⟩

theorem prime_ideal_no_uniform_dependence {n : ℕ} (h_specialization : prime_ideal_specialization_existence) (bounded_growth_height : bounded_growth_height_transcendence) (p : Ideal (MvPolynomial (Fin n) ℂ))
    (hp : p.IsPrime) (T' : Finset (Fin n)) (hT' : minimal_coordinate_set p T') :
    ∀ i ∈ T', ∀ k ∈ T', ∀ N : ℕ, ¬ ∀ y ∈ complex_affine_variety p, abc_analytic_foundation.projection_pair_data N y i k := by
  intro i hi k hk N cubic_diophantine_bound_for_helper_fn
  obtain ⟨x, hxV, -, hxg⟩ := h_specialization n p hp _ (adjoin_finset_countable ∅)
  have exists_integer_valued_element_sharing_kernel := (bounded_growth_height n p hp x hxV hxg).2
  have hrel := cubic_diophantine_bound_for_helper_fn x hxV
  have hle : tuple_relation_property_singleton x (T'.card - 1) := by
    rw [transcendence_basis_characterization_inductive_transcendence_bound]
    by_cases hik : i = k
    · rw [← hik] at hrel
      have preservation : j_invariant_of_algebraic_tau (x i) := self_dependence_implies_transcendental (hrel.2 rfl) hrel.1
      refine ⟨T'.erase i, by rw [Finset.card_erase_of_mem hi], fun j => ?_⟩
      rcases hT'.1 j with ⟨c, hc, hcx⟩ | ⟨a, ha, M, haM⟩
      · left
        rw [hcx x hxV]
        exact hc
      · by_cases hai : a = i
        · rw [hai] at haM
          exact Or.inl (algebraic_dependence_preserves_transcendental (haM x hxV) preservation)
        · exact Or.inr ⟨a, Finset.mem_erase.mpr ⟨hai, ha⟩, M, haM x hxV⟩
    · refine ⟨T'.erase k, by rw [Finset.card_erase_of_mem hk], fun j => ?_⟩
      rcases hT'.1 j with ⟨c, hc, hcx⟩ | ⟨a, ha, M, haM⟩
      · left
        rw [hcx x hxV]
        exact hc
      · by_cases hak : a = k
        · rw [hak] at haM
          obtain ⟨K, hK⟩ := algebraic_dependence_transitive_inductive_transcendence_bound hrel.1 (haM x hxV)
          exact Or.inr ⟨i, Finset.mem_erase.mpr ⟨hik, hi⟩, K, hK⟩
        · exact Or.inr ⟨a, Finset.mem_erase.mpr ⟨hak, ha⟩, M, haM x hxV⟩
  have h1 : ideal_geometry_conjectures.bounded_coordinate_growth (complex_affine_variety p) (T'.card - 1) := (exists_integer_valued_element_sharing_kernel _).mpr hle
  have h2 := Nat.sInf_le (show T'.card - 1 ∈ {r : ℕ | ideal_geometry_conjectures.bounded_coordinate_growth (complex_affine_variety p) r} from h1)
  rw [← hT'.2] at h2
  have h3 : 0 < T'.card := Finset.card_pos.mpr ⟨i, hi⟩
  omega

noncomputable def analytic_subset {n : ℕ} (T' : Finset (Fin n)) (u : Fin n → ℂ) : Fin T'.card → ℂ :=
  fun a => u (T'.equivFin.symm a)

theorem restrict_to_finset_consistent {n : ℕ} (T' : Finset (Fin n)) (u : Fin n → ℂ) (t : Fin n) (ht : t ∈ T') :
    analytic_subset T' u (T'.equivFin ⟨t, ht⟩) = u t := by
  simp [analytic_subset]

noncomputable def dependent_index_selector {n : ℕ} (T' : Finset (Fin n)) (u : Fin n → ℂ) (t : Fin n) :
    Finset (Fin T'.card) :=
  if h : t ∈ T' then {T'.equivFin ⟨t, h⟩}
  else if h2 : ∃ b, b ∈ T' ∧ ∃ M : ℕ, j_related_by_hecke M (u b) (u t) then
    {T'.equivFin ⟨h2.choose, h2.choose_spec.1⟩}
  else ∅

theorem dependent_index_selector_card_le_one {n : ℕ} (T' : Finset (Fin n)) (u : Fin n → ℂ) (t : Fin n) :
    (dependent_index_selector T' u t).card ≤ 1 := by
  unfold dependent_index_selector
  split_ifs <;> simp

theorem eval_trunc_preserves_degree {n : ℕ} {p : Ideal (MvPolynomial (Fin n) ℂ)} {T' : Finset (Fin n)}
    (hT : coordinate_constancy_or_boundedness (complex_affine_variety p) T') {u : Fin n → ℂ} (hu : u ∈ complex_affine_variety p) {r : ℕ} (hr : tuple_relation_property_singleton u r) :
    tuple_relation_property_singleton (analytic_subset T' u) r := by
  rw [transcendence_basis_characterization_inductive_transcendence_bound] at hr ⊢
  obtain ⟨bounded_degree_condition_witness_weighted_valuation, hTm, exists_integer_valued_element_sharing_kernel⟩ := hr
  refine ⟨bounded_degree_condition_witness_weighted_valuation.biUnion (dependent_index_selector T' u), ?_, fun j => ?_⟩
  · refine le_trans Finset.card_biUnion_le (le_trans ?_ hTm)
    calc ∑ t ∈ bounded_degree_condition_witness_weighted_valuation, (dependent_index_selector T' u t).card ≤ ∑ _t ∈ bounded_degree_condition_witness_weighted_valuation, 1 :=
          Finset.sum_le_sum fun t _ => dependent_index_selector_card_le_one T' u t
      _ = bounded_degree_condition_witness_weighted_valuation.card := by simp
  · rcases exists_integer_valued_element_sharing_kernel (T'.equivFin.symm j) with preservation | ⟨t, ht, N, hN⟩
    · exact Or.inl preservation
    · by_cases htT : t ∈ T'
      · refine Or.inr ⟨T'.equivFin ⟨t, htT⟩, Finset.mem_biUnion.mpr ⟨t, ht, ?_⟩, N, ?_⟩
        · unfold dependent_index_selector
          rw [dif_pos htT]
          exact Finset.mem_singleton_self _
        · rw [restrict_to_finset_consistent]
          exact hN
      · by_cases h2 : ∃ b, b ∈ T' ∧ ∃ M : ℕ, j_related_by_hecke M (u b) (u t)
        · obtain ⟨K, hK⟩ := algebraic_dependence_transitive_inductive_transcendence_bound h2.choose_spec.2.choose_spec hN
          refine Or.inr ⟨T'.equivFin ⟨h2.choose, h2.choose_spec.1⟩,
            Finset.mem_biUnion.mpr ⟨t, ht, ?_⟩, K, ?_⟩
          · unfold dependent_index_selector
            rw [dif_neg htT, dif_pos h2]
            exact Finset.mem_singleton_self _
          · rw [restrict_to_finset_consistent]
            exact hK
        · rcases hT t with ⟨c, hc, hcx⟩ | ⟨a, ha, M, haM⟩
          · rw [hcx u hu] at hN
            exact Or.inl (algebraic_dependence_preserves_transcendental hN hc)
          · exact absurd ⟨a, ha, M, haM u hu⟩ h2

theorem is_algebraic_of_subfield {K1 K2 : Type} [Field K1] [Field K2] [Algebra K1 ℂ] [Algebra K2 ℂ]
    (S1 : IntermediateField K1 ℂ) (extended_structure_polynomial_ring_hom_triangulation : IntermediateField K2 ℂ) (h : ∀ z ∈ S1, z ∈ extended_structure_polynomial_ring_hom_triangulation) {y : ℂ}
    (hy : IsAlgebraic S1 y) : IsAlgebraic extended_structure_polynomial_ring_hom_triangulation y := by
  let i : S1 →+* extended_structure_polynomial_ring_hom_triangulation :=
    { toFun := fun a => ⟨a.1, h a.1 a.2⟩
      map_one' := Subtype.ext rfl
      map_mul' := fun _ _ => Subtype.ext rfl
      map_zero' := Subtype.ext rfl
      map_add' := fun _ _ => Subtype.ext rfl }
  obtain ⟨P, hP, h_deriv_approx⟩ := hy
  refine ⟨P.map i, (Polynomial.map_ne_zero_iff i.injective).mpr hP, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  rw [Polynomial.aeval_def] at h_deriv_approx
  have hc : (algebraMap extended_structure_polynomial_ring_hom_triangulation ℂ).comp i = algebraMap S1 ℂ := RingHom.ext fun _ => rfl
  rw [hc]
  exact h_deriv_approx

theorem range_adjoin_algebraic {n : ℕ} (valuation_power_ratio : polynomial_nor_bound) {p : Ideal (MvPolynomial (Fin n) ℂ)} {T' : Finset (Fin n)}
    (hT : coordinate_constancy_or_boundedness (complex_affine_variety p) T') {u : Fin n → ℂ} (hu : u ∈ complex_affine_variety p) (K0 : IntermediateField ℚ ℂ) :
    ∀ z ∈ Set.range u, IsAlgebraic (IntermediateField.adjoin K0 (Set.range (analytic_subset T' u))) z := by
  set E := IntermediateField.adjoin K0 (Set.range (analytic_subset T' u)) with hE
  let lie_algebra_map_structure : IntermediateField E ℂ := algebraicClosure E ℂ
  have h_t2_in_e : ∀ z ∈ E, z ∈ lie_algebra_map_structure := fun z hz => by
    have h1 : IsAlgebraic E (algebraMap E ℂ ⟨z, hz⟩) := isAlgebraic_algebraMap _
    exact (mem_algebraicClosure_iff (F := E) (E := ℂ)).mpr h1
  have hqb : ∀ z ∈ algebraicClosure ℚ ℂ, z ∈ lie_algebra_map_structure := fun z hz => by
    have h1 : IsAlgebraic ℚ z := (mem_algebraicClosure_iff (F := ℚ) (E := ℂ)).mp hz
    exact (mem_algebraicClosure_iff (F := E) (E := ℂ)).mpr (h1.tower_top E)
  have h_sum_elim_comp : ∀ y : ℂ, IsAlgebraic lie_algebra_map_structure y → IsAlgebraic E y := fun y hy => hy.restrictScalars (R := E)
  let intermediate_field : IntermediateField abc_analytic_foundation.algebraic_closure_Q_in_C ℂ :=
    { carrier := (lie_algebra_map_structure : Set ℂ)
      mul_mem' := fun ha hb => lie_algebra_map_structure.mul_mem ha hb
      one_mem' := lie_algebra_map_structure.one_mem
      add_mem' := fun ha hb => lie_algebra_map_structure.add_mem ha hb
      zero_mem' := lie_algebra_map_structure.zero_mem
      algebraMap_mem' := fun z => hqb z z.2
      inv_mem' := fun x hx => lie_algebra_map_structure.inv_mem hx }
  rintro _ ⟨j, rfl⟩
  by_cases hj : j ∈ T'
  · have h1 : u j ∈ E := by
      apply IntermediateField.subset_adjoin
      exact ⟨T'.equivFin ⟨j, hj⟩, restrict_to_finset_consistent T' u j hj⟩
    exact (mem_algebraicClosure_iff (F := E) (E := ℂ)).mp (h_t2_in_e _ h1)
  · rcases hT j with ⟨c, hc, hcx⟩ | ⟨a, ha, M, haM⟩
    · rw [← hcx u hu] at hc
      exact (mem_algebraicClosure_iff (F := E) (E := ℂ)).mp (hqb _ (transcendental_implies_not_algebraic hc))
    · have h1 := valuation_power_ratio M (u a) (u j) (haM u hu)
      have hua : u a ∈ lie_algebra_map_structure := h_t2_in_e _ (IntermediateField.subset_adjoin _ _
        ⟨T'.equivFin ⟨a, ha⟩, restrict_to_finset_consistent T' u a ha⟩)
      have hle : IntermediateField.adjoin abc_analytic_foundation.algebraic_closure_Q_in_C {u a} ≤ intermediate_field :=
        IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hua)
      exact h_sum_elim_comp _ (is_algebraic_of_subfield _ lie_algebra_map_structure (fun z hz => hle hz) h1)

theorem adjoin_range_monotone_trunc {n : ℕ} (valuation_hyp : ideal_geometry_conjectures.S.valuation_of_invariant_element) (valuation_power_ratio : polynomial_nor_bound) {p : Ideal (MvPolynomial (Fin n) ℂ)}
    {T' : Finset (Fin n)} (hT : coordinate_constancy_or_boundedness (complex_affine_variety p) T') {u : Fin n → ℂ} (hu : u ∈ complex_affine_variety p)
    (K0 : IntermediateField ℚ ℂ) :
    ideal_geometry_conjectures.rank_in_subset K0 (Set.range u) ≤ ideal_geometry_conjectures.rank_in_subset K0 (Set.range (analytic_subset T' u)) := by
  have h := valuation_hyp K0 ℂ (Set.range u) (Set.range (analytic_subset T' u)) (range_adjoin_algebraic valuation_power_ratio hT hu K0)
  rw [← h]
  exact Matroid.eRk_mono _ Set.subset_union_left

theorem aeval_germ_commutes_inductive_transcendence_bound {K0 : Type} [Field K0] [Algebra K0 ℂ] [Algebra K0 (germ_abbrev ℂ)]
    (h0 : ∀ a : K0, algebraMap K0 (germ_abbrev ℂ) a =
      (Filter.Germ.ofFun (fun _ => algebraMap K0 ℂ a) : germ_abbrev ℂ))
    {σ : Type} (v : σ → ℕ → ℂ) (F : MvPolynomial σ K0) :
    MvPolynomial.aeval (fun a => (Filter.Germ.ofFun (v a) : germ_abbrev ℂ)) F =
      (Filter.Germ.ofFun (fun m => MvPolynomial.aeval (fun a => v a m) F) : germ_abbrev ℂ) := by
  induction F using MvPolynomial.induction_on
  next a =>
    simp only [MvPolynomial.aeval_C, h0]
  next f g hf hg =>
    simp only [map_add, hf, hg]
    rfl
  next f i hf =>
    simp only [map_mul, MvPolynomial.aeval_X, hf]
    rfl

theorem alg_indep_rank_bound {K L : Type} [Field K] [Field L] [Algebra K L] {ι : Type} (v : ι → L)
    (d : ℕ) (not_indep_x : ∀ S : Finset ι, S.card = d + 1 → ¬ AlgebraicIndependent K (fun a : S => v a)) :
    (AlgebraicIndependent.matroid K L).eRk (Set.range v) ≤ d := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨I, hI⟩ := (AlgebraicIndependent.matroid K L).exists_isBasis' (Set.range v)
  have hIc := hI.encard_eq_eRk
  have hk : ((d + 1 : ℕ) : ℕ∞) ≤ I.encard := by
    rw [hIc]
    push_cast
    exact Order.add_one_le_of_lt hlt
  obtain ⟨J, hJI, height_sum_bound_6⟩ := Set.exists_subset_encard_eq hk
  have h_indep_subset_2 : AlgebraicIndependent K (fun z : J => (z : L)) := hI.indep.subset hJI
  have h_index_set_def : J ⊆ Set.range v := hJI.trans hI.subset
  have finite_encard : J.Finite := Set.finite_of_encard_eq_coe height_sum_bound_6
  have j_nonzero : J.Nonempty := Set.nonempty_of_encard_ne_zero (by rw [height_sum_bound_6]; simp)
  obtain ⟨z0, norm_nonneg_z⟩ := j_nonzero
  obtain ⟨i0, -⟩ := h_index_set_def norm_nonneg_z
  have : Nonempty ι := ⟨i0⟩
  have hg : ∀ z ∈ J, v (Function.invFun v z) = z := fun z hz => Function.invFun_eq (h_index_set_def hz)
  let S : Finset ι := finite_encard.toFinset.image (Function.invFun v)
  have hinj : Set.InjOn (Function.invFun v) J := fun z hz z' hz' h => by
    rw [← hg z hz, ← hg z' hz', h]
  have hS : S.card = d + 1 := by
    rw [Finset.card_image_of_injOn (by rw [Set.Finite.coe_toFinset]; exact hinj)]
    have h1 := finite_encard.encard_eq_coe_toFinset_card
    rw [height_sum_bound_6] at h1
    exact_mod_cast h1.symm
  apply not_indep_x S hS
  have hS' : ∀ a ∈ S, v a ∈ J ∧ Function.invFun v (v a) = a := by
    intro a ha
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp ha
    have hzJ : z ∈ J := (Set.Finite.mem_toFinset finite_encard).mp hz
    rw [hg z hzJ]
    exact ⟨hzJ, rfl⟩
  let φ : S → J := fun a => ⟨v a, (hS' a.1 a.2).1⟩
  have hφ : Function.Injective φ := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ h
    have h1 : v a = v b := congrArg Subtype.val h
    apply Subtype.ext
    change a = b
    rw [← (hS' a ha).2, ← (hS' b hb).2, h1]
  exact h_indep_subset_2.comp φ hφ

theorem transcendence_degree_bound_inductive_transcendence_bound {K0 : IntermediateField ℚ ℂ} {m : ℕ} (x : ℕ → Fin m → ℂ) (d : ℕ)
    (not_indep_x : ∀ S : Finset (Fin m), S.card = d + 1 → ∃ F : MvPolynomial S K0, F ≠ 0 ∧
      ∀ k, MvPolynomial.aeval (fun a : S => x k a) F = 0) :
    germ_transcendence_degree_germ_foundation K0 (Set.range (sequence_to_germ_tuple x)) ≤ d := by
  letI : Algebra K0 (germ_abbrev ℂ) := (complex_germ_coe.comp (algebraMap K0 ℂ)).toAlgebra
  refine alg_indep_rank_bound (K := K0) (sequence_to_germ_tuple x) d ?_
  intro S hS hind
  obtain ⟨F, hF, h_normalized_ratio⟩ := not_indep_x S hS
  apply hF
  refine (algebraicIndependent_iff.mp hind) F ?_
  have h1 := aeval_germ_commutes_inductive_transcendence_bound (K0 := K0) (fun _ => rfl) (fun (a : S) (k : ℕ) => x k a) F
  have h2 : (fun a : S => sequence_to_germ_tuple x a) =
      (fun a : S => (Filter.Germ.ofFun (fun k => x k a) : germ_abbrev ℂ)) := rfl
  rw [h2, h1]
  simp only [h_normalized_ratio]
  rfl

theorem exists_renamed_poly_in_ideal {n : ℕ} (p : Ideal (MvPolynomial (Fin n) ℂ)) {m : ℕ} (e : Fin m → Fin n)
    (S : Finset (Fin m)) (hS : S.card = ideal_geometry_conjectures.ideal_transcendence_degree p + 1) :
    ∃ G : MvPolynomial S ℂ, G ≠ 0 ∧ MvPolynomial.rename (fun a : S => e a) G ∈ p := by
  by_contra hcon
  have phi_vanishes_on_const : ∀ G : MvPolynomial S ℂ, G ≠ 0 → MvPolynomial.rename (fun a : S => e a) G ∉ p :=
    fun G hG hmem => hcon ⟨G, hG, hmem⟩
  have key : ∀ G : MvPolynomial S ℂ,
      MvPolynomial.aeval (fun a : S => Ideal.Quotient.mkₐ ℂ p (MvPolynomial.X (e a))) G =
        Ideal.Quotient.mkₐ ℂ p (MvPolynomial.rename (fun a : S => e a) G) := by
    intro G
    calc MvPolynomial.aeval (fun a : S => Ideal.Quotient.mkₐ ℂ p (MvPolynomial.X (e a))) G
        = MvPolynomial.aeval ((fun i => Ideal.Quotient.mkₐ ℂ p (MvPolynomial.X i)) ∘
            fun a : S => e a) G := rfl
      _ = MvPolynomial.aeval (fun i => Ideal.Quotient.mkₐ ℂ p (MvPolynomial.X i))
            (MvPolynomial.rename (fun a : S => e a) G) := (MvPolynomial.aeval_rename _ _ _).symm
      _ = Ideal.Quotient.mkₐ ℂ p (MvPolynomial.rename (fun a : S => e a) G) := by
          rw [← MvPolynomial.comp_aeval, AlgHom.comp_apply, MvPolynomial.aeval_X_left_apply]
  have hind : AlgebraicIndependent ℂ
      (fun a : S => Ideal.Quotient.mkₐ ℂ p (MvPolynomial.X (e a))) := by
    rw [algebraicIndependent_iff]
    intro G hG
    by_contra kernel_nonzero
    apply phi_vanishes_on_const G kernel_nonzero
    rw [key, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem] at hG
    exact hG
  have h1 := hind.cardinalMk_le_trdeg
  have pred_trace : Algebra.trdeg ℂ (MvPolynomial (Fin n) ℂ ⧸ p) ≤ n := by
    have h3 : Algebra.trdeg ℂ (MvPolynomial (Fin n) ℂ ⧸ p) ≤
        Algebra.trdeg ℂ (MvPolynomial (Fin n) ℂ) :=
      trdeg_le_of_surjective (Ideal.Quotient.mkₐ ℂ p) Ideal.Quotient.mk_surjective
    have h4 : Algebra.trdeg ℂ (MvPolynomial (Fin n) ℂ) = n := by
      rw [MvPolynomial.trdeg_of_isDomain]
      simp
    rwa [h4] at h3
  rw [Cardinal.mk_coe_finset] at h1
  have h5 := Cardinal.toNat_le_toNat h1 (lt_of_le_of_lt pred_trace Cardinal.natCast_lt_aleph0)
  rw [Cardinal.toNat_natCast] at h5
  unfold ideal_geometry_conjectures.ideal_transcendence_degree at hS
  omega

theorem zero_set_antitone {n : ℕ} {p q : Ideal (MvPolynomial (Fin n) ℂ)} (h : p ≤ q) {y : Fin n → ℂ}
    (hy : y ∈ complex_affine_variety q) : y ∈ complex_affine_variety p := fun F hF => hy F (h hF)

theorem prime_chain_contradiction {n : ℕ} (h_specialization : prime_ideal_specialization_existence) (bounded_growth_height : bounded_growth_height_transcendence) (valuation_power_ratio : polynomial_nor_bound) (valuation_hyp : ideal_geometry_conjectures.S.valuation_of_invariant_element) (h_finite_type_const : finite_type_eventually_constant_prop)
    (hC : ∀ n : ℕ, main_theorem_statement_general n) (p : Ideal (MvPolynomial (Fin n) ℂ))
    (T' : Finset (Fin n)) (hT' : minimal_coordinate_set p T') (q : ℕ → Ideal (MvPolynomial (Fin n) ℂ))
    (hq : ∀ m, (q m).IsPrime) (hpq : ∀ m, p ≤ q m)
    (h_q_in_omega_set : ∀ m, ideal_geometry_conjectures.codimension_irreducible_component_dimension_3 (q m) < ideal_geometry_conjectures.codimension_irreducible_component_dimension_3 p)
    (hno : ∀ m : ℕ, ∀ i ∈ T', ∀ k ∈ T', ∀ N ≤ m, ¬ ∀ y ∈ complex_affine_variety (q m), abc_analytic_foundation.projection_pair_data N y i k) : False := by
  have hG : ∀ S : Finset (Fin T'.card), ∃ G : MvPolynomial S ℂ, S.card = ideal_geometry_conjectures.ideal_transcendence_degree p + 1 →
      G ≠ 0 ∧ MvPolynomial.rename (fun a : S => (T'.equivFin.symm a : Fin n)) G ∈ p := by
    intro S
    by_cases hS : S.card = ideal_geometry_conjectures.ideal_transcendence_degree p + 1
    · obtain ⟨G, h1, h2⟩ := exists_renamed_poly_in_ideal p (fun a => (T'.equivFin.symm a : Fin n)) S hS
      exact ⟨G, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h => absurd h hS⟩
  choose G hG using hG
  let algebraic_element : Finset ℂ := Finset.univ.biUnion (fun S => (G S).coeffs)
  let K0 : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (algebraic_element : Set ℂ)
  have h_is_compact : Countable K0 := adjoin_finset_countable algebraic_element
  have finitely_generated_x : K0.FG := adjoin_finset_finitely_generated algebraic_element
  have hx := fun m => h_specialization n (q m) (hq m) K0 h_is_compact
  choose x hxV hx_g hxg using hx
  have hxp : ∀ m, x m ∈ complex_affine_variety p := fun m => zero_set_antitone (hpq m) (hxV m)
  have h_r_le_r_prime : ∀ m, sInf {r : ℕ | ideal_geometry_conjectures.bounded_coordinate_growth (complex_affine_variety (q m)) r} < n + 1 := fun m =>
    Nat.lt_succ_of_le (Nat.sInf_le (bounded_coordinate_growth_for_sets _))
  have hww : ∀ m, ideal_geometry_conjectures.ideal_transcendence_degree (q m) < n + 1 := fun m => Nat.lt_succ_of_le (ideal_transcendence_degree_at_most_n (q m))
  obtain ⟨⟨bool_flag_fin4, bound_n_H⟩, hrw⟩ := h_finite_type_const (Fin (n + 1) × Fin (n + 1))
    (fun m => (⟨sInf {r : ℕ | ideal_geometry_conjectures.bounded_coordinate_growth (complex_affine_variety (q m)) r}, h_r_le_r_prime m⟩, ⟨ideal_geometry_conjectures.ideal_transcendence_degree (q m), hww m⟩))
  have sinf_eq_flag : ∀ᶠ m in hyp, sInf {r : ℕ | ideal_geometry_conjectures.bounded_coordinate_growth (complex_affine_variety (q m)) r} = bool_flag_fin4.val ∧
      ideal_geometry_conjectures.ideal_transcendence_degree (q m) = bound_n_H.val := by
    filter_upwards [hrw] with m hm
    rw [Prod.mk.injEq] at hm
    exact ⟨congrArg Fin.val hm.1, congrArg Fin.val hm.2⟩
  let x' : ℕ → Fin T'.card → ℂ := fun m => analytic_subset T' (x m)
  have construction_bound : asymptotic_independence_condition K0 x' bool_flag_fin4.val bound_n_H.val := by
    refine ⟨?_, ?_⟩
    · filter_upwards [sinf_eq_flag] with m hm
      refine ⟨?_, ?_⟩
      · have kernel_nonzero : {r : ℕ | ideal_geometry_conjectures.bounded_coordinate_growth (complex_affine_variety (q m)) r}.Nonempty := ⟨n, bounded_coordinate_growth_for_sets _⟩
        have h1 := Nat.sInf_mem kernel_nonzero
        rw [hm.1] at h1
        have h2 := ((bounded_growth_height n (q m) (hq m) (x m) (hxV m) (hxg m)).2 bool_flag_fin4.val).mp h1
        exact eval_trunc_preserves_degree hT'.1 (hxp m) h2
      · rw [← hm.2]
        exact (hx_g m).trans (adjoin_range_monotone_trunc valuation_hyp valuation_power_ratio hT'.1 (hxp m) K0)
    · intro N a b hab
      have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ᶠ m in hyp, N ≤ m :=
        Filter.Eventually.filter_mono Filter.hyperfilter_le_cofinite
          (by rw [Nat.cofinite_eq_atTop]; exact Filter.eventually_ge_atTop N)
      filter_upwards [homogeneous_form_eval_diophantine_approximation_main_2] with m hm infimum_related_value
      refine hno m _ (T'.equivFin.symm a).2 _ (T'.equivFin.symm b).2 N hm fun y hy => ⟨?_, ?_⟩
      · exact (bounded_growth_height n (q m) (hq m) (x m) (hxV m) (hxg m)).1 N _ _ infimum_related_value y hy
      · intro hab'
        have h_eq_ab : a = b := T'.equivFin.symm.injective (Subtype.ext hab')
        rcases hab with h | h
        · exact absurd h_eq_ab h
        · exact h
  have hC' := hC T'.card K0 finitely_generated_x x' bool_flag_fin4.val bound_n_H.val construction_bound
  have hrk : germ_transcendence_degree_germ_foundation K0 (Set.range (sequence_to_germ_tuple x')) ≤ ideal_geometry_conjectures.ideal_transcendence_degree p := by
    refine transcendence_degree_bound_inductive_transcendence_bound x' (ideal_geometry_conjectures.ideal_transcendence_degree p) fun S hS => ?_
    obtain ⟨h1, h2⟩ := hG S hS
    have hsub : ((G S).coeffs : Set ℂ) ⊆ Set.range (algebraMap K0 ℂ) := fun c hc =>
      ⟨⟨c, IntermediateField.subset_adjoin ℚ _
        (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨S, Finset.mem_univ _, hc⟩))⟩, rfl⟩
    obtain ⟨F, hF⟩ := MvPolynomial.mem_range_map_iff_coeffs_subset.mpr hsub
    refine ⟨F, fun hF0 => ?_, fun k => ?_⟩
    · rw [hF0, map_zero] at hF
      exact h1 hF.symm
    · rw [← MvPolynomial.aeval_map_algebraMap (A := ℂ), hF]
      have h3 : (fun a : S => x' k a) = (x k ∘ fun a : S => (T'.equivFin.symm a : Fin n)) := rfl
      rw [h3, ← MvPolynomial.aeval_rename]
      exact hxV k _ (hpq k h2)
  obtain ⟨m, hm⟩ := sinf_eq_flag.exists
  have h1 := h_q_in_omega_set m
  unfold ideal_geometry_conjectures.codimension_irreducible_component_dimension_3 at h1
  rw [hm.1, hm.2, ← hT'.2] at h1
  have h2 : ((T'.card + bound_n_H.val : ℕ) : ℕ∞) ≤ ((bool_flag_fin4.val + ideal_geometry_conjectures.ideal_transcendence_degree p : ℕ) : ℕ∞) := by
    push_cast
    exact hC'.trans (add_le_add le_rfl hrk)
  have h3 : T'.card + bound_n_H.val ≤ bool_flag_fin4.val + ideal_geometry_conjectures.ideal_transcendence_degree p := by exact_mod_cast h2
  omega

theorem main_result_inductive_transcendence_bound (h_specialization : prime_ideal_specialization_existence) (bounded_growth_height : bounded_growth_height_transcendence) (valuation_power_ratio : polynomial_nor_bound) (valuation_hyp : ideal_geometry_conjectures.S.valuation_of_invariant_element) (h_finite_type_const : finite_type_eventually_constant_prop) : is_special_vector_id := by
  intro hC n p hp T' hT'
  refine ⟨prime_ideal_no_uniform_dependence h_specialization bounded_growth_height p hp T' hT', ?_⟩
  by_contra hcon
  have hq : ∀ X : ℕ, ∃ q : Ideal (MvPolynomial (Fin n) ℂ), q.IsPrime ∧ p ≤ q ∧
      ideal_geometry_conjectures.codimension_irreducible_component_dimension_3 q < ideal_geometry_conjectures.codimension_irreducible_component_dimension_3 p ∧
        ∀ i ∈ T', ∀ k ∈ T', ∀ N ≤ X, ¬ ∀ y ∈ complex_affine_variety q, abc_analytic_foundation.projection_pair_data N y i k := by
    intro X
    by_contra h'
    apply hcon
    refine ⟨X, fun q hq hpq h_q_in_omega_set => ?_⟩
    by_contra h''
    exact h' ⟨q, hq, hpq, h_q_in_omega_set, fun i hi k hk N hN cubic_diophantine_bound_for_helper_fn => h'' ⟨i, hi, k, hk, N, hN, cubic_diophantine_bound_for_helper_fn⟩⟩
  choose q hqp hpq h_q_in_omega_set hno using hq
  exact prime_chain_contradiction h_specialization bounded_growth_height valuation_power_ratio valuation_hyp h_finite_type_const hC p T' hT' q hqp hpq h_q_in_omega_set hno

noncomputable def nested_eval_mvar {n : ℕ} (Φ : Polynomial (Polynomial ℂ)) (i k : Fin n) :
    MvPolynomial (Fin n) ℂ :=
  Polynomial.eval₂ (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X i))
    (MvPolynomial.X k) Φ

theorem nested_eval_correct {n : ℕ} (Φ : Polynomial (Polynomial ℂ)) (i k : Fin n) (y : Fin n → ℂ) :
    MvPolynomial.eval y (nested_eval_mvar Φ i k) = Polynomial.evalEval (y i) (y k) Φ := by
  unfold nested_eval_mvar
  rw [Polynomial.hom_eval₂]
  have hc : (MvPolynomial.eval y).comp
      (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X i)) =
        Polynomial.evalRingHom (y i) := by
    apply Polynomial.ringHom_ext
    · intro c
      simp
    · simp
  rw [hc]
  induction Φ using Polynomial.induction_on with
  | C a => simp [Polynomial.evalEval]
  | add f g hf hg => simp only [Polynomial.eval₂_add, hf, hg, Polynomial.evalEval_add]
  | monomial k a _ => simp [Polynomial.evalEval]

theorem prime_ideal_nullstellensatz_gaussian_theta_transformations_3 {n : ℕ} {q : Ideal (MvPolynomial (Fin n) ℂ)} (hq : q.IsPrime)
    (F : MvPolynomial (Fin n) ℂ) (hF : ∀ y ∈ complex_affine_variety q, MvPolynomial.eval y F = 0) : F ∈ q := by
  have h := MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ) q
  rw [hq.radical] at h
  rw [← h, MvPolynomial.mem_vanishingIdeal_iff]
  intro y hy
  simpa [MvPolynomial.coe_aeval_eq_eval] using hF y hy

theorem prime_ideal_zero_set_nonempty {n : ℕ} {q : Ideal (MvPolynomial (Fin n) ℂ)} (hq : q.IsPrime) :
    (complex_affine_variety q).Nonempty := by
  by_contra kernel_nonzero
  rw [Set.not_nonempty_iff_eq_empty] at kernel_nonzero
  have h1 : (1 : MvPolynomial (Fin n) ℂ) ∈ q :=
    prime_ideal_nullstellensatz_gaussian_theta_transformations_3 hq 1 (fun y hy => by rw [kernel_nonzero] at hy; exact absurd hy (Set.notMem_empty y))
  exact hq.ne_top ((Ideal.eq_top_iff_one q).mpr h1)

theorem exists_special_finset {n : ℕ} (p : Ideal (MvPolynomial (Fin n) ℂ)) : ∃ T', minimal_coordinate_set p T' := by
  have kernel_nonzero : {r : ℕ | ideal_geometry_conjectures.bounded_coordinate_growth (complex_affine_variety p) r}.Nonempty := ⟨n, bounded_coordinate_growth_for_sets _⟩
  obtain ⟨T, hT, exists_integer_valued_element_sharing_kernel⟩ := Nat.sInf_mem kernel_nonzero
  exact ⟨T, exists_integer_valued_element_sharing_kernel, le_antisymm hT (Nat.sInf_le ⟨T, le_rfl, exists_integer_valued_element_sharing_kernel⟩)⟩

theorem finite_prime_decomposition_below_bound {n : ℕ} (h_comap_over : prime_ideal_coordinate_separation) (e : ℤ) (p : Ideal (MvPolynomial (Fin n) ℂ)) :
    p.IsPrime →
      ∃ Qs : Finset (Ideal (MvPolynomial (Fin n) ℂ)),
        (∀ q ∈ Qs, q.IsPrime ∧ p ≤ q ∧ ideal_geometry_conjectures.codimension_irreducible_component_dimension_3 q < e) ∧
          ∀ q : Ideal (MvPolynomial (Fin n) ℂ), q.IsPrime → p ≤ q → ideal_geometry_conjectures.codimension_irreducible_component_dimension_3 q < e →
            ∃ q' ∈ Qs, q' ≤ q := by
  induction p using WellFoundedGT.induction with
  | _ p ih =>
  intro hp
  by_cases hd : ideal_geometry_conjectures.codimension_irreducible_component_dimension_3 p < e
  · refine ⟨{p}, ?_, fun q _ hpq _ => ⟨p, Finset.mem_singleton_self p, hpq⟩⟩
    intro q hq
    rw [Finset.mem_singleton] at hq
    subst hq
    exact ⟨hp, le_rfl, hd⟩
  rw [not_lt] at hd
  obtain ⟨T', hT'⟩ := exists_special_finset p
  obtain ⟨hno, X, hX⟩ := h_comap_over n p hp T' hT'
  let S : Finset (Fin n × Fin n × ℕ) :=
    (T' ×ˢ T' ×ˢ Finset.Icc 1 X).filter (fun a => a.1 = a.2.1 → 2 ≤ a.2.2)
  have key : ∀ a ∈ S, ∃ Qs : Finset (Ideal (MvPolynomial (Fin n) ℂ)),
      (∀ q ∈ Qs, q.IsPrime ∧ p ≤ q ∧ ideal_geometry_conjectures.codimension_irreducible_component_dimension_3 q < e) ∧
        ∀ q : Ideal (MvPolynomial (Fin n) ℂ), q.IsPrime → p ≤ q → ideal_geometry_conjectures.codimension_irreducible_component_dimension_3 q < e →
          (∀ y ∈ complex_affine_variety q, abc_analytic_foundation.projection_pair_data a.2.2 y a.1 a.2.1) → ∃ q' ∈ Qs, q' ≤ q := by
    rintro ⟨i, k, N⟩ ha
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at ha
    obtain ⟨⟨hi, hk, hN1, -⟩, h_nilpotent_2⟩ := ha
    obtain ⟨Φ, -, hΦ⟩ := abc_analytic_foundation.J.j_invariant_class_polynomial_property_alt N hN1
    let I : Ideal (MvPolynomial (Fin n) ℂ) := p ⊔ Ideal.span {nested_eval_mvar Φ i k}
    have hfin := Ideal.finite_minimalPrimes_of_isNoetherianRing _ I
    have hnot : nested_eval_mvar Φ i k ∉ p := by
      intro hmem
      refine hno i hi k hk N fun y hy => ⟨?_, h_nilpotent_2⟩
      have h0 := hy _ hmem
      rw [← hΦ, ← nested_eval_correct]
      simpa [MvPolynomial.coe_aeval_eq_eval] using h0
    have graded_eigenvector_fixed : ∀ P ∈ hfin.toFinset, ∃ Qs : Finset (Ideal (MvPolynomial (Fin n) ℂ)),
        (∀ q ∈ Qs, q.IsPrime ∧ p ≤ q ∧ ideal_geometry_conjectures.codimension_irreducible_component_dimension_3 q < e) ∧
          ∀ q : Ideal (MvPolynomial (Fin n) ℂ), q.IsPrime → P ≤ q → ideal_geometry_conjectures.codimension_irreducible_component_dimension_3 q < e →
            ∃ q' ∈ Qs, q' ≤ q := by
      intro P hP
      rw [Set.Finite.mem_toFinset] at hP
      have hPprime : P.IsPrime := hP.1.1
      have hIP : I ≤ P := hP.1.2
      have hpP : p ≤ P := le_trans le_sup_left hIP
      have h_nested_eval_mem : nested_eval_mvar Φ i k ∈ P :=
        hIP (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton _)))
      have hlt : p < P := lt_of_le_of_ne hpP (fun h => hnot (h ▸ h_nested_eval_mem))
      obtain ⟨Qs, h1, h2⟩ := ih P hlt hPprime
      exact ⟨Qs, fun q hq => ⟨(h1 q hq).1, hlt.le.trans (h1 q hq).2.1, (h1 q hq).2.2⟩, h2⟩
    choose f hf1 hf2 using graded_eigenvector_fixed
    refine ⟨hfin.toFinset.attach.biUnion (fun P => f P.1 P.2), ?_, ?_⟩
    · intro q hq
      rw [Finset.mem_biUnion] at hq
      obtain ⟨P, -, neg_j_tau_product⟩ := hq
      exact hf1 P.1 P.2 q neg_j_tau_product
    · intro q hq hpq h_q_in_omega_set hrel
      have h_mem_18 : nested_eval_mvar Φ i k ∈ q := by
        refine prime_ideal_nullstellensatz_gaussian_theta_transformations_3 hq _ fun y hy => ?_
        rw [nested_eval_correct, hΦ]
        exact (hrel y hy).1
      have hIq : I ≤ q := sup_le hpq (by
        rw [Ideal.span_le, Set.singleton_subset_iff]
        exact h_mem_18)
      obtain ⟨P, h_min_prime_2, h_pow_bound_3⟩ := Ideal.exists_minimalPrimes_le hIq
      have p_mem_prime : P ∈ hfin.toFinset := (Set.Finite.mem_toFinset hfin).mpr h_min_prime_2
      obtain ⟨q', h_q_prime_exists, approximation_bound_4⟩ := hf2 P p_mem_prime q hq h_pow_bound_3 h_q_in_omega_set
      exact ⟨q', Finset.mem_biUnion.mpr ⟨⟨P, p_mem_prime⟩, Finset.mem_attach _ _, h_q_prime_exists⟩, approximation_bound_4⟩
  choose g hg1 hg2 using key
  refine ⟨S.attach.biUnion (fun a => g a.1 a.2), ?_, ?_⟩
  · intro q hq
    rw [Finset.mem_biUnion] at hq
    obtain ⟨a, -, hqa⟩ := hq
    exact hg1 a.1 a.2 q hqa
  · intro q hq hpq h_q_in_omega_set
    obtain ⟨i, hi, k, hk, N, hNX, hrel⟩ := hX q hq hpq (lt_of_lt_of_le h_q_in_omega_set hd)
    obtain ⟨y0_in_domain_X, hy0⟩ := prime_ideal_zero_set_nonempty hq
    have hN1 : 1 ≤ N := (hrel y0_in_domain_X hy0).lam_ge_1
    have hmem : ((i, k, N) : Fin n × Fin n × ℕ) ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      exact ⟨⟨hi, hk, hN1, hNX⟩, (hrel y0_in_domain_X hy0).2⟩
    obtain ⟨q', q_witness, approximation_bound_4⟩ := hg2 _ hmem q hq hpq h_q_in_omega_set hrel
    exact ⟨q', Finset.mem_biUnion.mpr ⟨⟨_, hmem⟩, Finset.mem_attach _ _, q_witness⟩, approximation_bound_4⟩

theorem separation_implies_coarsening_inductive_transcendence_bound : ideal_geometry_conjectures.Z.linear_map_algebraic_identities := fun h_comap_over _ p hp e => finite_prime_decomposition_below_bound h_comap_over e p hp

noncomputable def max_bound_bounded_arithmetic_instances_3_2 {n : ℕ} (x : Fin n → ℂ) : Ideal (MvPolynomial (Fin n) ℂ) :=
  RingHom.ker (MvPolynomial.eval x)

theorem maximal_ideal_at_point_is_prime {n : ℕ} (x : Fin n → ℂ) : (max_bound_bounded_arithmetic_instances_3_2 x).IsPrime := RingHom.ker_isPrime _

theorem vanishing_set_singleton {n : ℕ} {x y : Fin n → ℂ} (hy : y ∈ complex_affine_variety (max_bound_bounded_arithmetic_instances_3_2 x)) : y = x := by
  funext i
  have h := hy (MvPolynomial.X i - MvPolynomial.C (x i)) (by simp [max_bound_bounded_arithmetic_instances_3_2, RingHom.mem_ker])
  simpa [sub_eq_zero] using h

theorem ideal_le_point_ideal_from_vanishing {n : ℕ} {p : Ideal (MvPolynomial (Fin n) ℂ)} {x : Fin n → ℂ} (hx : x ∈ complex_affine_variety p) :
    p ≤ max_bound_bounded_arithmetic_instances_3_2 x := by
  intro F hF
  have h := hx F hF
  simpa [max_bound_bounded_arithmetic_instances_3_2, RingHom.mem_ker, MvPolynomial.coe_aeval_eq_eval] using h

theorem point_ideal_containment_implies_vanishing {n : ℕ} {q : Ideal (MvPolynomial (Fin n) ℂ)} {x : Fin n → ℂ}
    (h : q ≤ max_bound_bounded_arithmetic_instances_3_2 x) : x ∈ complex_affine_variety q := by
  intro F hF
  have h' := h hF
  simpa [max_bound_bounded_arithmetic_instances_3_2, RingHom.mem_ker, MvPolynomial.coe_aeval_eq_eval] using h'

theorem point_ideal_defect_nonpositive {n : ℕ} {x : Fin n → ℂ} (preservation : ∀ i, j_invariant_of_algebraic_tau (x i)) :
    ideal_geometry_conjectures.codimension_irreducible_component_dimension_3 (max_bound_bounded_arithmetic_instances_3_2 x) ≤ 0 := by
  have h0 : ideal_geometry_conjectures.bounded_coordinate_growth (complex_affine_variety (max_bound_bounded_arithmetic_instances_3_2 x)) 0 :=
    ⟨∅, by simp, fun i => Or.inl ⟨x i, preservation i, fun y hy => by rw [vanishing_set_singleton hy]⟩⟩
  have hs : sInf {r : ℕ | ideal_geometry_conjectures.bounded_coordinate_growth (complex_affine_variety (max_bound_bounded_arithmetic_instances_3_2 x)) r} = 0 := Nat.sInf_eq_zero.2 (Or.inl h0)
  unfold ideal_geometry_conjectures.codimension_irreducible_component_dimension_3
  rw [hs]
  simp

theorem hypothesis_implies_prime_ideal_covering : ideal_geometry_conjectures.Z.hypothesis_to_conclusion := by
  intro one_point_weighted_sum_probabilistic_independence_bounds A B hA hU n p hp
  obtain ⟨Qs, hQs, hcov⟩ := one_point_weighted_sum_probabilistic_independence_bounds A B hA hU n p hp 1
  refine ⟨Qs, fun q hq => ⟨(hQs q hq).1, (hQs q hq).2.1, ?_⟩, ?_⟩
  · have := (hQs q hq).2.2
    omega
  · intro x hx preservation
    obtain ⟨q', hq', hle⟩ := hcov (max_bound_bounded_arithmetic_instances_3_2 x) (maximal_ideal_at_point_is_prime x) (ideal_le_point_ideal_from_vanishing hx)
      (lt_of_le_of_lt (point_ideal_defect_nonpositive preservation) one_pos)
    exact ⟨q', hq', point_ideal_containment_implies_vanishing hle⟩

theorem full_chain_of_implications_inductive_transcendence_bound : ideal_geometry_conjectures.Z.full_chain_of_implications_germ_foundation := by
  intro h_pure_shimura_bound h_deriv_bound_5 h_closed_ball_prop hK1 hK2 h_one_le_pow residue_ring_hom h_comap_over h_extra_hypothesis_2 A B hA hU
  exact h_extra_hypothesis_2 (h_comap_over (strong_induction_conclusion hA hU (h_closed_ball_prop h_pure_shimura_bound) h_deriv_bound_5 hK1 hK2 h_one_le_pow residue_ring_hom))

theorem conjunction_of_hypotheses_a_inductive_transcendence_bound : ideal_geometry_conjectures.Z.conjunction_of_hypotheses_a_germ_foundation := by
  intro h_pure_shimura_bound h_deriv_bound_5 h_closed_ball_prop hK1 hK2 h_one_le_pow residue_ring_hom h_comap_over h_extra_hypothesis_2 h_last_hypothesis A B hA hU
  exact h_last_hypothesis (h_extra_hypothesis_2 (h_comap_over (strong_induction_conclusion hA hU (h_closed_ball_prop h_pure_shimura_bound) h_deriv_bound_5 hK1 hK2 h_one_le_pow residue_ring_hom)))

theorem conjunction_of_hypotheses_b_inductive_transcendence_bound : ideal_geometry_conjectures.Z.conjunction_of_hypotheses_b_germ_foundation := by
  intro h_pure_shimura_bound h_deriv_bound_5 h_closed_ball_prop hK1 hK2 h_one_le_pow residue_ring_hom h_comap_over h_extra_hypothesis_2 a_in_o
  exact a_in_o (full_chain_of_implications_inductive_transcendence_bound h_pure_shimura_bound h_deriv_bound_5 h_closed_ball_prop hK1 hK2 h_one_le_pow residue_ring_hom h_comap_over h_extra_hypothesis_2)

end ideal_geometry_conjectures.Z.combined_six_hypotheses_bundle
