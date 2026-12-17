module

public import Proofs.scaled_log_quotient_measure

public import Proofs.equivariant_embedding_construction_2

import Proofs.inner_product_identities

@[expose] public section

open MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace entropy_decomposition_determinant.probabilistic_independence_bounds.embedding_homomorphism_construction

open normed_smul_metric_space full_equivalence_data

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : finite_strict_complete_distance.{0} K} {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M} {L : Type}

theorem basis_elements_lin_indep {i j : ℕ} (h : i ≠ j) : LinearIndependent (ZMod p) ![e p i, e p j] :=
  LinearIndependent.pair_iff.2 fun s u transcendence_basis_implies_intermediate_field_generation => by
    simpa [e, h, h.symm] using And.intro (congrArg (· i) transcendence_basis_implies_intermediate_field_generation) (congrArg (· j) transcendence_basis_implies_intermediate_field_generation)

theorem x_mem_level_zero_if {X Y : full_equivalence_data a} (h : all_four_evals_vanish X Y) (i j : ℕ) : Y.pairwise_condition_abbreviation i
    (X.f j) ∧ Y.pairwise_condition_abbreviation i (X.h j) := by
  have hii : dual_eval_map p i (e p i) ≠ 0 := by simp
  refine ⟨h.equiv_relation_F_H_pairing (basis_vector_is_finite_support i) hii (basis_ne_zero_x j) ?_, h.equiv_relation_H_H_pairing (basis_vector_is_finite_support i) hii
      (basis_vector_is_finite_support j) ?_⟩ <;>
  · by_cases hij : i = j
    · exact Or.inr ⟨1, by rw [one_smul, hij]⟩
    · exact Or.inl (by simp [hij, Ne.symm hij])

section Block

variable [Fintype L] {t : L → ℕ ↪ ℕ} (ht : approximable_by_cones t) {δ : eventually_basis_fixing_subgroup p →* eventually_basis_fixing_subgroup p}
    (hδ : equivariance_condition_scaled_gamma_and_measure_construction t Finset.univ δ)

include ht hδ

theorem comp_delta_full_equivalence_data (X : full_equivalence_data a) (l : L) :
    good_pair_structure_probabilistic_independence_bounds (a.comp δ) (fun d => X.F (lmap_domain_finsupp (t l) d)) fun φ => X.H (comap_domain_linear (t l) φ) := by
  have h_leading_coeff : t l 0 ≠ t l 1 := (t l).injective.ne zero_ne_one
  have i_e_anticommutation : LinearIndependent (ZMod p) ![dual_eval_map p (t l 0), dual_eval_map p (t l 1)] :=
    LinearIndependent.pair_iff.2 fun s u transcendence_basis_implies_intermediate_field_generation => by
      simpa [h_leading_coeff, h_leading_coeff.symm] using
        And.intro (LinearMap.congr_fun transcendence_basis_implies_intermediate_field_generation (e p (t l 0))) (LinearMap.congr_fun transcendence_basis_implies_intermediate_field_generation (e p (t l 1)))
  have span : ∀ {V : Type} [AddCommGroup V] [Module (ZMod p) V] (x y : V),
      Submodule.span (ZMod p) {x + y, y} = Submodule.span (ZMod p) {x, y} := fun {V} _ _ x y => by
    have m := fun {s : Set V} {z : V} (h : z ∈ s) => Submodule.subset_span (R := ZMod p) h
    apply le_antisymm <;> rw [Submodule.span_le, Set.insert_subset_iff, Set.singleton_subset_iff] <;>
      refine ⟨?_, m (by simp)⟩
    · exact Submodule.add_mem _ (m (by simp)) (m (by simp))
    · simpa using Submodule.sub_mem _ (m (Set.mem_insert (x + y) {y})) (m (by simp : y ∈ ({x + y, y} : Set _)))
  constructor
  · intro g d hd
    rw [group_action_on_matroid.comp_coe_x, X.module_map_equiv _ _ (embedding_nonzero_scaled_gamma_and_measure_construction hd), (hδ g).1 l (Finset.mem_univ _)]
  · intro g φ hφ
    rw [group_action_on_matroid.comp_coe_x, X.module_map_eq _ _ (hφ.comap_domain_linear _)]
    exact congrArg X.H (hδ.twist_by_subgroup_element ht g l φ)
  · intro c d hc
    rw [map_smul, X.f_map_smul _ _ hc]
  · intro c φ hc
    rw [show comap_domain_linear (t l) (c • φ) = c • comap_domain_linear (t l) φ from LinearMap.smul_comp _ _ _]
    exact X.h_map_smul c _ hc
  · simpa using X.F_d_vanishes (basis_ne_zero_x (t l 0))
  · simpa using X.F_H_compatibility (basis_vector_is_finite_support (t l 0)) (by simp)
  · simpa using X.reflexive_bounded_linear_combination_extremality.equiv_F_orthogonality (basis_elements_lin_indep h_leading_coeff)
  · simpa [Ne.symm h_leading_coeff] using X.reflexive_bounded_linear_combination_extremality.f_h_inner_product (basis_vector_is_finite_support (t l 1)) (basis_ne_zero_x (t l 0))
  · simpa using X.reflexive_bounded_linear_combination_extremality.equiv_H_orthogonality (basis_vector_is_finite_support _) (basis_vector_is_finite_support _) i_e_anticommutation
  · simpa using X.F_span_invariance (LinearIndependent.pair_add_left_iff.mpr (basis_elements_lin_indep h_leading_coeff)) (span _ _)
  · rw [show comap_domain_linear (t l) (dual_eval_map p 0 + dual_eval_map p 1) = dual_eval_map p (t l 0) + dual_eval_map p (t l 1) by
      rw [← shift_embedding_commute, ← shift_embedding_commute]; exact LinearMap.add_comp _ _ _]
    simpa using X.H_span_invariance (⟨fun e0 => by simpa [h_leading_coeff] using LinearMap.congr_fun e0 (e p (t l 0)),
      ((basis_vector_is_finite_support (p := p) (t l 0)).2.and (basis_vector_is_finite_support (p := p) (t l 1)).2).mono
          fun n hn => by
        rw [LinearMap.add_apply, hn.1, hn.2, add_zero]⟩) (basis_vector_is_finite_support _)
            (LinearIndependent.pair_add_left_iff.mpr i_e_anticommutation) (span _ _)

def extract_fin_option (X : full_equivalence_data a) (l : L) : full_equivalence_data (a.comp δ) := (comp_delta_full_equivalence_data ht hδ X l).dense_embedding_construction_dense_module_evaluation_3

theorem restrict_f_component (X : full_equivalence_data a) (l : L) (i : ℕ) : (extract_fin_option ht hδ X l).f i = X.f (t l i) := congrArg X.F
    (embed_shift_commutes (t l) i)

theorem restrict_h_component (X : full_equivalence_data a) (l : L) (i : ℕ) : (extract_fin_option ht hδ X l).h i = X.h (t l i) := congrArg X.H
    (shift_embedding_commute (t l) i)

theorem pairwise_of_shifted {X Y : full_equivalence_data a} (h : all_four_evals_vanish X Y) (l l' : L) : all_four_evals_vanish (extract_fin_option ht hδ X l)
    (extract_fin_option ht hδ Y l') := by
  have key : ∀ j, (extract_fin_option ht hδ Y l').pairwise_condition_abbreviation 0 ((extract_fin_option ht hδ X l).f j) ∧
      (extract_fin_option ht hδ Y l').pairwise_condition_abbreviation 0 ((extract_fin_option ht hδ X l).h j) := fun j => by
    simp only [full_equivalence_data.pairwise_condition_abbreviation, restrict_f_component, restrict_h_component]
    exact x_mem_level_zero_if h _ _
  exact ⟨(key 0).1, (key 0).2, (key 1).1, (key 1).2⟩

theorem pairwise_shift_inner_product [DecidableEq L] {X Y : full_equivalence_data a} (h : all_four_evals_vanish X Y) (l l' : L) :
    f_zero_distance (extract_fin_option ht hδ X l) (extract_fin_option ht hδ Y l') = if l = l' then f_zero_distance X Y else 0 := by
  simp only [full_equivalence_data.f_zero_distance, restrict_f_component]
  split_ifs with hl
  · subst hl
    exact h.f_f_inner_product (basis_ne_zero_x _)
  · exact h.equiv_F_orthogonality (basis_elements_lin_indep fun h' => Set.disjoint_left.1 (ht hl) ⟨0, rfl⟩ ⟨0, h'.symm⟩)

end Block

section Products

variable {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] {m : Measure ℝ} [IsFiniteMeasure m]
  (supp : m (Set.Ico 1 (p : ℝ))ᶜ = 0) {f : bounded_measurable_function (p := p) → X}
  (hf : ∀ γ γ', fin_sum_inclusion (f γ) (f γ') = ∫ μ, (γ.1 μ * γ'.1 μ : ℝ) ∂m)

include supp hf

theorem map_additive_on_components {γ γ' h_bounded_meas : bounded_measurable_function} (h : ∀ μ, h_bounded_meas.1 μ = γ.1 μ + γ'.1 μ) : f h_bounded_meas = f γ ⊞₂ f γ' := by
  have I := fun (γ γ' : bounded_measurable_function (p := p)) => embedding_homomorphism_construction.product_gamma_integrable supp γ.2 γ'.2
  have g : ∀ γ₀ : bounded_measurable_function, ∫ μ, (h_bounded_meas.1 μ * γ₀.1 μ : ℝ) ∂m =
      ∫ μ, (γ.1 μ * γ₀.1 μ : ℝ) ∂m + ∫ μ, (γ'.1 μ * γ₀.1 μ : ℝ) ∂m := fun γ₀ => by
    rw [← integral_add (I _ _) (I _ _)]; congr 1; ext μ; simp only [h]; push_cast; ring
  have c : ∀ a b : bounded_measurable_function (p := p), ∫ μ, (a.1 μ * b.1 μ : ℝ) ∂m = ∫ μ, (b.1 μ * a.1 μ : ℝ) ∂m :=
    fun a b => by simp only [mul_comm]
  refine entropy_decomposition_determinant.normed_smul_metric_space.inner_product_identities.norm_equality_from_bound ((le_of_eq ?_).trans
    (mul_le_mul_of_nonneg_left (additive_pairing _ _ _) two_pos.le))
  rw [norm_sq_expansion, ← norm_sq_eq_sq_norm, ← norm_sq_eq_sq_norm, ← norm_sq_eq_sq_norm]
  simp only [hf, g, c γ h_bounded_meas, c γ' h_bounded_meas, c γ' γ]
  ring

omit supp [Fact p.Prime] [IsFiniteMeasure m] in
theorem map_homogeneous_scaling {c : ℝ≥0} {γ γ' : bounded_measurable_function} (h : ∀ μ, γ'.1 μ = c * γ.1 μ) : f γ' = c • f γ := by
  have e1 : ∫ μ, (γ'.1 μ * γ'.1 μ : ℝ) ∂m = c ^ 2 * ∫ μ, (γ.1 μ * γ.1 μ : ℝ) ∂m := by
    rw [← integral_const_mul]; congr 1; ext μ; simp [h]; ring
  have e2 : ∫ μ, (γ'.1 μ * γ.1 μ : ℝ) ∂m = c * ∫ μ, (γ.1 μ * γ.1 μ : ℝ) ∂m := by
    rw [← integral_const_mul]; congr 1; ext μ; simp [h]; ring
  refine entropy_decomposition_determinant.normed_smul_metric_space.inner_product_identities.norm_equality_from_bound (le_of_eq ?_)
  rw [inner_smul_right_normed_cone_structure, hf, norm_smul_nnreal, mul_pow, ← norm_sq_eq_sq_norm, ← norm_sq_eq_sq_norm, hf, hf, e1, e2]
  ring

end Products

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]

def build_measure_from_family (P : bounded_measurable_function (p := p) → full_equivalence_data a) (m : Measure ℝ) [fin : IsFiniteMeasure m]
    (supp : m (Set.Ico 1 (p : ℝ))ᶜ = 0) (hc : ∀ γ γ', all_four_evals_vanish (P γ) (P γ'))
    (hip : ∀ γ γ', f_zero_distance (P γ) (P γ') = ∫ μ, (γ.1 μ * γ'.1 μ : ℝ) ∂m)
    (lift_to_non_T_sigma : ∀ (I : Set ℝ) (γ : bounded_measurable_function), (∀ μ, γ.1 μ = I.indicator Real.toNNReal μ) → (P γ).is_extremal_condition) :
    hilbert_space_like_structure (P (.const 1)) :=
  have h_triple_bound_3 := fun γ γ' => ((hc γ γ').h_h_inner_product (basis_vector_is_finite_support 0)).trans (hip γ γ')
  { m := m, fin := fin, supp := supp, is_orthogonal_to_span_generalized := P, invariant_2 := hip, one := ⟨rfl, rfl⟩, indicator_is_extremal := lift_to_non_T_sigma
    add γ γ' _ h := ⟨hc γ γ', map_additive_on_components supp hip h, map_additive_on_components supp h_triple_bound_3 h⟩
    smul _ _ _ h := ⟨map_homogeneous_scaling hip h, map_homogeneous_scaling h_triple_bound_3 h⟩ }

variable [IsAlgClosed K]

private theorem exists_pairwise_box_product_list (hM : M.lift_sum_formula = 1) (X₀ : full_equivalence_data a) (Y : L → full_equivalence_data a)
    (hY : ∀ i j, all_four_evals_vanish (Y i) (Y j)) (l : List L) (hl : l.Nodup) :
    ∃ Z : full_equivalence_data a, (∀ d, Z.F d = (l.map fun i => (Y i).F d).foldr normed_smul_metric_space.box 0) ∧
      (∀ φ, Z.H φ = (l.map fun i => (Y i).H φ).foldr normed_smul_metric_space.box 0) ∧
      (∀ V : full_equivalence_data a, (∀ i ∈ l, all_four_evals_vanish (Y i) V) → all_four_evals_vanish Z V ∧ f_zero_distance Z V =
          (l.map fun i => f_zero_distance (Y i) V).sum) ∧
      ((∀ i ∈ l, ∀ j ∈ l, i ≠ j → f_zero_distance (Y i) (Y j) = 0) → (∀ i ∈ l, (Y i).is_extremal_condition) →
          Z.is_extremal_condition) := by
  induction l with
  | nil =>
    refine ⟨0 • X₀, fun d => by simp, fun φ => by simp, fun V _ => ⟨?_, ?_⟩, fun _ _ =>
        full_equivalence_data.zero_scalar_mul_preserves_property hM X₀⟩
    · have h0 := (full_equivalence_data.reflexive_bounded_linear_combination_extremality V).smul 0 1
      rw [full_equivalence_data.one_smul_eq_bounded_linear_combination_extremality_3] at h0
      simpa [full_equivalence_data.all_four_evals_vanish, full_equivalence_data.pairwise_condition_abbreviation] using h0
    · simp [full_equivalence_data.f_zero_distance]
  | cons i l ih =>
    obtain ⟨Z, hF, hH, hC, hU⟩ := ih (List.nodup_cons.1 hl).2
    have h_char_eval := hC (Y i) fun j _ => hY j i
    have hs := full_equivalence_data.box_is_box_of h_char_eval.1.symm
    refine ⟨(Y i).box Z h_char_eval.1.symm, fun d => by simp [hF], fun φ => by simp [hH], fun V hV => ?_,
        fun h_trace_zero h_product_bound_7 => ?_⟩
    · have h_proper_analytic_3 := hC V fun j hj => hV j (List.mem_cons_of_mem _ hj)
      refine ⟨hs.sub_right_in (hV i List.mem_cons_self) h_proper_analytic_3.1, ?_⟩
      rw [hs.f_zero_distance (hV i List.mem_cons_self) h_proper_analytic_3.1, h_proper_analytic_3.2, List.map_cons, List.sum_cons]
    · refine full_equivalence_data.is_extremal_condition.height_sum_le_bounded_arithmetic_instances_3 hM hs ?_ (h_product_bound_7 i List.mem_cons_self)
        (hU (fun j hj k hk => h_trace_zero j (List.mem_cons_of_mem _ hj) k (List.mem_cons_of_mem _ hk))
          fun j hj => h_product_bound_7 j (List.mem_cons_of_mem _ hj))
      have house_zero_eq_zero_house_function_and_theta_polynomials : f_zero_distance Z (Y i) = 0 := by
        rw [h_char_eval.2]
        refine List.sum_eq_zero fun x hx => ?_
        obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
        exact h_trace_zero j (List.mem_cons_of_mem _ hj) i List.mem_cons_self fun h =>
            (List.nodup_cons.1 hl).1 (h ▸ hj)
      rw [full_equivalence_data.f_zero_distance, hermitian_trace_form_symmetric]
      exact house_zero_eq_zero_house_function_and_theta_polynomials

theorem exists_unit_matching_right_action [Fintype L] (hM : M.lift_sum_formula = 1) (X₀ : full_equivalence_data a) (Y : L → full_equivalence_data a)
    (hc : ∀ i j, all_four_evals_vanish (Y i) (Y j)) : ∃ Z : full_equivalence_data a,
        (∀ d, Z.F d = span_of_finset_pairwise Finset.univ fun i => (Y i).F d) ∧
      (∀ φ, Z.H φ = span_of_finset_pairwise Finset.univ fun i => (Y i).H φ) ∧
      (∀ V, (∀ i, all_four_evals_vanish (Y i) V) → all_four_evals_vanish Z V ∧ f_zero_distance Z V = ∑ i, f_zero_distance (Y i) V) ∧
      ((∀ i j, i ≠ j → f_zero_distance (Y i) (Y j) = 0) → (∀ i, (Y i).is_extremal_condition) → Z.is_extremal_condition) := by
  classical
  obtain ⟨Z, hF, hH, hC, hU⟩ := exists_pairwise_box_product_list hM X₀ Y hc Finset.univ.toList
      (Finset.nodup_toList _)
  refine ⟨Z, hF, hH, fun V hV => ?_, fun h_trace_zero h_product_bound_7 => hU (fun i _ j _ hij => h_trace_zero i j hij)
      fun i _ => h_product_bound_7 i⟩
  obtain ⟨h1, h2⟩ := hC V fun i _ => hV i
  exact ⟨h1, h2.trans (Finset.sum_map_toList _ _)⟩

end entropy_decomposition_determinant.probabilistic_independence_bounds.embedding_homomorphism_construction
