import Proofs.graph_label_homomorphism
noncomputable section
namespace bounded_height_framework.algebraic_independence_bounding
namespace graph_labels_and_bundle_constructions
open MvPolynomial reduced_basis_valuation
open scoped Classical

abbrev good_tuple_structure_truncated_gauge_approximation {Γ : reduction_problem_data} (C : ∀ π, Γ.X π → two_generator_field_structure) (W : Γ.P → Type) (D : Γ.P → ℕ) (π : Γ.P) (x : Γ.X π) : Type 1 :=
  ULift.{1} {f : W π → (C π x).K // ∀ w, ∃ y, f w = (C π x).submodule_of_sub (D π) y}

def good_family_realization_predicate {Γ : reduction_problem_data} (C : ∀ π, Γ.X π → two_generator_field_structure) (W : Γ.P → Type) (D : Γ.P → ℕ) (π : Γ.P) (x : Γ.X π)
    (a : good_tuple_structure_truncated_gauge_approximation C W D π x) (v : W π × B → ℂ) : Prop :=
  ∀ w, a.down.1 w = (C π x).submodule_of_sub (D π) fun m => v (w, m)

theorem good_family_realization_exists {Γ : reduction_problem_data} (C : ∀ π, Γ.X π → two_generator_field_structure) (W : Γ.P → Type) (D : Γ.P → ℕ) (π : Γ.P) (x : Γ.X π)
    (a : good_tuple_structure_truncated_gauge_approximation C W D π x) : ∃ v, good_family_realization_predicate C W D π x a v := by
  choose y hy using a.down.2
  exact ⟨fun q => y q.1 q.2, hy⟩

abbrev extend_graph_with_good_family_data (Γ : reduction_problem_data) (C : ∀ π, Γ.X π → two_generator_field_structure) (W : Γ.P → Type) (D : Γ.P → ℕ) : reduction_problem_data :=
  Γ.ext (good_tuple_structure_truncated_gauge_approximation C W D) (fun π => W π × B) (good_family_realization_predicate C W D) (good_family_realization_exists C W D)

abbrev base_change_with_trivial_bundle (Γ : reduction_problem_data) (W : Γ.P → Type) : reduction_problem_data := (Γ.top_index W).map_nat_indexed.color_count fun _ => B

abbrev extend_with_weighted_bundle (Γ : reduction_problem_data) (C : ∀ π, Γ.X π → two_generator_field_structure) (W : Γ.P → Type) (D : Γ.P → ℕ) : reduction_problem_data :=
  (base_change_with_trivial_bundle Γ W).ext (fun q x => good_tuple_structure_truncated_gauge_approximation C W D q.1.1 x.1) (fun q => W q.1.1 × B)
    (fun q x a v => good_family_realization_predicate C W D q.1.1 x.1 a v) (fun q x a => good_family_realization_exists C W D q.1.1 x.1 a)

def bundle_inclusion_hom (Γ : reduction_problem_data) (C : ∀ π, Γ.X π → two_generator_field_structure) (W : Γ.P → Type) (D : Γ.P → ℕ) :
    Hom (((extend_graph_with_good_family_data Γ C W D).top_index W).map_nat_indexed.color_count fun _ => B) (extend_with_weighted_bundle Γ C W D) :=
  ⟨fun q => q, admissible_growth.id', fun s => ⟨(s.1.1, s.2), s.1.2⟩,
    fun _ => Sum.elim (Sum.elim (fun g => .inl (.inl g)) .inr) (fun w => .inl (.inr w)),
    fun _ _ _ h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩⟩

def reindex_bundle_hom (Γ : reduction_problem_data) (W : Γ.P → Type) (W' : (base_change_with_trivial_bundle Γ W).P → Type) : Hom ((base_change_with_trivial_bundle Γ W).color_count W') Γ :=
  (Hom.incl_extended _ _).trans ((Hom.incl_extended _ _).trans ((Hom.proj_nat_indexed _).trans (Hom.proj_sigma Γ W)))

section
variable (hD : forcing_relation_axioms) (hT : definable_complex_functions_axioms) (hP : complex_encoding_properties) (hR : homogeneous_eval_membership_relation)
variable {Γ : reduction_problem_data} {C : ∀ π, Γ.X π → two_generator_field_structure}
include hD hT hP hR

theorem universal_property_of_solution (hC : transcendental_extension_transcendental_valuation_approximation_2 Γ C) {φ : ∀ π x, (C π x).K} {e : Γ.P → ℕ} (cartan_element_bracket_action : admissible_growth e) (he : ∀ π x, element_degree_as_nat ℂ (φ π x) ≤ e π)
    (h : ∀ (Γ' : reduction_problem_data) (ρ : Hom Γ' Γ) ψ, bounded_and_interpolates Γ' (ρ.pull_2 C) ψ → norm_decomposition Γ' fun π x => ψ π x = φ (ρ.par π) (ρ.pt x)) :
    bounded_and_interpolates Γ C φ :=
  ⟨⟨e, cartan_element_bracket_action, he⟩, norm_decomposition.congr (h _ (graph_hom_to_constant_label_graph Γ) _ (bounded_family_from_pointwise hD hT hP hR (hC.pull (graph_hom_to_constant_label_graph Γ)) (admissible_growth.snd admissible_growth.id')
    (hD.var (Γ := Γ.map_nat_indexed) fun _ => B))) fun _ _ => eq_comm⟩

theorem weighted_bundle_satisfies_predicate (hC : transcendental_extension_transcendental_valuation_approximation_2 Γ C) {W : Γ.P → Type} {D : Γ.P → ℕ} (cubic_expansion_param : admissible_growth D) :
    bounded_and_interpolates_with_type (extend_graph_with_good_family_data Γ C W D) ((Hom.incl_extended_general Γ _ _ _ _).pull_2 C) W fun _ x => x.2.down.1 := by
  obtain ⟨n, pairwise_sup_bound, hn⟩ := hC.1
  refine ⟨⟨fun p => 4 * D p.1 * n p.1, (((admissible_growth.const 4).mul cubic_expansion_param).mul pairwise_sup_bound).comp (admissible_growth.approx_pi admissible_growth.id'), fun p x => ?_⟩, ?_⟩
  · show element_degree_as_nat ℂ (x.2.down.1 p.2) ≤ 4 * D p.1 * n p.1
    obtain ⟨y, hy⟩ := x.2.down.2 p.2
    rw [hy]
    exact (hR _ _ (hn p.1 x.1)).1 _ _
  have hb : norm_decomposition ((base_change_with_trivial_bundle Γ W).color_count fun q => W q.1.1 × B) fun q x =>
      (C q.1.1 x.1.1).submodule_of_sub (D q.1.1) (fun m => x.2 (q.1.2, m)) = (C q.1.1 x.1.1).submodule_of_sub q.2 x.1.2 :=
    well_defined_graph_labels_and_bundle_constructions hD hT hP (hC.pull (reindex_bundle_hom Γ W fun q => W q.1.1 × B))
      (cubic_expansion_param.comp (reindex_bundle_hom Γ W fun q => W q.1.1 × B).chain_from_atTop_convergence) (admissible_growth.snd admissible_growth.id')
      (analytic_pullback_graph_labels_and_bundle_constructions (hD.var (Γ := base_change_with_trivial_bundle Γ W) fun q => W q.1.1 × B) fun q m => (q.1.2, m))
      (is_section_with_fiber.pull (hD.var (Γ := (Γ.top_index W).map_nat_indexed) fun _ => B) (Hom.incl_extended (base_change_with_trivial_bundle Γ W) _))
  have he : norm_decomposition (extend_with_weighted_bundle Γ C W D) fun q x => x.2.down.1 q.1.2 = (C q.1.1 x.1.1).submodule_of_sub q.2 x.1.2 :=
    hD.base_change_property (Γ := base_change_with_trivial_bundle Γ W) (Y := fun q x => good_tuple_structure_truncated_gauge_approximation C W D q.1.1 x.1) (W := fun q => W q.1.1 × B)
      (r := fun q x a v => good_family_realization_predicate C W D q.1.1 x.1 a v) (h := fun q x a => good_family_realization_exists C W D q.1.1 x.1 a)
      (R := fun q x a => a.down.1 q.1.2 = (C q.1.1 x.1).submodule_of_sub q.2 x.2)
      (R' := fun q x v => (C q.1.1 x.1).submodule_of_sub (D q.1.1) (fun m => v (q.1.2, m)) = (C q.1.1 x.1).submodule_of_sub q.2 x.2) hb
      fun q x a v frame_derivative_formula => by rw [frame_derivative_formula q.1.2]
  exact norm_decomposition.congr (he.pull (bundle_inclusion_hom Γ C W D)) fun _ _ => Iff.rfl

theorem existence_of_bounded_witness (hC : transcendental_extension_transcendental_valuation_approximation_2 Γ C) {W : Γ.P → Type} {R : ∀ π x, (W π → (C π x).K) → Prop} (e : Γ.P → ℕ) (cartan_element_bracket_action : admissible_growth e)
    (hb : ∀ π x f, R π x f → ∃ f', (∀ w, element_degree_as_nat ℂ (f' w) ≤ e π) ∧ R π x f')
    (h_has_fderiv : ∀ (Γ' : reduction_problem_data) (ρ : Hom Γ' Γ) f, bounded_and_interpolates_with_type Γ' (ρ.pull_2 C) (fun π => W (ρ.par π)) f →
      norm_decomposition Γ' fun π x => R (ρ.par π) (ρ.pt x) (f π x)) : norm_decomposition Γ fun π x => ∃ f, R π x f := by
  obtain ⟨n, pairwise_sup_bound, hn⟩ := hC.1
  obtain ⟨D, cubic_expansion_param, h_obtain_mid⟩ : ∃ D : Γ.P → ℕ, admissible_growth D ∧ ∀ π k, k ≤ e π → k + (n π + 1) ^ 2 ≤ D π :=
    ⟨_, cartan_element_bracket_action.add ((pairwise_sup_bound.add (admissible_growth.const 1)).pow (admissible_growth.const 2)), fun π k hk => Nat.add_le_add_right hk _⟩
  have h1 : norm_decomposition (Γ.color_count fun π => W π × B) fun π x => ∃ a, good_family_realization_predicate C W D π x.1 a x.2 :=
    norm_decomposition.congr (hD.pure fun _ => True) fun π x => iff_true_intro
      ⟨⟨⟨fun w => (C π x.1).submodule_of_sub (D π) fun m => x.2 (w, m), fun _ => ⟨_, rfl⟩⟩⟩, fun _ => rfl⟩
  have h2 : norm_decomposition (extend_graph_with_good_family_data Γ C W D) fun π x => R π x.1 x.2.down.1 :=
    h_has_fderiv (extend_graph_with_good_family_data Γ C W D) (Hom.incl_extended_general Γ (good_tuple_structure_truncated_gauge_approximation C W D) (fun π => W π × B) (good_family_realization_predicate C W D) (good_family_realization_exists C W D))
      (fun _ x => x.2.down.1) (weighted_bundle_satisfies_predicate hD hT hP hR hC cubic_expansion_param)
  refine norm_decomposition.congr (hD.h_congr_step (Γ := Γ) (Y := good_tuple_structure_truncated_gauge_approximation C W D) (W := fun π => W π × B) (r := good_family_realization_predicate C W D)
    (h := good_family_realization_exists C W D) (R := fun π x a => R π x a.down.1) h1 h2) fun π x =>
    ⟨fun ⟨f, hf⟩ => ?_, fun ⟨a, ha⟩ => ⟨_, ha⟩⟩
  obtain ⟨f', hf', hr⟩ := hb π x f hf
  exact ⟨⟨⟨f', fun w => (hR _ _ (hn π x)).2 _ _ (h_obtain_mid π _ (hf' w))⟩⟩, hr⟩

end
end graph_labels_and_bundle_constructions
end bounded_height_framework.algebraic_independence_bounding

