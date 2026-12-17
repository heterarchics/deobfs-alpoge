import Proofs.transcendence_main_implications
noncomputable section
namespace bounded_height_framework.algebraic_independence_bounding
namespace graph_labels_and_bundle_constructions
open MvPolynomial reduced_basis_valuation
open scoped Classical

abbrev B := Bool × ℕ × ℕ

def hom_of_family_map (Γ : reduction_problem_data) {W W' : Γ.P → Type} (f : ∀ π, W π → W' π) : Hom (Γ.top_index W) (Γ.top_index W') :=
  ⟨fun p => ⟨p.1, f p.1 p.2⟩, admissible_growth.of_size_dominated admissible_growth.id' fun _ => le_rfl, fun x => x, fun _ v => v, fun _ _ _ h => h⟩

theorem analytic_pullback_graph_labels_and_bundle_constructions {Γ : reduction_problem_data} {W W' : Γ.P → Type} {a : ∀ π, Γ.X π → W' π → ℂ} (h : is_section_with_fiber Γ W' a)
    (f : ∀ π, W π → W' π) : is_section_with_fiber Γ W fun π x w => a π x (f π w) := is_section_transcendence_main_implications.pull h (hom_of_family_map Γ f)

theorem generic_forall_lift (hD : forcing_relation_axioms) {Γ : reduction_problem_data} {W : Γ.P → Type} {R : ∀ π, Γ.X π → (W π → ℂ) → Prop}
    (h : norm_decomposition (Γ.color_count W) fun π x => R π x.1 x.2) : norm_decomposition Γ fun π x => ∀ a, R π x a :=
  hD.h_wide_submodule fun _ ρ _ ha => hD.subst (R := fun π x b => R (ρ.par π) (ρ.pt x) b) (h.pull (ρ.color_count W)) ha

theorem generic_exists_lift (hD : forcing_relation_axioms) {Γ : reduction_problem_data} {W : Γ.P → Type} {R : ∀ π, Γ.X π → (W π → ℂ) → Prop}
    (h : norm_decomposition (Γ.color_count W) fun π x => R π x.1 x.2) : norm_decomposition Γ fun π x => ∃ a, R π x a :=
  hD.h_congr_2 fun _ ρ _ ha => hD.subst (R := fun π x b => R (ρ.par π) (ρ.pt x) b) (h.pull (ρ.color_count W)) ha

abbrev nonvanishing_on_variety (Γ : reduction_problem_data) (p : ∀ π, Γ.X π → MvPolynomial (Fin 2) ℂ) : Prop :=
  is_section_transcendence_main_implications (Γ.color_count fun _ => Fin 2) fun π x => eval x.2 (p π x.1)

section
variable {Γ : reduction_problem_data}

theorem nonvanishing_of_product_family (hD : forcing_relation_axioms) (hP : complex_encoding_properties) {D : Γ.P → ℕ} (cubic_expansion_param : admissible_growth D) {y : ∀ π, Γ.X π → ℕ × ℕ → ℂ}
    (hy : is_section_with_fiber Γ (fun _ => ℕ × ℕ) y) : nonvanishing_on_variety Γ fun π x => q_cross_term (D π) (y π x) :=
  hP.cutoff_function_def (Γ := Γ.color_count fun _ => Fin 2) cubic_expansion_param (is_section_with_fiber.pull hy (Hom.incl_extended Γ _)) (hD.var _)

theorem nonvanishing_of_bool_component (hD : forcing_relation_axioms) (hP : complex_encoding_properties) {D : Γ.P → ℕ} (cubic_expansion_param : admissible_growth D) {y : ∀ π, Γ.X π → B → ℂ}
    (hy : is_section_with_fiber Γ (fun _ => B) y) (b : Bool) : nonvanishing_on_variety Γ fun π x => q_cross_term (D π) fun m => y π x (b, m) :=
  nonvanishing_of_product_family hD hP cubic_expansion_param (analytic_pullback_graph_labels_and_bundle_constructions hy fun _ m => (b, m))

theorem nonvanishing_mul_graph_labels_and_bundle_constructions (hT : definable_complex_functions_axioms) {p q} (hp : nonvanishing_on_variety Γ p) (hq : nonvanishing_on_variety Γ q) : nonvanishing_on_variety Γ fun π x => p π x * q π x :=
  is_section_transcendence_main_implications.congr (hT.mul hp hq) fun _ _ => map_mul _ _ _

theorem add_closed_under (hT : definable_complex_functions_axioms) {p q} (hp : nonvanishing_on_variety Γ p) (hq : nonvanishing_on_variety Γ q) : nonvanishing_on_variety Γ fun π x => p π x + q π x :=
  is_section_transcendence_main_implications.congr (hT.add hp hq) fun _ _ => map_add _ _ _

theorem sub_closed_under (hT : definable_complex_functions_axioms) {p q} (hp : nonvanishing_on_variety Γ p) (hq : nonvanishing_on_variety Γ q) : nonvanishing_on_variety Γ fun π x => p π x - q π x :=
  is_section_transcendence_main_implications.congr (hT.sub hp hq) fun _ _ => map_sub _ _ _

theorem constant_poly_satisfies {a : ∀ π, Γ.X π → ℂ} (ha : is_section_transcendence_main_implications Γ a) : nonvanishing_on_variety Γ fun π x => MvPolynomial.C (a π x) :=
  is_section_transcendence_main_implications.congr (is_section_transcendence_main_implications.pull ha (Hom.incl_extended Γ _)) fun _ _ => eval_C _

theorem aeval_vanishes_on (hD : forcing_relation_axioms) (hT : definable_complex_functions_axioms) (hP : complex_encoding_properties) {C : ∀ π, Γ.X π → two_generator_field_structure} (hC : transcendental_extension_transcendental_valuation_approximation_2 Γ C) {p}
    (hp : nonvanishing_on_variety Γ p) : norm_decomposition Γ fun π x => aeval (C π x).z (p π x) = 0 :=
  norm_decomposition.congr (generic_forall_lift hD (R := fun π x a => (C π x).is_pull_family a → eval a (p π x) = 0) (hD.imp hC.2 (hT.eq hp hT.zero)))
    fun π x => hP.null _ _

theorem field_div_eq_iff_cases {K : Type} [Field K] (a b c d : K) : a / b = c / d ↔ (b = 0 ∧ d = 0) ∨
    (b = 0 ∧ d ≠ 0 ∧ c = 0) ∨ (b ≠ 0 ∧ d = 0 ∧ a = 0) ∨ (b ≠ 0 ∧ d ≠ 0 ∧ a * d - c * b = 0) := by
  rcases eq_or_ne b 0 with hb | hb <;> rcases eq_or_ne d 0 with hd | hd
  · simp [hb, hd]
  · simp [hb, hd, eq_comm (a := (0 : K)), div_eq_zero_iff]
  · simp [hb, hd, div_eq_zero_iff]
  · simp [hb, hd, div_eq_div_iff hb hd, sub_eq_zero]

theorem aeval_ratio_well_defined (hD : forcing_relation_axioms) (hT : definable_complex_functions_axioms) (hP : complex_encoding_properties) {C : ∀ π, Γ.X π → two_generator_field_structure} (hC : transcendental_extension_transcendental_valuation_approximation_2 Γ C)
    {p q p' q'} (hp : nonvanishing_on_variety Γ p) (hq : nonvanishing_on_variety Γ q) (hp' : nonvanishing_on_variety Γ p') (hq' : nonvanishing_on_variety Γ q') :
    norm_decomposition Γ fun π x => aeval (C π x).z (p π x) / aeval (C π x).z (q π x) =
      aeval (C π x).z (p' π x) / aeval (C π x).z (q' π x) := by
  have Z := fun {r} (hr : nonvanishing_on_variety Γ r) => aeval_vanishes_on hD hT hP hC hr
  refine norm_decomposition.congr (hD.or (hD.and (Z hq) (Z hq')) (hD.or (hD.and (Z hq) (hD.and (hD.not (Z hq')) (Z hp')))
    (hD.or (hD.and (hD.not (Z hq)) (hD.and (Z hq') (Z hp)))
      (hD.and (hD.not (Z hq)) (hD.and (hD.not (Z hq')) (Z (sub_closed_under hT (nonvanishing_mul_graph_labels_and_bundle_constructions hT hp hq') (nonvanishing_mul_graph_labels_and_bundle_constructions hT hp' hq))))))))
    fun π x => ?_
  rw [field_div_eq_iff_cases]
  simp only [map_sub, map_mul, ne_eq]

theorem well_defined_graph_labels_and_bundle_constructions (hD : forcing_relation_axioms) (hT : definable_complex_functions_axioms) (hP : complex_encoding_properties) {C : ∀ π, Γ.X π → two_generator_field_structure} (hC : transcendental_extension_transcendental_valuation_approximation_2 Γ C)
    {D D' : Γ.P → ℕ} (cubic_expansion_param : admissible_growth D) (h_chain_tails : admissible_growth D') {y y' : ∀ π, Γ.X π → B → ℂ} (hy : is_section_with_fiber Γ (fun _ => B) y)
    (hy' : is_section_with_fiber Γ (fun _ => B) y') : norm_decomposition Γ fun π x => (C π x).submodule_of_sub (D π) (y π x) = (C π x).submodule_of_sub (D' π) (y' π x) :=
  aeval_ratio_well_defined hD hT hP hC (nonvanishing_of_bool_component hD hP cubic_expansion_param hy true) (nonvanishing_of_bool_component hD hP cubic_expansion_param hy false) (nonvanishing_of_bool_component hD hP h_chain_tails hy' true)
    (nonvanishing_of_bool_component hD hP h_chain_tails hy' false)

theorem phi_equals (hD : forcing_relation_axioms) {C : ∀ π, Γ.X π → two_generator_field_structure} {φ : ∀ π x, (C π x).K} (h : bounded_and_interpolates Γ C φ) {D : Γ.P → ℕ}
    (cubic_expansion_param : admissible_growth D) {y : ∀ π, Γ.X π → B → ℂ} (hy : is_section_with_fiber Γ (fun _ => B) y) :
    norm_decomposition Γ fun π x => φ π x = (C π x).submodule_of_sub (D π) (y π x) :=
  hD.subst (R := fun π x v => φ π x = (C π x).submodule_of_sub (D π) v) (h.2.pull (((Hom.id_2 Γ).lift_nat_indexed cubic_expansion_param).color_count _)) hy

end

theorem zero_is_zero_graph_labels_and_bundle_constructions (D : ℕ) : q_cross_term D (fun _ => 0) = 0 := by simp [q_cross_term]

theorem exists_nonvanishing_rep (hR : homogeneous_eval_membership_relation) (hP : complex_encoding_properties) (C : two_generator_field_structure) (n : ℕ) (hn : C.filtered_ring_structure_witt_verschiebung_filtration n) (f : C.K) (D : ℕ)
    (hD : element_degree_as_nat ℂ f + (n + 1) ^ 2 ≤ D) : ∃ y, f = C.submodule_of_sub D y ∧ aeval C.z (q_cross_term D fun m => y (false, m)) ≠ 0 := by
  by_cases hf : f = 0
  · refine ⟨fun q : B => if q.1 then 0 else (1 : MvPolynomial (Fin 2) ℂ).coeff
      (Finsupp.equivFunOnFinite.symm ![q.2.1, q.2.2]), ?_⟩
    have h1 : q_cross_term D (fun m => (1 : MvPolynomial (Fin 2) ℂ).coeff (Finsupp.equivFunOnFinite.symm ![m.1, m.2])) = 1 :=
      hP.surjective_cover 1 D fun j => by rw [← C_1, degreeOf_C]; exact Nat.zero_le _
    simp only [Bool.false_eq_true, ite_false, ite_true, two_generator_field_structure.submodule_of_sub, h1, zero_is_zero_graph_labels_and_bundle_constructions, map_zero, map_one, zero_div, hf]
    exact ⟨trivial, one_ne_zero⟩
  · obtain ⟨y, hy⟩ := (hR C n hn).2 f D hD
    refine ⟨y, hy, fun h0 => hf ?_⟩
    rw [hy, two_generator_field_structure.submodule_of_sub, h0, div_zero]

end graph_labels_and_bundle_constructions
end bounded_height_framework.algebraic_independence_bounding

