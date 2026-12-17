import Proofs.bundle_analytic_nonvanishing
noncomputable section
namespace bounded_height_framework.algebraic_independence_bounding
namespace graph_labels_and_bundle_constructions
open MvPolynomial reduced_basis_valuation
open scoped Classical

abbrev graph_with_constant_label (Γ : reduction_problem_data) : reduction_problem_data := Γ.map_nat_indexed.color_count fun _ => B

def graph_hom_to_constant_label_graph (Γ : reduction_problem_data) : Hom (graph_with_constant_label Γ) Γ := (Hom.incl_extended Γ.map_nat_indexed _).trans (Hom.proj_nat_indexed Γ)

abbrev graph_with_bool_product_label (Γ : reduction_problem_data) : reduction_problem_data := (graph_with_constant_label Γ).color_count fun _ => Bool × B

def graph_hom_to_bool_product_label_graph (Γ : reduction_problem_data) : Hom (graph_with_bool_product_label Γ) Γ := (Hom.incl_extended (graph_with_constant_label Γ) _).trans (graph_hom_to_constant_label_graph Γ)

theorem mv_polynomial_C_extraction (y : ℕ × ℕ → ℂ) : q_cross_term 0 y = MvPolynomial.C (y (0, 0)) := by simp [q_cross_term]

theorem fraction_addition_rule {K : Type} [Field K] {a b c d t : K} (hb : b ≠ 0) (hd : d ≠ 0) :
    a / b + c / d = t ↔ (a * d + c * b) / (b * d) = t := by
  rw [div_add_div _ _ hb hd, mul_comm b c]

theorem exists_nonvanishing_pair_extension (hR : homogeneous_eval_membership_relation) (hP : complex_encoding_properties) {C0 : two_generator_field_structure} {n : ℕ} (hn : C0.filtered_ring_structure_witt_verschiebung_filtration n) {f g : C0.K} {D : ℕ}
    (hf : element_degree_as_nat ℂ f + (n + 1) ^ 2 ≤ D) (hg : element_degree_as_nat ℂ g + (n + 1) ^ 2 ≤ D) :
    ∃ v : Bool × B → ℂ, f = C0.submodule_of_sub D (fun w => v (true, w)) ∧ g = C0.submodule_of_sub D (fun w => v (false, w)) ∧
      aeval C0.z (q_cross_term D fun m => v (true, false, m)) ≠ 0 ∧ aeval C0.z (q_cross_term D fun m => v (false, false, m)) ≠ 0 := by
  obtain ⟨v1, e1, derivation_pair_in_closure⟩ := exists_nonvanishing_rep hR hP _ _ hn _ _ hf
  obtain ⟨v2, e2, total_scale⟩ := exists_nonvanishing_rep hR hP _ _ hn _ _ hg
  exact ⟨fun q => cond q.1 (v1 q.2) (v2 q.2), e1, e2, derivation_pair_in_closure, total_scale⟩

def fin_two_basis_pair (i : Fin 2) : ℕ × ℕ := if i = 0 then (1, 0) else (0, 1)

theorem eval_recovers_z_at_basis (C0 : two_generator_field_structure) (i : Fin 2) :
    C0.submodule_of_sub 1 (fun q => if q = (true, fin_two_basis_pair i) ∨ q = (false, 0, 0) then 1 else 0) = C0.z i := by
  fin_cases i <;> simp [two_generator_field_structure.submodule_of_sub, q_cross_term, Finset.sum_product, Finset.sum_range_succ, fin_two_basis_pair]

section
variable (hD : forcing_relation_axioms) (hT : definable_complex_functions_axioms) (h_divides : height_axioms_hold_transcendence_main_implications) (hP : complex_encoding_properties) (hR : homogeneous_eval_membership_relation)
variable {Γ : reduction_problem_data} {C : ∀ π, Γ.X π → two_generator_field_structure}
include hD hT hP hR

theorem bounded_family_from_pointwise (hC : transcendental_extension_transcendental_valuation_approximation_2 Γ C) {D : Γ.P → ℕ} (cubic_expansion_param : admissible_growth D) {y : ∀ π, Γ.X π → B → ℂ} (hy : is_section_with_fiber Γ (fun _ => B) y) :
    bounded_and_interpolates Γ C fun π x => (C π x).submodule_of_sub (D π) (y π x) := by
  obtain ⟨n, pairwise_sup_bound, hn⟩ := hC.1
  exact ⟨⟨fun π => 4 * D π * n π, ((admissible_growth.const 4).mul cubic_expansion_param).mul pairwise_sup_bound, fun π x => (hR _ _ (hn π x)).1 _ _⟩,
    well_defined_graph_labels_and_bundle_constructions hD hT hP (hC.pull (graph_hom_to_constant_label_graph Γ)) (cubic_expansion_param.comp (graph_hom_to_constant_label_graph Γ).chain_from_atTop_convergence) (admissible_growth.snd admissible_growth.id') (is_section_with_fiber.pull hy (graph_hom_to_constant_label_graph Γ))
      (hD.var _)⟩

theorem height_one_set (hC : transcendental_extension_transcendental_valuation_approximation_2 Γ C) {φ ψ : ∀ π x, (C π x).K} (hφ : bounded_and_interpolates Γ C φ) (hψ : bounded_and_interpolates Γ C ψ) :
    ∃ D : Γ.P → ℕ, admissible_growth D ∧ (∀ π x, element_degree_as_nat ℂ (φ π x) + (hC.1.choose π + 1) ^ 2 ≤ D π) ∧
      ∀ π x, element_degree_as_nat ℂ (ψ π x) + (hC.1.choose π + 1) ^ 2 ≤ D π := by
  obtain ⟨pairwise_sup_bound, -⟩ := hC.1.choose_spec
  obtain ⟨e, cartan_element_bracket_action, he⟩ := hφ.1
  obtain ⟨e', h_e_prime, coroot_commutes_with_other_e⟩ := hψ.1
  exact ⟨_, (cartan_element_bracket_action.add h_e_prime).add ((pairwise_sup_bound.add (admissible_growth.const 1)).pow (admissible_growth.const 2)),
    fun π x => Nat.add_le_add_right (Nat.le_add_right_of_le (he π x)) _,
    fun π x => Nat.add_le_add_right ((coroot_commutes_with_other_e π x).trans (Nat.le_add_left _ _)) _⟩

theorem bounded_families_coincide (hC : transcendental_extension_transcendental_valuation_approximation_2 Γ C) {φ ψ : ∀ π x, (C π x).K} (hφ : bounded_and_interpolates Γ C φ) (hψ : bounded_and_interpolates Γ C ψ) :
    norm_decomposition Γ fun π x => φ π x = ψ π x := by
  obtain ⟨D, cubic_expansion_param, nat_degree_eq_d, -⟩ := height_one_set hD hT hP hR hC hφ hψ
  have hn := hC.1.choose_spec.2
  have h_chain_tails := cubic_expansion_param.comp (Hom.incl_extended Γ fun _ => B).chain_from_atTop_convergence
  refine norm_decomposition.congr (generic_exists_lift hD (R := fun π x v => φ π x = (C π x).submodule_of_sub (D π) v ∧ ψ π x = (C π x).submodule_of_sub (D π) v)
    (hD.and (phi_equals hD (hφ.pull (Hom.incl_extended Γ _)) h_chain_tails (hD.var _))
      (phi_equals hD (hψ.pull (Hom.incl_extended Γ _)) h_chain_tails (hD.var _)))) fun π x => ⟨fun h => ?_, fun ⟨_, h1, h2⟩ => h1.trans h2.symm⟩
  obtain ⟨v, frame_derivative_formula⟩ := (hR _ _ (hn π x)).2 _ _ (nat_degree_eq_d π x)
  exact ⟨v, frame_derivative_formula, h ▸ frame_derivative_formula⟩

theorem algebra_map_is_bounded (hC : transcendental_extension_transcendental_valuation_approximation_2 Γ C) {a : ∀ π, Γ.X π → ℂ} (ha : is_section_transcendence_main_implications Γ a) :
    bounded_and_interpolates Γ C fun π x => algebraMap ℂ _ (a π x) := by
  have hy : is_section_with_fiber Γ (fun _ => B) fun π x q => if q = (true, 0, 0) then a π x else if q = (false, 0, 0) then 1 else 0 :=
    hT.ite (hD.pure (Γ := Γ.top_index fun _ => B) fun p => p.2 = (true, 0, 0)) (is_section_transcendence_main_implications.pull ha (Hom.proj_sigma Γ _))
      (hT.ite (hD.pure (Γ := Γ.top_index fun _ => B) fun p => p.2 = (false, 0, 0)) hT.one hT.zero)
  exact bounded_and_interpolates.congr (bounded_family_from_pointwise hD hT hP hR hC (admissible_growth.const 0) hy) fun π x => by simp [two_generator_field_structure.submodule_of_sub, mv_polynomial_C_extraction]

theorem z_projection_is_bounded (hC : transcendental_extension_transcendental_valuation_approximation_2 Γ C) (j : Γ.P → Fin 2) : bounded_and_interpolates Γ C fun π x => (C π x).z (j π) := by
  have hy : is_section_with_fiber Γ (fun _ => B) fun π _ q => if q = (true, fin_two_basis_pair (j π)) ∨ q = (false, 0, 0) then 1 else 0 :=
    hT.ite (hD.pure (Γ := Γ.top_index fun _ => B) fun p => p.2 = (true, fin_two_basis_pair (j p.1)) ∨ p.2 = (false, 0, 0)) hT.one hT.zero
  exact bounded_and_interpolates.congr (bounded_family_from_pointwise hD hT hP hR hC (admissible_growth.const 1) hy) fun π x => (eval_recovers_z_at_basis (C π x) (j π)).symm

end
end graph_labels_and_bundle_constructions
end bounded_height_framework.algebraic_independence_bounding

