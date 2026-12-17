import Proofs.unique_valuation_ext
noncomputable section
namespace bounded_height_framework.algebraic_independence_bounding.valuation_algebraic_properties
open reduced_basis_valuation

abbrev forcing_index_type (Γ : reduction_problem_data) (C : ∀ π, Γ.X π → two_generator_field_structure) (W : Γ.P → Type) : ∀ π, Γ.X π → Type 1 :=
  fun π x => ULift.{1} (W π → valuation_subring_data_reduced_basis_valuation ℂ (C π x).K)

abbrev forcing_condition_index (Γ : reduction_problem_data) (W : Γ.P → Type) : Γ.P → Type := fun π => W π × (Bool × ℕ × ℕ)

def probability_x (Γ : reduction_problem_data) (C : ∀ π, Γ.X π → two_generator_field_structure) (W : Γ.P → Type) (D : Γ.P → ℕ) :
    ∀ π x, forcing_index_type Γ C W π x → (forcing_condition_index Γ W π → ℂ) → Prop :=
  fun π x a y => ∀ w (Q : valuation_subring_data_reduced_basis_valuation ℂ (C π x).K),
    Q.upper_tail_sup 1 ((C π x).submodule_of_sub (D π) fun m => y (w, m)) ↔ Q = ULift.down a w

theorem forcing_existence_of_witness (fd : frame_properties_hold) (rep : homogeneous_eval_membership_relation) {Γ : reduction_problem_data} {C : ∀ π, Γ.X π → two_generator_field_structure}
    {W : Γ.P → Type} {n g : Γ.P → ℕ} (hn : ∀ π x, (C π x).filtered_ring_structure_witt_verschiebung_filtration (n π))
    (hg : ∀ π x, genus_2 ℂ (C π x).K ≤ g π) :
    ∀ π x a, ∃ y, probability_x Γ C W (fun π => bound_g_plus_n_squared (g π) (n π)) π x a y := by
  intro π x a
  have : ∀ w, ∃ linearized_direction_value : Bool × ℕ × ℕ → ℂ, ∀ Q : valuation_subring_data_reduced_basis_valuation ℂ (C π x).K,
      Q.upper_tail_sup 1 ((C π x).submodule_of_sub (bound_g_plus_n_squared (g π) (n π)) linearized_direction_value) ↔ Q = ULift.down a w := by
    intro w
    obtain ⟨f, hfd, hf⟩ := (fd ℂ (C π x).K).single (ULift.down a w)
    obtain ⟨linearized_direction_value, rfl⟩ := (rep (C π x) (n π) (hn π x)).2 f (bound_g_plus_n_squared (g π) (n π))
      (Nat.add_le_add_right (hfd.trans (Nat.add_le_add_right (hg π x) 1)) _)
    exact ⟨linearized_direction_value, hf⟩
  choose linearized_direction_value hyw using this
  exact ⟨fun p => linearized_direction_value p.1 p.2, hyw⟩

abbrev forcing_extension_basic (Γ : reduction_problem_data) (C : ∀ π, Γ.X π → two_generator_field_structure) (W : Γ.P → Type) (D : Γ.P → ℕ)
    (h : ∀ π x a, ∃ y, probability_x Γ C W D π x a y) : reduction_problem_data :=
  Γ.ext (forcing_index_type Γ C W) (forcing_condition_index Γ W) (probability_x Γ C W D) h

abbrev forcing_extension_product (Γ : reduction_problem_data) (C : ∀ π, Γ.X π → two_generator_field_structure) (W : Γ.P → Type) (D : Γ.P → ℕ)
    (h : ∀ π x a, ∃ y, probability_x Γ C W D π x a y) : reduction_problem_data :=
  (((Γ.top_index W).map_nat_indexed).color_count fun _ => Bool × ℕ × ℕ).ext (fun p x => forcing_index_type Γ C W p.1.1 x.1)
    (fun p => forcing_condition_index Γ W p.1.1) (fun p x a y => probability_x Γ C W D p.1.1 x.1 a y) fun p x a => h p.1.1 x.1 a

def forcing_extension_isomorphism (Γ : reduction_problem_data) (C : ∀ π, Γ.X π → two_generator_field_structure) (W : Γ.P → Type) (D : Γ.P → ℕ)
    (h : ∀ π x a, ∃ y, probability_x Γ C W D π x a y) :
    Hom ((((forcing_extension_basic Γ C W D h).top_index W).map_nat_indexed).color_count fun _ => Bool × ℕ × ℕ) (forcing_extension_product Γ C W D h) :=
  ⟨fun p => p, admissible_growth.id', fun x => ⟨(x.1.1, x.2), x.1.2⟩,
    fun _ => Sum.elim (Sum.elim (fun v => .inl (.inl v)) .inr) (fun w => .inl (.inr w)),
    fun _ _ _ hy => ⟨⟨hy.1.1, hy.2⟩, hy.1.2⟩⟩

abbrev product_triple_construction (Γ : reduction_problem_data) (W : Γ.P → Type) : reduction_problem_data := ((Γ.top_index W).map_nat_indexed).color_count fun _ => Bool × ℕ × ℕ

abbrev product_triple_family (Γ : reduction_problem_data) (W : Γ.P → Type) : (product_triple_construction Γ W).P → Type := fun p => forcing_condition_index Γ W p.1.1

abbrev product_triple_homomorphism (Γ : reduction_problem_data) (W : Γ.P → Type) : Hom ((product_triple_construction Γ W).color_count (product_triple_family Γ W)) Γ :=
  (Hom.incl_extended _ _).trans ((Hom.incl_extended _ _).trans ((Hom.proj_nat_indexed _).trans (Hom.proj_sigma Γ W)))

theorem forcing_existence_from_coverage (dl : forcing_relation_axioms) (drop_prefix_x : definable_complex_functions_axioms) (rel : integral_degree_bound) (kl : extended_defining_structure) {Γ : reduction_problem_data}
    {C : ∀ π, Γ.X π → two_generator_field_structure} {W : Γ.P → Type} {D : Γ.P → ℕ} (hc : transcendental_extension_transcendental_valuation_approximation_2 Γ C) (cubic_expansion_param : admissible_growth D)
    (h : ∀ π x a, ∃ y, probability_x Γ C W D π x a y) :
    vanishes_with_type (forcing_extension_basic Γ C W D h) ((Hom.incl_extended_general Γ _ _ _ h).pull_2 C) W fun π x => ULift.down x.2 := by
  have E := dl.base_change_property (Γ := product_triple_construction Γ W)
    (Y := fun p x => forcing_index_type Γ C W p.1.1 x.1) (W := product_triple_family Γ W)
    (r := fun p x a y => probability_x Γ C W D p.1.1 x.1 a y) (h := fun p x a => h p.1.1 x.1 a)
    (R := fun p x a => (ULift.down a p.1.2).upper_tail_sup 1 ((C p.1.1 x.1).submodule_of_sub p.2 x.2))
    (R' := fun p x y => Z ((C p.1.1 x.1).submodule_of_sub (D p.1.1) fun m => y (p.1.2, m))
      ((C p.1.1 x.1).submodule_of_sub p.2 x.2)) ?_ ?_
  · exact norm_decomposition.pull E (forcing_extension_isomorphism Γ C W D h)
  · have hc0 := hc.pull (product_triple_homomorphism Γ W)
    have hu := kl.el hc0 (cubic_expansion_param.comp (product_triple_homomorphism Γ W).chain_from_atTop_convergence)
      (same_unitary_orbit_pullback (V := fun _ => Bool × ℕ × ℕ) (dl.var (product_triple_family Γ W)) fun p m => (p.1.2, m))
    have frame_derivative_formula := kl.el (D := fun p : (Σ π, W π) × ℕ => p.2) hc0 (admissible_growth.snd admissible_growth.id')
      ((dl.var (Γ := (Γ.top_index W).map_nat_indexed) fun _ => Bool × ℕ × ℕ).pull (Hom.incl_extended (product_triple_construction Γ W) (product_triple_family Γ W)))
    exact same_unitary_orbit_of_valid_data dl drop_prefix_x rel kl hc0 hu frame_derivative_formula
  · intro p x a y hr
    exact ⟨fun h' => ⟨_, (hr _ _).2 rfl, h'⟩, fun ⟨Q, hQ, frame_derivative_formula⟩ => (hr _ _).1 hQ ▸ frame_derivative_formula⟩

end bounded_height_framework.algebraic_independence_bounding.valuation_algebraic_properties
