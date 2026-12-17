import Proofs.bounded_dependence_transcendence

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.derivation_basis_structure
open Matrix Set almost_complex_lattice_automorphic.good_tuple_structure_polynomial_representation_and_determinant_solvers
variable {D : data_bundle_almost_complex_lattice_automorphic} {Γ : Subgroup (gl_int D.n)}

theorem scaled_vector_in_span_bounded_dependence_structure {n : ℕ} (L : structure_alt_jac n) (P) (α : sq_matrix n ℚ) (h : ∀ x, α * ad L ℚ x = ad L ℚ (α *ᵥ x) * α) :
    α.map (Rat.cast : ℚ → ℝ) *ᵥ P ∈ image_set_under_morphism L L P :=
  ⟨⊤, α, ⟨fun _ _ _ _ => trivial, almost_complex_lattice_automorphic.L.mem_real_span_top⟩, fun x _ y _ => by rw [mulVec_mulVec, h, mulVec_mulVec], rfl⟩
theorem bounded_set_finite_bounded_dependence_structure (n N : ℕ) : {U : nat_le_mul_class n | choice_admissibility U N}.Finite :=
  (((finite_Icc (fun _ => -(N : ℤ)) fun _ => (N : ℤ)).image (cast_vec_int_to_rat (n := n))).finite_subsets.image (Submodule.span ℚ)).subset
    fun U u => ⟨{x ∈ U | ∃ a : Fin n → ℤ, (x = fun i => (a i : ℚ)) ∧ ∀ i, |a i| ≤ N}, fun _ ⟨_, a, e, b⟩ =>
      ⟨a, ⟨fun i => (abs_le.1 (b i)).1, fun i => (abs_le.1 (b i)).2⟩, e.symm⟩,
      (Submodule.span_le.2 fun _ => And.left).antisymm u⟩
theorem least_element_set_finite (v : p_adic_data_structure) (ar : galois_scheme_definitions D.L D.y₀ Γ) (h : galois_automorphisms_alg_closure D.L D.y₀ Γ) (c : separating_tuple D.L D.y₀ Γ) (s d) :
    {S | ∃ J, c.filtered_ring_structure_witt_verschiebung_filtration s d J ∧ IsLeast {S | schneider_transcendence_height D.L D.y₀ Γ S ∧ J ∈ S} S}.Finite :=
  (h c s).elim fun e h => ((bounded_set_finite_bounded_dependence_structure D.n ((d + 1) ^ e)).image fun U => jet_universe_contains_special_set Γ (h_omega_set D.L D.y₀ U)).subset fun _ ⟨J, a, b⟩ =>
    let ⟨_, g, U, i, j, k⟩ := h d J a
    ⟨U, j, (congrArg (jet_universe_contains_special_set Γ) (membership_gives_decomposition ⟨group_action_preserves_subset v.lv ((compatible_structure_canonical_family v ar).g1 g) a.1, i.1⟩).2).trans
      ((congrFun (congrFun y0_map_eq_fun_comp _) _).symm.trans (k.unique b))⟩
theorem existence_of_covering_element_bounded_dependence_structure (v : p_adic_data_structure) (col_dot_symm : submodule_correspondence_property) (g : Γ ≤ D.tag_of 1) (c : separating_tuple D.L D.y₀ Γ) {y} (m : y ∈ D.X) : ∃ s, c.filtered_ring_structure_witt_verschiebung_filtration s 1 y := by
  classical
  obtain ⟨u, -, b⟩ := exists_with_subfield_closure v col_dot_symm g c
  exact ⟨Finset.univ.image fun p : _ × _ => u y p.1 / u y p.2, (b _ 1 y).2 ⟨m, ⊥, inferInstance, IntermediateField.finrank_bot.le,
    fun i j => IntermediateField.algebraMap_mem _ (⟨_, Subfield.subset_closure (Finset.mem_image_of_mem _ (Finset.mem_univ (j, i)))⟩ :
      Subfield.closure _)⟩⟩
theorem membership_in_bounded_dependence_structure {y} (h : D.matrix_entrywise_bounded_analytic y) {m : ℕ} (L' : structure_alt_jac m) (P) : y ∈ algebraic_hull_set D.L L' P := by
  refine ⟨(⊤ : nat_le_mul_class m).prod (D.minimal_sub_object y), fun a u b w => ⟨trivial, (L.projection_satisfies_relation h.1).2.1 _ u.2 _ w.2⟩, ?_, fun b u =>
    L.ad_real_span_pair_closure (W := ⊥) (fun a i z j => orbit_closure_of_bot.le (L.coe_mem_real_span (h.2.le (Submodule.subset_span ⟨a, i, z, j, rfl⟩)))) y
      (L.projection_satisfies_relation h.1).2.2 _ (L.coe_mem_real_span u.2)⟩
  rw [show (P, y) = (P, 0) + (0, y) by simp]
  refine add_mem ((L.real_span_le_iff (W := (Submodule.span ℝ _).comap (LinearMap.inl ℝ _ _))).2 (fun a _ => Submodule.subset_span ?_)
    L.mem_real_span_top) ((L.real_span_le_iff (W := (Submodule.span ℝ _).comap (LinearMap.inr ℝ _ _))).2 (fun a u => Submodule.subset_span ?_)
      (L.projection_satisfies_relation h.1).2.2)
  · exact ⟨(a, 0), ⟨trivial, zero_mem _⟩, Prod.ext rfl (funext fun _ => Rat.cast_zero.symm)⟩
  · exact ⟨(0, a), ⟨trivial, u⟩, Prod.ext (funext fun _ => Rat.cast_zero.symm) rfl⟩
theorem dim_zero_implies_subset_and_cover (v : p_adic_data_structure) (ar : galois_scheme_definitions D.L D.y₀ Γ) {S} (s : schneider_transcendence_height D.L D.y₀ Γ S) {m : ℕ} (L' : structure_alt_jac m) (P) :
    (dim D.L D.y₀ Γ S = 0 → S ⊆ algebraic_hull_set D.L L' P) ∧ is_minimal_variety D.L D.y₀ Γ (algebraic_hull_set D.L L' P) S := by
  have h := compatible_structure_canonical_family v ar
  unfold is_minimal_variety dim irreducible_chain_indices is_irreducible_component_irreducible_component_dimension_3
  rw [h.e]
  refine ⟨fun d y u => membership_in_bounded_dependence_structure (((v.field_special_element_in_closure D).2.1 y (automorphic_forms.complex_factorization.filter_set_subset_of_base ((h.snd v).1 S s).1 u)).2
    (Nat.le_zero.1 ((h.sd_bounded_by_dim v s u).trans_eq d))) L' P, fun W w l y u => by_contra fun z => ?_⟩
  obtain ⟨U, a, rfl⟩ := h.orbit_set_decomposition v s u
  obtain ⟨f, ⟨_, f1, -⟩, f2, l_fixes_vector_c⟩ := (automorphic_forms.complex_factorization.separation_iff_pointwise.1 w).2 y a.1 z
  exact f2 (isClosed_singleton.closure_subset ((((v.ho D).2.1 f f1).1 y a.1).mono (fun _ t => t.1.1) |>.mem_closure
    ((v.field_special_element_in_closure D).2.2 U y a) fun x t => l_fixes_vector_c x (l ⟨membership_in_bounded_dependence_structure t.2 L' P, subset_of_saturation _ _ t.1⟩)))

end almost_complex_lattice_automorphic.derivation_basis_structure
