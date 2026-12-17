module

public import Proofs.abc_conjecture_valuation

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace entropy_decomposition_determinant.module_map_teichmuller
open measure_minkowski_constructions

theorem nonempty_type_x : one_2.Nonempty := ⟨0, by simp [one_2]⟩

theorem map_preserves_property_module_map_teichmuller_5 {A : Type} [IntCast A] {q : move_type (triplet_structure A) → Prop}
    (hq : ∀ x : move_type (triplet_structure ℤ), x.base_change_data → q (x.map fun z l => (z l : A)))
    {x : boolean_formula (move_type (triplet_structure ℤ))} (hx : x.holds_free_lattice_evaluation move_type.base_change_data) : (up A x).holds_free_lattice_evaluation q := by
  induction x with
  | atom y => exact hq y hx
  | sup _ _ ihx ihy | inf _ _ ihx ihy => exact ⟨ihx hx.1, ihy hx.2⟩

namespace natural_params_struct
variable {k : natural_params_struct}

theorem parameter_constraints_weight_vector_atoms.tau_positive (hk : k.parameter_constraints_weight_vector_atoms) (l : Fin 7) : 0 < k.τ l := by
  fin_cases l <;> simp [natural_params_struct.τ, hk.nonneg_real_field.1, one_half_pos.trans hk.transition_from_sum_type.1]

theorem parameter_constraints_weight_vector_atoms.g2_positive (hk : k.parameter_constraints_weight_vector_atoms) : 0 < k.g₂ := hk.γ₂.1.trans_lt hk.γ₂.2

theorem nonnegative_theta_has_hilbert_property {V : Type} {θ : ℝ} (hθ : 0 ≤ θ) : (move_type.c default_weight_vector θ : move_type V).base_change_data := by
  refine ⟨fun l => ?_, ⟨6, by norm_num [default_weight_vector]⟩, hθ⟩
  fin_cases l <;> simp [default_weight_vector]

theorem parameter_constraints_weight_vector_atoms.h_lifted_has_property (hk : k.parameter_constraints_weight_vector_atoms) {V : Type} : (k.h : boolean_formula (move_type V)).holds_free_lattice_evaluation move_type.base_change_data :=
  nonnegative_theta_has_hilbert_property hk.θ.le

theorem o_gamma_has_property {γ : ℝ} (hγ : 0 ≤ γ) : (o γ).holds_free_lattice_evaluation move_type.base_change_data :=
  ⟨Finset.singleton_nonempty 6, hγ⟩

theorem parameter_constraints_weight_vector_atoms.a_components_have_property (hk : k.parameter_constraints_weight_vector_atoms) (v : Fin 3) (e : ℕ) : (k.a v e).holds_free_lattice_evaluation move_type.base_change_data := by
  have h5 : 0 ≤ 5 * k.θ := by linarith [hk.θ]
  simp only [natural_params_struct.a, boolean_formula.list_operation_preserves_predicate, List.mem_map]
  exact ⟨⟨nonempty_type_x, h5⟩, by rintro _ ⟨z, -, rfl⟩; exact ⟨nonempty_type_x, h5⟩⟩

theorem parameter_constraints_weight_vector_atoms.d_components_have_property (hk : k.parameter_constraints_weight_vector_atoms) (v : Fin 3) : (k.d v).holds_free_lattice_evaluation move_type.base_change_data := by
  have h3 : 0 ≤ 3 * k.θ := by linarith [hk.θ]
  simp only [natural_params_struct.d, boolean_formula.list_operation_preserves_predicate, List.mem_map]
  exact ⟨⟨Finset.univ_nonempty, h3⟩,
    by rintro _ ⟨z, -, rfl⟩; exact ⟨Finset.univ_nonempty, h3⟩⟩

theorem g_components_positive {q : Fin 3 × ℕ} (hq : q ∈ k.types) : 0 < k.g q.2 :=
  (Finset.mem_filter.1 hq).2

theorem pair_in_types {v : Fin 3} {e : ℕ} (he : 1 ≤ e ∧ e ≤ k.r₀ ^ 2) (hg : 0 < k.g e) :
    (v, e) ∈ k.types :=
  Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_Icc.2 he⟩, hg⟩

theorem parameter_constraints_weight_vector_atoms.k1_satisfies_weight_vector_atoms (hk : k.parameter_constraints_weight_vector_atoms) : k.k₁.holds_free_lattice_evaluation move_type.base_change_data := by
  rw [natural_params_struct.k₁, boolean_formula.list_operation_preserves_predicate]
  refine ⟨⟨hk.h_lifted_has_property, fun l => ?_, ⟨1, ?_⟩, hk.γ₁⟩, ?_⟩
  · fin_cases l <;> simp [w₁, hk.nonneg_real_field.2, hk.transition_from_sum_type.2]
  · simpa [w₁] using hk.transition_from_sum_type.1.le
  · simp only [List.mem_map, Finset.mem_toList]
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨hk.a_components_have_property _ _, o_gamma_has_property (by linarith [g_components_positive hq, hk.θ])⟩

theorem parameter_constraints_weight_vector_atoms.k2_satisfies_weight_vector_atoms (hk : k.parameter_constraints_weight_vector_atoms) : k.k₂.holds_free_lattice_evaluation move_type.base_change_data := by
  rw [natural_params_struct.k₂, boolean_formula.list_operation_preserves_predicate]
  refine ⟨⟨hk.h_lifted_has_property, fun l => ?_, ⟨1, ?_⟩, hk.γ₂.1⟩, ?_⟩
  · fin_cases l <;> simp [w₂, hk.nonneg_real_field.2, hk.transition_from_sum_type.2]
  · simpa [w₂] using hk.transition_from_sum_type.1.le
  · simp only [List.mem_map]
    rintro _ ⟨v, -, rfl⟩
    exact ⟨⟨hk.k1_satisfies_weight_vector_atoms, hk.d_components_have_property v⟩, o_gamma_has_property (by linarith [hk.g2_positive, hk.θ])⟩

theorem parameter_constraints_weight_vector_atoms.up_preserves_with_tau (hk : k.parameter_constraints_weight_vector_atoms) (R : ultrafilter_growth_data) {x : boolean_formula (move_type (triplet_structure ℤ))}
    (hx : x.holds_free_lattice_evaluation move_type.base_change_data) : (up integer_sequences x).holds_free_lattice_evaluation fun y => y.base_change_data ∧ y.good_sequence_properties R k.τ := by
  refine map_preserves_property_module_map_teichmuller_5 (fun y hy => ?_) hx
  cases y <;> exact ⟨hy, by first | exact integral_point_to_lattice R hk.tau_positive _ | trivial⟩

end natural_params_struct

section Points
variable (a b u u' : ℕ → ℕ) {l : Fin 7}

theorem z1_eq_for_small_l (h4 : (l : ℕ) < 4) : z₁ a b l = vector_x a b u u' l := by
  fin_cases l <;> simp_all [z₁, vector_x]

theorem z2_eq_for_small_l (h4 : (l : ℕ) < 4) : z₂ a b l = evaluate_over_D a b u l := by
  fin_cases l <;> simp_all [z₂, evaluate_over_D]

theorem eq_z1_for_small_l (hl : l ∈ one_2) (h4 : (l : ℕ) < 4) : evaluate_over_D a b u l = z₁ a b l := by
  fin_cases l <;> simp_all [one_2, evaluate_over_D, z₁]

end Points

theorem up_map_commutes_with (i m : ℕ) (x : boolean_formula (move_type (triplet_structure ℤ))) :
    (up integer_sequences x).map (move_type.map (lift_zmod_equidistribution_approximation i m)) = up (ZMod m) x := by
  induction x with
  | atom y => cases y <;> rfl
  | sup x y hx hy => exact congrArg₂ boolean_formula.sup hx hy
  | inf x y hx hy => exact congrArg₂ boolean_formula.inf hx hy

section valuation_subring_residue_field
variable (i m : ℕ) (a b : ℕ → ℕ)

theorem of_z2 : lift_zmod_equidistribution_approximation i m (z₂ a b) = ![(a i : ZMod m), b i, a i, b i, 0, 0, 0] := by
  funext l; fin_cases l <;> simp [lift_zmod_equidistribution_approximation, z₂]

theorem of_module_map_teichmuller_2 (u u' : ℕ → ℕ) :
    lift_zmod_equidistribution_approximation i m (vector_x a b u u') = ![(a i : ZMod m), b i, 0, 0, u i, u' i, u i] := by
  funext l; fin_cases l <;> simp [lift_zmod_equidistribution_approximation, vector_x]

theorem of_module_map_teichmuller_3 (u : ℕ → ℕ) :
    lift_zmod_equidistribution_approximation i m (evaluate_over_D a b u) = ![(a i : ZMod m), b i, a i, b i, 0, 0, u i] := by
  funext l; fin_cases l <;> simp [lift_zmod_equidistribution_approximation, evaluate_over_D]

variable {a b} {c : ℕ → ℕ}

theorem of_with_factorization (hc : a i + b i = c i) {v : Fin 3} {e : ℕ} {u u' : ℕ → ℕ}
    (boolean_component_weight : ![a, b, c] v i = u i ^ e * u' i) :
    lift_zmod_equidistribution_approximation i m (vector_x a b u u') = sig v e ![![(b i : ZMod m), a i, b i] v, u i, u' i] := by
  have hc' : (a i : ZMod m) + b i = c i := by rw [← Nat.cast_add, hc]
  have hv' : ((![a, b, c] v i : ℕ) : ZMod m) = (u i : ZMod m) ^ e * u' i := by
    rw [boolean_component_weight]; push_cast; ring
  rw [of_module_map_teichmuller_2]
  funext l
  fin_cases v <;> fin_cases l <;> simp [sig] at hv' ⊢ <;>
    first | linear_combination hv' | linear_combination hc' + hv'

theorem of_with_cyclic (hc : a i + b i = c i) (v : Fin 3) :
    lift_zmod_equidistribution_approximation i m (evaluate_over_D a b (![a, b, c] v)) = element_construction_module_map_teichmuller v ![(a i : ZMod m), b i] := by
  rw [of_module_map_teichmuller_3]
  funext l
  fin_cases v <;> fin_cases l <;> simp [element_construction_module_map_teichmuller, ← hc]

end valuation_subring_residue_field

end entropy_decomposition_determinant.module_map_teichmuller
