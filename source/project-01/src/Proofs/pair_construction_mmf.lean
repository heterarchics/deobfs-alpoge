module

public import Proofs.domination_pairing_product

@[expose] public section

open scoped NNReal
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.product_mmf_pairing
open normed_smul_metric_space probabilistic_independence_bounds
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {Γ : Type} [Fintype Γ] {n : ℕ}

omit [Fintype Γ] in
theorem preserved_under_construction_product_mmf_pairing_2 {Z : product_finite_type → Γ} {C : Finset (OnePoint (ZMod p))} {y : OnePoint (ZMod p) → W.M.F}
    (hy : ∀ v ∈ C, stabilizer_of_fixed_point Z (y v)) (s) : stabilizer_of_fixed_point Z (map_fiber_function p C y s) := fun g hg => by
  rw [one_point_group_action_compat]
  exact dense_module_embedding.sum_congr_left C (fun v ratio_le_sum_cross => hy v ratio_le_sum_cross g hg) s

def half_module (x y : reduction_structure_residue_map_module_structure W n) (s : OnePoint (ZMod p)) (E : product_finite_type → ZMod (p ^ n) × ZMod (p ^ n)) : W.M.F :=
  approximation_step_frobenius_approximation_convergence x y (fun ω => (E ω).1) (fun ω => (E ω).2) s

theorem exists_B_matching_F (n : ℕ) (s : OnePoint (ZMod p)) :
    ∃ e : ZMod (p ^ n) × ZMod (p ^ n) ≃+ ZMod (p ^ n) × ZMod (p ^ n),
      ∀ x y : reduction_structure_residue_map_module_structure W n, half_module x y s = fun E => computable_binary_composition_computable_function_closure_5 x y (e ∘ E) := by
  cases s with
  | infty => exact ⟨AddEquiv.prodComm, fun _ _ => rfl⟩
  | coe s =>
    refine ⟨{ Equiv.prodCongrLeft fun b => Equiv.addRight ((s.val : ZMod (p ^ n)) * b) with map_add' := ?_ },
      fun _ _ => rfl⟩
    intro a b
    refine Prod.ext ?_ rfl
    change a.1 + b.1 + s.val * (a.2 + b.2) = a.1 + s.val * a.2 + (b.1 + s.val * b.2)
    ring

variable {x y x' y' : reduction_structure_residue_map_module_structure W n}
theorem pair_construction_preserves_eqv (hx : Eqv x) (hy : Eqv y) (s) : Eqv (half_module x y s) := by
  obtain ⟨e, he⟩ := exists_B_matching_F (W := W) n s
  rw [he]
  exact (product_mmf_equivalence_preservation hx hy).comp (equiv_preserves_independence_probabilistic_independence_bounds e.toEquiv)

variable [W.IsDense]
theorem pair_construction_preserves (hx : eqv_and_measurable_structure x) (hy : eqv_and_measurable_structure y) (s) {E} (hE : proper_analytic_action_data E) : is_nonpositive_on_special_set (half_module x y s E) := by
  obtain ⟨e, he⟩ := exists_B_matching_F (W := W) n s
  rw [he]
  exact (product_mmf_satisfies hx hy).phi_satisfies_property _ (hE.comp (equiv_preserves_independence_probabilistic_independence_bounds e.toEquiv))
theorem pair_construction_monotone (hx : eqv_and_measurable_structure x) (hy : eqv_and_measurable_structure y) (hx' : Eqv x') (hy' : Eqv y') (h₁ : Le x x') (h₂ : Le y y') (s) :
    Le (half_module x y s) (half_module x' y' s) := by
  obtain ⟨e, he⟩ := exists_B_matching_F (W := W) n s
  rw [he, he]
  exact le_reindexing_forward e (product_mmf_monotone hx hy hx' hy' h₁ h₂)
theorem distance_inequality_implies_order (hx : eqv_and_measurable_structure x) (hy : eqv_and_measurable_structure y) (hx' : Eqv x') (hy' : eqv_and_measurable_structure y') {s}
    (h : Le (half_module x y s) (half_module x' y' s)) : Le x x' := by
  obtain ⟨e, he⟩ := exists_B_matching_F (W := W) n s
  rw [he, he] at h
  exact rpow_le_iff_le hx hy hx' hy' (le_reindexing_backward e h)

theorem k_bound_le [AddCommGroup Γ] {θ : ℝ≥0} {C : Finset (OnePoint (ZMod p))} {s}
    {X Y : OnePoint (ZMod p) → (product_finite_type → Γ) → W.M.F} (hX : ∀ v, Eqv (X v)) (hY : ∀ v, Eqv (Y v))
    (add : ∀ E E', proper_analytic_action_data (computable_pair_computable_function_closure_5_2 E E') →
      map_fiber_function p C (fun v => X v E ⊞₂ Y v E') s = map_fiber_function p C (fun v => X v E) s ⊞₂ map_fiber_function p C (fun v => Y v E') s)
    {Φ Ψ : (product_finite_type → Γ) → W.M.F} (base_x_squared : ∀ E, proper_analytic_action_data E → is_nonpositive_on_special_set (Φ E)) (h_psi_nonpositive : ∀ E, proper_analytic_action_data E → is_nonpositive_on_special_set (Ψ E))
    (variable_in_iterated_poly_has_degree_one : ∀ E, proper_analytic_action_data E → is_nonpositive_on_special_set (map_fiber_function p C (fun v => X v E) s) ∧ step_indicator_diff_orthogonal_pair_lattice_steps W θ (map_fiber_function p C (fun v => X v E) s) = Φ E)
    (discriminant_coeff : ∀ E, proper_analytic_action_data E → step_indicator_diff_orthogonal_pair_lattice_steps W θ (map_fiber_function p C (fun v => Y v E) s) = Ψ E) (le : ∀ v, Le (X v) (Y v)) : Le Φ Ψ := by
  have split : ∀ E E', proper_analytic_action_data (computable_pair_computable_function_closure_5_2 E E') →
      step_indicator_diff_orthogonal_pair_lattice_steps W θ (map_fiber_function p C (fun v => X v E ⊞₂ Y v E') s) = Φ E ⊞₂ Ψ E' := fun E E' hE => by
    obtain ⟨phi_satisfies_property, h_step_indicator_eq_2⟩ := variable_in_iterated_poly_has_degree_one E hE.computable_fst_computable_function_closure_5
    have of_target := flow_shift_bound_independent_case hE.computable_fst_computable_function_closure_5 hE.indep_pair_indep (preserved_under_construction_product_mmf_pairing_2 (fun v _ => (hX v).holds_operator_norm_indicator_properties hE.computable_fst_computable_function_closure_5) s)
      (preserved_under_construction_product_mmf_pairing_2 (C := C) (fun v _ => (hY v).holds_operator_norm_indicator_properties hE.snd) s) θ phi_satisfies_property (h_step_indicator_eq_2 ▸ base_x_squared E hE.computable_fst_computable_function_closure_5)
    rw [h_step_indicator_eq_2, discriminant_coeff E' hE.snd, (zero_canonical_projection_iff _).1 (h_psi_nonpositive E' hE.snd), norm_zero_normed_cone_structure_2, mul_zero, ← add E E' hE] at of_target
    exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm of_target (sq_nonneg _)))
  intro E E' hE
  rw [← split E E' hE, ← split _ E' (hE.indep_pair_add_translation fun c => c)]
  exact congrArg (fun z => step_indicator_diff_orthogonal_pair_lattice_steps W θ (map_fiber_function p C z s)) (funext fun v => le v E E' hE)

end entropy_decomposition_determinant.module_map_teichmuller.product_mmf_pairing
