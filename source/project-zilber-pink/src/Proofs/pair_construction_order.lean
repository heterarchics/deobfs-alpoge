module

public import Proofs.pointwise_limit_ordering_2

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open scoped NNReal
noncomputable section
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.module_map_teichmuller.product_mmf_pairing
open _root_.entropy_decomposition_determinant
open normed_smul_metric_space probabilistic_independence_bounds
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {Γ : Type} [Fintype Γ] {n : ℕ}

omit [Fintype Γ] in
theorem construction_preserves_property_product_mmf_pairing {Z : saturation_set → Γ} {C : Finset (OnePoint (ZMod p))} {y : OnePoint (ZMod p) → W.M.F}
    (hy : ∀ v ∈ C, stabilizer_of_coloring Z (y v)) (s) : stabilizer_of_coloring Z (fibonacci_map_zmod_p p C y s) :=
  (fiber_nonempty_probabilistic_independence_bounds Z).fib C y s hy

def lift_additivity_formula (x y : divisibility_structure W n) (s : OnePoint (ZMod p)) (E : saturation_set → ZMod (p ^ n) × ZMod (p ^ n)) : W.M.F :=
  scaled_ker_projection x y (fun ω => (E ω).1) (fun ω => (E ω).2) s

theorem exists_additive_equiv_composition (n : ℕ) (s : OnePoint (ZMod p)) :
    ∃ e : ZMod (p ^ n) × ZMod (p ^ n) ≃+ ZMod (p ^ n) × ZMod (p ^ n),
      ∀ x y : divisibility_structure W n, lift_additivity_formula x y s = fun E => iterate_R_ge_two x y (e ∘ E) := by
  cases s with
  | infty => exact ⟨AddEquiv.prodComm, fun _ _ => rfl⟩
  | coe t =>
    let c : ZMod (p ^ n) := t.val
    refine ⟨⟨⟨fun a => (a.1 + c * a.2, a.2), fun a => (a.1 - c * a.2, a.2), fun a => by simp,
      fun a => by simp⟩, fun a b => by ext <;> simp only [Prod.fst_add, Prod.snd_add]; ring⟩,
      fun _ _ => rfl⟩

variable {x y x' y' : divisibility_structure W n}
theorem eqv_preserved_under_construction (hx : Eqv x) (hy : Eqv y) (s) : Eqv (lift_additivity_formula x y s) := fun g E hE => by
  obtain ⟨e, he⟩ := exists_additive_equiv_composition (W := W) n s
  rw [he]
  exact eqv_of_eqv_pair hx hy g _ (hE.comp (equiv_is_measurable e.toEquiv))

variable [W.IsDense]
theorem preserved_under_construction_product_mmf_pairing_3 (hx : eqv_and_measurable_structure x) (hy : eqv_and_measurable_structure y) (s) {E} (hE : proper_analytic_action_data E) : is_nonpositive_on_special_set (lift_additivity_formula x y s E) := by
  obtain ⟨e, he⟩ := exists_additive_equiv_composition (W := W) n s
  rw [he]
  exact (eqv_pair_of_eqv hx hy).valid_implies_well_formed _ (hE.comp (equiv_is_measurable e.toEquiv))

theorem le_monotone_under_construction (hx : eqv_and_measurable_structure x) (hy : eqv_and_measurable_structure y) (hx' : Eqv x') (hy' : Eqv y') (h₁ : Le x x')
    (h₂ : Le y y') (s) : Le (lift_additivity_formula x y s) (lift_additivity_formula x' y' s) := by
  obtain ⟨e, he⟩ := exists_additive_equiv_composition (W := W) n s
  rw [he, he]
  exact le_map_equiv_forward e (pairwise_le_monotone hx hy hx' hy' h₁ h₂)

theorem distance_inequality_implies_order (hx : eqv_and_measurable_structure x) (hy : eqv_and_measurable_structure y) (hx' : Eqv x') (hy' : eqv_and_measurable_structure y') {s}
    (h : Le (lift_additivity_formula x y s) (lift_additivity_formula x' y' s)) : Le x x' := by
  obtain ⟨e, he⟩ := exists_additive_equiv_composition (W := W) n s
  rw [he, he] at h
  exact le_of_pairwise_le_left hx hy hx' hy' (le_map_equiv_backward e h)

theorem comparison_via_construction [AddCommGroup Γ] {θ : ℝ≥0} {C : Finset (OnePoint (ZMod p))} {s}
    {X Y : OnePoint (ZMod p) → (saturation_set → Γ) → W.M.F} (hX : ∀ v, Eqv (X v)) (hY : ∀ v, Eqv (Y v))
    (add : ∀ E E', proper_analytic_action_data (pair_height_add E E') →
      fibonacci_map_zmod_p p C (fun v => X v E ⊞₂ Y v E') s = fibonacci_map_zmod_p p C (fun v => X v E) s ⊞₂ fibonacci_map_zmod_p p C (fun v => Y v E') s)
    {Φ Ψ : (saturation_set → Γ) → W.M.F} (base_x_squared : ∀ E, proper_analytic_action_data E → is_nonpositive_on_special_set (Φ E)) (h_psi_nonpositive : ∀ E, proper_analytic_action_data E → is_nonpositive_on_special_set (Ψ E))
    (variable_in_iterated_poly_has_degree_one : ∀ E, proper_analytic_action_data E → is_nonpositive_on_special_set (fibonacci_map_zmod_p p C (fun v => X v E) s) ∧ predicate_monotone_in_radius_v2 W θ (fibonacci_map_zmod_p p C (fun v => X v E) s) = Φ E)
    (discriminant_coeff : ∀ E, proper_analytic_action_data E → predicate_monotone_in_radius_v2 W θ (fibonacci_map_zmod_p p C (fun v => Y v E) s) = Ψ E) (le : ∀ v, Le (X v) (Y v)) :
    Le Φ Ψ := by
  have key : ∀ A B, proper_analytic_action_data (pair_height_add A B) →
      predicate_monotone_in_radius_v2 W θ (fibonacci_map_zmod_p p C (fun v => X v A ⊞₂ Y v B) s) = Φ A ⊞₂ Ψ B := by
    intro A B h
    obtain ⟨n₁, c₁⟩ := variable_in_iterated_poly_has_degree_one A h.prod_fst_x
    have sq := flow_near_additivity_bound h.prod_fst_x h.indep_2 (construction_preserves_property_product_mmf_pairing (C := C) (fun v _ => (hX v).span_implies h.prod_fst_x) s)
      (construction_preserves_property_product_mmf_pairing (C := C) (fun v _ => (hY v).span_implies h.snd) s) θ n₁ (c₁ ▸ base_x_squared A h.prod_fst_x)
    rw [discriminant_coeff B h.snd, (zero_iff_projection_zero _).1 (h_psi_nonpositive B h.snd), norm_zero_normed_cone_structure_3, mul_zero] at sq
    rw [add A B h, ← c₁]
    exact dist_le_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm sq (sq_nonneg _))).le
  intro E E' hE
  rw [← key E E' hE, ← key (fun ω => E ω + E' ω) E' (hE.add_shift id)]
  exact congrArg (fun z => predicate_monotone_in_radius_v2 W θ (fibonacci_map_zmod_p p C z s)) (funext fun v => le v E E' hE)

end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.module_map_teichmuller.product_mmf_pairing
