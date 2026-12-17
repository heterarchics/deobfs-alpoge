import Mathlib
import Proofs.bounded_homogeneous_matrix_bounds
import Proofs.symplectic_mobius_action
import Proofs.lie_cone_orbit_closure
import Proofs.group_action_orbit_finiteness_3
import Proofs.homogeneous_norm_relation
import Proofs.matrix_det_differentiability

set_option autoImplicit false
noncomputable section
namespace automorphic_forms.is_regular_zero
open Matrix Complex matrix_quadratic_form_bounds
variable {g : ℕ}

theorem action_composition_group_action_height_bounds_2 (a b : multiplicative_submultiplicative g) {τ : triplet_structure g} (hτ : τ ∈ symm_implies g) : multiplicative_action_instance (a * b).1 τ = multiplicative_action_instance a.1 (multiplicative_action_instance b.1 τ) := by
  obtain ⟨h1, h2, -, h4⟩ := helper_lemma g
  rw [h1, h1, h1, Submonoid.coe_mul, show omega_is_good (a.1 * b.1) = omega_is_good a.1 * omega_is_good b.1 from
    Matrix.map_mul (f := Int.castRingHom ℚ)]
  exact ((h4 _ (h2 b).1).2 τ hτ).2.2 _ (h2 a).1
theorem group_action_preserves_subset (a : multiplicative_submultiplicative g) {τ : triplet_structure g} (hτ : τ ∈ symm_implies g) : multiplicative_action_instance a.1 τ ∈ symm_implies g := by
  obtain ⟨h1, h2, -, h4⟩ := helper_lemma g
  rw [h1]
  exact ((h4 _ (h2 a).1).2 τ hτ).1
theorem gl_rep_one {τ : triplet_structure g} : multiplicative_action_instance (1 : multiplicative_submultiplicative g).1 τ = τ := by
  obtain ⟨h1, -, h3, -⟩ := helper_lemma g
  rw [h1, OneMemClass.coe_one, show omega_is_good (1 : matrix_over g ℤ) = 1 by simp [omega_is_good]]
  exact (h3 τ).1
theorem action_inverse_cancels_orbit_closure_filter (a : multiplicative_submultiplicative g) {τ : triplet_structure g} (hτ : τ ∈ symm_implies g) : multiplicative_action_instance a⁻¹.1 (multiplicative_action_instance a.1 τ) = τ := by
  rw [← action_composition_group_action_height_bounds_2 _ _ hτ, inv_mul_cancel, gl_rep_one]
theorem group_action_left_inv (a : multiplicative_submultiplicative g) {τ : triplet_structure g} (hτ : τ ∈ symm_implies g) : multiplicative_action_instance a.1 (multiplicative_action_instance a⁻¹.1 τ) = τ := by
  rw [← action_composition_group_action_height_bounds_2 _ _ hτ, mul_inv_cancel, gl_rep_one]
theorem action_continuous_on_matrix_quadratic_form_bounds (a : multiplicative_submultiplicative g) : ContinuousOn (multiplicative_action_instance a.1) (symm_implies g) := by
  obtain ⟨h1, h2, -, h4⟩ := helper_lemma g
  rw [show multiplicative_action_instance a.1 = mobius_transform_matrix_quadratic_form_bounds (omega_is_good a.1) from funext (h1 a.1)]
  exact (h4 _ (h2 a).1).1

def holomorphic_extension (W : Set (triplet_structure g)) (u : triplet_structure g → ℂ) : Prop :=
  DifferentiableOn ℂ (fun τ : Fin g → Fin g → ℂ => u (Matrix.of τ)) {τ | Matrix.of τ ∈ W}
def valuation_comap_le (W : Set (triplet_structure g)) : Subgroup (multiplicative_submultiplicative g) where
  carrier := {γ | ∀ τ ∈ symm_implies g, multiplicative_action_instance γ.1 τ ∈ W ↔ τ ∈ W}
  mul_mem' := fun {a b} ha hb τ hτ => by rw [action_composition_group_action_height_bounds_2 _ _ hτ, ha _ (group_action_preserves_subset b hτ), hb τ hτ]
  one_mem' := fun τ _ => by rw [gl_rep_one]
  inv_mem' := fun {a} ha τ hτ => by rw [← ha _ (group_action_preserves_subset a⁻¹ hτ), group_action_left_inv _ hτ]
structure admissible_subgroup_condition (M : ℕ) (W : Set (triplet_structure g)) (Δ : Subgroup (multiplicative_submultiplicative g)) : Prop where
  le : Δ ≤ lift_matrix_invariance g M
  iterate_f_bound : Δ ≤ valuation_comap_le W
  fin : (Δ.subgroupOf (valuation_comap_le W)).FiniteIndex
structure growth_condition_period_domain_smoothness_and_growth (W : Set (triplet_structure g)) (Δ : Subgroup (multiplicative_submultiplicative g)) (M b : ℕ) (u : triplet_structure g → ℂ) : Prop where
  jet_implies : holomorphic_extension W u
  inv : ∀ τ ∈ W, ∀ τ' ∈ W, ∀ s : ℂ, (∃ δ ∈ Δ, τ' = multiplicative_action_instance δ.1 τ) ∧ rational_theta_series M τ' = s • rational_theta_series M τ → u τ' = s ^ b * u τ
  bdd : ∃ C : ℝ, ∀ τ ∈ W, ‖u τ‖ ≤ C * ‖rational_theta_series M τ‖ ^ b

variable {W : Set (triplet_structure g)} {Δ : Subgroup (multiplicative_submultiplicative g)} {M : ℕ} {u : triplet_structure g → ℂ}
theorem growth_condition_from_weaker_hypothesis {b : ℕ} (hW : W ⊆ symm_implies g) (h : bounded_homogeneous_function_structure M b u) : growth_condition_period_domain_smoothness_and_growth W Δ M b u :=
  ⟨h.jet_implies.mono fun _ hx => hW hx, fun τ hτ τ' hτ' s e => h.inv τ (hW hτ) τ' (hW hτ') s e.2,
    h.bdd.imp fun _ hC τ hτ => hC τ (hW hτ)⟩
theorem intersection_is_admissible {𝒯 : Finset (Finset (separating_model_data g M))} (hL : filtration_pair g M 𝒯) (W : Set (triplet_structure g)) : admissible_subgroup_condition M W (lift_matrix_invariance g M ⊓ valuation_comap_le W) := by
  have := (index_type_option_holds g M 𝒯 hL).2.2.1
  exact ⟨inf_le_left, inf_le_right, by rw [Subgroup.inf_subgroupOf_right]; infer_instance⟩
theorem differentiable_composition {τ₀ : triplet_structure g} {m : ℕ} {D : Set (Fin m → ℂ)} {Φ : (Fin m → ℂ) → triplet_structure g} (hΦ : refined_local_solution_data W τ₀ m D Φ)
    (hu : holomorphic_extension W u) : DifferentiableOn ℂ (fun w => u (Φ w)) D :=
  DifferentiableOn.comp (g := fun τ : Fin g → Fin g → ℂ => u (Matrix.of τ)) hu hΦ.jet_implies fun w hw => hΦ.g_S_bound.le ⟨w, hw, rfl⟩
theorem differentiable_at_linear_path (γ : multiplicative_submultiplicative g) (σ S : triplet_structure g) (hu : holomorphic_extension W u) {z : ℂ} (hz : ∀ᶠ w in nhds z, σ + w • S ∈ symm_implies g)
    (hz' : ∀ᶠ w in nhds z, multiplicative_action_instance γ.1 (σ + w • S) ∈ W) : DifferentiableAt ℂ (fun w : ℂ => u (multiplicative_action_instance γ.1 (σ + w • S))) z := by
  have hh : DifferentiableAt ℂ (fun w : ℂ => fun i j => multiplicative_action_instance γ.1 (σ + w • S) i j) z :=
    differentiableAt_pi.2 fun i => differentiableAt_pi.2 fun j =>
      matrix_differentiability.composition_with_inverse_differentiable helper_lemma γ σ S (u := fun τ => τ i j)
        (show Differentiable ℂ fun τ : Fin g → Fin g → ℂ => τ i j by fun_prop).differentiableOn hz
  have hmaps : Set.MapsTo (fun w : ℂ => fun i j => multiplicative_action_instance γ.1 (σ + w • S) i j)
      {w | multiplicative_action_instance γ.1 (σ + w • S) ∈ W} {τ | Matrix.of τ ∈ W} := fun w hw => hw
  exact ((hu _ (hmaps hz'.self_of_nhds)).comp z hh.differentiableWithinAt hmaps).differentiableAt hz'

theorem conjugate_sandwich_eq_id {𝔩 : Lie g} {τ₀ : triplet_structure g} (hN : compatible_tau_lie 𝔩 τ₀) (hΔ : admissible_subgroup_condition M (shifted_set 𝔩 τ₀) Δ) {C : Set (triplet_structure g)} (hC : C ⊆ symm_implies g)
    (hc : IsCompact C) : ∃ K ⊆ shifted_set 𝔩 τ₀, IsCompact K ∧ ∀ (γ : multiplicative_submultiplicative g), ∀ τ ∈ shifted_set 𝔩 τ₀, multiplicative_action_instance γ.1 τ ∈ C → τ ∈ jet_universe_contains_special_set Δ K := by
  have h1 := (center_loci_compact_finiteness_and_factorization g 𝔩 τ₀ hN).1 C hC hc
  choose y hy using fun Z : orbit_intersect_set (shifted_set 𝔩 τ₀) C => Z.2.1
  have := h1.to_subtype
  have := hΔ.fin
  have h2 : IsCompact (⋃ p : orbit_intersect_set (shifted_set 𝔩 τ₀) C × (valuation_comap_le (shifted_set 𝔩 τ₀) ⧸ Δ.subgroupOf (valuation_comap_le (shifted_set 𝔩 τ₀))),
      multiplicative_action_instance (y p.1 * p.2.out.1)⁻¹.1 '' C) :=
    isCompact_iUnion fun p => hc.image_of_continuousOn ((action_continuous_on_matrix_quadratic_form_bounds _).mono hC)
  refine ⟨_, Set.inter_subset_left, h2.of_isClosed_subset (isClosed_of_closure_subset fun x hx => ?_)
    Set.inter_subset_right, fun γ τ hτ hγ => ?_⟩
  · have h3 := h2.isClosed.closure_subset (closure_mono Set.inter_subset_right hx)
    obtain ⟨p, x', h4, rfl⟩ := Set.mem_iUnion.1 h3
    exact ⟨(slice_set_lattice_properties_result g _ _ hN).2.2.1 _ (group_action_preserves_subset _ (hC h4)) (closure_mono Set.inter_subset_left hx), h3⟩
  · let Z : orbit_intersect_set (shifted_set 𝔩 τ₀) C := ⟨multiplicative_action_instance γ.1 '' shifted_set 𝔩 τ₀, ⟨γ, rfl⟩, _, ⟨τ, hτ, rfl⟩, hγ⟩
    have e : multiplicative_action_instance γ.1 '' shifted_set 𝔩 τ₀ = multiplicative_action_instance (y Z).1 '' shifted_set 𝔩 τ₀ := hy Z
    have k : (y Z)⁻¹ * γ ∈ valuation_comap_le (shifted_set 𝔩 τ₀) := fun σ hσ => by
      rw [action_composition_group_action_height_bounds_2 _ _ hσ]
      refine ⟨fun h => ?_, fun h => ?_⟩
      · obtain ⟨w, hw, e1⟩ := e.ge ⟨_, h, rfl⟩
        have e2 := congrArg (multiplicative_action_instance γ⁻¹.1) e1
        rw [group_action_left_inv _ (group_action_preserves_subset _ hσ), action_inverse_cancels_orbit_closure_filter _ hw.1, action_inverse_cancels_orbit_closure_filter _ hσ] at e2
        exact e2 ▸ hw
      · obtain ⟨w, hw, e1⟩ := e.le ⟨_, h, rfl⟩
        rwa [← e1, action_inverse_cancels_orbit_closure_filter _ hw.1]
    let q : valuation_comap_le (shifted_set 𝔩 τ₀) ⧸ Δ.subgroupOf (valuation_comap_le (shifted_set 𝔩 τ₀)) := QuotientGroup.mk ⟨_, k⟩
    have d : (y Z * q.out.1)⁻¹ * γ ∈ Δ := by
      rw [_root_.mul_inv_rev, mul_assoc]
      exact Subgroup.mem_subgroupOf.1 ((QuotientGroup.eq (b := ⟨_, k⟩)).1 (QuotientGroup.out_eq' q))
    exact ⟨_, inv_mem d, _, ⟨(hΔ.iterate_f_bound d τ hτ.1).2 hτ, Set.mem_iUnion.2 ⟨(Z, q), _, hγ, (action_composition_group_action_height_bounds_2 _ _ hτ.1).symm⟩⟩,
      (action_inverse_cancels_orbit_closure_filter _ hτ.1).symm⟩

end automorphic_forms.is_regular_zero
