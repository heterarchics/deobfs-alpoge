import Proofs.bounded_degree_transcendence
import Proofs.valuation_ring_hom_transfer

set_option autoImplicit false
namespace transcendence_main_conjectures.valuation_ring_hom_transfer
open MvPolynomial IntermediateField
theorem field_hom_surjective_on_algebraic {ι K L : Type} [Fintype ι] [Field K] [Field L] (φ : K →+* L) {n : ℕ} {y : ι → K} {t : L} : derivation_frame_existence.primcodable_structure.scaled_val_at_bound n (φ ∘ y) t → ∃ u, φ u = t := fun ⟨s, o, ⟨P, _, p⟩, Q, _, q⟩ =>
  ⟨aeval y Q / aeval y P, by rw [map_div₀, show φ (aeval y Q) = _ from (comp_aeval_apply y φ.toIntAlgHom Q).trans q, show φ (aeval y P) = _ from (comp_aeval_apply y φ.toIntAlgHom P).trans p,
    mul_div_cancel_left₀ _ o]⟩
theorem transcendence_basis_extremal_valuation_transfer_valuation_ring_hom_transfer (coeffs_union_of_finset : transcendence_main_conjectures.range_and_degree_bound_property_transcendence_main_conjectures) (transcendence_basis_transfer_under_embedding : transcendence_main_conjectures.transcendence_basis_transfer_transcendence_main_conjectures) : transcendence_main_conjectures.bounded_to_complex_coincidence := fun ⟨c, cc, h⟩ => ⟨c, cc, fun σ k _ _ _ L _ _ m C N s r ξ W κ η f ⟨φ⟩ l fourier_transform_sum_a_identity => by
  let ψ : k →+* ℂ := φ.comp (algebraMap k L)
  let χ : ∀ i, W i →+* ℂ := fun i => φ.comp (algebraMap _ L)
  have h_homogeneous_psi : ∀ i, ψ = (χ i).comp (algebraMap k _) := fun i => RingHom.ext fun _ => rfl
  let u := Fin.ofNat (c σ + 1)
  let e : ℕ → k := fun n => if h : n.unpair.2 < C then κ (u n.unpair.1) ⟨_, h⟩ else 0
  have aeval_tower_composition_algebra_tower_analytic_eval : ∀ i, mod_index C (ψ ∘ e) i = ψ ∘ κ (u i) := fun i => funext fun l => by simp [mod_index, e]
  obtain ⟨n, ln, i, li, o⟩ := h σ m C N s r (ψ ∘ e) (φ ∘ ξ) (fun i => χ _ ∘ η (u i)) (fun i => χ _ ∘ f (u i)) l
  obtain ⟨c1, cf⟩ := coeffs_union_of_finset k L φ _ (pre e n)
  obtain o | ⟨A, a, b, o⟩ | ⟨v, o⟩ | ⟨j, det_valuation, ne, ⟨a, a1, a2⟩, o⟩ := o
  · rw [aeval_tower_composition_algebra_tower_analytic_eval] at o
    exact (o (preserved_under_map_commutation_under_algebra_map φ (fourier_transform_sum_a_identity (u i)).2.2.2.1)).elim
  · obtain ⟨Q, -, rfl⟩ := (cf _).1 n A b
    refine (a ?_).elim
    rw [(fourier_transform_sum_a_identity (u i)).2.2.1.eq_zero_of_aeval_eq_zero Q ((eval_constant_coeff (χ _) (h_homogeneous_psi _) _ Q).1 ((congrArg (eval · _) (funext fun l => map_div₀ (χ _) _ _)).trans o)), map_zero]
  · exact ((fourier_transform_sum_a_identity (u i)).2.2.2.2 v (transcendence_basis_transfer_under_embedding k _ (χ _) _ (pre e n) s r _ n m _ (fourier_transform_sum_a_identity _).1 (fourier_transform_sum_a_identity _).2.1 o)).elim
  choose a' a_prime_decomposition using fun l => c1 n _ (a1 l)
  obtain rfl : ψ ∘ a' = a := funext a_prime_decomposition
  have le : ∀ i j, (∀ o, derivation_frame_existence.primcodable_structure.scaled_val_at_bound n (Sum.elim (ψ ∘ a') (χ i ∘ η i)) (χ j (η j o))) → W j ≤ W i := fun i j q x m =>
    ((fourier_transform_sum_a_identity j).1.ge.trans (adjoin_le_iff.2 (Set.range_subset_iff.2 fun o => (field_hom_surjective_on_algebraic (χ i) (y := Sum.elim (algebraMap k _ ∘ a') (η i)) (by rw [Sum.comp_elim]; exact q o)).elim fun w e =>
      Set.mem_of_eq_of_mem (s := (W i : Set L)) (φ.injective e).symm w.2)) : ⊤ ≤ (W i).comap (W j).val) (mem_top (x := ⟨x, m⟩))
  refine ⟨u i, u j, fun z => ne ?_, le_antisymm (le _ _ fun o => (a2 o).2) (le _ _ fun o => (a2 o).1), o.imp (fun z o => φ.injective (congrFun z o)) fun ⟨P, b, p, q⟩ z => ?_⟩
  · have := congrArg Fin.val z
    rwa [Fin.val_ofNat, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), eq_comm] at this
  · obtain ⟨Q, -, rfl⟩ := (cf _).1 n P b
    exact q ((eval_constant_coeff (χ _) (h_homogeneous_psi _) _ Q).2 (z.le ((eval_constant_coeff (χ _) (h_homogeneous_psi _) _ Q).1 p)))⟩
end transcendence_main_conjectures.valuation_ring_hom_transfer
