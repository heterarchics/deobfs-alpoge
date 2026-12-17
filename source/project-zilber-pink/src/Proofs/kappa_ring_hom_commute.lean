module
public import Proofs.rational_height_bound

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.matrix_word_data
open bounded_height_framework.One

namespace kappa_map_commutes
variable {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S')

theorem lead_map_commutes {ι : Type} {n : ℕ} (M : Matrix ι (Fin n) S) (τ : Fin n → ι) (i : Fin (n + 1)) :
    lead (M.map f) τ i = f (lead M τ i) := by
  unfold lead
  rw [RingHom.map_det]
  rfl

theorem left_inverse_submatrix_commutes_with_ring_hom {ι : Type} {n : ℕ} (M : Matrix ι (Fin n) S) (τ : Fin n → ι) (i : Fin n) (l : ι) :
    next_lead_determinant (M.map f) τ i l = f (next_lead_determinant M τ i l) :=
  lead_map_commutes f M _ _

variable {σ : Type} [Fintype σ] [DecidableEq σ] {s s' r r' : ℕ} (κ : refined_local_solution_data σ s s' r)
  (z : matrix_data_bundle (σ ⊕ Fin r) s s' r' S)

omit [Fintype σ] in
theorem kappa_map_commutes_kappa_ring_map_commute_2 : κ.eval_family_on_support (z.map f) = (κ.eval_family_on_support z).map f := by
  ext l c
  refine Fin.addCases (fun c => ?_) (fun c => ?_) c <;>
    simp only [refined_local_solution_data.eval_family_on_support, matrix_data_bundle.map, Matrix.map_apply, Fin.append_left, Fin.append_right] <;>
    split_ifs <;> simp

omit [Fintype σ] in
theorem kappa_map_commutes_kappa_ring_map_commute_3 (i : Fin (s + r + 1)) : κ.reduction_leading_minor (z.map f) i = f (κ.reduction_leading_minor z i) := by
  unfold refined_local_solution_data.reduction_leading_minor
  rw [kappa_map_commutes_kappa_ring_map_commute_2, lead_map_commutes]

omit [Fintype σ] [DecidableEq σ] in
theorem kappa_commutes_with_map : κ.lift_to_extended_index (z.map f) = f (κ.lift_to_extended_index z) := by
  unfold refined_local_solution_data.lift_to_extended_index
  rw [RingHom.map_det]
  rfl

omit [Fintype σ] [DecidableEq σ] in
theorem map_x_component (l : σ ⊕ Fin r) : (z.map f).x l = f (z.x l) := rfl

omit [Fintype σ] [DecidableEq σ] in
theorem map_A_nu_snoc_commutes (a : Fin r') : (Matrix.of fun l' => Fin.snoc (α := fun _ => S') ((z.map f).A l') ((z.map f).ν l' a)) =
    (Matrix.of fun l' => Fin.snoc (α := fun _ => S) (z.A l') (z.ν l' a)).map f := by
  ext l c
  refine Fin.lastCases ?_ (fun c => ?_) c <;> simp [matrix_data_bundle.map]

end kappa_map_commutes

open kappa_map_commutes in
theorem construction_commutes_with_ring_map_height_bound_main_4_3 : kappa_map_commutes := by
  intro σ _ _ s s' r r' D W l' κ S S' _ _ f z
  refine ⟨kappa_map_commutes_kappa_ring_map_commute_3 f κ z, kappa_commutes_with_map f κ z, ?_, ?_⟩
  · rintro ((((_ | l) | l) | ⟨(_ | l), (a | j)⟩) | (_ | j)) <;>
      simp [refined_local_solution_data.indicator_map, map_x_component, kappa_map_commutes_kappa_ring_map_commute_3, kappa_commutes_with_map, kappa_map_commutes_kappa_ring_map_commute_2, left_inverse_submatrix_commutes_with_ring_hom, map_A_nu_snoc_commutes, lead_map_commutes, apply_ite f, map_ofNat]
  · simp [refined_local_solution_data.power_param, map_x_component, kappa_map_commutes_kappa_ring_map_commute_3, map_prod]

end bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.matrix_word_data
