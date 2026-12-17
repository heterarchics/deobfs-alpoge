import Proofs.height_bound_constructions

section

noncomputable section
namespace multivariate_polynomial_homogeneous.witt_vector_height_assembly.matrix_word_data
open witt_vector_height_assembly.hensel_lift_transcendence

namespace kappa_map_commutes
variable {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S')

theorem lead_map_commutes {ι : Type} {n : ℕ} (M : Matrix ι (Fin n) S) (τ : Fin n → ι) (i : Fin (n + 1)) :
    lead (M.map f) τ i = f (lead M τ i) := by
  unfold lead
  rw [RingHom.map_det]
  rfl

theorem left_inverse_submatrix_commutes_with_ring_hom {ι : Type} {n : ℕ} (M : Matrix ι (Fin n) S) (τ : Fin n → ι) (i : Fin n) (l : ι) :
    matrix_det_of_places (M.map f) τ i l = f (matrix_det_of_places M τ i l) :=
  lead_map_commutes f M _ _

variable {σ : Type} [Fintype σ] [DecidableEq σ] {s s' r r' : ℕ} (κ : reduction_problem_data σ s s' r)
  (z : matrix_data_bundle (σ ⊕ Fin r) s s' r' S)

omit [Fintype σ] in
theorem kappa_map_commutes_kappa_ring_map_commute_2 : κ.eval_finsupp_at_omega (z.map f) = (κ.eval_finsupp_at_omega z).map f := by
  ext l c
  refine Fin.addCases (fun c => ?_) (fun c => ?_) c <;>
    simp only [reduction_problem_data.eval_finsupp_at_omega, matrix_data_bundle.map, Matrix.map_apply, Fin.append_left, Fin.append_right] <;>
    split_ifs <;> simp

omit [Fintype σ] in
theorem kappa_map_commutes_kappa_ring_map_commute_3 (i : Fin (s + r + 1)) : κ.reduction_leading_minor (z.map f) i = f (κ.reduction_leading_minor z i) := by
  unfold reduction_problem_data.reduction_leading_minor
  rw [kappa_map_commutes_kappa_ring_map_commute_2, lead_map_commutes]

omit [Fintype σ] [DecidableEq σ] in
theorem kappa_commutes_with_map : κ.sieve_main_bound (z.map f) = f (κ.sieve_main_bound z) := by
  unfold reduction_problem_data.sieve_main_bound
  rw [RingHom.map_det]
  rfl

omit [Fintype σ] [DecidableEq σ] in
theorem map_x_component (l : σ ⊕ Fin r) : (z.map f).x l = f (z.x l) := rfl

omit [Fintype σ] [DecidableEq σ] in
theorem matrix_map_commutes_with_snoc_kappa_map_commutes (a : Fin r') : (Matrix.of fun l' =>
    Fin.snoc (α := fun _ => S') ((z.map f).A l') ((z.map f).ν l' a)) =
        (Matrix.of fun l' => Fin.snoc (α := fun _ => S) (z.A l') (z.ν l' a)).map f := by
  ext l c
  refine Fin.lastCases ?_ (fun c => ?_) c <;> simp [matrix_data_bundle.map]

end kappa_map_commutes

open kappa_map_commutes in
theorem restated_matrix_snoc_result : kappa_map_commutes := by
  intro σ _ _ s s' r r' D W l' κ S S' _ _ f z
  refine ⟨kappa_map_commutes_kappa_ring_map_commute_3 f κ z, kappa_commutes_with_map f κ z, ?_, ?_⟩
  · rintro ((((_ | l) | l) | ⟨(_ | l), (a | j)⟩) | (_ | j)) <;>
      simp [reduction_problem_data.indicator_map, map_x_component, kappa_map_commutes_kappa_ring_map_commute_3, kappa_commutes_with_map, kappa_map_commutes_kappa_ring_map_commute_2, left_inverse_submatrix_commutes_with_ring_hom, matrix_map_commutes_with_snoc_kappa_map_commutes, lead_map_commutes,
          apply_ite f, map_ofNat]
  · simp [reduction_problem_data.power_param, map_x_component, kappa_map_commutes_kappa_ring_map_commute_3, map_prod]

end multivariate_polynomial_homogeneous.witt_vector_height_assembly.matrix_word_data
