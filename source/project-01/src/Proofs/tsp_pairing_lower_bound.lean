import Proofs.triangle_sum_partition

set_option autoImplicit false

namespace height_comparison_framework.extended_scheme_height_properties
open Finset

variable {r m : ℕ}

theorem pair_sum_inequality {f g : Fin r → ℝ} {k l : Fin r} (exists_compatible_beta : k ≠ l) (h : ∀ x, x ≠ k → x ≠ l → f x = g x)
    (hle : ∑ x, f x ≤ ∑ x, g x) : f k + f l ≤ g k + g l := by
  have := Fintype.sum_eq_add (f := fun x => g x - f x) k l exists_compatible_beta fun x hx => by rw [h x hx.1 hx.2, sub_self]
  rw [sum_sub_distrib] at this
  linarith

theorem up_succ_decomposition_operator_norm_indicator_properties {τ₀ : Fin r ⊕ Fin r ≃ Fin (m + 3)} {D : Fin (m + 3) → Fin (m + 3) → ℝ}
    (exists_orthogonal_nilpotent_element : ∀ τ : Fin r ⊕ Fin r ≃ Fin (m + 3), cross_sum τ₀ D ≤ cross_sum τ D) {k l : Fin r} (exists_compatible_beta : k ≠ l) :
    D (τ₀ (.inl k)) (τ₀ (.inr k)) + D (τ₀ (.inl l)) (τ₀ (.inr l)) ≤
        D (τ₀ (.inl k)) (τ₀ (.inr l)) + D (τ₀ (.inl l)) (τ₀ (.inr k)) ∧
      D (τ₀ (.inl k)) (τ₀ (.inr k)) + D (τ₀ (.inl l)) (τ₀ (.inr l)) ≤
        D (τ₀ (.inl k)) (τ₀ (.inl l)) + D (τ₀ (.inr k)) (τ₀ (.inr l)) := by
  constructor
  · have := pair_sum_inequality exists_compatible_beta (fun x hk hl => by simp [Equiv.swap_apply_of_ne_of_ne, hk, hl])
      (exists_orthogonal_nilpotent_element ((Equiv.swap (.inr k) (.inr l)).trans τ₀))
    simpa [Equiv.swap_apply_of_ne_of_ne] using this
  · have := pair_sum_inequality exists_compatible_beta (fun x hk hl => by simp [Equiv.swap_apply_of_ne_of_ne, hk, hl])
      (exists_orthogonal_nilpotent_element ((Equiv.swap (.inr k) (.inl l)).trans τ₀))
    simpa [Equiv.swap_apply_of_ne_of_ne, exists_compatible_beta, exists_compatible_beta.symm] using this

theorem lower_bound_on_tsp_cost (hr : 5 ≤ r) (τ₀ τ : Fin r ⊕ Fin r ≃ Fin (m + 3)) (p : Fin (m + 2) → Fin (m + 3))
    (hi lo : Fin (m + 3) × Fin (m + 3)) (D : Fin (m + 3) → Fin (m + 3) → ℝ) {κ Λ : ℝ} (hκ : 0 ≤ κ)
    (symm : ∀ i j, D i j = D j i) (diag : ∀ i j k, D i i ≤ D j k) (top : ∀ i j, D i j ≤ Λ)
    (tail_span : ∀ j, j ≠ 0 → D 0 j = Λ) (lattice_hom_data : ∀ i j k, D i k ≤ max (D i j) (D j k) + κ)
    (exists_orthogonal_nilpotent_element : ∀ τ : Fin r ⊕ Fin r ≃ Fin (m + 3), cross_sum τ₀ D ≤ cross_sum τ D)
    (of_target : ∀ (k : Fin (m + 2)) j, j < k.succ → D k.succ (p k) ≤ D k.succ j)
    (hlo : lo.1 ≠ lo.2) (hhi : hi.1 ≠ 0 ∧ hi.2 ≠ 0) :
    -(32 * r ^ 4 * κ) ≤ eval_2 τ₀ τ p hi lo D := by
  classical
  have hcard : (Fintype.card (Fin (m + 3) × Fin (m + 3)) : ℝ) * (2 * κ * (4 * r ^ 2)) = 32 * r ^ 4 * κ := by
    rw [Fintype.card_prod, Fintype.card_fin, ← bipartition_cardinality τ]
    push_cast
    ring
  rw [← hcard]
  refine approximating_set _ D (by linarith) (by positivity) (eval_poly_one τ₀ τ p hi lo) top
    (fun t => seven_arg_bound_le_E2 (by omega) τ₀ τ p hi lo _ (fun _ _ => step_function_nonneg_height_bound_auxiliary _ _) fun _ _ => step_function_le_one _ _) ?_
  rintro t ht ⟨a, b, hab⟩ distance_p1X_2L
  have trans : ∀ {i j k}, D i j ≤ t → D j k ≤ t → D i k ≤ t := fun {i j k} h1 h2 =>
    (distance_p1X_2L i k).resolve_right fun h => by linarith [lattice_hom_data i j k, max_le h1 h2]
  let s : Setoid (Fin (m + 3)) := ⟨fun i j => D i j ≤ t, fun i => (diag i a b).trans hab, fun h => by rwa [symm], trans⟩
  let S : Quotient s → Finset (Fin (m + 3)) := fun β => univ.filter fun i => Quotient.mk s i = β
  have hS : ∀ β i, i ∈ S β ↔ Quotient.mk s i = β := fun β i => by simp [S]
  have opaque_X_property_from_group_data : ∀ {β i j}, i ∈ S β → j ∈ S β → D i j ≤ t := fun {β i j} hi hj =>
    Quotient.exact (s := s) (((hS β i).1 hi).trans ((hS β j).1 hj).symm)
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : ∀ {β i j}, i ∈ S β → D i j ≤ t → j ∈ S β := fun {β i j} hi h =>
    (hS β j).2 ((Quotient.sound (s := s) h).symm.trans ((hS β i).1 hi))
  have hsum : (fun i j => is_unit_of_is_unit_submodule t (D i j)) =
      ∑ β, fun i j => (if i ∈ S β then (1 : ℝ) else 0) * (if j ∈ S β then 1 else 0) := by
    funext i j
    simp only [Finset.sum_apply, hS, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, if_true, is_unit_of_is_unit_submodule]
    exact if_congr ⟨fun h => (Quotient.sound (s := s) h).symm, fun h => Quotient.exact (s := s) h.symm⟩ rfl rfl
  rw [hsum, map_sum]
  refine sum_nonpos fun β _ => linear_functional_nonpositive_on_indicator hr τ₀ τ p hi lo (S β) (fun k l hk hl => ?_)
    (fun k hk j hj hlt => nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat hk ((of_target k j hlt).trans (opaque_X_property_from_group_data hk hj))) (fun h0 j hj => ?_) hlo hhi
  · by_contra exists_compatible_beta
    have key : ∀ u u' v v', u ∈ S β → u' ∉ S β → v ∈ S β → v' ∉ S β → D u v + D u' v' < D u u' + D v v' := by
      intro u u' v v' hu hu' ratio_le_sum_cross hv'
      have h1 := (distance_p1X_2L u u').resolve_left fun h => hu' (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat hu h)
      have h2 := (distance_p1X_2L v v').resolve_left fun h => hv' (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat ratio_le_sum_cross h)
      have h3 := opaque_X_property_from_group_data hu ratio_le_sum_cross
      have h4 := lattice_hom_data u' u v'
      have h5 := lattice_hom_data u v v'
      rw [symm u' u] at h4
      rw [max_eq_right (by linarith)] at h5
      rcases le_total (D u u') (D u v') with h | h
      · rw [max_eq_right h] at h4; linarith
      · rw [max_eq_left h] at h4; linarith
    obtain ⟨e1, e2⟩ := up_succ_decomposition_operator_norm_indicator_properties exists_orthogonal_nilpotent_element exists_compatible_beta
    by_cases h1 : τ₀ (.inl k) ∈ S β <;> by_cases h2 : τ₀ (.inl l) ∈ S β
    · linarith [key _ (τ₀ (.inr k)) _ (τ₀ (.inr l)) h1 (by tauto) h2 (by tauto)]
    · linarith [key _ (τ₀ (.inr k)) (τ₀ (.inr l)) _ h1 (by tauto) (by tauto) h2, symm (τ₀ (.inr k)) (τ₀ (.inl l)),
        symm (τ₀ (.inr l)) (τ₀ (.inl l))]
    · linarith [key (τ₀ (.inr k)) _ _ (τ₀ (.inr l)) (by tauto) h1 h2 (by tauto), symm (τ₀ (.inr k)) (τ₀ (.inl l)),
        symm (τ₀ (.inr k)) (τ₀ (.inl k))]
    · linarith [key (τ₀ (.inr k)) _ (τ₀ (.inr l)) _ (by tauto) h1 (by tauto) h2, symm (τ₀ (.inr k)) (τ₀ (.inl k)),
        symm (τ₀ (.inr l)) (τ₀ (.inl l))]
  · by_contra hj0
    linarith [opaque_X_property_from_group_data h0 hj, tail_span j hj0]

end height_comparison_framework.extended_scheme_height_properties
