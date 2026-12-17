import Proofs.transcendence_bound
set_option autoImplicit false

noncomputable section
namespace transcendence_main_conjectures.computable_transcendence_bounds
open IntermediateField GT Set MvPolynomial
theorem sqrt_2 (le : transcendence_main_conjectures.uniform_bounded_property) {q : ℕ → ∀ (Ω : Type) [Field Ω] {σ N : ℕ}, (Fin σ → MvPolynomial (Fin N) Ω) → MvPolynomial (Fin N) Ω → Prop} (h : transcendence_main_conjectures.exists_nonvanishing_homogeneous q)
    (i : ∀ (B : ℕ) (Ω : Type) [Field Ω] (s σ N : ℕ) (π : Fin s → Fin σ) (T : Fin σ → MvPolynomial (Fin N) Ω) (P : MvPolynomial (Fin N) Ω), q B Ω (T ∘ π) P → q B Ω T P) : transcendence_main_conjectures.field_data.exists_nonvanishing_homogeneous q := by
  obtain ⟨c, cc, lc, hc⟩ := F_b_relation le
  obtain ⟨G, cG, hG⟩ := h
  refine ⟨_, cG.comp cc, fun Ω k R _ _ _ _ _ _ _ σ N T ξ l d ge n gt => ?_⟩
  obtain ⟨π, s⟩ := rep n l (lc σ)
  have e : ∀ x : Fin N → k, (∀ i, aeval x (T i) = 0) ↔ ∀ i, aeval x ((T ∘ π) i) = 0 := fun x => s.forall
  obtain ⟨P, a, ⟨x, b, b'⟩, r⟩ := hG Ω k R (c σ) N (T ∘ π) ξ (l.trans (lc σ)) (fun i => (d _).trans (lc σ)) (fun P => (ge P).trans (forall_congr' fun x => imp_congr_left (e x))) n
    (hc σ N l ξ (adjoin k (range ξ)).val (fun w => w.2) gt)
  exact ⟨P, a, ⟨x, (e x).2 b, b'⟩, i _ Ω _ _ _ π T P r⟩
theorem theta_function_term_theta_series_analytic_framework : transcendence_main_conjectures.theta_series_theta_series_analytic_framework := by
  rintro le ⟨G, cG, hG⟩ cross_product_pair_polynomial_degree_height_tower nu
  refine ⟨?_, sqrt_2 le cross_product_pair_polynomial_degree_height_tower ?_, sqrt_2 le nu ?_⟩
  · obtain ⟨c, cc, lc, hc⟩ := F_b_relation le
    exact ⟨_, cG.comp cc, fun k _ _ _ σ N X l bound_card_product_function_space R _ _ ξ ge gt => hG k (c σ) N X (l.trans (lc σ)) (step_indicator_diff_orthogonal_pair_lattice_steps (lc σ) bound_card_product_function_space) R ξ ge (hc σ N l ξ (adjoin k (range ξ)).val (fun w => w.2) gt)⟩
  · intro B Ω _ s σ N π T P h k E _ _ _ _ _ _ H a
    exact (h k E H fun i => a _).imp_right fun b y z => b y fun i => z _
  · intro B Ω _ s σ N π T P h F _ _ _ H a
    exact (h F H fun i => a _).imp_right fun b y z => b y fun i => z _
end transcendence_main_conjectures.computable_transcendence_bounds
