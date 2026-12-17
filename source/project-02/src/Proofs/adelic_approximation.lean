import Proofs.main_approximation_theorem

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.main_approximation_theorem

open Module NumberField special_subvariety_dynamical_conjectures MvPolynomial
open scoped Classical

private theorem galois_compatible_bounded_structure.comp {F : Type} [Field F] [Algebra F dual_algebraic_closure_Q] {s r r' : ℕ} {b : Fin s → dual_algebraic_closure_Q}
    {u : Fin r' → Fin s → dual_algebraic_closure_Q} {η : ℝ} (h : galois_compatible_bounded_structure F b u η) (σ : Fin r → Fin r') : galois_compatible_bounded_structure F b (fun a => u (σ a)) η where
  r_equivariance_under_sl2z γ i j e a := h.r_equivariance_under_sl2z γ i j e (σ a)
  inf τ a := h.inf τ (σ a)
  fin v frame_derivative_formula p hp hl := by
    obtain ⟨⟨ρ, c, h1, h2, h3⟩, h4, h5, reduction_coordinate_height_dichotomy⟩ := h.fin v frame_derivative_formula p hp hl
    exact ⟨⟨fun a => ρ (σ a), c, fun a => h1 _, h2, fun a => h3 _⟩, fun a => h4 _, fun a => h5 _, fun a => reduction_coordinate_height_dichotomy _⟩

private theorem borel_step (hD : adelic_statement) (hV : vanishing_at_points) (hC : represents) (d s : ℕ) (ε : ℝ) (hε : 0 < ε) (k : ℕ) : ∀ n, n + k = s →
    ∀ Q : Finset (Fin n → MvPolynomial (Fin s) ℤ), ∃ P : Finset (Σ n, Fin n → MvPolynomial (Fin s) ℤ),
      universally_over_number_fields fun F _ _ _ => finrank ℚ F ≤ d → ∀ b : Fin s → dual_algebraic_closure_Q, injective_nonzero_galois_stable F b → ∀ p ∈ Q, (∀ j, aeval b (p j) = 0) →
        LinearIndependent dual_algebraic_closure_Q (fun j => braid_vector b (p j)) →
        ∃ p ∈ P, ∃ (r : ℕ) (u : Fin r → Fin s → dual_algebraic_closure_Q), has_rational_expansion p.2 b u ∧ galois_compatible_bounded_structure F b u (ε * (ht b + 1)) := by
  induction k with
  | zero =>
    intro n hn Q
    refine ⟨Q.image fun p => ⟨n, p⟩, fun F _ _ _ _ b _ p hp h0 hi => ⟨⟨n, p⟩, Finset.mem_image_of_mem _ hp, 0, Fin.elim0,
      ⟨hn, linearIndependent_empty_type, hi, fun j => ⟨h0 j, fun a => a.elim0⟩⟩, fun _ _ _ _ a => a.elim0,
      fun _ a => a.elim0, fun v _ _ _ _ => ⟨⟨Fin.elim0, 0, fun a => a.elim0, fun _ => by simp, fun a => a.elim0⟩,
        fun a => a.elim0, fun a => a.elim0, fun a => a.elim0⟩⟩⟩
  | succ k ih =>
    intro n hn Q
    obtain ⟨Z, morphism_evaluation_at_points, H⟩ := hD d s (Q.biUnion fun p => Finset.univ.image p) ε hε
    choose! Y hY using hV (k + 1)
    obtain ⟨P, hP⟩ := ih (n + 1) (by omega) (Q.biUnion fun p => Finset.univ.biUnion fun T : Fin (k + 1) → Fin s =>
      (Z (k + 1)).biUnion fun q => (Y q).image fun q' => Fin.cons (rename T q') p)
    refine ⟨P ∪ Q.image fun p => ⟨n, p⟩, fun F _ _ _ hd b hb p hp h0 hi => ?_⟩
    obtain ⟨r', u, ⟨h1, h2⟩, hm⟩ := H F hd b hb
    obtain ⟨r, T, hT, hr, hy⟩ := (hC dual_algebraic_closure_Q s).1 n _ hi
    obtain rfl : r = k + 1 := by omega
    rcases h2 (k + 1) (by omega) T with ⟨q, hq, zero_character_bounded_denominator⟩ | h3
    · obtain ⟨q', hq', h4, h5⟩ := hY q (fun h => morphism_evaluation_at_points _ (h ▸ hq)) _ zero_character_bounded_denominator
      have reduction_coordinate_height_dichotomy := hy (braid_vector b (rename T q')) (fun h => h5 (funext fun i => by
        have := congrFun h (T i)
        rwa [braid_vector, pderiv_rename hT, aeval_rename] at this)) fun i hi => by
          rw [braid_vector, pderiv_eq_zero_of_notMem_vars fun h => ?_, map_zero]
          obtain ⟨j, _, rfl⟩ := mem_vars_rename T q' h
          exact hi ⟨j, rfl⟩
      obtain ⟨p', hp', h7⟩ := hP F hd b hb (Fin.cons (rename T q') p) (Finset.mem_biUnion.2 ⟨p, hp, Finset.mem_biUnion.2
        ⟨T, Finset.mem_univ _, Finset.mem_biUnion.2 ⟨q, hq, Finset.mem_image_of_mem _ hq'⟩⟩⟩)
        (Fin.cases (by rw [Fin.cons_zero, aeval_rename]; exact h4) fun j => h0 j)
        (by convert reduction_coordinate_height_dichotomy using 2 with j; exact Fin.cases rfl (fun _ => rfl) j)
      exact ⟨p', Finset.mem_union_left _ hp', h7⟩
    · obtain ⟨σ, hσ⟩ := (hC dual_algebraic_closure_Q s).2 _ _ u T h3
      exact ⟨⟨n, p⟩, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp), k + 1, fun a => u (σ a),
        ⟨hr, hσ, hi, fun j => ⟨h0 j, fun a => h1 _ _ (Finset.mem_biUnion.2
          ⟨p, hp, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩) (h0 j)⟩⟩, hm.comp σ⟩

theorem finite_set_implication_from_adelic_and_dependence : finite_set_implication := fun hD hV hC d s ε hε => by
  obtain ⟨P, hP⟩ := borel_step hD hV hC d s ε hε s 0 (zero_add s) {Fin.elim0}
  exact ⟨P, fun F _ _ _ hd b hb => hP F hd b hb _ (Finset.mem_singleton_self _) (fun j => j.elim0)
    linearIndependent_empty_type⟩

end bounded_height_framework.scheme_height_bounds.main_approximation_theorem
