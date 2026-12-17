import Proofs.bounded_height_approximation
import Proofs.polynomial_coefficient_abs_sum

noncomputable section

namespace bounded_height_framework.algebraic_independence_bounding

open scheme_height_bounds scheme_height_bounds.main_approximation_theorem Module NumberField special_subvariety_dynamical_conjectures MvPolynomial
open scoped Classical

namespace schwarz_lemma_step

theorem comp {F : Type} [Field F] [Algebra F dual_algebraic_closure_Q] {s r r' : ℕ} {b : Fin s → dual_algebraic_closure_Q}
    {u : Fin r' → Fin s → dual_algebraic_closure_Q} {η : ℝ} (h : galois_compatible_bounded_structure F b u η) (σ : Fin r → Fin r') : galois_compatible_bounded_structure F b (fun a => u (σ a)) η where
  r_equivariance_under_sl2z γ i j e a := h.r_equivariance_under_sl2z γ i j e (σ a)
  inf τ a := h.inf τ (σ a)
  fin v frame_derivative_formula p hp hl := by
    obtain ⟨⟨ρ, c, h1, h2, h3⟩, h4, h5, reduction_coordinate_height_dichotomy⟩ := h.fin v frame_derivative_formula p hp hl
    exact ⟨⟨fun a => ρ (σ a), c, fun a => h1 _, h2, fun a => h3 _⟩, fun a => h4 _, fun a => h5 _, fun a => reduction_coordinate_height_dichotomy _⟩

theorem borel_step (hC : main_approximation_theorem.represents) (d s : ℕ) (ε : ℝ) (x y : ℕ → ℕ) (interleave_sequences_transcendental_element_existence : Monotone x)
    (hD : ∀ (n : ℕ) (A : Finset (MvPolynomial (Fin s) ℤ)), (∀ p ∈ A, mv_poly_size p ≤ x n) →
      ∃ Z : ∀ n, Finset (MvPolynomial (Fin n) ℤ), (∀ n, 0 ∉ Z n) ∧ (∀ k, ∀ p ∈ Z k, mv_poly_size p ≤ y n) ∧
        universally_over_number_fields fun F _ _ _ => finrank ℚ F ≤ d → ∀ b : Fin s → dual_algebraic_closure_Q, injective_nonzero_galois_stable F b →
          ∃ (r : ℕ) (u : Fin r → Fin s → dual_algebraic_closure_Q), field_setup b u A Z ∧ galois_compatible_bounded_structure F b u (ε * (ht b + 1)))
    (hV : ∀ (k : ℕ) (q : MvPolynomial (Fin k) ℤ), q ≠ 0 → ∃ Y : Finset (MvPolynomial (Fin k) ℤ),
      (∀ n, mv_poly_size q ≤ y n → ∀ q' ∈ Y, mv_poly_size q' ≤ x (n + 1)) ∧
        ∀ b : Fin k → dual_algebraic_closure_Q, aeval b q = 0 → ∃ q' ∈ Y, aeval b q' = 0 ∧ braid_vector b q' ≠ 0) (k : ℕ) : ∀ n, n + k = s →
    ∀ Q : Finset (Fin n → MvPolynomial (Fin s) ℤ), (∀ p ∈ Q, ∀ j, mv_poly_size (p j) ≤ x n) →
      ∃ P : Finset (Σ n, Fin n → MvPolynomial (Fin s) ℤ), (∀ p ∈ P, ∀ j, mv_poly_size (p.2 j) ≤ x s) ∧
      universally_over_number_fields fun F _ _ _ => finrank ℚ F ≤ d → ∀ b : Fin s → dual_algebraic_closure_Q, injective_nonzero_galois_stable F b → ∀ p ∈ Q, (∀ j, aeval b (p j) = 0) →
        LinearIndependent dual_algebraic_closure_Q (fun j => braid_vector b (p j)) →
        ∃ p ∈ P, ∃ (r : ℕ) (u : Fin r → Fin s → dual_algebraic_closure_Q), has_rational_expansion p.2 b u ∧ galois_compatible_bounded_structure F b u (ε * (ht b + 1)) := by
  have im : ∀ n ≤ s, ∀ Q : Finset (Fin n → MvPolynomial (Fin s) ℤ), (∀ p ∈ Q, ∀ j, mv_poly_size (p j) ≤ x n) →
      ∀ p ∈ (Q.image fun p => ⟨n, p⟩ : Finset (Σ n, Fin n → MvPolynomial (Fin s) ℤ)), ∀ j, mv_poly_size (p.2 j) ≤ x s := by
    intro n hn Q hQ p hp
    obtain ⟨p', hp', rfl⟩ := Finset.mem_image.1 hp
    exact fun j => (hQ p' hp' j).trans (interleave_sequences_transcendental_element_existence hn)
  induction k with
  | zero =>
    intro n hn Q hQ
    refine ⟨Q.image fun p => ⟨n, p⟩, im n (by omega) Q hQ, fun F _ _ _ _ b _ p hp h0 hi =>
      ⟨⟨n, p⟩, Finset.mem_image_of_mem _ hp, 0, Fin.elim0,
      ⟨hn, linearIndependent_empty_type, hi, fun j => ⟨h0 j, fun a => a.elim0⟩⟩, fun _ _ _ _ a => a.elim0,
      fun _ a => a.elim0, fun v _ _ _ _ => ⟨⟨Fin.elim0, 0, fun a => a.elim0, fun _ => by simp, fun a => a.elim0⟩,
        fun a => a.elim0, fun a => a.elim0, fun a => a.elim0⟩⟩⟩
  | succ k ih =>
    intro n hn Q hQ
    obtain ⟨Z, morphism_evaluation_at_points, hZc, H⟩ := hD n (Q.biUnion fun p => Finset.univ.image p) fun q hq => by
      obtain ⟨p, hp, hq⟩ := Finset.mem_biUnion.1 hq
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
      exact hQ p hp j
    choose! Y h_continuous_ext hY using hV (k + 1)
    obtain ⟨P, hPc, hP⟩ := ih (n + 1) (by omega) (Q.biUnion fun p => Finset.univ.biUnion fun T : Fin (k + 1) → Fin s =>
      (Z (k + 1)).biUnion fun q => (Y q).image fun q' => Fin.cons (rename T q') p) fun p' hp' => by
        obtain ⟨p, hp, hp'⟩ := Finset.mem_biUnion.1 hp'
        obtain ⟨T, -, hp'⟩ := Finset.mem_biUnion.1 hp'
        obtain ⟨q, hq, hp'⟩ := Finset.mem_biUnion.1 hp'
        obtain ⟨q', hq', rfl⟩ := Finset.mem_image.1 hp'
        exact Fin.cases ((mv_poly_coeff_nat_abs_sum.height_rename_le_mv_poly_coeff_nat_abs_sum T q').trans (h_continuous_ext q (fun h => morphism_evaluation_at_points _ (h ▸ hq)) n (hZc _ q hq) q' hq'))
          fun j => (hQ p hp j).trans (interleave_sequences_transcendental_element_existence (Nat.le_succ n))
    refine ⟨P ∪ Q.image fun p => ⟨n, p⟩, fun p hp => (Finset.mem_union.1 hp).elim (hPc p) (im n (by omega) Q hQ p),
      fun F _ _ _ hd b hb p hp h0 hi => ?_⟩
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
          ⟨p, hp, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩) (h0 j)⟩⟩, comp hm σ⟩

end schwarz_lemma_step

theorem implication_chain_b_transcendence_main_implications_3 : schwarz_lemma_step := by
  rintro ⟨sigma_embedding_s_component, ⟨orbit_boundedness, bound_scaled_by_degree, -, discr_log_bound_height_bound_monomial_system⟩, hD⟩ ⟨base_exp_two_b_pow_b, ⟨h_bound_80, eventually_relation_at_top, range_e_mulvec_iff_fixed, pairwise_condition_2⟩, hV⟩ hC
  have cubic_expansion_param : admissible_growth orbit_boundedness := .computable_nat_implies bound_scaled_by_degree
  have tV : admissible_growth h_bound_80 := .computable_nat_implies eventually_relation_at_top
  obtain ⟨H, quadruple_a_plus_eight_b_plus_five, -, hH⟩ := admissible_growth.iterate (G := fun c => c + h_bound_80 (orbit_boundedness c)) (by fun_prop)
  refine ⟨fun p => H (sz p), quadruple_a_plus_eight_b_plus_five.comp admissible_growth.id'.size, fun d s ε hε => ?_⟩
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = sz (d, s, mk_positive_real ε) := ⟨_, rfl⟩
  have hm' : m = d + (s + sz (mk_positive_real ε)) := hm
  let x : ℕ → ℕ := fun n => Nat.rec 0 (fun _ t => t + m + h_bound_80 (orbit_boundedness (t + m))) n
  have xs : ∀ n, x (n + 1) = x n + m + h_bound_80 (orbit_boundedness (x n + m)) := fun _ => rfl
  obtain ⟨P, hPc, hP⟩ := schwarz_lemma_step.borel_step hC d s ε x (fun n => orbit_boundedness (x n + m))
    (monotone_nat_of_le_succ fun n => by rw [xs]; omega)
    (fun n A hA => by
      obtain ⟨Z, h1, h2, h3⟩ := hD d s A ε hε (x n) hA
      refine ⟨Z, h1, fun k p hp => (h2 k p hp).trans ((discr_log_bound_height_bound_monomial_system _).trans_eq (congrArg orbit_boundedness ?_)), h3⟩
      show d + (s + (x n + sz (mk_positive_real ε))) = _
      omega)
    (fun k q hq => by
      obtain ⟨Y, h1, h2⟩ := hV k q hq
      exact ⟨Y, fun n hn q' hq' => (h1 q' hq').trans ((pairwise_condition_2 _).trans ((range_e_mulvec_iff_fixed hn).trans (Nat.le_add_left _ _))), h2⟩)
    s 0 (zero_add s) {Fin.elim0} fun _ _ j => j.elim0
  refine ⟨P, fun p hp j => (hPc p hp j).trans ?_, fun F _ _ _ hd b hb =>
    hP F hd b hb _ (Finset.mem_singleton_self _) (fun j => j.elim0) linearIndependent_empty_type⟩
  beta_reduce
  rw [← hm]
  exact hH x s m (by omega) (Nat.zero_le _) fun i _ => ⟨x i + m, le_rfl, (xs i).le⟩

end bounded_height_framework.algebraic_independence_bounding
