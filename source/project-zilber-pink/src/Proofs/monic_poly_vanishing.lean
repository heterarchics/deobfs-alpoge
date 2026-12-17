import Proofs.quadratic_form_bounded_approx
import Proofs.integral_dependence_zero_locus
import Proofs.integral_point_separation

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.B.monic_polynomial_integral_dependence
open Matrix MvPolynomial almost_complex_lattice_automorphic almost_complex_lattice_automorphic.descent_approximation_framework.filtered_ring_approximation
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds)
variable {κ σ τ : Type}

theorem total_coeff_degree {A : Type} {Y : Set A} {z : A → κ → ℂ} {f : A → ℂ} {k : ℕ} {Q : Polynomial (MvPolynomial κ ℂ)} (m : Q.Monic)
    (h : ∀ y ∈ Y, ∀ l : ℂ, l ≠ 0 → Q.eval₂ (eval (l • z y)) (l ^ k * f y) = 0) : ∃ P : Polynomial (MvPolynomial κ ℂ), P.Monic ∧
      P.natDegree ≤ Q.natDegree ∧ (∀ j, (P.coeff j).IsHomogeneous ((P.natDegree - j) * k)) ∧
        ∀ y ∈ Y, P.eval₂ (eval (z y)) (f y) = 0 := by
  let c := fun i => homogeneousComponent ((Q.natDegree - i) * k) (Q.coeff i)
  have e : ∀ i, (∑ i ∈ Finset.range (Q.natDegree + 1), Polynomial.monomial i (c i)).coeff i = c i := fun i => by
    simp only [Polynomial.finset_sum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
    split_ifs with l
    · rfl
    · simp only [c, Polynomial.coeff_eq_zero_of_natDegree_lt (show Q.natDegree < i by omega), map_zero]
  have e1 := (e Q.natDegree).trans (show _ = 1 by simp [c, m.coeff_natDegree])
  have l := Polynomial.natDegree_sum_le_of_forall_le (n := Q.natDegree) (Finset.range (Q.natDegree + 1))
    (fun i => Polynomial.monomial i (c i)) fun i a => (Polynomial.natDegree_monomial_le _).trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 a))
  refine ⟨_, Polynomial.monic_of_natDegree_le_of_coeff_eq_one _ l e1, l, fun i => ?_, fun y a => ?_⟩
  · rw [e, Polynomial.natDegree_eq_of_le_of_coeff_ne_zero l (e1.trans_ne one_ne_zero)]
    exact homogeneousComponent_isHomogeneous _ _
  have := congrArg (·.coeff (Q.natDegree * k)) (smul_zero_is_zero (p := Q.eval₂ (aeval fun i => Polynomial.C (z y i) * Polynomial.X).toRingHom
    (Polynomial.monomial k (f y))) fun l n => (Polynomial.hom_eval₂ Q _ (Polynomial.evalRingHom l) _).trans (by
      rw [mv_polynomial_eval, Polynomial.coe_evalRingHom, Polynomial.eval_monomial, mul_comm, h y a l n]))
  simp only [Polynomial.eval₂_eq_sum_range, Polynomial.finset_sum_coeff, Polynomial.monomial_pow, Polynomial.coeff_zero] at this
  rw [Polynomial.eval₂_finset_sum, ← this]
  refine Finset.sum_congr rfl fun i t => ?_
  rw [Polynomial.eval₂_monomial, ← co, ← Polynomial.coeff_mul_monomial _ (k * i), mul_comm k, ← add_mul,
    Nat.sub_add_cancel (Nat.lt_succ_iff.1 (Finset.mem_range.1 t))]
  rfl

theorem bounded_zero_locus_integral_dependence (H : Z.integral_dependence_bounded_ratio) [Fintype σ] [Fintype τ] {P : Ideal (MvPolynomial σ ℂ)} (pr : P.IsPrime) {h} (hn : h ∉ P)
    (ℓ : τ → MvPolynomial σ ℂ) (j : σ)
    (extract_witness_from_existential_bounded_field_degree_framework : ∀ B : ℝ, ∃ C : ℝ, ∀ y ∈ zeroLocus ℂ P, eval y h ≠ 0 → (∀ a, ‖eval y (ℓ a)‖ ≤ B) → ‖y j‖ ≤ C) :
    ∃ Q : Polynomial (MvPolynomial τ ℂ), Q.Monic ∧ Q.eval₂ (aeval ℓ : MvPolynomial τ ℂ →ₐ[ℂ] _).toRingHom (X j) ∈ P := by
  let π : MvPolynomial (σ ⊕ τ) ℂ →ₐ[ℂ] MvPolynomial σ ℂ := aeval (Sum.elim X ℓ)
  have e : ∀ p, π (rename Sum.inl p) = p := fun p => by
    rw [aeval_rename, Sum.elim_comp_inl, aeval_X_left_apply]
  obtain ⟨Q, monomial_to_poly, q⟩ := bounded_zero_locus_implies_integral_dependence H (P := P.comap π.toRingHom) (Ideal.comap_isPrime _ _) (h := rename Sum.inl h)
    (fun z => hn (e h ▸ z)) Sum.inr (Sum.inl j) fun B => (extract_witness_from_existential_bounded_field_degree_framework B).imp fun C c y one_le_y_x y2 h_zero_set_cover =>
      c (y ∘ Sum.inl) (fun p m => (aeval_rename _ _ _).symm.trans (one_le_y_x _ (show π _ ∈ P from (e p).symm ▸ m)))
        (eval_rename Sum.inl y h ▸ y2) fun a => by
          have : eval y (X (Sum.inr a) - rename Sum.inl (ℓ a)) = 0 := one_le_y_x _ (show π _ ∈ P by
            rw [map_sub, e, aeval_X, Sum.elim_inr, sub_self]; exact P.zero_mem)
          rw [map_sub, eval_X, eval_rename, sub_eq_zero] at this
          exact this ▸ h_zero_set_cover a
  refine ⟨Q, monomial_to_poly, ?_⟩
  have t : π.toRingHom.comp (rename Sum.inr : MvPolynomial τ ℂ →ₐ[ℂ] _).toRingHom =
      (aeval ℓ : MvPolynomial τ ℂ →ₐ[ℂ] _).toRingHom := ringHom_ext (fun _ => by simp) fun r => by simp [π]
  rw [Ideal.mem_comap, Polynomial.hom_eval₂, t] at q
  simpa [π] using q

theorem p_adic_norm_formula {A : Type} [Fintype κ] {Y : Set A} (θ : A → κ → ℂ) {x₀ : A} (m : x₀ ∈ Y) : ∃ (d : ℕ) (S : Matrix (Fin d) κ ℂ) (C : ℝ),
    0 ≤ C ∧ (∀ x ∈ Y, ‖θ x‖ ≤ C * ‖S *ᵥ θ x‖) ∧
      ∀ k (P : MvPolynomial (Fin d) ℂ), P.IsHomogeneous k → (∀ x ∈ Y, eval (S *ᵥ θ x) P = 0) → P = 0 := by
  have : Nonempty Y := ⟨⟨_, m⟩⟩
  let e := Fintype.equivFin κ
  obtain ⟨d, η, C, c0, h1, h2, h3⟩ := matrix_entrywise_analytic_complex_structure_analytic_matrices.graded_finite_generation.existence_spanning_independent_system _ fun i (x : Y) => θ x (e.symm i)
  rw [show (Set.range fun i (x : Y) => θ x (e.symm i)) = Set.range fun c (x : Y) => θ x c from
    e.symm.surjective.range_comp fun c (x : Y) => θ x c] at h1
  choose S hS using fun i => (Submodule.mem_span_range_iff_exists_fun ℂ).1 (h1 i)
  have q : ∀ x : Y, (fun i => η i x) = Matrix.of S *ᵥ θ x := fun x => funext fun i => by
    rw [← hS, Finset.sum_apply]; rfl
  refine ⟨d, Matrix.of S, C, c0, fun x a => le_trans ?_ (q ⟨x, a⟩ ▸ h2 ⟨x, a⟩), fun k P p z => h3 k P p (funext fun x => by
    rw [matrix_entrywise_analytic_complex_structure_analytic_matrices.graded_finite_generation.aeval_eval_pointwise, q]; exact z _ x.2)⟩
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun c => by
    simpa using norm_le_pi_norm (fun i => θ x (e.symm i)) (e c)

theorem secondary_result : def_main_implication_chain := fun ib A κ _ Y θ h Δ ⟨x₀, m₀, h₀⟩ fb => by
  classical
  obtain ⟨d, S, C, c0, nb, ind⟩ := p_adic_norm_formula θ m₀
  intro G Ok
  refine ⟨d, S, ind, fun b u ⟨sc, ⟨K, extract_witness_from_existential_bounded_field_degree_framework⟩, pr, fl⟩ => ?_⟩
  let ℓ : Fin d → MvPolynomial (κ ⊕ Unit) ℂ := fun i => ∑ c, MvPolynomial.C (S i c) * X (Sum.inl c)
  have el : ∀ z, (fun i => eval z (ℓ i)) = S *ᵥ (z ∘ Sum.inl) := fun z => funext fun i => by
    simp [ℓ, mulVec, dotProduct]
  have mem : ∀ x ∈ Y, ∀ s : ℂ, s ≠ 0 → (Sum.elim (s • θ x) fun _ => s ^ b * u x) ∈ G b u := fun x m s n =>
    ⟨s, n, x, m, by rintro (i | i) <;> simp⟩
  have indicator_index : ∀ p ∈ vanishingIdeal ℂ (G b u), ∀ x ∈ Y, ∀ s : ℂ, s ≠ 0 → eval (Sum.elim (s • θ x) fun _ => s ^ b * u x) p = 0 :=
    fun p a x m s n => a _ (mem x m s n)
  have out : ∀ z ∈ zeroLocus ℂ (vanishingIdeal ℂ (G b u)), eval z (rename Sum.inl h) ≠ 0 →
      ∃ s : ℂ, s ≠ 0 ∧ ∃ x ∈ Y, z ∘ Sum.inl = s • θ x ∧ z (Sum.inr ()) = s ^ b * u x := fun z a n => by
    obtain ⟨s, s0, x, m, e⟩ := fl z a (eval_rename Sum.inl z h ▸ n)
    exact ⟨s, s0, x, m, funext fun c => by simpa using e (Sum.inl c), e _⟩
  have hn : rename Sum.inl h ∉ vanishingIdeal ℂ (G b u) := fun z => h₀ (by
    have := indicator_index _ z x₀ m₀ 1 one_ne_zero
    rwa [eval_rename, Sum.elim_comp_inl, one_smul] at this)
  have ev : ∀ (Q : Polynomial (MvPolynomial (Fin d) ℂ)) j,
      Q.eval₂ (aeval ℓ : MvPolynomial (Fin d) ℂ →ₐ[ℂ] _).toRingHom (X j) ∈ vanishingIdeal ℂ (G b u) → ∀ x ∈ Y, ∀ s : ℂ, s ≠ 0 →
        Q.eval₂ (eval (s • S *ᵥ θ x)) (Sum.elim (s • θ x) (fun _ => s ^ b * u x) j) = 0 := fun Q j q x m s n => by
    have := indicator_index _ q x m s n
    rwa [ev_injective_second, el, Sum.elim_comp_inl, mulVec_smul] at this
  have int := fun j => bounded_zero_locus_integral_dependence ib pr hn ℓ j fun B => ⟨C * |B| + |K| * (C * |B|) ^ b, fun z a n l => by
    obtain ⟨s, -, x, m, e, e'⟩ := out z a n
    have v : ‖s • θ x‖ ≤ C * |B| := by
      have : ‖S *ᵥ (z ∘ Sum.inl)‖ ≤ |B| := el z ▸ (pi_norm_le_iff_of_nonneg (abs_nonneg B)).2 fun i => (l i).trans (le_abs_self B)
      rw [e, mulVec_smul, norm_smul] at this
      rw [norm_smul]
      exact (mul_le_mul_of_nonneg_left (nb x m) (norm_nonneg _)).trans
        ((mul_left_comm _ _ _).trans_le (mul_le_mul_of_nonneg_left this c0))
    rcases j with j | j
    · exact ((norm_le_pi_norm (z ∘ Sum.inl) j).trans (e ▸ v)).trans (le_add_of_nonneg_right (by positivity))
    · refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
      rw [show z (Sum.inr j) = _ from e', norm_mul, norm_pow]
      refine (mul_le_mul_of_nonneg_left (extract_witness_from_existential_bounded_field_degree_framework x m) (by positivity)).trans ?_
      rw [mul_left_comm, ← mul_pow, ← norm_smul]
      exact mul_le_mul (le_abs_self K) (pow_le_pow_left₀ (norm_nonneg _) v b) (by positivity) (abs_nonneg K)⟩
  obtain ⟨Q, monomial_to_poly, q, w, T, t, k⟩ := gen pr ℓ (fun p a => mv_polynomial_vanishes_on_scaled_set_is_zero (Y := Y) (z := fun x => S *ᵥ θ x) ind fun x m s n => by
    have := indicator_index _ a x m s n
    rwa [show eval _ (aeval ℓ p) = _ from RingHom.congr_fun (evaluation_alg_hom_at_point ℓ _) p, el, Sum.elim_comp_inl, mulVec_smul] at this) int hn (Sum.inr ())
  obtain ⟨Q', p1, p2, two_pow_le_ack_three, pow_four_le_two_pow⟩ := total_coeff_degree (Y := Y) (z := fun x => S *ᵥ θ x) (f := u) (k := b) monomial_to_poly (ev Q _ q)
  refine ⟨Q', p1, p2.trans (t ▸ ?_), two_pow_le_ack_three, pow_four_le_two_pow⟩
  have : Nonempty A := ⟨x₀⟩
  have z0 : ∀ x ∈ Y, S *ᵥ θ x = 0 → θ x = 0 := fun x m z => norm_le_zero_iff.1 (by simpa [z] using nb x m)
  have k' : ∀ t ∈ T, ∃ (s : ℂ) (x : A), s ≠ 0 ∧ x ∈ Y ∧ s • S *ᵥ θ x = w ∧ s ^ b * u x = t := fun t m => by
    obtain ⟨z, a, n, e1, e2⟩ := k t m
    obtain ⟨s, s0, x, m, e, e'⟩ := out z a n
    exact ⟨s, x, s0, m, by rw [← mulVec_smul, ← e, ← el]; exact funext e1, e'.symm.trans e2⟩
  choose! s x s0 witt_index_inl scaled_card_term block_embed using k'
  have sep : ∀ a ∈ T, ∀ a' ∈ T, valid_params_probabilistic_independence_bounds (θ (x a)) (θ (x a')) → a = a' := fun a m a' m' ⟨r, _, e⟩ => by
    have e1 : (s a' * r - s a) • S *ᵥ θ (x a) = 0 := by
      rw [sub_smul, mul_smul, ← mulVec_smul S r, ← e, scaled_card_term a m, scaled_card_term a' m', sub_self]
    have e2 : θ (x a') = (s a / s a') • θ (x a) := by
      rcases smul_eq_zero.1 e1 with o | o
      · rw [e, ← sub_eq_zero.1 o, mul_div_cancel_left₀ _ (s0 a' m')]
      · rw [e, z0 _ (witt_index_inl a m) o, smul_zero, smul_zero]
    have := block_embed a' m'
    rw [sc _ (witt_index_inl a m) _ (witt_index_inl a' m') _ e2, ← mul_assoc, ← mul_pow, mul_div_cancel₀ _ (s0 a' m'), block_embed a m] at this
    exact this
  choose R r1 r2 using int
  have fin : {v : κ → ℂ | ∀ c, v c ∈ insert 0 {a | ((R (Sum.inl c)).map (eval w)).IsRoot a}}.Finite :=
    Set.Finite.pi' fun c => (Polynomial.finite_setOf_isRoot ((r1 _).map _).ne_zero).insert 0
  choose! g g1 g2 using fun (v : κ → ℂ) (h : ∃ y ∈ Y, valid_params_probabilistic_independence_bounds (θ y) v) => h
  rw [← Finset.card_image_of_injOn (f := x) fun a m a' m' e => sep a m a' m' ⟨1, one_ne_zero, by rw [e, one_smul]⟩]
  refine fb ((Submodule.span ℂ {w}).comap S.mulVecLin) (fin.toFinset.image g) _ (fun y m l => ?_) fun y m => ?_
  · obtain ⟨a, e⟩ := Submodule.mem_span_singleton.1 l
    rw [mulVecLin_apply] at e
    obtain ⟨r, height_zero_real, v⟩ : ∃ r : ℂ, r ≠ 0 ∧ r • θ y ∈ fin.toFinset := by
      rcases eq_or_ne a 0 with o | o
      · exact ⟨1, one_ne_zero, fin.mem_toFinset.2 fun c => Or.inl (by rw [z0 y m (by rw [← e, o, zero_smul]), smul_zero]; rfl)⟩
      · refine ⟨a⁻¹, inv_ne_zero o, fin.mem_toFinset.2 fun c => Or.inr ?_⟩
        have := ev _ _ (r2 (Sum.inl c)) y m _ (inv_ne_zero o)
        rw [← e, inv_smul_smul₀ o] at this
        exact (Polynomial.eval_map _ _).trans this
    have o : ∃ y' ∈ Y, valid_params_probabilistic_independence_bounds (θ y') (r • θ y) := ⟨y, m, r, height_zero_real, rfl⟩
    obtain ⟨r', rho_preserves_integral_subring, e'⟩ := g2 _ o
    exact ⟨_, Finset.mem_image_of_mem g v, g1 _ o, r⁻¹ * r', mul_ne_zero (inv_ne_zero height_zero_real) rho_preserves_integral_subring, by
      rw [mul_smul, ← e', inv_smul_smul₀ height_zero_real]⟩
  · obtain ⟨a, n, rfl⟩ := Finset.mem_image.1 m
    refine ⟨witt_index_inl a n, Submodule.mem_span_singleton.2 ⟨(s a)⁻¹, ?_⟩, fun y m' p => ?_⟩
    · rw [mulVecLin_apply, ← scaled_card_term a n, inv_smul_smul₀ (s0 a n)]
    · obtain ⟨a', n', rfl⟩ := Finset.mem_image.1 m'
      rw [sep a n a' n' p]

end fast_growing_bounds_algebraic.B.monic_polynomial_integral_dependence
