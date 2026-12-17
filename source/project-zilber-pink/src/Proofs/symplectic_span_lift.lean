import Proofs.integral_matrix_properties
import Proofs.integral_lattice_span

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.integer_matrix_properties.local_data_structure_weight_decomposition_proximity
open Matrix lie_adjoint_and_bilinear_forms
open matrix_quadratic_form_bounds (matrix_over fin_g_coproduct anti_commutes_with_J)
variable {g l : ℕ} [Fact l.Prime]

theorem negation_preserves_span {G : Set (matrix_over g ℚ_[l])} (h : ∀ x ∈ G, digit_weighted_with_piecewise_gamma x = -x) {x : matrix_over g ℚ_[l]} (m : x ∈ positive_valuation_set G) : digit_weighted_with_piecewise_gamma x ∈ positive_valuation_set G := by
  obtain ⟨⟨x', n⟩, s, p⟩ := m
  have a : ∀ x ∈ Algebra.adjoin ℚ_[l] G, digit_weighted_with_piecewise_gamma x ∈ Algebra.adjoin ℚ_[l] G := fun x m => by
    obtain ⟨y, a, b⟩ := transpose_intertwining_extends_to_adjoin (Q := J (Fin g) ℚ_[l])
      (fun x m => ⟨-x, neg_mem (Algebra.subset_adjoin m), by rw [val_monomial_degree, h x m]⟩) m
    rwa [as_sup b]
  have k : ∀ {a b : matrix_over g ℚ_[l]}, (∀ z ∈ G, a * z * b ∈ G) → ∀ z ∈ G, digit_weighted_with_piecewise_gamma b * z * digit_weighted_with_piecewise_gamma a ∈ G := fun e z m => by
    have := h _ (e z m)
    rw [mul_reverses_order, mul_reverses_order, h z m, neg_mul, mul_neg, neg_inj, ← mul_assoc] at this
    rw [this]; exact e z m
  refine ⟨⟨digit_weighted_with_piecewise_gamma x', a _ n.m, a _ n.m', by rw [← mul_reverses_order, n.symm.i, conj_one_eq_one],
    fun z m => ⟨k (fun z m => (n.g z m).2) z m, k (fun z m => (n.g z m).1) z m⟩⟩, s, fun j => ?_⟩
  have e : ∀ j : ℕ, digit_weighted_with_piecewise_gamma x ^ j = digit_weighted_with_piecewise_gamma (x ^ j) := fun j => by
    induction j with
    | zero => rw [pow_zero, pow_zero, conj_one_eq_one]
    | succ j ih => rw [pow_succ, ih, pow_succ', mul_reverses_order]
  rw [span_inclusion, e, digit_weighted_with_piecewise_gamma, ← smul_mul_assoc, ← mul_smul_comm]
  exact diagonal_subring_membership_iff (p j)
theorem injective_alg_hom_preimage_in_span {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (Ψ : Matrix ι ι ℚ_[l] →ₐ[ℚ_[l]] Matrix κ κ ℚ_[l]) (i : Function.Injective Ψ) {G : Set (Matrix ι ι ℚ_[l])}
    {x : Matrix κ κ ℚ_[l]} (m : x ∈ positive_valuation_set (Ψ '' G)) : ∃ a ∈ positive_valuation_set G, Ψ a = x := by
  obtain ⟨⟨x', m, m', e, n⟩, p⟩ := m
  rw [← AlgHom.map_adjoin, Subalgebra.mem_map] at m m'
  obtain ⟨a, m, rfl⟩ := m
  obtain ⟨a', m', rfl⟩ := m'
  refine ⟨a, ⟨⟨a', m, m', i (by rw [map_mul, map_one, e]), fun z c => ?_⟩, property_preserved_under_injective_algebra_map Ψ i p⟩, rfl⟩
  simpa only [← map_mul, i.mem_set_image] using n _ ⟨z, c, rfl⟩

theorem refined_parameters_existence_composition (l1 : matrix_quadratic_form_bounds.inverse_sq_list) (field_descent_valuation_3 : F.field_descent_valuation) (height_zero_real : real_representation_relations) (r1 : uniform_algebraic_conditions) : def_existence_of_refined_params := fun D g =>
  ⟨(Fintype.card (fin_g_coproduct g)).factorial, fun y U ρ τ i u M M0 => by
  obtain ⟨_, z⟩ := r1 D g
  replace z := z y U ρ τ i u
  have b := u.re.2.2.2.1
  obtain ⟨N, triangular_action_conditions, o⟩ := property_C_monotone u.re.1.1.2.1 ((field_descent_valuation_3 D U y).2 u.re.1).2.1 (fun x h => (b x h).2) u.im.1 u.im.2.2
  have m0 := (Fintype.card (fin_g_coproduct g)).factorial_pos
  generalize (Fintype.card (fin_g_coproduct g)).factorial = m at m0 o
  replace o : ∀ (l : ℕ) [Fact l.Prime], ∀ x ∈ Submonoid.closure (quadratic_form_bound_span U ρ i m l), (N : ℚ_[l]) • x ∈ p_adic_integer_matrix_subring l :=
    fun l _ => o _ (PadicInt.subring l)
  have L : ∀ l : ℕ, ∃ s : ℕ, ∀ [Fact l.Prime], ∀ x ∈ Submonoid.closure (quadratic_form_bound_span U ρ i m l ∪ positive_valuation_set (quadratic_form_bound_span U ρ i m l)), span_inclusion s x := fun l => by
    by_cases p : l.Prime
    swap
    · exact ⟨0, @fun h => (p h.1).elim⟩
    haveI := Fact.mk p
    obtain ⟨Λ, _, ε, e⟩ := existence_orthogonal_idempotent_decomposition (Algebra.adjoin ℚ_[l] (quadratic_form_bound_span U ρ i m l))
    obtain ⟨_, _, d⟩ := z.dA
    obtain ⟨s, c, c1, c2⟩ := Nat.exists_eq_pow_mul_and_not_dvd triangular_action_conditions.ne' l p.ne_one
    have c0 : c ≠ 0 := fun e => c1 (e ▸ dvd_zero l)
    obtain ⟨s, h⟩ := bounded_valuation_data.monomial_two_var ⟨e, by rw [z.log2_color_count m l m0]; exact ⟨_, _, d.quarter_min⟩, s, fun x h => by
      have := scalar_mul_quotient_rule (unit_in_padic_integers c1) (o l x h)
      rwa [c2, mul_comm, Nat.cast_mul, mul_smul, inv_smul_smul₀ (Nat.cast_ne_zero.2 c0), Nat.cast_pow,
        ← _root_.zpow_natCast] at this⟩
    exact ⟨s, @fun _ => h⟩
  choose s hs using L
  obtain ⟨B, B', integer_matrix_one, total_scale, power_p_minus_one_in_closure⟩ := reverse_window_sequence (fun l _ => Submonoid.closure (quadratic_form_bound_span U ρ i m l ∪ {x ∈ positive_valuation_set (quadratic_form_bound_span U ρ i m l) | l ∣ M}))
    (N := (∏ l ∈ M.divisors, l ^ s l) * N)
    (Nat.mul_pos (Finset.prod_pos fun l h => pow_pos (Nat.pos_of_mem_divisors h) _) triangular_action_conditions) fun l _ x h => by
      by_cases d : l ∣ M
      · obtain ⟨c, e⟩ := (Finset.dvd_prod_of_mem (fun l => l ^ s l) (Nat.mem_divisors.2 ⟨d, M0.ne'⟩)).mul_right N
        rw [e, mul_comm, Nat.cast_mul, mul_smul, Nat.cast_pow, ← _root_.zpow_natCast]
        exact scalar_mul_quotient_rule (natCast_mem _ c) (hs l x (Submonoid.closure_mono (Set.union_subset_union_right _ fun _ => And.left) h))
      rw [Nat.cast_mul, mul_smul]
      exact scalar_mul_quotient_rule (natCast_mem _ _) (o l x (Submonoid.closure_mono (Set.union_subset subset_rfl fun _ a => (d a.2).elim) h))
  obtain ⟨E, e⟩ := bounded_conjugation_integral integer_matrix_one total_scale
  have c := (l1 g).1 τ u.re.2.1
  have p : e7_structure y U ρ i (J (Fin g) ℚ) (matrix_quadratic_form_bounds.cast_to_complex τ) := ⟨u.re.1, u.re.2.2.1, fun x h => ⟨(b x h).1, u.im.2.2 x h, (b x h).2⟩,
    ⟨u.im.1, u.im.2.1⟩, ⟨c.1, by rw [symplectic_form_base_change]; exact c.2.2.1, fun x h => (height_zero_real D g U ρ y τ u.re x h).2⟩, u.un, u.cast_to_complex⟩
  obtain ⟨τ', -, u'⟩ := p.representation_data_extension E
  have q : ∀ (l : ℕ) [Fact l.Prime], quadratic_form_bound_span U ((E.Ψ ℚ).toLinearMap ∘ₗ ρ) (E.Ψ ℚ i) m l = E.Ψ ℚ_[l] '' quadratic_form_bound_span U ρ i m l :=
    fun l _ => scaled_span_commutes_with_algebra_map (E.Ψ ℚ) (E.Ψ ℚ_[l]) (E.map _) m (PadicInt.subring l)
  have sp : ∀ (l : ℕ) [Fact l.Prime], ∀ x ∈ quadratic_form_bound_span U ρ i m l, digit_weighted_with_piecewise_gamma x = -x := fun l _ x h =>
    symplectic_conjugate_fixed_iff.1 (scaled_span_elements_satisfy_property u.im.2.1 (fun x h => (b x h).1) m (PadicInt.subring l) x h)
  refine ⟨_, τ', _, ⟨u', m0, fun l _ x h => ?_, fun l _ d x h => ?_⟩, fun r c => ⟨c.1, fun A h k t n => ?_⟩⟩
  · rw [q] at h
    obtain ⟨x, h, rfl⟩ := h
    have := power_p_minus_one_in_closure l x (Submonoid.subset_closure (.inl h))
    exact e _ _ x this (by rw [← digit_weighted_with_piecewise_gamma, sp l x h, mul_neg, neg_mul]; exact neg_mem this)
  · rw [q] at h
    obtain ⟨x, a, rfl⟩ := injective_alg_hom_preimage_in_span _ (E.inj _) h
    exact e _ _ x (power_p_minus_one_in_closure l x (Submonoid.subset_closure (.inr ⟨a, d⟩)))
      (power_p_minus_one_in_closure l _ (Submonoid.subset_closure (.inr ⟨negation_preserves_span (sp l) a, d⟩)))
  obtain ⟨A, a, rfl⟩ : ∃ a ∈ Algebra.adjoin ℚ (ρ '' U), E.Ψ ℚ a = A := by
    rw [← Subalgebra.mem_map, AlgHom.map_adjoin, Set.image_image]; exact h
  exact c.2 A a (fun x a => E.inj ℚ (by rw [map_mul, map_mul]; exact k x a)) t
    (AlgHom.spectrum_apply_subset (E.Ψ ℂ) (mod_p_map ℂ A) (by rw [← E.map]; exact n))⟩

end almost_complex_lattice_automorphic.integer_matrix_properties.local_data_structure_weight_decomposition_proximity
