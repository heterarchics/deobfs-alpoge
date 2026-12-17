import Proofs.prime_pullback_transcendence
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace height_chain_conjectures.approximation_germ_main
open MvPolynomial IntermediateField E291425
open reduction_valuation_roth (ratio_in_field)
variable {κ Ω : Type} [Field κ] [Field Ω] [Algebra κ Ω] {x : Fin (2 + 1) → Ω}

theorem element_is_ratio_of_homogeneous_approximation_germ_main {a : Ω} (ha : a ∈ adjoin κ (ratio_in_field x)) : ∃ (A B : hermitian_complex_structure κ 2) (m : ℕ), A.IsHomogeneous m ∧ B.IsHomogeneous m ∧
    aeval x B ≠ 0 ∧ a = aeval x A / aeval x B := by
  have z : ∃ (A B : hermitian_complex_structure κ 2) (m : ℕ), A.IsHomogeneous m ∧ B.IsHomogeneous m ∧ aeval x B ≠ 0 ∧ 0 = aeval x A / aeval x B :=
    ⟨0, 1, 0, isHomogeneous_zero _ _ _, isHomogeneous_one _ _, by simp, by simp⟩
  induction ha using adjoin_induction with
  | mem a h =>
    obtain ⟨i, j, rfl⟩ := h
    by_cases e : x j = 0
    exacts [by rwa [e, div_zero], ⟨X i, X j, 1, isHomogeneous_X _ _, isHomogeneous_X _ _, by simpa using e, by simp⟩]
  | algebraMap c => exact ⟨C c, 1, 0, isHomogeneous_C _ _, isHomogeneous_one _ _, by simp, by simp⟩
  | add a b _ _ h h' =>
    obtain ⟨A, B, m, a1, a2, a3, rfl⟩ := h
    obtain ⟨A', B', m', box_power, box_scalar_multiple, card_le_two_pow_threshold, rfl⟩ := h'
    exact ⟨A * B' + B * A', B * B', _, (a1.mul box_scalar_multiple).add (a2.mul box_power), a2.mul box_scalar_multiple, by simp [a3, card_le_two_pow_threshold], by simp [div_add_div _ _ a3 card_le_two_pow_threshold]⟩
  | inv a _ h =>
    obtain ⟨A, B, m, a1, a2, a3, rfl⟩ := h
    by_cases e : aeval x A = 0
    exacts [by rwa [e, zero_div, _root_.inv_zero], ⟨B, A, m, a2, a1, e, inv_div _ _⟩]
  | mul a b _ _ h h' =>
    obtain ⟨A, B, m, a1, a2, a3, rfl⟩ := h
    obtain ⟨A', B', m', box_power, box_scalar_multiple, card_le_two_pow_threshold, rfl⟩ := h'
    exact ⟨A * A', B * B', _, a1.mul box_power, a2.mul box_scalar_multiple, by simp [a3, card_le_two_pow_threshold], by simp [div_mul_div_comm]⟩
theorem element_is_relatively_prime_ratio {a : Ω} (ha : a ∈ adjoin κ (ratio_in_field x)) (a0 : a ≠ 0) : ∃ A B : hermitian_complex_structure κ 2, complex_structure_matrix A ∧ complex_structure_matrix B ∧
    A.totalDegree = B.totalDegree ∧ IsRelPrime A B ∧ aeval x B ≠ 0 ∧ a = aeval x A / aeval x B := by
  obtain ⟨A, B, m, a1, a2, a3, rfl⟩ := element_is_ratio_of_homogeneous_approximation_germ_main ha
  have e_two_arg_function : A ≠ 0 := fun e => a0 (by simp [e])
  have e_base_sequence : B ≠ 0 := fun e => a3 (by simp [e])
  obtain ⟨A, B, c, h, rfl, rfl⟩ := UniqueFactorizationMonoid.exists_reduced_factors A e_two_arg_function B
  have e := (a1.totalDegree e_two_arg_function).trans (a2.totalDegree e_base_sequence).symm
  rw [totalDegree_mul_of_isDomain (left_ne_zero_of_mul e_two_arg_function) (right_ne_zero_of_mul e_two_arg_function),
    totalDegree_mul_of_isDomain (left_ne_zero_of_mul e_base_sequence) (right_ne_zero_of_mul e_base_sequence)] at e
  rw [map_mul] at a3
  exact ⟨A, B, (complex_structure_matrix.is_nonzero_homogeneous_intro a1 e_two_arg_function).1.val_aeval_dvd (dvd_mul_left _ _), (complex_structure_matrix.is_nonzero_homogeneous_intro a2 e_base_sequence).1.val_aeval_dvd (dvd_mul_left _ _),
    add_left_cancel e, h, right_ne_zero_of_mul a3, by rw [map_mul, map_mul, mul_div_mul_left _ _ (left_ne_zero_of_mul a3)]⟩
theorem aeval_ratio_in_adjoin {A B : hermitian_complex_structure κ 2} {m : ℕ} (hA : A.IsHomogeneous m) (hB : B.IsHomogeneous m) (h : x 0 ≠ 0) :
    aeval x A / aeval x B ∈ adjoin κ (ratio_in_field x) := by
  have k : ∀ P : hermitian_complex_structure κ 2, aeval ((x 0)⁻¹ • x) P ∈ adjoin κ (ratio_in_field x) := fun P => (Algebra.adjoin_le (S := (adjoin κ (ratio_in_field x)).toSubalgebra)
    (Set.range_subset_iff.2 fun i => subset_adjoin κ (ratio_in_field x) ⟨i, 0, (div_eq_inv_mul _ _).symm⟩))
      ((Algebra.adjoin_range_eq_range_aeval κ ((x 0)⁻¹ • x)).ge ⟨P, rfl⟩)
  rw [← mul_div_mul_left _ _ (pow_ne_zero m (inv_ne_zero h)), ← aeval_smul_homogeneous_valuation_ring_hom_properties_8 hA, ← aeval_smul_homogeneous_valuation_ring_hom_properties_8 hB]
  exact div_mem (k A) (k B)
variable [IsAlgClosed κ]
theorem alg_elem_in_algebra_map_image {a : Ω} (h : IsAlgebraic κ a) : ∃ c, algebraMap κ Ω c = a := minpoly.mem_range_of_degree_eq_one κ a
  (IsAlgClosed.degree_eq_one_of_irreducible κ (minpoly.irreducible h.isIntegral))
theorem nonvanishing_homogeneous_eval_approximation_germ_main {A : hermitian_complex_structure κ 2} {m : ℕ} (h : A.IsHomogeneous m) (h0 : A ≠ 0) : ∃ p : Fin (2 + 1) → κ, p 0 = 1 ∧ aeval p A ≠ 0 := by
  obtain ⟨p, hp⟩ := not_forall.1 fun e => mul_ne_zero (X_ne_zero 0) h0 (MvPolynomial.funext e)
  rw [map_zero, map_mul, eval_X, mul_eq_zero, not_or] at hp
  exact ⟨(p 0)⁻¹ • p, inv_mul_cancel₀ hp.1, by rw [aeval_smul_homogeneous_valuation_ring_hom_properties_8 h]; exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hp.1)) hp.2⟩
theorem transcendental_ratio_separating_alg_kappa {P Q : hermitian_complex_structure κ 2} {m : ℕ} (hP : P.IsHomogeneous m) (hQ : Q.IsHomogeneous m) (elliptic_curve_axioms : Q ≠ 0) (h : ∀ c, P ≠ C c * Q) :
    ∃ θ : hermitian_complex_structure κ 2 →ₐ[κ] RatFunc κ, θ Q ≠ 0 ∧ Transcendental κ (θ P / θ Q) ∧
      ∀ A B, complex_structure_matrix A → complex_structure_matrix B → IsRelPrime A B → θ A ≠ 0 ∨ θ B ≠ 0 := by
  obtain ⟨p, p0, hp⟩ := nonvanishing_homogeneous_eval_approximation_germ_main hQ elliptic_curve_axioms
  obtain ⟨p', h_nonvanishing_13, hp'⟩ := nonvanishing_homogeneous_eval_approximation_germ_main ((hP.sub (hQ.C_mul (aeval p P / aeval p Q))).mul ((isHomogeneous_X κ 1).sub
    ((isHomogeneous_X κ 0).C_mul (p 1)))) (mul_ne_zero (sub_ne_zero.2 (h _)) fun e => by
      simpa using congrArg (eval (Pi.single 1 1)) e)
  simp only [map_mul, map_sub, aeval_C, aeval_X, h_nonvanishing_13, mul_one, Algebra.algebraMap_self, RingHom.id_apply, mul_ne_zero_iff] at hp'
  obtain ⟨y, hy⟩ : ∃ y, y = fun i => Polynomial.C (p' i - p i) * Polynomial.X + Polynomial.C (p i) := ⟨_, rfl⟩
  have e0 : ∀ A, Polynomial.aeval (0 : κ) (aeval y A) = aeval p A := fun A => by rw [comp_aeval_apply]; simp [hy]
  have e1 : ∀ A, Polynomial.aeval (1 : κ) (aeval y A) = aeval p' A := fun A => by rw [comp_aeval_apply]; simp [hy]
  let j := IsScalarTower.toAlgHom κ (Polynomial κ) (RatFunc κ)
  have inj : Function.Injective j := IsFractionRing.injective _ _
  have q0 : j (aeval y Q) ≠ 0 := (map_ne_zero_iff _ inj).2 fun e => hp (by rw [← e0, e, map_zero])
  refine ⟨j.comp (aeval y), q0, fun e => ?_, fun A B a b c => by_contra fun e => ?_⟩
  · obtain ⟨c, hc⟩ := alg_elem_in_algebra_map_image e
    have : algebraMap κ _ c * aeval y Q = aeval y P := inj (by rw [map_mul, j.commutes]; exact (eq_div_iff q0).1 hc)
    have a0 := congrArg (Polynomial.aeval (0 : κ)) this
    have a1 := congrArg (Polynomial.aeval (1 : κ)) this
    rw [map_mul, AlgHom.commutes] at a0 a1
    rw [e0, e0] at a0
    rw [e1, e1] at a1
    exact hp'.1 (by rw [← a0, ← a1, mul_div_cancel_right₀ _ hp, sub_self])
  · obtain ⟨ρ, U, V, product_triple_homomorphism, hρ⟩ := elim a b c 0 1 (by decide)
    have a' : aeval y A = 0 := (map_eq_zero_iff _ inj).1 (not_not.1 (not_or.1 e).1)
    have b' : aeval y B = 0 := (map_eq_zero_iff _ inj).1 (not_not.1 (not_or.1 e).2)
    have : Polynomial.aeval (y 1) ρ = aeval y U * aeval y A + aeval y V * aeval y B := hρ _ y (by simp [hy, p0, h_nonvanishing_13])
    obtain ⟨c, hc⟩ := alg_elem_in_algebra_map_image (κ := κ) (a := j (y 1)) ⟨ρ, product_triple_homomorphism, by rw [Polynomial.aeval_algHom_apply, this, a', b']; simp⟩
    have := congrArg (·.coeff 1) (inj ((j.commutes c).trans hc))
    exact hp'.2 (by simpa [hy, Polynomial.coeff_C] using this.symm)
theorem intermediate_field_simple_generator (hx : AlgebraicIndependent κ x) {u : Ω} (hu : u ∈ adjoin κ (ratio_in_field x)) (unit_type_decidable : Transcendental κ u)
    (L : IntermediateField κ Ω) (hL : ∀ a ∈ L, a ∈ adjoin κ (ratio_in_field x) ∧ IsAlgebraic κ⟮u⟯ a) : ∃ w ∈ L, L ≤ κ⟮w⟯ := by
  obtain ⟨P, Q, m, hP, hQ, elliptic_curve_axioms, rfl⟩ := element_is_ratio_of_homogeneous_approximation_germ_main hu
  obtain ⟨θ, t1, t2, bound_on_bind_one_pow_height_bound_parameters⟩ := transcendental_ratio_separating_alg_kappa hP hQ (fun e => elliptic_curve_axioms (by simp [e])) fun c e => unit_type_decidable (by
    rw [e, map_mul, mul_div_cancel_right₀ _ elliptic_curve_axioms, aeval_C]; exact isAlgebraic_algebraMap c)
  have := RingHom.ker_isPrime θ
  have n0 : ∀ B : (RingHom.ker θ).primeCompl, aeval x B.1 ≠ 0 := fun B e => B.2 (((map_eq_zero_iff _ hx).1 e).symm ▸ zero_mem _)
  let j : Localization.AtPrime (RingHom.ker θ) →ₐ[κ] Ω :=
    IsLocalization.liftAlgHom (M := (RingHom.ker θ).primeCompl) (f := aeval x) fun B => (n0 B).isUnit
  let e : Localization.AtPrime (RingHom.ker θ) →ₐ[κ] RatFunc κ :=
    IsLocalization.liftAlgHom (M := (RingHom.ker θ).primeCompl) (f := θ) fun B => Ne.isUnit B.2
  have hj : ∀ A B, j (IsLocalization.mk' _ A B) = aeval x A / aeval x B.1 := fun A B =>
    (IsLocalization.lift_mk'_spec _ A _ B).2 (mul_div_cancel₀ _ (n0 B)).symm
  have he : ∀ A B, e (IsLocalization.mk' _ A B) = θ A / θ B.1 := fun A B =>
    (IsLocalization.lift_mk'_spec _ A _ B).2 (mul_div_cancel₀ _ B.2).symm
  have inj : Function.Injective j := (injective_iff_map_eq_zero j).2 fun z hz => by
    obtain ⟨A, B, rfl⟩ := IsLocalization.exists_mk'_eq (RingHom.ker θ).primeCompl z
    rw [(map_eq_zero_iff _ hx).1 ((div_eq_zero_iff.1 ((hj A B).symm.trans hz)).resolve_right (n0 B)), IsLocalization.mk'_zero]
  have term_inv : ∀ z, e z ≠ 0 → (j z)⁻¹ ∈ j.range := fun z hz => by
    obtain ⟨A, B, rfl⟩ := IsLocalization.exists_mk'_eq (RingHom.ker θ).primeCompl z
    exact ⟨IsLocalization.mk' _ B.1 ⟨A, (div_ne_zero_iff.1 (he A B ▸ hz)).1⟩, (hj _ _).trans (by rw [hj, inv_div])⟩
  let S : Subalgebra κ⟮aeval x P / aeval x Q⟯ Ω := ⟨j.range.toSubsemiring, fun a => by
    obtain ⟨r, s, h⟩ := (mem_adjoin_simple_iff κ _).1 a.2
    change a.1 ∈ j.range
    rw [h, ← hj P ⟨Q, t1⟩, Polynomial.aeval_algHom_apply, Polynomial.aeval_algHom_apply, div_eq_mul_inv]
    refine (eq_or_ne s 0).elim (fun e => by simp [e]) fun s0 => mul_mem ⟨_, rfl⟩ (term_inv _ fun z => t2 ⟨s, s0, ?_⟩)
    rwa [← Polynomial.aeval_algHom_apply, he] at z⟩
  have le : L.toSubalgebra ≤ j.range := fun a ha => (eq_or_ne a 0).elim (fun e => e.symm ▸ zero_mem _) fun a0 => by
    obtain ⟨A, B, a1, a2, -, a3, -, a_le_t_minus_invR_times_J_with_Q⟩ := element_is_relatively_prime_ratio (hL a ha).1 a0
    rcases bound_on_bind_one_pow_height_bound_parameters A B a1 a2 a3 with h | h
    · exact inv_inv a ▸ S.inv_mem_of_algebraic (x := ⟨a⁻¹, _, (hj B ⟨A, h⟩).trans (by rw [a_le_t_minus_invR_times_J_with_Q, inv_div])⟩) (hL a ha).2.inv
    · exact ⟨_, (hj A ⟨B, h⟩).trans a_le_t_minus_invR_times_J_with_Q.symm⟩
  let g : L →ₐ[κ] RatFunc κ := (e.comp (AlgEquiv.ofInjective j inj).symm.toAlgHom).comp (Subalgebra.inclusion le)
  have lie_subalgebra_from_embedding := RatFunc.Luroth.eq_adjoin_generator (E := g.fieldRange)
  obtain ⟨w, hw⟩ := lie_subalgebra_from_embedding.ge (mem_adjoin_simple_self κ _)
  refine ⟨w, w.2, fun a ha => ?_⟩
  obtain ⟨r, s, h⟩ := (mem_adjoin_simple_iff κ _).1 (lie_subalgebra_from_embedding.le ⟨⟨a, ha⟩, rfl⟩)
  change g w = _ at hw
  change g _ = _ at h
  rw [← hw, Polynomial.aeval_algHom_apply, Polynomial.aeval_algHom_apply, ← map_div₀] at h
  refine (mem_adjoin_simple_iff κ _).2 ⟨r, s, (congrArg L.val (g.injective h)).trans ?_⟩
  rw [map_div₀, ← Polynomial.aeval_algHom_apply, ← Polynomial.aeval_algHom_apply]; rfl
theorem transcendental_ratio_implies_linear_independent {A B : hermitian_complex_structure κ 2} (h : Transcendental κ (aeval x A / aeval x B)) : LinearIndependent κ ![A, B] := by
  have e_base_sequence : aeval x B ≠ 0 := fun e => h (by rw [e, div_zero]; exact isAlgebraic_zero)
  refine LinearIndependent.pair_symm_iff.1 ((LinearIndependent.pair_iff' fun e => e_base_sequence (by simp [e])).2 fun c e => h ?_)
  rw [← e, map_smul, Algebra.smul_def, mul_div_cancel_right₀ _ e_base_sequence]
  exact isAlgebraic_algebraMap c

omit [IsAlgClosed κ] in
theorem homogenized_coprime_eval_zero_implies_zero {r s : Polynomial κ} (poly_f : r ≠ 0) (s0 : s ≠ 0) (cp : IsRelPrime r s) {e : ℕ} (he : e = max r.natDegree s.natDegree)
    (y : Fin 2 → κ) (hy : ∀ i, eval y (![r.homogenize e, s.homogenize e] i) = 0) : y = 0 := by
  have h0 : eval y (r.homogenize e) = 0 := hy 0
  have h1 : eval y (s.homogenize e) = 0 := hy 1
  by_cases parameter_y_at_least_one : y 1 = 0
  · have k : ∀ p : Polynomial κ, eval y (p.homogenize e) = p.coeff e * y 0 ^ e := fun p => by
      rw [Polynomial.homogenize, map_sum, Finset.sum_eq_single (e, 0) (fun b hb ne => ?_) (by simp)]
      · simp [eval_monomial, Finsupp.prod_fintype]
      · have : b.2 ≠ 0 := fun z => ne (Prod.ext (by simpa [z] using hb) z)
        simp [eval_monomial, Finsupp.prod_fintype, parameter_y_at_least_one, this]
    rw [k] at h0 h1
    have : y 0 ^ e = 0 := (max_choice _ _).elim (fun q => (mul_eq_zero.1 h0).resolve_left ((he.trans q).symm ▸
      Polynomial.leadingCoeff_ne_zero.2 poly_f)) fun q => (mul_eq_zero.1 h1).resolve_left
        ((he.trans q).symm ▸ Polynomial.leadingCoeff_ne_zero.2 s0)
    exact funext (Fin.forall_fin_two.2 ⟨eq_zero_of_pow_eq_zero this, parameter_y_at_least_one⟩)
  · rw [Polynomial.eval_homogenize (by omega) y parameter_y_at_least_one, mul_eq_zero, or_iff_left (pow_ne_zero _ parameter_y_at_least_one)] at h0 h1
    exact absurd (cp (Polynomial.dvd_iff_isRoot.2 h0) (Polynomial.dvd_iff_isRoot.2 h1)) (Polynomial.not_isUnit_X_sub_C _)
theorem pull_power_preserves_transcendental_property {f : homogeneous_injective_system κ 2} (d2 : 2 ≤ f.d) {l : ℕ} (integral_operator_analytic : 0 < l) (hx : AlgebraicIndependent κ x) {A B : hermitian_complex_structure κ 2} (a1 : complex_structure_matrix A)
    (a2 : complex_structure_matrix B) (a3 : A.totalDegree = B.totalDegree) (a_le_t_minus_invR_times_J_with_Q : IsRelPrime A B) (c2 : IsRelPrime ((f.pow l).pull A) ((f.pow l).pull B))
    {w : Ω} (iterated_power_tower_bounded_height_finiteness : Transcendental κ w) (iterate_ack_four_le_ack_six : w = aeval x A / aeval x B) {r s : Polynomial κ}
    (h : aeval x ((f.pow l).pull A) / aeval x ((f.pow l).pull B) = Polynomial.aeval w r / Polynomial.aeval w s) : valuation_span_bounds f := by
  have box_scalar_multiple : B.IsHomogeneous A.totalDegree := a3 ▸ a2.2
  have iterated_double_bound_ackermann_five := (map_ne_zero_iff _ hx).2 a2.1
  have hA := (f.pow l).pull_preserves_irreducibility_and_degree a1
  have pb := (map_ne_zero_iff _ hx).2 ((f.pow l).pull_preserves_irreducibility_and_degree a2).1.1
  have n0 := div_ne_zero_iff.1 (h.symm.trans_ne (div_ne_zero ((map_ne_zero_iff _ hx).2 hA.1.1) pb))
  obtain ⟨r, s, c, cp, rfl, rfl⟩ := UniqueFactorizationMonoid.exists_reduced_factors r (fun e => n0.1 (by simp [e])) s
  simp only [map_mul, mul_ne_zero_iff] at h n0
  rw [mul_div_mul_left _ _ n0.1.1] at h
  obtain ⟨e, he⟩ : ∃ e, e = max r.natDegree s.natDegree := ⟨_, rfl⟩
  have ev : ∀ p : Polynomial κ, p.natDegree ≤ e → aeval x (aeval ![A, B] (p.homogenize e)) = aeval x B ^ e * Polynomial.aeval w p :=
    fun p hp => by
      rw [comp_aeval_apply, ← show _ = Polynomial.aeval w p from Polynomial.aeval_homogenize_of_eq_one hp ![w, 1] rfl,
        ← aeval_smul_homogeneous_valuation_ring_hom_properties_8 (Polynomial.isHomogeneous_homogenize p)]
      exact congrArg (aeval · _) (funext fun i => by fin_cases i <;> simp [iterate_ack_four_le_ack_six, mul_div_cancel₀ _ iterated_double_bound_ackermann_five])
  have nz := homogenized_coprime_eval_zero_implies_zero (fun z => n0.1.2 (by simp [z])) (fun z => n0.2.2 (by simp [z])) cp he
  have hh : ∀ i, (![r.homogenize e, s.homogenize e] i).IsHomogeneous e :=
    Fin.forall_fin_two.2 ⟨r.isHomogeneous_homogenize, s.isHomogeneous_homogenize⟩
  obtain ⟨M, q, -, hq⟩ := nullstellensatz_homogeneous _ e hh nz
  have c1 : IsRelPrime (aeval ![A, B] (r.homogenize e)) (aeval ![A, B] (s.homogenize e)) := fun d d1 d2 => by
    have k : ∀ i, d ∣ ![A, B] i ^ (M + e) := fun i => by
      have := congrArg (aeval ![A, B]) (hq i)
      rw [Fin.sum_univ_two, map_add, map_mul, map_mul, map_pow, aeval_X] at this
      exact this ▸ dvd_add (d1.mul_left _) (d2.mul_left _)
    exact a_le_t_minus_invR_times_J_with_Q.pow (k 0) (k 1)
  have id : (f.pow l).pull A * aeval ![A, B] (s.homogenize e) = aeval ![A, B] (r.homogenize e) * (f.pow l).pull B := hx (by
    rw [map_mul, map_mul, ev _ (by omega), ev _ (by omega)]
    linear_combination aeval x B ^ e * (div_eq_div_iff pb n0.2.2).1 h)
  obtain ⟨v, ratio_le_sum_cross⟩ := associated_of_dvd_dvd (c1.dvd_of_dvd_mul_right (id ▸ dvd_mul_right _ _))
    (c2.dvd_of_dvd_mul_right (id ▸ dvd_mul_right _ _))
  obtain ⟨c, c0, hc⟩ := isUnit_iff_eq_C_of_isReduced.1 v.isUnit
  rw [hc, mul_comm] at ratio_le_sum_cross
  have hB : C c * aeval ![A, B] (s.homogenize e) = (f.pow l).pull B :=
    mul_left_cancel₀ (right_ne_zero_of_mul (ratio_le_sum_cross ▸ hA.1.1)) (by rw [← id, ← ratio_le_sum_cross]; ring)
  have hAB : ∀ i, (![A, B] i).IsHomogeneous A.totalDegree := Fin.forall_fin_two.2 ⟨a1.2, box_scalar_multiple⟩
  have m0 : 0 < A.totalDegree := Nat.pos_of_ne_zero fun z => iterated_power_tower_bounded_height_finiteness (by
    rw [iterate_ack_four_le_ack_six, totalDegree_eq_zero_iff_eq_C.1 z, totalDegree_eq_zero_iff_eq_C.1 (a3.symm.trans z), aeval_C, aeval_C, ← map_div₀]
    exact isAlgebraic_algebraMap _)
  have finset_product_norm_ratio : f.d ^ l = e := Nat.eq_of_mul_eq_mul_left m0 (by
    rw [mul_comm, ← f.pow_degree, ← hA.2]; exact (ratio_le_sum_cross ▸ ((hh 0).aeval _ hAB).C_mul c :).totalDegree hA.1.1)
  have e2 : 2 ≤ e := finset_product_norm_ratio ▸ d2.trans (Nat.le_self_pow integral_operator_analytic.ne' _)
  refine ⟨l, _, ![A, B], ⟨fun i => C c * ![r.homogenize e, s.homogenize e] i, e, by omega, fun i => (hh i).C_mul c,
    fun y hy => nz y fun i => (mul_eq_zero.1 ((map_mul _ _ _).symm.trans (hy i))).resolve_left (by simpa using c0.ne_zero)⟩, integral_operator_analytic, e2, hAB,
    transcendental_ratio_implies_linear_independent (iterate_ack_four_le_ack_six ▸ iterated_power_tower_bounded_height_finiteness), Fin.forall_fin_two.2 ⟨ratio_le_sum_cross.symm.trans ?_, hB.symm.trans ?_⟩⟩ <;>
    exact ((map_mul (aeval ![A, B]) _ _).trans (congrArg (· * _) (aeval_C _ c))).symm

theorem density_implication_main_result : density_implication := fun frobenius_composition κ Ω _ _ _ _ _ _ f d2 l (x : Fin (2 + 1) → Ω) φ u integral_operator_analytic st hu => by
  have hx : AlgebraicIndependent κ x := st.lift.ind
  have hφ : ∀ A, φ (aeval x A) = aeval x ((f.pow l).pull A) := fun A => by
    rw [comp_aeval_apply, homogeneous_injective_system.pull_aeval_commute]; exact congrArg (aeval · A) (funext st.lift.app)
  obtain ⟨w, ⟨period_matrix_col0, period_matrix_col1⟩, hw⟩ := intermediate_field_simple_generator hx hu st.commutator_set (adjoin κ (ratio_in_field x) ⊓ (algebraicClosure κ⟮u⟯ Ω).restrictScalars κ)
    fun a h => ⟨h.1, mem_algebraicClosure_iff.1 h.2⟩
  have iterated_power_tower_bounded_height_finiteness : Transcendental κ w := fun h => st.commutator_set (mem_algebraicClosure_iff.1 (adjoin_simple_le_iff.2
    (mem_algebraicClosure_iff.2 h) (hw ⟨hu, (algebraicClosure κ⟮u⟯ Ω).algebraMap_mem ⟨u, mem_adjoin_simple_self κ u⟩⟩)))
  have kronecker_delta_index : w ≠ 0 := fun e => iterated_power_tower_bounded_height_finiteness (e ▸ isAlgebraic_zero)
  obtain ⟨A, B, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, iterated_double_bound_ackermann_five, iterate_ack_four_le_ack_six⟩ := element_is_relatively_prime_ratio period_matrix_col0 kronecker_delta_index
  have box_scalar_multiple : B.IsHomogeneous A.totalDegree := a3 ▸ a2.2
  have e1 : φ w = aeval x ((f.pow l).pull A) / aeval x ((f.pow l).pull B) := by rw [iterate_ack_four_le_ack_six, map_div₀, hφ, hφ]
  have le : κ⟮u⟯ ≤ ((algebraicClosure κ⟮u⟯ Ω).restrictScalars κ).comap φ :=
    adjoin_simple_le_iff.2 (mem_algebraicClosure_iff.2 st.keep)
  have m1 : φ w ∈ adjoin κ (ratio_in_field x) := by
    rw [e1]; exact aeval_ratio_in_adjoin ((f.pow l).pull_preserves_homogeneity a1.2) ((f.pow l).pull_preserves_homogeneity box_scalar_multiple) (hx.ne_zero 0)
  let ρ : κ⟮u⟯ →+* algebraicClosure κ⟮u⟯ Ω := (φ.toRingHom.comp (algebraMap κ⟮u⟯ Ω)).codRestrict _ fun a => le a.2
  have rho_inv_mul_eq_one : IsAlgebraic (algebraicClosure κ⟮u⟯ Ω) (φ.toRingHom w) :=
    (mem_algebraicClosure_iff.1 period_matrix_col1).ringHom_of_comp_eq ρ φ.toRingHom ρ.injective (RingHom.ext fun _ => rfl)
  obtain ⟨r, s, h⟩ := (mem_adjoin_simple_iff κ _).1 (hw ⟨m1, mem_algebraicClosure_iff.2 (rho_inv_mul_eq_one.restrictScalars κ⟮u⟯)⟩)
  exact pull_power_preserves_transcendental_property d2 integral_operator_analytic hx a1 a2 a3 a_le_t_minus_invR_times_J_with_Q ((frobenius_composition.1 κ 2 (f.pow l)).2 A B a_le_t_minus_invR_times_J_with_Q) iterated_power_tower_bounded_height_finiteness iterate_ack_four_le_ack_six (e1.symm.trans h)

end height_chain_conjectures.approximation_germ_main
