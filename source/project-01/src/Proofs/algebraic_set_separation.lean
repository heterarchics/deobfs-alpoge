import Proofs.ideal_rank_axioms

set_option autoImplicit false
namespace analytic_box_measure_dynamics.algebraic_set_evaluation
open MvPolynomial Filter Topology analytic_box_measure_dynamics.A

theorem of_target {R : Type} [CommRing R] {C : Set (PrimeSpectrum R)} (h : IsConstructible C) (q : PrimeSpectrum R) :
    ∃ r ∉ q.asIdeal, ∀ m : PrimeSpectrum R, q ≤ m → r ∉ m.asIdeal → (m ∈ C ↔ q ∈ C) := by
  induction h using IsConstructible.empty_union_induction with
  | open_retrocompact U hU _ =>
    have eval_composed_with_w_nonzero : ∀ m, q ≤ m → m ∈ U → q ∈ U := fun m le hm => ((PrimeSpectrum.le_iff_specializes q m).1 le).mem_open hU hm
    by_cases c : q ∈ U
    · obtain ⟨_, ⟨r, rfl⟩, hr, sub⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open c hU
      exact ⟨r, hr, fun m _ hm => iff_of_true (sub hm) c⟩
    · exact ⟨1, (Ideal.ne_top_iff_one _).1 q.2.ne_top, fun m le _ => iff_of_false (fun hm => c (eval_composed_with_w_nonzero m le hm)) c⟩
  | union s _ t _ hs ht =>
    obtain ⟨r, poly_f, hs⟩ := hs
    obtain ⟨r', rho_preserves_integral_subring, ht⟩ := ht
    exact ⟨r * r', fun h => (q.2.mem_or_mem h).elim poly_f rho_preserves_integral_subring, fun m le hm =>
      or_congr (hs m le fun h => hm (Ideal.mul_mem_right _ _ h)) (ht m le fun h => hm (Ideal.mul_mem_left _ _ h))⟩
  | compl s _ hs => exact hs.imp fun r h => ⟨h.1, fun m le hm => not_congr (h.2 m le hm)⟩

variable {ι κ Ω : Type} [Field Ω] [Algebra ℂ Ω]
theorem mem_kernel_iff_aeval_zero {y : ι → Ω} {P : place_type_measure_minkowski_constructions ι} : P ∈ reduction_valuation_roth.witt_ideal ℂ y ↔ aeval y P = 0 := Iff.rfl
theorem height_one_ideal (y : ι → Ω) : (reduction_valuation_roth.witt_ideal ℂ y).IsPrime := RingHom.ker_isPrime (aeval y : place_type_measure_minkowski_constructions ι →ₐ[ℂ] Ω)
theorem ring_hom_commutes_with_aeval_auxiliary_constructions (x : ι → ℂ) (P : place_type_measure_minkowski_constructions ι) : aeval x P = eval x P := by rw [← coe_aeval_eq_eval]; rfl

theorem mapped_sub (prime_ideal_axiom_properties_hold : axiom_prime_ideal_properties) [Fintype ι] [Fintype κ] (y : ι → Ω) (θ : κ → place_type_measure_minkowski_constructions ι) : ∃ r ∉ reduction_valuation_roth.witt_ideal ℂ fun k => aeval y (θ k), ∀ s ∈ zero_set_of_ideal (reduction_valuation_roth.witt_ideal ℂ fun k => aeval y (θ k)),
    eval s r ≠ 0 → ∃ x ∈ zero_set_of_ideal (reduction_valuation_roth.witt_ideal ℂ y), ev θ x = s := by
  have amf_construction : (bind₁ θ : place_type_measure_minkowski_constructions κ →ₐ[ℂ] place_type_measure_minkowski_constructions ι).toRingHom.FiniteType := RingHom.FiniteType.of_comp_finiteType (f := algebraMap ℂ (place_type_measure_minkowski_constructions κ)) (by
    rw [AlgHom.toRingHom_eq_coe, AlgHom.comp_algebraMap]; exact RingHom.finiteType_algebraMap.2 inferInstance)
  have mv_poly_zero_coeff : IsConstructible (PrimeSpectrum.zeroLocus (reduction_valuation_roth.witt_ideal ℂ y : Set (place_type_measure_minkowski_constructions ι))) := by
    rw [← isConstructible_compl]
    exact IsRetrocompact.isConstructible (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl fun _ _ _ =>
      TopologicalSpace.NoetherianSpace.isCompact _
  obtain ⟨r, poly_f, h⟩ := of_target (PrimeSpectrum.isConstructible_comap_image (RingHom.FinitePresentation.of_finiteType.1 amf_construction) mv_poly_zero_coeff) ⟨_, height_one_ideal fun k => aeval y (θ k)⟩
  refine ⟨r, poly_f, fun s hs hr => ?_⟩
  obtain ⟨P, hP, e⟩ := (h ⟨_, height_one_ideal s⟩ hs fun c => hr ((ring_hom_commutes_with_aeval_auxiliary_constructions s r).symm.trans c)).2 ⟨⟨_, height_one_ideal y⟩, fun _ h => h, PrimeSpectrum.ext (Ideal.ext fun Q => by
    show aeval y (bind₁ θ Q) = 0 ↔ aeval _ Q = 0
    rw [aeval_bind₁])⟩
  obtain ⟨x, hx⟩ : ∃ x, x ∈ zero_set_of_ideal P.asIdeal := by_contra fun c =>
    (Ideal.ne_top_iff_one _).1 P.2.ne_top (((prime_ideal_axiom_properties_hold ι _).1 P.2).2.1 1 fun x hx => absurd ⟨x, hx⟩ c)
  refine ⟨x, fun Q hQ => hx (hP hQ), funext fun k => ?_⟩
  have m : X k - C (s k) ∈ (PrimeSpectrum.comap (bind₁ θ : place_type_measure_minkowski_constructions κ →ₐ[ℂ] place_type_measure_minkowski_constructions ι).toRingHom P).asIdeal := by
    rw [e]; exact mem_kernel_iff_aeval_zero.2 (by simp)
  have : aeval x (bind₁ θ (X k - C (s k))) = 0 := hx m
  simpa [ev, ring_hom_commutes_with_aeval_auxiliary_constructions, sub_eq_zero] using this

theorem clear (a : κ → place_type_measure_minkowski_constructions ι) (g : place_type_measure_minkowski_constructions ι) (P : place_type_measure_minkowski_constructions κ) : ∃ (N : ℕ) (Q : place_type_measure_minkowski_constructions ι), ∀ (L : Type) [Field L] [Algebra ℂ L] (x : ι → L), aeval x g ≠ 0 →
    aeval x Q = aeval x g ^ N * aeval (fun k => aeval x (a k) / aeval x g) P := by
  induction P using MvPolynomial.induction_on with
  | C c => exact ⟨0, C c, fun _ _ _ _ _ => by simp⟩
  | add p q hp hq =>
    obtain ⟨N, Q, h⟩ := hp
    obtain ⟨N', Q', h'⟩ := hq
    exact ⟨N + N', Q * g ^ N' + g ^ N * Q', fun L _ _ x hx => by simp only [map_add, map_mul, map_pow, h L x hx, h' L x hx]; ring⟩
  | mul_X p k hp =>
    obtain ⟨N, Q, h⟩ := hp
    exact ⟨N + 1, Q * a k, fun L _ _ x hx => by simp only [map_mul, h L x hx, aeval_X]; field_simp; ring⟩

theorem affine_set (prime_ideal_axiom_properties_hold : axiom_prime_ideal_properties) : filter_map_eval_ratio := by
  intro ι κ Ω _ _ _ _ y a g g_at_base
  obtain ⟨nb, -, mp⟩ := (prime_ideal_axiom_properties_hold ι _).1 (height_one_ideal y)
  obtain ⟨-, -, split_matrix_action⟩ := (prime_ideal_axiom_properties_hold κ _).1 (height_one_ideal fun k => aeval y (a k) / aeval y g)
  have integer_valued_index_function : ∀ x : ι → ℂ, (eval x g)⁻¹ • ev a x = fun k => aeval x (a k) / aeval x g := fun x => funext fun k => by
    simp only [ring_hom_commutes_with_aeval_auxiliary_constructions, ev, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
  refine ⟨nb, Filter.ext fun S => ?_⟩
  rw [mem_map, (mp _).1, (split_matrix_action _).1]
  constructor
  · rintro ⟨h, h0, hS⟩
    have h1 : aeval y h ≠ 0 := h0
    have e : ∀ (L : Type) [Field L] [Algebra ℂ L] (x : Option ι → L) (P : place_type_measure_minkowski_constructions ι), aeval x (rename some P) = aeval (x ∘ some) P :=
      fun _ _ _ _ _ => aeval_rename _ _ _
    obtain ⟨r, poly_f, hr⟩ := mapped_sub prime_ideal_axiom_properties_hold (fun o : Option ι => o.elim (aeval y (g * h))⁻¹ y) fun k => rename some (a k * h) * X none
    have q : (fun k => aeval (fun o : Option ι => o.elim (aeval y (g * h))⁻¹ y) (rename some (a k * h) * X none)) =
        fun k => aeval y (a k) / aeval y g := funext fun k => by
      rw [map_mul, e, aeval_X]
      show aeval y (a k * h) * (aeval y (g * h))⁻¹ = _
      simp only [map_mul]; field_simp
    rw [q] at poly_f hr
    refine ⟨r, poly_f, fun s hs hs' => ?_⟩
    obtain ⟨x, hx, rfl⟩ := hr s hs hs'
    have u : aeval x (rename some (g * h) * X none - 1) = 0 := hx (mem_kernel_iff_aeval_zero.2 (by
      rw [map_sub, map_mul, e, aeval_X, map_one]
      exact sub_eq_zero.2 (mul_inv_cancel₀ (by rw [map_mul]; exact mul_ne_zero g_at_base h1))))
    rw [map_sub, map_mul, e, aeval_X, map_one, map_mul, sub_eq_zero] at u
    have u1 := left_ne_zero_of_mul (left_ne_zero_of_mul_eq_one u)
    have := hS (x ∘ some) (fun P hP => (e ℂ x P).symm.trans (hx (mem_kernel_iff_aeval_zero.2 ((e Ω _ P).trans hP))))
      (by rw [← ring_hom_commutes_with_aeval_auxiliary_constructions]; exact right_ne_zero_of_mul (left_ne_zero_of_mul_eq_one u))
    rw [Set.mem_preimage, integer_valued_index_function] at this
    convert this using 2 with k
    rw [ev, ← ring_hom_commutes_with_aeval_auxiliary_constructions, map_mul, e, aeval_X, map_mul, eq_div_iff u1]
    linear_combination aeval (x ∘ some) (a k) * u
  · rintro ⟨h, h0, hS⟩
    obtain ⟨N, Q, hQ⟩ := clear a g h
    refine ⟨g * Q, fun c => ?_, fun x hx hx' => ?_⟩
    · rw [mem_kernel_iff_aeval_zero, map_mul, hQ Ω y g_at_base] at c
      exact mul_ne_zero g_at_base (mul_ne_zero (pow_ne_zero _ g_at_base) h0) c
    rw [← ring_hom_commutes_with_aeval_auxiliary_constructions, map_mul] at hx'
    have nested_aeval_evaluation_map := left_ne_zero_of_mul hx'
    rw [Set.mem_preimage, integer_valued_index_function]
    refine hS _ (fun P hP => ?_) (by rw [← ring_hom_commutes_with_aeval_auxiliary_constructions]; exact right_ne_zero_of_mul ((hQ ℂ x nested_aeval_evaluation_map).symm.trans_ne (right_ne_zero_of_mul hx')))
    obtain ⟨N', Q', hQ'⟩ := clear a g P
    have : aeval x Q' = 0 := hx (mem_kernel_iff_aeval_zero.2 (by rw [hQ' Ω y g_at_base, mem_kernel_iff_aeval_zero.1 hP, mul_zero]))
    exact (mul_eq_zero.1 ((hQ' ℂ x nested_aeval_evaluation_map).symm.trans this)).resolve_left (pow_ne_zero _ nested_aeval_evaluation_map)

end analytic_box_measure_dynamics.algebraic_set_evaluation
