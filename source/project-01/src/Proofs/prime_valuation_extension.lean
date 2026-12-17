import Proofs.cone_separation_decomposition
set_option autoImplicit false

noncomputable section
namespace analytic_box_measure_dynamics.prime_ideal_valuation_extension
open MvPolynomial analytic_box_measure_dynamics.A

theorem minimal_prime_containing_variety {ι : Type} [Fintype ι] (T : Set (ι → ℂ)) {w : Ideal (place_type_measure_minkowski_constructions ι)} (hw : w.IsPrime) (h : ∀ P, (∀ y ∈ T, eval y P = 0) → P ∈ w) :
    ∃ q ≤ w, q.IsPrime ∧ (∀ P, (∀ y ∈ T, eval y P = 0) → P ∈ q) ∧ (∀ g ∉ q, ∃ y ∈ T, y ∈ zero_set_of_ideal q ∧ eval y g ≠ 0) ∧
      ∀ q' ≤ q, q'.IsPrime → (∀ P, (∀ y ∈ T, eval y P = 0) → P ∈ q') → q ≤ q' := by
  classical
  obtain ⟨I, hI⟩ : ∃ I : Ideal (place_type_measure_minkowski_constructions ι), ∀ P, P ∈ I ↔ ∀ y ∈ T, eval y P = 0 :=
    ⟨⨅ y ∈ T, RingHom.ker (eval y), fun P => by simp only [Ideal.mem_iInf, RingHom.mem_ker]⟩
  obtain ⟨q, hq, h_perturbation⟩ := Ideal.exists_minimalPrimes_le (I := I) (J := w) fun P m => h P ((hI P).1 m)
  have fin := Ideal.finite_minimalPrimes_of_isNoetherianRing _ I
  obtain ⟨a, a1, a2⟩ := SetLike.not_le_iff_exists.1 (mt (hq.1.1.inf_le' (s := fin.toFinset.erase q) (f := id)).1 (by
    rintro ⟨q', m, le⟩
    obtain ⟨m1, rho_inv_mul_eq_one⟩ := Finset.mem_erase.1 m
    exact m1 (le_antisymm le (hq.2 (fin.mem_toFinset.1 rho_inv_mul_eq_one).1 le))))
  refine ⟨q, h_perturbation, hq.1.1, fun P m => hq.1.2 ((hI P).2 m), fun g g_at_base => ?_, fun q' le p m => hq.2 ⟨p, fun P n => m P ((hI P).1 n)⟩ le⟩
  by_contra hn
  refine (hq.1.1.mem_or_mem (hq.1.2 ((hI (g * a)).2 fun y hy => ?_))).elim g_at_base a2
  have := RingHom.ker_isPrime (eval y : place_type_measure_minkowski_constructions ι →+* ℂ)
  obtain ⟨q', m, le⟩ := Ideal.exists_minimalPrimes_le (I := I) (J := RingHom.ker (eval y)) fun P m => (hI P).1 m y hy
  rw [map_mul, mul_eq_zero]
  by_cases e : q' = q
  · exact .inl (by_contra fun n => hn ⟨y, hy, fun P m => le (e ▸ m), n⟩)
  · exact .inr (le ((Finset.inf_le (f := id) (Finset.mem_erase.2 ⟨e, fin.mem_toFinset.2 m⟩) : _ ≤ q') a1))

theorem valuation_ring_homomorphism_extension_prime_ideal_valuation_extension (prime_ideal_axiom_properties_hold : A.axiom_prime_ideal_properties) (core : V.parametric_bounded_length) : finite_cover_structure.prime_filter_and_cone_decomposition_cone_separation_and_decomposition := by
  refine ⟨fun ι _ T w hw h => ?_, fun N T cn x hx x0 => ?_⟩
  · obtain ⟨q, a, b, c, d, -⟩ := minimal_prime_containing_variety T hw h
    exact ⟨q, a, b, c, (((prime_ideal_axiom_properties_hold ι q).1 b).2.2 T).2.2 d⟩
  obtain ⟨q, a, b, c, d, extended_model⟩ := minimal_prime_containing_variety T (RingHom.ker_isPrime (eval x)) hx
  have sc : ∀ (s : ℂ) (y : Fin (N + 1) → ℂ) (P : place_type_measure_minkowski_constructions (Fin (N + 1))), eval y (bind₁ (fun i => C s * X i) P) = eval (s • y) P := fun s y P =>
    (aeval_bind₁ y _ P).trans (congrArg (fun z => aeval z P) (funext fun i => by simp))
  obtain ⟨Q, product_manifold_block_decomposition, matrix_auxiliary_linear_relation_existence⟩ := core _ Unit (fun _ => ()) q b
  have h_extended_model_3 := extended_model Q (fun P m => by simpa using (matrix_auxiliary_linear_relation_existence P).1 m (fun _ => 1) fun _ => one_ne_zero) product_manifold_block_decomposition fun P m =>
    (matrix_auxiliary_linear_relation_existence P).2 fun s s0 => c _ fun y hy => (sc _ y P).trans (m _ (cn y hy _ (s0 _)))
  obtain ⟨i, hi⟩ := Function.ne_iff.1 x0
  have key : ∀ A, (∀ y ∈ T ∩ {y | y ≠ 0 ∧ ∀ P ∈ q, eval y P = 0}, eval y A = 0) → A ∈ q := fun A hA => by_contra fun n => by
    obtain ⟨y, parameter_y_at_least_one, y2, h_zero_set_cover⟩ := d (A * X i) fun m => (b.mem_or_mem m).elim n fun m => hi ((eval_X i).symm.trans (a m))
    rw [map_mul, eval_X, mul_ne_zero_iff] at h_zero_set_cover
    exact h_zero_set_cover.1 (hA y ⟨parameter_y_at_least_one, fun e => h_zero_set_cover.2 (congrFun e i), y2⟩)
  exact ⟨{y | y ≠ 0 ∧ ∀ P ∈ q, eval y P = 0}, ⟨⟨⟨q, rfl⟩, ⟨x, x0, a⟩, fun A B h => (b.mem_or_mem (key _ fun y m => h y m.2)).imp
    (fun m y n => n.2 _ m) fun m y n => n.2 _ m⟩, fun y m s s0 => ⟨smul_ne_zero s0 m.1, fun P n =>
      (sc s y P).symm.trans (m.2 _ ((matrix_auxiliary_linear_relation_existence P).1 (h_extended_model_3 n) (fun _ => s) fun _ => s0))⟩⟩, ⟨x0, a⟩, fun y m P n => m.2 P (c P n), fun A h y m => m.2 A (key A h)⟩

end analytic_box_measure_dynamics.prime_ideal_valuation_extension
