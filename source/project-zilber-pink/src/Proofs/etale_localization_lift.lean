import Proofs.diophantine_field_automorphism
import Proofs.ring_hom_ad_derivation_lift
import Proofs.graded_hopf_algebra_2

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.integral_extension_automorphism.eigenvalue_bound_set
open Matrix IsLocalRing almost_complex_lattice_automorphic.matrix_degree_bounded MvPolynomial

section
variable {A B : Type} [CommRing A] [CommRing B] {p : ℕ} {a b : A}
theorem dvd_map (f : A →+* B) (h : (p : A) ∣ a) : (p : B) ∣ f a := map_natCast f p ▸ map_dvd f h
theorem power_divisibility_implies_divisibility (f : A →+* B) (h : (p : A) ∣ a - b) : (p : B) ∣ f a - f b := map_sub f a b ▸ dvd_map f h
theorem unit_evaluation_implies_divisibility (c : main_structure_valuation_subgroup_factorization p A) (u : IsUnit a) (h : (p : A) ∣ b - a) : IsUnit b := by
  obtain ⟨u, rfl⟩ := u
  have := Ideal.mem_jacobson_bot.1 (IsAdicComplete.le_jacobson_bot _ (Ideal.mem_span_singleton.2 h)) u⁻¹.1
  convert this.mul u.isUnit using 1
  rw [add_mul, mul_assoc, u.inv_mul]; ring
theorem algebra_map_away_etale (r : A) : (algebraMap A (Localization.Away r)).Etale := RingHom.etale_algebraMap.2 (Algebra.Etale.of_isLocalizationAway r)
theorem lift_to_localization_away_valuation_etale_compatibility (etale_eval2_hom_property : noetherian_etale_regular_tuple_property) {n : ℕ} {t : Fin n → A} (g : fast_growing_structure p t) (h : ¬ (p : A) ∣ a) : fast_growing_structure p (algebraMap A (Localization.Away a) ∘ t) := by
  haveI := g.2.1
  have I := (Ideal.Quotient.isDomain_iff_prime _).1 g.2.2
  refine ⟨((etale_eval2_hom_property _ A t g.1).2.2.2.1 _ _).1.2 (algebra_map_away_etale a), IsLocalization.isDomain_localization
    (powers_le_nonZeroDivisors_of_noZeroDivisors fun e => h (e ▸ dvd_zero _)), (Ideal.Quotient.isDomain_iff_prime _).2 ?_⟩
  have := IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers a) (Localization.Away a) _ I
    (Set.disjoint_left.2 fun _ ⟨k, e⟩ m => h (Ideal.mem_span_singleton.1 (I.mem_of_pow_mem k (by subst e; exact m))))
  rwa [Ideal.map_span, Set.image_singleton, map_natCast] at this
variable {A₀ S : Type} [CommRing A₀] [CommRing S] {i : A₀ →+* A} {u : A₀ →+* S} {f : A →+* B} {ψ : S →+* B}
theorem etale_descends_surjective (hi : Function.Surjective i) (c : f.comp i = ψ.comp u) (hu : u.Etale) (hf : f.Etale) : ψ.range.subtype.Etale := by
  let f' : A →+* ψ.range := f.codRestrict _ fun a => by obtain ⟨a, rfl⟩ := hi a; exact ⟨u a, (RingHom.congr_fun c a).symm⟩
  have e : f'.comp i = ψ.rangeRestrict.comp u := RingHom.ext fun a => Subtype.ext (RingHom.congr_fun c a)
  have h1 : f'.FormallyUnramified := .of_comp (f := i) (e ▸ (RingHom.Etale.formallyUnramified u hu).comp (.of_surjective ψ.rangeRestrict_surjective))
  have h2 : f'.FiniteType := .of_comp_finiteType (f := i) (e ▸ RingHom.FiniteType.comp_surjective
    (by algebraize [u]; exact (inferInstance : Algebra.FiniteType A₀ S)) ψ.rangeRestrict_surjective)
  letI := f'.toAlgebra
  letI := f.toAlgebra
  haveI : IsScalarTower A ψ.range B := .of_algebraMap_eq fun _ => rfl
  haveI : Algebra.Etale A B := hf
  haveI : Algebra.FormallyUnramified A ψ.range := h1
  haveI : Algebra.FiniteType A ψ.range := h2
  exact RingHom.etale_algebraMap.2 ⟨.of_restrictScalars (R := A), .of_restrict_scalars_finitePresentation A _ _⟩
theorem etale_subring_minimal (hi : Function.Surjective i) (c : f.comp i = ψ.comp u) (hu : u.Etale) (hf : f.Etale) {w : B} {s : S} (ws : w * ψ s = 1)
    {T : Subring B} (h1 : w ∈ T) (h2 : ∀ a, ψ a ∈ T) (h3 : ∀ T' : Subring B, w ∈ T' → (∀ a, ψ a ∈ T') → T ≤ T') : T.subtype.Etale := by
  let ψ' : Localization.Away s →+* B := IsLocalization.Away.lift s (IsUnit.of_mul_eq_one_right w ws)
  have e : ∀ a, ψ' (algebraMap _ _ a) = ψ a := IsLocalization.Away.lift_eq s _
  have k : ∀ q a (k : ℕ), q * algebraMap _ _ s ^ k = algebraMap _ _ a → ψ' q = ψ a * w ^ k := fun q a k h => by
    rw [← e, ← h, map_mul, map_pow, e, mul_assoc, ← mul_pow, mul_comm (ψ s), ws, one_pow, mul_one]
  obtain rfl : T = ψ'.range := le_antisymm (h3 _ ⟨IsLocalization.Away.invSelf s, by
    simpa using k (IsLocalization.Away.invSelf s) 1 1 (by rw [mul_comm]; simp)⟩ fun a => ⟨_, e a⟩) (by
    rintro _ ⟨q, rfl⟩
    obtain ⟨n, a, h⟩ := IsLocalization.Away.surj s q
    exact k q a n h ▸ mul_mem (h2 a) (pow_mem h1 n))
  exact etale_descends_surjective (u := (algebraMap _ _).comp u) hi (c.trans (RingHom.ext fun a => (e _).symm))
    (RingHom.Etale.stableUnderComposition _ _ hu (algebra_map_away_etale s)) hf
end

section
variable {F : Type} [Field F] {T : Subring F} {a h : F}
theorem inverse_relation_from_unit (m : h ∈ T) (i : IsIntegral T h⁻¹) : h⁻¹ ∈ T := by
  rcases eq_or_ne h 0 with rfl | n
  · simp
  haveI : FaithfulSMul T (integralClosure T F) := (faithfulSMul_iff_algebraMap_injective _ _).2 fun _ _ e => Subtype.ext (congrArg Subtype.val e :)
  obtain ⟨b, e⟩ := ((Algebra.IsIntegral.isLocalHom T (integralClosure T F)).1 ⟨h, m⟩
    (IsUnit.of_mul_eq_one ⟨_, i⟩ (Subtype.ext (mul_inv_cancel₀ n)))).exists_right_inv
  exact inv_eq_of_mul_eq_one_right (congrArg Subtype.val e : h * b = 1) ▸ b.2
theorem cancel_power_in_subring (n : h ≠ 0) (i : h⁻¹ ∈ T) {k : ℕ} (m : h ^ k * a ∈ T) : a ∈ T := by
  have := mul_mem (pow_mem i k) m
  rwa [← mul_assoc, ← mul_pow, inv_mul_cancel₀ n, one_pow, one_mul] at this
theorem algebraic_element_ring_hom [Algebra algebraic_closure_Q_in_C F] {b : T} {q : algebraic_closure_Q_in_C} (e : b.1 = algebraMap _ _ q) {R : Type} [CommRing R] (μ : T →+* R) : IsAlgebraic ℤ (μ b) := by
  have h : IsAlgebraic ℤ q := (isAlgebraic_algHom_iff (algebraMap algebraic_closure_Q_in_C ℂ).toIntAlgHom Subtype.val_injective).1
    ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 (mem_algebraicClosure_iff.1 q.2))
  exact ((isAlgebraic_algHom_iff T.subtype.toIntAlgHom Subtype.val_injective).1
    (show IsAlgebraic ℤ b.1 from e ▸ h.algHom (algebraMap algebraic_closure_Q_in_C F).toIntAlgHom)).algHom μ.toIntAlgHom
end

section
variable {V : ValuationSubring ℂ} {a b : ℂ}
theorem residue_field_alg_closed_valuation_etale_compatibility (V : ValuationSubring ℂ) : IsAlgClosed (ResidueField V) := by
  refine IsAlgClosed.of_exists_root _ fun q monomial_to_poly ir => ?_
  obtain ⟨P, rfl, weight_condition_commute_frobenius, action_end⟩ := Polynomial.lifts_and_degree_eq_and_monic
    ((Polynomial.mem_lifts q).2 (Polynomial.map_surjective _ (residue_surjective (R := V)) q)) monomial_to_poly
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (P.map (algebraMap V ℂ)) (by
    rw [action_end.degree_map, weight_condition_commute_frobenius]; exact (Polynomial.degree_pos_of_irreducible ir).ne')
  rw [Polynomial.IsRoot, Polynomial.eval_map] at hz
  obtain ⟨w, rfl⟩ := (IsIntegrallyClosed.isIntegral_iff (R := V) (K := ℂ)).1 ⟨P, action_end, hz⟩
  rw [Polynomial.eval₂_at_apply] at hz
  exact ⟨residue V w, by rw [Polynomial.eval_map, Polynomial.eval₂_at_apply, show P.eval w = 0 from Subtype.ext hz, map_zero]⟩
theorem residue_zero_iff_valuation_lt_one_etale_ring_hom {a : V} : residue V a = 0 ↔ V.valuation a < 1 := (residue_eq_zero_iff a).trans (V.valuation_lt_one_iff a)
theorem drop_first_variable_ring_hom {a : V} : residue V a ≠ 0 ↔ V.valuation a = 1 := (residue_ne_zero_iff_isUnit a).trans (V.valuation_eq_one_iff a)
theorem v_invariant_under_proj (h : a ∈ V) (h' : b ∈ V) (e : V.valuation (a * b) = 1) : V.valuation a = 1 :=
  le_antisymm ((V.valuation_le_one_iff a).2 h) (by rw [← e, map_mul]; exact mul_le_of_le_one_right' ((V.valuation_le_one_iff b).2 h'))
variable {p : ℕ} {v : transcendental_witness p}
theorem prime_maps_to_zero_residue (v : transcendental_witness p) : (p : ResidueField v.V) = 0 := (map_natCast (residue v.V) p).symm.trans (residue_zero_iff_valuation_lt_one_etale_ring_hom.2 v.lt)
theorem congruent_mod_prime_same_residue {a b : v.V} (h : (p : v.V) ∣ a - b) : residue _ a = residue _ b := by
  have := power_divisibility_implies_divisibility (residue _) h
  rwa [prime_maps_to_zero_residue, zero_dvd_iff, sub_eq_zero] at this
theorem p_mem_E (v : transcendental_witness p) : (p : v.V) ∈ maximalIdeal v.V := (v.V.valuation_lt_one_iff _).2 v.lt
theorem one_plus_maximal_ideal_is_unit (a : V) (h : a ∈ maximalIdeal V) : IsUnit (1 + a) := by
  simpa using isUnit_one_sub_self_of_mem_nonunits (-a) (neg_mem h)
theorem col_dot_symm [hp : Fact p.Prime] {σ : ℂ ≃+* ℂ} {σ' : v.V →+* v.V} (f : v.near_frobenius_condition σ ∨ v.valuation_ring_contraction σ) (e : ∀ x, (σ' x : ℂ) = σ x) : direct_sum_decomposition v.V σ := fun x _ => by
  refine ⟨fun h => by_contra fun n => ?_, fun h => e ⟨x, h⟩ ▸ (σ' _).2⟩
  have x0 : x ≠ 0 := fun u => n (u ▸ zero_mem _)
  have i := (v.V.mem_or_inv_mem x).resolve_left n
  have l : v.V.valuation x⁻¹ < 1 := lt_of_le_of_ne ((v.V.valuation_le_one_iff _).2 i) fun u =>
    n ((v.V.valuation_le_one_iff _).1 (by rw [map_inv₀, inv_eq_one] at u; exact u.le))
  have k : v.V.valuation (σ x⁻¹) < 1 := by
    rcases f with f | f
    · simpa using v.V.valuation.map_add_lt (f _ i) (y := x⁻¹ ^ p) (by rw [map_pow]; exact pow_lt_one₀ zero_le' l hp.out.ne_zero)
    · simpa using v.V.valuation.map_add_lt (f _ i) l
  exact k.ne (v_invariant_under_proj ((v.V.valuation_le_one_iff _).1 k.le) h (by rw [← map_mul σ, inv_mul_cancel₀ x0, map_one, map_one]))
theorem span_implies {K : filtration_structure_filtration_weight_decomposition} (fd : FiniteDimensional ℚ K) (p0 : p ≠ 0) (c : main_structure_valuation_subgroup_factorization p V) (h : ∀ a ∈ K, a ∈ V → ∃ z : ℤ, (a - z) / p ∈ V) {σ : ℂ ≃+* ℂ}
    (d : direct_sum_decomposition V σ) : stabilizer_of_coloring K σ := by
  have p0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 p0
  have k : ∀ n : ℕ, ∀ a ∈ K, a ∈ V → ∃ w : V, σ a - a = p ^ n * w := fun n => by
    induction n with
    | zero => exact fun a m u => ⟨⟨_, sub_mem ((d a (IntermediateField.isAlgebraic_iff.1 (.of_finite ℚ (⟨a, m⟩ : K)))).2 u) u⟩, by simp⟩
    | succ n ih =>
      intro a m u
      obtain ⟨z, w⟩ := h a m u
      obtain ⟨w, e⟩ := ih _ (div_mem (sub_mem m (intCast_mem K z)) (natCast_mem K p)) w
      refine ⟨w, ?_⟩
      rw [map_div₀, map_sub, map_intCast, map_natCast] at e
      rw [pow_succ', mul_assoc, ← e]; field_simp; ring
  have k : ∀ a ∈ K, a ∈ V → σ a = a := fun a m u => by
    obtain ⟨w, e⟩ := k 0 a m u
    have : w = 0 := IsHausdorff.haus c.toIsHausdorff w fun n => by
      obtain ⟨w', e'⟩ := k n a m u
      rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      exact ⟨w', Subtype.ext (by simpa using e.symm.trans e')⟩
    simpa [this, sub_eq_zero] using e
  exact fun a m => (V.mem_or_inv_mem a).elim (k a m) fun u => by simpa using k _ (inv_mem m) u
variable {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {M : ℕ} {i : Fin (C.r 3)} {f g : vec_2 D.n ℝ → ℂ}
theorem constant_relation_holds (c : v.V) : shift_le_out v C M i fun _ => c := ⟨fun _ _ => c.2, fun _ _ _ =>
  ⟨0, MvPolynomial.C c.1, 1, isHomogeneous_C _ _, isHomogeneous_one _ _, by simp, by simp⟩⟩
theorem predicate_closed_under_add_mul (h : shift_le_out v C M i f) (h' : shift_le_out v C M i g) : shift_le_out v C M i (f + g) ∧ shift_le_out v C M i (f * g) := by
  refine ⟨⟨fun y c => add_mem (h.1 y c) (h'.1 y c), fun y m n => ?_⟩, fun y c => mul_mem (h.1 y c) (h'.1 y c), fun y m n => ?_⟩
  all_goals
    obtain ⟨k, P, Q, a, b, c, d⟩ := h.2 y m n
    obtain ⟨k', P', Q', a', b', c', d'⟩ := h'.2 y m n
  · exact ⟨k + k', P * Q' + Q * P', Q * Q', (a.mul b').add (b.mul a'), b.mul b', by simp [c, c'], fun y m n => by
      simp only [Pi.add_apply, map_mul, map_add, ← d y m n, ← d' y m n]; ring⟩
  · exact ⟨k + k', P * P', Q * Q', a.mul a', b.mul b', by simp [c, c'], fun y m n => by
      simp only [Pi.mul_apply, map_mul, ← d y m n, ← d' y m n]; ring⟩
theorem predicate_closed_under_pow (h : shift_le_out v C M i f) (n : ℕ) : shift_le_out v C M i (f ^ n) := by
  induction n with
  | zero => exact constant_relation_holds 1
  | succ n ih => exact pow_succ f n ▸ (predicate_closed_under_add_mul ih h).2
end

section
variable {n l : ℕ}
theorem trace_zero_norm_bound (G : Submonoid (sq_matrix n ℂ)) (k : ℕ) : ∀ M : sq_matrix n ℂ, M ^ 2 ^ k = 0 → (∀ b : ℂ, 1 + b • M ∈ G) → ∀ b : ℂ, ∃ g ∈ G, (1 + b • M) * g = 1 := by
  induction k with
  | zero => exact fun M h _ b => ⟨1, one_mem _, by simp_all⟩
  | succ k ih =>
    intro M h m b
    have e : ∀ b : ℂ, (1 + b • M) * (1 + (-b) • M) = 1 + (-b ^ 2) • M ^ 2 := fun b => by
      simp only [mul_add, add_mul, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, pow_two M]; module
    obtain ⟨g, u, e'⟩ := ih (M ^ 2) (by rwa [← pow_mul, ← pow_succ']) (fun c => by
      obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (-c) two_pos
      have := mul_mem (m b) (m (-b))
      rwa [e, hb, neg_neg] at this) (-b ^ 2)
    exact ⟨_, mul_mem (m (-b)) u, by rw [← mul_assoc, e, e']⟩
theorem multiplicative_map_preserves_nilpotent (H : frobenius_lift_framework.graded_structure n l) {i : Fin n} (h : H.wt i ≠ 0) : ∃ m : ℕ, ad H.L ℂ (Pi.single i 1) ^ m = 0 := by
  have e : ad H.L ℂ (Pi.single i 1) = (H.L.c i).map Int.cast := by simp [ad, Pi.single_apply]
  have k : ∀ m : ℕ, ∀ a b, (ad H.L ℂ (Pi.single i 1) ^ m) a b ≠ 0 → H.wt a - H.wt b = m • H.wt i := fun m => by
    induction m with
    | zero => exact fun a b u => by rw [show a = b from by_contra fun w => u (one_apply_ne w)]; simp
    | succ m ih =>
      intro a b u
      rw [pow_succ', mul_apply] at u
      obtain ⟨c, -, w⟩ := Finset.exists_ne_zero_of_sum_ne_zero u
      rw [H.to_onnf_abbrev i c a (by simpa [e] using left_ne_zero_of_mul w), succ_nsmul, ← ih c b (right_ne_zero_of_mul w)]; abel
  obtain ⟨c, hc⟩ := Function.ne_iff.1 h
  obtain ⟨_, ⟨m, rfl⟩, u⟩ := (Set.infinite_range_of_injective (f := fun m : ℕ => m • H.wt i) fun m m' e => by
    simpa [show H.wt i c ≠ 0 from hc] using congrFun e c).exists_notMem_finite (Set.finite_range fun q : Fin n × Fin n => H.wt q.1 - H.wt q.2)
  exact ⟨m, Matrix.ext fun a b => by_contra fun w => u ⟨(a, b), k m a b w⟩⟩
open algebraic_group_decomposition algebraic_group_decomposition.differential_order in
theorem inverse_in_group {H : frobenius_lift_framework.graded_structure n l} {g : sq_matrix n ℂ} (h : g ∈ G H ⊤ ⊤) : ∃ g' ∈ G H ⊤ ⊤, g * g' = 1 :=
  induction_on_G (P := fun g => ∃ g' ∈ G H ⊤ ⊤, g * g' = 1) (fun u a => ⟨_, torus_in_group_G (mem_torus_iff_diagonal.2 ⟨u⁻¹, fun k => inv_mem (a k), rfl⟩), diagonal_inv u⟩)
    (fun i a b c _ => by
      have e : ∀ c : ℂ, x H i c * x H i (-c) = 1 + (c ^ 4 / 4) • ad H.L ℂ (Pi.single i 1) ^ 4 := fun c => by
        simp only [x, Ring.inverse_eq_inv', mul_add, add_mul, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, pow_succ, pow_zero, mul_assoc]
        module
      obtain ⟨m, hm⟩ := multiplicative_map_preserves_nilpotent H a
      obtain ⟨g, u, e'⟩ := trace_zero_norm_bound (G H ⊤ ⊤) m (ad H.L ℂ (Pi.single i 1) ^ 4) (by
        rw [← pow_mul]; exact pow_eq_zero_of_le (by have := @Nat.lt_two_pow_self m; omega) hm) (fun c => by
          obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq (c * 4) four_pos
          have := mul_mem (root_elem_in_group_G (A := ⊤) (a := d) a b trivial) (root_elem_in_group_G (a := -d) a b trivial)
          rwa [e, hd, mul_div_cancel_right₀ _ (by norm_num)] at this) (c ^ 4 / 4)
      exact ⟨_, mul_mem (root_elem_in_group_G (a := -c) a b trivial) u, by rw [← mul_assoc, e, e']⟩)
    (fun _ _ ⟨_, a, b⟩ ⟨_, c, d⟩ => ⟨_, mul_mem c a, product_of_inverses b d⟩) h
variable {A B B' : Type} [CommRing A] [CommRing B] [CommRing B'] {s : CoefficientData}
theorem transfer_residue_etale_existence (h : evaluation_subspace.submodule_extension_structure s B) (ψ : B →+* B') : evaluation_subspace.submodule_extension_structure s B' := ⟨map_ofNat ψ 2 ▸ h.1.map ψ, by
  have := h.2.map ψ
  rwa [RingHom.map_det, show ψ.mapMatrix (transpose_relation s.L B) = transpose_relation s.L B' from Matrix.ext fun _ _ => map_intCast ψ _] at this⟩
theorem derivation_extension_composed {P : evaluation_subspace.subspace_data_structure A s.N n} {φ : A →+* B} {g d a} (h : evaluation_subspace.differential_matrix_data P φ g d a) (ψ : B →+* B') {d' : Derivation ℤ B' B'}
    (e : ∀ r, d' (ψ r) = ψ (d r)) : evaluation_subspace.differential_matrix_data P (ψ.comp φ) (g.map ψ) d' (ψ ∘ a) := ⟨fun x => by
  rw [RingHom.comp_apply, e, h.1 x, map_sum]; simp only [map_mul, RingHom.comp_apply, e], by
  rw [← evaluation_subspace.ad_map_ring_hom_frame_derivation_lift_2, ← Matrix.map_mul, ← h.2, show P.derivation_image (ψ.comp φ) d' = (P.derivation_image φ d).map ψ from Matrix.ext fun _ _ => by
    simp [evaluation_subspace.subspace_data_structure.derivation_image, Matrix.sum_apply, e], ← Matrix.map_mul]
  exact Matrix.ext fun _ _ => by simp only [Matrix.add_apply, Matrix.map_apply, e, map_add]⟩
end

end almost_complex_lattice_automorphic.integral_extension_automorphism.eigenvalue_bound_set
