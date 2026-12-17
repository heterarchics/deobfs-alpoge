module
public import Proofs.counting_bound_height

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.diophantine_counting_height_bounds.number_field_p_adic_transfer
open NumberField Height Real Module Polynomial IntermediateField bounded_height_framework.V.algebraic_independence_bounding valuation_height_bounds_4.heights_valuations_kahler

namespace field_extension_evaluation_tools

section Field
variable {k K : Type} [Field k] [Field K] [Algebra k K]

abbrev localization_lift_to_adjoin (t : K) : k[X] →+* k⟮t⟯ := (aeval (AdjoinSimple.gen k t)).toRingHom

theorem adjoin_simple_eval_compat (t : K) :
    (algebraMap k⟮t⟯ K).comp (localization_lift_to_adjoin t) = (aeval t : k[X] →ₐ[k] K).toRingHom := by
  refine Polynomial.ringHom_ext (fun c => ?_) ?_ <;> simp [localization_lift_to_adjoin]

theorem localization_lift_injective {t : K} (ht : Transcendental k t) : Function.Injective (localization_lift_to_adjoin (k := k) t) := by
  intro a b hab
  have h := congrArg (algebraMap k⟮t⟯ K) hab
  rw [← RingHom.comp_apply, ← RingHom.comp_apply, adjoin_simple_eval_compat] at h
  exact (transcendental_iff_injective.mp ht) h

theorem eval_map_eval2_identity (t y : K) (G : k[X][X]) :
    aeval y (G.map (localization_lift_to_adjoin t)) = G.eval₂ (aeval t : k[X] →ₐ[k] K).toRingHom y := by
  rw [aeval_def, eval₂_map, adjoin_simple_eval_compat]

theorem irreducible_map_equiv_rational_function {t : K} (ht : Transcendental k t) (G : k[X][X]) :
    Irreducible (G.map (localization_lift_to_adjoin t)) ↔ Irreducible (G.map (algebraMap k[X] (RatFunc k))) := by
  have h : G.map (localization_lift_to_adjoin t) =
      mapEquiv (RatFunc.algEquivOfTranscendental t ht).toRingEquiv (G.map (algebraMap k[X] (RatFunc k))) := by
    rw [mapEquiv_apply, Polynomial.map_map]
    congr 1
    refine RingHom.ext fun g => ?_
    simp [localization_lift_to_adjoin]
  rw [h]
  exact MulEquiv.irreducible_iff (mapEquiv (RatFunc.algEquivOfTranscendental t ht).toRingEquiv).toMulEquiv

theorem finrank_equals_minpoly_degree {t y : K} (htop : k⟮t, y⟯ = ⊤) (hy : IsIntegral k⟮t⟯ y) :
    finrank k⟮t⟯ K = (minpoly k⟮t⟯ y).natDegree := by
  have h : k⟮t⟯⟮y⟯ = ⊤ := by
    apply IntermediateField.restrictScalars_injective k
    rw [IntermediateField.adjoin_simple_adjoin_simple, IntermediateField.restrictScalars_top, htop]
  rw [← IntermediateField.adjoin.finrank hy, h, IntermediateField.finrank_top']

end Field

variable {K : Type} [Field K] [Algebra ℚ K]

theorem primitive_polynomial_irreducible {G : ℚ[X][X]} {t y : K} (hM : entropy_axioms_full G t y) (hG : G.IsPrimitive) :
    Irreducible G := by
  rw [hG.irreducible_iff_irreducible_map_fraction_map (K := RatFunc ℚ),
    ← irreducible_map_equiv_rational_function hM.transcendental]
  have hn : 0 < finrank ℚ⟮t⟯ K := hM.natDegree_eq ▸ hM.natDegree_pos
  have : FiniteDimensional ℚ⟮t⟯ K := Module.finite_of_finrank_pos hn
  have hyi : IsIntegral ℚ⟮t⟯ y := IsIntegral.of_finite ℚ⟮t⟯ y
  have bounded_integral_power_and_root : aeval y (G.map (localization_lift_to_adjoin t)) = 0 := by rw [eval_map_eval2_identity]; exact hM.root
  obtain ⟨r, hr⟩ := minpoly.dvd ℚ⟮t⟯ y bounded_integral_power_and_root
  have total_coeff_degree : (G.map (localization_lift_to_adjoin t)).natDegree = (minpoly ℚ⟮t⟯ y).natDegree := by
    rw [natDegree_map_eq_of_injective (localization_lift_injective hM.transcendental), hM.natDegree_eq,
      finrank_equals_minpoly_degree hM.adjoin_eq hyi]
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hr
    rw [hr, natDegree_zero] at total_coeff_degree
    exact (minpoly.natDegree_pos hyi).ne' total_coeff_degree.symm
  have hr1 : r.natDegree = 0 := by
    have h := natDegree_mul (minpoly.ne_zero hyi) hr0
    rw [← hr, total_coeff_degree] at h
    omega
  have hu : IsUnit r := by
    rw [Polynomial.isUnit_iff_degree_eq_zero, degree_eq_natDegree hr0, hr1]; rfl
  rw [hr]
  exact (irreducible_mul_isUnit hu).mpr (minpoly.irreducible hyi)

theorem monic_irreducible_degree_equals_finrank {G : ℚ[X][X]} {t y : K} (ht : Transcendental ℚ t) (htop : ℚ⟮t, y⟯ = ⊤)
    (hmo : G.Monic) (hG : Irreducible G) (bounded_integral_power_and_root : G.eval₂ (aeval t : ℚ[X] →ₐ[ℚ] K).toRingHom y = 0) :
    G.natDegree = finrank ℚ⟮t⟯ K := by
  have hirr : Irreducible (G.map (localization_lift_to_adjoin t)) := (irreducible_map_equiv_rational_function ht G).mpr
    ((hmo.isPrimitive.irreducible_iff_irreducible_map_fraction_map).mp hG)
  have map_localization := hmo.map (localization_lift_to_adjoin t)
  have hr : aeval y (G.map (localization_lift_to_adjoin t)) = 0 := by rw [eval_map_eval2_identity]; exact bounded_integral_power_and_root
  have hyi : IsIntegral ℚ⟮t⟯ y := ⟨_, map_localization, by rwa [aeval_def] at hr⟩
  rw [finrank_equals_minpoly_degree htop hyi, ← minpoly.eq_of_irreducible_of_monic hirr hr map_localization,
    natDegree_map_eq_of_injective (localization_lift_injective ht)]

abbrev taylor_shift_poly (c : ℚ) : ℚ[X][X] := C X + C (C c) * X

def eval_succ_poly (c : ℚ) : ℚ[X][X] →+* ℚ[X][X] := eval₂RingHom (eval₂RingHom (C.comp C) (taylor_shift_poly c)) X

theorem taylor_shift_eval2_general {S : Type} [CommRing S] (f : ℚ[X] →+* S) (y : S) (c : ℚ) (P : ℚ[X][X]) :
    (eval_succ_poly c P).eval₂ f y = P.eval₂ (eval₂RingHom (f.comp C) (f X + f (C c) * y)) y := by
  have h : (eval₂RingHom f y).comp (eval_succ_poly c) = eval₂RingHom (eval₂RingHom (f.comp C) (f X + f (C c) * y)) y := by
    ext <;> simp [eval_succ_poly]
  exact congrArg (fun φ : ℚ[X][X] →+* S => φ P) h

theorem taylor_shift_eval_eval (c u v : ℚ) (P : ℚ[X][X]) : (eval_succ_poly c P).evalEval u v = P.evalEval (u + c * v) v := by
  rw [← eval₂_evalRingHom, ← eval₂_evalRingHom, taylor_shift_eval2_general]
  have h : eval₂RingHom ((evalRingHom u).comp C) ((evalRingHom u) X + (evalRingHom u) (C c) * v) =
      evalRingHom (u + c * v) := by
    ext <;> simp
  rw [h]

theorem taylor_shift_aeval (c : ℚ) (t y : K) (P : ℚ[X][X]) :
    (eval_succ_poly c P).eval₂ (aeval t : ℚ[X] →ₐ[ℚ] K).toRingHom y =
      P.eval₂ (aeval (t + algebraMap ℚ K c * y) : ℚ[X] →ₐ[ℚ] K).toRingHom y := by
  rw [taylor_shift_eval2_general]
  have h : eval₂RingHom ((aeval t : ℚ[X] →ₐ[ℚ] K).toRingHom.comp C)
      ((aeval t : ℚ[X] →ₐ[ℚ] K).toRingHom X + (aeval t : ℚ[X] →ₐ[ℚ] K).toRingHom (C c) * y) =
      (aeval (t + algebraMap ℚ K c * y) : ℚ[X] →ₐ[ℚ] K).toRingHom := by
    ext <;> simp
  rw [h]

theorem taylor_shift_involution (c : ℚ) (P : ℚ[X][X]) : eval_succ_poly (-c) (eval_succ_poly c P) = P := by
  have h : (eval_succ_poly (-c)).comp (eval_succ_poly c) = RingHom.id _ := by
    ext <;> simp [eval_succ_poly]
  exact congrArg (fun φ : ℚ[X][X] →+* ℚ[X][X] => φ P) h

def bideg_le (Q : ℚ[X][X]) (m : ℕ) : Prop := ∀ i j, (Q.coeff i).coeff j ≠ 0 → i + j ≤ m

namespace bideg_le

theorem mono {Q : ℚ[X][X]} {m m' : ℕ} (h : bideg_le Q m) (hm : m ≤ m') : bideg_le Q m' :=
  fun i j hij => (h i j hij).trans hm

theorem zero_2 (m : ℕ) : bideg_le 0 m := fun i j h => by simp at h

theorem add {Q R : ℚ[X][X]} {m : ℕ} (hQ : bideg_le Q m) (hR : bideg_le R m) : bideg_le (Q + R) m := by
  intro i j h
  rw [coeff_add, coeff_add] at h
  by_cases hq : (Q.coeff i).coeff j = 0
  · rw [hq, zero_add] at h; exact hR i j h
  · exact hQ i j hq

theorem finsum_x {ι : Type} (s : Finset ι) (f : ι → ℚ[X][X]) {m : ℕ} (h : ∀ a ∈ s, bideg_le (f a) m) :
    bideg_le (∑ a ∈ s, f a) m := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero_2 m
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

theorem mul {Q R : ℚ[X][X]} {a b : ℕ} (hQ : bideg_le Q a) (hR : bideg_le R b) : bideg_le (Q * R) (a + b) := by
  intro i j h
  rw [coeff_mul, finsetSum_coeff] at h
  obtain ⟨⟨k, l⟩, exists_compatible_beta, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [coeff_mul] at h1
  obtain ⟨⟨k', l'⟩, kl_lower_bound, h2⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
  have h3 := hQ k k' (left_ne_zero_of_mul h2)
  have h4 := hR l l' (right_ne_zero_of_mul h2)
  have e1 := Finset.HasAntidiagonal.mem_antidiagonal.mp exists_compatible_beta
  have e2 := Finset.HasAntidiagonal.mem_antidiagonal.mp kl_lower_bound
  simp only at e1 e2 h3 h4
  omega

theorem const (q : ℚ) : bideg_le (C (C q)) 0 := by
  intro i j h
  rcases i with _ | i
  · rcases j with _ | j
    · exact le_rfl
    · simp [coeff_C] at h
  · simp at h

theorem pow {Q : ℚ[X][X]} {a : ℕ} (hQ : bideg_le Q a) (j : ℕ) : bideg_le (Q ^ j) (j * a) := by
  induction j with
  | zero => rw [pow_zero, zero_mul]; simpa using const 1
  | succ j ih => rw [pow_succ, Nat.succ_mul]; exact ih.mul hQ

theorem bideg_le_X_pow (i : ℕ) : bideg_le (X ^ i) i := by
  intro k j h
  by_cases hk : k = i
  · subst hk
    rcases j with _ | j
    · exact le_rfl
    · simp [coeff_X_pow, coeff_one] at h
  · simp [coeff_X_pow, hk] at h

theorem taylor_shift_poly (c : ℚ) : bideg_le (taylor_shift_poly c) 1 := by
  intro i j h
  rcases i with _ | _ | i
  · have : j = 1 := by
      by_contra hj
      simp [field_extension_evaluation_tools.taylor_shift_poly, coeff_X, Ne.symm hj] at h
    omega
  · have : j = 0 := by
      by_contra hj
      simp [field_extension_evaluation_tools.taylor_shift_poly, coeff_C, hj] at h
    omega
  · simp [field_extension_evaluation_tools.taylor_shift_poly] at h

theorem linear_map_coeff_vanishes {Q : ℚ[X][X]} {m i : ℕ} (h : bideg_le Q m) (hi : m < i) : Q.coeff i = 0 := by
  ext j
  by_contra hj
  have := h i j hj
  omega

theorem natDegree_bound_from_total {Q : ℚ[X][X]} {m : ℕ} (h : bideg_le Q m) : Q.natDegree ≤ m :=
  natDegree_le_iff_coeff_eq_zero.mpr fun i hi => h.linear_map_coeff_vanishes (by exact_mod_cast hi)

theorem coeff_natDegree_le_degree_bound {Q : ℚ[X][X]} {m : ℕ} (h : bideg_le Q m) (i : ℕ) : (Q.coeff i).natDegree ≤ m :=
  natDegree_le_iff_coeff_eq_zero.mpr fun j hj => by
    by_contra kernel_nonzero
    have := h i j kernel_nonzero
    have : m < j := by exact_mod_cast hj
    omega

end bideg_le

theorem shear_alg_hom_C (c : ℚ) (p : ℚ[X]) : eval_succ_poly c (C p) = p.eval₂ (C.comp C) (taylor_shift_poly c) := by
  simp [eval_succ_poly]

theorem eval_map_on_X (c : ℚ) : eval_succ_poly c X = X := by
  simp [eval_succ_poly]

theorem eval_expand_sum (c : ℚ) (P : ℚ[X][X]) : eval_succ_poly c P = ∑ i ∈ Finset.range (P.natDegree + 1),
    ∑ j ∈ Finset.range ((P.coeff i).natDegree + 1), C (C ((P.coeff i).coeff j)) * taylor_shift_poly c ^ j * X ^ i := by
  conv_lhs => rw [P.as_sum_range_C_mul_X_pow]
  simp only [map_sum, map_mul, map_pow, shear_alg_hom_C, eval_map_on_X, eval₂_eq_sum_range, Finset.sum_mul,
    RingHom.comp_apply]

theorem eval_map_preserves_degree_bound {P : ℚ[X][X]} {m : ℕ} (h : bideg_le P m) (c : ℚ) : bideg_le (eval_succ_poly c P) m := by
  rw [eval_expand_sum]
  refine bideg_le.finsum_x _ _ fun i _ => bideg_le.finsum_x _ _ fun j _ => ?_
  by_cases hq : (P.coeff i).coeff j = 0
  · rw [hq]; simpa using bideg_le.zero_2 m
  · have := h i j hq
    exact (((bideg_le.const _).mul ((bideg_le.taylor_shift_poly c).pow j)).mul (bideg_le.bideg_le_X_pow i)).mono (by omega)

def diagonal_coefficient_polynomial (P : ℚ[X][X]) (D : ℕ) : ℚ[X] :=
  ∑ i ∈ Finset.range (P.natDegree + 1), C ((P.coeff i).coeff (D - i)) * X ^ (D - i)

theorem power_coeff_at_index (c : ℚ) (j : ℕ) : (taylor_shift_poly c ^ j).coeff j = C (c ^ j) := by
  have h := coeff_pow_of_natDegree_le (p := taylor_shift_poly c) (m := j) (bideg_le.taylor_shift_poly c).natDegree_bound_from_total
  rw [mul_one] at h
  rw [h]
  simp [taylor_shift_poly, coeff_C]

theorem coeff_at_degree_bound_via_diagonal {P : ℚ[X][X]} {D : ℕ} (h : bideg_le P D) (c : ℚ) :
    (eval_succ_poly c P).coeff D = C ((diagonal_coefficient_polynomial P D).eval c) := by
  rw [eval_expand_sum, finsetSum_coeff, diagonal_coefficient_polynomial, eval_finsetSum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [finsetSum_coeff, Finset.sum_eq_single (D - i)]
  · by_cases hi : i ≤ D
    · rw [coeff_mul_X_pow']
      simp only [hi, ↓reduceIte]
      rw [coeff_C_mul, power_coeff_at_index]
      simp
    · have hq : (P.coeff i).coeff (D - i) = 0 := by
        by_contra hq
        have := h i _ hq
        omega
      simp [hq]
  · intro j _ hj
    by_cases hq : (P.coeff i).coeff j = 0
    · simp [hq]
    · have hij := h i j hq
      rw [coeff_mul_X_pow']
      simp only [show i ≤ D by omega, ↓reduceIte]
      rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt (p := taylor_shift_poly c ^ j), mul_zero]
      calc (taylor_shift_poly c ^ j).natDegree ≤ j * 1 := ((bideg_le.taylor_shift_poly c).pow j).natDegree_bound_from_total
        _ < D - i := by omega
  · intro hj
    have hq : (P.coeff i).coeff (D - i) = 0 :=
      coeff_eq_zero_of_natDegree_lt (by rw [Finset.mem_range] at hj; omega)
    simp [hq]

theorem diagonal_polynomial_degree_bound (P : ℚ[X][X]) (D : ℕ) : (diagonal_coefficient_polynomial P D).natDegree ≤ D :=
  natDegree_sum_le_of_forall_le _ _ fun _ _ => (natDegree_C_mul_X_pow_le _ _).trans (Nat.sub_le _ _)

def total_degree_field_extension_evaluation_tools (P : ℚ[X][X]) : ℕ := P.support.sup fun i => i + (P.coeff i).natDegree

theorem total_degree_is_degree_bound (P : ℚ[X][X]) : bideg_le P (total_degree_field_extension_evaluation_tools P) := by
  intro i j h
  have hi : i ∈ P.support := mem_support_iff.mpr fun h0 => h (by simp [h0])
  exact (Nat.add_le_add_left (le_natDegree_of_ne_zero h) i).trans
    (Finset.le_sup (f := fun i => i + (P.coeff i).natDegree) hi)

theorem diagonal_at_total_degree_nonzero {P : ℚ[X][X]} (hP : P ≠ 0) : diagonal_coefficient_polynomial P (total_degree_field_extension_evaluation_tools P) ≠ 0 := by
  have kernel_nonzero : P.support.Nonempty := support_nonempty.mpr hP
  obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_mem_eq_sup P.support kernel_nonzero fun i => i + (P.coeff i).natDegree
  have rank_bound_inequality := total_degree_is_degree_bound P
  have hD : total_degree_field_extension_evaluation_tools P = i₀ + (P.coeff i₀).natDegree := hmax
  intro h0
  have hc := congrArg (fun p => p.coeff (total_degree_field_extension_evaluation_tools P - i₀)) h0
  simp only [diagonal_coefficient_polynomial, finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at hc
  rw [Finset.sum_eq_single i₀] at hc
  · simp only [↓reduceIte] at hc
    rw [show total_degree_field_extension_evaluation_tools P - i₀ = (P.coeff i₀).natDegree by omega] at hc
    exact (mem_support_iff.mp hi₀) (leadingCoeff_eq_zero.mp hc)
  · intro i _ hne'
    split_ifs with heq
    · by_contra hq
      have := rank_bound_inequality i _ hq
      omega
    · rfl
  · intro h
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le (le_natDegree_of_mem_supp i₀ hi₀))) h

theorem exists_natural_nonzero_eval (h : ℚ[X]) (h0 : h ≠ 0) (N : ℕ) (hN : h.natDegree ≤ N) :
    ∃ c : ℕ, 1 ≤ c ∧ c ≤ N + 1 ∧ h.eval (c : ℚ) ≠ 0 := by
  classical
  have hcard : h.roots.toFinset.card < ((Finset.Icc 1 (N + 1)).image fun c : ℕ => (c : ℚ)).card := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Nat.card_Icc]
    calc h.roots.toFinset.card ≤ Multiset.card h.roots := Multiset.toFinset_card_le _
      _ ≤ h.natDegree := card_roots' h
      _ < N + 1 + 1 - 1 := by omega
  obtain ⟨x, hx, hxr⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hx
  rw [Finset.mem_Icc] at hc
  refine ⟨c, hc.1, hc.2, fun he => hxr ?_⟩
  rw [Multiset.mem_toFinset, mem_roots h0]
  exact he

def eval_ring_equiv (c : ℚ) : ℚ[X][X] ≃+* ℚ[X][X] :=
  RingEquiv.ofRingHom (eval_succ_poly c) (eval_succ_poly (-c))
    (RingHom.ext fun P => by simpa using taylor_shift_involution (-c) P)
    (RingHom.ext fun P => taylor_shift_involution c P)

theorem logHeight_sub_mul_le (a b : ℚ) (c n : ℕ) (hc : 1 ≤ c) (derivation_valuation_transfer_from_hypotheses : c ≤ 2 * n + 1) :
    logHeight₁ (a - c * b) ≤ logHeight₁ a + logHeight₁ b + (2 * n + 1) := by
  have : NeZero c := ⟨by omega⟩
  have hw : (totalWeight ℚ : ℝ) = 1 := by
    rw [NumberField.totalWeight_eq_finrank, Module.finrank_self]; simp
  have h1 := logHeight₁_sub_le a ((c : ℚ) * b)
  have h2 := logHeight₁_mul_le (c : ℚ) b
  rw [Rat.logHeight₁_natCast] at h2
  have h3 : Real.log c ≤ c - 1 := Real.log_le_sub_one_of_pos (by exact_mod_cast (by omega : 0 < c))
  have h4 := Real.log_two_lt_d9
  have h5 : (c : ℝ) ≤ 2 * n + 1 := by exact_mod_cast derivation_valuation_transfer_from_hypotheses
  rw [hw] at h1
  linarith

theorem lift_triple_bound {G G' : ℕ → ℕ} (hG : Lift G G') (n : ℕ) : 3 * G (2 * n + 1) ≤ G' n := by
  have hg := hG.1
  have h0 : n ≤ G^[1] n := hg.iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg 1 n
  have h1 : n + 1 ≤ G^[1] n := by rw [Function.iterate_one]; exact hg.lower_tail_sup n
  have h2 : 2 * n + 1 ≤ G^[2] n := by have := hg.c_plus_8_le_C h0 h1; rw [two_mul, add_assoc]; exact this
  have h3 : G (2 * n + 1) ≤ G^[3] n := hg.iterate_bound_apply_g h2
  have h4 : 3 ≤ G^[3] n := hg.up ((by norm_num : 3 ≤ 1000).trans (hg.thousand_le_double_iterate n)) (by norm_num)
  exact hG.le (hg.entropy_subadditive h4 h3) (by norm_num)

end field_extension_evaluation_tools

open field_extension_evaluation_tools in
theorem lift_of_monic (G G' : ℕ → ℕ) (hG : Lift G G') (monic : counting_bound_property_monic_lift_counting_bound Polynomial.Monic G) :
    field_extension_evaluation_tools G' := by
  intro n J K _ _ P x y T left_kernel_of_one_minus_eps hK gen_bound hM total_coeff_degree hprim _ hT
  have hP0 : P ≠ 0 := fun h => by simpa [h] using hM.natDegree_pos
  have rank_bound_inequality := total_degree_is_degree_bound P
  have h_degree_bound_30 : total_degree_field_extension_evaluation_tools P ≤ 2 * n := Finset.sup_le fun i hi => by
    have := le_natDegree_of_mem_supp i hi
    have := total_coeff_degree.2 i
    have := total_coeff_degree.1
    omega
  have discriminant_pos : P.natDegree ≤ total_degree_field_extension_evaluation_tools P :=
    (Nat.le_add_right _ _).trans (Finset.le_sup (f := fun i => i + (P.coeff i).natDegree)
      (natDegree_mem_support_of_nonzero hP0))
  obtain ⟨c, hc1, norm_inv_two_complex_le_one, hc⟩ := exists_natural_nonzero_eval _ (diagonal_at_total_degree_nonzero hP0) (2 * n)
    ((diagonal_polynomial_degree_bound P _).trans h_degree_bound_30)
  set a := (diagonal_coefficient_polynomial P (total_degree_field_extension_evaluation_tools P)).eval (c : ℚ)
  set P' := eval_succ_poly c P * C (C a⁻¹) with hP'
  have term_lfsxig : bideg_le P' (total_degree_field_extension_evaluation_tools P) := ((eval_map_preserves_degree_bound rank_bound_inequality c).mul (bideg_le.const _)).mono (by omega)
  have hcoeff : P'.coeff (total_degree_field_extension_evaluation_tools P) = 1 := by
    rw [hP', coeff_mul_C, coeff_at_degree_bound_via_diagonal rank_bound_inequality, ← C_mul, mul_inv_cancel₀ hc, C_1]
  have logHeight_nat_bound : P'.natDegree = total_degree_field_extension_evaluation_tools P :=
    le_antisymm term_lfsxig.natDegree_bound_from_total (le_natDegree_of_ne_zero (by rw [hcoeff]; exact one_ne_zero))
  have hmonic : P'.Monic := by rw [Monic, leadingCoeff, logHeight_nat_bound, hcoeff]
  have hirr : Irreducible P' := by
    have h1 : Irreducible (eval_succ_poly c P) :=
      (MulEquiv.irreducible_iff (eval_ring_equiv c).toMulEquiv).mpr (primitive_polynomial_irreducible hM hprim)
    exact (irreducible_mul_isUnit (isUnit_C.mpr (isUnit_C.mpr (inv_ne_zero hc).isUnit))).mpr h1
  set x' := x - algebraMap ℚ K c * y with hx'
  have hx : x = x' + algebraMap ℚ K c * y := by rw [hx']; ring
  have bounded_integral_power_and_root : P'.eval₂ (aeval x' : ℚ[X] →ₐ[ℚ] K).toRingHom y = 0 := by
    rw [hP', eval₂_mul, taylor_shift_aeval, ← hx, hM.root, zero_mul]
  have htop : ℚ⟮x', y⟯ = ⊤ := by
    rw [eq_top_iff, ← hM.adjoin_eq, IntermediateField.adjoin_le_iff]
    intro z hz
    rcases hz with rfl | rfl
    · rw [hx]
      exact add_mem (subset_adjoin _ _ (by simp))
        (mul_mem (IntermediateField.algebraMap_mem _ _) (subset_adjoin _ _ (by simp)))
    · exact subset_adjoin _ _ (by simp)
  have pred_trace : Transcendental ℚ x' := by
    intro halg
    obtain ⟨q, hq⟩ := hK.2 x' halg
    have h_yh : IsAlgebraic ℚ y := by
      refine ⟨P'.map (evalRingHom q), (hmonic.map _).ne_zero, ?_⟩
      rw [aeval_def, eval₂_map, ← bounded_integral_power_and_root]
      congr 1
      refine Polynomial.ringHom_ext (fun r => ?_) ?_ <;> simp [← hq]
    apply hM.transcendental
    rw [hx, ← hq]
    exact (isAlgebraic_algebraMap q).add ((isAlgebraic_algebraMap (c : ℚ)).mul h_yh)
  have hM' : entropy_axioms_full P' x' y :=
    ⟨pred_trace, htop, bounded_integral_power_and_root, by have := hM.natDegree_pos; omega, monic_irreducible_degree_equals_finrank pred_trace htop hmonic hirr bounded_integral_power_and_root⟩
  set T' := T.image fun z : ℚ × ℚ => (z.1 - c * z.2, z.2)
  have hcard : T'.card = T.card := by
    refine Finset.card_image_of_injective _ fun z w h => ?_
    simp only [Prod.mk.injEq] at h
    ext
    · linear_combination h.1 + (c : ℚ) * h.2
    · exact h.2
  have morphism_evaluation_at_points : bounded_height_rational_points P' (2 * J + (2 * n + 1)) T' := by
    intro w hw
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨h1, h2, h3⟩ := hT z hz
    refine ⟨?_, by linarith, ?_⟩
    · have := logHeight_sub_mul_le z.1 z.2 c n hc1 norm_inv_two_complex_le_one
      linarith
    · rw [hP', evalEval_mul, taylor_shift_eval_eval, sub_add_cancel, h3, zero_mul]
  have h_factorization_8 := monic (2 * n + 1) (2 * J + (2 * n + 1)) K P' x' y T' (by positivity) hK gen_bound hM'
    ⟨term_lfsxig.natDegree_bound_from_total.trans (by omega), fun i => (term_lfsxig.coeff_natDegree_le_degree_bound i).trans (by omega)⟩
    hmonic.isPrimitive hmonic morphism_evaluation_at_points
  rw [hcard] at h_factorization_8
  have hn : (0 : ℝ) < n + 1 := by positivity
  have exp_nilpotent_intertiner : exp ((2 * J + (2 * n + 1)) / (((2 * n + 1 : ℕ) : ℝ) + 1)) ≤ 3 * exp (J / (n + 1)) := by
    have hle : (2 * J + (2 * n + 1)) / (((2 * n + 1 : ℕ) : ℝ) + 1) ≤ J / (n + 1) + 1 := by
      rw [div_le_iff₀ (by positivity), add_mul, div_mul_eq_mul_div, mul_div_assoc]
      push_cast
      rw [show (2 * (n : ℝ) + 1 + 1) / (n + 1) = 2 by field_simp; ring]
      linarith
    calc exp ((2 * J + (2 * n + 1)) / (((2 * n + 1 : ℕ) : ℝ) + 1)) ≤ exp (J / (n + 1) + 1) := exp_le_exp.mpr hle
      _ = exp 1 * exp (J / (n + 1)) := by rw [exp_add, mul_comm]
      _ ≤ 3 * exp (J / (n + 1)) := by
        gcongr
        have := Real.exp_one_lt_d9
        linarith
  have field_descent_to_valuation : (3 * G (2 * n + 1) : ℝ) ≤ G' n := by exact_mod_cast lift_triple_bound hG n
  calc (T.card : ℝ) ≤ G (2 * n + 1) * exp ((2 * J + (2 * n + 1)) / (((2 * n + 1 : ℕ) : ℝ) + 1)) := h_factorization_8
    _ ≤ G (2 * n + 1) * (3 * exp (J / (n + 1))) := by gcongr
    _ = 3 * G (2 * n + 1) * exp (J / (n + 1)) := by ring
    _ ≤ G' n * exp (J / (n + 1)) := by gcongr

end valuation_height_bounds_4.diophantine_counting_height_bounds.number_field_p_adic_transfer
