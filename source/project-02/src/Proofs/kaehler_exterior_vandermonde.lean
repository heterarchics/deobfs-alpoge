import Proofs.schanuel_main_implications

noncomputable section

namespace bounded_height_framework.schanuel_main

open bounded_height_framework.height_valuation_transfer

namespace main_theorem_holds

open bounded_height_framework.V.extended_scheme_height_properties

section

variable {L K : Type} [Field L] [Field K] [Algebra L K]

theorem exterior_power_cons_formula (p : ℕ) (a : K) (w : Fin p → K) :
    kaehler_differential_wedge L (p + 1) (Fin.cons a w : Fin (p + 1) → K) =
      exteriorPower.ιMulti K (p + 1)
        (Fin.cons (KaehlerDifferential.D L K a) fun i => KaehlerDifferential.D L K (w i)) := by
  unfold kaehler_differential_wedge
  congr 1
  funext i
  refine Fin.cases ?_ ?_ i <;> simp

theorem exterior_power_vanishes_if_d_zero (p : ℕ) (a : K) (w : Fin p → K) (h : KaehlerDifferential.D L K a = 0) :
    kaehler_differential_wedge L (p + 1) (Fin.cons a w : Fin (p + 1) → K) = 0 := by
  rw [exterior_power_cons_formula]
  exact AlternatingMap.map_coord_zero _ 0 (by simpa using h)

theorem exterior_power_linear_dep (p : ℕ) (a b e u v : K) (w : Fin p → K)
    (h : KaehlerDifferential.D L K a =
      u • KaehlerDifferential.D L K b + v • KaehlerDifferential.D L K e) :
    kaehler_differential_wedge L (p + 1) (Fin.cons a w : Fin (p + 1) → K) =
      u • kaehler_differential_wedge L (p + 1) (Fin.cons b w : Fin (p + 1) → K) +
        v • kaehler_differential_wedge L (p + 1) (Fin.cons e w : Fin (p + 1) → K) := by
  rw [exterior_power_cons_formula, exterior_power_cons_formula, exterior_power_cons_formula, h]
  have e1 := fun x y =>
    (exteriorPower.ιMulti K (p + 1) (M := Ω[K⁄L])).toMultilinearMap.cons_add
      (fun i => KaehlerDifferential.D L K (w i)) x y
  have e2 := fun (c : K) x =>
    (exteriorPower.ιMulti K (p + 1) (M := Ω[K⁄L])).toMultilinearMap.cons_smul
      (fun i => KaehlerDifferential.D L K (w i)) c x
  simp only [AlternatingMap.coe_multilinearMap] at e1 e2
  rw [e1, e2, e2]

theorem algebraic_implies_d_zero [CharZero L] {s : K} (hs : IsAlgebraic L s) :
    KaehlerDifferential.D L K s = 0 := by
  have hi := hs.isIntegral
  have hsep := (minpoly.irreducible hi).separable
  have h0 := (KaehlerDifferential.D L K).map_aeval (minpoly L s) s
  rw [minpoly.aeval, map_zero] at h0
  exact (smul_eq_zero.mp h0.symm).resolve_left (hsep.aeval_derivative_ne_zero (minpoly.aeval L s))

theorem kaehler_differential_zero_implies_weighted_sum_vanishes {p t : ℕ} (c : Fin t → K) (y : Fin t → Fin p → K) (s : K)
    (h : KaehlerDifferential.D L K s = 0) :
    submodule_2 L c (fun a => (Fin.cons s (y a) : Fin (p + 1) → K)) = 0 := by
  unfold submodule_2
  exact Finset.sum_eq_zero fun a _ => by rw [exterior_power_vanishes_if_d_zero p s (y a) h, smul_zero]

theorem transpose_vmap_mul_commute {p t : ℕ} (u : K) (c : Fin t → K) (y : Fin t → Fin p → K) :
    submodule_2 L (fun a => u * c a) y = u • submodule_2 L c y := by
  simp [submodule_2, Finset.smul_sum, mul_smul]

end

theorem mem_of_pow_mem_valuation_subring {K : Type} [Field K] (O : ValuationSubring K) (x : K) (m : ℕ)
    (h : x ^ (m + 1) ∈ O) : x ∈ O := by
  by_contra hx
  have hx0 : x ≠ 0 := fun h0 => hx (h0 ▸ O.zero_mem)
  have hinv : x⁻¹ ∈ O := (O.mem_or_inv_mem x).resolve_left hx
  have e : x = x ^ (m + 1) * x⁻¹ ^ m := by
    rw [pow_succ, inv_pow]; field_simp
  rw [e] at hx
  exact hx (O.mul_mem _ _ h (O.pow_mem hinv _))

end main_theorem_holds

namespace main_theorem_holds

open bounded_height_framework.V.extended_scheme_height_properties

theorem derivation_transfer {h_zero_smul K K' : Type} [Field h_zero_smul] [CharZero h_zero_smul] [Field K] [Algebra h_zero_smul K] [Field K']
    [Algebra h_zero_smul K'] [Algebra K K'] [IsScalarTower h_zero_smul K K'] [Algebra.IsAlgebraic K K']
    (trdeg : exists_finite_dimensional) (wedge_well_defined : wedge_well_defined_property) (dual : Dual) (extend : main_implication_framework)
    (hX : Nonempty (auxiliary_polynomial_system_height_bound_transcendence h_zero_smul K)) {p t : ℕ} (c : Fin t → K) (y : Fin t → Fin p → K) (s : K)
    (h : submodule_2 h_zero_smul (fun a => algebraMap K K' (c a))
      (fun a => (Fin.cons (algebraMap K K' s) (fun i => algebraMap K K' (y a i)) :
        Fin (p + 1) → K')) = 0) :
    submodule_2 h_zero_smul c (fun a => (Fin.cons s (y a) : Fin (p + 1) → K)) = 0 := by
  obtain ⟨n, z, hz⟩ := trdeg h_zero_smul K hX
  obtain ⟨D, hD⟩ := (dual h_zero_smul K n z).1 hz
  have hz' : IsTranscendenceBasis h_zero_smul (algebraMap K K' ∘ z) := hz.algebraMap_comp
  obtain ⟨D', hD'⟩ := (dual h_zero_smul K' n _).1 hz'
  have group_morphism_eq_of_hom_eq : ∀ j w, D' j (algebraMap K K' w) = algebraMap K K' (D j w) := by
    intro j w
    rw [extend h_zero_smul K h_zero_smul K' (algebraMap K K') n D z (D' j) w
      (fun a => ⟨a, IsScalarTower.algebraMap_apply h_zero_smul K K' a⟩) hD]
    rw [Finset.sum_eq_single j]
    · have := hD'.1 j j
      simp only [Function.comp_apply, ↓reduceIte] at this
      rw [this, mul_one]
    · intro i _ hij
      have := hD'.1 j i
      simp only [Function.comp_apply, Ne.symm hij, ↓reduceIte] at this
      rw [this, mul_zero]
    · simp
  have h_det_formula : ∀ {q : ℕ} (J : Fin q → Fin n) (v : Fin q → K),
      algebraMap K K' (reindexed_matrix_det (D ∘ J) v) = reindexed_matrix_det (D' ∘ J) (algebraMap K K' ∘ v) := by
    intro q J v
    unfold reindexed_matrix_det
    rw [RingHom.map_det]
    congr 1
    ext a i
    simp [group_morphism_eq_of_hom_eq]
  have h0 : submodule_2 h_zero_smul (Fin.elim0 : Fin 0 → K') (Fin.elim0 : Fin 0 → Fin (p + 1) → K') = 0 := by
    simp [submodule_2]
  have hK' := ((wedge_well_defined h_zero_smul K' (p + 1)).2 t 0 _ _ Fin.elim0 Fin.elim0).1 (h.trans h0.symm)
  have key := ((wedge_well_defined h_zero_smul K (p + 1)).2 t 0 c (fun a => (Fin.cons s (y a) : Fin (p + 1) → K))
    Fin.elim0 Fin.elim0).2 n D z hD (by
      intro J _
      apply (algebraMap K K').injective
      have := hK' (D' ∘ J)
      simp only [Finset.univ_eq_empty, Finset.sum_empty, map_zero] at this ⊢
      rw [map_sum, ← this]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_mul, h_det_formula, Fin.comp_cons]
      rfl)
  rw [key]
  simp [submodule_2]

theorem valuation_subring_transfer_with_root {h_zero_smul K K' : Type} [Field h_zero_smul] [Field K] [Algebra h_zero_smul K] [Field K']
    [Algebra h_zero_smul K'] [Algebra K K'] [IsScalarTower h_zero_smul K K'] (root : eval_polynomial_at_z) (transport : wedge_base_change)
    {p m t : ℕ} (c : Fin t → K) (y : Fin t → Fin p → K) (g : K) (u : K') (hg : g ≠ 0)
    (hu : u ^ (m + 1) = algebraMap K K' g)
    (nonvanishing_log_representation : ∀ O : ValuationSubring K, (∀ a : h_zero_smul, algebraMap h_zero_smul K a ∈ O) →
      integral_element_tensor_product O (line_chart (m + 1) (submodule_2 h_zero_smul c y) g))
    (O' : ValuationSubring K') (h_comap_bound : ∀ a : h_zero_smul, algebraMap h_zero_smul K' a ∈ O') :
    decomposition_property O' (submodule_2 h_zero_smul (fun a => u * algebraMap K K' (c a))
      (fun a i => algebraMap K K' (y a i))) := by
  set φ := algebraMap K K'
  have hO : ∀ a : h_zero_smul, algebraMap h_zero_smul K a ∈ O'.comap φ := fun a => by
    rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]; exact h_comap_bound a
  obtain ⟨t1, c1, parameter_y_at_least_one, hc1, he⟩ := root h_zero_smul K p m (O'.comap φ) (submodule_2 h_zero_smul c y) g hg (nonvanishing_log_representation _ hO)
  have ht := transport h_zero_smul K h_zero_smul K' φ p t t1 c y (fun a => c1 a / ∏ i, parameter_y_at_least_one a i) parameter_y_at_least_one
    (fun a => ⟨a, IsScalarTower.algebraMap_apply h_zero_smul K K' a⟩) he
  refine ⟨t1, fun a => u * φ (c1 a), fun a i => φ (parameter_y_at_least_one a i), fun a => ?_, ?_⟩
  · apply mem_of_pow_mem_valuation_subring _ _ m
    rw [mul_pow, hu, ← map_pow, ← map_mul]
    exact ValuationSubring.mem_comap.mp (hc1 a)
  · rw [transpose_vmap_mul_commute]
    change u • submodule_2 h_zero_smul (φ ∘ c) (fun a => φ ∘ y a) = _
    rw [ht, ← transpose_vmap_mul_commute]
    congr 1
    funext a
    simp [map_div₀, map_prod, mul_div_assoc]

end main_theorem_holds

namespace main_theorem_holds

open bounded_height_framework.V.extended_scheme_height_properties

theorem adjoin_two_elements_nonempty {h_zero_smul K Ω : Type} [Field h_zero_smul] [Field K] [Algebra h_zero_smul K] [Field Ω] [Algebra K Ω]
    [Algebra h_zero_smul Ω] [IsScalarTower h_zero_smul K Ω] (X : auxiliary_polynomial_system_height_bound_transcendence h_zero_smul K) (poly_f h_prime_order : Ω) (hr : poly_f ≠ 0)
    (hσ : h_prime_order ≠ 0) : Nonempty (auxiliary_polynomial_system_height_bound_transcendence h_zero_smul (IntermediateField.adjoin K ({poly_f, h_prime_order} : Set Ω))) := by
  set E := IntermediateField.adjoin K ({poly_f, h_prime_order} : Set Ω)
  let r : E := ⟨poly_f, IntermediateField.subset_adjoin _ _ (by simp)⟩
  let σ : E := ⟨h_prime_order, IntermediateField.subset_adjoin _ _ (by simp)⟩
  let x : Fin (X.M + 2 + 1) → E := fun i =>
    if h : (i : ℕ) < X.M + 1 then algebraMap K E (X.x ⟨i, h⟩)
    else if (i : ℕ) = X.M + 1 then r else σ
  have hxK : ∀ b : Fin (X.M + 1), x ⟨b, by omega⟩ = algebraMap K E (X.x b) := fun b => by
    simp only [x, b.2, ↓reduceDIte]
  have hxr : x ⟨X.M + 1, by omega⟩ = r := by simp [x]
  have h_x_decomposition : x ⟨X.M + 2, by omega⟩ = σ := by simp [x]
  refine ⟨⟨X.M + 2, x, ?_, ?_, ?_⟩⟩
  · have := hxK 0
    simpa [X.x_zero] using this
  · intro i
    simp only [x]
    split_ifs
    · exact (map_ne_zero _).2 (X.x_ne _)
    · exact fun h => hr (congrArg Subtype.val h)
    · exact fun h => hσ (congrArg Subtype.val h)
  · set A := IntermediateField.adjoin h_zero_smul (Set.range x)
    have hK : ∀ k : K, algebraMap K E k ∈ A := by
      intro k
      have hk : k ∈ IntermediateField.adjoin h_zero_smul (Set.range X.x) :=
        X.adjoin_eq_top_4 ▸ IntermediateField.mem_top
      have := (IntermediateField.mem_map (f := IsScalarTower.toAlgHom h_zero_smul K E) _).2 ⟨k, hk, rfl⟩
      rw [IntermediateField.adjoin_map] at this
      refine IntermediateField.adjoin.mono _ _ _ ?_ this
      rintro _ ⟨_, ⟨b, rfl⟩, rfl⟩
      exact ⟨_, hxK b⟩
    let A' : IntermediateField K E := A.toSubfield.toIntermediateField hK
    have hle : IntermediateField.adjoin K ({poly_f, h_prime_order} : Set Ω) ≤ A'.map E.val := by
      rw [IntermediateField.adjoin_le_iff]
      have r_le_a_prime : r ∈ A := IntermediateField.subset_adjoin h_zero_smul _ ⟨_, hxr⟩
      have h_sigma_7 : σ ∈ A := IntermediateField.subset_adjoin h_zero_smul _ ⟨_, h_x_decomposition⟩
      intro w hw
      rcases hw with rfl | rfl
      · exact (IntermediateField.mem_map _).2 ⟨r, r_le_a_prime, rfl⟩
      · exact (IntermediateField.mem_map _).2 ⟨σ, h_sigma_7, rfl⟩
    rw [eq_top_iff]
    intro e _
    obtain ⟨e', coroot_commutes_with_other_e, hee⟩ := hle e.2
    have : e' = e := Subtype.ext hee
    exact this ▸ coroot_commutes_with_other_e

end main_theorem_holds

namespace main_theorem_holds

open bounded_height_framework.V.extended_scheme_height_properties

section

variable {h_zero_smul E : Type} [Field h_zero_smul] [Field E] [Algebra h_zero_smul E]

theorem cons_vandermonde_cancellation {p t : ℕ} (σ r : E) (hr : r ≠ 0) (c : Fin t → E) (w : Fin t → Fin p → E)
    (h1 : ∑ a, kaehler_differential_wedge h_zero_smul (p + 1) (Fin.cons (r * c a) (w a) : Fin (p + 1) → E) = 0)
    (h2 : ∑ a, kaehler_differential_wedge h_zero_smul (p + 1) (Fin.cons (σ * r * c a) (w a) : Fin (p + 1) → E) = 0) :
    submodule_2 h_zero_smul c (fun a => (Fin.cons σ (w a) : Fin (p + 1) → E)) = 0 := by
  have e : ∀ a, kaehler_differential_wedge h_zero_smul (p + 1) (Fin.cons (σ * r * c a) (w a) : Fin (p + 1) → E) =
      σ • kaehler_differential_wedge h_zero_smul (p + 1) (Fin.cons (r * c a) (w a) : Fin (p + 1) → E) +
      (r * c a) • kaehler_differential_wedge h_zero_smul (p + 1) (Fin.cons σ (w a) : Fin (p + 1) → E) :=
    fun a => exterior_power_linear_dep p _ _ _ _ _ _ (by rw [mul_assoc, Derivation.leibniz])
  simp only [e, Finset.sum_add_distrib, ← Finset.smul_sum, h1, smul_zero, zero_add] at h2
  have h4 : r • submodule_2 h_zero_smul c (fun a => (Fin.cons σ (w a) : Fin (p + 1) → E)) = 0 := by
    rw [← transpose_vmap_mul_commute]
    exact h2
  exact (smul_eq_zero.mp h4).resolve_left hr

theorem cons_vandermonde_power_substitution {p t : ℕ} (m : ℕ) (σ s : E) (hσ : σ ^ (m + 1) = s) (c : Fin t → E)
    (w : Fin t → Fin p → E) (h : submodule_2 h_zero_smul c (fun a => (Fin.cons σ (w a) : Fin (p + 1) → E)) = 0) :
    submodule_2 h_zero_smul c (fun a => (Fin.cons s (w a) : Fin (p + 1) → E)) = 0 := by
  have e : ∀ a, kaehler_differential_wedge h_zero_smul (p + 1) (Fin.cons s (w a) : Fin (p + 1) → E) =
      (((m + 1 : ℕ) : E) * σ ^ m) • kaehler_differential_wedge h_zero_smul (p + 1) (Fin.cons σ (w a) : Fin (p + 1) → E) :=
    fun a => by
      rw [exterior_power_linear_dep p s σ σ (((m + 1 : ℕ) : E) * σ ^ m) 0 _ (by
        rw [← hσ, Derivation.leibniz_pow, zero_smul, add_zero, mul_smul, Nat.cast_smul_eq_nsmul]
        simp)]
      simp
  unfold submodule_2 at h ⊢
  calc ∑ a, c a • kaehler_differential_wedge h_zero_smul (p + 1) (Fin.cons s (w a) : Fin (p + 1) → E)
      = ∑ a, (((m + 1 : ℕ) : E) * σ ^ m) •
          (c a • kaehler_differential_wedge h_zero_smul (p + 1) (Fin.cons σ (w a) : Fin (p + 1) → E)) :=
        Finset.sum_congr rfl fun a _ => by rw [e, smul_smul, smul_smul, mul_comm]
    _ = 0 := by rw [← Finset.smul_sum, h, smul_zero]

end

end main_theorem_holds

namespace main_theorem_holds

open bounded_height_framework.V.extended_scheme_height_properties

theorem h_vanishes_on_U {h_zero_smul K : Type} [Field h_zero_smul] [Algebra h_zero_smul ℂ] [CharZero h_zero_smul] [Field K] [Algebra h_zero_smul K]
    (trdeg : exists_finite_dimensional) (wedge_well_defined : wedge_well_defined_property) (dual : Dual) (transport : wedge_base_change) (extend : main_implication_framework)
    (root : eval_polynomial_at_z) (instance_schanuel_main_2 : vanishing_sum_under_integrality_hypothesis) {p m t : ℕ} (c : Fin t → K) (y : Fin t → Fin p → K)
    (f s : K) (hX : Nonempty (auxiliary_polynomial_system_height_bound_transcendence h_zero_smul K)) (hf : f ≠ 0) (hs : s ≠ 0)
    (nonvanishing_log_representation : ∀ O : ValuationSubring K, (∀ a : h_zero_smul, algebraMap h_zero_smul K a ∈ O) →
      integral_element_tensor_product O (line_chart (m + 1) (submodule_2 h_zero_smul c y) f) ∧
        integral_element_tensor_product O (line_chart (m + 1) (submodule_2 h_zero_smul c y) (s * f))) :
    submodule_2 h_zero_smul c (fun a => (Fin.cons s (y a) : Fin (p + 1) → K)) = 0 := by
  obtain ⟨poly_f, hr0⟩ :=
    IsAlgClosed.exists_pow_nat_eq (algebraMap K (AlgebraicClosure K) f) (Nat.succ_pos m)
  obtain ⟨h_prime_order, h_sigma_exists_2⟩ :=
    IsAlgClosed.exists_pow_nat_eq (algebraMap K (AlgebraicClosure K) s) (Nat.succ_pos m)
  have h_poly_ne_zero : poly_f ≠ 0 := by
    rintro rfl
    rw [zero_pow (Nat.succ_ne_zero m), eq_comm, map_eq_zero] at hr0
    exact hf hr0
  have h_coeff_ne_zero_3 : h_prime_order ≠ 0 := by
    rintro rfl
    rw [zero_pow (Nat.succ_ne_zero m), eq_comm, map_eq_zero] at h_sigma_exists_2
    exact hs h_sigma_exists_2
  set E := IntermediateField.adjoin K ({poly_f, h_prime_order} : Set (AlgebraicClosure K))
  have height_bounds_all : Nonempty (auxiliary_polynomial_system_height_bound_transcendence h_zero_smul E) := adjoin_two_elements_nonempty hX.some poly_f h_prime_order h_poly_ne_zero h_coeff_ne_zero_3
  have : Algebra.IsAlgebraic K E := IntermediateField.isAlgebraic_tower_bot
  let r : E := ⟨poly_f, IntermediateField.subset_adjoin _ _ (by simp)⟩
  let σ : E := ⟨h_prime_order, IntermediateField.subset_adjoin _ _ (by simp)⟩
  have hr : r ^ (m + 1) = algebraMap K E f := Subtype.ext hr0
  have hσ : σ ^ (m + 1) = algebraMap K E s := Subtype.ext h_sigma_exists_2
  have hr1 : r ≠ 0 := fun h => h_poly_ne_zero (congrArg Subtype.val h)
  set φ := algebraMap K E
  have h1 := instance_schanuel_main_2 h_zero_smul E t p (fun a => r * φ (c a)) (fun a i => φ (y a i)) height_bounds_all
    (fun O' h_comap_bound => valuation_subring_transfer_with_root root transport c y f r hf hr (fun O hO => (nonvanishing_log_representation O hO).1) O' h_comap_bound)
  have h2 := instance_schanuel_main_2 h_zero_smul E t p (fun a => (σ * r) * φ (c a)) (fun a i => φ (y a i)) height_bounds_all
    (fun O' h_comap_bound => valuation_subring_transfer_with_root root transport c y (s * f) (σ * r) (mul_ne_zero hs hf)
      (by rw [mul_pow, hσ, hr, map_mul]) (fun O hO => (nonvanishing_log_representation O hO).2) O' h_comap_bound)
  have h3 := cons_vandermonde_cancellation σ r hr1 (fun a => φ (c a)) (fun a i => φ (y a i)) h1 h2
  apply derivation_transfer (K' := E) trdeg wedge_well_defined dual extend hX c y s
  exact cons_vandermonde_power_substitution m σ (φ s) hσ _ _ h3

end main_theorem_holds

theorem main_theorem_holds : conjecture_and_implies := by
  intro trdeg wedge_well_defined dual transport extend root wronskian_bounds instance_schanuel_main_2 L K _ _ _ _ p m t c y f s
    hX hf nonvanishing_log_representation
  have : CharZero L := (algebraMap L ℂ).charZero
  by_cases hs : IsAlgebraic L s
  · exact main_theorem_holds.kaehler_differential_zero_implies_weighted_sum_vanishes c y s (main_theorem_holds.algebraic_implies_d_zero hs)
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := by
    rcases m with _ | m
    · exfalso
      apply hs
      have h1 := wronskian_bounds L K p (submodule_2 L c y) f fun O hO => (nonvanishing_log_representation O hO).1
      have h2 := wronskian_bounds L K p (submodule_2 L c y) (s * f) fun O hO => (nonvanishing_log_representation O hO).2
      have := h2.mul h1.inv
      rwa [mul_assoc, mul_inv_cancel₀ hf, mul_one] at this
    · exact ⟨m, rfl⟩
  have hs0 : s ≠ 0 := fun h => hs (h ▸ isAlgebraic_zero)
  exact main_theorem_holds.h_vanishes_on_U trdeg wedge_well_defined dual transport extend root instance_schanuel_main_2 c y f s hX hf hs0
    nonvanishing_log_representation

end bounded_height_framework.schanuel_main
