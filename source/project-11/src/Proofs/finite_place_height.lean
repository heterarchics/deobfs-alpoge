import Proofs.diophantine_approximation_2
section

noncomputable section
namespace multivariate_polynomial_homogeneous.polynomial_system_degree_bounds
open bounded_height_framework bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open _root_.NumberField

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

private theorem finite_place_value_exceeds_one (v : FinitePlace K) : 1 < finite_place_abs_norm_height_and_lattice_definitions v := by
  unfold finite_place_abs_norm_height_and_lattice_definitions
  exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal

private theorem finite_place_value_is_power (v : FinitePlace K) {x : K} (hx : x ≠ 0) :
    ∃ k : ℤ, v x = finite_place_abs_norm_height_and_lattice_definitions v ^ k := by
  have h0 : v.maximalIdeal.valuation K x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  refine ⟨(WithZero.unzero h0).toAdd, ?_⟩
  rw [← FinitePlace.norm_embedding_eq v x, FinitePlace.norm_embedding',
    WithZeroMulInt.toNNReal_neg_apply _ h0, NNReal.coe_zpow]
  simp [finite_place_abs_norm_height_and_lattice_definitions]

private theorem finite_place_nat_le_one_height_and_lattice_definitions (v : FinitePlace K) (a : ℕ) : v (a : K) ≤ 1 := by
  have h := FinitePlace.norm_le_one K v.maximalIdeal (a : 𝓞 K)
  rwa [map_natCast, FinitePlace.norm_embedding_eq] at h

private theorem abs_norm_times_residue_char_le_one (v : FinitePlace K) :
    v (Ideal.absNorm v.maximalIdeal.asIdeal : K) * finite_place_abs_norm_height_and_lattice_definitions v ≤ 1 := by
  have hmem : ((Ideal.absNorm v.maximalIdeal.asIdeal : ℕ) : 𝓞 K) ∈ v.maximalIdeal.asIdeal :=
    Ideal.absNorm_mem _
  have hlt := (FinitePlace.norm_lt_one_iff_mem K v.maximalIdeal _).2 hmem
  rw [map_natCast, FinitePlace.norm_embedding_eq] at hlt
  have hN := finite_place_value_exceeds_one v
  have valuation_bound_submodule_2 : ((Ideal.absNorm v.maximalIdeal.asIdeal : ℕ) : K) ≠ 0 := by
    have h := NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal
    exact_mod_cast (lt_trans zero_lt_one h).ne'
  obtain ⟨k, hk⟩ := finite_place_value_is_power v valuation_bound_submodule_2
  rw [hk] at hlt ⊢
  have transition_matrix_existence : k < 0 := (zpow_lt_one_iff_right₀ hN).1 hlt
  calc finite_place_abs_norm_height_and_lattice_definitions v ^ k * finite_place_abs_norm_height_and_lattice_definitions v = finite_place_abs_norm_height_and_lattice_definitions v ^ (k + 1) := (zpow_add_one₀ (by linarith) k).symm
    _ ≤ 1 := zpow_le_one_of_nonpos₀ hN.le (by omega)

private theorem bounded_val_implies_integral {x : K} (h : ∀ v : FinitePlace K, v x ≤ 1) :
    IsIntegral ℤ x := by
  obtain ⟨y, rfl⟩ := IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one
    (R := 𝓞 K) K x fun w => by
      have hw := h (FinitePlace.mk w)
      rw [FinitePlace.mk_apply, FinitePlace.norm_embedding'] at hw
      have hw' : WithZeroMulInt.toNNReal (NumberField.HeightOneSpectrum.absNorm_ne_zero w)
          (w.valuation K x) ≤ 1 := by exact_mod_cast hw
      exact (WithZeroMulInt.toNNReal_le_one_iff
        (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal w)).1 hw'
  exact y.isIntegral_coe

private theorem finite_place_height_lower_bound (v : FinitePlace K) (l : Fin n → K) :
    1 ≤ finite_place_sup_norm v (Fin.cons 1 l : Fin (n + 1) → K) := by
  have h : v ((Fin.cons 1 l : Fin (n + 1) → K) 0) = 1 := by simp
  exact h.symm.le.trans (le_ciSup (f := fun i => v ((Fin.cons 1 l : Fin (n + 1) → K) i))
    (Set.finite_range _).bddAbove 0)

omit [NumberField K] in
private theorem infinite_place_height_lower_bound (w : InfinitePlace K) (l : Fin n → K) :
    1 ≤ infinite_place_sup_norm_height_and_lattice_definitions w (Fin.cons 1 l : Fin (n + 1) → K) := by
  have h : w ((Fin.cons 1 l : Fin (n + 1) → K) 0) = 1 := by simp
  exact h.symm.le.trans (le_ciSup (f := fun i => w ((Fin.cons 1 l : Fin (n + 1) → K) i))
    (Set.finite_range _).bddAbove 0)

private theorem finite_place_le_sup_valuation (v : FinitePlace K) {m : ℕ} (x : Fin m → K) (i : Fin m) :
    v (x i) ≤ finite_place_sup_norm v x :=
  le_ciSup (f := fun i => v (x i)) (Set.finite_range _).bddAbove i

private theorem cons_one_valuation_is_power (v : FinitePlace K) (l : Fin n → K) :
    ∃ e : ℕ, finite_place_sup_norm v (Fin.cons 1 l : Fin (n + 1) → K) = finite_place_abs_norm_height_and_lattice_definitions v ^ e := by
  obtain ⟨i, hi⟩ :=
    exists_eq_ciSup_of_finite (f := fun i => v ((Fin.cons 1 l : Fin (n + 1) → K) i))
  have hi' : finite_place_sup_norm v (Fin.cons 1 l : Fin (n + 1) → K) = v ((Fin.cons 1 l : Fin (n + 1) → K) i) :=
    hi.symm
  have h1 := finite_place_height_lower_bound v l
  have hyi : (Fin.cons 1 l : Fin (n + 1) → K) i ≠ 0 := by
    intro h0
    rw [hi', h0, map_zero] at h1
    linarith
  obtain ⟨k, hk⟩ := finite_place_value_is_power v hyi
  have hN := finite_place_value_exceeds_one v
  have transition_matrix_existence : 0 ≤ k := (one_le_zpow_iff_right₀ hN).1 (by rw [← hk, ← hi']; exact h1)
  refine ⟨k.toNat, ?_⟩
  rw [hi', hk, ← zpow_natCast, Int.toNat_of_nonneg transition_matrix_existence]

private theorem finite_places_above_one_finite (x : K) : {v : FinitePlace K | 1 < v x}.Finite := by
  by_cases hx : x = 0
  · refine Set.Finite.subset Set.finite_empty fun v boolean_component_weight => ?_
    simp [hx] at boolean_component_weight
    linarith
  · exact Set.Finite.subset (FinitePlace.hasFiniteMulSupport hx) fun v boolean_component_weight => ne_of_gt boolean_component_weight

private theorem denominator_clearing_product_formula (l : Fin n → K) :
    ∃ m : ℕ, 0 < m ∧ (∀ j, IsIntegral ℤ ((m : K) * l j)) ∧
      (m : ℝ) = ∏ᶠ v : FinitePlace K, finite_place_sup_norm v (Fin.cons 1 l : Fin (n + 1) → K) := by
  classical
  choose e he using fun v : FinitePlace K => cons_one_valuation_is_power v l
  have h_finite : (⋃ j, {v : FinitePlace K | 1 < v (l j)}).Finite :=
    Set.finite_iUnion fun j => finite_places_above_one_finite (l j)
  have hlj : ∀ (v : FinitePlace K) (j : Fin n), v (l j) ≤ finite_place_abs_norm_height_and_lattice_definitions v ^ e v := by
    intro v j
    rw [← he v]
    have h := finite_place_le_sup_valuation v (Fin.cons 1 l : Fin (n + 1) → K) j.succ
    rw [Fin.cons_succ] at h
    exact h
  have hsupp : Function.mulSupport
      (fun v : FinitePlace K => finite_place_sup_norm v (Fin.cons 1 l : Fin (n + 1) → K)) ⊆ h_finite.toFinset := by
    intro v boolean_component_weight
    rw [Function.mem_mulSupport] at boolean_component_weight
    rw [Set.Finite.coe_toFinset]
    have hlt : 1 < finite_place_sup_norm v (Fin.cons 1 l : Fin (n + 1) → K) :=
      lt_of_le_of_ne (finite_place_height_lower_bound v l) (Ne.symm boolean_component_weight)
    obtain ⟨i, hi⟩ :=
      exists_eq_ciSup_of_finite (f := fun i => v ((Fin.cons 1 l : Fin (n + 1) → K) i))
    have hi' : 1 < v ((Fin.cons 1 l : Fin (n + 1) → K) i) := by rw [hi]; exact hlt
    cases i using Fin.cases with
    | zero => simp at hi'
    | succ j => exact Set.mem_iUnion.2 ⟨j, by simpa using hi'⟩
  refine ⟨∏ v ∈ h_finite.toFinset, Ideal.absNorm v.maximalIdeal.asIdeal ^ e v, ?_, ?_, ?_⟩
  · exact Finset.prod_pos fun v _ =>
      pow_pos (lt_trans zero_lt_one (NumberField.HeightOneSpectrum.one_lt_absNorm _)) _
  · intro j
    apply bounded_val_implies_integral
    intro v
    rw [map_mul]
    by_cases boolean_component_weight : v ∈ h_finite.toFinset
    · rw [← Finset.mul_prod_erase _ _ boolean_component_weight, Nat.cast_mul, Nat.cast_pow, map_mul, map_pow]
      have ha := abs_norm_times_residue_char_le_one v
      have ha0 : 0 ≤ v (Ideal.absNorm v.maximalIdeal.asIdeal : K) := apply_nonneg _ _
      have h_prod_bound_2 := finite_place_nat_le_one_height_and_lattice_definitions v
        (∏ u ∈ h_finite.toFinset.erase v, Ideal.absNorm u.maximalIdeal.asIdeal ^ e u)
      have hN := finite_place_value_exceeds_one v
      calc v (Ideal.absNorm v.maximalIdeal.asIdeal : K) ^ e v *
            v ((∏ u ∈ h_finite.toFinset.erase v,
              Ideal.absNorm u.maximalIdeal.asIdeal ^ e u : ℕ) : K) *
            v (l j)
          ≤ v (Ideal.absNorm v.maximalIdeal.asIdeal : K) ^ e v * 1 * finite_place_abs_norm_height_and_lattice_definitions v ^ e v :=
            mul_le_mul (mul_le_mul_of_nonneg_left h_prod_bound_2 (pow_nonneg ha0 _)) (hlj v j)
              (apply_nonneg _ _) (by rw [mul_one]; exact pow_nonneg ha0 _)
        _ = (v (Ideal.absNorm v.maximalIdeal.asIdeal : K) * finite_place_abs_norm_height_and_lattice_definitions v) ^ e v := by
            rw [mul_one, mul_pow]
        _ ≤ 1 := pow_le_one₀ (mul_nonneg ha0 (by linarith)) ha
    · have h1 : v (l j) ≤ 1 := by
        by_contra hc
        exact boolean_component_weight ((Set.Finite.mem_toFinset h_finite).2 (Set.mem_iUnion.2 ⟨j, lt_of_not_ge hc⟩))
      exact mul_le_one₀ (finite_place_nat_le_one_height_and_lattice_definitions v _) (apply_nonneg _ _) h1
  · rw [finprod_eq_prod_of_mulSupport_subset _ hsupp]
    push_cast
    exact Finset.prod_congr rfl fun v _ => by rw [he v, finite_place_abs_norm_height_and_lattice_definitions]

private theorem infinite_place_bound_by_product (w : InfinitePlace K) (l : Fin n → K) :
    infinite_place_sup_norm_height_and_lattice_definitions w (Fin.cons 1 l : Fin (n + 1) → K) ≤
      ∏ u : InfinitePlace K, infinite_place_sup_norm_height_and_lattice_definitions u (Fin.cons 1 l : Fin (n + 1) → K) ^ u.mult := by
  classical
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ w)]
  have h1 : (1 : ℝ) ≤
      ∏ u ∈ Finset.univ.erase w, infinite_place_sup_norm_height_and_lattice_definitions u (Fin.cons 1 l : Fin (n + 1) → K) ^ u.mult :=
    Finset.one_le_prod₀ fun u _ => one_le_pow₀ (infinite_place_height_lower_bound u l)
  have h0 := infinite_place_height_lower_bound w l
  calc infinite_place_sup_norm_height_and_lattice_definitions w (Fin.cons 1 l : Fin (n + 1) → K)
      ≤ infinite_place_sup_norm_height_and_lattice_definitions w (Fin.cons 1 l : Fin (n + 1) → K) ^ w.mult * 1 := by
        rw [mul_one]; exact le_self_pow₀ h0 InfinitePlace.mult_ne_zero
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 (pow_nonneg (zero_le_one.trans h0) _)

private theorem adelic_product_at_least_one (l : Fin n → K) :
    1 ≤ ∏ u : InfinitePlace K, infinite_place_sup_norm_height_and_lattice_definitions u (Fin.cons 1 l : Fin (n + 1) → K) ^ u.mult :=
  Finset.one_le_prod₀ fun u _ => one_le_pow₀ (infinite_place_height_lower_bound u l)

private theorem house_bound_by_adelic_product (l : Fin n → K) (j : Fin n) :
    house (l j) ≤ ∏ u : InfinitePlace K, infinite_place_sup_norm_height_and_lattice_definitions u (Fin.cons 1 l : Fin (n + 1) → K) ^ u.mult := by
  unfold house
  rw [canonicalEmbedding.norm_le_iff]
  intro φ
  have h := le_ciSup (f := fun i => (InfinitePlace.mk φ) ((Fin.cons 1 l : Fin (n + 1) → K) i))
    (Set.finite_range _).bddAbove j.succ
  rw [InfinitePlace.apply] at h
  simp only [Fin.cons_succ] at h
  exact h.trans (infinite_place_bound_by_product (InfinitePlace.mk φ) l)

theorem degree_function_property : scaling_existence_polynomial_system_degree_bounds fun _ _ d => d := by
  intro n R d K _ _ hd L
  choose m hm0 h_nat_le_height mul_le_mul_right_5 using fun r => denominator_clearing_product_formula (L r)
  have key : ∀ r, (m r : ℝ) * ∏ u : InfinitePlace K,
        infinite_place_sup_norm_height_and_lattice_definitions u (Fin.cons 1 (L r) : Fin (n + 1) → K) ^ u.mult ≤ Real.exp (d * (1 + sup_height_over_rows L)) ∧
      (m r : ℝ) ≤ Real.exp (d * (1 + sup_height_over_rows L)) := by
    intro r
    have hQ := adelic_product_at_least_one (L r)
    have hm1 : (1 : ℝ) ≤ m r := by exact_mod_cast hm0 r
    have hrel : height_product_height_and_lattice_definitions (Fin.cons 1 (L r) : Fin (n + 1) → K) = (m r : ℝ) * ∏ u : InfinitePlace K,
        infinite_place_sup_norm_height_and_lattice_definitions u (Fin.cons 1 (L r) : Fin (n + 1) → K) ^ u.mult := by
      rw [mul_le_mul_right_5 r, height_product_height_and_lattice_definitions, mul_comm]
    have hpos : 0 < height_product_height_and_lattice_definitions (Fin.cons 1 (L r) : Fin (n + 1) → K) := by
      rw [hrel]; exact mul_pos (by linarith) (by linarith)
    have moller_character_formula : (d : ℝ) ≠ 0 := by
      rw [← hd]; exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K)).ne'
    have nonvanishing_log_representation : Real.log (height_product_height_and_lattice_definitions (Fin.cons 1 (L r) : Fin (n + 1) → K)) = d * height_with_unity_prepended (L r) := by
      rw [height_with_unity_prepended, degree_weight_finsupp, hd]; field_simp
    have hh : height_with_unity_prepended (L r) ≤ sup_height_over_rows L := le_ciSup (f := fun r => height_with_unity_prepended (L r))
      (Set.finite_range _).bddAbove r
    have hle : height_product_height_and_lattice_definitions (Fin.cons 1 (L r) : Fin (n + 1) → K) ≤ Real.exp (d * (1 + sup_height_over_rows L)) := by
      rw [← Real.exp_log hpos, nonvanishing_log_representation]
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg d))
    refine ⟨hrel ▸ hle, le_trans ?_ (hrel ▸ hle)⟩
    exact le_mul_of_one_le_right (by linarith) hQ
  refine ⟨m, hm0, fun r j => ⟨h_nat_le_height r j, ?_⟩, fun r => ?_⟩
  · show house ((m r : K) * L r j) ≤ Real.exp (d * (1 + sup_height_over_rows L))
    rw [house_nat_mul]
    exact (mul_le_mul_of_nonneg_left (house_bound_by_adelic_product (L r) j) (Nat.cast_nonneg _)).trans
      (key r).1
  · show Real.log (m r) ≤ d * (1 + sup_height_over_rows L)
    have hm : (0 : ℝ) < m r := by exact_mod_cast hm0 r
    rw [Real.log_le_iff_le_exp hm]
    exact (key r).2

end multivariate_polynomial_homogeneous.polynomial_system_degree_bounds
