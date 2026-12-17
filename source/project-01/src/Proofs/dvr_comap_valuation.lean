module
public import Proofs.derivation_valuation_tower_bound

@[expose] public section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Module

section Trace

variable {K N : Type*} [Field K] [Field N]

private lemma mem_comap_iff_valuation_le_one_gaussian_theta_transformations (h_val_subring_4 : ValuationSubring N) (f : K →+* N) (x : K) :
    x ∈ h_val_subring_4.comap f ↔ h_val_subring_4.valuation (f x) ≤ 1 := by
  rw [ValuationSubring.mem_comap, ValuationSubring.valuation_le_one_iff]

private lemma is_unit_in_comap_iff_valuation_eq_one (h_val_subring_4 : ValuationSubring N) (f : K →+* N) (b : h_val_subring_4.comap f) :
    IsUnit b ↔ h_val_subring_4.valuation (f b) = 1 := by
  constructor
  · rintro ⟨u, rfl⟩
    have h1 := (mem_comap_iff_valuation_le_one_gaussian_theta_transformations h_val_subring_4 f _).1 (u : h_val_subring_4.comap f).2
    have h2 := (mem_comap_iff_valuation_le_one_gaussian_theta_transformations h_val_subring_4 f _).1
      ((u⁻¹ : (h_val_subring_4.comap f)ˣ) : h_val_subring_4.comap f).2
    have hmul : (u : h_val_subring_4.comap f) * ((u⁻¹ : (h_val_subring_4.comap f)ˣ) : h_val_subring_4.comap f) = 1 := u.mul_inv
    have h3 := congrArg (fun z : h_val_subring_4.comap f => h_val_subring_4.valuation (f (z : K))) hmul
    simp only [MulMemClass.coe_mul, OneMemClass.coe_one, map_mul, map_one] at h3
    refine le_antisymm h1 ?_
    calc (1 : h_val_subring_4.ValueGroup) = _ := h3.symm
      _ ≤ h_val_subring_4.valuation (f ((u : h_val_subring_4.comap f) : K)) * 1 := by gcongr
      _ = _ := mul_one _
  · intro h
    have corollary_Q : (b : K) ≠ 0 := by
      intro h0
      rw [h0, map_zero, map_zero] at h
      exact zero_ne_one h
    have hinv : (b : K)⁻¹ ∈ h_val_subring_4.comap f := by
      rw [mem_comap_iff_valuation_le_one_gaussian_theta_transformations, map_inv₀, map_inv₀, h, inv_one]
    have hm : b * ⟨_, hinv⟩ = 1 := Subtype.ext (by simp [mul_inv_cancel₀ corollary_Q])
    exact ⟨⟨b, ⟨_, hinv⟩, hm, by rw [mul_comm]; exact hm⟩, rfl⟩

private lemma exists_uniformizer_in_dvr_comap (h_val_subring_4 : ValuationSubring N) (f : K →+* N)
    (hA : IsDiscreteValuationRing (h_val_subring_4.comap f)) :
    ∃ p : K, p ≠ 0 ∧ h_val_subring_4.valuation (f p) < 1 ∧ ∀ c : K, c ≠ 0 → h_val_subring_4.valuation (f c) ≤ 1 →
      ∃ m : ℕ, h_val_subring_4.valuation (f c) = h_val_subring_4.valuation (f p) ^ m := by
  have := hA
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (h_val_subring_4.comap f)
  refine ⟨π, fun h => hπ.ne_zero (Subtype.ext (by simpa using h)), ?_, ?_⟩
  · exact lt_of_le_of_ne ((mem_comap_iff_valuation_le_one_gaussian_theta_transformations h_val_subring_4 f _).1 π.2)
      (fun h => hπ.not_isUnit ((is_unit_in_comap_iff_valuation_eq_one h_val_subring_4 f π).2 h))
  · intro c hc hc1
    have hermitian_matrix_eq : c ∈ h_val_subring_4.comap f := (mem_comap_iff_valuation_le_one_gaussian_theta_transformations h_val_subring_4 f c).2 hc1
    obtain ⟨m, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
      (x := (⟨c, hermitian_matrix_eq⟩ : h_val_subring_4.comap f)) (fun h => hc (by simpa using congrArg Subtype.val h)) hπ
    have hu1 := (is_unit_in_comap_iff_valuation_eq_one h_val_subring_4 f (u : h_val_subring_4.comap f)).1 u.isUnit
    have h3 := congrArg (fun z : h_val_subring_4.comap f => h_val_subring_4.valuation (f (z : K))) hu
    simp only [MulMemClass.coe_mul, SubmonoidClass.coe_pow, map_mul, map_pow] at h3
    refine ⟨m, ?_⟩
    calc h_val_subring_4.valuation (f c) = _ := h3
      _ = _ := by rw [hu1, one_mul]

end Trace

section Independence

variable {F N : Type*} [Field F] [Field N] [Algebra F N]

private lemma linear_independent_via_valuation_separation (h_val_subring_4 : ValuationSubring N) {ι : Type*}
    (x : ι → N) (hx : ∀ i, x i ≠ 0)
    (hd : ∀ i j (a b : F), a ≠ 0 → b ≠ 0 →
      h_val_subring_4.valuation (algebraMap F N a * x i) = h_val_subring_4.valuation (algebraMap F N b * x j) → i = j) :
    LinearIndependent F x := by
  classical
  rw [linearIndependent_iff']
  intro s g hsum i hi
  by_contra hgi
  have log_height_bound_2 : ∀ j, g j • x j = algebraMap F N (g j) * x j := fun j => Algebra.smul_def _ _
  set t := s.filter (fun j => g j ≠ 0) with ht
  have is_match_at : i ∈ t := Finset.mem_filter.2 ⟨hi, hgi⟩
  obtain ⟨k, theorem_implies, h_conclusion⟩ :=
    t.exists_max_image (fun j => h_val_subring_4.valuation (algebraMap F N (g j) * x j)) ⟨i, is_match_at⟩
  have hk : g k ≠ 0 := (Finset.mem_filter.1 theorem_implies).2
  have h_sum_eq_zero_3 : ∑ j ∈ t, algebraMap F N (g j) * x j = 0 := by
    simp_rw [log_height_bound_2] at hsum
    rw [← hsum, ht, Finset.sum_filter_of_ne]
    intro j _ hj h0
    exact hj (by rw [h0, map_zero, zero_mul])
  have transition_matrix_existence : h_val_subring_4.valuation (algebraMap F N (g k) * x k) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 (mul_ne_zero ((map_ne_zero _).2 hk) (hx k))
  have h_prod_bound : h_val_subring_4.valuation (∑ j ∈ t.erase k, algebraMap F N (g j) * x j) <
      h_val_subring_4.valuation (algebraMap F N (g k) * x k) := by
    refine Valuation.map_sum_lt _ transition_matrix_existence (fun j hj => lt_of_le_of_ne ?_ ?_)
    · exact h_conclusion j (Finset.mem_of_mem_erase hj)
    · intro h
      exact Finset.ne_of_mem_erase hj
        (hd j k (g j) (g k) (Finset.mem_filter.1 (Finset.mem_of_mem_erase hj)).2 hk h)
  rw [← Finset.add_sum_erase t _ theorem_implies] at h_sum_eq_zero_3
  have := Valuation.map_add_eq_of_lt_left _ h_prod_bound
  rw [h_sum_eq_zero_3, map_zero] at this
  exact transition_matrix_existence this.symm

private lemma valuation_power_ratio_identity_gaussian_theta_transformations (h_val_subring_4 : ValuationSubring N) {x : N} (hx : x ≠ 0) (a b : F)
    (hb : b ≠ 0) (i d : ℕ)
    (h : h_val_subring_4.valuation (algebraMap F N a * x ^ i) = h_val_subring_4.valuation (algebraMap F N b * x ^ (i + d))) :
    h_val_subring_4.valuation (x ^ d) = h_val_subring_4.valuation (algebraMap F N (a / b)) := by
  have hxi : h_val_subring_4.valuation (x ^ i) ≠ 0 := (Valuation.ne_zero_iff _).2 (pow_ne_zero _ hx)
  have hb' : h_val_subring_4.valuation (algebraMap F N b) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 hb)
  simp only [pow_add, map_mul] at h
  rw [← mul_assoc, mul_right_comm (h_val_subring_4.valuation (algebraMap F N b))] at h
  have h2 := mul_right_cancel₀ hxi h
  rw [map_div₀, map_div₀, h2, mul_div_cancel_left₀ _ hb']

private lemma valuation_power_in_subfield [FiniteDimensional F N] (h_val_subring_4 : ValuationSubring N) {x : N}
    (hx : x ≠ 0) :
    ∃ k : ℕ, 0 < k ∧ ∃ a : F, a ≠ 0 ∧ h_val_subring_4.valuation (x ^ k) = h_val_subring_4.valuation (algebraMap F N a) := by
  by_contra hno
  push Not at hno
  have hli : LinearIndependent F (fun i : Fin (finrank F N + 1) => x ^ (i : ℕ)) := by
    refine linear_independent_via_valuation_separation h_val_subring_4 _ (fun i => pow_ne_zero _ hx) ?_
    intro i j a b ha hb h
    by_contra hij
    rcases lt_or_gt_of_ne (Fin.val_injective.ne hij) with hlt | hlt
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hlt
      rw [hd, add_assoc] at h
      exact hno (d + 1) (Nat.succ_pos d) (a / b) (div_ne_zero ha hb)
        (valuation_power_ratio_identity_gaussian_theta_transformations h_val_subring_4 hx a b hb _ _ h)
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hlt
      rw [hd, add_assoc] at h
      exact hno (d + 1) (Nat.succ_pos d) (b / a) (div_ne_zero hb ha)
        (valuation_power_ratio_identity_gaussian_theta_transformations h_val_subring_4 hx b a ha _ _ h.symm)
  have := hli.fintype_card_le_finrank
  simp at this

end Independence

private theorem dvr_comap_preserved_under_extension {L' N : Type} [Field L'] [Field N]
    [Algebra L' N] (F : IntermediateField L' N) (h_val_subring_4 : ValuationSubring N) [FiniteDimensional F N]
    (hA : IsDiscreteValuationRing (h_val_subring_4.comap (algebraMap F N)))
    (E : IntermediateField L' N) (hFE : F ≤ E) :
    IsDiscreteValuationRing (h_val_subring_4.comap (algebraMap E N)) := by
  classical
  obtain ⟨p, hp0, hp1, uniformizer_prop⟩ := exists_uniformizer_in_dvr_comap h_val_subring_4 (algebraMap F N) hA
  set P : N := algebraMap F N p with hP
  have hP0 : h_val_subring_4.valuation P ≠ 0 := (Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 hp0)
  have h_one_le_prod : P ∈ E := hFE p.2
  have spectrum_map_composition : ∀ c : F, c ≠ 0 → h_val_subring_4.valuation (algebraMap F N c) < 1 →
      h_val_subring_4.valuation (algebraMap F N c) ≤ h_val_subring_4.valuation P := by
    intro c hc hc1
    obtain ⟨m, hm⟩ := uniformizer_prop c hc hc1.le
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · rw [hm, h0, pow_zero] at hc1
      exact absurd hc1 (lt_irrefl 1)
    · rw [hm]
      calc _ ≤ h_val_subring_4.valuation P ^ 1 := pow_le_pow_right_of_le_one' hp1.le hpos
        _ = _ := pow_one _
  have hsep : ∀ γ δ : h_val_subring_4.ValueGroup, h_val_subring_4.valuation P ≤ γ → δ < 1 → γ < δ →
      ∀ a b : F, a ≠ 0 → b ≠ 0 →
        h_val_subring_4.valuation (algebraMap F N a) * γ ≠ h_val_subring_4.valuation (algebraMap F N b) * δ := by
    intro γ δ hγ hδ h_sum_bound_29 a b ha hb h
    have hva : h_val_subring_4.valuation (algebraMap F N a) ≠ 0 :=
      (Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 ha)
    have hc : h_val_subring_4.valuation (algebraMap F N (b / a)) * δ = γ := by
      rw [map_div₀, map_div₀, div_mul_eq_mul_div, ← h, mul_div_cancel_left₀ _ hva]
    have hc1 : h_val_subring_4.valuation (algebraMap F N (b / a)) < 1 := by
      by_contra independent_on_Z
      push Not at independent_on_Z
      have : δ ≤ γ := by
        rw [← hc]
        exact le_mul_of_one_le_left' independent_on_Z
      exact absurd h_sum_bound_29 (not_lt.2 this)
    have hcp := spectrum_map_composition _ (div_ne_zero hb ha) hc1
    have : γ < h_val_subring_4.valuation P :=
      calc γ = _ := hc.symm
        _ ≤ h_val_subring_4.valuation P * δ := by gcongr
        _ < h_val_subring_4.valuation P := mul_lt_of_lt_one_right (zero_lt_iff.2 hP0) hδ
    exact absurd hγ (not_le.2 this)
  set T : Set h_val_subring_4.ValueGroup :=
    {γ | ∃ y ∈ E, h_val_subring_4.valuation y = γ ∧ h_val_subring_4.valuation P ≤ γ ∧ γ < 1} with hT
  have hTfin : T.Finite := by
    by_contra hinf
    obtain ⟨s, h_mul_le_16, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf (finrank F N + 1)
    have hmem : ∀ γ : s, ∃ y ∈ E, h_val_subring_4.valuation y = γ ∧ h_val_subring_4.valuation P ≤ γ ∧
        (γ : h_val_subring_4.ValueGroup) < 1 :=
      fun γ => h_mul_le_16 γ.2
    choose y h_y_witness_2 hyv hyp hy1 using hmem
    have hli : LinearIndependent F y := by
      refine linear_independent_via_valuation_separation h_val_subring_4 y (fun γ h => ?_) ?_
      · have := hyv γ
        rw [h, map_zero] at this
        exact hP0 (le_antisymm (this ▸ hyp γ) zero_le)
      · intro γ δ a b ha hb h
        rw [map_mul, map_mul, hyv, hyv] at h
        rcases lt_trichotomy (γ : h_val_subring_4.ValueGroup) δ with hlt | heq | hgt
        · exact absurd h (hsep _ _ (hyp γ) (hy1 δ) hlt a b ha hb)
        · exact Subtype.ext heq
        · exact absurd h.symm (hsep _ _ (hyp δ) (hy1 γ) hgt b a hb ha)
    have := hli.fintype_card_le_finrank
    simp [hcard] at this
  have wronskian_vanishing_membership : h_val_subring_4.valuation P ∈ T := ⟨P, h_one_le_prod, rfl, le_rfl, hp1⟩
  obtain ⟨γ₀, ⟨ϖ, h_varpi_witness_2, max_image_witness_2, h_prime_bound_2, h_gamma_bound_6⟩, hmax⟩ := Set.exists_max_image T id hTfin ⟨_, wronskian_vanishing_membership⟩
  have h_diag_bound_2 : γ₀ ≠ 0 := fun h => hP0 (le_antisymm (h ▸ h_prime_bound_2) zero_le)
  have h_varpi_ne_zero : ϖ ≠ 0 := fun h => h_diag_bound_2 (by rw [← max_image_witness_2, h, map_zero])
  have valuation_bound_5 : ∀ y ∈ E, h_val_subring_4.valuation y < 1 → h_val_subring_4.valuation y ≤ γ₀ := by
    intro y hy hy1
    by_cases h_deriv_approx : h_val_subring_4.valuation P ≤ h_val_subring_4.valuation y
    · exact hmax _ ⟨y, hy, rfl, h_deriv_approx, hy1⟩
    · exact (lt_of_not_ge h_deriv_approx).le.trans h_prime_bound_2
  have ideal_restriction_norm_bound : ∀ y : N, y ≠ 0 → h_val_subring_4.valuation y ≤ 1 → ∃ M : ℕ, γ₀ ^ M ≤ h_val_subring_4.valuation y := by
    intro y hy0 hy1
    obtain ⟨k, hk, a, ha, hya⟩ := valuation_power_in_subfield (F := F) h_val_subring_4 hy0
    rw [map_pow] at hya
    obtain ⟨m, hm⟩ := uniformizer_prop a ha (by rw [← hya]; exact pow_le_one' hy1 k)
    obtain ⟨k', hk', c, hc, h_valuation_power_2⟩ := valuation_power_in_subfield (F := F) h_val_subring_4 h_varpi_ne_zero
    rw [map_pow, max_image_witness_2] at h_valuation_power_2
    have hc1 : h_val_subring_4.valuation (algebraMap F N c) < 1 := by
      rw [← h_valuation_power_2]
      exact pow_lt_one₀ zero_le h_gamma_bound_6 hk'.ne'
    have next_witness := spectrum_map_composition c hc hc1
    refine ⟨k' * m, ?_⟩
    calc γ₀ ^ (k' * m) = (γ₀ ^ k') ^ m := pow_mul _ _ _
      _ ≤ h_val_subring_4.valuation P ^ m := by rw [h_valuation_power_2]; gcongr
      _ = h_val_subring_4.valuation y ^ k := by rw [← hm, hya]
      _ ≤ h_val_subring_4.valuation y ^ 1 := pow_le_pow_right_of_le_one' hy1 hk
      _ = h_val_subring_4.valuation y := pow_one _
  have house_pow_le_pow_house : ∀ y ∈ E, y ≠ 0 → h_val_subring_4.valuation y ≤ 1 → ∃ n : ℕ, h_val_subring_4.valuation y = γ₀ ^ n := by
    intro y h_y_witness_2 hy0 hy1
    have hex : ∃ M : ℕ, ¬ h_val_subring_4.valuation y ≤ γ₀ ^ (M + 1) := by
      obtain ⟨M, hM⟩ := ideal_restriction_norm_bound y hy0 hy1
      exact ⟨M, not_le.2 ((pow_lt_pow_right_of_lt_one₀ (zero_lt_iff.2 h_diag_bound_2) h_gamma_bound_6
        (Nat.lt_succ_self M)).trans_le hM)⟩
    refine ⟨Nat.find hex, ?_⟩
    set n := Nat.find hex with hn
    have app_le_step_of_nonzero_pair : h_val_subring_4.valuation y ≤ γ₀ ^ n := by
      rcases Nat.eq_zero_or_pos n with h0 | hpos
      · rw [h0, pow_zero]
        exact hy1
      · obtain ⟨n', hn'⟩ := Nat.exists_eq_add_of_lt hpos
        have := Nat.find_min hex (show n' < Nat.find hex by omega)
        rw [not_not] at this
        rw [hn', zero_add]
        exact this
    refine le_antisymm app_le_step_of_nonzero_pair (not_lt.1 fun hlt => ?_)
    have h_z_bounded : y / ϖ ^ n ∈ E := div_mem h_y_witness_2 (pow_mem h_varpi_witness_2 n)
    have hyz : h_val_subring_4.valuation y = h_val_subring_4.valuation (y / ϖ ^ n) * γ₀ ^ n := by
      have h5 : h_val_subring_4.valuation (y / ϖ ^ n * ϖ ^ n) = h_val_subring_4.valuation y := by
        rw [div_mul_cancel₀ _ (pow_ne_zero _ h_varpi_ne_zero)]
      rw [map_mul, map_pow, max_image_witness_2] at h5
      exact h5.symm
    have coordinate_satisfies_H : h_val_subring_4.valuation (y / ϖ ^ n) < 1 := by
      by_contra independent_on_Z
      push Not at independent_on_Z
      have : γ₀ ^ n ≤ h_val_subring_4.valuation y := by
        rw [hyz]
        exact le_mul_of_one_le_left' independent_on_Z
      exact absurd hlt (not_lt.2 this)
    have h_coord_satisfies := valuation_bound_5 _ h_z_bounded coordinate_satisfies_H
    have hfin : h_val_subring_4.valuation y ≤ γ₀ ^ (n + 1) := by
      rw [hyz, pow_succ']
      gcongr
    exact Nat.find_spec hex hfin
  have h_mem_comap : (⟨ϖ, h_varpi_witness_2⟩ : E) ∈ h_val_subring_4.comap (algebraMap E N) :=
    (mem_comap_iff_valuation_le_one_gaussian_theta_transformations h_val_subring_4 _ _).2 (max_image_witness_2 ▸ h_gamma_bound_6.le)
  set B := h_val_subring_4.comap (algebraMap E N) with hB
  let w : B := ⟨⟨ϖ, h_varpi_witness_2⟩, h_mem_comap⟩
  have hwv : h_val_subring_4.valuation (algebraMap E N (w : E)) = γ₀ := max_image_witness_2
  have padic_val_bound : ∀ b : B, h_val_subring_4.valuation (algebraMap E N (b : E)) ≤ 1 :=
    fun b => (mem_comap_iff_valuation_le_one_gaussian_theta_transformations h_val_subring_4 _ _).1 b.2
  have hirr : Irreducible w := by
    refine irreducible_iff.2 ⟨fun hu => ?_, fun a b hab => ?_⟩
    · rw [is_unit_in_comap_iff_valuation_eq_one, hwv] at hu
      exact absurd hu h_gamma_bound_6.ne
    · by_contra norm_sq_eq_4
      push Not at norm_sq_eq_4
      have imaginary_part_inequality : h_val_subring_4.valuation (algebraMap E N (a : E)) < 1 :=
        lt_of_le_of_ne (padic_val_bound a) (fun h => norm_sq_eq_4.1 ((is_unit_in_comap_iff_valuation_eq_one h_val_subring_4 _ a).2 h))
      have hb1 : h_val_subring_4.valuation (algebraMap E N (b : E)) < 1 :=
        lt_of_le_of_ne (padic_val_bound b) (fun h => norm_sq_eq_4.2 ((is_unit_in_comap_iff_valuation_eq_one h_val_subring_4 _ b).2 h))
      have main_implication_one_holds_number_theoretic_transfer := valuation_bound_5 _ (a : E).2 imaginary_part_inequality
      have hb2 := valuation_bound_5 _ (b : E).2 hb1
      have h3 := congrArg (fun z : B => h_val_subring_4.valuation (algebraMap E N (z : E))) hab
      simp only [MulMemClass.coe_mul, map_mul] at h3
      rw [hwv] at h3
      have : γ₀ < γ₀ :=
        calc γ₀ = _ := h3
          _ ≤ γ₀ * γ₀ := mul_le_mul' main_implication_one_holds_number_theoretic_transfer hb2
          _ < γ₀ := mul_lt_of_lt_one_right (zero_lt_iff.2 h_diag_bound_2) h_gamma_bound_6
      exact lt_irrefl _ this
  refine IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
    ⟨w, hirr, fun {x} hx => ?_⟩
  have hxE : ((x : E) : N) ∈ E := (x : E).2
  have hx0 : ((x : E) : N) ≠ 0 := by
    intro h
    apply hx
    ext
    simpa using h
  obtain ⟨n, hn⟩ := house_pow_le_pow_house _ hxE hx0 (padic_val_bound x)
  have hw0 : (w : E) ≠ 0 := by
    intro h
    apply h_varpi_ne_zero
    simpa [w] using congrArg (fun e : E => (e : N)) h
  have hn' : h_val_subring_4.valuation (algebraMap E N (x : E)) = γ₀ ^ n := hn
  have complex_sign_to_zmod2 : h_val_subring_4.valuation (algebraMap E N ((x : E) / (w : E) ^ n)) = 1 := by
    rw [map_div₀, map_pow, map_div₀, map_pow, hwv, hn', div_self (pow_ne_zero _ h_diag_bound_2)]
  have huB : (x : E) / (w : E) ^ n ∈ B := (mem_comap_iff_valuation_le_one_gaussian_theta_transformations h_val_subring_4 _ _).2 complex_sign_to_zmod2.le
  have hu : IsUnit (⟨_, huB⟩ : B) := (is_unit_in_comap_iff_valuation_eq_one h_val_subring_4 _ _).2 complex_sign_to_zmod2
  refine ⟨n, hu.unit, Subtype.ext ?_⟩
  simp only [IsUnit.unit_spec, MulMemClass.coe_mul, SubmonoidClass.coe_pow]
  field_simp

theorem discrete_valuation_preserved_by_intermediate_extension_gaussian_theta_transformations_3 : discrete_valuation_preserved_by_intermediate_extension_gaussian_theta_transformations_2 := by
  intro L' N _ _ _ _ F h_val_subring_4 hfin hA E hFE
  exact dvr_comap_preserved_under_extension F h_val_subring_4 hA E hFE

end bounded_height_framework_2.gaussian_theta_transformations
