import Proofs.derivation_valuation_complex

noncomputable section

namespace bounded_height_framework.derivation_valuation_complex

open Classical

namespace padic_alg_cl_norm

def band_bounded_set (p : ℕ) [Fact p.Prime] (ζ : PadicAlgCl p) : Subring (PadicAlgCl p) :=
  Subring.closure (insert ζ (algebraMap ℚ_[p] (PadicAlgCl p) '' {b | ‖b‖ ≤ 1}))

def valuation_structure_valuation_core_properties (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    (l : PadicAlgCl p → PadicAlgCl p) : Prop :=
  (∀ a ∈ F, ∀ b ∈ F, a ≠ 0 → b ≠ 0 → ‖l (a * b) - l a - l b‖ ≤ ‖(p : PadicAlgCl p)‖) ∧
  (∀ a ∈ F, ∀ b ∈ F,
    ‖(a + b) * l (a + b) - a * l a - b * l b‖ ≤ ‖(p : PadicAlgCl p)‖ * max ‖a‖ ‖b‖) ∧
  ‖l p - 1‖ ≤ ‖(p : PadicAlgCl p)‖ ∧
  ∀ b : ℚ_[p], ‖b‖ = 1 → ‖l (algebraMap ℚ_[p] (PadicAlgCl p) b)‖ ≤ ‖(p : PadicAlgCl p)‖

def Frame (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p)) (e m : ℕ)
    (ζ π : PadicAlgCl p) (u : Polynomial (PadicAlgCl p)) : Prop :=
  0 < e ∧ 0 < m ∧ ¬ p ∣ m ∧ ζ ^ m = 1 ∧ ζ ∈ F ∧ π ∈ F ∧
  (∀ k, u.coeff k ∈ band_bounded_set p ζ) ∧ u.natDegree < e ∧
  π ^ e = (p : PadicAlgCl p) * u.eval π ∧ ‖u.eval π‖ = 1 ∧
  (∀ x ∈ F, ‖x‖ ≤ 1 →
    ∃ U : Polynomial (PadicAlgCl p), (∀ k, U.coeff k ∈ band_bounded_set p ζ) ∧ x = U.eval π) ∧
  (∀ G : Polynomial (PadicAlgCl p), (∀ k, G.coeff k ∈ band_bounded_set p ζ) → G.eval π = 0 →
    ∃ S : Polynomial (PadicAlgCl p), (∀ k, S.coeff k ∈ band_bounded_set p ζ) ∧
      G = (Polynomial.X ^ e - Polynomial.C (p : PadicAlgCl p) * u) * S) ∧
  ∀ x ∈ F, x ≠ 0 → ∃ n : ℤ, ‖x‖ = ‖π‖ ^ n

theorem exists_algebraic_generator_over_q_p (p : ℕ) [Fact p.Prime] (x : PadicAlgCl p) :
    ∃ y : PadicAlgCl p, IsAlgebraic ℚ y ∧ x ∈ IntermediateField.adjoin ℚ_[p] {y} := by
  have : IsKrasner ℚ_[p] (PadicAlgCl p) := IsKrasner.of_completeSpace ℚ_[p] (PadicAlgCl p)
  have hxi : IsIntegral ℚ_[p] x := Algebra.IsIntegral.isIntegral x
  have minpoly_monic : (minpoly ℚ_[p] x).Monic := minpoly.monic hxi
  have h_minpoly_aeval : (minpoly ℚ_[p] x).aeval x = 0 := minpoly.aeval ℚ_[p] x
  have h_minpoly_deg_ne_zero : (minpoly ℚ_[p] x).natDegree ≠ 0 := (minpoly.natDegree_pos hxi).ne'
  let S : Finset (PadicAlgCl p) :=
    {z ∈ ((minpoly ℚ_[p] x).rootSet (PadicAlgCl p)).toFinset | z ≠ x}
  let δ : ℝ := if hS : S.Nonempty then Finset.min' (S.image fun z => ‖x - z‖)
      (Finset.image_nonempty.mpr hS) else 1
  have norm_sub_le : ∀ x' : PadicAlgCl p, IsConjRoot ℚ_[p] x x' → x ≠ x' → δ ≤ ‖x - x'‖ := by
    intro x' conj ne
    by_cases hS : S.Nonempty <;> simp only [hS, ↓reduceDIte, δ]
    · apply Finset.min'_le (S.image fun z => ‖x - z‖) (‖x - x'‖)
      apply Finset.mem_image_of_mem
      simp only [Finset.mem_filter, Set.mem_toFinset, S]
      rw [← isConjRoot_iff_mem_minpoly_rootSet hxi]
      exact ⟨conj, ne.symm⟩
    · simp only [ne_eq, Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff,
        Set.mem_toFinset, not_not, S] at hS
      rw [isConjRoot_iff_mem_minpoly_rootSet hxi] at conj
      exact (ne (hS conj).symm).elim
  have δpos : δ > 0 := by
    by_cases hS : S.Nonempty <;> simp only [hS, ↓reduceDIte, δ]
    · simp only [gt_iff_lt, Finset.lt_min'_iff, Finset.mem_image, forall_exists_index, and_imp,
        forall_apply_eq_imp_iff₂]
      rintro a' ha'
      simp only [Finset.mem_filter, Set.mem_toFinset, S] at ha'
      rw [norm_pos_iff, sub_ne_zero]
      exact ha'.2.symm
    · linarith
  have hε : (δ / (max ‖x‖ 1)) ^ (minpoly ℚ_[p] x).natDegree
      / ((minpoly ℚ_[p] x).natDegree + 1) > 0 := by positivity
  obtain ⟨g, gmon, limit_valuation, h_limit⟩ :=
    Polynomial.exists_monic_and_natDegree_eq_and_norm_map_algebraMap_coeff_sub_lt (K := ℚ)
      (Padic.denseRange_ratCast p) minpoly_monic hε
  obtain ⟨b, hb, hab⟩ := Polynomial.exists_aroots_norm_sub_lt_of_norm_coeff_sub_lt
      (L := PadicAlgCl p) hε h_minpoly_aeval minpoly_monic (gmon.map _)
      (by rw [Polynomial.natDegree_map]; exact limit_valuation.symm) h_limit (IsAlgClosed.splits _)
  have hab : ‖x - b‖ < δ := by
    rw [← Real.rpow_natCast, ← mul_comm_div, div_self, one_mul,
        ← Real.rpow_mul (div_pos δpos (by positivity)).le, mul_inv_cancel₀] at hab
    · simpa [mul_assoc, div_mul_cancel₀ _ (by positivity : (max ‖x‖ 1) > 0).ne'] using hab
    · simp [h_minpoly_deg_ne_zero]
    · positivity
  refine ⟨b, ⟨g, gmon.ne_zero, ?_⟩, ?_⟩
  · have h := (Polynomial.mem_aroots'.mp hb).2
    rwa [Polynomial.aeval_map_algebraMap] at h
  · exact IsKrasner.krasner (minpoly.irreducible hxi).separable (IsAlgClosed.splits _)
      (Algebra.IsIntegral.isIntegral b) fun x' h1 h2 => lt_of_lt_of_le hab (norm_sub_le x' h1 h2)

theorem exists_exhaustive_finite_dim_chain (p : ℕ) [Fact p.Prime] :
    ∃ Fs : ℕ → IntermediateField ℚ_[p] (PadicAlgCl p), Monotone Fs ∧
      (∀ n, FiniteDimensional ℚ_[p] (Fs n)) ∧ ∀ x, ∃ n, x ∈ Fs n := by
  obtain ⟨e, he⟩ := (Algebraic.countable ℚ (PadicAlgCl p)).exists_eq_range
    ⟨0, isAlgebraic_zero⟩
  refine ⟨fun n => IntermediateField.adjoin ℚ_[p] (e '' Set.Iic n), ?_, ?_, ?_⟩
  · intro m n hmn
    exact IntermediateField.adjoin.mono _ _ _ (Set.image_mono (Set.Iic_subset_Iic.mpr hmn))
  · intro n
    have : Finite (e '' Set.Iic n) := ((Set.finite_Iic n).image e).to_subtype
    exact IntermediateField.finiteDimensional_adjoin fun z _ => Algebra.IsIntegral.isIntegral z
  · intro x
    obtain ⟨y, hy, hxy⟩ := exists_algebraic_generator_over_q_p p x
    have hy' : y ∈ Set.range e := he ▸ hy
    obtain ⟨n, rfl⟩ := hy'
    refine ⟨n, IntermediateField.adjoin.mono _ _ _ ?_ hxy⟩
    exact Set.singleton_subset_iff.mpr ⟨n, Set.mem_Iic.mpr le_rfl, rfl⟩

theorem norm_power_is_power_of_p (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    [FiniteDimensional ℚ_[p] F] (x : PadicAlgCl p) (hx : x ∈ F) (hx0 : x ≠ 0) :
    ∃ k : ℤ, ‖x‖ ^ Module.finrank ℚ_[p] F = (p : ℝ) ^ (-k) := by
  set y : F := ⟨x, hx⟩
  have hyi : IsIntegral ℚ_[p] y := Algebra.IsIntegral.isIntegral y
  have hdvd := minpoly.degree_dvd hyi
  rw [IntermediateField.minpoly_eq] at hdvd
  obtain ⟨c, hc⟩ := hdvd
  have hxi : IsIntegral ℚ_[p] x := (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  have hd : 0 < (minpoly ℚ_[p] x).natDegree := minpoly.natDegree_pos hxi
  have h1 : ‖x‖ = ‖(minpoly ℚ_[p] x).coeff 0‖ ^ (1 / ((minpoly ℚ_[p] x).natDegree : ℝ)) := by
    rw [← PadicAlgCl.spectralNorm_eq]
    exact spectralNorm.spectralNorm_eq_norm_coeff_zero_rpow ℚ_[p] (PadicAlgCl p) x
  have h2 : ‖x‖ ^ (minpoly ℚ_[p] x).natDegree = ‖(minpoly ℚ_[p] x).coeff 0‖ := by
    rw [h1, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
    have : (1 / ((minpoly ℚ_[p] x).natDegree : ℝ)) * ((minpoly ℚ_[p] x).natDegree : ℝ) = 1 := by
      field_simp
    rw [this, Real.rpow_one]
  have hc0 : (minpoly ℚ_[p] x).coeff 0 ≠ 0 := minpoly.coeff_zero_ne_zero hxi hx0
  refine ⟨((minpoly ℚ_[p] x).coeff 0).valuation * c, ?_⟩
  rw [hc, pow_mul, h2, Padic.norm_eq_zpow_neg_valuation hc0, ← zpow_natCast, ← zpow_mul]
  congr 1
  ring

theorem norm_combination_in_field (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    (D : ℕ) (x y : PadicAlgCl p) (hx : x ∈ F) (hy : y ∈ F) (hx0 : x ≠ 0) (hy0 : y ≠ 0)
    (a b q : ℤ) (ha : ‖x‖ ^ D = (p : ℝ) ^ (-a)) (hb : ‖y‖ ^ D = (p : ℝ) ^ (-b)) :
    x * y ^ q ∈ F ∧ x * y ^ q ≠ 0 ∧ ‖x * y ^ q‖ ^ D = (p : ℝ) ^ (-(a + b * q)) := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  refine ⟨F.mul_mem hx (zpow_mem hy q), mul_ne_zero hx0 (zpow_ne_zero q hy0), ?_⟩
  rw [norm_mul, norm_zpow, mul_pow, ha, ← zpow_natCast, ← zpow_mul, mul_comm _ (D : ℤ),
    zpow_mul, zpow_natCast, hb, ← zpow_mul, ← zpow_add₀ hp0]
  congr 1
  ring

theorem exists_uniformizer_with_valuation_surjectivity (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    [FiniteDimensional ℚ_[p] F] :
    ∃ π ∈ F, ∃ e : ℕ, 0 < e ∧ ‖π‖ ^ e = ‖(p : PadicAlgCl p)‖ ∧
      ∀ x ∈ F, x ≠ 0 → ∃ n : ℤ, ‖x‖ = ‖π‖ ^ n := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (p : ℝ) ≠ 0 := by positivity
  set D := Module.finrank ℚ_[p] F with hd_def
  have hD : 0 < D := Module.finrank_pos
  have uniformizer_prop : (p : PadicAlgCl p) ∈ F := IntermediateField.natCast_mem F p
  have hpne : (p : PadicAlgCl p) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hpn : ‖(p : PadicAlgCl p)‖ = (p : ℝ)⁻¹ := by
    rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p))]
    exact (PadicAlgCl.norm_extends p (p : ℚ_[p])).trans Padic.norm_p
  have h_dvd_discr : ‖(p : PadicAlgCl p)‖ ^ D = (p : ℝ) ^ (-(D : ℤ)) := by
    rw [hpn, inv_pow, zpow_neg, zpow_natCast]
  have hex : ∃ n : ℕ, 0 < n ∧ ∃ x ∈ F, x ≠ 0 ∧ ‖x‖ ^ D = (p : ℝ) ^ (-(n : ℤ)) :=
    ⟨D, hD, _, uniformizer_prop, hpne, h_dvd_discr⟩
  set g := Nat.find hex with g_def_2
  obtain ⟨hg0, π, h_pi_base_change, pi_ne_zero_2, h_pi⟩ := Nat.find_spec hex
  have log_height_division_bound : ∀ x ∈ F, x ≠ 0 → ∀ k : ℤ, ‖x‖ ^ D = (p : ℝ) ^ (-k) → ∃ n : ℤ, k = g * n := by
    intro x hx hx0 k hk
    obtain ⟨hm, hm0, h_mul_bound⟩ := norm_combination_in_field p F D x π hx h_pi_base_change hx0 pi_ne_zero_2 k g (-(k / g)) hk h_pi
    have hg : (g : ℤ) ≠ 0 := by exact_mod_cast hg0.ne'
    have hr : k + g * -(k / g) = k % g := by rw [Int.emod_def]; ring
    rw [hr] at h_mul_bound
    have hr0 : 0 ≤ k % g := Int.emod_nonneg k hg
    have place_log_norm_eq : k % g < g := Int.emod_lt_of_pos k (by exact_mod_cast hg0)
    by_cases hz : k % g = 0
    · have h_k_le_g := Int.mul_ediv_add_emod k g
      exact ⟨k / g, by linarith⟩
    · exfalso
      have hpos : 0 < (k % g).toNat := by omega
      have hlt : (k % g).toNat < g := by omega
      refine Nat.find_min hex hlt ⟨hpos, _, hm, hm0, ?_⟩
      rw [Int.toNat_of_nonneg hr0]
      exact h_mul_bound
  obtain ⟨e, he⟩ := log_height_division_bound _ uniformizer_prop hpne D h_dvd_discr
  have he0 : 0 < e := by
    have : (0 : ℤ) < g * e := by rw [← he]; exact_mod_cast hD
    exact pos_of_mul_pos_right this (by exact_mod_cast hg0.le)
  have h_pi_pow_ne_zero : 0 < ‖π‖ := norm_pos_iff.mpr pi_ne_zero_2
  refine ⟨π, h_pi_base_change, e.toNat, by omega, ?_, ?_⟩
  · refine (pow_left_inj₀ (by positivity) (norm_nonneg _) hD.ne').mp ?_
    rw [h_dvd_discr, ← pow_mul, mul_comm, pow_mul, h_pi, ← zpow_natCast, ← zpow_mul,
      Int.toNat_of_nonneg he0.le, he]
    congr 1
    ring
  · intro x hx hx0
    obtain ⟨k, hk⟩ := norm_power_is_power_of_p p F x hx hx0
    obtain ⟨n, hn⟩ := log_height_division_bound x hx hx0 k hk
    refine ⟨n, (pow_left_inj₀ (norm_nonneg _) (zpow_nonneg (norm_nonneg _) n) hD.ne').mp ?_⟩
    rw [hk, ← zpow_natCast, ← zpow_mul, mul_comm n, zpow_mul,
      zpow_natCast, h_pi, ← zpow_mul, hn]
    congr 1
    ring

theorem norm_algebra_map_eq_norm {p : ℕ} [Fact p.Prime] (x : ℚ_[p]) :
    ‖algebraMap ℚ_[p] (PadicAlgCl p) x‖ = ‖x‖ :=
  PadicAlgCl.norm_extends p x

theorem norm_p_eq_inv_p_padic_alg_cl_norm (p : ℕ) [Fact p.Prime] : ‖(p : PadicAlgCl p)‖ = (p : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), norm_algebra_map_eq_norm, Padic.norm_p]

theorem norm_p_lt_one_padic_alg_cl_norm (p : ℕ) [Fact p.Prime] : ‖(p : PadicAlgCl p)‖ < 1 := by
  rw [norm_p_eq_inv_p_padic_alg_cl_norm]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)

theorem norm_p_pos_padic_alg_cl_norm (p : ℕ) [Fact p.Prime] : 0 < ‖(p : PadicAlgCl p)‖ := by
  rw [norm_p_eq_inv_p_padic_alg_cl_norm]
  exact inv_pos.mpr (by exact_mod_cast (Fact.out : p.Prime).pos)

theorem padic_nat_coe_norm_eq_one {p : ℕ} [Fact p.Prime] (n : ℕ) (h : ¬ p ∣ n) :
    ‖(n : PadicAlgCl p)‖ = 1 := by
  rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), norm_algebra_map_eq_norm]
  exact Padic.norm_natCast_eq_one_iff.mpr ((Nat.Prime.coprime_iff_not_dvd Fact.out).mpr h)

theorem padic_nat_coe_norm_le_p {p : ℕ} [Fact p.Prime] (n : ℕ) (h : p ∣ n) :
    ‖(n : PadicAlgCl p)‖ ≤ ‖(p : PadicAlgCl p)‖ := by
  obtain ⟨c, rfl⟩ := h
  rw [Nat.cast_mul, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ c)

theorem root_of_unity_norm_eq_one {p : ℕ} [Fact p.Prime] (η : PadicAlgCl p) (m : ℕ) (hm : 0 < m)
    (hη : η ^ m = 1) : ‖η‖ = 1 := by
  have h : ‖η‖ ^ m = 1 := by rw [← norm_pow, hη, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hm.ne').mp h

theorem norm_pow_sub_one_le_norm_sub_one {p : ℕ} [Fact p.Prime] (x : PadicAlgCl p) (hx : ‖x‖ ≤ 1) (k : ℕ) :
    ‖x ^ k - 1‖ ≤ ‖x - 1‖ := by
  rw [← mul_geom_sum, norm_mul]
  refine mul_le_of_le_one_right (norm_nonneg _) ?_
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => ?_
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) hx

theorem primitive_root_of_unity_norm_sub_one {p : ℕ} [Fact p.Prime] (η : PadicAlgCl p) (m : ℕ) (pm_intertwining : ¬ p ∣ m)
    (hη : η ^ m = 1) (kernel_nonzero_3 : η ≠ 1) : ‖η - 1‖ = 1 := by
  have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; exact pm_intertwining (dvd_zero p))
  have h1 : ‖η‖ = 1 := root_of_unity_norm_eq_one η m hm hη
  have hle : ‖η - 1‖ ≤ 1 := by
    rw [sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans ?_
    rw [h1, norm_neg, norm_one, max_self]
  refine le_antisymm hle (not_lt.mp fun hlt => ?_)
  have hs : (∑ i ∈ Finset.range m, η ^ i) = 0 := by
    have h := geom_sum_mul η m
    rw [hη, sub_self] at h
    exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr kernel_nonzero_3)
  have term_ukhbto : (m : PadicAlgCl p) = ∑ i ∈ Finset.range m, (1 - η ^ i) := by
    rw [Finset.sum_sub_distrib, hs, sub_zero]
    simp
  have hlt' : ‖(m : PadicAlgCl p)‖ < 1 := by
    rw [term_ukhbto]
    refine (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg (η - 1))
      fun i _ => ?_).trans_lt hlt
    rw [norm_sub_rev]
    exact norm_pow_sub_one_le_norm_sub_one η h1.le i
  rw [padic_nat_coe_norm_eq_one m pm_intertwining] at hlt'
  exact lt_irrefl _ hlt'

theorem norm_pow_p_sub_pow_p_bound {p : ℕ} [Fact p.Prime] (a b : PadicAlgCl p) (hb : ‖b‖ ≤ 1) (t : ℝ)
    (ht : ‖a - b‖ ≤ t) (height_eq_one_when_in_ring : t ≤ 1) :
    ‖a ^ p - b ^ p‖ ≤ max (‖(p : PadicAlgCl p)‖ * t) (t ^ p) := by
  have hp := (Fact.out : p.Prime)
  have height_of_finite_family_nonneg : 0 ≤ t := (norm_nonneg _).trans ht
  have key : a ^ p - b ^ p = ∑ i ∈ Finset.range p,
      (a - b) ^ (i + 1) * b ^ (p - (i + 1)) * (p.choose (i + 1) : PadicAlgCl p) := by
    have h := add_pow (a - b) b p
    rw [sub_add_cancel] at h
    rw [h, Finset.sum_range_succ']
    simp
  rw [key]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (le_max_of_le_right (pow_nonneg height_of_finite_family_nonneg p)) fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  rw [norm_mul, norm_mul, norm_pow, norm_pow]
  have uniform_height_bound_for_large_k : ‖b‖ ^ (p - (i + 1)) ≤ 1 := pow_le_one₀ (norm_nonneg _) hb
  rcases Nat.lt_or_ge (i + 1) p with hlt | independent_on_Z
  · refine le_max_of_le_left ?_
    have h1 : ‖a - b‖ ^ (i + 1) ≤ t :=
      (pow_le_of_le_one (norm_nonneg _) (ht.trans height_eq_one_when_in_ring) (Nat.succ_ne_zero i)).trans ht
    have h2 : ‖((p.choose (i + 1) : ℕ) : PadicAlgCl p)‖ ≤ ‖(p : PadicAlgCl p)‖ :=
      padic_nat_coe_norm_le_p _ (hp.dvd_choose_self (Nat.succ_ne_zero i) hlt)
    calc ‖a - b‖ ^ (i + 1) * ‖b‖ ^ (p - (i + 1)) * ‖((p.choose (i + 1) : ℕ) : PadicAlgCl p)‖
        ≤ t * 1 * ‖(p : PadicAlgCl p)‖ := by
          gcongr
      _ = ‖(p : PadicAlgCl p)‖ * t := by ring
  · have hip : i + 1 = p := by omega
    refine le_max_of_le_right ?_
    rw [hip, Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one, norm_one, mul_one]
    exact pow_le_pow_left₀ (norm_nonneg _) ht p

theorem norm_pow_pn_sub_pow_pn_bound {p : ℕ} [Fact p.Prime] (τ : ℝ) (hτ : τ ≤ 1) (a b : PadicAlgCl p)
    (hb : ‖b‖ ≤ 1) (t : ℝ) (height_of_finite_family_nonneg : 0 ≤ t) (h_norm_le_tau : t ≤ τ) (hab : ‖a - b‖ ≤ t)
    (n : ℕ) :
    ‖a ^ (p ^ n) - b ^ (p ^ n)‖ ≤ (max ‖(p : PadicAlgCl p)‖ (τ ^ (p - 1))) ^ n * t := by
  have hp := (Fact.out : p.Prime)
  have g_nonzero_tau : 0 ≤ τ := height_of_finite_family_nonneg.trans h_norm_le_tau
  have h_last_bound : 0 ≤ max ‖(p : PadicAlgCl p)‖ (τ ^ (p - 1)) := le_max_of_le_left (norm_nonneg _)
  have l_ne_one : max ‖(p : PadicAlgCl p)‖ (τ ^ (p - 1)) ≤ 1 :=
    max_le (norm_p_lt_one_padic_alg_cl_norm p).le (pow_le_one₀ g_nonzero_tau hτ)
  induction n with
  | zero => simpa using hab
  | succ n ih =>
    set l := max ‖(p : PadicAlgCl p)‖ (τ ^ (p - 1))
    have hs0 : 0 ≤ l ^ n * t := mul_nonneg (pow_nonneg h_last_bound n) height_of_finite_family_nonneg
    have slice_membership : l ^ n * t ≤ τ := (mul_le_of_le_one_left height_of_finite_family_nonneg (pow_le_one₀ h_last_bound l_ne_one)).trans h_norm_le_tau
    have h := norm_pow_p_sub_pow_p_bound (a ^ (p ^ n)) (b ^ (p ^ n))
      (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hb) (l ^ n * t) ih (slice_membership.trans hτ)
    rw [pow_succ, pow_mul, pow_mul]
    refine h.trans (max_le ?_ ?_)
    · rw [pow_succ]
      have : ‖(p : PadicAlgCl p)‖ ≤ l := le_max_left _ _
      nlinarith
    · set s := l ^ n * t
      have hps : s ^ p = s ^ (p - 1) * s := by
        rw [← pow_succ, Nat.sub_add_cancel hp.one_le]
      have h1 : s ^ (p - 1) ≤ τ ^ (p - 1) := pow_le_pow_left₀ hs0 slice_membership _
      have h2 : τ ^ (p - 1) ≤ l := le_max_right _ _
      rw [hps, pow_succ]
      calc s ^ (p - 1) * s ≤ l * s := by gcongr; exact h1.trans h2
        _ = l ^ n * l * t := by ring

theorem exists_teichmuller_lift (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    [FiniteDimensional ℚ_[p] F] (N : ℕ) (hN : 0 < N) (x : PadicAlgCl p) (hx : x ∈ F)
    (hx1 : ‖x‖ ≤ 1) (hq : ‖x ^ (p ^ N) - x‖ < 1) :
    ∃ ω ∈ F, ω ^ (p ^ N) = ω ∧ ‖ω - x‖ < 1 := by
  have hp := (Fact.out : p.Prime)
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = ‖x ^ (p ^ N) - x‖ := ⟨_, rfl⟩
  rw [← hτ] at hq
  have g_nonzero_tau : 0 ≤ τ := hτ ▸ norm_nonneg _
  obtain ⟨l, hl⟩ : ∃ l, l = max ‖(p : PadicAlgCl p)‖ (τ ^ (p - 1)) := ⟨_, rfl⟩
  have h_last_bound : 0 ≤ l := hl ▸ le_max_of_le_left (norm_nonneg _)
  have l_ne_one : l < 1 := hl ▸ max_lt (norm_p_lt_one_padic_alg_cl_norm p)
    (pow_lt_one₀ g_nonzero_tau hq (by have := hp.two_le; omega))
  let s : ℕ → PadicAlgCl p := fun n => x ^ ((p ^ N) ^ n)
  have hs1 : ∀ n, ‖s n‖ ≤ 1 := fun n => by
    simp only [s, norm_pow]; exact pow_le_one₀ (norm_nonneg _) hx1
  have hsucc : ∀ n, s (n + 1) = s n ^ (p ^ N) := fun n => by
    simp only [s, pow_succ, pow_mul]
  have reduce_polynomial_identity_to_S : ∀ n, ‖s (n + 1) - s n‖ ≤ τ * l ^ n := by
    intro n
    induction n with
    | zero => simp [s, hτ]
    | succ n ih =>
      have e : s (n + 1 + 1) - s (n + 1) = s (n + 1) ^ (p ^ N) - s n ^ (p ^ N) := by
        rw [hsucc (n + 1), ← hsucc n]
      rw [e]
      have ht : τ * l ^ n ≤ τ := mul_le_of_le_one_right g_nonzero_tau (pow_le_one₀ h_last_bound l_ne_one.le)
      have h := norm_pow_pn_sub_pow_pn_bound τ hq.le (s (n + 1)) (s n) (hs1 _) (τ * l ^ n)
        (mul_nonneg g_nonzero_tau (pow_nonneg h_last_bound n)) ht ih N
      rw [← hl] at h
      refine h.trans ?_
      have : l ^ N ≤ l := pow_le_of_le_one h_last_bound l_ne_one.le hN.ne'
      calc l ^ N * (τ * l ^ n) ≤ l * (τ * l ^ n) := by gcongr
        _ = τ * l ^ (n + 1) := by ring
  have h_deriv_bound_3 : CauchySeq s := by
    refine cauchySeq_of_le_geometric l τ l_ne_one fun n => ?_
    rw [dist_eq_norm, norm_sub_rev]
    exact reduce_polynomial_identity_to_S n
  have hcomp : IsComplete ((F.toSubalgebra.toSubmodule : Set (PadicAlgCl p))) := by
    have : CompleteSpace F.toSubalgebra.toSubmodule := FiniteDimensional.complete ℚ_[p] _
    exact completeSpace_coe_iff_isComplete.mp this
  obtain ⟨ω, h_exists, hlim⟩ := cauchySeq_tendsto_of_isComplete hcomp
    (fun n => by show x ^ ((p ^ N) ^ n) ∈ F; exact pow_mem hx _) h_deriv_bound_3
  refine ⟨ω, h_exists, ?_, ?_⟩
  · have h1 : Filter.Tendsto (fun n => s (n + 1)) Filter.atTop (nhds ω) :=
      hlim.comp (Filter.tendsto_add_atTop_nat 1)
    have h2 : Filter.Tendsto (fun n => s (n + 1)) Filter.atTop (nhds (ω ^ (p ^ N))) := by
      simp_rw [hsucc]
      exact hlim.pow _
    exact tendsto_nhds_unique h2 h1
  · have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : ∀ n, ‖s n - x‖ ≤ τ := by
      intro n
      induction n with
      | zero => simp [s, g_nonzero_tau]
      | succ n ih =>
        rw [← sub_add_sub_cancel (s (n + 1)) (s n) x]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ih)
        exact (reduce_polynomial_identity_to_S n).trans (mul_le_of_le_one_right g_nonzero_tau (pow_le_one₀ h_last_bound l_ne_one.le))
    have ht : Filter.Tendsto (fun n => ‖s n - x‖) Filter.atTop (nhds ‖ω - x‖) :=
      (hlim.sub_const x).norm
    exact (le_of_tendsto' ht homogeneous_poly_eval_bound_galois_valuation_analytic_structure).trans_lt hq

def padic_integer_ring_padic_alg_cl_norm (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p)) :
    Subring (PadicAlgCl p) where
  carrier := {x | x ∈ F ∧ ‖x‖ ≤ 1}
  mul_mem' {a b} ha hb := ⟨F.mul_mem ha.1 hb.1, by
    rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) ha.2).trans hb.2⟩
  one_mem' := ⟨F.one_mem, norm_one.le⟩
  add_mem' {a b} ha hb := ⟨F.add_mem ha.1 hb.1,
    (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha.2 hb.2)⟩
  zero_mem' := ⟨F.zero_mem, by simp⟩
  neg_mem' {a} ha := ⟨F.neg_mem ha.1, by rw [norm_neg]; exact ha.2⟩

def padic_maximal_ideal (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p)) :
    Ideal (padic_integer_ring_padic_alg_cl_norm p F) where
  carrier := {x | ‖(x : PadicAlgCl p)‖ < 1}
  add_mem' {a b} ha hb := by
    show ‖((a : PadicAlgCl p) + b)‖ < 1
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ha hb)
  zero_mem' := by
    show ‖((0 : PadicAlgCl p))‖ < 1
    simp
  smul_mem' c {x} hx := by
    show ‖((c : PadicAlgCl p) * x)‖ < 1
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) c.2.2).trans_lt hx

theorem mem_maximal_ideal_iff_norm_lt_one_padic_alg_cl_norm {p : ℕ} [Fact p.Prime] {F : IntermediateField ℚ_[p] (PadicAlgCl p)}
    (x : padic_integer_ring_padic_alg_cl_norm p F) : x ∈ padic_maximal_ideal p F ↔ ‖(x : PadicAlgCl p)‖ < 1 := Iff.rfl

theorem padic_maximal_ideal_is_maximal (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p)) :
    (padic_maximal_ideal p F).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨fun h => ?_, fun J x hle hx hxJ => ?_⟩
  · rw [mem_maximal_ideal_iff_norm_lt_one_padic_alg_cl_norm] at h
    simp at h
  · rw [mem_maximal_ideal_iff_norm_lt_one_padic_alg_cl_norm, not_lt] at hx
    have hx1 : ‖(x : PadicAlgCl p)‖ = 1 := le_antisymm x.2.2 hx
    have hx0 : (x : PadicAlgCl p) ≠ 0 := by
      intro h; rw [h, norm_zero] at hx1; exact zero_ne_one hx1
    let y : padic_integer_ring_padic_alg_cl_norm p F := ⟨(x : PadicAlgCl p)⁻¹, F.inv_mem x.2.1, by
      rw [norm_inv, hx1, inv_one]⟩
    have hyx : y * x = 1 := Subtype.ext (inv_mul_cancel₀ hx0)
    rw [← hyx]
    exact J.mul_mem_left y hxJ

theorem padic_residue_ring_finite (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    [FiniteDimensional ℚ_[p] F] : Finite (padic_integer_ring_padic_alg_cl_norm p F ⧸ padic_maximal_ideal p F) := by
  have : ProperSpace F.toSubalgebra.toSubmodule := FiniteDimensional.proper ℚ_[p] _
  have hK : IsCompact ((Subtype.val : F.toSubalgebra.toSubmodule → PadicAlgCl p) ''
      Metric.closedBall 0 1) :=
    (isCompact_closedBall 0 1).image continuous_subtype_val
  obtain ⟨t, height_one_spectrum_of_maximal, htf, hcov⟩ := hK.finite_cover_balls zero_lt_one
  have := htf.to_subtype
  have hmem : ∀ z ∈ t, z ∈ padic_integer_ring_padic_alg_cl_norm p F := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := height_one_spectrum_of_maximal hz
    refine ⟨w.2, ?_⟩
    simpa using hw
  refine Finite.of_surjective
    (fun z : t => Ideal.Quotient.mk (padic_maximal_ideal p F) ⟨z.1, hmem z.1 z.2⟩) ?_
  intro y
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  have hxK : (x : PadicAlgCl p) ∈ (Subtype.val : F.toSubalgebra.toSubmodule → PadicAlgCl p) ''
      Metric.closedBall 0 1 :=
    ⟨⟨x.1, x.2.1⟩, by simpa using x.2.2, rfl⟩
  obtain ⟨z, hz, hxz⟩ := Set.mem_iUnion₂.mp (hcov hxK)
  refine ⟨⟨z, hz⟩, ?_⟩
  apply Ideal.Quotient.eq.mpr
  rw [mem_maximal_ideal_iff_norm_lt_one_padic_alg_cl_norm]
  show ‖z - (x : PadicAlgCl p)‖ < 1
  rw [← dist_eq_norm, dist_comm]
  exact Metric.mem_ball.mp hxz

theorem padic_teichmuller_decomposition (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    [FiniteDimensional ℚ_[p] F] :
    ∃ ζ ∈ F, ∃ m : ℕ, 0 < m ∧ ¬ p ∣ m ∧ ζ ^ m = 1 ∧
      ∀ x ∈ F, ‖x‖ ≤ 1 → ‖x‖ < 1 ∨ ∃ j : ℕ, ‖x - ζ ^ j‖ < 1 := by
  have hp := (Fact.out : p.Prime)
  have := padic_maximal_ideal_is_maximal p F
  let _ : Field (padic_integer_ring_padic_alg_cl_norm p F ⧸ padic_maximal_ideal p F) := Ideal.Quotient.field _
  have := padic_residue_ring_finite p F
  let _ := Fintype.ofFinite (padic_integer_ring_padic_alg_cl_norm p F ⧸ padic_maximal_ideal p F)
  have hpk : ((p : padic_integer_ring_padic_alg_cl_norm p F ⧸ padic_maximal_ideal p F)) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk (padic_maximal_ideal p F))]
    refine Ideal.Quotient.eq_zero_iff_mem.mpr ?_
    rw [mem_maximal_ideal_iff_norm_lt_one_padic_alg_cl_norm]
    push_cast
    exact norm_p_lt_one_padic_alg_cl_norm p
  have : CharP (padic_integer_ring_padic_alg_cl_norm p F ⧸ padic_maximal_ideal p F) p :=
    (CharP.charP_iff_prime_eq_zero hp).mpr hpk
  obtain ⟨n, -, hcard⟩ := FiniteField.card (padic_integer_ring_padic_alg_cl_norm p F ⧸ padic_maximal_ideal p F) p
  have hn : 0 < (n : ℕ) := n.pos
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (padic_integer_ring_padic_alg_cl_norm p F ⧸ padic_maximal_ideal p F)ˣ)
  obtain ⟨x0, hx0⟩ := Ideal.Quotient.mk_surjective (g : padic_integer_ring_padic_alg_cl_norm p F ⧸ padic_maximal_ideal p F)
  have hq : ‖(x0 : PadicAlgCl p) ^ (p ^ (n : ℕ)) - x0‖ < 1 := by
    have h : Ideal.Quotient.mk (padic_maximal_ideal p F) (x0 ^ (p ^ (n : ℕ))) =
        Ideal.Quotient.mk (padic_maximal_ideal p F) x0 := by
      rw [map_pow, hx0, ← hcard, FiniteField.pow_card]
    have h2 := Ideal.Quotient.eq.mp h
    rw [mem_maximal_ideal_iff_norm_lt_one_padic_alg_cl_norm] at h2
    push_cast at h2
    exact h2
  obtain ⟨ζ, h_zeta_ne_zero, term_xupfcf, h_nonvanishing⟩ := exists_teichmuller_lift p F n hn x0 x0.2.1 x0.2.2 hq
  have h_norm_x0 : ‖(x0 : PadicAlgCl p)‖ = 1 := by
    refine le_antisymm x0.2.2 (not_lt.mp fun h => ?_)
    have : Ideal.Quotient.mk (padic_maximal_ideal p F) x0 = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr ((mem_maximal_ideal_iff_norm_lt_one_padic_alg_cl_norm x0).mpr h)
    rw [hx0] at this
    exact g.ne_zero this
  have hζ1 : ‖ζ‖ ≤ 1 := by
    rw [← sub_add_cancel ζ x0]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h_nonvanishing.le x0.2.2)
  have zeta_nonneg : ζ ≠ 0 := by
    rintro rfl
    rw [zero_sub, norm_neg, h_norm_x0] at h_nonvanishing
    exact lt_irrefl _ h_nonvanishing
  have integral_valued_implies_bounded_denominator : 1 ≤ p ^ (n : ℕ) := Nat.one_le_pow _ _ hp.pos
  have norm_inv_two_rat_le_one : 1 < p ^ (n : ℕ) := Nat.one_lt_pow hn.ne' hp.one_lt
  refine ⟨ζ, h_zeta_ne_zero, p ^ (n : ℕ) - 1, by omega, ?_, ?_, ?_⟩
  · intro h
    have h2 : p ∣ p ^ (n : ℕ) := dvd_pow_self p hn.ne'
    have h3 := Nat.dvd_sub h2 h
    rw [Nat.sub_sub_self integral_valued_implies_bounded_denominator] at h3
    exact hp.one_lt.ne' (Nat.dvd_one.mp h3)
  · have h : ζ ^ (p ^ (n : ℕ) - 1) * ζ = 1 * ζ := by
      rw [← pow_succ, Nat.sub_add_cancel integral_valued_implies_bounded_denominator, term_xupfcf, one_mul]
    exact mul_right_cancel₀ zeta_nonneg h
  · intro x hx hx1
    rcases lt_or_ge ‖x‖ 1 with h | h
    · exact Or.inl h
    right
    let sig_pair_from_fin3 : padic_integer_ring_padic_alg_cl_norm p F := ⟨x, hx, hx1⟩
    let single_index_element : padic_integer_ring_padic_alg_cl_norm p F := ⟨ζ, h_zeta_ne_zero, hζ1⟩
    have hxo : Ideal.Quotient.mk (padic_maximal_ideal p F) sig_pair_from_fin3 ≠ 0 := by
      intro h0
      have := (mem_maximal_ideal_iff_norm_lt_one_padic_alg_cl_norm sig_pair_from_fin3).mp (Ideal.Quotient.eq_zero_iff_mem.mp h0)
      exact absurd h (not_le.mpr this)
    have h_eval_at_points : Ideal.Quotient.mk (padic_maximal_ideal p F) single_index_element = g := by
      rw [← hx0]
      refine Ideal.Quotient.eq.mpr ((mem_maximal_ideal_iff_norm_lt_one_padic_alg_cl_norm _).mpr ?_)
      exact h_nonvanishing
    obtain ⟨j, hj⟩ := mem_powers_iff_mem_zpowers.mpr (hg (Units.mk0 _ hxo))
    have hj' : g ^ j = Units.mk0 _ hxo := hj
    refine ⟨j, ?_⟩
    have hjk : Ideal.Quotient.mk (padic_maximal_ideal p F) sig_pair_from_fin3 =
        Ideal.Quotient.mk (padic_maximal_ideal p F) (single_index_element ^ j) := by
      rw [map_pow, h_eval_at_points, ← Units.val_pow_eq_pow_val, hj', Units.val_mk0]
    have h2 := (mem_maximal_ideal_iff_norm_lt_one_padic_alg_cl_norm _).mp (Ideal.Quotient.eq.mp hjk)
    push_cast at h2
    exact h2

def padic_int_to_alg_cl_ring_hom (p : ℕ) [Fact p.Prime] : ℤ_[p] →+* PadicAlgCl p :=
  (algebraMap ℚ_[p] (PadicAlgCl p)).comp PadicInt.Coe.ringHom

theorem padic_int_coe_norm_eq {p : ℕ} [Fact p.Prime] (b : ℤ_[p]) : ‖padic_int_to_alg_cl_ring_hom p b‖ = ‖b‖ := by
  rw [PadicInt.norm_def]
  exact norm_algebra_map_eq_norm _

theorem integral_element_represented_by_integer_polynomial {p : ℕ} [Fact p.Prime] (ζ : PadicAlgCl p) :
    ∀ r ∈ band_bounded_set p ζ, ∃ B : Polynomial ℤ_[p], r = B.eval₂ (padic_int_to_alg_cl_ring_hom p) ζ := by
  intro r hr
  have : band_bounded_set p ζ ≤ (Polynomial.eval₂RingHom (padic_int_to_alg_cl_ring_hom p) ζ).range := by
    refine Subring.closure_le.mpr ?_
    rintro y (rfl | ⟨b, hb, rfl⟩)
    · exact ⟨Polynomial.X, by simp⟩
    · let b' : ℤ_[p] := ⟨b, hb⟩
      exact ⟨Polynomial.C b', by rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]; rfl⟩
  obtain ⟨B, hB⟩ := this hr
  exact ⟨B, hB.symm⟩

theorem minpoly_coefficients_bounded_by_one {p : ℕ} [Fact p.Prime] (ζ : PadicAlgCl p) (m : ℕ) (hm : 0 < m)
    (hζ : ζ ^ m = 1) (n : ℕ) : ‖(minpoly ℚ_[p] ζ).coeff n‖ ≤ 1 := by
  have hint : IsIntegral ℚ_[p] ζ := (Algebra.IsAlgebraic.isAlgebraic ζ).isIntegral
  have h : spectralValue (minpoly ℚ_[p] ζ) ≤ 1 := by
    have : spectralNorm ℚ_[p] (PadicAlgCl p) ζ = 1 := by
      rw [PadicAlgCl.spectralNorm_eq]; exact root_of_unity_norm_eq_one ζ m hm hζ
    exact this.le
  exact (spectralValue_le_one_iff (minpoly.monic hint)).mp h n

theorem determinant_norm_bounded_by_one {p : ℕ} [Fact p.Prime] {d : ℕ} (A : Matrix (Fin d) (Fin d) (PadicAlgCl p))
    (hA : ∀ i j, ‖A i j‖ ≤ 1) : ‖A.det‖ ≤ 1 := by
  rw [Matrix.det_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun σ _ => ?_
  have H_product_rule : ‖∏ i, A (σ i) i‖ ≤ 1 := by
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun i _ => norm_nonneg _) (fun i _ => hA _ _)
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · rw [h, one_smul]; exact H_product_rule
  · rw [h, Units.neg_smul, one_smul, norm_neg]; exact H_product_rule

theorem vandermonde_coefficient_bound_padic_alg_cl_norm {p : ℕ} [Fact p.Prime] {d : ℕ} (z : Fin d → PadicAlgCl p)
    (hz : ∀ i, ‖z i‖ ≤ 1) (z_decomposition : ∀ i j, i ≠ j → ‖z i - z j‖ = 1) (c : Fin d → PadicAlgCl p)
    (ε : ℝ) (hε : 0 ≤ ε) (boolean_component_weight : ∀ i, ‖∑ j, c j * z i ^ (j : ℕ)‖ ≤ ε) (j : Fin d) :
    ‖c j‖ ≤ ε := by
  have det_bound_divisibility : ‖(Matrix.vandermonde z).det‖ = 1 := by
    rw [Matrix.det_vandermonde, norm_prod]
    refine Finset.prod_eq_one fun i _ => ?_
    rw [norm_prod]
    refine Finset.prod_eq_one fun k hk => z_decomposition k i ?_
    rintro rfl
    simp at hk
  have h_scalar_det_zero : (Matrix.vandermonde z).det ≠ 0 := by
    intro h; rw [h, norm_zero] at det_bound_divisibility; exact zero_ne_one det_bound_divisibility
  have hv' : (Matrix.vandermonde z).mulVec c = fun i => ∑ j, c j * z i ^ (j : ℕ) := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.vandermonde_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hadj : (Matrix.vandermonde z).adjugate.mulVec ((Matrix.vandermonde z).mulVec c) =
      (Matrix.vandermonde z).det • c := by
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul]
    ext i
    simp [Matrix.mulVec, dotProduct, Matrix.one_apply]
  have key : c j = ((Matrix.vandermonde z).det)⁻¹ *
      ((Matrix.vandermonde z).adjugate.mulVec ((Matrix.vandermonde z).mulVec c)) j := by
    rw [hadj, Pi.smul_apply, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ h_scalar_det_zero, one_mul]
  rw [key, norm_mul, norm_inv, det_bound_divisibility, inv_one, one_mul, hv']
  simp only [Matrix.mulVec, dotProduct]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hε fun i _ => ?_
  rw [norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (boolean_component_weight i)
  rw [Matrix.adjugate_apply]
  refine determinant_norm_bounded_by_one _ fun a b => ?_
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs <;> simp
  · rw [Matrix.vandermonde_apply, norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (hz _)

theorem aeval_norm_equal_for_conjugate_roots {p : ℕ} [Fact p.Prime] (ζ z : PadicAlgCl p)
    (hz : minpoly ℚ_[p] z = minpoly ℚ_[p] ζ) (P : Polynomial ℚ_[p]) :
    ‖Polynomial.aeval z P‖ = ‖Polynomial.aeval ζ P‖ := by
  obtain ⟨σ, hσ⟩ := MulAction.mem_orbit_iff.mp
    ((Normal.minpoly_eq_iff_mem_orbit (PadicAlgCl p)).mp hz)
  rw [← hσ, AlgEquiv.smul_def, Polynomial.aeval_algHom_apply, ← PadicAlgCl.spectralNorm_eq,
    ← PadicAlgCl.spectralNorm_eq, ← spectralNorm_eq_of_equiv]

theorem root_of_unity_divisibility_by_p {p : ℕ} [Fact p.Prime] (ζ : PadicAlgCl p) (m : ℕ) (pm_intertwining : ¬ p ∣ m)
    (hζ : ζ ^ m = 1) (B : Polynomial ℤ_[p]) (hB : ‖B.eval₂ (padic_int_to_alg_cl_ring_hom p) ζ‖ < 1) :
    ∃ C : Polynomial ℤ_[p],
      B.eval₂ (padic_int_to_alg_cl_ring_hom p) ζ = (p : PadicAlgCl p) * C.eval₂ (padic_int_to_alg_cl_ring_hom p) ζ := by
  have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; exact pm_intertwining (dvd_zero p))
  have hint : IsIntegral ℚ_[p] ζ := (Algebra.IsAlgebraic.isAlgebraic ζ).isIntegral
  have hgm : (minpoly ℚ_[p] ζ).Monic := minpoly.monic hint
  have hlift : minpoly ℚ_[p] ζ ∈ Polynomial.lifts (PadicInt.Coe.ringHom (p := p)) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    exact ⟨⟨(minpoly ℚ_[p] ζ).coeff n, minpoly_coefficients_bounded_by_one ζ m hm hζ n⟩, rfl⟩
  obtain ⟨seq_toM, h_u_mem, total_coeff_degree, h_nat_degree_bound⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hlift hgm
  have finrank_pos_2 : 0 < (minpoly ℚ_[p] ζ).natDegree := minpoly.natDegree_pos hint
  have hg1 : seq_toM ≠ 1 := by
    intro h
    rw [← total_coeff_degree, h, Polynomial.natDegree_one] at finrank_pos_2
    exact lt_irrefl _ finrank_pos_2
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ (Q : Polynomial ℤ_[p]) (y : PadicAlgCl p),
      Q.eval₂ (padic_int_to_alg_cl_ring_hom p) y = Polynomial.aeval y (Q.map PadicInt.Coe.ringHom) := by
    intro Q y
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    rfl
  have aeval_unit_inv : seq_toM.eval₂ (padic_int_to_alg_cl_ring_hom p) ζ = 0 := by
    rw [homogeneous_form_eval_diophantine_approximation_main_2, h_u_mem]; exact minpoly.aeval _ _
  have h_b_le_c_n : B.eval₂ (padic_int_to_alg_cl_ring_hom p) ζ = (B %ₘ seq_toM).eval₂ (padic_int_to_alg_cl_ring_hom p) ζ := by
    conv_lhs => rw [← Polynomial.modByMonic_add_div B seq_toM]
    rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, aeval_unit_inv, zero_mul, add_zero]
  set R := B %ₘ seq_toM
  set d := (minpoly ℚ_[p] ζ).natDegree
  have h_sign_order_bounds : R.natDegree < d := total_coeff_degree ▸ Polynomial.natDegree_modByMonic_lt B h_nat_degree_bound hg1
  set unit_inverse_in_group := (minpoly ℚ_[p] ζ).map (algebraMap ℚ_[p] (PadicAlgCl p))
  have hsep : unit_inverse_in_group.Separable := ((minpoly.irreducible hint).separable).map
  have hnd : unit_inverse_in_group.roots.Nodup := Polynomial.nodup_roots hsep
  have h_card_fin_le_pow : unit_inverse_in_group.roots.card = d := by
    rw [Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits unit_inverse_in_group)]
    exact Polynomial.natDegree_map _
  classical
  have hcs : unit_inverse_in_group.roots.toFinset.card = d := by
    rw [Multiset.toFinset_card_of_nodup hnd, h_card_fin_le_pow]
  let e := Finset.equivFinOfCardEq hcs
  let z : Fin d → PadicAlgCl p := fun i => (e.symm i).1
  have hz_3 : ∀ i, Polynomial.aeval (z i) (minpoly ℚ_[p] ζ) = 0 := by
    intro i
    have h := (e.symm i).2
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (Polynomial.map_monic_ne_zero hgm),
      Polynomial.IsRoot, Polynomial.eval_map] at h
    rw [Polynomial.aeval_def]
    exact h
  have hz_prop : ∀ i, minpoly ℚ_[p] (z i) = minpoly ℚ_[p] ζ := fun i =>
    (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hint) (hz_3 i) hgm).symm
  have obtain_decomp : ∀ i, z i ^ m = 1 := by
    intro i
    have hdvd : minpoly ℚ_[p] ζ ∣ Polynomial.X ^ m - 1 :=
      minpoly.dvd ℚ_[p] ζ (by simp [hζ])
    obtain ⟨h, hh⟩ := hdvd
    have := congrArg (Polynomial.aeval (z i)) hh
    rw [map_mul, hz_3 i, zero_mul] at this
    simpa [sub_eq_zero] using this
  have coordinate_satisfies_H : ∀ i, ‖z i‖ ≤ 1 := fun i => (root_of_unity_norm_eq_one (z i) m hm (obtain_decomp i)).le
  have z_decomposition : ∀ i j, i ≠ j → ‖z i - z j‖ = 1 := by
    intro i j hij
    have h_val_cj_eq_cprime : z j ≠ 0 := by
      intro h0; have := obtain_decomp j; rw [h0, zero_pow hm.ne'] at this; exact zero_ne_one this
    have kernel_nonzero_3 : z i / z j ≠ 1 := by
      intro h
      rw [div_eq_one_iff_eq h_val_cj_eq_cprime] at h
      exact hij (e.symm.injective (Subtype.ext h))
    have house_pow_le_pow_house : (z i / z j) ^ m = 1 := by rw [div_pow, obtain_decomp i, obtain_decomp j, div_one]
    have h1 := primitive_root_of_unity_norm_sub_one (z i / z j) m pm_intertwining house_pow_le_pow_house kernel_nonzero_3
    have h2 : z i - z j = z j * (z i / z j - 1) := by field_simp
    rw [h2, norm_mul, h1, root_of_unity_norm_eq_one (z j) m hm (obtain_decomp j), mul_one]
  have h_witness_7 : ∀ i, ‖R.eval₂ (padic_int_to_alg_cl_ring_hom p) (z i)‖ = ‖B.eval₂ (padic_int_to_alg_cl_ring_hom p) ζ‖ := by
    intro i
    rw [h_b_le_c_n, homogeneous_form_eval_diophantine_approximation_main_2, homogeneous_form_eval_diophantine_approximation_main_2]
    exact aeval_norm_equal_for_conjugate_roots ζ (z i) (hz_prop i) _
  have h_deg : ∀ j : Fin d, ‖padic_int_to_alg_cl_ring_hom p (R.coeff j)‖ ≤ ‖B.eval₂ (padic_int_to_alg_cl_ring_hom p) ζ‖ := by
    refine vandermonde_coefficient_bound_padic_alg_cl_norm z coordinate_satisfies_H z_decomposition (fun j => padic_int_to_alg_cl_ring_hom p (R.coeff j)) _ (norm_nonneg _) ?_
    intro i
    rw [← h_witness_7 i, Polynomial.eval₂_eq_sum_range' _ h_sign_order_bounds,
      ← Fin.sum_univ_eq_sum_range (fun k => padic_int_to_alg_cl_ring_hom p (R.coeff k) * z i ^ k) d]
  have hdvd : Polynomial.C (p : ℤ_[p]) ∣ R := by
    rw [Polynomial.C_dvd_iff_dvd_coeff]
    intro k
    rcases lt_or_ge k d with hk | hk
    · have h := (h_deg ⟨k, hk⟩).trans_lt hB
      rw [padic_int_coe_norm_eq] at h
      exact (PadicInt.norm_lt_one_iff_dvd _).mp h
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (h_sign_order_bounds.trans_le hk)]
      exact dvd_zero _
  obtain ⟨C, hC⟩ := hdvd
  refine ⟨C, ?_⟩
  rw [h_b_le_c_n, hC, Polynomial.eval₂_mul, Polynomial.eval₂_C, map_natCast]

theorem ring_elements_have_p_power_norm {p : ℕ} [Fact p.Prime] (ζ : PadicAlgCl p) (m : ℕ) (pm_intertwining : ¬ p ∣ m)
    (hζ : ζ ^ m = 1) :
    ∀ r ∈ band_bounded_set p ζ, r ≠ 0 → ∃ k : ℕ, ‖r‖ = ‖(p : PadicAlgCl p)‖ ^ k := by
  have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; exact pm_intertwining (dvd_zero p))
  have hle : ∀ B : Polynomial ℤ_[p], ‖B.eval₂ (padic_int_to_alg_cl_ring_hom p) ζ‖ ≤ 1 := by
    intro B
    rw [Polynomial.eval₂_eq_sum_range]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => ?_
    rw [norm_mul, norm_pow, root_of_unity_norm_eq_one ζ m hm hζ, one_pow, mul_one, padic_int_coe_norm_eq]
    exact PadicInt.norm_le_one _
  have hp0 := norm_p_pos_padic_alg_cl_norm p
  have key : ∀ N : ℕ, ∀ B : Polynomial ℤ_[p],
      ‖(p : PadicAlgCl p)‖ ^ N < ‖B.eval₂ (padic_int_to_alg_cl_ring_hom p) ζ‖ →
        ∃ k : ℕ, ‖B.eval₂ (padic_int_to_alg_cl_ring_hom p) ζ‖ = ‖(p : PadicAlgCl p)‖ ^ k := by
    intro N
    induction N with
    | zero =>
      intro B h
      rw [pow_zero] at h
      exact absurd (hle B) (not_le.mpr h)
    | succ N ih =>
      intro B h
      rcases (hle B).lt_or_eq with hlt | heq
      · obtain ⟨C, hC⟩ := root_of_unity_divisibility_by_p ζ m pm_intertwining hζ B hlt
        have hC' : ‖(p : PadicAlgCl p)‖ ^ N < ‖C.eval₂ (padic_int_to_alg_cl_ring_hom p) ζ‖ := by
          rw [hC, norm_mul, pow_succ, mul_comm] at h
          exact lt_of_mul_lt_mul_left h hp0.le
        obtain ⟨k, hk⟩ := ih C hC'
        exact ⟨k + 1, by rw [hC, norm_mul, hk, pow_succ, mul_comm]⟩
      · exact ⟨0, by rw [heq, pow_zero]⟩
  intro r hr hr0
  obtain ⟨B, rfl⟩ := integral_element_represented_by_integer_polynomial ζ r hr
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.mpr hr0) (norm_p_lt_one_padic_alg_cl_norm p)
  exact key N B hN

theorem cyclotomic_extension_structure (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    [FiniteDimensional ℚ_[p] F] :
    ∃ ζ ∈ F, ∃ m : ℕ, 0 < m ∧ ¬ p ∣ m ∧ ζ ^ m = 1 ∧
      (∀ x ∈ F, ‖x‖ ≤ 1 → ∃ r ∈ band_bounded_set p ζ, ‖x - r‖ < 1) ∧
      ∀ r ∈ band_bounded_set p ζ, r ≠ 0 → ∃ k : ℕ, ‖r‖ = ‖(p : PadicAlgCl p)‖ ^ k := by
  obtain ⟨ζ, h_zeta_ne_zero, m, hm, pm_intertwining, h_zeta_pow, hres⟩ := padic_teichmuller_decomposition p F
  refine ⟨ζ, h_zeta_ne_zero, m, hm, pm_intertwining, h_zeta_pow, fun x hx hx1 => ?_, ring_elements_have_p_power_norm ζ m pm_intertwining h_zeta_pow⟩
  rcases hres x hx hx1 with h | ⟨j, hj⟩
  · exact ⟨0, (band_bounded_set p ζ).zero_mem, by rwa [sub_zero]⟩
  · exact ⟨ζ ^ j, (band_bounded_set p ζ).pow_mem (Subring.subset_closure (Set.mem_insert _ _)) j, hj⟩

theorem norm_of_p_lt_one (p : ℕ) [Fact p.Prime] : ‖(p : PadicAlgCl p)‖ < 1 := by
  rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)) p, norm_algebraMap']
  exact Padic.norm_p_lt_one

theorem ring_of_integers_in_intermediate_field (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    (ζ : PadicAlgCl p) (hζ : ζ ∈ F) : ∀ r ∈ band_bounded_set p ζ, r ∈ F := by
  intro r hr
  have h : band_bounded_set p ζ ≤ F.toSubalgebra.toSubring := by
    refine Subring.closure_le.mpr ?_
    rintro x (rfl | ⟨b, -, rfl⟩)
    · exact hζ
    · exact F.algebraMap_mem b
  exact h hr

theorem ring_elements_as_linear_combination (p : ℕ) [Fact p.Prime] (ζ : PadicAlgCl p) (m : ℕ) (hm : 0 < m)
    (h_zeta_pow : ζ ^ m = 1) : ∀ r ∈ band_bounded_set p ζ, ∃ c : Fin m → ℤ_[p],
      r = ∑ i : Fin m, algebraMap ℚ_[p] (PadicAlgCl p) (c i : ℚ_[p]) * ζ ^ (i : ℕ) := by
  let f : ℤ_[p] →+* PadicAlgCl p := (algebraMap ℚ_[p] (PadicAlgCl p)).comp PadicInt.Coe.ringHom
  have hle : band_bounded_set p ζ ≤ (Polynomial.eval₂RingHom f ζ).range := by
    refine Subring.closure_le.mpr ?_
    rintro x (rfl | ⟨b, hb, rfl⟩)
    · exact ⟨Polynomial.X, by simp⟩
    · refine ⟨Polynomial.C ⟨b, hb⟩, ?_⟩
      exact (Polynomial.eval₂_C _ _).trans rfl
  intro r hr
  obtain ⟨P, rfl⟩ := hle hr
  have hmo : (Polynomial.X ^ m - 1 : Polynomial ℤ_[p]).Monic :=
    Polynomial.monic_X_pow_sub_one hm.ne'
  have hnd : (Polynomial.X ^ m - 1 : Polynomial ℤ_[p]).natDegree = m := by
    rw [← Polynomial.C_1, Polynomial.natDegree_X_pow_sub_C]
  have total_coeff_degree : (P %ₘ (Polynomial.X ^ m - 1)).natDegree < m := by
    have h1 := Polynomial.natDegree_modByMonic_lt P hmo (by
      intro h
      rw [h, Polynomial.natDegree_one] at hnd
      omega)
    rwa [hnd] at h1
  refine ⟨fun i => (P %ₘ (Polynomial.X ^ m - 1)).coeff i, ?_⟩
  have hP := Polynomial.modByMonic_add_div P (Polynomial.X ^ m - 1)
  have hz : (Polynomial.X ^ m - 1 : Polynomial ℤ_[p]).eval₂ f ζ = 0 := by simp [h_zeta_pow]
  have homogeneous_form_eval_diophantine_approximation_main_2 : Polynomial.eval₂ f ζ P = Polynomial.eval₂ f ζ (P %ₘ (Polynomial.X ^ m - 1)) := by
    conv_lhs => rw [← hP]
    rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, hz, zero_mul, add_zero]
  rw [Polynomial.coe_eval₂RingHom, homogeneous_form_eval_diophantine_approximation_main_2, Polynomial.eval₂_eq_sum_range' f total_coeff_degree, Finset.sum_range]
  rfl

theorem linear_combination_in_ring (p : ℕ) [Fact p.Prime] (ζ : PadicAlgCl p) (m : ℕ)
    (c : Fin m → ℤ_[p]) :
    ∑ i : Fin m, algebraMap ℚ_[p] (PadicAlgCl p) (c i : ℚ_[p]) * ζ ^ (i : ℕ) ∈ band_bounded_set p ζ := by
  refine Subring.sum_mem _ fun i _ => Subring.mul_mem _ ?_ (Subring.pow_mem _ ?_ _)
  · exact Subring.subset_closure (Set.mem_insert_of_mem _ ⟨_, (c i).2, rfl⟩)
  · exact Subring.subset_closure (Set.mem_insert _ _)

theorem finite_sum_norm_bound (p : ℕ) [Fact p.Prime] (s : Finset ℕ) (f : ℕ → PadicAlgCl p) (c : ℝ)
    (hc : 0 < c) : (∀ k ∈ s, ‖f k‖ < c) → ‖∑ k ∈ s, f k‖ < c := by
  refine Finset.induction_on s (fun _ => by simpa using hc) ?_
  intro a s ha ih h
  rw [Finset.sum_insert ha]
  exact (PadicAlgCl.isNonarchimedean p _ _).trans_lt
    (max_lt (h a (Finset.mem_insert_self a s)) (ih fun k hk => h k (Finset.mem_insert_of_mem hk)))

theorem polynomial_vanishing_implies_zero_padic_alg_cl_norm (p : ℕ) [Fact p.Prime] (π ζ : PadicAlgCl p) (e : ℕ) (he : 0 < e)
    (h_valuation_eq_4 : ‖π‖ ^ e = ‖(p : PadicAlgCl p)‖)
    (mul_inv_cancel_3 : ∀ r ∈ band_bounded_set p ζ, r ≠ 0 → ∃ k : ℕ, ‖r‖ = ‖(p : PadicAlgCl p)‖ ^ k)
    (R : Polynomial (PadicAlgCl p)) (hR : ∀ k, R.coeff k ∈ band_bounded_set p ζ) (total_coeff_degree : R.natDegree < e)
    (h0 : R.eval π = 0) : R = 0 := by
  by_contra kernel_nonzero_3
  have hp0 : (p : PadicAlgCl p) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hpn := norm_of_p_lt_one p
  have hpp : 0 < ‖(p : PadicAlgCl p)‖ := norm_pos_iff.mpr hp0
  have pi_ne_zero_2 : π ≠ 0 := by
    rintro rfl
    rw [norm_zero, zero_pow he.ne'] at h_valuation_eq_4
    exact hpp.ne h_valuation_eq_4
  have s_val_pos : 0 < ‖π‖ := norm_pos_iff.mpr pi_ne_zero_2
  have h_level_bound : ‖π‖ < 1 := (pow_lt_one_iff_of_nonneg (norm_nonneg _) he.ne').mp (h_valuation_eq_4 ▸ hpn)
  have exp_nilpotent_intertiner : ∀ k, R.coeff k ≠ 0 → ∃ a : ℕ, ‖R.coeff k * π ^ k‖ = ‖π‖ ^ (e * a + k) := by
    intro k hk
    obtain ⟨a, ha⟩ := mul_inv_cancel_3 _ (hR k) hk
    exact ⟨a, by rw [norm_mul, norm_pow, ha, ← h_valuation_eq_4, ← pow_mul, ← pow_add]⟩
  have hsum := Polynomial.eval_eq_sum_range' total_coeff_degree π
  have hS : ((Finset.range e).filter (fun k => R.coeff k ≠ 0)).Nonempty := by
    obtain ⟨k, hk⟩ : ∃ k, R.coeff k ≠ 0 := by
      by_contra h
      exact kernel_nonzero_3 (Polynomial.ext fun n =>
        by_contra fun hn => h ⟨n, by rwa [Polynomial.coeff_zero] at hn⟩)
    exact ⟨k, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr ((Polynomial.le_natDegree_of_ne_zero hk).trans_lt total_coeff_degree), hk⟩⟩
  obtain ⟨drop_first_var_aeval, max_image_witness, hmax⟩ := Finset.exists_max_image _ (fun k => ‖R.coeff k * π ^ k‖) hS
  obtain ⟨transition_matrix, transition_matrix_existence⟩ := Finset.mem_filter.mp max_image_witness
  have hpos : 0 < ‖R.coeff drop_first_var_aeval * π ^ drop_first_var_aeval‖ :=
    norm_pos_iff.mpr (mul_ne_zero transition_matrix_existence (pow_ne_zero _ pi_ne_zero_2))
  have hlt : ∀ k ∈ (Finset.range e).erase drop_first_var_aeval, ‖R.coeff k * π ^ k‖ < ‖R.coeff drop_first_var_aeval * π ^ drop_first_var_aeval‖ := by
    intro k hk
    obtain ⟨antisym_form_nonneg, val_transform_under_rational_map⟩ := Finset.mem_erase.mp hk
    by_cases hc : R.coeff k = 0
    · rw [hc, zero_mul, norm_zero]
      exact hpos
    · have hle := hmax k (Finset.mem_filter.mpr ⟨val_transform_under_rational_map, hc⟩)
      refine lt_of_le_of_ne hle fun heq => antisym_form_nonneg ?_
      obtain ⟨a, ha⟩ := exp_nilpotent_intertiner k hc
      obtain ⟨b, hb⟩ := exp_nilpotent_intertiner drop_first_var_aeval transition_matrix_existence
      rw [ha, hb] at heq
      have h2 : e * a + k = e * b + drop_first_var_aeval := pow_right_injective₀ s_val_pos h_level_bound.ne heq
      have h3 : (e * a + k) % e = (e * b + drop_first_var_aeval) % e := by rw [h2]
      rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt (Finset.mem_range.mp val_transform_under_rational_map),
        Nat.mod_eq_of_lt (Finset.mem_range.mp transition_matrix)] at h3
      exact h3
  have h_prod_bound := finite_sum_norm_bound p _ (fun k => R.coeff k * π ^ k) _ hpos hlt
  rw [hsum, ← Finset.add_sum_erase _ _ transition_matrix] at h0
  have h4 := eq_neg_of_add_eq_zero_left h0
  rw [h4, norm_neg] at h_prod_bound
  exact lt_irrefl _ h_prod_bound

theorem polynomial_construction_from_coefficients (p : ℕ) [Fact p.Prime] (ζ π : PadicAlgCl p) (e : ℕ) (he : 0 < e)
    (s : Fin e → PadicAlgCl p) (hs : ∀ k, s k ∈ band_bounded_set p ζ) :
    ∃ U : Polynomial (PadicAlgCl p), (∀ k, U.coeff k ∈ band_bounded_set p ζ) ∧ U.natDegree < e ∧
      U.eval π = ∑ k : Fin e, s k * π ^ (k : ℕ) := by
  refine ⟨∑ k : Fin e, Polynomial.C (s k) * Polynomial.X ^ (k : ℕ), fun n => ?_, ?_, ?_⟩
  · rw [Polynomial.finsetSum_coeff]
    refine Subring.sum_mem _ fun k _ => ?_
    rw [Polynomial.coeff_C_mul_X_pow]
    split_ifs
    exacts [hs k, zero_mem _]
  · by_cases h0 : (∑ k : Fin e, Polynomial.C (s k) * Polynomial.X ^ (k : ℕ)) = 0
    · rw [h0, Polynomial.natDegree_zero]
      exact he
    · exact (Polynomial.natDegree_lt_iff_degree_lt h0).mpr (Polynomial.degree_sum_fin_lt s)
  · simp [Polynomial.eval_finsetSum]

theorem integral_element_pi_expansion (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    (π : PadicAlgCl p) (hπ : π ∈ F) (e : ℕ) (he : 0 < e)
    (h_valuation_eq_4 : ‖π‖ ^ e = ‖(p : PadicAlgCl p)‖) (complex_sign_to_zmod2 : ∀ x ∈ F, x ≠ 0 → ∃ n : ℤ, ‖x‖ = ‖π‖ ^ n)
    (ζ : PadicAlgCl p) (hζ : ζ ∈ F) (m : ℕ) (hm : 0 < m) (h_zeta_pow : ζ ^ m = 1)
    (hres : ∀ x ∈ F, ‖x‖ ≤ 1 → ∃ r ∈ band_bounded_set p ζ, ‖x - r‖ < 1) :
    ∀ x ∈ F, ‖x‖ ≤ 1 → ∃ s : Fin e → PadicAlgCl p, (∀ k, s k ∈ band_bounded_set p ζ) ∧
      x = ∑ k : Fin e, s k * π ^ (k : ℕ) := by
  have hp0 : (p : PadicAlgCl p) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hpn := norm_of_p_lt_one p
  have hpp : 0 < ‖(p : PadicAlgCl p)‖ := norm_pos_iff.mpr hp0
  have pi_ne_zero_2 : π ≠ 0 := by
    rintro rfl
    rw [norm_zero, zero_pow he.ne'] at h_valuation_eq_4
    exact hpp.ne h_valuation_eq_4
  have s_val_pos : 0 < ‖π‖ := norm_pos_iff.mpr pi_ne_zero_2
  have h_level_bound : ‖π‖ < 1 := (pow_lt_one_iff_of_nonneg (norm_nonneg _) he.ne').mp (h_valuation_eq_4 ▸ hpn)
  have h_ring_integers := ring_of_integers_in_intermediate_field p F ζ hζ
  have hlift : ∀ z ∈ F, ‖z‖ ≤ 1 → ∃ r ∈ band_bounded_set p ζ, ∃ w ∈ F, ‖w‖ ≤ 1 ∧ z = r + π * w := by
    intro z hz coordinate_satisfies_H
    obtain ⟨r, hr, hzr⟩ := hres z hz coordinate_satisfies_H
    have h_g_bound_2 : z - r ∈ F := sub_mem hz (h_ring_integers r hr)
    by_cases hd : z - r = 0
    · exact ⟨r, hr, 0, zero_mem F, by simp, by linear_combination hd⟩
    obtain ⟨n, hn⟩ := complex_sign_to_zmod2 _ h_g_bound_2 hd
    obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg n
    · rcases k with _ | j
      · rw [hn] at hzr
        simp at hzr
      · refine ⟨r, hr, (z - r) / π, div_mem h_g_bound_2 hπ, ?_, ?_⟩
        · rw [norm_div, hn, zpow_natCast, pow_succ, mul_div_assoc, div_self s_val_pos.ne', mul_one]
          exact pow_le_one₀ (norm_nonneg _) h_level_bound.le
        · rw [mul_div_cancel₀ _ pi_ne_zero_2]
          ring
    · exfalso
      rw [hn, zpow_neg, zpow_natCast] at hzr
      exact absurd hzr (not_lt.mpr ((one_le_inv₀ (pow_pos s_val_pos k)).mpr
        (pow_le_one₀ (norm_nonneg _) h_level_bound.le)))
  have exp_nilpotent_intertiner : ∀ j : ℕ, ∀ x ∈ F, ‖x‖ ≤ 1 → ∃ r : ℕ → PadicAlgCl p, (∀ k, r k ∈ band_bounded_set p ζ) ∧
      ∃ z ∈ F, ‖z‖ ≤ 1 ∧ x = ∑ k ∈ Finset.range j, r k * π ^ k + π ^ j * z := by
    intro j
    induction j with
    | zero =>
      intro x hx hx1
      exact ⟨fun _ => 0, fun _ => zero_mem _, x, hx, hx1, by simp⟩
    | succ j ih =>
      intro x hx hx1
      obtain ⟨r, hr, z, hz, coordinate_satisfies_H, hxz⟩ := ih x hx hx1
      obtain ⟨sum_three_permuted_u_equals_one, hr0, w, hw, hw1, hzw⟩ := hlift z hz coordinate_satisfies_H
      refine ⟨fun k => if k = j then sum_three_permuted_u_equals_one else r k, fun k => ?_, w, hw, hw1, ?_⟩
      · dsimp only
        split_ifs
        exacts [hr0, hr k]
      · have hs : ∑ k ∈ Finset.range j, (if k = j then sum_three_permuted_u_equals_one else r k) * π ^ k =
            ∑ k ∈ Finset.range j, r k * π ^ k :=
          Finset.sum_congr rfl fun k hk => by rw [if_neg (Finset.mem_range.mp hk).ne]
        beta_reduce
        rw [Finset.sum_range_succ, if_pos rfl, hs, hxz, hzw]
        ring
  have h_pi_pow_mem : π ^ e / (p : PadicAlgCl p) ∈ F := div_mem (pow_mem hπ e) (natCast_mem F p)
  have pi_norm_eq_one : ‖π ^ e / (p : PadicAlgCl p)‖ = 1 := by
    rw [norm_div, norm_pow, h_valuation_eq_4, div_self hpp.ne']
  have hbase : ∀ x ∈ F, ‖x‖ ≤ 1 → ∃ r : ℕ → PadicAlgCl p, (∀ k, r k ∈ band_bounded_set p ζ) ∧
      ∃ z ∈ F, ‖z‖ ≤ 1 ∧ x = ∑ k ∈ Finset.range e, r k * π ^ k + p * z := by
    intro x hx hx1
    obtain ⟨r, hr, z, hz, coordinate_satisfies_H, hxz⟩ := exp_nilpotent_intertiner e x hx hx1
    refine ⟨r, hr, π ^ e / p * z, mul_mem h_pi_pow_mem hz, ?_, ?_⟩
    · rw [norm_mul, pi_norm_eq_one, one_mul]
      exact coordinate_satisfies_H
    · rw [hxz]
      congr 1
      rw [← mul_assoc, mul_div_cancel₀ _ hp0]
  have hN : ∀ N : ℕ, ∀ x ∈ F, ‖x‖ ≤ 1 → ∃ r : ℕ → PadicAlgCl p, (∀ k, r k ∈ band_bounded_set p ζ) ∧
      ∃ z ∈ F, ‖z‖ ≤ 1 ∧
        x = ∑ k ∈ Finset.range e, r k * π ^ k + (p : PadicAlgCl p) ^ N * z := by
    intro N
    induction N with
    | zero =>
      intro x hx hx1
      exact ⟨fun _ => 0, fun _ => zero_mem _, x, hx, hx1, by simp⟩
    | succ N ih =>
      intro x hx hx1
      obtain ⟨r, hr, z, hz, coordinate_satisfies_H, hxz⟩ := ih x hx hx1
      obtain ⟨r', hr', z', hz', stalk_ideal_is_bot, z_decomposition⟩ := hbase z hz coordinate_satisfies_H
      refine ⟨fun k => r k + (p : PadicAlgCl p) ^ N * r' k,
        fun k => add_mem (hr k) (mul_mem (pow_mem (natCast_mem _ p) N) (hr' k)),
        z', hz', stalk_ideal_is_bot, ?_⟩
      have hs : ∑ k ∈ Finset.range e, (r k + (p : PadicAlgCl p) ^ N * r' k) * π ^ k =
          ∑ k ∈ Finset.range e, r k * π ^ k +
            (p : PadicAlgCl p) ^ N * ∑ k ∈ Finset.range e, r' k * π ^ k := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ => by ring
      beta_reduce
      rw [hs, hxz, z_decomposition]
      ring
  let g : (Fin e → Fin m → ℤ_[p]) → PadicAlgCl p := fun c => ∑ k : Fin e,
    (∑ i : Fin m, algebraMap ℚ_[p] (PadicAlgCl p) (c k i : ℚ_[p]) * ζ ^ (i : ℕ)) * π ^ (k : ℕ)
  have hcont : Continuous g := by
    have hf : Continuous fun x : ℤ_[p] => algebraMap ℚ_[p] (PadicAlgCl p) (x : ℚ_[p]) :=
      (continuous_algebraMap ℚ_[p] (PadicAlgCl p)).comp continuous_subtype_val
    exact continuous_finsetSum _ fun k _ => (continuous_finsetSum _ fun i _ =>
      (hf.comp ((continuous_apply i).comp (continuous_apply k))).mul continuous_const).mul
        continuous_const
  have hclosed : IsClosed (Set.range g) := (isCompact_range hcont).isClosed
  intro x hx hx1
  have hmem : x ∈ closure (Set.range g) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨N, h_structural_bound⟩ := exists_pow_lt_of_lt_one hε hpn
    obtain ⟨r, hr, z, hz, coordinate_satisfies_H, hxz⟩ := hN N x hx hx1
    choose c hc using fun k : Fin e => ring_elements_as_linear_combination p ζ m hm h_zeta_pow (r k) (hr k)
    refine ⟨g c, ⟨c, rfl⟩, ?_⟩
    have alg_elem_in_bot_over_alg_closed : g c = ∑ k ∈ Finset.range e, r k * π ^ k := by
      rw [Finset.sum_range]
      exact Finset.sum_congr rfl fun k _ => by simp only [hc k]
    rw [dist_eq_norm, alg_elem_in_bot_over_alg_closed, hxz, add_sub_cancel_left, norm_mul, norm_pow]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) N) coordinate_satisfies_H) h_structural_bound
  rw [hclosed.closure_eq] at hmem
  obtain ⟨c, rfl⟩ := hmem
  exact ⟨fun k => ∑ i : Fin m, algebraMap ℚ_[p] (PadicAlgCl p) (c k i : ℚ_[p]) * ζ ^ (i : ℕ),
    fun k => linear_combination_in_ring p ζ m (c k), rfl⟩

theorem frame_existence_padic_alg_cl_norm_2 (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    [FiniteDimensional ℚ_[p] F] (π : PadicAlgCl p) (hπ : π ∈ F) (e : ℕ) (he : 0 < e)
    (h_valuation_eq_4 : ‖π‖ ^ e = ‖(p : PadicAlgCl p)‖) (complex_sign_to_zmod2 : ∀ x ∈ F, x ≠ 0 → ∃ n : ℤ, ‖x‖ = ‖π‖ ^ n)
    (ζ : PadicAlgCl p) (hζ : ζ ∈ F) (m : ℕ) (hm : 0 < m) (pm_intertwining : ¬ p ∣ m) (h_zeta_pow : ζ ^ m = 1)
    (hres : ∀ x ∈ F, ‖x‖ ≤ 1 → ∃ r ∈ band_bounded_set p ζ, ‖x - r‖ < 1)
    (mul_inv_cancel_3 : ∀ r ∈ band_bounded_set p ζ, r ≠ 0 → ∃ k : ℕ, ‖r‖ = ‖(p : PadicAlgCl p)‖ ^ k) :
    ∃ u : Polynomial (PadicAlgCl p), Frame p F e m ζ π u := by
  have hp0 : (p : PadicAlgCl p) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hpp : 0 < ‖(p : PadicAlgCl p)‖ := norm_pos_iff.mpr hp0
  have hrep := integral_element_pi_expansion p F π hπ e he h_valuation_eq_4 complex_sign_to_zmod2 ζ hζ m hm h_zeta_pow hres
  have h_pi_pow_mem : π ^ e / (p : PadicAlgCl p) ∈ F := div_mem (pow_mem hπ e) (natCast_mem F p)
  have pi_norm_eq_one : ‖π ^ e / (p : PadicAlgCl p)‖ = 1 := by
    rw [norm_div, norm_pow, h_valuation_eq_4, div_self hpp.ne']
  obtain ⟨s, hs, unique_derivation_implies_homogeneous_irreducibility⟩ := hrep _ h_pi_pow_mem pi_norm_eq_one.le
  obtain ⟨u, hu, hud, h_u_fourth_bound⟩ := polynomial_construction_from_coefficients p ζ π e he s hs
  have h_not_unit_2 : π ^ e = (p : PadicAlgCl p) * u.eval π := by
    rw [h_u_fourth_bound, ← unique_derivation_implies_homogeneous_irreducibility]
    exact (mul_div_cancel₀ _ hp0).symm
  refine ⟨u, he, hm, pm_intertwining, h_zeta_pow, hζ, hπ, hu, hud, h_not_unit_2, by rw [h_u_fourth_bound, ← unique_derivation_implies_homogeneous_irreducibility, pi_norm_eq_one], ?_, ?_, complex_sign_to_zmod2⟩
  · intro x hx hx1
    obtain ⟨s', hs', hx'⟩ := hrep x hx hx1
    obtain ⟨U, hU, -, h_analytic_at_4⟩ := polynomial_construction_from_coefficients p ζ π e he s' hs'
    exact ⟨U, hU, hx'.trans h_analytic_at_4.symm⟩
  · intro G hG h_min_spec
    obtain ⟨f, hf_def⟩ : ∃ f : Polynomial (PadicAlgCl p),
        f = Polynomial.X ^ e - Polynomial.C (p : PadicAlgCl p) * u := ⟨_, rfl⟩
    rw [← hf_def]
    have hfe : f.eval π = 0 := by
      rw [hf_def]
      simp [h_not_unit_2]
    have hcs : ∀ P : Polynomial (PadicAlgCl p), (∀ k, P.coeff k ∈ band_bounded_set p ζ) →
        (↑P.coeffs : Set (PadicAlgCl p)) ⊆ band_bounded_set p ζ := by
      intro P hP c hc
      obtain ⟨n, -, rfl⟩ := Polynomial.mem_coeffs_iff.mp hc
      exact hP n
    have h_exists_9 : ∀ k, f.coeff k ∈ band_bounded_set p ζ := by
      intro k
      rw [hf_def, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul]
      refine sub_mem ?_ (mul_mem (natCast_mem _ p) (hu k))
      split_ifs
      exacts [one_mem _, zero_mem _]
    have h_nat_degree_eq : f.natDegree = e := by
      rw [hf_def, Polynomial.natDegree_sub_eq_left_of_natDegree_lt, Polynomial.natDegree_X_pow]
      rw [Polynomial.natDegree_X_pow]
      exact (Polynomial.natDegree_C_mul_le _ _).trans_lt hud
    have hfm : f.Monic := by
      show f.leadingCoeff = 1
      rw [Polynomial.leadingCoeff, h_nat_degree_eq, hf_def, Polynomial.coeff_sub, Polynomial.coeff_X_pow_self,
        Polynomial.coeff_C_mul, Polynomial.coeff_eq_zero_of_natDegree_lt hud, mul_zero, sub_zero]
    have h_fprime_eval_unit := hcs f h_exists_9
    have hcs_result := hcs G hG
    have update_exists : (f.toSubring (band_bounded_set p ζ) h_fprime_eval_unit).Monic := (Polynomial.monic_toSubring _ _ _).mpr hfm
    have h_frobenius_defect_eq := Polynomial.modByMonic_add_div (G.toSubring (band_bounded_set p ζ) hcs_result)
      (f.toSubring (band_bounded_set p ζ) h_fprime_eval_unit)
    have is_unit_preserved_under_ring_map := congrArg (Polynomial.map (band_bounded_set p ζ).subtype) h_frobenius_defect_eq
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_toSubring,
      Polynomial.map_toSubring] at is_unit_preserved_under_ring_map
    have h_transform_set : ∀ k, (Polynomial.map (band_bounded_set p ζ).subtype
        (G.toSubring (band_bounded_set p ζ) hcs_result %ₘ f.toSubring (band_bounded_set p ζ) h_fprime_eval_unit)).coeff k ∈ band_bounded_set p ζ := by
      intro k
      rw [Polynomial.coeff_map]
      exact SetLike.coe_mem _
    have h_has_fderiv_2 : (Polynomial.map (band_bounded_set p ζ).subtype
        (G.toSubring (band_bounded_set p ζ) hcs_result %ₘ f.toSubring (band_bounded_set p ζ) h_fprime_eval_unit)).natDegree < e := by
      rw [Polynomial.natDegree_map_eq_of_injective (band_bounded_set p ζ).subtype_injective]
      have h1 := Polynomial.natDegree_modByMonic_lt (G.toSubring (band_bounded_set p ζ) hcs_result) update_exists (by
        intro h
        have h2 := congrArg Polynomial.natDegree h
        rw [Polynomial.natDegree_toSubring, h_nat_degree_eq, Polynomial.natDegree_one] at h2
        omega)
      rwa [Polynomial.natDegree_toSubring, h_nat_degree_eq] at h1
    have hSc : ∀ k, (Polynomial.map (band_bounded_set p ζ).subtype
        (G.toSubring (band_bounded_set p ζ) hcs_result /ₘ f.toSubring (band_bounded_set p ζ) h_fprime_eval_unit)).coeff k ∈ band_bounded_set p ζ := by
      intro k
      rw [Polynomial.coeff_map]
      exact SetLike.coe_mem _
    generalize Polynomial.map (band_bounded_set p ζ).subtype
      (G.toSubring (band_bounded_set p ζ) hcs_result %ₘ f.toSubring (band_bounded_set p ζ) h_fprime_eval_unit) = R at is_unit_preserved_under_ring_map h_transform_set h_has_fderiv_2
    generalize Polynomial.map (band_bounded_set p ζ).subtype
      (G.toSubring (band_bounded_set p ζ) hcs_result /ₘ f.toSubring (band_bounded_set p ζ) h_fprime_eval_unit) = S at is_unit_preserved_under_ring_map hSc
    have r_nonneg : R.eval π = 0 := by
      have h5 := congrArg (Polynomial.eval π) is_unit_preserved_under_ring_map
      rw [Polynomial.eval_add, Polynomial.eval_mul, hfe, zero_mul, add_zero, h_min_spec] at h5
      exact h5
    have hR := polynomial_vanishing_implies_zero_padic_alg_cl_norm p π ζ e he h_valuation_eq_4 mul_inv_cancel_3 R h_transform_set h_has_fderiv_2 r_nonneg
    refine ⟨S, hSc, ?_⟩
    rw [← is_unit_preserved_under_ring_map, hR, zero_add]

theorem teichmuller_norm_le_one {p : ℕ} [Fact p.Prime] {ζ : PadicAlgCl p} {m : ℕ} (hm : 0 < m)
    (h_zeta_pow : ζ ^ m = 1) : ∀ r ∈ band_bounded_set p ζ, ‖r‖ ≤ 1 := by
  have hζ : ‖ζ‖ = 1 := by
    have h : ‖ζ‖ ^ m = 1 := by rw [← norm_pow, h_zeta_pow, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hm.ne').1 h
  intro r hr
  unfold band_bounded_set at hr
  induction hr using Subring.closure_induction with
  | mem x hx =>
    rcases hx with rfl | ⟨b, hb, rfl⟩
    · exact hζ.le
    · rw [norm_algebraMap']
      exact hb
  | zero => simp
  | one => simp
  | add x y _ _ hx hy => exact (PadicAlgCl.isNonarchimedean p x y).trans (max_le hx hy)
  | neg x _ hx => rwa [norm_neg]
  | mul x y _ _ hx hy =>
    rw [norm_mul]
    exact (mul_le_mul hx hy (norm_nonneg _) zero_le_one).trans (le_of_eq (one_mul 1))

theorem poly_eval_vanishing_bound {p : ℕ} [Fact p.Prime] (P : Polynomial (PadicAlgCl p)) (n : ℕ)
    (hP : ∀ k, ‖P.coeff k‖ ≤ 1) (h_find_spec : ∀ k < n, P.coeff k = 0) (x : PadicAlgCl p)
    (hx : ‖x‖ ≤ 1) : ‖P.eval x‖ ≤ ‖x‖ ^ n := by
  rw [Polynomial.eval_eq_sum_range]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (pow_nonneg (norm_nonneg _) _) ?_
  intro k _
  by_cases hk : k < n
  · rw [h_find_spec k hk, zero_mul, norm_zero]
    exact pow_nonneg (norm_nonneg _) _
  · rw [norm_mul, norm_pow]
    calc ‖P.coeff k‖ * ‖x‖ ^ k ≤ 1 * ‖x‖ ^ k :=
          mul_le_mul_of_nonneg_right (hP k) (pow_nonneg (norm_nonneg _) _)
      _ = ‖x‖ ^ k := one_mul _
      _ ≤ ‖x‖ ^ n := pow_le_pow_of_le_one (norm_nonneg _) hx (not_lt.1 hk)

theorem derivative_difference_bound (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    (e m : ℕ) (ζ π : PadicAlgCl p) (u : Polynomial (PadicAlgCl p))
    (hF : Frame p F e m ζ π u) (G H : Polynomial (PadicAlgCl p)) (n : ℕ)
    (hG : ∀ k, G.coeff k ∈ band_bounded_set p ζ) (hH : ∀ k, H.coeff k ∈ band_bounded_set p ζ)
    (h_gap_strict : Polynomial.X ^ n ∣ G) (term_zsqlvs : Polynomial.X ^ n ∣ H) (hGH : G.eval π = H.eval π) :
    ‖π * (Polynomial.derivative G).eval π - π * (Polynomial.derivative H).eval π‖ ≤
      ‖(p : PadicAlgCl p)‖ *
        ‖(e : PadicAlgCl p) - π * (Polynomial.derivative u).eval π / u.eval π‖ * ‖π‖ ^ n := by
  obtain ⟨he, hm, -, h_zeta_pow, -, -, hu, -, h_valuation_eq_4, hu1, -, log_height_division_bound, -⟩ := hF
  have hR := teichmuller_norm_le_one hm h_zeta_pow
  have hdc_2 : ∀ k, (G - H).coeff k ∈ band_bounded_set p ζ := fun k => by
    rw [Polynomial.coeff_sub]
    exact Subring.sub_mem _ (hG k) (hH k)
  have hD0 : (G - H).eval π = 0 := by rw [Polynomial.eval_sub, hGH, sub_self]
  obtain ⟨S, hS, h_last_hyp_2⟩ := log_height_division_bound (G - H) hdc_2 hD0
  have hp0 : (p : PadicAlgCl p) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hp1 : ‖(p : PadicAlgCl p)‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)) p, norm_algebraMap']
    exact Padic.norm_p_lt_one
  have h_level_bound : ‖π‖ < 1 := by
    have h : ‖π‖ ^ e = ‖(p : PadicAlgCl p)‖ := by rw [← norm_pow, h_valuation_eq_4, norm_mul, hu1, mul_one]
    by_contra hc
    have := one_le_pow₀ (n := e) (not_lt.1 hc)
    rw [h] at this
    exact absurd hp1 (not_lt.2 this)
  have hu0 : u.eval π ≠ 0 := by
    intro h
    rw [h, norm_zero] at hu1
    exact zero_ne_one hu1
  have hXE : ¬ Polynomial.X ∣ (Polynomial.X ^ e - Polynomial.C (p : PadicAlgCl p) * u) := by
    rw [Polynomial.X_dvd_iff, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
      Polynomial.coeff_C_mul]
    simp only [he.ne, ↓reduceIte, zero_sub, neg_eq_zero]
    intro h
    have hc0 : u.coeff 0 = 0 := (mul_eq_zero.1 h).resolve_left hp0
    have hle := poly_eval_vanishing_bound u 1 (fun k => hR _ (hu k))
      (fun k hk => by rw [Nat.lt_one_iff.1 hk]; exact hc0) π h_level_bound.le
    rw [hu1, pow_one] at hle
    exact absurd h_level_bound (not_lt.2 hle)
  have hXD : Polynomial.X ^ n ∣ G - H := dvd_sub h_gap_strict term_zsqlvs
  rw [h_last_hyp_2] at hXD
  have h_step_cond : Polynomial.X ^ n ∣ S :=
    Prime.pow_dvd_of_dvd_mul_left Polynomial.prime_X n hXE hXD
  have h_s_le_bound : ‖S.eval π‖ ≤ ‖π‖ ^ n :=
    poly_eval_vanishing_bound S n (fun k => hR _ (hS k)) (Polynomial.X_pow_dvd_iff.1 h_step_cond) π h_level_bound.le
  have h_e_eq_zero : (Polynomial.X ^ e - Polynomial.C (p : PadicAlgCl p) * u).eval π = 0 := by
    rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, h_valuation_eq_4, sub_self]
  have h_pow_succ_2 : π * π ^ (e - 1) = π ^ e := by rw [← pow_succ', Nat.sub_add_cancel he]
  have h3 : π * (Polynomial.derivative u).eval π / u.eval π * u.eval π =
      π * (Polynomial.derivative u).eval π := div_mul_cancel₀ _ hu0
  have key : π * (Polynomial.derivative
      (Polynomial.X ^ e - Polynomial.C (p : PadicAlgCl p) * u)).eval π =
      (p : PadicAlgCl p) * u.eval π *
        ((e : PadicAlgCl p) - π * (Polynomial.derivative u).eval π / u.eval π) := by
    rw [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_C_mul,
      Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    linear_combination (e : PadicAlgCl p) * h_pow_succ_2 + (e : PadicAlgCl p) * h_valuation_eq_4 +
      (p : PadicAlgCl p) * h3
  have hlhs : π * (Polynomial.derivative G).eval π - π * (Polynomial.derivative H).eval π =
      π * (Polynomial.derivative (G - H)).eval π := by
    rw [Polynomial.derivative_sub, Polynomial.eval_sub, mul_sub]
  rw [hlhs, h_last_hyp_2, Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_mul, h_e_eq_zero, zero_mul, add_zero, ← mul_assoc, key, norm_mul, norm_mul,
    norm_mul, hu1, mul_one]
  exact mul_le_mul_of_nonneg_left h_s_le_bound (mul_nonneg (norm_nonneg _) (norm_nonneg _))

theorem coeff_product_in_subring_padic_alg_cl_norm {R : Type*} [CommRing R] (S : Subring R) (f g : Polynomial R)
    (hf : ∀ k, f.coeff k ∈ S) (hg : ∀ k, g.coeff k ∈ S) : ∀ k, (f * g).coeff k ∈ S := by
  intro k
  rw [Polynomial.coeff_mul]
  exact S.sum_mem fun i _ => S.mul_mem (hf _) (hg _)

theorem coeff_sum_in_subring {R : Type*} [CommRing R] (S : Subring R) (f g : Polynomial R)
    (hf : ∀ k, f.coeff k ∈ S) (hg : ∀ k, g.coeff k ∈ S) : ∀ k, (f + g).coeff k ∈ S := by
  intro k
  rw [Polynomial.coeff_add]
  exact S.add_mem (hf _) (hg _)

theorem coeff_X_pow_in_subring {R : Type*} [CommRing R] (S : Subring R) (j : ℕ) :
    ∀ k, (Polynomial.X ^ j : Polynomial R).coeff k ∈ S := by
  intro k
  rw [Polynomial.coeff_X_pow]
  split_ifs
  · exact S.one_mem
  · exact S.zero_mem

theorem coeff_C_in_subring {R : Type*} [CommRing R] (S : Subring R) (a : R) (ha : a ∈ S) :
    ∀ k, (Polynomial.C a).coeff k ∈ S := by
  intro k
  rw [Polynomial.coeff_C]
  split_ifs
  · exact ha
  · exact S.zero_mem

theorem p_norm_positive_lt_one (p : ℕ) [Fact p.Prime] :
    0 < ‖(p : PadicAlgCl p)‖ ∧ ‖(p : PadicAlgCl p)‖ < 1 := by
  have h : ‖(p : PadicAlgCl p)‖ = ‖(p : ℚ_[p])‖ := by
    rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)) p]
    exact PadicAlgCl.norm_extends p (p : ℚ_[p])
  rw [h]
  refine ⟨norm_pos_iff.mpr ?_, Padic.norm_p_lt_one⟩
  exact_mod_cast (Fact.out : p.Prime).ne_zero

theorem frame_pi_properties (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    (e m : ℕ) (ζ π : PadicAlgCl p) (u : Polynomial (PadicAlgCl p))
    (hF : Frame p F e m ζ π u) :
    π ≠ 0 ∧ 0 < ‖π‖ ∧ ‖π‖ < 1 ∧ ‖π‖ ^ e = ‖(p : PadicAlgCl p)‖ := by
  obtain ⟨he, -, -, -, -, -, -, -, h_valuation_eq_4, hu1, -⟩ := hF
  obtain ⟨hp0, hp1⟩ := p_norm_positive_lt_one p
  have hn : ‖π‖ ^ e = ‖(p : PadicAlgCl p)‖ := by
    rw [← norm_pow, h_valuation_eq_4, norm_mul, hu1, mul_one]
  have pi_ne_zero_2 : π ≠ 0 := by
    rintro rfl
    rw [norm_zero, zero_pow he.ne'] at hn
    exact hp0.ne hn
  refine ⟨pi_ne_zero_2, norm_pos_iff.mpr pi_ne_zero_2, ?_, hn⟩
  by_contra hc
  have := one_le_pow₀ (n := e) (not_lt.mp hc)
  linarith

theorem real_pow_inequality_exponent {r : ℝ} (h0 : 0 < r) (h1 : r < 1) {i j : ℕ} (h : r ^ j ≤ r ^ i) :
    i ≤ j :=
  (pow_le_pow_iff_right_of_lt_one₀ h0 h1).mp h

theorem real_pow_decay_bound {r : ℝ} (h0 : 0 < r) (h1 : r < 1) (c : ℝ) : ∃ N : ℕ, c * r ^ N ≤ 1 := by
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr (by positivity : (0:ℝ) < |c| + 1)) h1
  refine ⟨N, ?_⟩
  have hc : c ≤ |c| := le_abs_self c
  have hrN : 0 ≤ r ^ N := by positivity
  calc c * r ^ N ≤ |c| * r ^ N := mul_le_mul_of_nonneg_right hc hrN
    _ ≤ (|c| + 1) * (|c| + 1)⁻¹ := by
        apply mul_le_mul (by linarith) hN.le hrN (by positivity)
    _ = 1 := mul_inv_cancel₀ (by positivity)

theorem frame_e_minus_pi_deriv_nonzero (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    (e m : ℕ) (ζ π : PadicAlgCl p) (u : Polynomial (PadicAlgCl p))
    (hF : Frame p F e m ζ π u) :
    (e : PadicAlgCl p) - π * (Polynomial.derivative u).eval π / u.eval π ≠ 0 := by
  obtain ⟨pi_ne_zero_2, -, -, -⟩ := frame_pi_properties p F e m ζ π u hF
  obtain ⟨he, -, -, -, -, -, hu, total_coeff_degree, h_valuation_eq_4, hu1, -, hmul, -⟩ := hF
  have hu0 : u.eval π ≠ 0 := by
    intro h
    rw [h, norm_zero] at hu1
    exact zero_ne_one hu1
  intro hγ
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
  set E : Polynomial (PadicAlgCl p) :=
    Polynomial.X ^ (k + 1) - Polynomial.C (p : PadicAlgCl p) * u with hE
  have finrank_bound : E.natDegree = k + 1 := by
    rw [hE, Polynomial.natDegree_sub_eq_left_of_natDegree_lt] <;>
      rw [Polynomial.natDegree_X_pow]
    exact lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _) total_coeff_degree
  have h_special_derivation : ∀ j, E.coeff j ∈ band_bounded_set p ζ := by
    intro j
    rw [hE, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    exact (band_bounded_set p ζ).sub_mem (coeff_X_pow_in_subring (band_bounded_set p ζ) (k + 1) j)
      ((band_bounded_set p ζ).mul_mem (natCast_mem _ p) (hu j))
  have hdc_2 : ∀ j, (Polynomial.derivative E).coeff j ∈ band_bounded_set p ζ := by
    intro j
    rw [Polynomial.coeff_derivative]
    exact (band_bounded_set p ζ).mul_mem (h_special_derivation _) ((band_bounded_set p ζ).add_mem (natCast_mem _ j) (band_bounded_set p ζ).one_mem)
  have h_obtain_3 : π * (Polynomial.derivative E).eval π = 0 := by
    have h1 : π * (Polynomial.derivative E).eval π =
        (k + 1 : PadicAlgCl p) * π ^ (k + 1) - p * π * (Polynomial.derivative u).eval π := by
      rw [hE, Polynomial.derivative_sub, Polynomial.derivative_X_pow_succ,
        Polynomial.derivative_C_mul]
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      ring
    rw [h1]
    have h2 : (p : PadicAlgCl p) = π ^ (k + 1) / u.eval π := by
      rw [h_valuation_eq_4]; field_simp
    rw [h2]
    have h3 : ((↑(k + 1) : ℕ) : PadicAlgCl p) = π * (Polynomial.derivative u).eval π / u.eval π :=
      sub_eq_zero.mp hγ
    push_cast at h3
    rw [h3]
    field_simp
    ring
  have h_sigma_eval_sub : (Polynomial.derivative E).eval π = 0 := by
    rcases mul_eq_zero.mp h_obtain_3 with h | h
    · exact absurd h pi_ne_zero_2
    · exact h
  obtain ⟨S, -, hS⟩ := hmul _ hdc_2 h_sigma_eval_sub
  have hD0 : Polynomial.derivative E ≠ 0 := by
    intro h0
    have hc := congrArg (fun q => Polynomial.coeff q k) h0
    simp only [Polynomial.coeff_derivative, Polynomial.coeff_zero] at hc
    have desc_factor : E.coeff (k + 1) = 1 := by
      rw [hE, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self,
        Polynomial.coeff_eq_zero_of_natDegree_lt total_coeff_degree, mul_zero, sub_zero]
    rw [desc_factor, one_mul] at hc
    exact (Nat.cast_add_one_ne_zero k) hc
  have h_e_eq_zero : E ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at finrank_bound
    omega
  have hS0 : S ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hS
    exact hD0 hS
  have hlt := Polynomial.natDegree_derivative_lt (p := E) (by omega)
  rw [hS, Polynomial.natDegree_mul h_e_eq_zero hS0] at hlt
  omega

theorem frame_element_factorization (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    (e m : ℕ) (ζ π : PadicAlgCl p) (u : Polynomial (PadicAlgCl p))
    (hF : Frame p F e m ζ π u) (x : PadicAlgCl p) (hx : x ∈ F) (hx0 : x ≠ 0) :
    ∃ q : ℤ × Polynomial (PadicAlgCl p), (∀ k, q.2.coeff k ∈ band_bounded_set p ζ) ∧
      x = π ^ q.1 * q.2.eval π ∧ ‖q.2.eval π‖ = 1 := by
  obtain ⟨pi_ne_zero_2, s_val_pos, -, -⟩ := frame_pi_properties p F e m ζ π u hF
  obtain ⟨-, -, -, -, -, h_pi_base_change, -, -, -, -, exp_nilpotent_intertiner, -, complex_sign_to_zmod2⟩ := hF
  obtain ⟨n, hn⟩ := complex_sign_to_zmod2 x hx hx0
  have h_factorization : π ^ n ∈ F := by
    rcases n with k | k
    · rw [Int.ofNat_eq_natCast, zpow_natCast]
      exact pow_mem h_pi_base_change k
    · rw [zpow_negSucc]
      exact inv_mem (pow_mem h_pi_base_change _)
  have norm_nonneg_z : π ^ n ≠ 0 := zpow_ne_zero n pi_ne_zero_2
  have hy : ‖x / π ^ n‖ = 1 := by
    rw [norm_div, norm_zpow, hn, div_self (zpow_ne_zero n s_val_pos.ne')]
  obtain ⟨U, hU, h_analytic_at_4⟩ := exp_nilpotent_intertiner (x / π ^ n) (div_mem hx h_factorization) hy.le
  refine ⟨(n, U), hU, ?_, ?_⟩
  · show x = π ^ n * U.eval π
    rw [← h_analytic_at_4, mul_div_cancel₀ _ norm_nonneg_z]
  · show ‖U.eval π‖ = 1
    rw [← h_analytic_at_4, hy]

theorem frame_polynomial_construction (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    (e m : ℕ) (ζ π : PadicAlgCl p) (u : Polynomial (PadicAlgCl p))
    (hF : Frame p F e m ζ π u) (γ : PadicAlgCl p) (h_diag_bound : γ ≠ 0)
    (l : PadicAlgCl p → PadicAlgCl p)
    (hl : ∀ x ∈ F, x ≠ 0 → ∃ q : ℤ × Polynomial (PadicAlgCl p), (∀ k, q.2.coeff k ∈ band_bounded_set p ζ) ∧
      x = π ^ q.1 * q.2.eval π ∧ ‖q.2.eval π‖ = 1 ∧
      γ * l x = (q.1 : PadicAlgCl p) + π * (Polynomial.derivative q.2).eval π / q.2.eval π)
    (x : PadicAlgCl p) (hx : x ∈ F) (hx0 : x ≠ 0) (N : ℕ) (hN : ‖x‖ * ‖π‖ ^ N ≤ 1) :
    ∃ P : Polynomial (PadicAlgCl p), ∃ j : ℕ, (∀ k, P.coeff k ∈ band_bounded_set p ζ) ∧
      Polynomial.X ^ j ∣ P ∧ P.eval π = π ^ N * x ∧ ‖π‖ ^ j = ‖x‖ * ‖π‖ ^ N ∧
      π * (Polynomial.derivative P).eval π = π ^ N * x * ((N : PadicAlgCl p) + γ * l x) := by
  obtain ⟨pi_ne_zero_2, s_val_pos, h_level_bound, -⟩ := frame_pi_properties p F e m ζ π u hF
  obtain ⟨⟨n, U⟩, hU, hxU, extension_defect, rank_subset_le⟩ := hl x hx hx0
  simp only at hU hxU extension_defect rank_subset_le
  have h_bound_26 : U.eval π ≠ 0 := by
    intro h
    rw [h, norm_zero] at extension_defect
    exact zero_ne_one extension_defect
  have hxn : ‖x‖ = ‖π‖ ^ n := by rw [hxU, norm_mul, norm_zpow, extension_defect, mul_one]
  have hnN : 0 ≤ n + N := by
    have h1 : ‖π‖ ^ (n + N) ≤ ‖π‖ ^ (0 : ℤ) := by
      rw [zpow_add₀ s_val_pos.ne', zpow_natCast, ← hxn, zpow_zero]
      exact hN
    exact (zpow_le_zpow_iff_right_of_lt_one₀ s_val_pos h_level_bound).mp h1
  set j := (n + N).toNat with hj
  have eval2_eq_upper_half : (j : ℤ) = n + N := Int.toNat_of_nonneg hnN
  have hpj : π ^ j = π ^ N * π ^ n := by
    rw [← zpow_natCast, eval2_eq_upper_half, zpow_add₀ pi_ne_zero_2, zpow_natCast, mul_comm]
  have h_norm_pi_pow : ‖π‖ ^ j = ‖x‖ * ‖π‖ ^ N := by
    rw [← norm_pow, hpj, norm_mul, norm_pow, norm_zpow, hxn, mul_comm]
  have j_not_in_k : (j : PadicAlgCl p) = (N : PadicAlgCl p) + (n : PadicAlgCl p) := by
    have : ((j : ℤ) : PadicAlgCl p) = ((n + N : ℤ) : PadicAlgCl p) := by rw [eval2_eq_upper_half]
    push_cast at this
    rw [this, add_comm]
  refine ⟨Polynomial.X ^ j * U, j, coeff_product_in_subring_padic_alg_cl_norm _ _ _ (coeff_X_pow_in_subring _ j) hU,
    dvd_mul_right _ _, ?_, h_norm_pi_pow, ?_⟩
  · rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, hpj, hxU]
    ring
  · have hD : π * (Polynomial.derivative (Polynomial.X ^ j * U)).eval π =
        (j : PadicAlgCl p) * π ^ j * U.eval π + π ^ j * (π * (Polynomial.derivative U).eval π) := by
      rw [Polynomial.derivative_mul]
      rcases Nat.eq_zero_or_pos j with h0 | hpos
      · rw [h0]
        simp
      · obtain ⟨i, hi⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
        rw [hi, Polynomial.derivative_X_pow_succ]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X]
        push_cast
        ring
    rw [hD, rank_subset_le, j_not_in_k, hxU, hpj]
    field_simp
    ring

theorem frame_derivative_approximation_bound (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    (e m : ℕ) (ζ π : PadicAlgCl p) (u : Polynomial (PadicAlgCl p))
    (hF : Frame p F e m ζ π u) (γ : PadicAlgCl p) (h_diag_bound : γ ≠ 0)
    (l : PadicAlgCl p → PadicAlgCl p)
    (hl : ∀ x ∈ F, x ≠ 0 → ∃ q : ℤ × Polynomial (PadicAlgCl p), (∀ k, q.2.coeff k ∈ band_bounded_set p ζ) ∧
      x = π ^ q.1 * q.2.eval π ∧ ‖q.2.eval π‖ = 1 ∧
      γ * l x = (q.1 : PadicAlgCl p) + π * (Polynomial.derivative q.2).eval π / q.2.eval π)
    (construction_bound : ∀ (G H : Polynomial (PadicAlgCl p)) (n : ℕ), (∀ k, G.coeff k ∈ band_bounded_set p ζ) →
      (∀ k, H.coeff k ∈ band_bounded_set p ζ) → Polynomial.X ^ n ∣ G → Polynomial.X ^ n ∣ H →
      G.eval π = H.eval π →
      ‖π * (Polynomial.derivative G).eval π - π * (Polynomial.derivative H).eval π‖ ≤
        ‖(p : PadicAlgCl p)‖ * ‖γ‖ * ‖π‖ ^ n)
    (x : PadicAlgCl p) (hx : x ∈ F) (G : Polynomial (PadicAlgCl p)) (N K : ℕ)
    (hG : ∀ k, G.coeff k ∈ band_bounded_set p ζ) (hGK : Polynomial.X ^ K ∣ G) (const_fn_bound : G.eval π = π ^ N * x)
    (hxK : ‖x‖ * ‖π‖ ^ N ≤ ‖π‖ ^ K) :
    ‖π * (Polynomial.derivative G).eval π - π ^ N * x * ((N : PadicAlgCl p) + γ * l x)‖ ≤
      ‖(p : PadicAlgCl p)‖ * ‖γ‖ * ‖π‖ ^ K := by
  obtain ⟨-, s_val_pos, h_level_bound, -⟩ := frame_pi_properties p F e m ζ π u hF
  by_cases hx0 : x = 0
  · subst hx0
    have h := construction_bound G 0 K hG (fun k => by simp [(band_bounded_set p ζ).zero_mem]) hGK (dvd_zero _)
      (by rw [const_fn_bound]; simp)
    simpa using h
  · obtain ⟨P, j, hP, h_coset_prop, hPe, hjn, h_product_bound_3⟩ := frame_polynomial_construction p F e m ζ π u hF γ h_diag_bound l hl x hx hx0 N
      (hxK.trans (pow_le_one₀ s_val_pos.le h_level_bound.le))
    have hKj : K ≤ j := real_pow_inequality_exponent s_val_pos h_level_bound (by rw [hjn]; exact hxK)
    have h := construction_bound G P K hG hP hGK ((pow_dvd_pow _ hKj).trans h_coset_prop) (by rw [const_fn_bound, hPe])
    rw [h_product_bound_3] at h
    exact h

theorem log_map_multiplicative_approx (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    (e m : ℕ) (ζ π : PadicAlgCl p) (u : Polynomial (PadicAlgCl p))
    (hF : Frame p F e m ζ π u) (γ : PadicAlgCl p) (h_diag_bound : γ ≠ 0)
    (l : PadicAlgCl p → PadicAlgCl p)
    (hl : ∀ x ∈ F, x ≠ 0 → ∃ q : ℤ × Polynomial (PadicAlgCl p), (∀ k, q.2.coeff k ∈ band_bounded_set p ζ) ∧
      x = π ^ q.1 * q.2.eval π ∧ ‖q.2.eval π‖ = 1 ∧
      γ * l x = (q.1 : PadicAlgCl p) + π * (Polynomial.derivative q.2).eval π / q.2.eval π)
    (construction_bound : ∀ (G H : Polynomial (PadicAlgCl p)) (n : ℕ), (∀ k, G.coeff k ∈ band_bounded_set p ζ) →
      (∀ k, H.coeff k ∈ band_bounded_set p ζ) → Polynomial.X ^ n ∣ G → Polynomial.X ^ n ∣ H →
      G.eval π = H.eval π →
      ‖π * (Polynomial.derivative G).eval π - π * (Polynomial.derivative H).eval π‖ ≤
        ‖(p : PadicAlgCl p)‖ * ‖γ‖ * ‖π‖ ^ n)
    (a : PadicAlgCl p) (ha : a ∈ F) (b : PadicAlgCl p) (hb : b ∈ F) (ha0 : a ≠ 0)
    (corollary_Q : b ≠ 0) : ‖l (a * b) - l a - l b‖ ≤ ‖(p : PadicAlgCl p)‖ := by
  obtain ⟨pi_ne_zero_2, s_val_pos, h_level_bound, -⟩ := frame_pi_properties p F e m ζ π u hF
  obtain ⟨N, hN⟩ := real_pow_decay_bound s_val_pos h_level_bound (max ‖a‖ ‖b‖)
  have norm_eq_a : ‖a‖ * ‖π‖ ^ N ≤ 1 :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)).trans hN
  have h_sc_reaches : ‖b‖ * ‖π‖ ^ N ≤ 1 :=
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)).trans hN
  obtain ⟨valuation_derivation_degree, i, hPa, h_degree_bound_20, h_degree_bound_22, hi, h_final_condition⟩ :=
    frame_polynomial_construction p F e m ζ π u hF γ h_diag_bound l hl a ha ha0 N norm_eq_a
  obtain ⟨polynomial_growth_closure, j, hPb, h_rho_2, hbound_2, hj, h_rho_prop⟩ :=
    frame_polynomial_construction p F e m ζ π u hF γ h_diag_bound l hl b hb corollary_Q N h_sc_reaches
  have h := frame_derivative_approximation_bound p F e m ζ π u hF γ h_diag_bound l hl construction_bound (a * b) (F.mul_mem ha hb) (valuation_derivation_degree * polynomial_growth_closure)
    (N + N) (i + j) (coeff_product_in_subring_padic_alg_cl_norm _ _ _ hPa hPb)
    (by rw [pow_add]; exact mul_dvd_mul h_degree_bound_20 h_rho_2)
    (by rw [Polynomial.eval_mul, h_degree_bound_22, hbound_2]; ring)
    (le_of_eq (by rw [pow_add, pow_add, hi, hj, norm_mul]; ring))
  have hD : π * (Polynomial.derivative (valuation_derivation_degree * polynomial_growth_closure)).eval π =
      (π * (Polynomial.derivative valuation_derivation_degree).eval π) * polynomial_growth_closure.eval π +
        valuation_derivation_degree.eval π * (π * (Polynomial.derivative polynomial_growth_closure).eval π) := by
    rw [Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_mul]
    ring
  have hE : π * (Polynomial.derivative (valuation_derivation_degree * polynomial_growth_closure)).eval π -
      π ^ (N + N) * (a * b) * (((N + N : ℕ) : PadicAlgCl p) + γ * l (a * b)) =
      -(π ^ (N + N) * a * b * γ * (l (a * b) - l a - l b)) := by
    rw [hD, h_final_condition, h_rho_prop, h_degree_bound_22, hbound_2]
    push_cast
    ring
  rw [hE, norm_neg] at h
  have hM : 0 < ‖π‖ ^ (N + N) * ‖a‖ * ‖b‖ * ‖γ‖ := by
    have := norm_pos_iff.mpr ha0
    have := norm_pos_iff.mpr corollary_Q
    have := norm_pos_iff.mpr h_diag_bound
    positivity
  refine le_of_mul_le_mul_left ?_ hM
  calc ‖π‖ ^ (N + N) * ‖a‖ * ‖b‖ * ‖γ‖ * ‖l (a * b) - l a - l b‖
      = ‖π ^ (N + N) * a * b * γ * (l (a * b) - l a - l b)‖ := by
        simp only [norm_mul, norm_pow]
    _ ≤ ‖(p : PadicAlgCl p)‖ * ‖γ‖ * ‖π‖ ^ (i + j) := h
    _ = ‖π‖ ^ (N + N) * ‖a‖ * ‖b‖ * ‖γ‖ * ‖(p : PadicAlgCl p)‖ := by
        rw [pow_add, pow_add, hi, hj]
        ring

theorem log_map_additive_approx (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    (e m : ℕ) (ζ π : PadicAlgCl p) (u : Polynomial (PadicAlgCl p))
    (hF : Frame p F e m ζ π u) (γ : PadicAlgCl p) (h_diag_bound : γ ≠ 0)
    (l : PadicAlgCl p → PadicAlgCl p)
    (hl : ∀ x ∈ F, x ≠ 0 → ∃ q : ℤ × Polynomial (PadicAlgCl p), (∀ k, q.2.coeff k ∈ band_bounded_set p ζ) ∧
      x = π ^ q.1 * q.2.eval π ∧ ‖q.2.eval π‖ = 1 ∧
      γ * l x = (q.1 : PadicAlgCl p) + π * (Polynomial.derivative q.2).eval π / q.2.eval π)
    (construction_bound : ∀ (G H : Polynomial (PadicAlgCl p)) (n : ℕ), (∀ k, G.coeff k ∈ band_bounded_set p ζ) →
      (∀ k, H.coeff k ∈ band_bounded_set p ζ) → Polynomial.X ^ n ∣ G → Polynomial.X ^ n ∣ H →
      G.eval π = H.eval π →
      ‖π * (Polynomial.derivative G).eval π - π * (Polynomial.derivative H).eval π‖ ≤
        ‖(p : PadicAlgCl p)‖ * ‖γ‖ * ‖π‖ ^ n)
    (a : PadicAlgCl p) (ha : a ∈ F) (b : PadicAlgCl p) (hb : b ∈ F) :
    ‖(a + b) * l (a + b) - a * l a - b * l b‖ ≤ ‖(p : PadicAlgCl p)‖ * max ‖a‖ ‖b‖ := by
  obtain ⟨pi_ne_zero_2, s_val_pos, h_level_bound, -⟩ := frame_pi_properties p F e m ζ π u hF
  have hp0 := (p_norm_positive_lt_one p).1
  by_cases ha0 : a = 0
  · subst ha0
    simp only [zero_add, zero_mul, sub_zero, sub_self, norm_zero]
    positivity
  by_cases corollary_Q : b = 0
  · subst corollary_Q
    simp only [add_zero, zero_mul, sub_self, norm_zero]
    positivity
  obtain ⟨N, hN⟩ := real_pow_decay_bound s_val_pos h_level_bound (max ‖a‖ ‖b‖)
  have norm_eq_a : ‖a‖ * ‖π‖ ^ N ≤ 1 :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)).trans hN
  have h_sc_reaches : ‖b‖ * ‖π‖ ^ N ≤ 1 :=
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)).trans hN
  obtain ⟨valuation_derivation_degree, i, hPa, h_degree_bound_20, h_degree_bound_22, hi, h_final_condition⟩ :=
    frame_polynomial_construction p F e m ζ π u hF γ h_diag_bound l hl a ha ha0 N norm_eq_a
  obtain ⟨polynomial_growth_closure, j, hPb, h_rho_2, hbound_2, hj, h_rho_prop⟩ :=
    frame_polynomial_construction p F e m ζ π u hF γ h_diag_bound l hl b hb corollary_Q N h_sc_reaches
  have exists_orthogonal_nilpotent_element : ‖π‖ ^ min i j = max ‖a‖ ‖b‖ * ‖π‖ ^ N := by
    rw [max_mul_of_nonneg _ _ (by positivity), ← hi, ← hj]
    rcases le_total i j with h | h
    · rw [min_eq_left h, max_eq_left (pow_le_pow_of_le_one s_val_pos.le h_level_bound.le h)]
    · rw [min_eq_right h, max_eq_right (pow_le_pow_of_le_one s_val_pos.le h_level_bound.le h)]
  have h := frame_derivative_approximation_bound p F e m ζ π u hF γ h_diag_bound l hl construction_bound (a + b) (F.add_mem ha hb) (valuation_derivation_degree + polynomial_growth_closure)
    N (min i j) (coeff_sum_in_subring _ _ _ hPa hPb)
    (dvd_add ((pow_dvd_pow _ (min_le_left i j)).trans h_degree_bound_20)
      ((pow_dvd_pow _ (min_le_right i j)).trans h_rho_2))
    (by rw [Polynomial.eval_add, h_degree_bound_22, hbound_2]; ring)
    (by
      rw [exists_orthogonal_nilpotent_element]
      exact mul_le_mul_of_nonneg_right (PadicAlgCl.isNonarchimedean p a b) (by positivity))
  have hE : π * (Polynomial.derivative (valuation_derivation_degree + polynomial_growth_closure)).eval π -
      π ^ N * (a + b) * ((N : PadicAlgCl p) + γ * l (a + b)) =
      -(π ^ N * γ * ((a + b) * l (a + b) - a * l a - b * l b)) := by
    rw [Polynomial.derivative_add, Polynomial.eval_add, mul_add, h_final_condition, h_rho_prop]
    ring
  rw [hE, norm_neg, exists_orthogonal_nilpotent_element] at h
  have hM : 0 < ‖π‖ ^ N * ‖γ‖ := by
    have := norm_pos_iff.mpr h_diag_bound
    positivity
  refine le_of_mul_le_mul_left ?_ hM
  calc ‖π‖ ^ N * ‖γ‖ * ‖(a + b) * l (a + b) - a * l a - b * l b‖
      = ‖π ^ N * γ * ((a + b) * l (a + b) - a * l a - b * l b)‖ := by
        simp only [norm_mul, norm_pow]
    _ ≤ ‖(p : PadicAlgCl p)‖ * ‖γ‖ * (max ‖a‖ ‖b‖ * ‖π‖ ^ N) := h
    _ = ‖π‖ ^ N * ‖γ‖ * (‖(p : PadicAlgCl p)‖ * max ‖a‖ ‖b‖) := by ring

theorem log_map_of_p_near_one (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    (e m : ℕ) (ζ π : PadicAlgCl p) (u : Polynomial (PadicAlgCl p))
    (hF : Frame p F e m ζ π u) (γ : PadicAlgCl p) (h_diag_bound : γ ≠ 0)
    (l : PadicAlgCl p → PadicAlgCl p)
    (hl : ∀ x ∈ F, x ≠ 0 → ∃ q : ℤ × Polynomial (PadicAlgCl p), (∀ k, q.2.coeff k ∈ band_bounded_set p ζ) ∧
      x = π ^ q.1 * q.2.eval π ∧ ‖q.2.eval π‖ = 1 ∧
      γ * l x = (q.1 : PadicAlgCl p) + π * (Polynomial.derivative q.2).eval π / q.2.eval π)
    (hγ : γ = (e : PadicAlgCl p) - π * (Polynomial.derivative u).eval π / u.eval π)
    (construction_bound : ∀ (G H : Polynomial (PadicAlgCl p)) (n : ℕ), (∀ k, G.coeff k ∈ band_bounded_set p ζ) →
      (∀ k, H.coeff k ∈ band_bounded_set p ζ) → Polynomial.X ^ n ∣ G → Polynomial.X ^ n ∣ H →
      G.eval π = H.eval π →
      ‖π * (Polynomial.derivative G).eval π - π * (Polynomial.derivative H).eval π‖ ≤
        ‖(p : PadicAlgCl p)‖ * ‖γ‖ * ‖π‖ ^ n) :
    ‖l p - 1‖ ≤ ‖(p : PadicAlgCl p)‖ := by
  obtain ⟨pi_ne_zero_2, s_val_pos, h_level_bound, h_valuation_eq_4⟩ := frame_pi_properties p F e m ζ π u hF
  obtain ⟨hp0, hp1⟩ := p_norm_positive_lt_one p
  have hF' := hF
  obtain ⟨he, -, -, -, -, -, hu, -, h_extra_cond_2, hu1, -⟩ := hF'
  have hu0 : u.eval π ≠ 0 := by
    intro h
    rw [h, norm_zero] at hu1
    exact zero_ne_one hu1
  have hpne : (p : PadicAlgCl p) ≠ 0 := norm_pos_iff.mp hp0
  obtain ⟨P, j, hP, h_coset_prop, hPe, hjn, h_product_bound_3⟩ := frame_polynomial_construction p F e m ζ π u hF γ h_diag_bound l hl p
    (IntermediateField.natCast_mem F p) hpne 0 (by rw [pow_zero, mul_one]; exact hp1.le)
  rw [pow_zero, mul_one] at hjn
  rw [pow_zero, one_mul] at hPe h_product_bound_3
  have h_e_s_in_j : e ≤ j := real_pow_inequality_exponent s_val_pos h_level_bound (by rw [hjn, h_valuation_eq_4])
  have h := construction_bound (P * u) (Polynomial.X ^ e) e (coeff_product_in_subring_padic_alg_cl_norm _ _ _ hP hu)
    (coeff_X_pow_in_subring _ e) (dvd_mul_of_dvd_left ((pow_dvd_pow _ h_e_s_in_j).trans h_coset_prop) _) dvd_rfl
    (by rw [Polynomial.eval_mul, hPe, Polynomial.eval_pow, Polynomial.eval_X, h_extra_cond_2])
  have hXe : π * (Polynomial.derivative (Polynomial.X ^ e)).eval π = e * π ^ e := by
    obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
    rw [Polynomial.derivative_X_pow_succ]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    push_cast
    ring
  have hE : π * (Polynomial.derivative (P * u)).eval π -
      π * (Polynomial.derivative (Polynomial.X ^ e)).eval π =
      (p : PadicAlgCl p) * u.eval π * γ * (l p - 1) := by
    rw [hXe, Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_mul, hPe, h_extra_cond_2]
    have local_cont_diff_congruence_2 : π * ((Polynomial.derivative P).eval π * u.eval π) =
        (π * (Polynomial.derivative P).eval π) * u.eval π := by ring
    rw [mul_add, local_cont_diff_congruence_2, h_product_bound_3]
    simp only [Nat.cast_zero, zero_add]
    rw [hγ]
    field_simp
    ring
  rw [hE, h_valuation_eq_4] at h
  have hM : 0 < ‖(p : PadicAlgCl p)‖ * ‖γ‖ := by
    have := norm_pos_iff.mpr h_diag_bound
    positivity
  refine le_of_mul_le_mul_left ?_ hM
  calc ‖(p : PadicAlgCl p)‖ * ‖γ‖ * ‖l p - 1‖
      = ‖(p : PadicAlgCl p) * u.eval π * γ * (l p - 1)‖ := by
        simp only [norm_mul, hu1, mul_one]
    _ ≤ ‖(p : PadicAlgCl p)‖ * ‖γ‖ * ‖(p : PadicAlgCl p)‖ := h

theorem log_map_unit_bound (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    (e m : ℕ) (ζ π : PadicAlgCl p) (u : Polynomial (PadicAlgCl p))
    (hF : Frame p F e m ζ π u) (γ : PadicAlgCl p) (h_diag_bound : γ ≠ 0)
    (l : PadicAlgCl p → PadicAlgCl p)
    (hl : ∀ x ∈ F, x ≠ 0 → ∃ q : ℤ × Polynomial (PadicAlgCl p), (∀ k, q.2.coeff k ∈ band_bounded_set p ζ) ∧
      x = π ^ q.1 * q.2.eval π ∧ ‖q.2.eval π‖ = 1 ∧
      γ * l x = (q.1 : PadicAlgCl p) + π * (Polynomial.derivative q.2).eval π / q.2.eval π)
    (construction_bound : ∀ (G H : Polynomial (PadicAlgCl p)) (n : ℕ), (∀ k, G.coeff k ∈ band_bounded_set p ζ) →
      (∀ k, H.coeff k ∈ band_bounded_set p ζ) → Polynomial.X ^ n ∣ G → Polynomial.X ^ n ∣ H →
      G.eval π = H.eval π →
      ‖π * (Polynomial.derivative G).eval π - π * (Polynomial.derivative H).eval π‖ ≤
        ‖(p : PadicAlgCl p)‖ * ‖γ‖ * ‖π‖ ^ n) (b : ℚ_[p]) (hb : ‖b‖ = 1) :
    ‖l (algebraMap ℚ_[p] (PadicAlgCl p) b)‖ ≤ ‖(p : PadicAlgCl p)‖ := by
  set x := algebraMap ℚ_[p] (PadicAlgCl p) b with h_x_def
  have hx1 : ‖x‖ = 1 := by rw [h_x_def, ← hb]; exact PadicAlgCl.norm_extends p b
  have hxR : x ∈ band_bounded_set p ζ :=
    Subring.subset_closure (Set.mem_insert_of_mem _ ⟨b, le_of_eq hb, rfl⟩)
  have h := frame_derivative_approximation_bound p F e m ζ π u hF γ h_diag_bound l hl construction_bound x (F.algebraMap_mem b)
    (Polynomial.C x) 0 0 (coeff_C_in_subring _ x hxR) (by rw [pow_zero]; exact one_dvd _)
    (by rw [Polynomial.eval_C, pow_zero, one_mul]) (by rw [hx1, pow_zero, mul_one])
  have hE : π * (Polynomial.derivative (Polynomial.C x)).eval π -
      π ^ 0 * x * (((0 : ℕ) : PadicAlgCl p) + γ * l x) = -(x * γ * l x) := by
    rw [Polynomial.derivative_C]
    simp only [Polynomial.eval_zero, mul_zero, pow_zero, one_mul, Nat.cast_zero, zero_add,
      zero_sub]
    ring
  rw [hE, norm_neg, pow_zero, mul_one] at h
  have hM : 0 < ‖γ‖ := norm_pos_iff.mpr h_diag_bound
  refine le_of_mul_le_mul_left ?_ hM
  calc ‖γ‖ * ‖l x‖ = ‖x * γ * l x‖ := by simp only [norm_mul, hx1, one_mul]
    _ ≤ ‖(p : PadicAlgCl p)‖ * ‖γ‖ := h
    _ = ‖γ‖ * ‖(p : PadicAlgCl p)‖ := mul_comm _ _

theorem log_map_exists (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    (e m : ℕ) (ζ π : PadicAlgCl p) (u : Polynomial (PadicAlgCl p))
    (hF : Frame p F e m ζ π u)
    (construction_bound : ∀ (G H : Polynomial (PadicAlgCl p)) (n : ℕ), (∀ k, G.coeff k ∈ band_bounded_set p ζ) →
      (∀ k, H.coeff k ∈ band_bounded_set p ζ) → Polynomial.X ^ n ∣ G → Polynomial.X ^ n ∣ H →
      G.eval π = H.eval π →
      ‖π * (Polynomial.derivative G).eval π - π * (Polynomial.derivative H).eval π‖ ≤
        ‖(p : PadicAlgCl p)‖ *
          ‖(e : PadicAlgCl p) - π * (Polynomial.derivative u).eval π / u.eval π‖ * ‖π‖ ^ n) :
    ∃ l : PadicAlgCl p → PadicAlgCl p, valuation_structure_valuation_core_properties p F l := by
  have hrep := frame_element_factorization p F e m ζ π u hF
  have h_diag_bound := frame_e_minus_pi_deriv_nonzero p F e m ζ π u hF
  set γ := (e : PadicAlgCl p) - π * (Polynomial.derivative u).eval π / u.eval π with hγ
  obtain ⟨l, h_l_eq⟩ : ∃ l : PadicAlgCl p → PadicAlgCl p, l = fun x =>
      if h : x ∈ F ∧ x ≠ 0 then
        (((Classical.choose (hrep x h.1 h.2)).1 : PadicAlgCl p) +
          π * (Polynomial.derivative (Classical.choose (hrep x h.1 h.2)).2).eval π /
            (Classical.choose (hrep x h.1 h.2)).2.eval π) / γ
      else 0 := ⟨_, rfl⟩
  have hl : ∀ x ∈ F, x ≠ 0 → ∃ q : ℤ × Polynomial (PadicAlgCl p), (∀ k, q.2.coeff k ∈ band_bounded_set p ζ) ∧
      x = π ^ q.1 * q.2.eval π ∧ ‖q.2.eval π‖ = 1 ∧
      γ * l x = (q.1 : PadicAlgCl p) + π * (Polynomial.derivative q.2).eval π / q.2.eval π := by
    intro x hx hx0
    obtain ⟨h1, h2, h3⟩ := Classical.choose_spec (hrep x hx hx0)
    refine ⟨_, h1, h2, h3, ?_⟩
    rw [h_l_eq]
    dsimp only
    rw [dif_pos ⟨hx, hx0⟩, mul_div_cancel₀ _ h_diag_bound]
  refine ⟨l, fun a ha b hb ha0 corollary_Q => ?_, fun a ha b hb => ?_, ?_, fun b hb => ?_⟩
  · exact log_map_multiplicative_approx p F e m ζ π u hF γ h_diag_bound l hl construction_bound a ha b hb ha0 corollary_Q
  · exact log_map_additive_approx p F e m ζ π u hF γ h_diag_bound l hl construction_bound a ha b hb
  · exact log_map_of_p_near_one p F e m ζ π u hF γ h_diag_bound l hl hγ construction_bound
  · exact log_map_unit_bound p F e m ζ π u hF γ h_diag_bound l hl construction_bound b hb

theorem padic_algcl_norm_add_le_max {p : ℕ} [Fact p.Prime] (x y : PadicAlgCl p) : ‖x + y‖ ≤ max ‖x‖ ‖y‖ :=
  PadicAlgCl.isNonarchimedean p x y

theorem padic_algcl_norm_add_three_le {p : ℕ} [Fact p.Prime] (x y z : PadicAlgCl p) {c : ℝ} (hx : ‖x‖ ≤ c)
    (hy : ‖y‖ ≤ c) (hz : ‖z‖ ≤ c) : ‖x + y + z‖ ≤ c :=
  (padic_algcl_norm_add_le_max _ _).trans (max_le ((padic_algcl_norm_add_le_max _ _).trans (max_le hx hy)) hz)

theorem log_map_one_bound {p : ℕ} [Fact p.Prime] {F : IntermediateField ℚ_[p] (PadicAlgCl p)}
    {l : PadicAlgCl p → PadicAlgCl p} (hl : valuation_structure_valuation_core_properties p F l) : ‖l 1‖ ≤ ‖(p : PadicAlgCl p)‖ := by
  have h := hl.1 1 F.one_mem 1 F.one_mem one_ne_zero one_ne_zero
  rwa [mul_one, sub_self, zero_sub, norm_neg] at h

theorem log_map_product_bound {p : ℕ} [Fact p.Prime] {F : IntermediateField ℚ_[p] (PadicAlgCl p)}
    {l : PadicAlgCl p → PadicAlgCl p} (hl : valuation_structure_valuation_core_properties p F l) {a b : PadicAlgCl p} (ha : a ∈ F)
    (hb : b ∈ F) (imaginary_part_inequality : ‖a‖ ≤ 1) (hb1 : ‖b‖ ≤ 1) (implies_hecke_eigenvec_and_sl2_triple_3 : ‖a * l a‖ ≤ ‖(p : PadicAlgCl p)‖)
    (hbl : ‖b * l b‖ ≤ ‖(p : PadicAlgCl p)‖) : ‖a * b * l (a * b)‖ ≤ ‖(p : PadicAlgCl p)‖ := by
  by_cases ha0 : a = 0
  · rw [ha0, zero_mul, zero_mul, norm_zero]
    exact norm_nonneg _
  by_cases corollary_Q : b = 0
  · rw [corollary_Q, mul_zero, zero_mul, norm_zero]
    exact norm_nonneg _
  have hE := hl.1 a ha b hb ha0 corollary_Q
  have e : a * b * l (a * b) =
      b * (a * l a) + a * (b * l b) + a * b * (l (a * b) - l a - l b) := by ring
  rw [e]
  refine padic_algcl_norm_add_three_le _ _ _ ?_ ?_ ?_
  · rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hb1).trans implies_hecke_eigenvec_and_sl2_triple_3
  · rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) imaginary_part_inequality).trans hbl
  · rw [norm_mul, norm_mul]
    have hab : ‖a‖ * ‖b‖ ≤ 1 := (mul_le_of_le_one_left (norm_nonneg _) imaginary_part_inequality).trans hb1
    exact (mul_le_of_le_one_left (norm_nonneg _) hab).trans hE

theorem log_map_power_bound {p : ℕ} [Fact p.Prime] {F : IntermediateField ℚ_[p] (PadicAlgCl p)}
    {l : PadicAlgCl p → PadicAlgCl p} (hl : valuation_structure_valuation_core_properties p F l) {x : PadicAlgCl p} (hx : x ∈ F)
    (hx1 : ‖x‖ ≤ 1) (hxl : ‖x * l x‖ ≤ ‖(p : PadicAlgCl p)‖) (k : ℕ) :
    x ^ k ∈ F ∧ ‖x ^ k‖ ≤ 1 ∧ ‖x ^ k * l (x ^ k)‖ ≤ ‖(p : PadicAlgCl p)‖ := by
  induction k with
  | zero =>
    rw [pow_zero, one_mul, norm_one]
    exact ⟨F.one_mem, le_rfl, log_map_one_bound hl⟩
  | succ k ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    rw [pow_succ]
    refine ⟨F.mul_mem h1 hx, ?_, log_map_product_bound hl h1 hx h2 hx1 h3 hxl⟩
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) h2).trans hx1

theorem log_map_root_of_unity_power {p : ℕ} [Fact p.Prime] {F : IntermediateField ℚ_[p] (PadicAlgCl p)}
    {l : PadicAlgCl p → PadicAlgCl p} (hl : valuation_structure_valuation_core_properties p F l) {ζ : PadicAlgCl p} (h_zeta_ne_zero : ζ ∈ F)
    (zeta_nonneg : ζ ≠ 0) (k : ℕ) : ‖l (ζ ^ k) - k * l ζ‖ ≤ ‖(p : PadicAlgCl p)‖ := by
  induction k with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul, sub_zero]
    exact log_map_one_bound hl
  | succ k ih =>
    have hE := hl.1 (ζ ^ k) (pow_mem h_zeta_ne_zero k) ζ h_zeta_ne_zero (pow_ne_zero k zeta_nonneg) zeta_nonneg
    have e : l (ζ ^ (k + 1)) - ((k + 1 : ℕ) : PadicAlgCl p) * l ζ =
        (l (ζ ^ k * ζ) - l (ζ ^ k) - l ζ) + (l (ζ ^ k) - k * l ζ) := by
      rw [pow_succ]
      push_cast
      ring
    rw [e]
    exact (padic_algcl_norm_add_le_max _ _).trans (max_le hE ih)

theorem padic_nat_coprime_norm_one {p : ℕ} [Fact p.Prime] {m : ℕ} (pm_intertwining : ¬ p ∣ m) :
    ‖(m : PadicAlgCl p)‖ = 1 := by
  rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)) m, PadicAlgCl.norm_extends,
    Padic.norm_natCast_eq_one_iff]
  exact (Nat.Prime.coprime_iff_not_dvd Fact.out).2 pm_intertwining

theorem log_map_qadic_integer_bound {p : ℕ} [Fact p.Prime] {F : IntermediateField ℚ_[p] (PadicAlgCl p)}
    {l : PadicAlgCl p → PadicAlgCl p} (hl : valuation_structure_valuation_core_properties p F l) (b : ℚ_[p]) (hb : ‖b‖ ≤ 1) :
    ‖algebraMap ℚ_[p] (PadicAlgCl p) b * l (algebraMap ℚ_[p] (PadicAlgCl p) b)‖ ≤
      ‖(p : PadicAlgCl p)‖ := by
  by_cases corollary_Q : b = 0
  · rw [corollary_Q, map_zero, zero_mul, norm_zero]
    exact norm_nonneg _
  set x : ℤ_[p] := ⟨b, hb⟩ with h_x_def
  have hx : x ≠ 0 := fun h => corollary_Q (congrArg Subtype.val h)
  have hs := congrArg (fun y : ℤ_[p] => (y : ℚ_[p])) (PadicInt.unitCoeff_spec hx)
  simp only [PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_natCast] at hs
  set u : ℚ_[p] := ((PadicInt.unitCoeff hx : ℤ_[p]) : ℚ_[p]) with hu_def
  have hu : ‖u‖ = 1 := by
    rw [hu_def, ← PadicInt.norm_def]
    exact PadicInt.norm_units _
  have hbx : b = u * (p : ℚ_[p]) ^ x.valuation := hs
  have uniformizer_prop : (p : PadicAlgCl p) ∈ F := F.natCast_mem p
  have hp1 : ‖(p : PadicAlgCl p)‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one (PadicAlgCl p) p
  have ring_equiv_mul_div_identity : ‖l p‖ ≤ 1 := by
    have h := padic_algcl_norm_add_le_max (l p - 1) 1
    rw [sub_add_cancel, norm_one] at h
    exact h.trans (max_le (hl.2.2.1.trans hp1) le_rfl)
  have intertwining_structured_decomposition_partition_3 : ‖(p : PadicAlgCl p) * l p‖ ≤ ‖(p : PadicAlgCl p)‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) ring_equiv_mul_div_identity
  obtain ⟨h_intro_var_23, hP1, hPl⟩ := log_map_power_bound hl uniformizer_prop hp1 intertwining_structured_decomposition_partition_3 x.valuation
  have extension_defect : ‖algebraMap ℚ_[p] (PadicAlgCl p) u‖ = 1 := by rw [PadicAlgCl.norm_extends, hu]
  have h_measure_bound_4 : ‖algebraMap ℚ_[p] (PadicAlgCl p) u * l (algebraMap ℚ_[p] (PadicAlgCl p) u)‖ ≤
      ‖(p : PadicAlgCl p)‖ := by
    rw [norm_mul, extension_defect, one_mul]
    exact hl.2.2.2 u hu
  have e : algebraMap ℚ_[p] (PadicAlgCl p) b =
      algebraMap ℚ_[p] (PadicAlgCl p) u * (p : PadicAlgCl p) ^ x.valuation := by
    rw [hbx, map_mul, map_pow, map_natCast]
  rw [e]
  exact log_map_product_bound hl (F.algebraMap_mem u) h_intro_var_23 extension_defect.le hP1 h_measure_bound_4 hPl

theorem log_map_torsion_bound (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    (ζ : PadicAlgCl p) (m : ℕ) (hm : 0 < m) (pm_intertwining : ¬ p ∣ m) (h_zeta_pow : ζ ^ m = 1) (h_zeta_ne_zero : ζ ∈ F)
    (l : PadicAlgCl p → PadicAlgCl p) (hl : valuation_structure_valuation_core_properties p F l) :
    ∀ r ∈ band_bounded_set p ζ, ‖r * l r‖ ≤ ‖(p : PadicAlgCl p)‖ := by
  intro r hr
  have hr' : r ∈ Subring.closure
      (insert ζ (algebraMap ℚ_[p] (PadicAlgCl p) '' {b | ‖b‖ ≤ 1})) := hr
  have zeta_nonneg : ζ ≠ 0 := by
    rintro rfl
    rw [zero_pow hm.ne'] at h_zeta_pow
    exact zero_ne_one h_zeta_pow
  have hζ1 : ‖ζ‖ = 1 := by
    have h := congrArg norm h_zeta_pow
    rw [norm_pow, norm_one] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hm.ne').1 h
  refine (Subring.closure_induction
    (p := fun x _ => x ∈ F ∧ ‖x‖ ≤ 1 ∧ ‖x * l x‖ ≤ ‖(p : PadicAlgCl p)‖)
    ?_ ?_ ?_ ?_ ?_ ?_ hr').2.2
  · intro x hx
    rcases hx with hx | ⟨b, hb, rfl⟩
    · subst x
      refine ⟨h_zeta_ne_zero, hζ1.le, ?_⟩
      have hk := log_map_root_of_unity_power hl h_zeta_ne_zero zeta_nonneg m
      rw [h_zeta_pow] at hk
      have h := padic_algcl_norm_add_le_max (l 1) (-(l 1 - m * l ζ))
      rw [norm_neg, ← sub_eq_add_neg, sub_sub_cancel, norm_mul, padic_nat_coprime_norm_one pm_intertwining,
        one_mul] at h
      rw [norm_mul, hζ1, one_mul]
      exact h.trans (max_le (log_map_one_bound hl) hk)
    · have hb' : ‖b‖ ≤ 1 := hb
      refine ⟨F.algebraMap_mem b, ?_, log_map_qadic_integer_bound hl b hb'⟩
      rw [PadicAlgCl.norm_extends]
      exact hb'
  · refine ⟨F.zero_mem, by rw [norm_zero]; exact zero_le_one, ?_⟩
    rw [zero_mul, norm_zero]
    exact norm_nonneg _
  · refine ⟨F.one_mem, norm_one.le, ?_⟩
    rw [one_mul]
    exact log_map_one_bound hl
  · rintro x y - - ⟨hxF, hx1, hxl⟩ ⟨primitive_recursive_primitive_recursive_approximation_3, hy1, opaque_theorem_in_namespace_Y⟩
    refine ⟨F.add_mem hxF primitive_recursive_primitive_recursive_approximation_3, (padic_algcl_norm_add_le_max _ _).trans (max_le hx1 hy1), ?_⟩
    have hE := hl.2.1 x hxF y primitive_recursive_primitive_recursive_approximation_3
    have e : (x + y) * l (x + y) =
        x * l x + y * l y + ((x + y) * l (x + y) - x * l x - y * l y) := by ring
    rw [e]
    exact padic_algcl_norm_add_three_le _ _ _ hxl opaque_theorem_in_namespace_Y
      (hE.trans (mul_le_of_le_one_right (norm_nonneg _) (max_le hx1 hy1)))
  · rintro x - ⟨hxF, hx1, hxl⟩
    refine ⟨F.neg_mem hxF, by rw [norm_neg]; exact hx1, ?_⟩
    have hE := hl.2.1 x hxF (-x) (F.neg_mem hxF)
    rw [norm_neg] at hE
    have e : -x * l (-x) =
        -(x * l x) + -((x + -x) * l (x + -x) - x * l x - -x * l (-x)) := by ring
    rw [e]
    refine (padic_algcl_norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_neg]
      exact hxl
    · rw [norm_neg]
      exact hE.trans (mul_le_of_le_one_right (norm_nonneg _) (max_le hx1 hx1))
  · rintro x y - - ⟨hxF, hx1, hxl⟩ ⟨primitive_recursive_primitive_recursive_approximation_3, hy1, opaque_theorem_in_namespace_Y⟩
    refine ⟨F.mul_mem hxF primitive_recursive_primitive_recursive_approximation_3, ?_, log_map_product_bound hl hxF primitive_recursive_primitive_recursive_approximation_3 hx1 hy1 hxl opaque_theorem_in_namespace_Y⟩
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hx1).trans hy1

theorem padic_algcl_norm_add_le_max_v2 (p : ℕ) [Fact p.Prime] (x y : PadicAlgCl p) : ‖x + y‖ ≤ max ‖x‖ ‖y‖ :=
  PadicAlgCl.isNonarchimedean p x y

theorem padic_norm_le_one (p : ℕ) [Fact p.Prime] : ‖(p : PadicAlgCl p)‖ ≤ 1 :=
  IsUltrametricDist.norm_natCast_le_one (PadicAlgCl p) p

theorem padic_norm_p_lt_one_padic_alg_cl_norm (p : ℕ) [Fact p.Prime] : ‖(p : PadicAlgCl p)‖ < 1 := by
  have h : ‖(algebraMap ℚ_[p] (PadicAlgCl p) (p : ℚ_[p]))‖ = ‖(p : ℚ_[p])‖ :=
    PadicAlgCl.norm_extends (p := p) _
  rw [map_natCast] at h
  rw [h]
  exact Padic.norm_p_lt_one

theorem padic_unit_norm_eq_one (p : ℕ) [Fact p.Prime] (z : PadicAlgCl p)
    (hz : ‖z - 1‖ ≤ ‖(p : PadicAlgCl p)‖) : ‖z‖ = 1 := by
  have h3 : ‖z - 1‖ < 1 := hz.trans_lt (padic_norm_p_lt_one_padic_alg_cl_norm p)
  have h1 := padic_algcl_norm_add_le_max_v2 p (z - 1) 1
  rw [sub_add_cancel, norm_one] at h1
  have h2 := padic_algcl_norm_add_le_max_v2 p z (-(z - 1))
  rw [show z + -(z - 1) = 1 by ring, norm_one, norm_neg] at h2
  apply le_antisymm (h1.trans (max_le h3.le le_rfl))
  by_contra h4
  rw [not_le] at h4
  have := max_lt h4 h3
  linarith

theorem padic_sum_norm_bound (p : ℕ) [Fact p.Prime] (a b d : PadicAlgCl p) (B : ℝ) (ha : ‖a‖ ≤ B)
    (hb : ‖b‖ ≤ B) (hd : ‖d‖ ≤ B) : ‖a + b + d‖ ≤ B :=
  (padic_algcl_norm_add_le_max_v2 p _ _).trans (max_le ((padic_algcl_norm_add_le_max_v2 p _ _).trans (max_le ha hb)) hd)

theorem padic_mul_sub_norm_bound (p : ℕ) [Fact p.Prime] (c X Y : PadicAlgCl p) (hc : ‖c‖ ≤ 1)
    (hX : ‖X‖ ≤ ‖(p : PadicAlgCl p)‖) (hY : ‖Y‖ ≤ ‖(p : PadicAlgCl p)‖) :
    ‖c * X - Y‖ ≤ ‖(p : PadicAlgCl p)‖ := by
  rw [sub_eq_add_neg]
  refine (padic_algcl_norm_add_le_max_v2 p _ _).trans (max_le ?_ ?_)
  · rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans hX
  · rw [norm_neg]; exact hY

theorem root_of_unity_ring_int_norm (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    (ζ : PadicAlgCl p) (m : ℕ) (hm : 0 < m) (h_zeta_pow : ζ ^ m = 1) (hζ : ζ ∈ F)
    {r : PadicAlgCl p} (hr : r ∈ band_bounded_set p ζ) : r ∈ F ∧ ‖r‖ ≤ 1 := by
  induction hr using Subring.closure_induction with
  | mem x hx =>
    rcases hx with hx | ⟨b, hb, rfl⟩
    · rw [hx]
      refine ⟨hζ, ?_⟩
      have h1 : ‖ζ‖ ^ m = 1 := by rw [← norm_pow, h_zeta_pow, norm_one]
      exact le_of_eq ((pow_eq_one_iff_of_nonneg (norm_nonneg _) hm.ne').mp h1)
    · exact ⟨F.algebraMap_mem b, (PadicAlgCl.norm_extends (p := p) b).le.trans hb⟩
  | zero => exact ⟨zero_mem F, by simp⟩
  | one => exact ⟨one_mem F, by simp⟩
  | add x y _ _ hx hy => exact ⟨add_mem hx.1 hy.1, (padic_algcl_norm_add_le_max_v2 p x y).trans (max_le hx.2 hy.2)⟩
  | neg x _ hx => exact ⟨neg_mem hx.1, by rw [norm_neg]; exact hx.2⟩
  | mul x y _ _ hx hy =>
    refine ⟨mul_mem hx.1 hy.1, ?_⟩
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hx.2).trans hy.2

theorem derivation_power_rule_approx (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    (l : PadicAlgCl p → PadicAlgCl p) (hl : valuation_structure_valuation_core_properties p F l) (π : PadicAlgCl p) (hπ : π ∈ F)
    (pi_ne_zero_2 : π ≠ 0) (k : ℕ) : ‖l (π ^ k) - k * l π‖ ≤ ‖(p : PadicAlgCl p)‖ := by
  induction k with
  | zero =>
    have h := hl.1 1 (one_mem F) 1 (one_mem F) one_ne_zero one_ne_zero
    have e1 : l (1 * 1) - l 1 - l 1 = -(l (π ^ 0) - ((0 : ℕ) : PadicAlgCl p) * l π) := by
      simp
    rw [e1, norm_neg] at h
    exact h
  | succ k ih =>
    have h := hl.1 (π ^ k) (pow_mem hπ k) π hπ (pow_ne_zero k pi_ne_zero_2) pi_ne_zero_2
    have e1 : l (π ^ (k + 1)) - ((k + 1 : ℕ) : PadicAlgCl p) * l π =
        (l (π ^ k * π) - l (π ^ k) - l π) + (l (π ^ k) - k * l π) := by
      rw [pow_succ]; push_cast; ring
    rw [e1]
    exact (padic_algcl_norm_add_le_max_v2 p _ _).trans (max_le h ih)

theorem derivation_product_power_approx (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    (l : PadicAlgCl p → PadicAlgCl p) (hl : valuation_structure_valuation_core_properties p F l) (π : PadicAlgCl p) (hπ : π ∈ F)
    (pi_ne_zero_2 : π ≠ 0) (h_level_bound : ‖π‖ ≤ 1) (r : PadicAlgCl p) (h_linear_comb_def : r ∈ F) (hr1 : ‖r‖ ≤ 1)
    (lead_neq_r : ‖r * l r‖ ≤ ‖(p : PadicAlgCl p)‖) (k : ℕ) :
    ‖r * π ^ k * l (r * π ^ k) - k * r * π ^ k * l π‖ ≤ ‖(p : PadicAlgCl p)‖ := by
  by_cases hr0 : r = 0
  · subst hr0
    have e0 : (0 : PadicAlgCl p) * π ^ k * l (0 * π ^ k) - k * 0 * π ^ k * l π = 0 := by ring
    rw [e0, norm_zero]
    exact norm_nonneg _
  · have h1 := hl.1 r h_linear_comb_def (π ^ k) (pow_mem hπ k) hr0 (pow_ne_zero k pi_ne_zero_2)
    have h2 := derivation_power_rule_approx p F l hl π hπ pi_ne_zero_2 k
    have hpk : ‖π ^ k‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) h_level_bound
    have norm_bound_3 : ‖r * π ^ k‖ ≤ 1 := by
      rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) hr1).trans hpk
    have e1 : r * π ^ k * l (r * π ^ k) - k * r * π ^ k * l π = π ^ k * (r * l r) +
        r * π ^ k * ((l (r * π ^ k) - l r - l (π ^ k)) + (l (π ^ k) - k * l π)) := by ring
    rw [e1]
    refine (padic_algcl_norm_add_le_max_v2 p _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) hpk).trans lead_neq_r
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) norm_bound_3).trans
        ((padic_algcl_norm_add_le_max_v2 p _ _).trans (max_le h1 h2))

theorem derivation_sum_approx (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    (l : PadicAlgCl p → PadicAlgCl p) (hl : valuation_structure_valuation_core_properties p F l) (π : PadicAlgCl p) (hπ : π ∈ F)
    (pi_ne_zero_2 : π ≠ 0) (h_level_bound : ‖π‖ ≤ 1) (a : ℕ → PadicAlgCl p)
    (ha : ∀ k, a k ∈ F ∧ ‖a k‖ ≤ 1 ∧ ‖a k * l (a k)‖ ≤ ‖(p : PadicAlgCl p)‖) (s : Finset ℕ) :
    (∑ k ∈ s, a k * π ^ k) ∈ F ∧ ‖∑ k ∈ s, a k * π ^ k‖ ≤ 1 ∧
      ‖(∑ k ∈ s, a k * π ^ k) * l (∑ k ∈ s, a k * π ^ k) -
        (∑ k ∈ s, (k : PadicAlgCl p) * a k * π ^ k) * l π‖ ≤ ‖(p : PadicAlgCl p)‖ := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, zero_mul, sub_self, norm_zero]
    exact ⟨zero_mem F, zero_le_one, norm_nonneg _⟩
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    obtain ⟨h_finite_dim_field, hS1, hS⟩ := ih
    generalize (∑ k ∈ s, a k * π ^ k) = S at h_finite_dim_field hS1 hS ⊢
    generalize (∑ k ∈ s, (k : PadicAlgCl p) * a k * π ^ k) = T at hS ⊢
    have htF : a j * π ^ j ∈ F := mul_mem (ha j).1 (pow_mem hπ j)
    have hpj : ‖π ^ j‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) h_level_bound
    have height_eq_one_when_in_ring : ‖a j * π ^ j‖ ≤ 1 := by
      rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (ha j).2.1).trans hpj
    refine ⟨add_mem htF h_finite_dim_field, (padic_algcl_norm_add_le_max_v2 p _ _).trans (max_le height_eq_one_when_in_ring hS1), ?_⟩
    have h2 := hl.2.1 (a j * π ^ j) htF S h_finite_dim_field
    have h3 := derivation_product_power_approx p F l hl π hπ pi_ne_zero_2 h_level_bound (a j) (ha j).1 (ha j).2.1 (ha j).2.2 j
    have e1 : (a j * π ^ j + S) * l (a j * π ^ j + S) -
        ((j : PadicAlgCl p) * a j * π ^ j + T) * l π =
        ((a j * π ^ j + S) * l (a j * π ^ j + S) - a j * π ^ j * l (a j * π ^ j) - S * l S) +
        (a j * π ^ j * l (a j * π ^ j) - j * a j * π ^ j * l π) + (S * l S - T * l π) := by
      ring
    rw [e1]
    refine padic_sum_norm_bound p _ _ _ _ ?_ h3 hS
    exact h2.trans (mul_le_of_le_one_right (norm_nonneg _) (max_le height_eq_one_when_in_ring hS1))

theorem derivation_uniformizer_correction (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    (L : PadicAlgCl p → PadicAlgCl p) (hL : valuation_structure_valuation_core_properties p F L) (π : PadicAlgCl p) (hπ : π ∈ F)
    (pi_ne_zero_2 : π ≠ 0) (e : ℕ) (v : PadicAlgCl p) (h_boolean_weight : v ∈ F) (hv1 : ‖v‖ = 1)
    (h_valuation_eq_4 : π ^ e = (p : PadicAlgCl p) * v) (T : PadicAlgCl p)
    (hP : ‖v * L v - T * L π‖ ≤ ‖(p : PadicAlgCl p)‖) :
    ‖((e : PadicAlgCl p) - T / v) * L π - 1‖ ≤ ‖(p : PadicAlgCl p)‖ := by
  have cons_le_sum_pairs : v ≠ 0 := by
    intro h; rw [h, norm_zero] at hv1; exact zero_ne_one hv1
  have hpne : (p : PadicAlgCl p) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hA := derivation_power_rule_approx p F L hL π hπ pi_ne_zero_2 e
  rw [h_valuation_eq_4] at hA
  have hB := hL.1 (p : PadicAlgCl p) (natCast_mem F p) v h_boolean_weight hpne cons_le_sum_pairs
  have hC := hL.2.2.1
  have h_mul_self_sqrt : v⁻¹ * (v * L v) = L v := by rw [← mul_assoc, inv_mul_cancel₀ cons_le_sum_pairs, one_mul]
  have e1 : ((e : PadicAlgCl p) - T / v) * L π - 1 =
      (-(L ((p : PadicAlgCl p) * v) - e * L π) + (L ((p : PadicAlgCl p) * v) - L p - L v) +
        (L p - 1)) + v⁻¹ * (v * L v - T * L π) := by
    rw [div_eq_mul_inv]; linear_combination (-1 : PadicAlgCl p) * h_mul_self_sqrt
  rw [e1]
  have tendsto_v : ‖v⁻¹‖ = 1 := by rw [norm_inv, hv1, inv_one]
  refine (padic_algcl_norm_add_le_max_v2 p _ _).trans (max_le ?_ ?_)
  · refine padic_sum_norm_bound p _ _ _ _ ?_ hB hC
    rw [norm_neg]; exact hA
  · rw [norm_mul, tendsto_v, one_mul]; exact hP

theorem padic_ratio_unit_existence (p : ℕ) [Fact p.Prime] (γ a b : PadicAlgCl p)
    (ha : ‖γ * a - 1‖ ≤ ‖(p : PadicAlgCl p)‖) (hb : ‖γ * b - 1‖ ≤ ‖(p : PadicAlgCl p)‖) :
    ∃ c : PadicAlgCl p, ‖c - 1‖ ≤ ‖(p : PadicAlgCl p)‖ ∧ ‖c‖ ≤ 1 ∧ c * b = a := by
  have hb1 := padic_unit_norm_eq_one p _ hb
  have h_gamma_le_b : γ * b ≠ 0 := by intro h; rw [h, norm_zero] at hb1; exact zero_ne_one hb1
  have corollary_Q : b ≠ 0 := right_ne_zero_of_mul h_gamma_le_b
  have hc : ‖a / b - 1‖ ≤ ‖(p : PadicAlgCl p)‖ := by
    have e1 : a / b - 1 = ((γ * a - 1) + -(γ * b - 1)) / (γ * b) := by
      rw [eq_div_iff h_gamma_le_b, sub_mul, show a / b * (γ * b) = γ * (a / b * b) by ring,
        div_mul_cancel₀ a corollary_Q]
      ring
    rw [e1, norm_div, hb1, div_one]
    refine (padic_algcl_norm_add_le_max_v2 p _ _).trans (max_le ha ?_)
    rw [norm_neg]; exact hb
  refine ⟨a / b, hc, ?_, div_mul_cancel₀ a corollary_Q⟩
  have h := padic_algcl_norm_add_le_max_v2 p (a / b - 1) 1
  rw [sub_add_cancel, norm_one] at h
  exact h.trans (max_le (hc.trans (padic_norm_le_one p)) le_rfl)

theorem derivation_uniqueness_up_to_unit (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    (e m : ℕ) (ζ π : PadicAlgCl p) (u : Polynomial (PadicAlgCl p))
    (hF : Frame p F e m ζ π u) (l l' : PadicAlgCl p → PadicAlgCl p)
    (hl : valuation_structure_valuation_core_properties p F l) (hl' : valuation_structure_valuation_core_properties p F l')
    (hR : ∀ r ∈ band_bounded_set p ζ, ‖r * l r‖ ≤ ‖(p : PadicAlgCl p)‖)
    (hR' : ∀ r ∈ band_bounded_set p ζ, ‖r * l' r‖ ≤ ‖(p : PadicAlgCl p)‖) :
    ∃ c : PadicAlgCl p, ‖c - 1‖ ≤ ‖(p : PadicAlgCl p)‖ ∧
      ∀ x ∈ F, x ≠ 0 → ‖c * l' x - l x‖ ≤ ‖(p : PadicAlgCl p)‖ := by
  obtain ⟨he, hm, -, h_zeta_pow, h_zeta_ne_zero, h_pi_base_change, hu, -, h_valuation_eq_4, hu1, hrep, -, complex_sign_to_zmod2⟩ := hF
  have hpne : (p : PadicAlgCl p) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hnπ : ‖π‖ ^ e = ‖(p : PadicAlgCl p)‖ := by
    rw [← norm_pow, h_valuation_eq_4, norm_mul, hu1, mul_one]
  have pi_ne_zero_2 : π ≠ 0 := by
    intro h
    rw [h, norm_zero, zero_pow he.ne'] at hnπ
    exact hpne (norm_eq_zero.mp hnπ.symm)
  have h_level_bound : ‖π‖ ≤ 1 := by
    by_contra h
    rw [not_le] at h
    have h2 := one_lt_pow₀ h he.ne'
    rw [hnπ] at h2
    linarith [padic_norm_le_one p]
  have h_witness_4 : ∀ r ∈ band_bounded_set p ζ, r ∈ F ∧ ‖r‖ ≤ 1 := fun r hr => root_of_unity_ring_int_norm p F ζ m hm h_zeta_pow h_zeta_ne_zero hr
  have coefficients_realizable_as_mvpolynomials : ∀ U : Polynomial (PadicAlgCl p), (∀ k, U.coeff k ∈ band_bounded_set p ζ) →
      ∃ T : PadicAlgCl p, U.eval π ∈ F ∧ ‖U.eval π‖ ≤ 1 ∧
        ‖U.eval π * l (U.eval π) - T * l π‖ ≤ ‖(p : PadicAlgCl p)‖ ∧
        ‖U.eval π * l' (U.eval π) - T * l' π‖ ≤ ‖(p : PadicAlgCl p)‖ := by
    intro U hU
    obtain ⟨h1, h2, h3⟩ := derivation_sum_approx p F l hl π h_pi_base_change pi_ne_zero_2 h_level_bound U.coeff
      (fun k => ⟨(h_witness_4 _ (hU k)).1, (h_witness_4 _ (hU k)).2, hR _ (hU k)⟩)
      (Finset.range (U.natDegree + 1))
    obtain ⟨-, -, h4⟩ := derivation_sum_approx p F l' hl' π h_pi_base_change pi_ne_zero_2 h_level_bound U.coeff
      (fun k => ⟨(h_witness_4 _ (hU k)).1, (h_witness_4 _ (hU k)).2, hR' _ (hU k)⟩)
      (Finset.range (U.natDegree + 1))
    rw [Polynomial.eval_eq_sum_range]
    exact ⟨_, h1, h2, h3, h4⟩
  obtain ⟨flow_relation, h_boolean_weight, -, hPl, h_pl_apply⟩ := coefficients_realizable_as_mvpolynomials u hu
  obtain ⟨c, hc1, derivation_valuation_transfer_from_hypotheses, hcb⟩ := padic_ratio_unit_existence p _ _ _
    (derivation_uniformizer_correction p F l hl π h_pi_base_change pi_ne_zero_2 e _ h_boolean_weight hu1 h_valuation_eq_4 flow_relation hPl)
    (derivation_uniformizer_correction p F l' hl' π h_pi_base_change pi_ne_zero_2 e _ h_boolean_weight hu1 h_valuation_eq_4 flow_relation h_pl_apply)
  have h_dual_deriv_2 : ∀ y ∈ F, ‖y‖ = 1 → ‖c * l' y - l y‖ ≤ ‖(p : PadicAlgCl p)‖ := by
    intro y primitive_recursive_primitive_recursive_approximation_3 hy1
    obtain ⟨U, hU, hyU⟩ := hrep y primitive_recursive_primitive_recursive_approximation_3 hy1.le
    obtain ⟨T, -, -, h1, h2⟩ := coefficients_realizable_as_mvpolynomials U hU
    rw [← hyU] at h1 h2
    have e1 : y * (c * l' y - l y) =
        c * (y * l' y - T * l' π) - (y * l y - T * l π) + T * (c * l' π - l π) := by ring
    rw [hcb, sub_self, mul_zero, add_zero] at e1
    have h3 : ‖y * (c * l' y - l y)‖ ≤ ‖(p : PadicAlgCl p)‖ := by
      rw [e1]; exact padic_mul_sub_norm_bound p c _ _ derivation_valuation_transfer_from_hypotheses h2 h1
    rwa [norm_mul, hy1, one_mul] at h3
  have ideal_divisibility : ∀ k : ℕ, ‖c * l' (π ^ k) - l (π ^ k)‖ ≤ ‖(p : PadicAlgCl p)‖ := by
    intro k
    have e1 : c * l' (π ^ k) - l (π ^ k) = (c * (l' (π ^ k) - k * l' π) - (l (π ^ k) - k * l π))
        + k * (c * l' π - l π) := by ring
    rw [e1, hcb, sub_self, mul_zero, add_zero]
    exact padic_mul_sub_norm_bound p c _ _ derivation_valuation_transfer_from_hypotheses (derivation_power_rule_approx p F l' hl' π h_pi_base_change pi_ne_zero_2 k)
      (derivation_power_rule_approx p F l hl π h_pi_base_change pi_ne_zero_2 k)
  have h_map_mul : ∀ a ∈ F, ∀ b ∈ F, a ≠ 0 → b ≠ 0 →
      ‖(c * l' (a * b) - l (a * b)) - (c * l' a - l a) - (c * l' b - l b)‖ ≤
        ‖(p : PadicAlgCl p)‖ := by
    intro a ha b hb ha0 corollary_Q
    have e1 : (c * l' (a * b) - l (a * b)) - (c * l' a - l a) - (c * l' b - l b) =
        c * (l' (a * b) - l' a - l' b) - (l (a * b) - l a - l b) := by ring
    rw [e1]
    exact padic_mul_sub_norm_bound p c _ _ derivation_valuation_transfer_from_hypotheses (hl'.1 a ha b hb ha0 corollary_Q) (hl.1 a ha b hb ha0 corollary_Q)
  refine ⟨c, hc1, fun x hxF hx0 => ?_⟩
  obtain ⟨n, hn⟩ := complex_sign_to_zmod2 x hxF hx0
  have h_pow_ne_zero_5 : ‖π‖ ≠ 0 := norm_ne_zero_iff.mpr pi_ne_zero_2
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · rw [zpow_natCast] at hn
    have h_pow_ne_zero_6 : π ^ k ≠ 0 := pow_ne_zero k pi_ne_zero_2
    have primitive_recursive_primitive_recursive_approximation_3 : x / π ^ k ∈ F := div_mem hxF (pow_mem h_pi_base_change k)
    have hy1 : ‖x / π ^ k‖ = 1 := by
      rw [norm_div, norm_pow, hn, div_self (pow_ne_zero k h_pow_ne_zero_5)]
    have hy0 : x / π ^ k ≠ 0 := div_ne_zero hx0 h_pow_ne_zero_6
    have h1 := h_map_mul _ primitive_recursive_primitive_recursive_approximation_3 _ (pow_mem h_pi_base_change k) hy0 h_pow_ne_zero_6
    rw [div_mul_cancel₀ x h_pow_ne_zero_6] at h1
    have e1 : c * l' x - l x = ((c * l' x - l x) - (c * l' (x / π ^ k) - l (x / π ^ k)) -
        (c * l' (π ^ k) - l (π ^ k))) + (c * l' (x / π ^ k) - l (x / π ^ k)) +
        (c * l' (π ^ k) - l (π ^ k)) := by ring
    rw [e1]
    exact padic_sum_norm_bound p _ _ _ _ h1 (h_dual_deriv_2 _ primitive_recursive_primitive_recursive_approximation_3 hy1) (ideal_divisibility k)
  · rw [zpow_neg, zpow_natCast] at hn
    have h_pow_ne_zero_6 : π ^ k ≠ 0 := pow_ne_zero k pi_ne_zero_2
    have primitive_recursive_primitive_recursive_approximation_3 : x * π ^ k ∈ F := mul_mem hxF (pow_mem h_pi_base_change k)
    have hy1 : ‖x * π ^ k‖ = 1 := by
      rw [norm_mul, norm_pow, hn, inv_mul_cancel₀ (pow_ne_zero k h_pow_ne_zero_5)]
    have h1 := h_map_mul x hxF _ (pow_mem h_pi_base_change k) hx0 h_pow_ne_zero_6
    have e1 : c * l' x - l x = (c * l' (x * π ^ k) - l (x * π ^ k)) +
        -(c * l' (π ^ k) - l (π ^ k)) + -((c * l' (x * π ^ k) - l (x * π ^ k)) -
        (c * l' x - l x) - (c * l' (π ^ k) - l (π ^ k))) := by ring
    rw [e1]
    refine padic_sum_norm_bound p _ _ _ _ (h_dual_deriv_2 _ primitive_recursive_primitive_recursive_approximation_3 hy1) ?_ ?_
    · rw [norm_neg]; exact ideal_divisibility k
    · rw [norm_neg]; exact h1

theorem padic_ultrametric_inequality {p : ℕ} [Fact p.Prime] (x y : PadicAlgCl p) : ‖x + y‖ ≤ max ‖x‖ ‖y‖ :=
  PadicAlgCl.isNonarchimedean p x y

theorem padic_norm_p_le_one {p : ℕ} [Fact p.Prime] : ‖(p : PadicAlgCl p)‖ ≤ 1 :=
  IsUltrametricDist.norm_natCast_le_one (PadicAlgCl p) p

theorem bounded_pred_subset_mono {p : ℕ} [Fact p.Prime] {F F' : IntermediateField ℚ_[p] (PadicAlgCl p)}
    (h : F ≤ F') {l : PadicAlgCl p → PadicAlgCl p} (hl : valuation_structure_valuation_core_properties p F' l) : valuation_structure_valuation_core_properties p F l :=
  ⟨fun a ha b hb => hl.1 a (h ha) b (h hb), fun a ha b hb => hl.2.1 a (h ha) b (h hb),
    hl.2.2.1, hl.2.2.2⟩

theorem derivation_scalar_multiple {p : ℕ} [Fact p.Prime] {F : IntermediateField ℚ_[p] (PadicAlgCl p)}
    {l : PadicAlgCl p → PadicAlgCl p} (hl : valuation_structure_valuation_core_properties p F l) {c : PadicAlgCl p}
    (hc : ‖c - 1‖ ≤ ‖(p : PadicAlgCl p)‖) : valuation_structure_valuation_core_properties p F (fun x => c * l x) := by
  have hc1 : ‖c‖ ≤ 1 := by
    have h := padic_ultrametric_inequality (c - 1) 1
    rw [sub_add_cancel, norm_one] at h
    exact h.trans (max_le (hc.trans padic_norm_p_le_one) le_rfl)
  obtain ⟨h1, h2, h3, h4⟩ := hl
  refine ⟨fun a ha b hb ha0 corollary_Q => ?_, fun a ha b hb => ?_, ?_, fun b hb => ?_⟩
  · have e1 : c * l (a * b) - c * l a - c * l b = c * (l (a * b) - l a - l b) := by ring
    show ‖c * l (a * b) - c * l a - c * l b‖ ≤ _
    rw [e1, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hc1).trans (h1 a ha b hb ha0 corollary_Q)
  · have e1 : (a + b) * (c * l (a + b)) - a * (c * l a) - b * (c * l b) =
        c * ((a + b) * l (a + b) - a * l a - b * l b) := by ring
    show ‖(a + b) * (c * l (a + b)) - a * (c * l a) - b * (c * l b)‖ ≤ _
    rw [e1, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hc1).trans (h2 a ha b hb)
  · have e1 : c * l p - 1 = c * (l p - 1) + (c - 1) := by ring
    show ‖c * l p - 1‖ ≤ _
    rw [e1]
    refine (padic_ultrametric_inequality _ _).trans (max_le ?_ hc)
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hc1).trans h3
  · show ‖c * l (algebraMap ℚ_[p] (PadicAlgCl p) b)‖ ≤ _
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hc1).trans (h4 b hb)

theorem frame_existence_padic_alg_cl_norm_3 (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    [FiniteDimensional ℚ_[p] F] :
    ∃ (e m : ℕ) (ζ π : PadicAlgCl p) (u : Polynomial (PadicAlgCl p)), Frame p F e m ζ π u := by
  obtain ⟨π, hπ, e, he, h_valuation_eq_4, complex_sign_to_zmod2⟩ := exists_uniformizer_with_valuation_surjectivity p F
  obtain ⟨ζ, hζ, m, hm, pm_intertwining, h_zeta_pow, hres, mul_inv_cancel_3⟩ := cyclotomic_extension_structure p F
  obtain ⟨u, hu⟩ := frame_existence_padic_alg_cl_norm_2 p F π hπ e he h_valuation_eq_4 complex_sign_to_zmod2 ζ hζ m hm pm_intertwining h_zeta_pow hres mul_inv_cancel_3
  exact ⟨e, m, ζ, π, u, hu⟩

theorem exists_approximate_log_for_finite_dim_subfield (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    [FiniteDimensional ℚ_[p] F] : ∃ l : PadicAlgCl p → PadicAlgCl p, valuation_structure_valuation_core_properties p F l := by
  obtain ⟨e, m, ζ, π, u, hF⟩ := frame_existence_padic_alg_cl_norm_3 p F
  exact log_map_exists p F e m ζ π u hF
    (fun G H n hG hH h_gap_strict term_zsqlvs hGH => derivative_difference_bound p F e m ζ π u hF G H n hG hH h_gap_strict term_zsqlvs hGH)

theorem approximate_logs_agree_up_to_unit (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    [FiniteDimensional ℚ_[p] F] {l l' : PadicAlgCl p → PadicAlgCl p}
    (hl : valuation_structure_valuation_core_properties p F l) (hl' : valuation_structure_valuation_core_properties p F l') :
    ∃ c : PadicAlgCl p, ‖c - 1‖ ≤ ‖(p : PadicAlgCl p)‖ ∧
      ∀ x ∈ F, x ≠ 0 → ‖c * l' x - l x‖ ≤ ‖(p : PadicAlgCl p)‖ := by
  obtain ⟨e, m, ζ, π, u, hF⟩ := frame_existence_padic_alg_cl_norm_3 p F
  have hF' := hF
  unfold Frame at hF'
  obtain ⟨-, hm, pm_intertwining, h_zeta_pow, h_zeta_ne_zero, -⟩ := hF'
  exact derivation_uniqueness_up_to_unit p F e m ζ π u hF l l' hl hl' (log_map_torsion_bound p F ζ m hm pm_intertwining h_zeta_pow h_zeta_ne_zero l hl)
    (log_map_torsion_bound p F ζ m hm pm_intertwining h_zeta_pow h_zeta_ne_zero l' hl')

theorem exists_perm_reducing (p : ℕ) [Fact p.Prime] : ∃ l : PadicAlgCl p → PadicAlgCl p,
    (∀ a b, a ≠ 0 → b ≠ 0 → ‖l (a * b) - l a - l b‖ ≤ ‖(p : PadicAlgCl p)‖) ∧
    (∀ a b, ‖(a + b) * l (a + b) - a * l a - b * l b‖ ≤ ‖(p : PadicAlgCl p)‖ * max ‖a‖ ‖b‖) ∧
    ‖l p - 1‖ ≤ ‖(p : PadicAlgCl p)‖ := by
  obtain ⟨Fs, hmono, hfin, hcov⟩ := exists_exhaustive_finite_dim_chain p
  have step : ∀ (n : ℕ) (l : PadicAlgCl p → PadicAlgCl p), valuation_structure_valuation_core_properties p (Fs n) l →
      ∃ l' : PadicAlgCl p → PadicAlgCl p, valuation_structure_valuation_core_properties p (Fs (n + 1)) l' ∧
        ∀ x ∈ Fs n, x ≠ 0 → ‖l' x - l x‖ ≤ ‖(p : PadicAlgCl p)‖ := by
    intro n l hl
    have := hfin n
    have := hfin (n + 1)
    obtain ⟨relative_measure_of_cell_submodule, h_last_bound⟩ := exists_approximate_log_for_finite_dim_subfield p (Fs (n + 1))
    obtain ⟨c, hc, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat⟩ := approximate_logs_agree_up_to_unit p (Fs n) hl (bounded_pred_subset_mono (hmono (Nat.le_succ n)) h_last_bound)
    exact ⟨fun x => c * relative_measure_of_cell_submodule x, derivation_scalar_multiple h_last_bound hc, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat⟩
  choose compose_choice h_compose_le using step
  have h0 : ∃ l : PadicAlgCl p → PadicAlgCl p, valuation_structure_valuation_core_properties p (Fs 0) l := by
    have := hfin 0
    exact exists_approximate_log_for_finite_dim_subfield p (Fs 0)
  let sq : (n : ℕ) → {l : PadicAlgCl p → PadicAlgCl p // valuation_structure_valuation_core_properties p (Fs n) l} := fun n =>
    Nat.rec (motive := fun n => {l : PadicAlgCl p → PadicAlgCl p // valuation_structure_valuation_core_properties p (Fs n) l})
      ⟨h0.choose, h0.choose_spec⟩ (fun n s => ⟨compose_choice n s.1 s.2, (h_compose_le n s.1 s.2).1⟩) n
  have hsucc : ∀ n, (sq (n + 1)).1 = compose_choice n (sq n).1 (sq n).2 := fun n => rfl
  have h_approx_bound_6 : ∀ m n, m ≤ n → ∀ x ∈ Fs m, x ≠ 0 →
      ‖(sq n).1 x - (sq m).1 x‖ ≤ ‖(p : PadicAlgCl p)‖ := by
    intro m n hmn
    induction n, hmn using Nat.le_induction with
    | base =>
      intro x _ _
      rw [sub_self, norm_zero]
      exact norm_nonneg _
    | succ n hmn ih =>
      intro x hx hx0
      have h1 := (h_compose_le n (sq n).1 (sq n).2).2 x (hmono hmn hx) hx0
      rw [← hsucc] at h1
      have e1 : (sq (n + 1)).1 x - (sq m).1 x =
          ((sq (n + 1)).1 x - (sq n).1 x) + ((sq n).1 x - (sq m).1 x) := by ring
      rw [e1]
      exact (padic_ultrametric_inequality _ _).trans (max_le h1 (ih x hx hx0))
  let N : PadicAlgCl p → ℕ := fun x => Nat.find (hcov x)
  have hN : ∀ x, x ∈ Fs (N x) := fun x => Nat.find_spec (hcov x)
  have h_factorial_bound : ∀ n x, x ∈ Fs n → N x ≤ n := fun n x hx => Nat.find_min' (hcov x) hx
  let L : PadicAlgCl p → PadicAlgCl p := fun x => (sq (N x)).1 x
  have key : ∀ n x, x ∈ Fs n → x ≠ 0 → ‖L x - (sq n).1 x‖ ≤ ‖(p : PadicAlgCl p)‖ := by
    intro n x hx hx0
    rw [norm_sub_rev]
    exact h_approx_bound_6 (N x) n (h_factorial_bound n x hx) x (hN x) hx0
  have graded_eigenvector_fixed : ∀ n x, x ∈ Fs n →
      ‖x * L x - x * (sq n).1 x‖ ≤ ‖(p : PadicAlgCl p)‖ * ‖x‖ := by
    intro n x hx
    by_cases hx0 : x = 0
    · subst hx0
      simp
    · rw [← mul_sub, norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (key n x hx hx0) (norm_nonneg _)
  have opaque_X_property_from_group_data : ∀ x n, N x ≤ n → x ∈ Fs n := fun x n h => hmono h (hN x)
  refine ⟨L, ?_, ?_, ?_⟩
  · intro a b ha hb
    let n := max (max (N a) (N b)) (N (a * b))
    have han : a ∈ Fs n := opaque_X_property_from_group_data a n (le_trans (le_max_left _ _) (le_max_left _ _))
    have number_field_height_bound_main : b ∈ Fs n := opaque_X_property_from_group_data b n (le_trans (le_max_right _ _) (le_max_left _ _))
    have h_ab_in_fs : a * b ∈ Fs n := opaque_X_property_from_group_data (a * b) n (le_max_right _ _)
    have e1 : L (a * b) - L a - L b = ((L (a * b) - (sq n).1 (a * b)) +
        ((sq n).1 (a * b) - (sq n).1 a - (sq n).1 b)) + ((sq n).1 a - L a) +
        ((sq n).1 b - L b) := by ring
    rw [e1]
    refine (padic_ultrametric_inequality _ _).trans (max_le ((padic_ultrametric_inequality _ _).trans (max_le ((padic_ultrametric_inequality _ _).trans
      (max_le (key n _ h_ab_in_fs (mul_ne_zero ha hb)) ((sq n).2.1 a han b number_field_height_bound_main ha hb))) ?_)) ?_)
    · rw [norm_sub_rev]; exact key n a han ha
    · rw [norm_sub_rev]; exact key n b number_field_height_bound_main hb
  · intro a b
    let n := max (max (N a) (N b)) (N (a + b))
    have han : a ∈ Fs n := opaque_X_property_from_group_data a n (le_trans (le_max_left _ _) (le_max_left _ _))
    have number_field_height_bound_main : b ∈ Fs n := opaque_X_property_from_group_data b n (le_trans (le_max_right _ _) (le_max_left _ _))
    have h_ab_in_fs : a + b ∈ Fs n := opaque_X_property_from_group_data (a + b) n (le_max_right _ _)
    have hP := norm_nonneg (p : PadicAlgCl p)
    have e1 : (a + b) * L (a + b) - a * L a - b * L b =
        (((a + b) * L (a + b) - (a + b) * (sq n).1 (a + b)) +
        ((a + b) * (sq n).1 (a + b) - a * (sq n).1 a - b * (sq n).1 b)) +
        (a * (sq n).1 a - a * L a) + (b * (sq n).1 b - b * L b) := by ring
    rw [e1]
    have t1 : ‖(a + b) * L (a + b) - (a + b) * (sq n).1 (a + b)‖ ≤
        ‖(p : PadicAlgCl p)‖ * max ‖a‖ ‖b‖ :=
      (graded_eigenvector_fixed n (a + b) h_ab_in_fs).trans (mul_le_mul_of_nonneg_left (padic_ultrametric_inequality a b) hP)
    have bound_on_bind_one_pow_lie_lattice_entry_bounds : ‖a * (sq n).1 a - a * L a‖ ≤ ‖(p : PadicAlgCl p)‖ * max ‖a‖ ‖b‖ := by
      rw [norm_sub_rev]
      exact (graded_eigenvector_fixed n a han).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hP)
    have norm_of_four_lt_t : ‖b * (sq n).1 b - b * L b‖ ≤ ‖(p : PadicAlgCl p)‖ * max ‖a‖ ‖b‖ := by
      rw [norm_sub_rev]
      exact (graded_eigenvector_fixed n b number_field_height_bound_main).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hP)
    exact (padic_ultrametric_inequality _ _).trans (max_le ((padic_ultrametric_inequality _ _).trans (max_le ((padic_ultrametric_inequality _ _).trans
      (max_le t1 ((sq n).2.2.1 a han b number_field_height_bound_main))) bound_on_bind_one_pow_lie_lattice_entry_bounds)) norm_of_four_lt_t)
  · have hp0 : (p : PadicAlgCl p) ≠ 0 := by
      exact_mod_cast (Fact.out : p.Prime).ne_zero
    have hp1 : (p : PadicAlgCl p) ∈ Fs 0 := natCast_mem (Fs 0) p
    have e1 : L p - 1 = (L p - (sq 0).1 p) + ((sq 0).1 p - 1) := by ring
    rw [e1]
    exact (padic_ultrametric_inequality _ _).trans (max_le (key 0 _ hp1 hp0) (sq 0).2.2.2.1)

end padic_alg_cl_norm

theorem padic_alg_cl_norm : padic_logarithm_existence_derivation_valuation_complex_2 := by
  intro p _
  exact padic_alg_cl_norm.exists_perm_reducing p

end bounded_height_framework.derivation_valuation_complex
