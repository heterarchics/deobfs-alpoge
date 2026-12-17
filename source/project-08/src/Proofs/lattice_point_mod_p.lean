module
public import Proofs.weierstrass_linear_independence

@[expose] public section

namespace valuation_height_bounds_4.main_result_and_hypothesis_chain.weierstrass_norm_bound_main_chain

open diophantine_approximation_height_bounds Real Module Matrix Complex
open scoped Classical

namespace lattice_lift_norm_lower_bound

noncomputable def lattice_point (Λ : PeriodPair) (v : Fin 2 → ℤ) : ℂ := (v 0 : ℂ) * Λ.ω₁ + (v 1 : ℂ) * Λ.ω₂

def lift_mod_p {p : ℕ} (a : Fin 2 → ZMod p) (m : Fin 2 → ℤ) : Fin 2 → ℤ := fun i => ((a i).val : ℤ) - p * m i

theorem scalar_mult_invariant {p : ℕ} [Fact p.Prime] (ν : Fin 2 → ZMod p) {t : ZMod p} (ht : t ≠ 0) :
    eigenspace_of_vector (t • ν) = eigenspace_of_vector ν := by
  ext a
  simp only [eigenspace_of_vector, Set.mem_ofPred_eq, Matrix.smul_vecMul]
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨s, ?_⟩
    have h2 : t • (ν ᵥ* a) = t • (s • ν) := by rw [hs, smul_comm]
    exact smul_right_injective _ ht h2
  · rintro ⟨s, hs⟩
    exact ⟨s, by rw [hs, smul_comm]⟩

theorem standard_basis_mod_p_equals_basis_vector {p : ℕ} :
    (fun i => ((Pi.single 0 1 : Fin 2 → ℤ) i : ZMod p)) = standard_basis_vector_weierstrass_norm_bound_main_chain p := by
  funext i; fin_cases i <;> simp [standard_basis_vector_weierstrass_norm_bound_main_chain]

theorem norm_lower_bound_from_size_condition {p : ℕ} [Fact p.Prime] {ν : Fin 2 → ZMod p} (hp : 10 ^ 8 ≤ p)
    (h_rho_short : ∀ μ : Fin 2 → ℤ, (fun i => (μ i : ZMod p)) ≠ 0 →
      eigenspace_of_vector ν = eigenspace_of_vector (fun i => (μ i : ZMod p)) → p < max (μ 0).natAbs (μ 1).natAbs ^ 4)
    {v : Fin 2 → ℤ} (boolean_component_weight : (fun i => (v i : ZMod p)) ∈ coset_finset (standard_basis_vector_weierstrass_norm_bound_main_chain p) ν)
    (kernel_nonzero : v ≠ Pi.single 0 1) : (100 : ℝ) ≤ ‖v‖ := by
  set μ : Fin 2 → ℤ := v - Pi.single 0 1 with hμ
  have hμ0 : μ ≠ 0 := sub_ne_zero.mpr kernel_nonzero
  obtain ⟨t, ht⟩ := (Finset.mem_filter.mp boolean_component_weight).2
  have hcast : (fun i => (μ i : ZMod p)) = t • ν := by
    have h1 := congrFun ht
    funext i
    have h2 := congrFun (standard_basis_mod_p_equals_basis_vector (p := p)) i
    simp only [hμ, Pi.sub_apply, Int.cast_sub, Pi.add_apply, Pi.smul_apply] at h1 h2 ⊢
    rw [h1 i, h2]; ring
  have hM : 101 ≤ max (μ 0).natAbs (μ 1).natAbs := by
    by_cases h0 : (fun i => (μ i : ZMod p)) = 0
    · obtain ⟨i, hi⟩ : ∃ i, μ i ≠ 0 := by
        by_contra h; push Not at h; exact hμ0 (funext h)
      have hdvd : (p : ℤ) ∣ μ i := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrFun h0 i)
      have hle : p ≤ (μ i).natAbs :=
        Nat.le_of_dvd (Int.natAbs_pos.mpr hi) (Int.natCast_dvd.mp hdvd)
      fin_cases i <;> simp at hle <;> omega
    · have htne : t ≠ 0 := by rintro rfl; exact h0 (by rw [hcast, zero_smul])
      have hb : eigenspace_of_vector ν = eigenspace_of_vector (fun i => (μ i : ZMod p)) := by rw [hcast, scalar_mult_invariant ν htne]
      have hlt := h_rho_short μ h0 hb
      by_contra hle
      push Not at hle
      have : max (μ 0).natAbs (μ 1).natAbs ^ 4 ≤ 100 ^ 4 := Nat.pow_le_pow_left (by omega) 4
      omega
  have key : ∀ i, 101 ≤ (μ i).natAbs → (100 : ℝ) ≤ ‖v‖ := by
    intro i hi
    have tendsto_v : v i = μ i + (Pi.single 0 1 : Fin 2 → ℤ) i := by simp [hμ]
    have hs : |(Pi.single 0 1 : Fin 2 → ℤ) i| ≤ 1 := by fin_cases i <;> simp
    have hai : (101 : ℤ) ≤ |μ i| := by rw [← Int.natCast_natAbs]; exact_mod_cast hi
    have lam_ge_hundred : (100 : ℤ) ≤ |v i| := by
      rw [tendsto_v]
      have := abs_sub_abs_le_abs_sub (μ i) (-(Pi.single 0 1 : Fin 2 → ℤ) i)
      rw [abs_neg, sub_neg_eq_add] at this
      linarith
    calc (100 : ℝ) ≤ |((v i : ℤ) : ℝ)| := by exact_mod_cast lam_ge_hundred
      _ = ‖v i‖ := (Int.norm_eq_abs _).symm
      _ ≤ ‖v‖ := norm_le_pi_norm v i
  rcases le_max_iff.mp hM with h | h
  · exact key 0 h
  · exact key 1 h

theorem lift_reduces_mod_p {p : ℕ} [NeZero p] (a : Fin 2 → ZMod p) (m : Fin 2 → ℤ) :
    (fun i => (lift_mod_p a m i : ZMod p)) = a := by
  funext i; simp [lift_mod_p]

theorem lift_injective_in_m {p : ℕ} [NeZero p] (a : Fin 2 → ZMod p) :
    Function.Injective (lift_mod_p a) := by
  intro m m' h
  funext i
  have h1 := congrFun h i
  simp only [lift_mod_p, sub_right_inj] at h1
  exact mul_left_cancel₀ (by exact_mod_cast NeZero.ne p) h1

theorem period_shift_formula {p : ℕ} [NeZero p] (Λ : PeriodPair) (a : Fin 2 → ZMod p) (m : Fin 2 → ℤ) :
    lattice_point_from_zmod_pair Λ a - lattice_point Λ m = lattice_point Λ (lift_mod_p a m) / p := by
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  simp only [lattice_point_from_zmod_pair, lattice_point, lift_mod_p]
  push_cast
  field_simp
  ring

theorem lattice_point_nonzero (Λ : PeriodPair) {v : Fin 2 → ℤ} (h : lattice_point Λ v = 0) : v = 0 := by
  have := LinearIndependent.pair_iff.mp Λ.indep (v 0) (v 1) (by
    simp only [Complex.real_smul]; push_cast; exact h)
  funext i; fin_cases i
  · exact_mod_cast this.1
  · exact_mod_cast this.2

theorem summable_inverse_norm_fourth (Λ : PeriodPair) : Summable fun v : Fin 2 → ℤ => ‖lattice_point Λ v‖⁻¹ ^ 4 := by
  let e : (Fin 2 → ℤ) ≃ Λ.lattice := (finTwoArrowEquiv ℤ).trans Λ.latticeEquivProd.symm.toEquiv
  have he : ∀ v, ((e v : Λ.lattice) : ℂ) = lattice_point Λ v := fun v => by
    simp [e, lattice_point, PeriodPair.latticeEquiv_symm_apply]
  have hs := ZLattice.summable_norm_pow_inv Λ.lattice 4 (by simp)
  have := (e.summable_iff (f := fun z : Λ.lattice => ‖(z : ℂ)‖⁻¹ ^ 4)).mpr hs
  simpa [Function.comp_def, he] using this

theorem weierstrass_p_eisenstein_series (h_g_intro : sigma_four_converges_to_p_sq) (Λ : PeriodPair) {z : ℂ} (hz : z ∉ Λ.lattice) :
    HasSum (fun m : Fin 2 → ℤ => 6 / (z - lattice_point Λ m) ^ 4) (6 * Λ.weierstrassP z ^ 2 - Λ.g₂ / 2) := by
  let e : (Fin 2 → ℤ) ≃ Λ.lattice := (finTwoArrowEquiv ℤ).trans Λ.latticeEquivProd.symm.toEquiv
  have he : ∀ v, ((e v : Λ.lattice) : ℂ) = lattice_point Λ v := fun v => by
    simp [e, lattice_point, PeriodPair.latticeEquiv_symm_apply]
  have := (e.hasSum_iff (f := fun ω : Λ.lattice => 6 / (z - ω) ^ 4)).mpr (h_g_intro Λ z hz)
  simpa [Function.comp_def, he] using this

theorem lift_standard_basis_is_single {p : ℕ} [Fact p.Prime] :
    lift_mod_p (standard_basis_vector_weierstrass_norm_bound_main_chain p) 0 = Pi.single 0 1 := by
  have : Fact (1 < p) := ⟨(Fact.out : p.Prime).one_lt⟩
  funext i; fin_cases i <;> simp [lift_mod_p, standard_basis_vector_weierstrass_norm_bound_main_chain, ZMod.val_one]

end lattice_lift_norm_lower_bound

open lattice_lift_norm_lower_bound in
theorem norm_bound_implication_chain_weierstrass_norm_bound_main_chain_3 : norm_bound_implication_chain_weierstrass_norm_bound_main_chain_2 := by
  intro global_height h_g_intro p _ Λ ν hp h_main_bound _ h_rho_short
  set s := coset_finset (standard_basis_vector_weierstrass_norm_bound_main_chain p) ν with hs
  have hω : Λ.ω₁ ≠ 0 := by simpa using Λ.indep.ne_zero 0
  have h_integrable_4 : ∀ a ∈ s, ∀ m, lift_mod_p a m ≠ Pi.single 0 1 → (100 : ℝ) ≤ ‖lift_mod_p a m‖ :=
    fun a ha m kernel_nonzero => norm_lower_bound_from_size_condition hp h_rho_short (by rw [lift_reduces_mod_p]; exact ha) kernel_nonzero
  have hat : ∀ a m, lift_mod_p a m = Pi.single 0 1 → a = standard_basis_vector_weierstrass_norm_bound_main_chain p ∧ m = 0 := by
    intro a m h
    have ha : a = standard_basis_vector_weierstrass_norm_bound_main_chain p := by rw [← lift_reduces_mod_p a m, h, standard_basis_mod_p_equals_basis_vector]
    subst ha
    exact ⟨rfl, lift_injective_in_m _ (h.trans lift_standard_basis_is_single.symm)⟩
  have hnot : ∀ a ∈ s, lattice_point_from_zmod_pair Λ a ∉ Λ.lattice := by
    intro a ha hmem
    obtain ⟨m0, n0, h⟩ := PeriodPair.mem_lattice.mp hmem
    have h0 : lattice_point Λ (lift_mod_p a ![m0, n0]) = 0 := by
      have h1 := period_shift_formula Λ a ![m0, n0]
      have h2 : lattice_point Λ ![m0, n0] = lattice_point_from_zmod_pair Λ a := by simp [lattice_point, h]
      rw [h2, sub_self, eq_comm, div_eq_zero_iff] at h1
      exact h1.resolve_right (by exact_mod_cast NeZero.ne p)
    have hz := lattice_point_nonzero Λ h0
    by_cases hw : lift_mod_p a ![m0, n0] = Pi.single 0 1
    · have := congrFun (hz.symm.trans hw) 0
      simp at this
    · have := h_integrable_4 a ha _ hw
      rw [hz, norm_zero] at this
      norm_num at this
  set g : (Fin 2 → ℤ) → ℝ := fun v =>
    6 * p ^ 4 * (if (100 : ℝ) ≤ ‖v‖ then ‖lattice_point Λ v‖⁻¹ ^ 4 else 0) with hg
  have hg0 : ∀ v, 0 ≤ g v := fun v => by simp only [hg]; split_ifs <;> positivity
  have hgs : Summable g := by
    refine Summable.mul_left _ ((summable_inverse_norm_fourth Λ).of_nonneg_of_le (fun v => ?_) (fun v => ?_))
    · split_ifs <;> positivity
    · split_ifs
      · exact le_rfl
      · positivity
  set c : (Fin 2 → ZMod p) → ℂ := fun a => if a = standard_basis_vector_weierstrass_norm_bound_main_chain p then 6 * p ^ 4 / Λ.ω₁ ^ 4 else 0 with hc
  have log_height_bound : ∀ (a : Fin 2 → ZMod p) (m : Fin 2 → ℤ), 6 / (lattice_point_from_zmod_pair Λ a - lattice_point Λ m) ^ 4 =
      6 * p ^ 4 / lattice_point Λ (lift_mod_p a m) ^ 4 := by
    intro a m; rw [period_shift_formula, div_pow, div_div_eq_mul_div]
  have house_one_le_one_house_function_and_theta_polynomials : ∀ a ∈ s, ‖(6 * Λ.weierstrassP (lattice_point_from_zmod_pair Λ a) ^ 2 - Λ.g₂ / 2) - c a‖ ≤
      ∑' m, g (lift_mod_p a m) := by
    intro a ha
    have hH := (weierstrass_p_eisenstein_series h_g_intro Λ (hnot a ha)).sub (hasSum_ite_eq (0 : Fin 2 → ℤ) (c a))
    refine hH.norm_le_of_bounded (hgs.comp_injective (lift_injective_in_m a)).hasSum ?_
    intro m
    by_cases hw : lift_mod_p a m = Pi.single 0 1
    · obtain ⟨rfl, rfl⟩ := hat a m hw
      have h1 : lattice_point Λ (lift_mod_p (standard_basis_vector_weierstrass_norm_bound_main_chain p) 0) = Λ.ω₁ := by
        rw [lift_standard_basis_is_single]; simp [lattice_point]
      simp only [hc, log_height_bound, h1, ↓reduceIte, sub_self, norm_zero]
      exact hg0 _
    · have lam_ge_hundred := h_integrable_4 a ha m hw
      have h_weierstrass_eval : (if m = 0 then c a else 0) = 0 := by
        split_ifs with hm
        · subst hm
          simp only [hc]
          split_ifs with ha'
          · subst ha'; exact absurd lift_standard_basis_is_single hw
          · rfl
        · rfl
      rw [h_weierstrass_eval, sub_zero, log_height_bound]
      simp only [Function.comp_apply, hg, lam_ge_hundred, ↓reduceIte]
      rw [norm_div, norm_mul, norm_pow, norm_pow, inv_pow, div_eq_mul_inv]
      simp
  have first_map_eq : standard_basis_vector_weierstrass_norm_bound_main_chain p ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, by simp⟩
  have h_sum_eq_3 : ∑ a ∈ s, c a = 6 * p ^ 4 / Λ.ω₁ ^ 4 := by
    simp only [hc]; rw [Finset.sum_ite_eq' s (standard_basis_vector_weierstrass_norm_bound_main_chain p)]; simp [first_map_eq]
  set ψ : (Fin 2 → ZMod p) → (Fin 2 → ℤ) → ℝ := fun a v =>
    if (fun i => (v i : ZMod p)) = a then g v else 0 with hψ
  have hψs : ∀ a, Summable (ψ a) := fun a =>
    hgs.of_nonneg_of_le (fun v => by simp only [hψ]; split_ifs <;> [exact hg0 v; exact le_rfl])
      (fun v => by simp only [hψ]; split_ifs <;> [exact le_rfl; exact hg0 v])
  have h_prod_bound : ‖sum_weierstrass_p_squared Λ s - 6 * p ^ 4 / Λ.ω₁ ^ 4‖ ≤ ∑' v, g v := by
    rw [← h_sum_eq_3, sum_weierstrass_p_squared, ← Finset.sum_sub_distrib]
    calc _ ≤ ∑ a ∈ s, ‖(6 * Λ.weierstrassP (lattice_point_from_zmod_pair Λ a) ^ 2 - Λ.g₂ / 2) - c a‖ := norm_sum_le _ _
      _ ≤ ∑ a ∈ s, ∑' m, g (lift_mod_p a m) := Finset.sum_le_sum house_one_le_one_house_function_and_theta_polynomials
      _ ≤ ∑ a ∈ s, ∑' v, ψ a v := by
        refine Finset.sum_le_sum fun a _ => ?_
        have h1 : ∀ m, g (lift_mod_p a m) = ψ a (lift_mod_p a m) := fun m => by
          simp only [hψ, lift_reduces_mod_p, ↓reduceIte]
        simp only [h1]
        exact tsum_comp_le_tsum_of_inj (hψs a)
          (fun v => by simp only [hψ]; split_ifs <;> [exact hg0 v; exact le_rfl]) (lift_injective_in_m a)
      _ = ∑' v, ∑ a ∈ s, ψ a v := (Summable.tsum_finsetSum fun a _ => hψs a).symm
      _ ≤ ∑' v, g v := by
        refine Summable.tsum_le_tsum (fun v => ?_) (summable_sum fun a _ => hψs a) hgs
        simp only [hψ]
        rw [Finset.sum_ite_eq]
        split_ifs <;> [exact le_rfl; exact hg0 v]
  have h_det_bound := (global_height Λ h_main_bound).2 100 (by norm_num)
  have h_has_good_limit_2 : ∑' v, g v = 6 * p ^ 4 *
      ∑' v : Fin 2 → ℤ, (if (100 : ℝ) ≤ ‖v‖ then ‖(v 0 : ℂ) * Λ.ω₁ + (v 1 : ℂ) * Λ.ω₂‖⁻¹ ^ 4 else 0) := by
    simp only [hg, lattice_point]; exact tsum_mul_left
  have hF : ‖6 * (p : ℂ) ^ 4 / Λ.ω₁ ^ 4‖ = 6 * p ^ 4 / ‖Λ.ω₁‖ ^ 4 := by simp
  have distance_triangle_ineq := norm_sub_norm_le (6 * (p : ℂ) ^ 4 / Λ.ω₁ ^ 4) (sum_weierstrass_p_squared Λ s)
  rw [norm_sub_rev, hF] at distance_triangle_ineq
  have hA : 0 < ‖Λ.ω₁‖ ^ 4 := by positivity
  have hX : 0 ≤ (p : ℝ) ^ 4 / ‖Λ.ω₁‖ ^ 4 := by positivity
  have hB : 6 * (p : ℝ) ^ 4 * (30 / (100 ^ 2 * ‖Λ.ω₁‖ ^ 4)) = 18 / 1000 * ((p : ℝ) ^ 4 / ‖Λ.ω₁‖ ^ 4) := by
    field_simp; ring
  have hC : 6 * (p : ℝ) ^ 4 / ‖Λ.ω₁‖ ^ 4 = 6 * ((p : ℝ) ^ 4 / ‖Λ.ω₁‖ ^ 4) := by ring
  have hD : 5 * (p : ℝ) ^ 4 / ‖Λ.ω₁‖ ^ 4 = 5 * ((p : ℝ) ^ 4 / ‖Λ.ω₁‖ ^ 4) := by ring
  have reduction_coordinate_height_dichotomy : (0 : ℝ) ≤ 6 * p ^ 4 := by positivity
  have hmul := mul_le_mul_of_nonneg_left h_det_bound reduction_coordinate_height_dichotomy
  rw [hD]
  rw [hC] at distance_triangle_ineq
  rw [hB] at hmul
  linarith [h_prod_bound, h_has_good_limit_2]

end valuation_height_bounds_4.main_result_and_hypothesis_chain.weierstrass_norm_bound_main_chain
