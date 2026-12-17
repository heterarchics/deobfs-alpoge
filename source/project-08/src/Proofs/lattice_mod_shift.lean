module
public import Proofs.weierstrass_linear_independence

@[expose] public section

namespace valuation_height_bounds_4.main_result_and_hypothesis_chain.weierstrass_norm_bound_main_chain

open diophantine_approximation_height_bounds Real Module Matrix Complex
open scoped Classical

namespace lattice_mod_shift_decay

noncomputable def lattice_point (Λ : PeriodPair) (v : Fin 2 → ℤ) : ℂ := v 0 * Λ.ω₁ + v 1 * Λ.ω₂

theorem lattice_combination_nonzero (Λ : PeriodPair) {v : Fin 2 → ℤ} (boolean_component_weight : v ≠ 0) : lattice_point Λ v ≠ 0 := by
  intro h
  have h2 := (LinearIndependent.pair_iff.mp Λ.indep) (v 0 : ℝ) (v 1 : ℝ)
    (by simpa [Complex.real_smul, lattice_point] using h)
  apply boolean_component_weight
  funext i
  fin_cases i
  · exact_mod_cast h2.1
  · exact_mod_cast h2.2

noncomputable def scaled_lattice_equiv (Λ : PeriodPair) : (Fin 2 → ℤ) ≃ Λ.lattice :=
  Λ.latticeBasis.equivFun.symm.toEquiv

theorem lattice_equiv_coe_eq_combination (Λ : PeriodPair) (v : Fin 2 → ℤ) :
    ((scaled_lattice_equiv Λ v : Λ.lattice) : ℂ) = lattice_point Λ v := by
  simp [scaled_lattice_equiv, lattice_point, Basis.equivFun_symm_apply, Fin.sum_univ_two, zsmul_eq_mul]

def mod_shift_int_vector (p : ℕ) (a : Fin 2 → ZMod p) (m : Fin 2 → ℤ) : Fin 2 → ℤ :=
  fun i => ((a i).val : ℤ) - p * m i

theorem period_shift_formula (p : ℕ) [NeZero p] (Λ : PeriodPair) (a : Fin 2 → ZMod p) (m : Fin 2 → ℤ) :
    lattice_point_from_zmod_pair Λ a - lattice_point Λ m = lattice_point Λ (mod_shift_int_vector p a m) / p := by
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  simp only [lattice_point_from_zmod_pair, lattice_point, mod_shift_int_vector]
  field_simp
  push_cast
  ring

theorem mod_rep_unique {p : ℕ} [NeZero p] {x y : ZMod p} {m n : ℤ}
    (h : (x.val : ℤ) - p * m = y.val - p * n) : x = y ∧ m = n := by
  have hx : (x.val : ℤ) < p := by exact_mod_cast ZMod.val_lt x
  have hy : (y.val : ℤ) < p := by exact_mod_cast ZMod.val_lt y
  have hp : (0 : ℤ) < p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  have hmn : m = n := by
    rcases lt_trichotomy m n with h1 | h1 | h1
    · have : m + 1 ≤ n := h1
      nlinarith
    · exact h1
    · have : n + 1 ≤ m := h1
      nlinarith
  subst hmn
  refine ⟨ZMod.val_injective p ?_, rfl⟩
  have : (x.val : ℤ) = y.val := by linarith
  exact_mod_cast this

theorem mod_shift_nonzero {p : ℕ} [NeZero p] {a : Fin 2 → ZMod p} (ha : a ≠ 0) (m : Fin 2 → ℤ) :
    mod_shift_int_vector p a m ≠ 0 := by
  intro h
  apply ha
  funext i
  have hi := congrFun h i
  simp only [mod_shift_int_vector, Pi.zero_apply] at hi
  exact (mod_rep_unique (p := p) (x := a i) (y := 0) (m := m i) (n := 0) (by
    rw [ZMod.val_zero]; push_cast; linarith)).1

theorem mod_shift_injective_pair (p : ℕ) [NeZero p] :
    Function.Injective fun x : (Fin 2 → ZMod p) × (Fin 2 → ℤ) => mod_shift_int_vector p x.1 x.2 := by
  rintro ⟨a, m⟩ ⟨b, n⟩ h
  have hi : ∀ i, a i = b i ∧ m i = n i := fun i => mod_rep_unique (congrFun h i)
  simp only [Prod.mk.injEq]
  exact ⟨funext fun i => (hi i).1, funext fun i => (hi i).2⟩

noncomputable def action_2 (Λ : PeriodPair) (v : Fin 2 → ℤ) : ℝ :=
  if (1 : ℝ) ≤ ‖v‖ then ‖v 0 * Λ.ω₁ + v 1 * Λ.ω₂‖⁻¹ ^ 4 else 0

theorem pair_integral_nonneg (Λ : PeriodPair) (v : Fin 2 → ℤ) : 0 ≤ action_2 Λ v := by
  unfold action_2; split_ifs <;> positivity

theorem lattice_decay_weight_nonzero_simplify (Λ : PeriodPair) {v : Fin 2 → ℤ} (boolean_component_weight : v ≠ 0) :
    action_2 Λ v = ‖lattice_point Λ v‖⁻¹ ^ 4 := by
  have h1 : (1 : ℝ) ≤ ‖v‖ := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp boolean_component_weight
    have hi' : (1 : ℝ) ≤ |(v i : ℝ)| := by
      have : 1 ≤ |v i| := Int.one_le_abs hi
      exact_mod_cast this
    calc (1 : ℝ) ≤ |(v i : ℝ)| := hi'
      _ = ‖v i‖ := (Int.norm_eq_abs _).symm
      _ ≤ ‖v‖ := norm_le_pi_norm v i
  simp [action_2, h1, lattice_point]

theorem lattice_decay_weight_summable (Λ : PeriodPair) : Summable (action_2 Λ) := by
  have hL : Summable fun z : Λ.lattice => ‖z‖ ^ (-4 : ℤ) :=
    ZLattice.summable_norm_zpow Λ.lattice (-4) (by simp)
  have hc : Summable fun v : Fin 2 → ℤ => ‖lattice_point Λ v‖ ^ (-4 : ℤ) := by
    have := (scaled_lattice_equiv Λ).summable_iff.mpr hL
    refine this.congr fun v => ?_
    simp [Function.comp, lattice_equiv_coe_eq_combination]
  refine Summable.of_nonneg_of_le (pair_integral_nonneg Λ) (fun v => ?_) hc
  unfold action_2
  split_ifs
  · simp [lattice_point, _root_.zpow_neg, inv_pow]
  · positivity

theorem mod_shift_injective_fixed_residue (p : ℕ) [NeZero p] (a : Fin 2 → ZMod p) :
    Function.Injective (mod_shift_int_vector p a) := fun m n h =>
  congrArg Prod.snd (mod_shift_injective_pair p (a₁ := (a, m)) (a₂ := (a, n)) h)

theorem weierstrass_p_approximation_bound (hS : sigma_four_converges_to_p_sq) (p : ℕ) [NeZero p] (Λ : PeriodPair) {a : Fin 2 → ZMod p}
    (ha : a ≠ 0) : ‖6 * Λ.weierstrassP (lattice_point_from_zmod_pair Λ a) ^ 2 - Λ.g₂ / 2‖ ≤
      6 * p ^ 4 * ∑' m, action_2 Λ (mod_shift_int_vector p a m) := by
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hz : lattice_point_from_zmod_pair Λ a ∉ Λ.lattice := by
    intro hz
    obtain ⟨m, hm⟩ := (scaled_lattice_equiv Λ).surjective ⟨_, hz⟩
    have h1 : lattice_point_from_zmod_pair Λ a - lattice_point Λ m = 0 := by
      rw [← lattice_equiv_coe_eq_combination, hm, sub_self]
    rw [period_shift_formula] at h1
    exact div_ne_zero (lattice_combination_nonzero Λ (mod_shift_nonzero ha m)) hp h1
  have hsum := (scaled_lattice_equiv Λ).hasSum_iff.mpr (hS Λ _ hz)
  have log_height_bound : ∀ m, ‖((fun ω : Λ.lattice => 6 / (lattice_point_from_zmod_pair Λ a - ω) ^ 4) ∘ scaled_lattice_equiv Λ) m‖ =
      6 * p ^ 4 * action_2 Λ (mod_shift_int_vector p a m) := by
    intro m
    have hL := lattice_combination_nonzero Λ (mod_shift_nonzero ha m)
    simp only [Function.comp, lattice_equiv_coe_eq_combination]
    rw [period_shift_formula, lattice_decay_weight_nonzero_simplify Λ (mod_shift_nonzero ha m)]
    have hn : ‖lattice_point Λ (mod_shift_int_vector p a m)‖ ≠ 0 := norm_ne_zero_iff.mpr hL
    simp only [div_pow, norm_div, norm_pow, Complex.norm_natCast, inv_pow]
    norm_num
    field_simp
  have h_summable_norm : Summable fun m => 6 * (p : ℝ) ^ 4 * action_2 Λ (mod_shift_int_vector p a m) :=
    ((lattice_decay_weight_summable Λ).comp_injective (mod_shift_injective_fixed_residue p a)).mul_left _
  rw [← hsum.tsum_eq, ← tsum_mul_left]
  calc _ ≤ ∑' m, ‖((fun ω : Λ.lattice => 6 / (lattice_point_from_zmod_pair Λ a - ω) ^ 4) ∘ scaled_lattice_equiv Λ) m‖ :=
        norm_tsum_le_tsum_norm (h_summable_norm.congr fun m => (log_height_bound m).symm)
    _ = _ := tsum_congr log_height_bound

theorem sum_tsum_le_tsum_period_pair (p : ℕ) [NeZero p] (Λ : PeriodPair) (s : Finset (Fin 2 → ZMod p)) :
    ∑ a ∈ s, ∑' m, action_2 Λ (mod_shift_int_vector p a m) ≤ ∑' v, action_2 Λ v := by
  have hinj : Function.Injective fun x : s × (Fin 2 → ℤ) => mod_shift_int_vector p x.1.1 x.2 := by
    intro x y h
    have := mod_shift_injective_pair p (a₁ := (x.1.1, x.2)) (a₂ := (y.1.1, y.2)) h
    simp only [Prod.mk.injEq] at this
    exact Prod.ext (Subtype.ext this.1) this.2
  have hG : Summable fun x : s × (Fin 2 → ℤ) => action_2 Λ (mod_shift_int_vector p x.1.1 x.2) :=
    (lattice_decay_weight_summable Λ).comp_injective hinj
  calc ∑ a ∈ s, ∑' m, action_2 Λ (mod_shift_int_vector p a m)
      = ∑' x : s × (Fin 2 → ℤ), action_2 Λ (mod_shift_int_vector p x.1.1 x.2) := by
        rw [hG.tsum_prod' (fun b => hG.prod_factor b), tsum_fintype]
        exact (Finset.sum_coe_sort s fun a => ∑' m, action_2 Λ (mod_shift_int_vector p a m)).symm
    _ ≤ _ := tsum_comp_le_tsum_of_inj (lattice_decay_weight_summable Λ) (pair_integral_nonneg Λ) hinj

end lattice_mod_shift_decay

open lattice_mod_shift_decay in
theorem weierstrass_p_squared_norm_bound_main : main_chain_weierstrass := by
  intro global_height h_g_intro p _ Λ s hΛ hs
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hw : ∑' v, action_2 Λ v ≤ 30 / ‖Λ.ω₁‖ ^ 4 :=
    le_of_le_of_eq ((global_height Λ hΛ).2 1 le_rfl) (by ring)
  calc ∑ a ∈ s, ‖6 * Λ.weierstrassP (lattice_point_from_zmod_pair Λ a) ^ 2 - Λ.g₂ / 2‖
      ≤ ∑ a ∈ s, 6 * (p : ℝ) ^ 4 * ∑' m, action_2 Λ (mod_shift_int_vector p a m) :=
        Finset.sum_le_sum fun a ha => weierstrass_p_approximation_bound h_g_intro p Λ fun h => hs (h ▸ ha)
    _ = 6 * (p : ℝ) ^ 4 * ∑ a ∈ s, ∑' m, action_2 Λ (mod_shift_int_vector p a m) := (Finset.mul_sum _ _ _).symm
    _ ≤ 6 * (p : ℝ) ^ 4 * (30 / ‖Λ.ω₁‖ ^ 4) := by
        gcongr
        exact (sum_tsum_le_tsum_period_pair p Λ s).trans hw
    _ = 180 * p ^ 4 / ‖Λ.ω₁‖ ^ 4 := by ring

end valuation_height_bounds_4.main_result_and_hypothesis_chain.weierstrass_norm_bound_main_chain
