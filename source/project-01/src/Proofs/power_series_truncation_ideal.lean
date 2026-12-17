import Mathlib
import Proofs.lambda_action_derivations
import Proofs.iterated_derivations
import Proofs.weierstrass_p_lattice
import Proofs.weierstrass_lambert_series

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture.weierstrass_period_bounds.lambda_action_and_filtration

open elliptic_torsion_conjecture.weierstrass_period_bounds elliptic_torsion_conjecture.weierstrass_period_bounds.Z

noncomputable section

section PowerSeries

variable {m : ℕ}

def truncate_to_vars_below (f : MvPowerSeries (Fin m) ℂ) (j : ℕ) : MvPowerSeries (Fin m) ℂ :=
  fun d => if ∀ i : Fin m, (i : ℕ) < j → d i = 0 then f d else 0

theorem trunc_zero_eq_self (f : MvPowerSeries (Fin m) ℂ) : truncate_to_vars_below f 0 = f := by
  funext d
  simp [truncate_to_vars_below]

theorem trunc_at_m_eq_zero (f : MvPowerSeries (Fin m) ℂ) (hf : f ∈ nonconstant_ideal m) : truncate_to_vars_below f m = 0 := by
  funext d
  simp only [truncate_to_vars_below]
  split_ifs with hd
  · have : d = 0 := by
      ext i
      exact hd i i.2
    subst this
    have := hf
    simp only [nonconstant_ideal, RingHom.mem_ker] at this
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff] at this
    exact this
  · rfl

theorem trunc_consecutive_diff_divisible_by_X (f : MvPowerSeries (Fin m) ℂ) (j : Fin m) :
    MvPowerSeries.X j ∣ truncate_to_vars_below f j - truncate_to_vars_below f (j + 1) := by
  rw [MvPowerSeries.X_dvd_iff]
  intro d hd
  rw [map_sub, MvPowerSeries.coeff_apply, MvPowerSeries.coeff_apply]
  simp only [truncate_to_vars_below]
  have e : (∀ i : Fin m, (i : ℕ) < j → d i = 0) ↔ (∀ i : Fin m, (i : ℕ) < j + 1 → d i = 0) := by
    constructor
    · intro h i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
      · exact h i hi
      · rw [show i = j from Fin.ext hi]
        exact hd
    · intro h i hi
      exact h i (by omega)
  by_cases h1 : ∀ i : Fin m, (i : ℕ) < j → d i = 0
  · rw [if_pos h1, if_pos (e.mp h1), sub_self]
  · rw [if_neg h1, if_neg (fun h => h1 (e.mpr h)), sub_self]

theorem coeff_single_mul_X_eq_constantCoeff (j : Fin m) (q : MvPowerSeries (Fin m) ℂ) :
    MvPowerSeries.coeff (Finsupp.single j 1) (MvPowerSeries.X j * q) =
      MvPowerSeries.constantCoeff q := by
  rw [MvPowerSeries.X_def, MvPowerSeries.coeff_monomial_mul, if_pos le_rfl, tsub_self, one_mul,
    MvPowerSeries.coeff_zero_eq_constantCoeff]

theorem graded_decompose_map (f : MvPowerSeries (Fin m) ℂ) (hf : f ∈ nonconstant_ideal m) :
    ∃ q : Fin m → MvPowerSeries (Fin m) ℂ, f = ∑ j, MvPowerSeries.X j * q j ∧
      ∀ j, MvPowerSeries.constantCoeff (q j) = MvPowerSeries.coeff (Finsupp.single j 1) f := by
  choose q hq using fun j : Fin m => trunc_consecutive_diff_divisible_by_X f j
  refine ⟨q, ?_, fun j => ?_⟩
  · have h1 : ∑ j : Fin m, MvPowerSeries.X j * q j = ∑ j : Fin m, (truncate_to_vars_below f j - truncate_to_vars_below f (j + 1)) :=
      Finset.sum_congr rfl fun j _ => (hq j).symm
    rw [h1, Fin.sum_univ_eq_sum_range (fun j => truncate_to_vars_below f j - truncate_to_vars_below f (j + 1)) m,
      Finset.sum_range_sub', trunc_zero_eq_self, trunc_at_m_eq_zero f hf, sub_zero]
  · rw [← coeff_single_mul_X_eq_constantCoeff, ← hq j, map_sub, MvPowerSeries.coeff_apply,
      MvPowerSeries.coeff_apply]
    simp only [truncate_to_vars_below]
    have h1 : ∀ i : Fin m, (i : ℕ) < j → (Finsupp.single j 1 : Fin m →₀ ℕ) i = 0 := by
      intro i hi
      rw [Finsupp.single_apply, if_neg]
      intro e
      rw [e] at hi
      exact lt_irrefl _ hi
    have h2 : ¬ ∀ i : Fin m, (i : ℕ) < j + 1 → (Finsupp.single j 1 : Fin m →₀ ℕ) i = 0 := by
      intro h
      have := h j (Nat.lt_succ_self _)
      simp at this
    rw [if_pos h1, if_neg h2, sub_zero, MvPowerSeries.coeff_apply]

theorem X_j_mem_ideal (j : Fin m) : (MvPowerSeries.X j : MvPowerSeries (Fin m) ℂ) ∈ nonconstant_ideal m := by
  simp [nonconstant_ideal, RingHom.mem_ker, MvPowerSeries.constantCoeff_X]

theorem zero_linear_coeff_implies_square (f : MvPowerSeries (Fin m) ℂ) (hf : f ∈ nonconstant_ideal m)
    (h_linear_map : ∀ j, MvPowerSeries.coeff (Finsupp.single j 1) f = 0) : f ∈ nonconstant_ideal m ^ 2 := by
  obtain ⟨q, rfl, hq⟩ := graded_decompose_map f hf
  refine Ideal.sum_mem _ fun j _ => ?_
  rw [pow_two]
  refine Ideal.mul_mem_mul (X_j_mem_ideal j) ?_
  simp only [nonconstant_ideal, RingHom.mem_ker]
  rw [hq j, h_linear_map j]

theorem ideal_power_bound_lambda_action_and_filtration (H : Ideal (MvPowerSeries (Fin m) ℂ)) (h2 : nonconstant_ideal m ≤ H ⊔ nonconstant_ideal m ^ 2) :
    ∀ k : ℕ, nonconstant_ideal m ≤ H ⊔ nonconstant_ideal m ^ k := by
  intro k
  induction k with
  | zero => rw [pow_zero, Ideal.one_eq_top, sup_top_eq]; exact le_top
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      rw [pow_one]
      exact le_sup_right
    calc nonconstant_ideal m ≤ H ⊔ nonconstant_ideal m ^ 2 := h2
      _ = H ⊔ nonconstant_ideal m * nonconstant_ideal m := by rw [pow_two]
      _ ≤ H ⊔ nonconstant_ideal m * (H ⊔ nonconstant_ideal m ^ k) := sup_le_sup_left (Ideal.mul_mono_right ih) _
      _ = H ⊔ (nonconstant_ideal m * H ⊔ nonconstant_ideal m * nonconstant_ideal m ^ k) := by rw [Ideal.mul_sup]
      _ ≤ H ⊔ nonconstant_ideal m ^ (k + 1) := by
        refine sup_le le_sup_left (sup_le ?_ ?_)
        · exact le_sup_of_le_left Ideal.mul_le_right
        · rw [← pow_succ']
          exact le_sup_right

end PowerSeries

section Ideals

variable {R : Type} [CommRing R]

theorem sup_ideal_power_bound (H B : Ideal R) : ∀ N : ℕ, 1 ≤ N → (H ⊔ B) ^ N ≤ H ^ N ⊔ B := by
  intro N hN
  induction N with
  | zero => omega
  | succ N ih =>
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · subst h0
      simp
    calc (H ⊔ B) ^ (N + 1) = (H ⊔ B) ^ N * (H ⊔ B) := pow_succ _ _
      _ ≤ (H ^ N ⊔ B) * (H ⊔ B) := Ideal.mul_mono_left (ih h0)
      _ ≤ H ^ (N + 1) ⊔ B := by
        rw [Ideal.sup_mul, Ideal.mul_sup, Ideal.mul_sup, ← pow_succ]
        exact sup_le (sup_le le_sup_left (le_sup_of_le_right Ideal.mul_le_right))
          (le_sup_of_le_right (sup_le Ideal.mul_le_left Ideal.mul_le_left))

open Pointwise in
theorem span_power_le_span_powers {ι : Type} [Fintype ι] [DecidableEq ι] (hh : ι → R) (c n : ℕ) (hc : 1 ≤ c)
    (hn : Fintype.card ι * (c - 1) < n) :
    Ideal.span (Set.range hh) ^ n ≤ Ideal.span (Set.range fun i => hh i ^ c) := by
  have e : Ideal.span (Set.range hh) ^ n = Submodule.span R (Set.range hh ^ n) :=
    Submodule.span_pow _ n
  rw [e]
  refine Submodule.span_le.mpr ?_
  intro a ha
  obtain ⟨f, rfl⟩ := Set.mem_pow.mp ha
  have hf : ∀ x : Fin n, ∃ y, hh y = (f x : R) := fun x => (f x).2
  choose g hg using hf
  rw [List.prod_ofFn]
  have e2 : ∏ x : Fin n, (f x : R) = ∏ x : Fin n, hh (g x) :=
    Finset.prod_congr rfl fun x _ => (hg x).symm
  rw [e2]
  have hcard : Fintype.card ι * (c - 1) < Fintype.card (Fin n) := by simpa using hn
  obtain ⟨y, hy⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card g hcard
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun x => g x = y)]
  have phi_preserves_sum_condition : ∏ x ∈ Finset.univ.filter (fun x => g x = y), hh (g x) =
      hh y ^ (Finset.univ.filter (fun x => g x = y)).card := by
    rw [Finset.prod_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2], Finset.prod_const]
  rw [phi_preserves_sum_condition]
  have bounded_rational_projection_from_linear_map : hh y ^ (Finset.univ.filter (fun x => g x = y)).card =
      hh y ^ c * hh y ^ ((Finset.univ.filter (fun x => g x = y)).card - c) := by
    rw [← pow_add]
    congr 1
    omega
  rw [bounded_rational_projection_from_linear_map, mul_assoc]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨y, rfl⟩)

end Ideals

section Exp

variable {l : ℂ} (Λ : lattice_relation_data l) {m : ℕ} (u : Fin m → Fin 4 → ℂ)

theorem foldr_trivial_composition (L : List (Fin m)) (b : hermitian_complex_structure) :
    (L.foldr (fun j g => (⇑(Λ.adjugate_times_eval (u j)))^[(0 : Fin m →₀ ℕ) j] ∘ g) id) b = b := by
  induction L with
  | nil => rfl
  | cons j L ih =>
    rw [List.foldr_cons, Function.comp_apply, ih, Finsupp.coe_zero, Pi.zero_apply,
      Function.iterate_zero, id]

theorem foldr_single_exponent_evaluation (k : Fin m) (L : List (Fin m)) (hL : L.Nodup) (b : hermitian_complex_structure) :
    (L.foldr (fun j g => (⇑(Λ.adjugate_times_eval (u j)))^[(Finsupp.single k 1 : Fin m →₀ ℕ) j] ∘ g) id) b =
      if k ∈ L then Λ.adjugate_times_eval (u k) b else b := by
  induction L with
  | nil => simp
  | cons j L ih =>
    rw [List.foldr_cons, Function.comp_apply, ih (List.nodup_cons.mp hL).2]
    by_cases hjk : j = k
    · subst hjk
      have hk : j ∉ L := (List.nodup_cons.mp hL).1
      rw [if_neg hk, if_pos List.mem_cons_self, Finsupp.single_eq_same, Function.iterate_one]
    · have h0 : (Finsupp.single k 1 : Fin m →₀ ℕ) j = 0 := by
        rw [Finsupp.single_apply, if_neg (Ne.symm hjk)]
      rw [h0, Function.iterate_zero, id]
      by_cases algebra_map_mem_2 : k ∈ L
      · rw [if_pos algebra_map_mem_2, if_pos (List.mem_cons_of_mem _ algebra_map_mem_2)]
      · rw [if_neg algebra_map_mem_2, if_neg]
        intro hk
        rcases List.mem_cons.mp hk with hk | hk
        · exact hjk hk.symm
        · exact algebra_map_mem_2 hk

theorem constant_coeff_of_transformed_series_lambda_action_and_filtration (w : Fin 4 → ℂ) (b : hermitian_complex_structure) :
    MvPowerSeries.constantCoeff (taylor_series_from_vectors Λ u w b) = MvPolynomial.aeval (Λ.teichmuller_product w) b := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff, MvPowerSeries.coeff_apply]
  simp only [taylor_series_from_vectors, taylor_coefficient_map, iterated_derivation_apply_taylor_shift_ideal_variety, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [foldr_trivial_composition]
  simp

theorem linear_coeff_of_transformed_series (w : Fin 4 → ℂ) (b : hermitian_complex_structure) (k : Fin m) :
    MvPowerSeries.coeff (Finsupp.single k 1) (taylor_series_from_vectors Λ u w b) =
      MvPolynomial.aeval (Λ.teichmuller_product w) (Λ.adjugate_times_eval (u k) b) := by
  rw [MvPowerSeries.coeff_apply]
  simp only [taylor_series_from_vectors, taylor_coefficient_map, iterated_derivation_apply_taylor_shift_ideal_variety, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [foldr_single_exponent_evaluation Λ u k _ (List.nodup_finRange m), if_pos (List.mem_finRange k)]
  have : ∏ j : Fin m, (((Finsupp.single k 1 : Fin m →₀ ℕ) j).factorial : ℂ) = 1 := by
    refine Finset.prod_eq_one fun j _ => ?_
    rw [Finsupp.single_apply]
    split_ifs <;> simp
  rw [this, inv_one, one_mul]

theorem transformed_series_multiplicativity (w : Fin 4 → ℂ) (a b : hermitian_complex_structure) (c : ℕ) :
    taylor_series_from_vectors Λ u w (a * b ^ c) = taylor_series_from_vectors Λ u w a * taylor_series_from_vectors Λ u w b ^ c := by
  show iterated_derivations.ring_hom_to_power_series _ _ (a * b ^ c) =
    iterated_derivations.ring_hom_to_power_series _ _ a * iterated_derivations.ring_hom_to_power_series _ _ b ^ c
  rw [map_mul, map_pow]

end Exp

section Points

variable {l : ℂ} (Λ : lattice_relation_data l)

theorem castAdd_evaluation (z : Fin 4 → ℂ) (i : Fin 4) : Λ.teichmuller_product z (Fin.castAdd 4 i) = Λ.shifted_weierstrass_p_weierstrass_height_lattice i (z i) := by
  unfold lattice_relation_data.teichmuller_product
  exact Fin.addCases_left _

theorem sigma_shift_index_eq (z : Fin 4 → ℂ) (i : Fin 4) : Λ.teichmuller_product z (Fin.natAdd 4 i) = Λ.half_derivative_weierstrass_p i (z i) := by
  unfold lattice_relation_data.teichmuller_product
  exact Fin.addCases_right _

theorem sigma_periodic_in_lattice (i : Fin 4) (x t : ℂ) (ht : t ∈ (Λ.main_existence_theorem_homogeneous_approximation_4 i).lattice) :
    Λ.shifted_weierstrass_p_weierstrass_height_lattice i (x + t) = Λ.shifted_weierstrass_p_weierstrass_height_lattice i x := by
  simp only [lattice_relation_data.shifted_weierstrass_p_weierstrass_height_lattice]
  rw [PeriodPair.weierstrassP_add_coe (Λ.main_existence_theorem_homogeneous_approximation_4 i) x ⟨t, ht⟩]

theorem weierstrass_p_equal_implies_lattice (hinj : injectivity_on_nonlattice) (L : PeriodPair) (a b : ℂ) (ha : a ∉ L.lattice) (hb : b ∉ L.lattice)
    (hab : PeriodPair.weierstrassP L a = PeriodPair.weierstrassP L b) :
    a - b ∈ L.lattice ∨ a + b ∈ L.lattice := by
  have h1 := L.derivWeierstrassP_sq a ha
  have h2 := L.derivWeierstrassP_sq b hb
  rw [hab] at h1
  have : (PeriodPair.derivWeierstrassP L a - PeriodPair.derivWeierstrassP L b) *
      (PeriodPair.derivWeierstrassP L a + PeriodPair.derivWeierstrassP L b) = 0 := by
    linear_combination h1 - h2
  rcases mul_eq_zero.mp this with h | h
  · exact Or.inl (hinj L a b ha hb hab (by linear_combination h))
  · right
    have hnb : -b ∉ L.lattice := fun hh => hb (by simpa using L.lattice.neg_mem hh)
    have := hinj L a (-b) ha hnb (by rw [L.weierstrassP_neg]; exact hab)
      (by rw [L.derivWeierstrassP_neg]; linear_combination h)
    simpa using this

def prefix_filter_set (v γ p1 : Fin 4 → ℂ) (Γ : Finset (Fin 4 → ℂ)) (i : Fin 4) : Finset ℂ :=
  insert (-v i) (insert (γ i + p1 i)
    (Γ.image (fun g => γ i - g i) ∪ Γ.image (fun g => 2 * p1 i + γ i + g i)))

variable (p : Ideal hermitian_complex_structure) {J : Finset (Fin 4)} (h : IsCompl (recurrence_seq J) (Stab Λ p))
  (Γ : Finset (Fin 4 → ℂ)) (p1 γ la : Fin 4 → ℂ)

theorem offset_implies_lattice_membership (hV0 : ∀ (i : Fin 4) (c : ℂ), a2_2 i - MvPolynomial.C c ∈ p → ∀ w ∈ Stab Λ p, w i = 0)
    (hΓ : ∀ g ∈ Γ, ∃ la ∈ Λ.relation_module, proj h la = g) (hG : field_data Λ p J Γ p1) (hla : la ∈ Λ.relation_module)
    (hγ : proj h la = γ) (i : Fin 4) (t : ℂ) (ht : t ∈ prefix_filter_set (la - γ) γ p1 Γ i)
    (hφ : a2_2 i - MvPolynomial.C (Λ.shifted_weierstrass_p_weierstrass_height_lattice i t) ∈ p) : t ∈ (Λ.main_existence_theorem_homogeneous_approximation_4 i).lattice := by
  have hw := hV0 i _ hφ
  have h_det_bound : ∀ g ∈ Γ, g i ∈ (Λ.main_existence_theorem_homogeneous_approximation_4 i).lattice := by
    intro g hg
    obtain ⟨la', h_le_result, rfl⟩ := hΓ g hg
    have h0 := hw _ (proj_decomposition h la').2
    rw [Pi.sub_apply, sub_eq_zero] at h0
    rw [← h0]
    exact h_le_result i (Set.mem_univ i)
  have cons_le_sum_pairs : (la - γ) i = 0 := hw _ (by rw [← hγ]; exact (proj_decomposition h la).2)
  have h_gamma_in_lattice : γ i ∈ (Λ.main_existence_theorem_homogeneous_approximation_4 i).lattice := by
    rw [Pi.sub_apply, sub_eq_zero] at cons_le_sum_pairs
    rw [← cons_le_sum_pairs]
    exact hla i (Set.mem_univ i)
  have hp1 : i ∉ J → p1 i = 0 := fun hi => hG.1 i hi
  simp only [prefix_filter_set, Finset.mem_insert, Finset.mem_union, Finset.mem_image] at ht
  rcases ht with rfl | rfl | ⟨g, hg, rfl⟩ | ⟨g, hg, rfl⟩
  · rw [cons_le_sum_pairs, neg_zero]
    exact (Λ.main_existence_theorem_homogeneous_approximation_4 i).lattice.zero_mem
  · by_cases hi : i ∈ J
    · exfalso
      apply ((hG.2 i hi).2 _ hφ).2.1
      rw [add_comm, sigma_periodic_in_lattice Λ i _ _ h_gamma_in_lattice]
    · rw [hp1 hi, add_zero]
      exact h_gamma_in_lattice
  · exact (Λ.main_existence_theorem_homogeneous_approximation_4 i).lattice.sub_mem h_gamma_in_lattice (h_det_bound g hg)
  · by_cases hi : i ∈ J
    · exfalso
      apply ((hG.2 i hi).2 _ hφ).2.2
      rw [add_assoc, sigma_periodic_in_lattice Λ i _ _ ((Λ.main_existence_theorem_homogeneous_approximation_4 i).lattice.add_mem h_gamma_in_lattice (h_det_bound g hg))]
    · rw [hp1 hi, mul_zero, zero_add]
      exact (Λ.main_existence_theorem_homogeneous_approximation_4 i).lattice.add_mem h_gamma_in_lattice (h_det_bound g hg)

open Classical in
def factorization_into_roots (i : Fin 4) (t : ℂ) : hermitian_complex_structure :=
  if a2_2 i - MvPolynomial.C (Λ.shifted_weierstrass_p_weierstrass_height_lattice i t) ∈ p then 1 else a2_2 i - MvPolynomial.C (Λ.shifted_weierstrass_p_weierstrass_height_lattice i t)

def eisenstein_e2 : hermitian_complex_structure := ∏ i : Fin 4, ∏ t ∈ prefix_filter_set (la - γ) γ p1 Γ i, factorization_into_roots Λ p i t

theorem nonvanishing_product_not_in_ideal [p.IsPrime] : eisenstein_e2 Λ p Γ p1 γ la ∉ p := by
  intro hmem
  obtain ⟨i, _, hi⟩ := (Ideal.IsPrime.prod_mem_iff).mp hmem
  obtain ⟨t, _, ht⟩ := (Ideal.IsPrime.prod_mem_iff).mp hi
  unfold factorization_into_roots at ht
  split_ifs at ht with h1
  · exact (Ideal.IsPrime.ne_top ‹_›) ((Ideal.eq_top_iff_one _).mpr ht)
  · exact h1 ht

theorem exists_close_index (hV0 : ∀ (i : Fin 4) (c : ℂ), a2_2 i - MvPolynomial.C c ∈ p → ∀ w ∈ Stab Λ p, w i = 0)
    (hΓ : ∀ g ∈ Γ, ∃ la ∈ Λ.relation_module, proj h la = g) (hG : field_data Λ p J Γ p1) (hla : la ∈ Λ.relation_module)
    (hγ : proj h la = γ) (P : Fin 8 → ℂ) (hP : MvPolynomial.aeval P (eisenstein_e2 Λ p Γ p1 γ la) ≠ 0)
    (z' : Fin 4 → ℂ) (hz' : ∀ i, z' i ∉ (Λ.main_existence_theorem_homogeneous_approximation_4 i).lattice)
    (hx : ∀ i, Λ.shifted_weierstrass_p_weierstrass_height_lattice i (z' i) = P (Fin.castAdd 4 i)) :
    ∀ i, ∀ t ∈ prefix_filter_set (la - γ) γ p1 Γ i, z' i - t ∉ (Λ.main_existence_theorem_homogeneous_approximation_4 i).lattice := by
  intro i t ht hmem
  unfold eisenstein_e2 at hP
  rw [map_prod] at hP
  have h1 := (Finset.prod_ne_zero_iff.mp hP) i (Finset.mem_univ i)
  rw [map_prod] at h1
  have h2 := (Finset.prod_ne_zero_iff.mp h1) t ht
  unfold factorization_into_roots at h2
  split_ifs at h2 with hφ
  · have h_intro_46 := offset_implies_lattice_membership Λ p h Γ p1 γ la hV0 hΓ hG hla hγ i t ht hφ
    apply hz' i
    have := (Λ.main_existence_theorem_homogeneous_approximation_4 i).lattice.add_mem hmem h_intro_46
    rwa [sub_add_cancel] at this
  · apply h2
    have e1 : Λ.shifted_weierstrass_p_weierstrass_height_lattice i (z' i) = Λ.shifted_weierstrass_p_weierstrass_height_lattice i t := by
      have := sigma_periodic_in_lattice Λ i t _ hmem
      rwa [add_sub_cancel] at this
    simp [a2_2, ← hx i, e1]

theorem lift (hon : surjectivity_onto_weierstrass_curve) (h_base_ideal_le_p : base_ideal Λ ≤ p) (P : Fin 8 → ℂ)
    (hP : P ∈ MvPolynomial.zeroLocus ℂ p) :
    ∃ z' : Fin 4 → ℂ, (∀ i, z' i ∉ (Λ.main_existence_theorem_homogeneous_approximation_4 i).lattice) ∧ Λ.teichmuller_product z' = P := by
  have key : ∀ i : Fin 4, ∃ z : ℂ, z ∉ (Λ.main_existence_theorem_homogeneous_approximation_4 i).lattice ∧
      PeriodPair.weierstrassP (Λ.main_existence_theorem_homogeneous_approximation_4 i) z = P (Fin.castAdd 4 i) + a_le_t_minus_invR_times_J_t_eq_one l / 3 ∧
      PeriodPair.derivWeierstrassP (Λ.main_existence_theorem_homogeneous_approximation_4 i) z = 2 * P (Fin.natAdd 4 i) := by
    intro i
    have hc := (MvPolynomial.mem_zeroLocus_iff.mp hP) _ (h_base_ideal_le_p (Ideal.subset_span ⟨i, rfl⟩))
    simp only [map_sub, map_pow, map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C,
      AlgHom.commutes, x_var_high, a2_2, MvPolynomial.aeval_X, lattice_relation_data.fourier_coefficient, shifted_weierstrass_polynomial, Algebra.algebraMap_self,
      RingHom.id_apply] at hc
    exact hon (Λ.main_existence_theorem_homogeneous_approximation_4 i) _ _ (by linear_combination 4 * hc)
  choose z' hz' using key
  refine ⟨z', fun i => (hz' i).1, ?_⟩
  funext k
  refine Fin.addCases (m := 4) (n := 4) (fun i => ?_) (fun i => ?_) k
  · rw [castAdd_evaluation]
    simp only [lattice_relation_data.shifted_weierstrass_p_weierstrass_height_lattice, (hz' i).2.1]
    ring
  · rw [sigma_shift_index_eq]
    simp only [lattice_relation_data.half_derivative_weierstrass_p, (hz' i).2.2]
    ring

theorem lattice_sum_membership {L : PeriodPair} {y x : ℂ} (hx : x ∈ L.lattice) (hy : y + x ∉ L.lattice) :
    y ∉ L.lattice := fun h => hy (L.lattice.add_mem h hx)

theorem morphism_group (h_stability_2 : stability_closure) (hinj : injectivity_on_nonlattice) (hon : surjectivity_onto_weierstrass_curve)
    (hV0 : ∀ (i : Fin 4) (c : ℂ), a2_2 i - MvPolynomial.C c ∈ p → ∀ w ∈ Stab Λ p, w i = 0)
    (hΓ : ∀ g ∈ Γ, ∃ la ∈ Λ.relation_module, proj h la = g) (hG : field_data Λ p J Γ p1) (h_base_ideal_le_p : base_ideal Λ ≤ p)
    (hla : la ∈ Λ.relation_module) (hγ : proj h la = γ) (P : Fin 8 → ℂ)
    (hP : P ∈ MvPolynomial.zeroLocus ℂ p) (coroot_commutes_with_other_e : MvPolynomial.aeval P (eisenstein_e2 Λ p Γ p1 γ la) ≠ 0) :
    ∃ z, good_sequence_properties Λ p J Γ p1 z ∧ Λ.teichmuller_product (z + γ) = P := by
  obtain ⟨z', lift_exists_2, hψ⟩ := lift Λ p hon h_base_ideal_le_p P hP
  have hx : ∀ i, Λ.shifted_weierstrass_p_weierstrass_height_lattice i (z' i) = P (Fin.castAdd 4 i) := fun i => by rw [← hψ, castAdd_evaluation]
  have hav := exists_close_index Λ p h Γ p1 γ la hV0 hΓ hG hla hγ P coroot_commutes_with_other_e z' lift_exists_2 hx
  have h_v_exists : la - γ ∈ Stab Λ p := by rw [← hγ]; exact (proj_decomposition h la).2
  have la_in_lattice : ∀ i, la i ∈ (Λ.main_existence_theorem_homogeneous_approximation_4 i).lattice := fun i => hla i (Set.mem_univ i)
  have m1 : ∀ i, -(la - γ) i ∈ prefix_filter_set (la - γ) γ p1 Γ i := fun i => Finset.mem_insert_self _ _
  have rho_inv_mul_eq_one : ∀ i, γ i + p1 i ∈ prefix_filter_set (la - γ) γ p1 Γ i :=
    fun i => Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have implication_chain_14 : ∀ i, ∀ g ∈ Γ, γ i - g i ∈ prefix_filter_set (la - γ) γ p1 Γ i := fun i g hg =>
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hg)))
  have galois_division_valuation : ∀ i, ∀ g ∈ Γ, 2 * p1 i + γ i + g i ∈ prefix_filter_set (la - γ) γ p1 Γ i := fun i g hg =>
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_image_of_mem (fun g => 2 * p1 i + γ i + g i) hg)))
  have nonlattice_tuple_shift : nonlattice_tuple Λ (z' + (la - γ)) := by
    intro i hi
    apply hav i _ (m1 i)
    have : z' i - -(la - γ) i = (z' + (la - γ)) i := by simp only [Pi.add_apply, Pi.sub_apply]; ring
    rw [this]
    exact hi
  have z_definable : z' ∈ variety_of_ideal Λ p := ⟨lift_exists_2, fun b hb => by
    rw [hψ]
    exact (MvPolynomial.mem_zeroLocus_iff.mp hP) b hb⟩
  have evaluation_degree_bound_weighted_homogeneity_evaluation_integral := h_stability_2 l Λ p z' (la - γ) z_definable h_v_exists nonlattice_tuple_shift
  have int_mv_polynomial_eval : z' - γ = (z' + (la - γ)) + -la := by abel
  have hfz : nonlattice_tuple Λ (z' - γ) := by
    intro i hi
    apply nonlattice_tuple_shift i
    have : (z' + (la - γ)) i = (z' - γ) i + la i := by simp only [Pi.add_apply, Pi.sub_apply]; ring
    rw [this]
    exact (Λ.main_existence_theorem_homogeneous_approximation_4 i).lattice.add_mem hi (la_in_lattice i)
  have hfp : nonlattice_tuple Λ (z' - γ - p1) := by
    intro i hi
    apply hav i _ (rho_inv_mul_eq_one i)
    have : (z' - γ - p1) i = z' i - (γ i + p1 i) := by simp only [Pi.sub_apply]; ring
    rwa [this] at hi
  refine ⟨z' - γ, ⟨⟨hfz, fun b hb => ?_⟩, hfp, fun g hg => ⟨?_, fun i hi heq => ?_⟩⟩, by rw [sub_add_cancel]; exact hψ⟩
  · rw [int_mv_polynomial_eval, periodic_mod_lattice Λ _ _ (Λ.relation_module.neg_mem hla)]
    exact evaluation_degree_bound_weighted_homogeneity_evaluation_integral.2 b hb
  · intro i hi
    apply hav i _ (implication_chain_14 i g hg)
    have : (z' - γ + g) i = z' i - (γ i - g i) := by simp only [Pi.add_apply, Pi.sub_apply]; ring
    rwa [this] at hi
  · have ha : (z' - γ) i - p1 i ∉ (Λ.main_existence_theorem_homogeneous_approximation_4 i).lattice := by
      have := hfp i
      simpa only [Pi.sub_apply] using this
    have hb : p1 i + g i ∉ (Λ.main_existence_theorem_homogeneous_approximation_4 i).lattice := by
      intro hb
      apply (hG.2 i hi).1 g hg
      rw [two_mul]
      exact (Λ.main_existence_theorem_homogeneous_approximation_4 i).lattice.add_mem hb hb
    have hw : PeriodPair.weierstrassP (Λ.main_existence_theorem_homogeneous_approximation_4 i) ((z' - γ) i - p1 i) =
        PeriodPair.weierstrassP (Λ.main_existence_theorem_homogeneous_approximation_4 i) (p1 i + g i) := by
      simp only [lattice_relation_data.shifted_weierstrass_p_weierstrass_height_lattice] at heq
      linear_combination -heq
    rcases weierstrass_p_equal_implies_lattice hinj (Λ.main_existence_theorem_homogeneous_approximation_4 i) _ _ ha hb hw with h1 | h1
    · apply hav i _ (galois_division_valuation i g hg)
      have : (z' - γ) i - p1 i - (p1 i + g i) = z' i - (2 * p1 i + γ i + g i) := by
        simp only [Pi.sub_apply]; ring
      rwa [this] at h1
    · apply hav i _ (implication_chain_14 i g hg)
      have : (z' - γ) i - p1 i + (p1 i + g i) = z' i - (γ i - g i) := by
        simp only [Pi.sub_apply]; ring
      rwa [this] at h1

theorem ideal_membership_via_sigma (h_stability_2 : stability_closure) (hinj : injectivity_on_nonlattice) (hon : surjectivity_onto_weierstrass_curve) [hp : p.IsPrime]
    (hV0 : ∀ (i : Fin 4) (c : ℂ), a2_2 i - MvPolynomial.C c ∈ p → ∀ w ∈ Stab Λ p, w i = 0)
    (hΓ : ∀ g ∈ Γ, ∃ la ∈ Λ.relation_module, proj h la = g) (hG : field_data Λ p J Γ p1) (h_base_ideal_le_p : base_ideal Λ ≤ p)
    (hla : la ∈ Λ.relation_module) (hγ : proj h la = γ) (e : hermitian_complex_structure) (he : e ∉ p) (q : hermitian_complex_structure)
    (hq : ∀ z, good_sequence_properties Λ p J Γ p1 z → MvPolynomial.aeval (Λ.teichmuller_product (z + γ)) e ≠ 0 →
      MvPolynomial.aeval (Λ.teichmuller_product (z + γ)) q = 0) : q ∈ p := by
  have hmem : e * eisenstein_e2 Λ p Γ p1 γ la * q ∈
      MvPolynomial.vanishingIdeal ℂ (MvPolynomial.zeroLocus ℂ p) := by
    rw [MvPolynomial.mem_vanishingIdeal_iff]
    intro P hP
    rw [map_mul, map_mul]
    by_cases h1 : MvPolynomial.aeval P (eisenstein_e2 Λ p Γ p1 γ la) = 0
    · rw [h1, mul_zero, zero_mul]
    obtain ⟨z, hz, rfl⟩ := morphism_group Λ p h Γ p1 γ la h_stability_2 hinj hon hV0 hΓ hG h_base_ideal_le_p hla hγ P hP h1
    by_cases h2 : MvPolynomial.aeval (Λ.teichmuller_product (z + γ)) e = 0
    · rw [h2, zero_mul, zero_mul]
    · rw [hq z hz h2, mul_zero]
  rw [MvPolynomial.vanishingIdeal_zeroLocus_eq_radical, hp.radical] at hmem
  rcases hp.mem_or_mem hmem with h1 | h1
  · rcases hp.mem_or_mem h1 with h2 | h2
    · exact absurd h2 he
    · exact absurd h2 (nonvanishing_product_not_in_ideal Λ p Γ p1 γ la)
  · exact h1

theorem linear_map_distributes {m : ℕ} (cc : Fin m → ℂ) (u : Fin m → Fin 4 → ℂ) (b : hermitian_complex_structure) (s : Finset (Fin m)) :
    Λ.adjugate_times_eval (∑ j ∈ s, cc j • u j) b = ∑ j ∈ s, cc j • Λ.adjugate_times_eval (u j) b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Z.map_preserves_zero_taylor_shift_ideal_variety]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Z.det_divisible_add, Derivation.add_apply, Z.row_det_smul_homogeneity,
      Derivation.smul_apply, ih]

end Points

end

end elliptic_torsion_conjecture.weierstrass_period_bounds.lambda_action_and_filtration

namespace elliptic_torsion_conjecture.weierstrass_period_bounds

open elliptic_torsion_conjecture.weierstrass_period_bounds.Z elliptic_torsion_conjecture.weierstrass_period_bounds.lambda_action_and_filtration

theorem ideal_power_comparison_via_taylor_shifts : Z.ideal_power_comparison := by
  intro hon hinj l Λ F n c p e J h Γ p1 m u hprime h_base_ideal_le_p h_intro_var_80 he hep _ hm hu hli hΓ hG γ h_gamma_prop k
  classical
  obtain ⟨la, hla, hγ⟩ := hΓ γ h_gamma_prop
  have hV0 := Z_property hinj l Λ p hprime h_base_ideal_le_p
  have hc : 1 ≤ c := by
    by_contra hc0
    have h_c0_ne_zero : c = 0 := by omega
    subst h_c0_ne_zero
    apply he
    apply h_intro_var_80
    apply hep
    rw [pow_zero, Ideal.one_eq_top, Ideal.mul_top]
    exact Ideal.mem_span_singleton_self e
  have K := ideal_membership_via_sigma Λ p h Γ p1 γ la main_result_part_two_weierstrass_period_bounds hinj hon hV0 hΓ hG h_base_ideal_le_p hla hγ e he
  let good_sequence_set : Set (Fin m → ℂ) := {x | ∃ b z, b ∈ p ∧ good_sequence_properties Λ p J Γ p1 z ∧
    MvPolynomial.aeval (Λ.teichmuller_product (z + γ)) e ≠ 0 ∧
    x = fun j => MvPolynomial.aeval (Λ.teichmuller_product (z + γ)) (Λ.adjugate_times_eval (u j) b)}
  have h_deformation : Submodule.span ℂ good_sequence_set = ⊤ := by
    by_contra kernel_nonzero
    obtain ⟨f, rational_in_zmultiples_implies_zero, h_map_eval_commute⟩ :=
      Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.mpr kernel_nonzero) inferInstance
    let cc : Fin m → ℂ := fun i => f (fun j => if i = j then 1 else 0)
    have sum_in_recurrence : (∑ j, cc j • u j) ∈ recurrence_seq J :=
      Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hu j)
    have h_sum_in_stab : (∑ j, cc j • u j) ∈ Stab Λ p := by
      intro b hb
      refine K _ fun z hz hz_mem => ?_
      have hx : (fun j => MvPolynomial.aeval (Λ.teichmuller_product (z + γ)) (Λ.adjugate_times_eval (u j) b)) ∈ good_sequence_set :=
        ⟨b, z, hb, hz, hz_mem, rfl⟩
      have hfx : f (fun j => MvPolynomial.aeval (Λ.teichmuller_product (z + γ)) (Λ.adjugate_times_eval (u j) b)) = 0 := by
        have := Submodule.mem_map_of_mem (f := f) (Submodule.subset_span hx)
        rw [h_map_eval_commute] at this
        exact (Submodule.mem_bot _).mp this
      rw [LinearMap.pi_apply_eq_sum_univ] at hfx
      rw [linear_map_distributes, map_sum]
      rw [← hfx]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, smul_eq_mul, smul_eq_mul, mul_comm]
    have h_sum_eq_zero_2 : (∑ j, cc j • u j) = 0 :=
      Submodule.disjoint_def.mp h.disjoint _ sum_in_recurrence h_sum_in_stab
    have hcc : ∀ j, cc j = 0 := Fintype.linearIndependent_iff.mp hli cc h_sum_eq_zero_2
    apply rational_in_zmultiples_implies_zero
    refine LinearMap.ext fun x => ?_
    rw [LinearMap.pi_apply_eq_sum_univ, LinearMap.zero_apply]
    exact Finset.sum_eq_zero fun j _ => by rw [show f _ = cc j from rfl, hcc j, smul_zero]
  obtain ⟨B, hBS, h_bound_19, lin_indep_b⟩ := exists_linearIndependent ℂ good_sequence_set
  have : Finite B := lin_indep_b.finite
  haveI : Fintype B := Fintype.ofFinite B
  have hcard : Fintype.card B ≤ 4 := by
    have h1 : Fintype.card B ≤ m := by
      have := lin_indep_b.fintype_card_le_finrank
      rw [Module.finrank_fin_fun] at this
      convert this using 1
    have h2 : J.card ≤ 4 := by simpa using Finset.card_le_univ J
    omega
  choose local_pairing_log off_diagonal_block h_place_height_2 z_decomposition hz_mem hxe using fun x : B => hBS x.2
  let hh : B → MvPowerSeries (Fin m) ℂ := fun x => taylor_series_from_vectors Λ u (off_diagonal_block x + γ) (local_pairing_log x)
  have height_bound_with_discriminant_height_and_lattice_definitions : ∀ x, MvPowerSeries.constantCoeff (hh x) = 0 := by
    intro x
    rw [constant_coeff_of_transformed_series_lambda_action_and_filtration]
    have := aeval_vanishes_on_ideal_after_shift Λ main_result_part_two_weierstrass_period_bounds p h (off_diagonal_block x) la hla (z_decomposition x).1
      (by rw [hγ]; exact ((z_decomposition x).2.2 γ h_gamma_prop).1) (local_pairing_log x) (h_place_height_2 x)
    rwa [hγ] at this
  let H : Ideal (MvPowerSeries (Fin m) ℂ) := Ideal.span (Set.range hh)
  have h2 : nonconstant_ideal m ≤ H ⊔ nonconstant_ideal m ^ 2 := by
    intro f hf
    obtain ⟨q, rfl, _⟩ := graded_decompose_map f hf
    refine Ideal.sum_mem _ fun j _ => Ideal.mul_mem_right _ _ ?_
    have h_e_s_in_j : (fun j' => if j = j' then (1 : ℂ) else 0) ∈ Submodule.span ℂ (Set.range (Subtype.val : B → Fin m → ℂ)) := by
      rw [Subtype.range_coe, h_bound_19, h_deformation]
      trivial
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp h_e_s_in_j
    have hg : (∑ x, a x • hh x) ∈ H :=
      Ideal.sum_mem _ fun x _ => Submodule.smul_of_tower_mem _ _ (Ideal.subset_span ⟨x, rfl⟩)
    have hr : MvPowerSeries.X j - ∑ x, a x • hh x ∈ nonconstant_ideal m ^ 2 := by
      refine zero_linear_coeff_implies_square _ ?_ fun k' => ?_
      · show MvPowerSeries.constantCoeff _ = 0
        rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, map_sub, map_sum]
        simp only [MvPowerSeries.coeff_smul, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, height_bound_with_discriminant_height_and_lattice_definitions,
          MvPowerSeries.constantCoeff_X, mul_zero, Finset.sum_const_zero, sub_zero]
      · rw [map_sub, map_sum]
        have e1 : ∀ x : B, MvPowerSeries.coeff (Finsupp.single k' 1) (a x • hh x) =
            a x * (x : Fin m → ℂ) k' := by
          intro x
          rw [map_smul, linear_coeff_of_transformed_series, smul_eq_mul, hxe x]
        rw [Finset.sum_congr rfl fun x _ => e1 x]
        have e2 := congrFun ha k'
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at e2
        rw [e2, MvPowerSeries.X_def, MvPowerSeries.coeff_monomial]
        by_cases hjk : j = k'
        · subst hjk; simp
        · rw [if_neg (fun e => hjk (Finsupp.single_left_injective one_ne_zero e).symm), if_neg hjk,
            sub_zero]
    have := Submodule.add_mem_sup hg hr
    rwa [add_sub_cancel] at this
  have hk := ideal_power_bound_lambda_action_and_filtration H h2 k
  have hgen : Ideal.span (Set.range fun x => hh x ^ c) ≤ ideal_from_taylor_shifts Λ F n p J Γ p1 u γ := by
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨x, rfl⟩
    have hmem : taylor_series_from_vectors Λ u (off_diagonal_block x + γ) (e * local_pairing_log x ^ c) ∈ ideal_from_taylor_shifts Λ F n p J Γ p1 u γ :=
      Ideal.subset_span ⟨off_diagonal_block x, e * local_pairing_log x ^ c, z_decomposition x,
        hep (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self e) (Ideal.pow_mem_pow (h_place_height_2 x) c)),
        rfl⟩
    rw [transformed_series_multiplicativity] at hmem
    have hu' : IsUnit (taylor_series_from_vectors Λ u (off_diagonal_block x + γ) e) := by
      rw [MvPowerSeries.isUnit_iff_constantCoeff, constant_coeff_of_transformed_series_lambda_action_and_filtration]
      exact Ne.isUnit (hz_mem x)
    exact (Ideal.unit_mul_mem_iff_mem _ hu').mp hmem
  calc nonconstant_ideal m ^ (4 * c) ≤ (H ⊔ nonconstant_ideal m ^ k) ^ (4 * c) := Ideal.pow_right_mono hk _
    _ ≤ H ^ (4 * c) ⊔ nonconstant_ideal m ^ k := sup_ideal_power_bound H _ (4 * c) (by omega)
    _ ≤ Ideal.span (Set.range fun x => hh x ^ c) ⊔ nonconstant_ideal m ^ k := by
      refine sup_le_sup_right (span_power_le_span_powers hh c (4 * c) hc ?_) _
      have : Fintype.card B * (c - 1) ≤ 4 * (c - 1) := Nat.mul_le_mul_right _ hcard
      omega
    _ ≤ ideal_from_taylor_shifts Λ F n p J Γ p1 u γ ⊔ nonconstant_ideal m ^ k := sup_le_sup_right hgen _

end elliptic_torsion_conjecture.weierstrass_period_bounds
