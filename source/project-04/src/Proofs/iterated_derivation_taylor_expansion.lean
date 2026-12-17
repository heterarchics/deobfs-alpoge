import Mathlib
import Proofs.iterated_derivations
import Proofs.weierstrass_lambert_series
import Proofs.weierstrass_p_lattice_2
import Proofs.weierstrass_p_analytic

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture.weierstrass_period_bounds.iterated_derivations_taylor_expansion

open elliptic_torsion_conjecture.weierstrass_period_bounds elliptic_torsion_conjecture.weierstrass_period_bounds.Z

noncomputable section

section Gen

variable {B B' : Type} [CommRing B] [Algebra ℂ B] [CommRing B'] [Algebra ℂ B']

theorem iterated_derivation_commutes_with_ring_hom {n : ℕ} (δ : Fin n → Derivation ℂ B B) (δ' : Fin n → Derivation ℂ B' B')
    (φ : B' → B) (h : ∀ j b, φ (δ' j b) = δ j (φ b)) (μ : Fin n →₀ ℕ) (b : B') :
    iterated_derivation_apply_taylor_shift_ideal_variety δ μ (φ b) = φ (iterated_derivation_apply_taylor_shift_ideal_variety δ' μ b) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterated_derivations.multiderivation_succ_recursion, iterated_derivations.multiderivation_succ_recursion,
      ih (fun j => δ j.succ) (fun j => δ' j.succ) (fun j b => h j.succ b)]
    have hc : Function.Semiconj φ (δ' 0) (δ 0) := fun b => h 0 b
    exact ((hc.iterate_right (μ 0)) _).symm

theorem multi_derivation_single_index {n : ℕ} (δ : Fin n → Derivation ℂ B B)
    (hc : ∀ i j b, δ i (δ j b) = δ j (δ i b)) (μ : Fin n →₀ ℕ) (j : Fin n) (b : B) :
    iterated_derivation_apply_taylor_shift_ideal_variety δ (μ + Finsupp.single j 1) b = iterated_derivation_apply_taylor_shift_ideal_variety δ μ (δ j b) := by
  induction n with
  | zero => exact j.elim0
  | succ n ih =>
    rw [iterated_derivations.multiderivation_succ_recursion, iterated_derivations.multiderivation_succ_recursion]
    refine Fin.cases ?_ (fun j => ?_) j
    · have h1 : (μ + Finsupp.single 0 1).tail = μ.tail := by
        ext k
        simp [Finsupp.tail_apply, Finsupp.single_apply, (Fin.succ_ne_zero k).symm]
      have h2 : (μ + Finsupp.single (0 : Fin (n + 1)) 1 : Fin (n + 1) →₀ ℕ) 0 = μ 0 + 1 := by simp
      rw [h1, h2, Function.iterate_succ_apply,
        iterated_derivation_commutes_with_ring_hom (fun j => δ j.succ) (fun j => δ j.succ) (δ 0) (fun k b => hc 0 k.succ b)]
    · have h1 : (μ + Finsupp.single j.succ 1).tail = μ.tail + Finsupp.single j 1 := by
        ext k
        simp [Finsupp.tail_apply, Finsupp.single_apply, Fin.succ_inj]
      have h2 : (μ + Finsupp.single j.succ 1 : Fin (n + 1) →₀ ℕ) 0 = μ 0 := by
        simp [Finsupp.single_apply, (Fin.succ_ne_zero j).symm]
      rw [h1, h2, ih (fun j => δ j.succ) (fun a b c => hc a.succ b.succ c)]

theorem factorial_product_increment {n : ℕ} (μ : Fin n →₀ ℕ) (j : Fin n) :
    (∏ k, (((μ + Finsupp.single j 1 : Fin n →₀ ℕ) k).factorial : ℂ)) =
      ((μ j : ℂ) + 1) * ∏ k, ((μ k).factorial : ℂ) := by
  classical
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ (fun k => ((μ k).factorial : ℂ)) (Finset.mem_univ j)]
  have h_prod_bound : ∏ k ∈ Finset.univ.erase j, (((μ + Finsupp.single j 1 : Fin n →₀ ℕ) k).factorial : ℂ) =
      ∏ k ∈ Finset.univ.erase j, ((μ k).factorial : ℂ) := by
    refine Finset.prod_congr rfl fun k hk => ?_
    have hk' : k ≠ j := Finset.ne_of_mem_erase hk
    simp [Finsupp.single_apply, hk'.symm]
  rw [h_prod_bound]
  simp [Nat.factorial_succ]
  ring

theorem pderiv_of_formal_power_series_expansion {n : ℕ} (δ : Fin n → Derivation ℂ B B)
    (hc : ∀ i j b, δ i (δ j b) = δ j (δ i b)) (α : B →+* ℂ) (j : Fin n) (b : B) :
    MvPowerSeries.pderiv j (taylor_coefficient_map δ α b) = taylor_coefficient_map δ α (δ j b) := by
  ext μ
  rw [MvPowerSeries.coeff_pderiv]
  show taylor_coefficient_map δ α b (μ + Finsupp.single j 1 : Fin n →₀ ℕ) * ((μ j : ℂ) + 1) = taylor_coefficient_map δ α (δ j b) μ
  unfold taylor_coefficient_map
  rw [multi_derivation_single_index δ hc, factorial_product_increment]
  have h1 : ((μ j : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero _
  have h2 : (∏ k, ((μ k).factorial : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp

theorem iterate_commutes_with_map {X Y : Type} (f : X → Y) (g : X → X) (g' : Y → Y)
    (h : ∀ x, g' (f x) = f (g x)) (k : ℕ) (x : X) : g'^[k] (f x) = f (g^[k] x) := by
  have hc : Function.Semiconj f g g' := fun x => (h x).symm
  exact ((hc.iterate_right k) x).symm

theorem constant_coeff_of_formal_expansion {n : ℕ} (δ : Fin n → Derivation ℂ B B) (α : B →+* ℂ) (b : B) :
    MvPowerSeries.constantCoeff (taylor_coefficient_map δ α b) = α b := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  show taylor_coefficient_map δ α b 0 = α b
  unfold taylor_coefficient_map iterated_derivation_apply_taylor_shift_ideal_variety
  simp

theorem higher_derivations_vanish {n : ℕ} (δ : Fin n → Derivation ℂ B B) (g : B) (h : ∀ j, δ j g = 0)
    (μ : Fin n →₀ ℕ) : iterated_derivation_apply_taylor_shift_ideal_variety δ μ g = g ∨ iterated_derivation_apply_taylor_shift_ideal_variety δ μ g = 0 := by
  induction n with
  | zero => left; rfl
  | succ n ih =>
    rw [iterated_derivations.multiderivation_succ_recursion]
    have hz : ∀ k, (⇑(δ 0))^[k] (0 : B) = 0 := fun k => Function.iterate_fixed (map_zero _) k
    rcases ih (fun j => δ j.succ) (fun j => h j.succ) μ.tail with e | e <;> rw [e]
    · rcases Nat.eq_zero_or_pos (μ 0) with h0 | h0
      · left; rw [h0]; rfl
      · right
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
        rw [hk, Function.iterate_succ_apply, h 0, hz]
    · right; exact hz _

theorem formal_expansion_vanishes_on_ker {n : ℕ} (δ : Fin n → Derivation ℂ B B) (α : B →+* ℂ) (g : B)
    (h : ∀ j, δ j g = 0) (hα : α g = 0) : taylor_coefficient_map δ α g = 0 := by
  ext μ
  show taylor_coefficient_map δ α g μ = 0
  unfold taylor_coefficient_map
  rcases higher_derivations_vanish δ g h μ with e | e <;> rw [e] <;> simp [hα]

theorem power_series_uniqueness_by_derivations {n : ℕ} {X : Type} (δ : Fin n → X → X) (f_power_series h_second_series : X → MvPowerSeries (Fin n) ℂ)
    (h1 : ∀ j b, MvPowerSeries.pderiv j (f_power_series b) = f_power_series (δ j b))
    (h2 : ∀ j b, MvPowerSeries.pderiv j (h_second_series b) = h_second_series (δ j b))
    (h0 : ∀ b, MvPowerSeries.constantCoeff (f_power_series b) = MvPowerSeries.constantCoeff (h_second_series b))
    (b : X) : f_power_series b = h_second_series b := by
  ext μ
  revert b
  refine Finsupp.induction μ ?_ ?_
  · intro b
    rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, h0]
  · intro a k f _ _ ih
    have key : ∀ t : ℕ, ∀ b, MvPowerSeries.coeff (Finsupp.single a t + f) (f_power_series b) =
        MvPowerSeries.coeff (Finsupp.single a t + f) (h_second_series b) := by
      intro t
      induction t with
      | zero => simpa using ih
      | succ t transitivity_chain =>
        intro b
        have e1 := congrArg (MvPowerSeries.coeff (Finsupp.single a t + f)) (h1 a b)
        have e2 := congrArg (MvPowerSeries.coeff (Finsupp.single a t + f)) (h2 a b)
        rw [MvPowerSeries.coeff_pderiv] at e1 e2
        have hs : Finsupp.single a t + f + Finsupp.single a 1 = Finsupp.single a (t + 1) + f := by
          rw [Finsupp.single_add]; abel
        rw [hs] at e1 e2
        have kernel_nonzero : (((Finsupp.single a t + f : Fin n →₀ ℕ) a : ℕ) : ℂ) + 1 ≠ 0 :=
          Nat.cast_add_one_ne_zero _
        have := e1.trans ((transitivity_chain (δ a b)).trans e2.symm)
        exact mul_right_cancel₀ kernel_nonzero this
    exact key k

end Gen

section Res

variable {k : ℕ}

def drop_first_variable (f : MvPowerSeries (Fin (k + 1)) ℂ) : MvPowerSeries (Fin k) ℂ :=
  fun μ => MvPowerSeries.coeff (Finsupp.cons 0 μ) f

def drop_first_variable_ring_hom (k : ℕ) : MvPowerSeries (Fin (k + 1)) ℂ →+* MvPowerSeries (Fin k) ℂ where
  toFun f := drop_first_variable f
  map_one' := by
    ext μ
    show MvPowerSeries.coeff (Finsupp.cons 0 μ) 1 = MvPowerSeries.coeff μ 1
    rw [MvPowerSeries.coeff_one, MvPowerSeries.coeff_one]
    have : (Finsupp.cons 0 μ = 0) ↔ μ = 0 := by
      constructor
      · intro h
        ext i
        have := congrArg (fun s => s i.succ) h
        simpa [Finsupp.cons_succ] using this
      · intro h; rw [h, Finsupp.cons_zero_zero]
    simp only [this]
  map_mul' := by
    intro f g
    ext μ
    show MvPowerSeries.coeff (Finsupp.cons 0 μ) (f * g) = _
    rw [MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
    symm
    refine Finset.sum_nbij' (fun p => (Finsupp.cons 0 p.1, Finsupp.cons 0 p.2))
      (fun q => (q.1.tail, q.2.tail)) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      have hp' : p.1 + p.2 = μ := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
      rw [Finset.HasAntidiagonal.mem_antidiagonal, iterated_derivations.finsupp_cons_add, hp']
    · intro q hq
      have hq' : q.1 + q.2 = Finsupp.cons 0 μ := Finset.HasAntidiagonal.mem_antidiagonal.1 hq
      rw [Finset.HasAntidiagonal.mem_antidiagonal, ← iterated_derivations.finsupp_tail_add, hq',
        Finsupp.tail_cons]
    · intro p _
      simp [Finsupp.tail_cons]
    · intro q hq
      have hq' : q.1 + q.2 = Finsupp.cons 0 μ := Finset.HasAntidiagonal.mem_antidiagonal.1 hq
      have h0 : q.1 0 + q.2 0 = 0 := by
        have := congrArg (fun s => s 0) hq'
        simpa [Finsupp.cons_zero] using this
      have a0 : q.1 0 = 0 := by omega
      have index_three : q.2 0 = 0 := by omega
      ext1
      · show Finsupp.cons 0 q.1.tail = q.1
        rw [← a0, Finsupp.cons_tail]
      · show Finsupp.cons 0 q.2.tail = q.2
        rw [← index_three, Finsupp.cons_tail]
    · intro p _
      rfl
  map_zero' := by
    ext μ
    rfl
  map_add' := by
    intro f g
    ext μ
    show MvPowerSeries.coeff (Finsupp.cons 0 μ) (f + g) = _
    rw [map_add]
    rfl

theorem coeff_of_drop_first_variable (f : MvPowerSeries (Fin (k + 1)) ℂ) (μ : Fin k →₀ ℕ) :
    MvPowerSeries.coeff μ (drop_first_variable_ring_hom k f) = MvPowerSeries.coeff (Finsupp.cons 0 μ) f := rfl

end Res

end

end elliptic_torsion_conjecture.weierstrass_period_bounds.iterated_derivations_taylor_expansion

namespace elliptic_torsion_conjecture.weierstrass_period_bounds.iterated_derivations_taylor_expansion

open elliptic_torsion_conjecture.weierstrass_period_bounds elliptic_torsion_conjecture.weierstrass_period_bounds.Z MvPolynomial

noncomputable section

theorem fin8_decomposition (k : Fin 8) : (∃ i : Fin 4, k = Fin.castAdd 4 i) ∨ ∃ i : Fin 4, k = Fin.natAdd 4 i := by
  revert k; decide

theorem derivations_commute_on_polynomials {σ : Type} (D1 D2 : Derivation ℂ (MvPolynomial σ ℂ) (MvPolynomial σ ℂ))
    (h : ∀ k, D1 (D2 (X k)) = D2 (D1 (X k))) (p : MvPolynomial σ ℂ) : D1 (D2 p) = D2 (D1 p) := by
  have hz : ⁅D1, D2⁆ = 0 := MvPolynomial.derivation_ext fun k => by
    rw [Derivation.commutator_apply, h k, sub_self]; rfl
  have := congrArg (fun D : Derivation ℂ (MvPolynomial σ ℂ) (MvPolynomial σ ℂ) => D p) hz
  simp only [Derivation.commutator_apply] at this
  exact sub_eq_zero.mp this

theorem derivation_mul_two {A : Type} [CommRing A] [Algebra ℂ A] (D : Derivation ℂ A A) (p : A) :
    D (2 * p) = 2 * D p := by
  rw [two_mul, map_add, two_mul]

section derivation_pair_structure

variable {l : ℂ} (Λ : lattice_relation_data l)

def basis_derivation (i : Fin 4) : Derivation ℂ eighteen_var_poly_ring eighteen_var_poly_ring :=
  (2 * variable_inl_shifted i) • MvPolynomial.pderiv (Sum.inl (Fin.castAdd 4 i)) +
    (Polynomial.aeval (variable_inl i) (Polynomial.derivative (Λ.lattice_relation_polynomial_family i))) •
      MvPolynomial.pderiv (Sum.inl (Fin.natAdd 4 i))

def left_derivation (v : Fin 4 → ℂ) : Derivation ℂ eighteen_var_poly_ring eighteen_var_poly_ring := ∑ i, v i • basis_derivation Λ i

theorem left_derivation_on_x (v : Fin 4 → ℂ) (i : Fin 4) : left_derivation Λ v (variable_inl i) = v i • (2 * variable_inl_shifted i) := by
  simp only [left_derivation, basis_derivation, Fin.sum_univ_four, Derivation.add_apply, Derivation.smul_apply, variable_inl,
    MvPolynomial.pderiv_X]
  fin_cases i <;> simp [Fin.ext_iff, variable_inl_shifted]

theorem left_derivation_on_y (v : Fin 4 → ℂ) (i : Fin 4) :
    left_derivation Λ v (variable_inl_shifted i) = v i • Polynomial.aeval (variable_inl i) (Polynomial.derivative (Λ.lattice_relation_polynomial_family i)) := by
  simp only [left_derivation, basis_derivation, Fin.sum_univ_four, Derivation.add_apply, Derivation.smul_apply, variable_inl_shifted,
    MvPolynomial.pderiv_X]
  fin_cases i <;> simp [Fin.ext_iff, variable_inl]

theorem left_derivation_on_z_zero (v : Fin 4 → ℂ) (i : Fin 4) : left_derivation Λ v (variable_inr i) = 0 := by
  simp only [left_derivation, basis_derivation, Fin.sum_univ_four, Derivation.add_apply, Derivation.smul_apply, variable_inr,
    MvPolynomial.pderiv_X]
  simp

theorem left_derivation_on_w_zero (v : Fin 4 → ℂ) (i : Fin 4) : left_derivation Λ v (coefficient_inl i) = 0 := by
  simp only [left_derivation, basis_derivation, Fin.sum_univ_four, Derivation.add_apply, Derivation.smul_apply, coefficient_inl,
    MvPolynomial.pderiv_X]
  simp

theorem right_derivation_on_z (v : Fin 4 → ℂ) (i : Fin 4) : weighted_derivation_taylor_shift_ideal_variety Λ v (variable_inr i) = v i • (2 * coefficient_inl i) := by
  simp only [weighted_derivation_taylor_shift_ideal_variety, coordinate_derivation_taylor_shift_ideal_variety, Fin.sum_univ_four, Derivation.add_apply, Derivation.smul_apply, variable_inr,
    MvPolynomial.pderiv_X]
  fin_cases i <;> simp [Fin.ext_iff, coefficient_inl]

theorem right_derivation_on_w (v : Fin 4 → ℂ) (i : Fin 4) :
    weighted_derivation_taylor_shift_ideal_variety Λ v (coefficient_inl i) = v i • Polynomial.aeval (variable_inr i) (Polynomial.derivative (Λ.lattice_relation_polynomial_family i)) := by
  simp only [weighted_derivation_taylor_shift_ideal_variety, coordinate_derivation_taylor_shift_ideal_variety, Fin.sum_univ_four, Derivation.add_apply, Derivation.smul_apply, coefficient_inl,
    MvPolynomial.pderiv_X]
  fin_cases i <;> simp [Fin.ext_iff, variable_inr]

theorem right_derivation_on_x_zero (v : Fin 4 → ℂ) (i : Fin 4) : weighted_derivation_taylor_shift_ideal_variety Λ v (variable_inl i) = 0 := by
  simp only [weighted_derivation_taylor_shift_ideal_variety, coordinate_derivation_taylor_shift_ideal_variety, Fin.sum_univ_four, Derivation.add_apply, Derivation.smul_apply, variable_inl,
    MvPolynomial.pderiv_X]
  simp

theorem right_derivation_on_y_zero (v : Fin 4 → ℂ) (i : Fin 4) : weighted_derivation_taylor_shift_ideal_variety Λ v (variable_inl_shifted i) = 0 := by
  simp only [weighted_derivation_taylor_shift_ideal_variety, coordinate_derivation_taylor_shift_ideal_variety, Fin.sum_univ_four, Derivation.add_apply, Derivation.smul_apply, variable_inl_shifted,
    MvPolynomial.pderiv_X]
  simp

def derivation_action_property (D : Derivation ℂ eighteen_var_poly_ring eighteen_var_poly_ring) (c : Fin 4 ⊕ Fin 4 → ℂ) : Prop :=
  ∀ i, D (variable_inl i) = c (Sum.inl i) • (2 * variable_inl_shifted i) ∧
    D (variable_inl_shifted i) = c (Sum.inl i) • Polynomial.aeval (variable_inl i) (Polynomial.derivative (Λ.lattice_relation_polynomial_family i)) ∧
    D (variable_inr i) = c (Sum.inr i) • (2 * coefficient_inl i) ∧
    D (coefficient_inl i) = c (Sum.inr i) • Polynomial.aeval (variable_inr i) (Polynomial.derivative (Λ.lattice_relation_polynomial_family i))

theorem left_derivation_satisfies_property (v : Fin 4 → ℂ) : derivation_action_property Λ (left_derivation Λ v) (Sum.elim v 0) := fun i =>
  ⟨left_derivation_on_x Λ v i, left_derivation_on_y Λ v i, by rw [left_derivation_on_z_zero]; simp, by rw [left_derivation_on_w_zero]; simp⟩

theorem right_derivation_satisfies_property (v : Fin 4 → ℂ) : derivation_action_property Λ (weighted_derivation_taylor_shift_ideal_variety Λ v) (Sum.elim 0 v) := fun i =>
  ⟨by rw [right_derivation_on_x_zero]; simp, by rw [right_derivation_on_y_zero]; simp, right_derivation_on_z Λ v i, right_derivation_on_w Λ v i⟩

theorem left_right_derivation_commute {D1 D2 : Derivation ℂ eighteen_var_poly_ring eighteen_var_poly_ring} {c1 c2 : Fin 4 ⊕ Fin 4 → ℂ}
    (h1 : derivation_action_property Λ D1 c1) (h2 : derivation_action_property Λ D2 c2) (p : eighteen_var_poly_ring) : D1 (D2 p) = D2 (D1 p) := by
  refine derivations_commute_on_polynomials D1 D2 (fun k => ?_) p
  rcases k with k | k <;> rcases fin8_decomposition k with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · show D1 (D2 (variable_inl i)) = D2 (D1 (variable_inl i))
    rw [(h2 i).1, (h1 i).1, Derivation.map_smul, Derivation.map_smul, derivation_mul_two, derivation_mul_two, (h1 i).2.1, (h2 i).2.1]
    simp only [MvPolynomial.smul_eq_C_mul]; ring
  · show D1 (D2 (variable_inl_shifted i)) = D2 (D1 (variable_inl_shifted i))
    rw [(h2 i).2.1, (h1 i).2.1, Derivation.map_smul, Derivation.map_smul, Derivation.map_aeval, Derivation.map_aeval,
      (h1 i).1, (h2 i).1]
    simp only [MvPolynomial.smul_eq_C_mul]; ring
  · show D1 (D2 (variable_inr i)) = D2 (D1 (variable_inr i))
    rw [(h2 i).2.2.1, (h1 i).2.2.1, Derivation.map_smul, Derivation.map_smul, derivation_mul_two, derivation_mul_two, (h1 i).2.2.2,
      (h2 i).2.2.2]
    simp only [MvPolynomial.smul_eq_C_mul]; ring
  · show D1 (D2 (coefficient_inl i)) = D2 (D1 (coefficient_inl i))
    rw [(h2 i).2.2.2, (h1 i).2.2.2, Derivation.map_smul, Derivation.map_smul, Derivation.map_aeval, Derivation.map_aeval,
      (h1 i).2.2.1, (h2 i).2.2.1]
    simp only [MvPolynomial.smul_eq_C_mul]; ring

theorem derivation_preserves_relation_iterated_derivations_taylor_expansion {D : Derivation ℂ eighteen_var_poly_ring eighteen_var_poly_ring} {c : Fin 4 ⊕ Fin 4 → ℂ} (h : derivation_action_property Λ D c)
    (i : Fin 4) : D (variable_inl_shifted i ^ 2 - Polynomial.aeval (variable_inl i) (Λ.lattice_relation_polynomial_family i)) = 0 := by
  rw [map_sub, Derivation.leibniz_pow, Derivation.map_aeval, (h i).1, (h i).2.1]
  simp only [MvPolynomial.smul_eq_C_mul, nsmul_eq_mul, smul_eq_mul]; ring

theorem derivation_vanishes_on_cubic_shifted {D : Derivation ℂ eighteen_var_poly_ring eighteen_var_poly_ring} {c : Fin 4 ⊕ Fin 4 → ℂ} (h : derivation_action_property Λ D c)
    (i : Fin 4) : D (coefficient_inl i ^ 2 - Polynomial.aeval (variable_inr i) (Λ.lattice_relation_polynomial_family i)) = 0 := by
  rw [map_sub, Derivation.leibniz_pow, Derivation.map_aeval, (h i).2.2.1, (h i).2.2.2]
  simp only [MvPolynomial.smul_eq_C_mul, nsmul_eq_mul, smul_eq_mul]; ring

theorem lambda_v_w_bracket_vanishes (v w : Fin 4 → ℂ) (p : mv_poly_8_vars) : Λ.monomial_weight v (Λ.monomial_weight w p) = Λ.monomial_weight w (Λ.monomial_weight v p) := by
  refine derivations_commute_on_polynomials _ _ (fun k => ?_) p
  rcases fin8_decomposition k with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · show Λ.monomial_weight v (Λ.monomial_weight w (a2_2 i)) = Λ.monomial_weight w (Λ.monomial_weight v (a2_2 i))
    rw [weierstrass_p_lattice_differentiation.linear_map_eval_at_omega_i, weierstrass_p_lattice_differentiation.linear_map_eval_at_omega_i, Derivation.map_smul, Derivation.map_smul, derivation_mul_two, derivation_mul_two,
      weierstrass_p_lattice_differentiation.linear_map_eval_at_derivative, weierstrass_p_lattice_differentiation.linear_map_eval_at_derivative]
    simp only [MvPolynomial.smul_eq_C_mul]; ring
  · show Λ.monomial_weight v (Λ.monomial_weight w (x_var_high i)) = Λ.monomial_weight w (Λ.monomial_weight v (x_var_high i))
    rw [weierstrass_p_lattice_differentiation.linear_map_eval_at_derivative, weierstrass_p_lattice_differentiation.linear_map_eval_at_derivative, Derivation.map_smul, Derivation.map_smul, Derivation.map_aeval,
      Derivation.map_aeval, weierstrass_p_lattice_differentiation.linear_map_eval_at_omega_i, weierstrass_p_lattice_differentiation.linear_map_eval_at_omega_i]
    simp only [MvPolynomial.smul_eq_C_mul]; ring

theorem weierstrass_p_equation (v : Fin 4 → ℂ) (i : Fin 4) :
    Λ.monomial_weight v (x_var_high i ^ 2 - Polynomial.aeval (a2_2 i) (Λ.lattice_relation_polynomial_family i)) = 0 := by
  rw [map_sub, Derivation.leibniz_pow, Derivation.map_aeval, weierstrass_p_lattice_differentiation.linear_map_eval_at_omega_i, weierstrass_p_lattice_differentiation.linear_map_eval_at_derivative]
  simp only [MvPolynomial.smul_eq_C_mul, nsmul_eq_mul, smul_eq_mul]; ring

theorem spec_of_iterated_derivations_taylor_expansion_2 (Q : Fin 8 → ℂ) (i : Fin 4) : spec Q (variable_inl i) = a2_2 i := by simp [spec, variable_inl, a2_2]
theorem spec_of_iterated_derivations_taylor_expansion_3 (Q : Fin 8 → ℂ) (i : Fin 4) : spec Q (variable_inl_shifted i) = x_var_high i := by simp [spec, variable_inl_shifted, x_var_high]
theorem spec_of_iterated_derivations_taylor_expansion_4 (Q : Fin 8 → ℂ) (i : Fin 4) : spec Q (variable_inr i) = C (Q (Fin.castAdd 4 i)) := by
  simp [spec, variable_inr]
theorem spec_of_iterated_derivations_taylor_expansion_5 (Q : Fin 8 → ℂ) (i : Fin 4) : spec Q (coefficient_inl i) = C (Q (Fin.natAdd 4 i)) := by
  simp [spec, coefficient_inl]

theorem spec_commutes_with_X (Q : Fin 8 → ℂ) (v : Fin 4 → ℂ) (k : Fin 8 ⊕ Fin 8) :
    spec Q (left_derivation Λ v (X k)) = Λ.monomial_weight v (spec Q (X k)) := by
  rcases k with k | k <;> rcases fin8_decomposition k with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · show spec Q (left_derivation Λ v (variable_inl i)) = Λ.monomial_weight v (spec Q (variable_inl i))
    rw [left_derivation_on_x, spec_of_iterated_derivations_taylor_expansion_2, weierstrass_p_lattice_differentiation.linear_map_eval_at_omega_i, map_smul, map_mul, spec_of_iterated_derivations_taylor_expansion_3, map_ofNat]
  · show spec Q (left_derivation Λ v (variable_inl_shifted i)) = Λ.monomial_weight v (spec Q (variable_inl_shifted i))
    rw [left_derivation_on_y, spec_of_iterated_derivations_taylor_expansion_3, weierstrass_p_lattice_differentiation.linear_map_eval_at_derivative, map_smul, ← Polynomial.aeval_algHom_apply, spec_of_iterated_derivations_taylor_expansion_2]
  · show spec Q (left_derivation Λ v (variable_inr i)) = Λ.monomial_weight v (spec Q (variable_inr i))
    rw [left_derivation_on_z_zero, spec_of_iterated_derivations_taylor_expansion_4, map_zero, MvPolynomial.derivation_C]
  · show spec Q (left_derivation Λ v (coefficient_inl i)) = Λ.monomial_weight v (spec Q (coefficient_inl i))
    rw [left_derivation_on_w_zero, spec_of_iterated_derivations_taylor_expansion_5, map_zero, MvPolynomial.derivation_C]

theorem spec_commutes_with (Q : Fin 8 → ℂ) (v : Fin 4 → ℂ) (h : eighteen_var_poly_ring) :
    spec Q (left_derivation Λ v h) = Λ.monomial_weight v (spec Q h) := by
  induction h using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.derivation_C, map_zero, MvPolynomial.algHom_C, Derivation.map_algebraMap]
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq, map_add, map_add]
  | mul_X p k hp =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, spec_commutes_with_X, hp,
      map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]

def combined_aeval (P Q : Fin 8 → ℂ) : eighteen_var_poly_ring →ₐ[ℂ] ℂ := MvPolynomial.aeval (Sum.elim P Q)

theorem spec_equals_combined_aeval (P Q : Fin 8 → ℂ) (h : eighteen_var_poly_ring) :
    MvPolynomial.aeval P (spec Q h) = combined_aeval P Q h := by
  have e : (MvPolynomial.aeval P).comp (spec Q) = combined_aeval P Q := by
    apply MvPolynomial.algHom_ext
    intro k
    rcases k with k | k <;> simp [spec, combined_aeval]
  exact DFunLike.congr_fun e h

theorem cubic_polynomial_expansion {A : Type} [CommRing A] [Algebra ℂ A] (i : Fin 4) (t : A) :
    Polynomial.aeval t (Λ.lattice_relation_polynomial_family i) = (t + algebraMap ℂ A (a_le_t_minus_invR_times_J_t_eq_one l / 3)) ^ 3 -
      algebraMap ℂ A ((Λ.component_eval_map i).g₂ / 4) * (t + algebraMap ℂ A (a_le_t_minus_invR_times_J_t_eq_one l / 3)) -
        algebraMap ℂ A ((Λ.component_eval_map i).g₃ / 4) := by
  simp [lattice_relation_data.lattice_relation_polynomial_family, shifted_weierstrass_polynomial]

theorem derivative_cubic_polynomial_expansion {A : Type} [CommRing A] [Algebra ℂ A] (i : Fin 4) (t : A) :
    Polynomial.aeval t (Polynomial.derivative (Λ.lattice_relation_polynomial_family i)) =
      3 * (t + algebraMap ℂ A (a_le_t_minus_invR_times_J_t_eq_one l / 3)) ^ 2 - algebraMap ℂ A ((Λ.component_eval_map i).g₂ / 4) := by
  simp only [lattice_relation_data.lattice_relation_polynomial_family, shifted_weierstrass_polynomial, Polynomial.derivative_sub, Polynomial.derivative_pow,
    Polynomial.derivative_add, Polynomial.derivative_X, Polynomial.derivative_C,
    Polynomial.derivative_mul, map_sub, map_mul, map_add, map_pow, Polynomial.aeval_X,
    Polynomial.aeval_C, map_natCast, Nat.cast_ofNat, Nat.reduceSub, zero_mul, mul_zero, add_zero,
    sub_zero, mul_one, zero_add, map_ofNat]

def generator_difference (i : Fin 4) : eighteen_var_poly_ring := variable_inl i - variable_inr i

def weighted_cubic_combination (l : ℂ) (i : Fin 4) : eighteen_var_poly_ring :=
  -(variable_inl_shifted i * generator_difference i ^ 3 + (variable_inl_shifted i - coefficient_inl i) * (discriminant_like_polynomial_taylor_shift_ideal_variety l i - variable_inl i * generator_difference i ^ 2))

theorem constant_triple_scaling : (C (a_le_t_minus_invR_times_J_t_eq_one l) : eighteen_var_poly_ring) = 3 * C (a_le_t_minus_invR_times_J_t_eq_one l / 3) := by
  rw [← map_ofNat (C : ℂ →+* eighteen_var_poly_ring) 3, ← map_mul]
  congr 1
  ring

theorem derivative_relation_e2 {D : Derivation ℂ eighteen_var_poly_ring eighteen_var_poly_ring} {c : Fin 4 ⊕ Fin 4 → ℂ} (h : derivation_action_property Λ D c) (i : Fin 4) :
    generator_difference i * D (discriminant_like_polynomial_taylor_shift_ideal_variety l i) - 2 * discriminant_like_polynomial_taylor_shift_ideal_variety l i * D (generator_difference i) -
        2 * C (c (Sum.inl i) + c (Sum.inr i)) * weighted_cubic_combination l i =
      (2 * (C (c (Sum.inl i)) - C (c (Sum.inr i))) * (coefficient_inl i - variable_inl_shifted i)) *
          (variable_inl_shifted i ^ 2 - Polynomial.aeval (variable_inl i) (Λ.lattice_relation_polynomial_family i)) -
        (2 * (C (c (Sum.inl i)) - C (c (Sum.inr i))) * (coefficient_inl i - variable_inl_shifted i)) *
          (coefficient_inl i ^ 2 - Polynomial.aeval (variable_inr i) (Λ.lattice_relation_polynomial_family i)) := by
  simp only [discriminant_like_polynomial_taylor_shift_ideal_variety, generator_difference, weighted_cubic_combination, map_sub, map_add, map_neg, Derivation.leibniz, Derivation.leibniz_pow,
    MvPolynomial.derivation_C, smul_eq_mul, nsmul_eq_mul, (h i).1, (h i).2.1, (h i).2.2.1,
    (h i).2.2.2, MvPolynomial.smul_eq_C_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_zero,
    zero_mul, add_zero, zero_add]
  simp only [cubic_polynomial_expansion, derivative_cubic_polynomial_expansion, MvPolynomial.algebraMap_eq, constant_triple_scaling, map_add]
  ring

theorem derivative_relation_e3 {D : Derivation ℂ eighteen_var_poly_ring eighteen_var_poly_ring} {c : Fin 4 ⊕ Fin 4 → ℂ} (h : derivation_action_property Λ D c) (i : Fin 4) :
    generator_difference i * D (weighted_cubic_combination l i) - 3 * weighted_cubic_combination l i * D (generator_difference i) -
        C (c (Sum.inl i) + c (Sum.inr i)) *
          (3 * (discriminant_like_polynomial_taylor_shift_ideal_variety l i + C (a_le_t_minus_invR_times_J_t_eq_one l / 3) * generator_difference i ^ 2) ^ 2 - C ((Λ.component_eval_map i).g₂ / 4) * generator_difference i ^ 4) =
      ((-3) * (C ((Λ.component_eval_map i).g₃ / 4)) * (C (c (Sum.inl i))) + (-3) * (C (c (Sum.inr i))) * (C (a_le_t_minus_invR_times_J_t_eq_one l / 3))^3 + (-3) * (C (c (Sum.inr i))) * (variable_inr i)^3 + (-3) * (C (c (Sum.inr i))) * (variable_inl_shifted i)^2 + (3) * (C ((Λ.component_eval_map i).g₃ / 4)) * (C (c (Sum.inr i))) + (3) * (C (c (Sum.inr i))) * (variable_inl i)^3 + (3) * (C (c (Sum.inl i))) * (C (a_le_t_minus_invR_times_J_t_eq_one l / 3))^3 + (3) * (C (c (Sum.inl i))) * (variable_inl_shifted i)^2 + (-9) * (C (c (Sum.inr i))) * (variable_inr i) * (C (a_le_t_minus_invR_times_J_t_eq_one l / 3))^2 + (-6) * (C (c (Sum.inr i))) * (C (a_le_t_minus_invR_times_J_t_eq_one l / 3)) * (variable_inr i)^2 + (-6) * (C (c (Sum.inr i))) * (variable_inr i) * (variable_inl i)^2 + (-6) * (C (c (Sum.inl i))) * (coefficient_inl i) * (variable_inl_shifted i) + (-3) * (C ((Λ.component_eval_map i).g₂ / 4)) * (C (c (Sum.inl i))) * (C (a_le_t_minus_invR_times_J_t_eq_one l / 3)) + (-3) * (C ((Λ.component_eval_map i).g₂ / 4)) * (C (c (Sum.inl i))) * (variable_inr i) + (-3) * (C (c (Sum.inl i))) * (C (a_le_t_minus_invR_times_J_t_eq_one l / 3)) * (variable_inl i)^2 + (-3) * (C (c (Sum.inl i))) * (variable_inr i) * (variable_inl i)^2 + (3) * (C ((Λ.component_eval_map i).g₂ / 4)) * (C (c (Sum.inr i))) * (C (a_le_t_minus_invR_times_J_t_eq_one l / 3)) + (3) * (C ((Λ.component_eval_map i).g₂ / 4)) * (C (c (Sum.inr i))) * (variable_inr i) + (3) * (C (c (Sum.inr i))) * (C (a_le_t_minus_invR_times_J_t_eq_one l / 3)) * (variable_inl i)^2 + (3) * (C (c (Sum.inr i))) * (variable_inl i) * (variable_inr i)^2 + (6) * (C (c (Sum.inr i))) * (coefficient_inl i) * (variable_inl_shifted i) + (6) * (C (c (Sum.inl i))) * (C (a_le_t_minus_invR_times_J_t_eq_one l / 3)) * (variable_inr i)^2 + (6) * (C (c (Sum.inl i))) * (variable_inl i) * (variable_inr i)^2 + (9) * (C (c (Sum.inl i))) * (variable_inr i) * (C (a_le_t_minus_invR_times_J_t_eq_one l / 3))^2 + (-6) * (C (c (Sum.inr i))) * (C (a_le_t_minus_invR_times_J_t_eq_one l / 3)) * (variable_inr i) * (variable_inl i) + (6) * (C (c (Sum.inl i))) * (C (a_le_t_minus_invR_times_J_t_eq_one l / 3)) * (variable_inr i) * (variable_inl i)) * (variable_inl_shifted i ^ 2 - Polynomial.aeval (variable_inl i) (Λ.lattice_relation_polynomial_family i)) +
        ((-3) * (C ((Λ.component_eval_map i).g₃ / 4)) * (C (c (Sum.inr i))) + (-3) * (C (c (Sum.inl i))) * (C (a_le_t_minus_invR_times_J_t_eq_one l / 3))^3 + (-3) * (C (c (Sum.inl i))) * (variable_inl i)^3 + (-3) * (C (c (Sum.inl i))) * (coefficient_inl i)^2 + (3) * (C ((Λ.component_eval_map i).g₃ / 4)) * (C (c (Sum.inl i))) + (3) * (C (c (Sum.inr i))) * (C (a_le_t_minus_invR_times_J_t_eq_one l / 3))^3 + (3) * (C (c (Sum.inr i))) * (coefficient_inl i)^2 + (3) * (C (c (Sum.inl i))) * (variable_inr i)^3 + (-9) * (C (c (Sum.inl i))) * (variable_inl i) * (C (a_le_t_minus_invR_times_J_t_eq_one l / 3))^2 + (-6) * (C (c (Sum.inr i))) * (coefficient_inl i) * (variable_inl_shifted i) + (-6) * (C (c (Sum.inl i))) * (C (a_le_t_minus_invR_times_J_t_eq_one l / 3)) * (variable_inl i)^2 + (-6) * (C (c (Sum.inl i))) * (variable_inl i) * (variable_inr i)^2 + (-3) * (C ((Λ.component_eval_map i).g₂ / 4)) * (C (c (Sum.inr i))) * (C (a_le_t_minus_invR_times_J_t_eq_one l / 3)) + (-3) * (C ((Λ.component_eval_map i).g₂ / 4)) * (C (c (Sum.inr i))) * (variable_inl i) + (-3) * (C (c (Sum.inr i))) * (C (a_le_t_minus_invR_times_J_t_eq_one l / 3)) * (variable_inr i)^2 + (-3) * (C (c (Sum.inr i))) * (variable_inl i) * (variable_inr i)^2 + (3) * (C ((Λ.component_eval_map i).g₂ / 4)) * (C (c (Sum.inl i))) * (C (a_le_t_minus_invR_times_J_t_eq_one l / 3)) + (3) * (C ((Λ.component_eval_map i).g₂ / 4)) * (C (c (Sum.inl i))) * (variable_inl i) + (3) * (C (c (Sum.inl i))) * (C (a_le_t_minus_invR_times_J_t_eq_one l / 3)) * (variable_inr i)^2 + (3) * (C (c (Sum.inl i))) * (variable_inr i) * (variable_inl i)^2 + (6) * (C (c (Sum.inr i))) * (C (a_le_t_minus_invR_times_J_t_eq_one l / 3)) * (variable_inl i)^2 + (6) * (C (c (Sum.inr i))) * (variable_inr i) * (variable_inl i)^2 + (6) * (C (c (Sum.inl i))) * (coefficient_inl i) * (variable_inl_shifted i) + (9) * (C (c (Sum.inr i))) * (variable_inl i) * (C (a_le_t_minus_invR_times_J_t_eq_one l / 3))^2 + (-6) * (C (c (Sum.inl i))) * (C (a_le_t_minus_invR_times_J_t_eq_one l / 3)) * (variable_inr i) * (variable_inl i) + (6) * (C (c (Sum.inr i))) * (C (a_le_t_minus_invR_times_J_t_eq_one l / 3)) * (variable_inr i) * (variable_inl i)) * (coefficient_inl i ^ 2 - Polynomial.aeval (variable_inr i) (Λ.lattice_relation_polynomial_family i)) := by
  simp only [discriminant_like_polynomial_taylor_shift_ideal_variety, generator_difference, weighted_cubic_combination, map_sub, map_add, map_neg, Derivation.leibniz, Derivation.leibniz_pow,
    MvPolynomial.derivation_C, smul_eq_mul, nsmul_eq_mul, (h i).1, (h i).2.1, (h i).2.2.1,
    (h i).2.2.2, MvPolynomial.smul_eq_C_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_zero,
    zero_mul, add_zero, zero_add]
  simp only [cubic_polynomial_expansion, derivative_cubic_polynomial_expansion, MvPolynomial.algebraMap_eq, constant_triple_scaling, map_add]
  ring

end derivation_pair_structure

theorem weierstrass_addition_formula_iterated_derivations_taylor_expansion (L : PeriodPair) (c a b : ℂ) (ha : a ∉ L.lattice) (hb : b ∉ L.lattice)
    (hab : a + b ∉ L.lattice) (kernel_nonzero : U.shifted_weierstrass_p_weierstrass_curve_parametrization L c a ≠ U.shifted_weierstrass_p_weierstrass_curve_parametrization L c b) :
    U.shifted_weierstrass_p_weierstrass_curve_parametrization L c (a + b) = ((U.half_deriv_weierstrass_p_weierstrass_curve_parametrization L a - U.half_deriv_weierstrass_p_weierstrass_curve_parametrization L b) / (U.shifted_weierstrass_p_weierstrass_curve_parametrization L c a - U.shifted_weierstrass_p_weierstrass_curve_parametrization L c b)) ^ 2 - c -
        U.shifted_weierstrass_p_weierstrass_curve_parametrization L c a - U.shifted_weierstrass_p_weierstrass_curve_parametrization L c b ∧
      U.half_deriv_weierstrass_p_weierstrass_curve_parametrization L (a + b) = -((U.half_deriv_weierstrass_p_weierstrass_curve_parametrization L a - U.half_deriv_weierstrass_p_weierstrass_curve_parametrization L b) / (U.shifted_weierstrass_p_weierstrass_curve_parametrization L c a - U.shifted_weierstrass_p_weierstrass_curve_parametrization L c b) *
        (U.shifted_weierstrass_p_weierstrass_curve_parametrization L c (a + b) - U.shifted_weierstrass_p_weierstrass_curve_parametrization L c a) + U.half_deriv_weierstrass_p_weierstrass_curve_parametrization L a) := by
  have key := (weierstrass_map_isomorphism_weierstrass_period_bounds L c).1 a b
  rw [weierstrass_p_analytic_properties.addition_formula_some_case L c ha, weierstrass_p_analytic_properties.addition_formula_some_case L c hb, weierstrass_p_analytic_properties.addition_formula_some_case L c hab,
    WeierstrassCurve.Affine.Point.add_of_X_ne kernel_nonzero] at key
  simp only [WeierstrassCurve.Affine.Point.some.injEq] at key
  obtain ⟨large_exponent_constant, degree_formula_local_embedding_approximation⟩ := key
  rw [WeierstrassCurve.Affine.slope_of_X_ne kernel_nonzero] at large_exponent_constant degree_formula_local_embedding_approximation
  have k1' : U.shifted_weierstrass_p_weierstrass_curve_parametrization L c (a + b) = ((U.half_deriv_weierstrass_p_weierstrass_curve_parametrization L a - U.half_deriv_weierstrass_p_weierstrass_curve_parametrization L b) / (U.shifted_weierstrass_p_weierstrass_curve_parametrization L c a - U.shifted_weierstrass_p_weierstrass_curve_parametrization L c b)) ^ 2 - c -
      U.shifted_weierstrass_p_weierstrass_curve_parametrization L c a - U.shifted_weierstrass_p_weierstrass_curve_parametrization L c b := by
    rw [large_exponent_constant]; simp only [WeierstrassCurve.Affine.addX, U.weierstrass_curve_from_period_pair_weierstrass_curve_parametrization]; ring
  refine ⟨k1', ?_⟩
  rw [degree_formula_local_embedding_approximation, WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY, ← large_exponent_constant,
    WeierstrassCurve.Affine.negY]
  simp only [U.weierstrass_curve_from_period_pair_weierstrass_curve_parametrization]; ring

section complex_points_of_subalgebra

variable {l : ℂ} (Λ : lattice_relation_data l)

theorem isogeny_addition_formula (i : Fin 4) (a b : ℂ) (ha : a ∉ (Λ.component_eval_map i).lattice) (hb : b ∉ (Λ.component_eval_map i).lattice)
    (hab : a + b ∉ (Λ.component_eval_map i).lattice) (kernel_nonzero : Λ.shifted_weierstrass_p_lattice_relation_evaluation i a ≠ Λ.shifted_weierstrass_p_lattice_relation_evaluation i b) :
    Λ.shifted_weierstrass_p_lattice_relation_evaluation i (a + b) = ((Λ.half_deriv_weierstrass_p_lattice_relation_evaluation i a - Λ.half_deriv_weierstrass_p_lattice_relation_evaluation i b) ^ 2 - (a_le_t_minus_invR_times_J_t_eq_one l + Λ.shifted_weierstrass_p_lattice_relation_evaluation i a + Λ.shifted_weierstrass_p_lattice_relation_evaluation i b) *
        (Λ.shifted_weierstrass_p_lattice_relation_evaluation i a - Λ.shifted_weierstrass_p_lattice_relation_evaluation i b) ^ 2) * ((Λ.shifted_weierstrass_p_lattice_relation_evaluation i a - Λ.shifted_weierstrass_p_lattice_relation_evaluation i b)⁻¹) ^ 2 ∧
      Λ.half_deriv_weierstrass_p_lattice_relation_evaluation i (a + b) = -(Λ.half_deriv_weierstrass_p_lattice_relation_evaluation i a * (Λ.shifted_weierstrass_p_lattice_relation_evaluation i a - Λ.shifted_weierstrass_p_lattice_relation_evaluation i b) ^ 3 + (Λ.half_deriv_weierstrass_p_lattice_relation_evaluation i a - Λ.half_deriv_weierstrass_p_lattice_relation_evaluation i b) *
        (((Λ.half_deriv_weierstrass_p_lattice_relation_evaluation i a - Λ.half_deriv_weierstrass_p_lattice_relation_evaluation i b) ^ 2 - (a_le_t_minus_invR_times_J_t_eq_one l + Λ.shifted_weierstrass_p_lattice_relation_evaluation i a + Λ.shifted_weierstrass_p_lattice_relation_evaluation i b) * (Λ.shifted_weierstrass_p_lattice_relation_evaluation i a - Λ.shifted_weierstrass_p_lattice_relation_evaluation i b) ^ 2) -
          Λ.shifted_weierstrass_p_lattice_relation_evaluation i a * (Λ.shifted_weierstrass_p_lattice_relation_evaluation i a - Λ.shifted_weierstrass_p_lattice_relation_evaluation i b) ^ 2)) * ((Λ.shifted_weierstrass_p_lattice_relation_evaluation i a - Λ.shifted_weierstrass_p_lattice_relation_evaluation i b)⁻¹) ^ 3 := by
  obtain ⟨h1, h2⟩ := weierstrass_addition_formula_iterated_derivations_taylor_expansion (Λ.component_eval_map i) (a_le_t_minus_invR_times_J_t_eq_one l) a b ha hb hab kernel_nonzero
  have hd : Λ.shifted_weierstrass_p_lattice_relation_evaluation i a - Λ.shifted_weierstrass_p_lattice_relation_evaluation i b ≠ 0 := sub_ne_zero.mpr kernel_nonzero
  have e1 : Λ.shifted_weierstrass_p_lattice_relation_evaluation i (a + b) = ((Λ.half_deriv_weierstrass_p_lattice_relation_evaluation i a - Λ.half_deriv_weierstrass_p_lattice_relation_evaluation i b) / (Λ.shifted_weierstrass_p_lattice_relation_evaluation i a - Λ.shifted_weierstrass_p_lattice_relation_evaluation i b)) ^ 2 - a_le_t_minus_invR_times_J_t_eq_one l -
      Λ.shifted_weierstrass_p_lattice_relation_evaluation i a - Λ.shifted_weierstrass_p_lattice_relation_evaluation i b := h1
  have e2 : Λ.half_deriv_weierstrass_p_lattice_relation_evaluation i (a + b) = -((Λ.half_deriv_weierstrass_p_lattice_relation_evaluation i a - Λ.half_deriv_weierstrass_p_lattice_relation_evaluation i b) / (Λ.shifted_weierstrass_p_lattice_relation_evaluation i a - Λ.shifted_weierstrass_p_lattice_relation_evaluation i b) *
      (Λ.shifted_weierstrass_p_lattice_relation_evaluation i (a + b) - Λ.shifted_weierstrass_p_lattice_relation_evaluation i a) + Λ.half_deriv_weierstrass_p_lattice_relation_evaluation i a) := h2
  refine ⟨?_, ?_⟩
  · rw [e1]; field_simp; ring
  · rw [e2, e1]; field_simp; ring

theorem weierstrass_ode (i : Fin 4) (w : ℂ) (hw : w ∉ (Λ.component_eval_map i).lattice) :
    Λ.half_deriv_weierstrass_p_lattice_relation_evaluation i w ^ 2 = Polynomial.eval (Λ.shifted_weierstrass_p_lattice_relation_evaluation i w) (Λ.lattice_relation_polynomial_family i) :=
  (weierstrass_p_lattice_differentiation.weierstrass_polynomial_eval_identity _ _ _ hw).symm

end complex_points_of_subalgebra

end

end elliptic_torsion_conjecture.weierstrass_period_bounds.iterated_derivations_taylor_expansion

namespace elliptic_torsion_conjecture.weierstrass_period_bounds.iterated_derivations_taylor_expansion

open elliptic_torsion_conjecture.weierstrass_period_bounds elliptic_torsion_conjecture.weierstrass_period_bounds.Z MvPolynomial

noncomputable section

def isogeny_generator_map (l : ℂ) (J : Finset (Fin 4)) {n : ℕ} (Ω : eighteen_var_poly_ring →+* MvPowerSeries (Fin n) ℂ) :
    Fin 8 → MvPowerSeries (Fin n) ℂ := fun k =>
  Fin.addCases (motive := fun _ => MvPowerSeries (Fin n) ℂ)
    (fun i => if i ∈ J then Ω (discriminant_like_polynomial_taylor_shift_ideal_variety l i) * (Ω (generator_difference i))⁻¹ ^ 2 else Ω (variable_inr i))
    (fun i => if i ∈ J then Ω (weighted_cubic_combination l i) * (Ω (generator_difference i))⁻¹ ^ 3 else Ω (coefficient_inl i)) k

def isogeny_algebra_hom (l : ℂ) (J : Finset (Fin 4)) {n : ℕ} (Ω : eighteen_var_poly_ring →+* MvPowerSeries (Fin n) ℂ) :
    mv_poly_8_vars →ₐ[ℂ] MvPowerSeries (Fin n) ℂ :=
  MvPolynomial.aeval (isogeny_generator_map l J Ω)

section pairing_with_nu_definition

variable {l : ℂ} (Λ : lattice_relation_data l) {n : ℕ} (J : Finset (Fin 4))

def isogeny_relation_ideal : Ideal eighteen_var_poly_ring :=
  Ideal.span {p | (∃ i ∈ J, p = variable_inl_shifted i ^ 2 - Polynomial.aeval (variable_inl i) (Λ.lattice_relation_polynomial_family i)) ∨
    ∃ i, p = coefficient_inl i ^ 2 - Polynomial.aeval (variable_inr i) (Λ.lattice_relation_polynomial_family i)}

theorem e2_relation_in_ideal {i : Fin 4} (hi : i ∈ J) : variable_inl_shifted i ^ 2 - Polynomial.aeval (variable_inl i) (Λ.lattice_relation_polynomial_family i) ∈ isogeny_relation_ideal Λ J :=
  Ideal.subset_span (Or.inl ⟨i, hi, rfl⟩)

theorem e3_relation_in_ideal (i : Fin 4) : coefficient_inl i ^ 2 - Polynomial.aeval (variable_inr i) (Λ.lattice_relation_polynomial_family i) ∈ isogeny_relation_ideal Λ J :=
  Ideal.subset_span (Or.inr ⟨i, rfl⟩)


theorem isogeny_hom_e2_image (Ω : eighteen_var_poly_ring →+* MvPowerSeries (Fin n) ℂ) (i : Fin 4) :
    isogeny_algebra_hom l J Ω (a2_2 i) = if i ∈ J then Ω (discriminant_like_polynomial_taylor_shift_ideal_variety l i) * (Ω (generator_difference i))⁻¹ ^ 2 else Ω (variable_inr i) := by
  unfold isogeny_algebra_hom a2_2
  rw [MvPolynomial.aeval_X]
  simp only [isogeny_generator_map, Fin.addCases_left]

theorem isogeny_hom_e3_image (Ω : eighteen_var_poly_ring →+* MvPowerSeries (Fin n) ℂ) (i : Fin 4) :
    isogeny_algebra_hom l J Ω (x_var_high i) = if i ∈ J then Ω (weighted_cubic_combination l i) * (Ω (generator_difference i))⁻¹ ^ 3 else Ω (coefficient_inl i) := by
  unfold isogeny_algebra_hom x_var_high
  rw [MvPolynomial.aeval_X]
  simp only [isogeny_generator_map, Fin.addCases_right]

theorem isogeny_hom_commutes_with_derivations (Ω : eighteen_var_poly_ring →+* MvPowerSeries (Fin n) ℂ)
    (extended_derivation_on : Fin n → Derivation ℂ eighteen_var_poly_ring eighteen_var_poly_ring) (c : Fin n → Fin 4 ⊕ Fin 4 → ℂ)
    (vec : Fin n → Fin 4 → ℂ) (hCD : ∀ j, derivation_action_property Λ (extended_derivation_on j) (c j))
    (coefficient_vector_from_roots : ∀ j i, vec j i = c j (Sum.inl i) + c j (Sum.inr i))
    (hoff : ∀ j, ∀ i ∉ J, c j (Sum.inl i) = 0)
    (sym_implies : ∀ j H, MvPowerSeries.pderiv j (Ω H) = Ω (extended_derivation_on j H))
    (h_omega_map : ∀ a, Ω (C a) = algebraMap ℂ _ a) (h_forall_b_y : ∀ p ∈ isogeny_relation_ideal Λ J, Ω p = 0)
    (hu : ∀ i ∈ J, MvPowerSeries.constantCoeff (Ω (generator_difference i)) ≠ 0) (j : Fin n) (b : mv_poly_8_vars) :
    MvPowerSeries.pderiv j (isogeny_algebra_hom l J Ω b) = isogeny_algebra_hom l J Ω (Λ.monomial_weight (vec j) b) := by
  have gen : ∀ k, MvPowerSeries.pderiv j (isogeny_algebra_hom l J Ω (X k)) =
      isogeny_algebra_hom l J Ω (Λ.monomial_weight (vec j) (X k)) := by
    intro k
    rcases fin8_decomposition k with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · have hk : (X (Fin.castAdd 4 i) : mv_poly_8_vars) = a2_2 i := rfl
      rw [hk, weierstrass_p_lattice_differentiation.linear_map_eval_at_omega_i, map_smul, map_mul, map_ofNat, isogeny_hom_e2_image, isogeny_hom_e3_image]
      by_cases hi : i ∈ J
      · rw [if_pos hi, if_pos hi]
        have hinv : Ω (generator_difference i) * (Ω (generator_difference i))⁻¹ = 1 := MvPowerSeries.mul_inv_cancel _ (hu i hi)
        have mem : generator_difference i * extended_derivation_on j (discriminant_like_polynomial_taylor_shift_ideal_variety l i) - 2 * discriminant_like_polynomial_taylor_shift_ideal_variety l i * extended_derivation_on j (generator_difference i) -
            2 * C (c j (Sum.inl i) + c j (Sum.inr i)) * weighted_cubic_combination l i ∈ isogeny_relation_ideal Λ J := by
          rw [derivative_relation_e2 Λ (hCD j) i]
          exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ (e2_relation_in_ideal Λ J hi))
            (Ideal.mul_mem_left _ _ (e3_relation_in_ideal Λ J i))
        have key := h_forall_b_y _ mem
        simp only [map_sub, map_mul, map_ofNat, h_omega_map] at key
        rw [Derivation.leibniz, Derivation.leibniz_pow, MvPowerSeries.pderiv_inv', sym_implies, sym_implies,
          coefficient_vector_from_roots j i]
        simp only [smul_eq_mul, nsmul_eq_mul, Algebra.smul_def, Nat.cast_ofNat, Nat.reduceSub,
          pow_one] at key ⊢
        linear_combination ((Ω (generator_difference i))⁻¹ ^ 3) * key +
          (-(Ω (extended_derivation_on j (discriminant_like_polynomial_taylor_shift_ideal_variety l i))) * (Ω (generator_difference i))⁻¹ ^ 2) * hinv
      · rw [if_neg hi, if_neg hi, sym_implies, (hCD j i).2.2.1, coefficient_vector_from_roots, hoff j i hi, zero_add,
          MvPolynomial.smul_eq_C_mul, map_mul, h_omega_map, map_mul, map_ofNat, Algebra.smul_def]
    · have hk : (X (Fin.natAdd 4 i) : mv_poly_8_vars) = x_var_high i := rfl
      rw [hk, weierstrass_p_lattice_differentiation.linear_map_eval_at_derivative, map_smul, ← Polynomial.aeval_algHom_apply, isogeny_hom_e2_image, isogeny_hom_e3_image]
      by_cases hi : i ∈ J
      · rw [if_pos hi, if_pos hi, derivative_cubic_polynomial_expansion]
        have hinv : Ω (generator_difference i) * (Ω (generator_difference i))⁻¹ = 1 := MvPowerSeries.mul_inv_cancel _ (hu i hi)
        have mem : generator_difference i * extended_derivation_on j (weighted_cubic_combination l i) - 3 * weighted_cubic_combination l i * extended_derivation_on j (generator_difference i) -
            C (c j (Sum.inl i) + c j (Sum.inr i)) *
              (3 * (discriminant_like_polynomial_taylor_shift_ideal_variety l i + C (a_le_t_minus_invR_times_J_t_eq_one l / 3) * generator_difference i ^ 2) ^ 2 - C ((Λ.component_eval_map i).g₂ / 4) * generator_difference i ^ 4) ∈
              isogeny_relation_ideal Λ J := by
          rw [derivative_relation_e3 Λ (hCD j) i]
          exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (e2_relation_in_ideal Λ J hi))
            (Ideal.mul_mem_left _ _ (e3_relation_in_ideal Λ J i))
        have key := h_forall_b_y _ mem
        simp only [map_sub, map_mul, map_ofNat, map_add, map_pow, h_omega_map] at key
        rw [Derivation.leibniz, Derivation.leibniz_pow, MvPowerSeries.pderiv_inv', sym_implies, sym_implies,
          coefficient_vector_from_roots j i]
        simp only [smul_eq_mul, nsmul_eq_mul, Algebra.smul_def, Nat.cast_ofNat, Nat.reduceSub,
          map_add] at key ⊢
        linear_combination ((Ω (generator_difference i))⁻¹ ^ 4) * key +
          (-(algebraMap ℂ _ ((Λ.component_eval_map i).g₂ / 4)) * (algebraMap ℂ _ (c j (Sum.inl i)) +
              algebraMap ℂ _ (c j (Sum.inr i))) *
            ((Ω (generator_difference i)) ^ 3 * (Ω (generator_difference i))⁻¹ ^ 3 + (Ω (generator_difference i)) ^ 2 * (Ω (generator_difference i))⁻¹ ^ 2 +
              Ω (generator_difference i) * (Ω (generator_difference i))⁻¹ + 1) +
            3 * (algebraMap ℂ _ (a_le_t_minus_invR_times_J_t_eq_one l / 3)) ^ 2 * (algebraMap ℂ _ (c j (Sum.inl i)) +
              algebraMap ℂ _ (c j (Sum.inr i))) *
            ((Ω (generator_difference i)) ^ 3 * (Ω (generator_difference i))⁻¹ ^ 3 + (Ω (generator_difference i)) ^ 2 * (Ω (generator_difference i))⁻¹ ^ 2 +
              Ω (generator_difference i) * (Ω (generator_difference i))⁻¹ + 1) +
            6 * algebraMap ℂ _ (a_le_t_minus_invR_times_J_t_eq_one l / 3) * Ω (discriminant_like_polynomial_taylor_shift_ideal_variety l i) * (algebraMap ℂ _ (c j (Sum.inl i)) +
              algebraMap ℂ _ (c j (Sum.inr i))) *
              (Ω (generator_difference i) * (Ω (generator_difference i))⁻¹ ^ 3 + (Ω (generator_difference i))⁻¹ ^ 2) -
            Ω (extended_derivation_on j (weighted_cubic_combination l i)) * (Ω (generator_difference i))⁻¹ ^ 3) * hinv
      · rw [if_neg hi, if_neg hi, derivative_cubic_polynomial_expansion, sym_implies, (hCD j i).2.2.2, coefficient_vector_from_roots, hoff j i hi, zero_add,
          MvPolynomial.smul_eq_C_mul, map_mul, h_omega_map, derivative_cubic_polynomial_expansion]
        simp only [MvPolynomial.algebraMap_eq, map_sub, map_mul, map_pow, map_add, map_ofNat, h_omega_map,
          Algebra.smul_def]
  induction b using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.algHom_C, Derivation.map_algebraMap, MvPolynomial.derivation_C, map_zero]
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq, map_add, map_add]
  | mul_X p k hp =>
    rw [map_mul, Derivation.leibniz, hp, gen k, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]

theorem isogeny_hom_constant_coeff (Ω : eighteen_var_poly_ring →+* MvPowerSeries (Fin n) ℂ) (R : Fin 8 → ℂ)
    (h : ∀ k, MvPowerSeries.constantCoeff (isogeny_generator_map l J Ω k) = R k) (b : mv_poly_8_vars) :
    MvPowerSeries.constantCoeff (isogeny_algebra_hom l J Ω b) = MvPolynomial.aeval R b := by
  have e : (MvPowerSeries.constantCoeff).comp (isogeny_algebra_hom l J Ω).toRingHom =
      (MvPolynomial.aeval R).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [MvPowerSeries.algebraMap_apply]
    · intro k
      simp [isogeny_algebra_hom, h k]
  exact DFunLike.congr_fun e b

end pairing_with_nu_definition

end

end elliptic_torsion_conjecture.weierstrass_period_bounds.iterated_derivations_taylor_expansion

namespace elliptic_torsion_conjecture.weierstrass_period_bounds.iterated_derivations_taylor_expansion

open elliptic_torsion_conjecture.weierstrass_period_bounds elliptic_torsion_conjecture.weierstrass_period_bounds.Z MvPolynomial

noncomputable section

theorem iterated_deriv_smul_compat {B : Type} [CommRing B] [Algebra ℂ B] {n : ℕ} (δ : Fin n → Derivation ℂ B B)
    (φ : B →ₐ[ℂ] ℂ) (a : ℂ) (b : B) :
    taylor_coefficient_map δ φ.toRingHom (a • b) = a • taylor_coefficient_map δ φ.toRingHom b := by
  ext μ
  rw [MvPowerSeries.coeff_smul]
  show taylor_coefficient_map δ φ.toRingHom (a • b) μ = a * taylor_coefficient_map δ φ.toRingHom b μ
  rw [iterated_derivations.iterated_derivation_apply_eq_ring_hom_apply, iterated_derivations.iterated_derivation_apply_eq_ring_hom_apply, iterated_derivations.normalized_multiderivation_smul]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_smul, smul_eq_mul]

theorem iterated_deriv_on_constants {n : ℕ} (δ : Fin n → Derivation ℂ eighteen_var_poly_ring eighteen_var_poly_ring) (φ : eighteen_var_poly_ring →ₐ[ℂ] ℂ) (a : ℂ) :
    iterated_derivations.ring_hom_to_power_series δ φ.toRingHom (C a) = algebraMap ℂ _ a := by
  have e : (C a : eighteen_var_poly_ring) = a • 1 := by rw [MvPolynomial.smul_eq_C_mul, mul_one]
  rw [e]
  show taylor_coefficient_map δ φ.toRingHom (a • 1) = _
  rw [iterated_deriv_smul_compat]
  show a • iterated_derivations.ring_hom_to_power_series δ φ.toRingHom 1 = _
  rw [map_one, Algebra.algebraMap_eq_smul_one]

def drop_first_two_vars_ring_hom (k : ℕ) : MvPowerSeries (Fin (k + 2)) ℂ →+* MvPowerSeries (Fin k) ℂ :=
  (drop_first_variable_ring_hom k).comp (drop_first_variable_ring_hom (k + 1))

theorem drop_vars_commutes_with_taylor_eval {B : Type} [CommRing B] [Algebra ℂ B] {k : ℕ} (δ : Fin (k + 2) → Derivation ℂ B B)
    (α : B →+* ℂ) (b : B) : drop_first_two_vars_ring_hom k (taylor_coefficient_map δ α b) = taylor_coefficient_map (fun j => δ j.succ.succ) α b := by
  ext μ
  show taylor_coefficient_map δ α b (Finsupp.cons 0 (Finsupp.cons 0 μ)) = taylor_coefficient_map (fun j => δ j.succ.succ) α b μ
  unfold taylor_coefficient_map
  rw [iterated_derivations.multiderivation_succ_recursion, iterated_derivations.multiderivation_succ_recursion]
  simp only [Finsupp.cons_zero, Finsupp.tail_cons, Function.iterate_zero, id, Fin.prod_univ_succ,
    Finsupp.cons_succ, Nat.factorial_zero, Nat.cast_one, one_mul]

section has_rational_expansion

variable {k : ℕ}

def iterated_partial_deriv_iterated_derivations_taylor_expansion (a b : ℕ) (f : MvPowerSeries (Fin (k + 2)) ℂ) : MvPowerSeries (Fin (k + 2)) ℂ :=
  (⇑(MvPowerSeries.pderiv (0 : Fin (k + 2))))^[a]
    ((⇑(MvPowerSeries.pderiv ((0 : Fin (k + 1)).succ)))^[b] f)

def scaled_convexity_bound (a b : ℕ) (g : MvPowerSeries (Fin (k + 2)) ℂ) : Ideal (MvPowerSeries (Fin (k + 2)) ℂ) :=
  Ideal.span {x | ∃ a' b', a' ≤ a ∧ b' ≤ b ∧ x = iterated_partial_deriv_iterated_derivations_taylor_expansion a' b' g}

theorem deriv_ideal_monotone {a b a' b' : ℕ} (ha : a ≤ a') (hb : b ≤ b') (g : MvPowerSeries (Fin (k + 2)) ℂ) :
    scaled_convexity_bound a b g ≤ scaled_convexity_bound a' b' g :=
  Ideal.span_mono fun _ ⟨a'', b'', h1, h2, hx⟩ => ⟨a'', b'', h1.trans ha, h2.trans hb, hx⟩

theorem partial_deriv_commute {σ : Type} (i j : σ) (f : MvPowerSeries σ ℂ) :
    MvPowerSeries.pderiv i (MvPowerSeries.pderiv j f) =
      MvPowerSeries.pderiv j (MvPowerSeries.pderiv i f) := by
  classical
  by_cases h : i = j
  · subst h; rfl
  ext μ
  simp only [MvPowerSeries.coeff_pderiv]
  rw [show μ + Finsupp.single i 1 + Finsupp.single j 1 = μ + Finsupp.single j 1 + Finsupp.single i 1
    by abel]
  simp only [Finsupp.add_apply, Finsupp.single_apply, if_neg h, if_neg (Ne.symm h), add_zero]
  ring

theorem deriv0_increases_first_order {a b : ℕ} {g x : MvPowerSeries (Fin (k + 2)) ℂ} (hx : x ∈ scaled_convexity_bound a b g) :
    MvPowerSeries.pderiv (0 : Fin (k + 2)) x ∈ scaled_convexity_bound (a + 1) b g := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a', b', ha, hb, rfl⟩ := hy
    exact Ideal.subset_span ⟨a' + 1, b', by omega, hb, by
      simp only [iterated_partial_deriv_iterated_derivations_taylor_expansion, Function.iterate_succ_apply']⟩
  | zero => rw [map_zero]; exact Ideal.zero_mem _
  | add y w _ _ hy hw => rw [map_add]; exact Ideal.add_mem _ hy hw
  | smul r y hy' hy =>
    rw [smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hy)
      (Ideal.mul_mem_right _ _ (deriv_ideal_monotone (Nat.le_succ a) le_rfl g hy'))

theorem deriv1_increases_second_order {a b : ℕ} {g x : MvPowerSeries (Fin (k + 2)) ℂ} (hx : x ∈ scaled_convexity_bound a b g) :
    MvPowerSeries.pderiv ((0 : Fin (k + 1)).succ) x ∈ scaled_convexity_bound a (b + 1) g := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a', b', ha, hb, rfl⟩ := hy
    refine Ideal.subset_span ⟨a', b' + 1, ha, by omega, ?_⟩
    have hc : Function.Commute ⇑(MvPowerSeries.pderiv ((0 : Fin (k + 1)).succ))
        ⇑(MvPowerSeries.pderiv (0 : Fin (k + 2))) := fun f => partial_deriv_commute _ _ f
    simp only [iterated_partial_deriv_iterated_derivations_taylor_expansion]
    rw [(hc.iterate_right a') _, Function.iterate_succ_apply']
  | zero => rw [map_zero]; exact Ideal.zero_mem _
  | add y w _ _ hy hw => rw [map_add]; exact Ideal.add_mem _ hy hw
  | smul r y hy' hy =>
    rw [smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hy)
      (Ideal.mul_mem_right _ _ (deriv_ideal_monotone le_rfl (Nat.le_succ b) g hy'))

theorem deriv_ideal_product_bound (f g : MvPowerSeries (Fin (k + 2)) ℂ) (a b : ℕ) : iterated_partial_deriv_iterated_derivations_taylor_expansion a b (f * g) ∈ scaled_convexity_bound a b g := by
  have hb : ∀ b, (⇑(MvPowerSeries.pderiv ((0 : Fin (k + 1)).succ)))^[b] (f * g) ∈ scaled_convexity_bound 0 b g := by
    intro b
    induction b with
    | zero =>
      exact Ideal.mul_mem_left _ f (Ideal.subset_span ⟨0, 0, le_rfl, le_rfl, rfl⟩)
    | succ b ih =>
      rw [Function.iterate_succ_apply']
      exact deriv1_increases_second_order ih
  induction a with
  | zero => exact hb b
  | succ a ih =>
    show (⇑(MvPowerSeries.pderiv (0 : Fin (k + 2))))^[a + 1] _ ∈ _
    rw [Function.iterate_succ_apply']
    exact deriv0_increases_first_order ih

theorem drop_vars_product_deriv_bound (f g : MvPowerSeries (Fin (k + 2)) ℂ) (a b : ℕ) :
    drop_first_two_vars_ring_hom k (iterated_partial_deriv_iterated_derivations_taylor_expansion a b (f * g)) ∈
      Ideal.span {y | ∃ a' b', a' ≤ a ∧ b' ≤ b ∧ y = drop_first_two_vars_ring_hom k (iterated_partial_deriv_iterated_derivations_taylor_expansion a' b' g)} := by
  have h := Ideal.mem_map_of_mem (drop_first_two_vars_ring_hom k) (deriv_ideal_product_bound f g a b)
  rw [scaled_convexity_bound, Ideal.map_span] at h
  refine Ideal.span_mono ?_ h
  rintro _ ⟨x, ⟨a', b', ha, hb, rfl⟩, rfl⟩
  exact ⟨a', b', ha, hb, rfl⟩

end has_rational_expansion

end

end elliptic_torsion_conjecture.weierstrass_period_bounds.iterated_derivations_taylor_expansion

namespace elliptic_torsion_conjecture.weierstrass_period_bounds.iterated_derivations_taylor_expansion

open elliptic_torsion_conjecture.weierstrass_period_bounds elliptic_torsion_conjecture.weierstrass_period_bounds.Z MvPolynomial

noncomputable section

def defect_product_over_subset (J : Finset (Fin 4)) (D : ℕ) : eighteen_var_poly_ring := ∏ i ∈ J, generator_difference i ^ (2 * D)

theorem power_bound_d43 {l : ℂ} {n : ℕ} (Ω : eighteen_var_poly_ring →+* MvPowerSeries (Fin n) ℂ)
    (h_omega_map : ∀ a, Ω (C a) = algebraMap ℂ _ a) (J : Finset (Fin 4)) (D : ℕ)
    (F : MvPolynomial (Fin 4) ℂ) (total_coeff_degree : ∀ i, F.degreeOf i < D)
    (hinv : ∀ i ∈ J, Ω (generator_difference i) * (Ω (generator_difference i))⁻¹ = 1) :
    Ω (large_params_struct l J D F) = Ω (defect_product_over_subset J D) * isogeny_algebra_hom l J Ω (rename_low_vars F) := by
  have hF : isogeny_algebra_hom l J Ω (rename_low_vars F) = ∑ μ ∈ F.support, algebraMap ℂ _ (F.coeff μ) *
      ∏ i, (isogeny_generator_map l J Ω (Fin.castAdd 4 i)) ^ μ i := by
    rw [rename_low_vars, isogeny_algebra_hom, MvPolynomial.aeval_rename, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    rfl
  have hden : Ω (defect_product_over_subset J D) = ∏ i, (if i ∈ J then Ω (generator_difference i) ^ (2 * D) else 1) := by
    rw [defect_product_over_subset, map_prod, Finset.prod_ite_mem, Finset.univ_inter]
    simp only [map_pow]
  rw [hF, elliptic_torsion_conjecture.weierstrass_period_bounds.Z.large_params_struct, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun μ hμ => ?_)
  rw [map_mul, h_omega_map, hden, map_prod]
  rw [show (∏ i, (if i ∈ J then Ω (generator_difference i) ^ (2 * D) else 1)) *
      (algebraMap ℂ _ (F.coeff μ) * ∏ i, isogeny_generator_map l J Ω (Fin.castAdd 4 i) ^ μ i) =
      algebraMap ℂ _ (F.coeff μ) * ∏ i, ((if i ∈ J then Ω (generator_difference i) ^ (2 * D) else 1) *
        isogeny_generator_map l J Ω (Fin.castAdd 4 i) ^ μ i) by rw [Finset.prod_mul_distrib]; ring]
  congr 1
  refine Finset.prod_congr rfl (fun i _ => ?_)
  have h_is_integral_10 : μ i < D := lt_of_le_of_lt (MvPolynomial.monomial_le_degreeOf i hμ) (total_coeff_degree i)
  simp only [isogeny_generator_map, Fin.addCases_left]
  split_ifs with hi
  · rw [map_mul, map_pow, map_pow]
    rw [show Ω (generator_difference i) ^ (2 * D) = Ω (generator_difference i) ^ (2 * D - 2 * μ i) * Ω (generator_difference i) ^ (2 * μ i) by
      rw [← pow_add]; congr 1; omega]
    have h1 := hinv i hi
    calc Ω (generator_difference i) ^ (2 * D - 2 * μ i) * Ω (discriminant_like_polynomial_taylor_shift_ideal_variety l i) ^ μ i
        = Ω (generator_difference i) ^ (2 * D - 2 * μ i) * Ω (discriminant_like_polynomial_taylor_shift_ideal_variety l i) ^ μ i *
            (Ω (generator_difference i) * (Ω (generator_difference i))⁻¹) ^ (2 * μ i) := by rw [h1, one_pow, mul_one]
      _ = _ := by ring
  · rw [map_pow, one_mul]

section Local

variable {l : ℂ} (Λ : lattice_relation_data l) {m : ℕ} (u : Fin m → Fin 4 → ℂ)

def extended_coefficient_map : Fin (m + 2) → Fin 4 → ℂ := Fin.cons Λ.period_matrix_col0 (Fin.cons Λ.period_matrix_col1 u)

def extended_derivation_iterated_derivations_taylor_expansion : Fin (m + 2) → Derivation ℂ mv_poly_8_vars mv_poly_8_vars := fun j => Λ.monomial_weight (extended_coefficient_map Λ u j)

def extended_sum_coefficient_map : Fin (m + 2) → Fin 4 ⊕ Fin 4 → ℂ :=
  Fin.cons (Sum.elim 0 Λ.period_matrix_col0) (Fin.cons (Sum.elim 0 Λ.period_matrix_col1) (fun j => Sum.elim (u j) 0))

def extended_derivation_on : Fin (m + 2) → Derivation ℂ eighteen_var_poly_ring eighteen_var_poly_ring :=
  Fin.cons (weighted_derivation_taylor_shift_ideal_variety Λ Λ.period_matrix_col0) (Fin.cons (weighted_derivation_taylor_shift_ideal_variety Λ Λ.period_matrix_col1) (fun j => left_derivation Λ (u j)))

theorem phi_j_maps_to_target_set (j : Fin (m + 2)) : derivation_action_property Λ (extended_derivation_on Λ u j) (extended_sum_coefficient_map Λ u j) := by
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => ?_) j) j
  · simp only [extended_derivation_on, extended_sum_coefficient_map, Fin.cons_zero]; exact right_derivation_satisfies_property Λ Λ.period_matrix_col0
  · simp only [extended_derivation_on, extended_sum_coefficient_map, Fin.cons_zero, Fin.cons_succ]; exact right_derivation_satisfies_property Λ Λ.period_matrix_col1
  · simp only [extended_derivation_on, extended_sum_coefficient_map, Fin.cons_succ]; exact left_derivation_satisfies_property Λ (u j)

theorem sigma_decomposes_as_sum (j : Fin (m + 2)) (i : Fin 4) :
    extended_coefficient_map Λ u j i = extended_sum_coefficient_map Λ u j (Sum.inl i) + extended_sum_coefficient_map Λ u j (Sum.inr i) := by
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => ?_) j) j <;>
    simp [extended_coefficient_map, extended_sum_coefficient_map, Fin.cons_zero, Fin.cons_succ]

theorem component_vanishes_outside_J (J : Finset (Fin 4)) (hu : ∀ j, u j ∈ recurrence_seq J) (j : Fin (m + 2)) :
    ∀ i ∉ J, extended_sum_coefficient_map Λ u j (Sum.inl i) = 0 := by
  intro i hi
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => ?_) j) j
  · simp [extended_sum_coefficient_map]
  · simp [extended_sum_coefficient_map]
  · simp only [extended_sum_coefficient_map, Fin.cons_succ, Sum.elim_inl]; exact hu j i hi

theorem phi_commutativity (i j : Fin (m + 2)) (b : eighteen_var_poly_ring) :
    extended_derivation_on Λ u i (extended_derivation_on Λ u j b) = extended_derivation_on Λ u j (extended_derivation_on Λ u i b) :=
  left_right_derivation_commute Λ (phi_j_maps_to_target_set Λ u i) (phi_j_maps_to_target_set Λ u j) b

theorem psi_commutativity (i j : Fin (m + 2)) (b : mv_poly_8_vars) : extended_derivation_iterated_derivations_taylor_expansion Λ u i (extended_derivation_iterated_derivations_taylor_expansion Λ u j b) = extended_derivation_iterated_derivations_taylor_expansion Λ u j (extended_derivation_iterated_derivations_taylor_expansion Λ u i b) :=
  lambda_v_w_bracket_vanishes Λ _ _ b

def ring_hom_from_PQ_to_power_series (P Q : Fin 8 → ℂ) : eighteen_var_poly_ring →+* MvPowerSeries (Fin (m + 2)) ℂ :=
  iterated_derivations.ring_hom_to_power_series (extended_derivation_on Λ u) (combined_aeval P Q).toRingHom

def ring_hom_from_good_system_to_power_series (R : Fin 8 → ℂ) : mv_poly_8_vars →+* MvPowerSeries (Fin (m + 2)) ℂ :=
  iterated_derivations.ring_hom_to_power_series (extended_derivation_iterated_derivations_taylor_expansion Λ u) (MvPolynomial.aeval R).toRingHom

theorem pderiv_of_ring_hom_PQ (P Q : Fin 8 → ℂ) (j : Fin (m + 2)) (H : eighteen_var_poly_ring) :
    MvPowerSeries.pderiv j (ring_hom_from_PQ_to_power_series Λ u P Q H) = ring_hom_from_PQ_to_power_series Λ u P Q (extended_derivation_on Λ u j H) :=
  pderiv_of_formal_power_series_expansion _ (phi_commutativity Λ u) _ j H

theorem pderiv_of_ring_hom_R (R : Fin 8 → ℂ) (j : Fin (m + 2)) (b : mv_poly_8_vars) :
    MvPowerSeries.pderiv j (ring_hom_from_good_system_to_power_series Λ u R b) = ring_hom_from_good_system_to_power_series Λ u R (extended_derivation_iterated_derivations_taylor_expansion Λ u j b) :=
  pderiv_of_formal_power_series_expansion _ (psi_commutativity Λ u) _ j b

theorem constant_coeff_ring_hom_PQ (P Q : Fin 8 → ℂ) (H : eighteen_var_poly_ring) :
    MvPowerSeries.constantCoeff (ring_hom_from_PQ_to_power_series Λ u P Q H) = combined_aeval P Q H :=
  constant_coeff_of_formal_expansion _ _ H

theorem constant_coeff_ring_hom_R (R : Fin 8 → ℂ) (b : mv_poly_8_vars) :
    MvPowerSeries.constantCoeff (ring_hom_from_good_system_to_power_series Λ u R b) = MvPolynomial.aeval R b :=
  constant_coeff_of_formal_expansion _ _ b

theorem eval_at_inl_equals_P_low (P Q : Fin 8 → ℂ) (i : Fin 4) : combined_aeval P Q (variable_inl i) = P (Fin.castAdd 4 i) := by
  simp [combined_aeval, variable_inl]
theorem eval_at_inr_equals_P_high (P Q : Fin 8 → ℂ) (i : Fin 4) : combined_aeval P Q (variable_inl_shifted i) = P (Fin.natAdd 4 i) := by
  simp [combined_aeval, variable_inl_shifted]
theorem eval_at_inl_equals_Q_low (P Q : Fin 8 → ℂ) (i : Fin 4) : combined_aeval P Q (variable_inr i) = Q (Fin.castAdd 4 i) := by
  simp [combined_aeval, variable_inr]
theorem eval_at_inr_equals_Q_high (P Q : Fin 8 → ℂ) (i : Fin 4) : combined_aeval P Q (coefficient_inl i) = Q (Fin.natAdd 4 i) := by
  simp [combined_aeval, coefficient_inl]

theorem ring_hom_vanishes_on_ideal_iterated_derivations_taylor_expansion (J : Finset (Fin 4)) (P Q : Fin 8 → ℂ)
    (hP : ∀ i ∈ J, P (Fin.natAdd 4 i) ^ 2 = Polynomial.eval (P (Fin.castAdd 4 i)) (Λ.lattice_relation_polynomial_family i))
    (hQ : ∀ i, Q (Fin.natAdd 4 i) ^ 2 = Polynomial.eval (Q (Fin.castAdd 4 i)) (Λ.lattice_relation_polynomial_family i)) :
    ∀ p ∈ isogeny_relation_ideal Λ J, ring_hom_from_PQ_to_power_series Λ u P Q p = 0 := by
  have hle : isogeny_relation_ideal Λ J ≤ RingHom.ker (ring_hom_from_PQ_to_power_series Λ u P Q) := by
    rw [isogeny_relation_ideal, Ideal.span_le]
    rintro p (⟨i, hi, rfl⟩ | ⟨i, rfl⟩)
    · rw [SetLike.mem_coe, RingHom.mem_ker]
      refine formal_expansion_vanishes_on_ker _ _ _ (fun j => derivation_preserves_relation_iterated_derivations_taylor_expansion Λ (phi_j_maps_to_target_set Λ u j) i) ?_
      show combined_aeval P Q _ = 0
      rw [map_sub, map_pow, ← Polynomial.aeval_algHom_apply, eval_at_inl_equals_P_low, eval_at_inr_equals_P_high,
        Polynomial.coe_aeval_eq_eval, hP i hi, sub_self]
    · rw [SetLike.mem_coe, RingHom.mem_ker]
      refine formal_expansion_vanishes_on_ker _ _ _ (fun j => derivation_vanishes_on_cubic_shifted Λ (phi_j_maps_to_target_set Λ u j) i) ?_
      show combined_aeval P Q _ = 0
      rw [map_sub, map_pow, ← Polynomial.aeval_algHom_apply, eval_at_inl_equals_Q_low, eval_at_inr_equals_Q_high,
        Polynomial.coe_aeval_eq_eval, hQ i, sub_self]
  exact fun p hp => hle hp

theorem diff_at_lower_index (P Q : Fin 8 → ℂ) (i : Fin 4) :
    combined_aeval P Q (generator_difference i) = P (Fin.castAdd 4 i) - Q (Fin.castAdd 4 i) := by
  rw [generator_difference, map_sub, eval_at_inl_equals_P_low, eval_at_inl_equals_Q_low]

theorem interpolation_identity_iterated_derivations_taylor_expansion (J : Finset (Fin 4)) (hu : ∀ j, u j ∈ recurrence_seq J) (P Q R : Fin 8 → ℂ)
    (hP : ∀ i ∈ J, P (Fin.natAdd 4 i) ^ 2 = Polynomial.eval (P (Fin.castAdd 4 i)) (Λ.lattice_relation_polynomial_family i))
    (hQ : ∀ i, Q (Fin.natAdd 4 i) ^ 2 = Polynomial.eval (Q (Fin.castAdd 4 i)) (Λ.lattice_relation_polynomial_family i))
    (kernel_nonzero : ∀ i ∈ J, P (Fin.castAdd 4 i) ≠ Q (Fin.castAdd 4 i))
    (h_config_exists : ∀ i ∈ J, R (Fin.castAdd 4 i) = combined_aeval P Q (discriminant_like_polynomial_taylor_shift_ideal_variety l i) * (combined_aeval P Q (generator_difference i))⁻¹ ^ 2)
    (r_eq_aeval_ratio : ∀ i ∈ J, R (Fin.natAdd 4 i) = combined_aeval P Q (weighted_cubic_combination l i) * (combined_aeval P Q (generator_difference i))⁻¹ ^ 3)
    (hoff : ∀ i ∉ J, R (Fin.castAdd 4 i) = Q (Fin.castAdd 4 i) ∧
      R (Fin.natAdd 4 i) = Q (Fin.natAdd 4 i)) (b : mv_poly_8_vars) :
    isogeny_algebra_hom l J (ring_hom_from_PQ_to_power_series Λ u P Q) b = ring_hom_from_good_system_to_power_series Λ u R b := by
  have hu0 : ∀ i ∈ J, MvPowerSeries.constantCoeff (ring_hom_from_PQ_to_power_series Λ u P Q (generator_difference i)) ≠ 0 := by
    intro i hi
    rw [constant_coeff_ring_hom_PQ, diff_at_lower_index]
    exact sub_ne_zero.mpr (kernel_nonzero i hi)
  have hgen : ∀ k, MvPowerSeries.constantCoeff (isogeny_generator_map l J (ring_hom_from_PQ_to_power_series Λ u P Q) k) = R k := by
    intro k
    rcases fin8_decomposition k with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · simp only [isogeny_generator_map, Fin.addCases_left]
      split_ifs with hi
      · rw [map_mul, map_pow, MvPowerSeries.constantCoeff_inv, constant_coeff_ring_hom_PQ, constant_coeff_ring_hom_PQ, h_config_exists i hi]
      · rw [constant_coeff_ring_hom_PQ, eval_at_inl_equals_Q_low, (hoff i hi).1]
    · simp only [isogeny_generator_map, Fin.addCases_right]
      split_ifs with hi
      · rw [map_mul, map_pow, MvPowerSeries.constantCoeff_inv, constant_coeff_ring_hom_PQ, constant_coeff_ring_hom_PQ, r_eq_aeval_ratio i hi]
      · rw [constant_coeff_ring_hom_PQ, eval_at_inr_equals_Q_high, (hoff i hi).2]
  refine power_series_uniqueness_by_derivations (fun j => ⇑(Λ.monomial_weight (extended_coefficient_map Λ u j))) _ _ (fun j b => ?_)
    (fun j b => pderiv_of_ring_hom_R Λ u R j b) (fun b => ?_) b
  · exact isogeny_hom_commutes_with_derivations Λ J (ring_hom_from_PQ_to_power_series Λ u P Q) (extended_derivation_on Λ u) (extended_sum_coefficient_map Λ u) (extended_coefficient_map Λ u) (phi_j_maps_to_target_set Λ u) (sigma_decomposes_as_sum Λ u)
      (component_vanishes_outside_J Λ u J hu) (pderiv_of_ring_hom_PQ Λ u P Q) (iterated_deriv_on_constants _ _) (ring_hom_vanishes_on_ideal_iterated_derivations_taylor_expansion Λ u J P Q hP hQ) hu0 j b
  · rw [isogeny_hom_constant_coeff J (ring_hom_from_PQ_to_power_series Λ u P Q) R hgen, constant_coeff_ring_hom_R]

theorem evaluation_composition_with_spec (P Q : Fin 8 → ℂ) (H : eighteen_var_poly_ring) :
    drop_first_two_vars_ring_hom m (ring_hom_from_PQ_to_power_series Λ u P Q H) =
      taylor_coefficient_map (fun j => Λ.monomial_weight (u j)) (MvPolynomial.aeval P).toRingHom (spec Q H) := by
  show drop_first_two_vars_ring_hom m (taylor_coefficient_map (extended_derivation_on Λ u) (combined_aeval P Q).toRingHom H) = _
  rw [drop_vars_commutes_with_taylor_eval]
  have hδ : (fun j : Fin m => extended_derivation_on Λ u j.succ.succ) = fun j => left_derivation Λ (u j) := by
    funext j; simp [extended_derivation_on, Fin.cons_succ]
  rw [hδ]
  ext μ
  show taylor_coefficient_map _ _ H μ = taylor_coefficient_map _ _ (spec Q H) μ
  unfold taylor_coefficient_map
  rw [iterated_derivation_commutes_with_ring_hom (fun j => Λ.monomial_weight (u j)) (fun j => left_derivation Λ (u j)) (spec Q)
    (fun j b => spec_commutes_with Λ Q (u j) b)]
  congr 1
  exact (spec_equals_combined_aeval P Q _).symm

theorem evaluation_of_constructed_element_iterated_derivations_taylor_expansion (R : Fin 8 → ℂ) (b : mv_poly_8_vars) :
    drop_first_two_vars_ring_hom m (ring_hom_from_good_system_to_power_series Λ u R b) = taylor_coefficient_map (fun j => Λ.monomial_weight (u j)) (MvPolynomial.aeval R).toRingHom b := by
  show drop_first_two_vars_ring_hom m (taylor_coefficient_map (extended_derivation_iterated_derivations_taylor_expansion Λ u) (MvPolynomial.aeval R).toRingHom b) = _
  rw [drop_vars_commutes_with_taylor_eval]
  have hδ : (fun j : Fin m => extended_derivation_iterated_derivations_taylor_expansion Λ u j.succ.succ) = fun j => Λ.monomial_weight (u j) := by
    funext j; simp [extended_derivation_iterated_derivations_taylor_expansion, extended_coefficient_map, Fin.cons_succ]
  rw [hδ]

theorem grading_shift_on_construction (P Q : Fin 8 → ℂ) (κ : Fin 2 → ℕ) (H : eighteen_var_poly_ring) :
    ring_hom_from_PQ_to_power_series Λ u P Q (iterated_derivation_composition_taylor_shift_ideal_variety Λ κ H) = iterated_partial_deriv_iterated_derivations_taylor_expansion (κ 0) (κ 1) (ring_hom_from_PQ_to_power_series Λ u P Q H) := by
  have h0 : ∀ x, MvPowerSeries.pderiv (0 : Fin (m + 2)) (ring_hom_from_PQ_to_power_series Λ u P Q x) =
      ring_hom_from_PQ_to_power_series Λ u P Q (weighted_derivation_taylor_shift_ideal_variety Λ Λ.period_matrix_col0 x) := fun x => by
    rw [pderiv_of_ring_hom_PQ]; simp [extended_derivation_on, Fin.cons_zero]
  have h1 : ∀ x, MvPowerSeries.pderiv ((0 : Fin (m + 1)).succ) (ring_hom_from_PQ_to_power_series Λ u P Q x) =
      ring_hom_from_PQ_to_power_series Λ u P Q (weighted_derivation_taylor_shift_ideal_variety Λ Λ.period_matrix_col1 x) := fun x => by
    rw [pderiv_of_ring_hom_PQ]; simp [extended_derivation_on, Fin.cons_zero, Fin.cons_succ]
  simp only [iterated_partial_deriv_iterated_derivations_taylor_expansion]
  rw [iterate_commutes_with_map _ _ _ h1 (κ 1) H, iterate_commutes_with_map _ _ _ h0 (κ 0)]
  rfl

theorem grading_shift_on_evaluation (R : Fin 8 → ℂ) (κ : Fin 2 → ℕ) (b : mv_poly_8_vars) :
    ring_hom_from_good_system_to_power_series Λ u R (Λ.kaehler_d κ b) = iterated_partial_deriv_iterated_derivations_taylor_expansion (κ 0) (κ 1) (ring_hom_from_good_system_to_power_series Λ u R b) := by
  have h0 : ∀ x, MvPowerSeries.pderiv (0 : Fin (m + 2)) (ring_hom_from_good_system_to_power_series Λ u R x) =
      ring_hom_from_good_system_to_power_series Λ u R (Λ.monomial_weight Λ.period_matrix_col0 x) := fun x => by
    rw [pderiv_of_ring_hom_R]; simp [extended_derivation_iterated_derivations_taylor_expansion, extended_coefficient_map, Fin.cons_zero]
  have h1 : ∀ x, MvPowerSeries.pderiv ((0 : Fin (m + 1)).succ) (ring_hom_from_good_system_to_power_series Λ u R x) =
      ring_hom_from_good_system_to_power_series Λ u R (Λ.monomial_weight Λ.period_matrix_col1 x) := fun x => by
    rw [pderiv_of_ring_hom_R]; simp [extended_derivation_iterated_derivations_taylor_expansion, extended_coefficient_map, Fin.cons_zero, Fin.cons_succ]
  simp only [iterated_partial_deriv_iterated_derivations_taylor_expansion]
  rw [iterate_commutes_with_map _ _ _ h1 (κ 1) b, iterate_commutes_with_map _ _ _ h0 (κ 0)]
  rfl

end Local

end

end elliptic_torsion_conjecture.weierstrass_period_bounds.iterated_derivations_taylor_expansion

namespace elliptic_torsion_conjecture.weierstrass_period_bounds.iterated_derivations_taylor_expansion

open elliptic_torsion_conjecture.weierstrass_period_bounds elliptic_torsion_conjecture.weierstrass_period_bounds.Z MvPolynomial

noncomputable section

theorem half_not_in_lattice {L : PeriodPair} {w : ℂ} (h : 2 * w ∉ L.lattice) : w ∉ L.lattice := by
  intro hw
  apply h
  rw [two_mul]
  exact L.lattice.add_mem hw hw

theorem diff_squared_formula {l : ℂ} (P Q : Fin 8 → ℂ) (i : Fin 4) :
    combined_aeval P Q (discriminant_like_polynomial_taylor_shift_ideal_variety l i) = (P (Fin.natAdd 4 i) - Q (Fin.natAdd 4 i)) ^ 2 -
      (a_le_t_minus_invR_times_J_t_eq_one l + P (Fin.castAdd 4 i) + Q (Fin.castAdd 4 i)) *
        (P (Fin.castAdd 4 i) - Q (Fin.castAdd 4 i)) ^ 2 := by
  rw [discriminant_like_polynomial_taylor_shift_ideal_variety]
  simp only [map_sub, map_mul, map_pow, map_add, eval_at_inl_equals_P_low, eval_at_inr_equals_P_high, eval_at_inl_equals_Q_low, eval_at_inr_equals_Q_high,
    MvPolynomial.algHom_C, Algebra.algebraMap_self, RingHom.id_apply]

theorem diff_cubed_formula {l : ℂ} (P Q : Fin 8 → ℂ) (i : Fin 4) :
    combined_aeval P Q (weighted_cubic_combination l i) = -(P (Fin.natAdd 4 i) * (P (Fin.castAdd 4 i) - Q (Fin.castAdd 4 i)) ^ 3 +
      (P (Fin.natAdd 4 i) - Q (Fin.natAdd 4 i)) *
        (((P (Fin.natAdd 4 i) - Q (Fin.natAdd 4 i)) ^ 2 -
          (a_le_t_minus_invR_times_J_t_eq_one l + P (Fin.castAdd 4 i) + Q (Fin.castAdd 4 i)) *
            (P (Fin.castAdd 4 i) - Q (Fin.castAdd 4 i)) ^ 2) -
          P (Fin.castAdd 4 i) * (P (Fin.castAdd 4 i) - Q (Fin.castAdd 4 i)) ^ 2)) := by
  rw [weighted_cubic_combination]
  simp only [map_neg, map_add, map_mul, map_pow, map_sub, eval_at_inl_equals_P_low, eval_at_inr_equals_P_high, eval_at_inr_equals_Q_high,
    diff_at_lower_index, diff_squared_formula]

theorem ideal_membership_and_spanning {l : ℂ} (Λ : lattice_relation_data l) (F : MvPolynomial (Fin 4) ℂ) (D n : ℕ) (p : Ideal mv_poly_8_vars)
    (J : Finset (Fin 4)) (Γ : Finset (Fin 4 → ℂ)) (p1 : Fin 4 → ℂ) {m : ℕ}
    (u : Fin m → Fin 4 → ℂ) (total_coeff_degree : ∀ i, F.degreeOf i < D) (u_in_recurrence : ∀ j, u j ∈ recurrence_seq J)
    (hΓ : ∀ γ ∈ Γ, γ ∈ recurrence_seq J) (hgen : span_relation_weighted_sum_generators Λ p J Γ p1) (γ : Fin 4 → ℂ) (hγ : γ ∈ Γ)
    (z : Fin 4 → ℂ) (hz : good_sequence_properties Λ p J Γ p1 z) :
    (∀ κ : Fin 2 → ℕ, κ 0 + κ 1 ≤ n →
      taylor_series_from_vectors Λ u (p1 + γ) (spec (Λ.teichmuller_product (z - p1)) (iterated_derivation_composition_taylor_shift_ideal_variety Λ κ (large_params_struct l J D F))) ∈
        ideal_from_taylor_shifts Λ F n p J Γ p1 u γ) ∧
    (∀ b ∈ extended_ideal_taylor_shift_ideal_variety Λ F n, taylor_series_from_vectors Λ u (z + γ) b ∈
      Ideal.span (taylor_series_from_vectors Λ u (p1 + γ) '' target_set_definition Λ F D n p J Γ p1)) := by
  have h_nonlattice_tuple : nonlattice_tuple Λ (z + γ) := (hz.2.2 γ hγ).1
  have hP : ∀ i ∈ J, Λ.teichmuller_product (p1 + γ) (Fin.natAdd 4 i) ^ 2 =
      Polynomial.eval (Λ.teichmuller_product (p1 + γ) (Fin.castAdd 4 i)) (Λ.lattice_relation_polynomial_family i) := by
    intro i hi
    rw [weierstrass_p_lattice_differentiation.lambert_series_cast_add_eval, weierstrass_p_lattice_differentiation.lambert_series_nat_add_eval]
    exact weierstrass_ode Λ i _ (half_not_in_lattice ((hgen.2 i hi).1 γ hγ))
  have hQ : ∀ i, Λ.teichmuller_product (z - p1) (Fin.natAdd 4 i) ^ 2 =
      Polynomial.eval (Λ.teichmuller_product (z - p1) (Fin.castAdd 4 i)) (Λ.lattice_relation_polynomial_family i) := by
    intro i
    rw [weierstrass_p_lattice_differentiation.lambert_series_cast_add_eval, weierstrass_p_lattice_differentiation.lambert_series_nat_add_eval]
    exact weierstrass_ode Λ i _ (hz.2.1 i)
  have kernel_nonzero : ∀ i ∈ J, Λ.teichmuller_product (p1 + γ) (Fin.castAdd 4 i) ≠ Λ.teichmuller_product (z - p1) (Fin.castAdd 4 i) := by
    intro i hi
    rw [weierstrass_p_lattice_differentiation.lambert_series_cast_add_eval, weierstrass_p_lattice_differentiation.lambert_series_cast_add_eval]
    exact (hz.2.2 γ hγ).2 i hi
  have hsum : ∀ i, (z + γ) i = (p1 + γ) i + (z - p1) i := fun i => by
    simp only [Pi.add_apply, Pi.sub_apply]; ring
  have h_isogeny_formula := fun i (hi : i ∈ J) => isogeny_addition_formula Λ i ((p1 + γ) i) ((z - p1) i)
    (half_not_in_lattice ((hgen.2 i hi).1 γ hγ)) (hz.2.1 i) (by rw [← hsum]; exact h_nonlattice_tuple i)
    ((hz.2.2 γ hγ).2 i hi)
  have h_config_exists : ∀ i ∈ J, Λ.teichmuller_product (z + γ) (Fin.castAdd 4 i) =
      combined_aeval (Λ.teichmuller_product (p1 + γ)) (Λ.teichmuller_product (z - p1)) (discriminant_like_polynomial_taylor_shift_ideal_variety l i) *
        (combined_aeval (Λ.teichmuller_product (p1 + γ)) (Λ.teichmuller_product (z - p1)) (generator_difference i))⁻¹ ^ 2 := by
    intro i hi
    rw [diff_squared_formula, diff_at_lower_index]
    simp only [weierstrass_p_lattice_differentiation.lambert_series_cast_add_eval, weierstrass_p_lattice_differentiation.lambert_series_nat_add_eval]
    rw [hsum, (h_isogeny_formula i hi).1]
  have r_eq_aeval_ratio : ∀ i ∈ J, Λ.teichmuller_product (z + γ) (Fin.natAdd 4 i) =
      combined_aeval (Λ.teichmuller_product (p1 + γ)) (Λ.teichmuller_product (z - p1)) (weighted_cubic_combination l i) *
        (combined_aeval (Λ.teichmuller_product (p1 + γ)) (Λ.teichmuller_product (z - p1)) (generator_difference i))⁻¹ ^ 3 := by
    intro i hi
    rw [diff_cubed_formula, diff_at_lower_index]
    simp only [weierstrass_p_lattice_differentiation.lambert_series_cast_add_eval, weierstrass_p_lattice_differentiation.lambert_series_nat_add_eval]
    rw [hsum, (h_isogeny_formula i hi).2]
  have hoff : ∀ i ∉ J, Λ.teichmuller_product (z + γ) (Fin.castAdd 4 i) = Λ.teichmuller_product (z - p1) (Fin.castAdd 4 i) ∧
      Λ.teichmuller_product (z + γ) (Fin.natAdd 4 i) = Λ.teichmuller_product (z - p1) (Fin.natAdd 4 i) := by
    intro i hi
    have h_lt_self : γ i = 0 := hΓ γ hγ i hi
    have hpi : p1 i = 0 := hgen.1 i hi
    have e : (z + γ) i = (z - p1) i := by simp [h_lt_self, hpi]
    refine ⟨?_, ?_⟩
    · rw [weierstrass_p_lattice_differentiation.lambert_series_cast_add_eval, weierstrass_p_lattice_differentiation.lambert_series_cast_add_eval, e]
    · rw [weierstrass_p_lattice_differentiation.lambert_series_nat_add_eval, weierstrass_p_lattice_differentiation.lambert_series_nat_add_eval, e]
  have h_inverse_2 := interpolation_identity_iterated_derivations_taylor_expansion Λ u J u_in_recurrence _ _ _ hP hQ kernel_nonzero h_config_exists r_eq_aeval_ratio hoff
  have h_energy_bound : ∀ i ∈ J, ring_hom_from_PQ_to_power_series Λ u (Λ.teichmuller_product (p1 + γ)) (Λ.teichmuller_product (z - p1)) (generator_difference i) *
      (ring_hom_from_PQ_to_power_series Λ u (Λ.teichmuller_product (p1 + γ)) (Λ.teichmuller_product (z - p1)) (generator_difference i))⁻¹ = 1 := fun i hi =>
    MvPowerSeries.mul_inv_cancel _ (by rw [constant_coeff_ring_hom_PQ, diff_at_lower_index]; exact sub_ne_zero.mpr (kernel_nonzero i hi))
  have hnum := power_bound_d43 (l := l) (ring_hom_from_PQ_to_power_series Λ u (Λ.teichmuller_product (p1 + γ)) (Λ.teichmuller_product (z - p1))) (iterated_deriv_on_constants _ _) J D F
    total_coeff_degree h_energy_bound
  rw [h_inverse_2] at hnum
  have h_denom_witness : MvPowerSeries.constantCoeff
      (ring_hom_from_PQ_to_power_series Λ u (Λ.teichmuller_product (p1 + γ)) (Λ.teichmuller_product (z - p1)) (defect_product_over_subset J D)) ≠ 0 := by
    rw [constant_coeff_ring_hom_PQ, defect_product_over_subset, map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i hi => by
      rw [map_pow, diff_at_lower_index]; exact pow_ne_zero _ (sub_ne_zero.mpr (kernel_nonzero i hi))
  have inv_differentiable := MvPowerSeries.mul_inv_cancel _ h_denom_witness
  have h_ring_hom_eq : ring_hom_from_good_system_to_power_series Λ u (Λ.teichmuller_product (z + γ)) (rename_low_vars F) =
      (ring_hom_from_PQ_to_power_series Λ u (Λ.teichmuller_product (p1 + γ)) (Λ.teichmuller_product (z - p1)) (defect_product_over_subset J D))⁻¹ *
        ring_hom_from_PQ_to_power_series Λ u (Λ.teichmuller_product (p1 + γ)) (Λ.teichmuller_product (z - p1)) (large_params_struct l J D F) := by
    rw [hnum]
    linear_combination (-(ring_hom_from_good_system_to_power_series Λ u (Λ.teichmuller_product (z + γ)) (rename_low_vars F))) * inv_differentiable
  have h_conjugation : ∀ H, taylor_series_from_vectors Λ u (p1 + γ) (spec (Λ.teichmuller_product (z - p1)) H) =
      drop_first_two_vars_ring_hom m (ring_hom_from_PQ_to_power_series Λ u (Λ.teichmuller_product (p1 + γ)) (Λ.teichmuller_product (z - p1)) H) := fun H =>
    (evaluation_composition_with_spec Λ u _ _ H).symm
  have h_taylor_eq : ∀ b, taylor_series_from_vectors Λ u (z + γ) b = drop_first_two_vars_ring_hom m (ring_hom_from_good_system_to_power_series Λ u (Λ.teichmuller_product (z + γ)) b) := fun b =>
    (evaluation_of_constructed_element_iterated_derivations_taylor_expansion Λ u _ b).symm
  have h_log_le_linear : ∀ a' b', drop_first_two_vars_ring_hom m (iterated_partial_deriv_iterated_derivations_taylor_expansion a' b' (ring_hom_from_good_system_to_power_series Λ u (Λ.teichmuller_product (z + γ)) (rename_low_vars F))) =
      taylor_series_from_vectors Λ u (z + γ) (Λ.kaehler_d ![a', b'] (rename_low_vars F)) := by
    intro a' b'
    have h2 := grading_shift_on_evaluation Λ u (Λ.teichmuller_product (z + γ)) ![a', b'] (rename_low_vars F)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h2
    rw [h_taylor_eq, h2]
  have h_val_nonneg : ∀ a' b', drop_first_two_vars_ring_hom m (iterated_partial_deriv_iterated_derivations_taylor_expansion a' b' (ring_hom_from_PQ_to_power_series Λ u (Λ.teichmuller_product (p1 + γ)) (Λ.teichmuller_product (z - p1)) (large_params_struct l J D F))) =
      taylor_series_from_vectors Λ u (p1 + γ) (spec (Λ.teichmuller_product (z - p1)) (iterated_derivation_composition_taylor_shift_ideal_variety Λ ![a', b'] (large_params_struct l J D F))) := by
    intro a' b'
    have h2 := grading_shift_on_construction Λ u (Λ.teichmuller_product (p1 + γ)) (Λ.teichmuller_product (z - p1)) ![a', b'] (large_params_struct l J D F)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h2
    rw [h_conjugation, h2]
  refine ⟨fun κ hκ => ?_, fun b hb => ?_⟩
  · rw [h_conjugation, grading_shift_on_construction, hnum]
    refine Ideal.span_le.mpr ?_ (drop_vars_product_deriv_bound _ _ _ _)
    rintro _ ⟨a', b', ha, hb, rfl⟩
    rw [h_log_le_linear]
    refine Ideal.subset_span ⟨z, _, hz, ?_, rfl⟩
    unfold extended_ideal_taylor_shift_ideal_variety
    exact Ideal.mem_sup_right (Ideal.subset_span ⟨![a', b'], by simp; omega, rfl⟩)
  · unfold extended_ideal_taylor_shift_ideal_variety at hb
    obtain ⟨y, hy, w, hw, rfl⟩ := Submodule.mem_sup.mp hb
    have hE : ∀ c, taylor_series_from_vectors Λ u (z + γ) c =
        iterated_derivations.ring_hom_to_power_series (fun j => Λ.monomial_weight (u j)) (MvPolynomial.aeval (Λ.teichmuller_product (z + γ))).toRingHom c :=
      fun c => rfl
    rw [hE, map_add]
    have hy0 : iterated_derivations.ring_hom_to_power_series (fun j => Λ.monomial_weight (u j))
        (MvPolynomial.aeval (Λ.teichmuller_product (z + γ))).toRingHom y = 0 := by
      have hle : base_ideal Λ ≤ RingHom.ker (iterated_derivations.ring_hom_to_power_series (fun j => Λ.monomial_weight (u j))
          (MvPolynomial.aeval (Λ.teichmuller_product (z + γ))).toRingHom) := by
        rw [base_ideal, Ideal.span_le]
        rintro _ ⟨i, rfl⟩
        rw [SetLike.mem_coe, RingHom.mem_ker]
        refine formal_expansion_vanishes_on_ker _ _ _ (fun j => weierstrass_p_equation Λ (u j) i) ?_
        exact Z_property_3 l Λ (z + γ) h_nonlattice_tuple _ (Ideal.subset_span ⟨i, rfl⟩)
      exact hle hy
    rw [hy0, zero_add]
    have height_invariance_under_field_embedding := Ideal.mem_map_of_mem (iterated_derivations.ring_hom_to_power_series (fun j => Λ.monomial_weight (u j))
      (MvPolynomial.aeval (Λ.teichmuller_product (z + γ))).toRingHom) hw
    rw [Ideal.map_span] at height_invariance_under_field_embedding
    refine Ideal.span_le.mpr ?_ height_invariance_under_field_embedding
    rintro _ ⟨s, ⟨κ, hκ, rfl⟩, rfl⟩
    rw [← hE, h_taylor_eq, grading_shift_on_evaluation, h_ring_hom_eq]
    refine Ideal.span_le.mpr ?_ (drop_vars_product_deriv_bound _ _ _ _)
    rintro _ ⟨a', b', ha, hb', rfl⟩
    rw [h_val_nonneg]
    refine Ideal.subset_span ⟨_, ⟨![a', b'], z, by simp; omega, hz, rfl⟩, rfl⟩

end

end elliptic_torsion_conjecture.weierstrass_period_bounds.iterated_derivations_taylor_expansion

namespace elliptic_torsion_conjecture.weierstrass_period_bounds

theorem namespace_composition_weierstrass_period_bounds : elliptic_torsion_conjecture.weierstrass_period_bounds.Z.ideal_span_identity := by
  intro _ l Λ F D n p J Γ p1 m u total_coeff_degree u_in_recurrence hΓ hgen γ hγ
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨b, ⟨κ, z, hκ, hz, rfl⟩, rfl⟩
    exact (iterated_derivations_taylor_expansion.ideal_membership_and_spanning Λ F D n p J Γ p1 u total_coeff_degree u_in_recurrence hΓ hgen γ hγ z hz).1 κ hκ
  · rw [elliptic_torsion_conjecture.weierstrass_period_bounds.Z.ideal_from_taylor_shifts, Ideal.span_le]
    rintro _ ⟨z, b, hz, hb, rfl⟩
    exact (iterated_derivations_taylor_expansion.ideal_membership_and_spanning Λ F D n p J Γ p1 u total_coeff_degree u_in_recurrence hΓ hgen γ hγ z hz).2 b hb

end elliptic_torsion_conjecture.weierstrass_period_bounds
