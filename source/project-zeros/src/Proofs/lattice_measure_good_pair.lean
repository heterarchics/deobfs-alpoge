module
public import Proofs.gauss_sum_approximation_2
public import Proofs.measure_lift_carry_bounds
public import Proofs.uniform_random_preservation
public import Proofs.renaming_dependent_functions

@[expose] public section

open MeasureTheory
noncomputable section
open scoped BigOperators
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant probabilistic_independence_bounds independent_family_measure

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]

namespace filter_measure_lattice

theorem property_preserved_under_unit_reindexing {Γ : Type} [Fintype Γ] {Z : product_finite_type → Γ} (h : uniform_random_variable Z) : uniform_random_variable fun o (_ : Unit) => Z o := by
  let e : Γ ≃ (Unit → Γ) :=
    { toFun := fun x _ => x, invFun := fun f => f (), left_inv := fun _ => rfl,
      right_inv := fun f => funext fun u => by cases u; rfl }
  exact independent_family_measure.indep_equiv_map h e

theorem filter_measure_monotone_filter_measure_lattice {A B : product_finite_type → Prop} (h : ∀ o, A o → B o) : probability_x A ≤ probability_x B :=
  measureReal_mono fun o ho => h o ho

theorem filter_measure_nonneg (A : product_finite_type → Prop) : 0 ≤ probability_x A := by
  unfold probability_x
  exact measureReal_nonneg

theorem basis_repr_rounding (b : Module.Basis D ℤ O) {q : ℕ} (x : vec_mod_q D q) (j : D) :
    b.repr (lift_vec_to_O b x) j = ((x j).val : ℤ) := by
  rw [lift_vec_to_O, map_sum, Finsupp.finsetSum_apply]
  simp only [map_zsmul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem basis_scaled_element_weight_bound (b : Module.Basis D ℤ O) {q : ℕ} [NeZero q] (n : ℕ) (y : vec_mod_q D q) :
    basis_repr_max_nat_abs b (((n : ℤ) : O) * lift_vec_to_O b y) ≤ n * q := by
  unfold basis_repr_max_nat_abs
  refine Finset.sup_le fun j _ => ?_
  rw [← zsmul_eq_mul, map_zsmul, Finsupp.smul_apply, basis_repr_rounding, smul_eq_mul, Int.natAbs_mul]
  simp only [Int.natAbs_natCast]
  exact Nat.mul_le_mul_left _ (ZMod.val_lt _).le

end filter_measure_lattice

theorem exists_good_pair (q₁ dehydrate_polynomial : ℕ) [NeZero q₁] [NeZero dehydrate_polynomial] :
    ∃ (X : product_finite_type → vec_mod_q D q₁) (Y : product_finite_type → vec_mod_q D dehydrate_polynomial), uniform_random_variable (shifted_pair X Y) ∧ Loc (shifted_pair X Y) := by
  obtain ⟨E, J, -, hE, -⟩ := exists_power_r_divisors (vec_mod_q D q₁ × vec_mod_q D dehydrate_polynomial) ∅
  exact ⟨fun ω => (E ω).1, fun ω => (E ω).2, hE, hE.1⟩

theorem scaling_preserves_good_pair (b : Module.Basis D ℤ O) {q₁ dehydrate_polynomial : ℕ} [NeZero q₁] [NeZero dehydrate_polynomial] {X : product_finite_type → vec_mod_q D q₁}
    {Y : product_finite_type → vec_mod_q D dehydrate_polynomial} (h : uniform_random_variable (shifted_pair X Y)) (k : O) :
    uniform_random_variable (fun o => add_basis_repr_to_zmod b (X o) (k * lift_vec_to_O b (Y o))) := by
  obtain ⟨hX, -, hXY⟩ := indep_pair_iff_probabilistic_independence_bounds_3.mp h
  exact (Indep.rel_update hX hXY fun y => Equiv.addRight (basis_repr_to_zmod b q₁ (k * lift_vec_to_O b y))).1

theorem scaling_preserves_loc (b : Module.Basis D ℤ O) {q₁ dehydrate_polynomial : ℕ} {X : product_finite_type → vec_mod_q D q₁} {Y : product_finite_type → vec_mod_q D dehydrate_polynomial}
    (h : Loc (shifted_pair X Y)) (k : O) :
    Loc (fun o => lift_vec_to_O b (add_basis_repr_to_zmod b (X o) (k * lift_vec_to_O b (Y o)))) := by
  obtain ⟨I, hI⟩ := h
  refine ⟨I, fun x y hxy => ?_⟩
  have he := hI hxy
  simp only [shifted_pair, Prod.mk.injEq] at he
  simp only [he.1, he.2]

theorem exists_modular_approximation_field_valuation_galois (b : Module.Basis D ℤ O) {q₁ dehydrate_polynomial : ℕ} [NeZero q₁] [NeZero dehydrate_polynomial]
    {X : product_finite_type → vec_mod_q D q₁} {Y : product_finite_type → vec_mod_q D dehydrate_polynomial} (hXY : uniform_random_variable (shifted_pair X Y)) {m : ℕ} [NeZero m]
    (ρ : O →+* ZMod m) (hρ : ∃ j, IsUnit (ρ (b j))) (hm₁ : m ≤ q₁) (map_witt_vector_eq : m ≤ dehydrate_polynomial) :
    ∃ E₆ E' : product_finite_type → ZMod m, uniform_random_variable (shifted_pair E₆ E') ∧
      Indep E' (shifted_pair (fun o => lift_vec_to_O b (add_basis_repr_to_zmod b (X o) (6 * lift_vec_to_O b (Y o)))) E₆) ∧
      probability_x (fun ω => E₆ ω ≠ ρ (lift_vec_to_O b (add_basis_repr_to_zmod b (X ω) (6 * lift_vec_to_O b (Y ω))))) ≤ (m : ℝ) / q₁ ∧
      probability_x (fun ω => E' ω ≠ ρ (lift_vec_to_O b (Y ω))) ≤ (m : ℝ) / dehydrate_polynomial := by
  classical
  obtain ⟨hX, hY, indep_pair_2⟩ := indep_pair_iff_probabilistic_independence_bounds_3.mp hXY
  set Z : product_finite_type → vec_mod_q D q₁ := fun o => add_basis_repr_to_zmod b (X o) (6 * lift_vec_to_O b (Y o)) with z_def_4
  have one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z ∧ Indep Z Y := Indep.rel_update hX indep_pair_2 fun y => Equiv.addRight (basis_repr_to_zmod b q₁ (6 * lift_vec_to_O b y))
  obtain ⟨Θ, _, _, _, E, Q, dec, -, h_frobenius_defect_eq, h_adjoin_le_q, hind, h_sum_bound_3⟩ :=
    main_construction_field_valuation_galois (σ := Unit) b ρ hρ (q := fun _ => q₁) (X := fun _ => Z)
      (filter_measure_lattice.property_preserved_under_unit_reindexing one_point_weighted_sum_probabilistic_independence_bounds.1) hY.1 (one_point_weighted_sum_probabilistic_independence_bounds.2.mono (fun ω ω' e => funext fun _ => e) (independent_family_measure.indep_self Y))
      (fun _ => hm₁)
  have h_e6_ne_zero : uniform_random_variable (E ()) := by
    have h1 := independent_family_measure.indep_equiv_map h_adjoin_le_q (Equiv.funUnique Unit (ZMod m × Θ ()))
    exact (indep_pair_iff_probabilistic_independence_bounds_3.mp h1).1
  have hYW : Indep Y (shifted_pair Z (E ())) := by
    refine hind.symm.mono (independent_family_measure.indep_self Y) ?_
    intro ω ω' e
    simp only [Prod.mk.injEq] at e
    exact Prod.ext (congrFun e.1 ()) (congrFun e.2.1 ())
  obtain ⟨tiling_type, _, _, _, E', Q', eigenvalue_2_decomposition_partial, -, residue_map_decomp, eigenvalue_bound, aeval_injective, h_sum_bound_16⟩ :=
    main_construction_field_valuation_galois (σ := Unit) b ρ hρ (q := fun _ => dehydrate_polynomial) (X := fun _ => Y)
      (filter_measure_lattice.property_preserved_under_unit_reindexing hY) (one_point_weighted_sum_probabilistic_independence_bounds.1.1.shifted_pair h_e6_ne_zero.1)
      (hYW.mono (fun ω ω' e => funext fun _ => e) (independent_family_measure.indep_self _)) (fun _ => map_witt_vector_eq)
  have h_k_exists_2 : uniform_random_variable (E' ()) := by
    have h1 := independent_family_measure.indep_equiv_map eigenvalue_bound (Equiv.funUnique Unit (ZMod m × tiling_type ()))
    exact (indep_pair_iff_probabilistic_independence_bounds_3.mp h1).1
  have h_finitely_generated : measurable_wrt (E' ()) (fun o => ((fun _ : Unit => Y o), (fun α => E' α o), (fun α => Q' α o))) := by
    intro ω ω' e
    simp only [Prod.mk.injEq] at e
    exact congrFun e.2.1 ()
  have indep_shifted_pair_12 : Indep (E' ()) (shifted_pair (fun o => lift_vec_to_O b (Z o)) (E ())) := by
    refine aeval_injective.mono h_finitely_generated ?_
    intro ω ω' e
    simp only [shifted_pair, Prod.mk.injEq] at e ⊢
    exact ⟨by rw [e.1], e.2⟩
  have a6_ne_zero : Indep (E ()) (E' ()) :=
    (aeval_injective.mono h_finitely_generated (independent_family_measure.indep_right Z (E ()))).symm
  refine ⟨E (), E' (), indep_pair_iff_probabilistic_independence_bounds_3.mpr ⟨h_e6_ne_zero, h_k_exists_2, a6_ne_zero⟩, indep_shifted_pair_12, ?_, ?_⟩
  · refine le_trans (filter_measure_lattice.filter_measure_monotone_filter_measure_lattice (B := fun o => Z o ≠ dec () (E () o, Q () o)) fun ω h he => h ?_) (h_sum_bound_3 ())
    show E () ω = ρ (lift_vec_to_O b (Z ω))
    rw [he, h_frobenius_defect_eq]
  · refine le_trans (filter_measure_lattice.filter_measure_monotone_filter_measure_lattice (B := fun o => Y o ≠ eigenvalue_2_decomposition_partial () (E' () o, Q' () o)) fun ω h he => h ?_) (h_sum_bound_16 ())
    rw [he, residue_map_decomp]

theorem measure_bound_for_linear_combination (b : Module.Basis D ℤ O) {q₁ dehydrate_polynomial : ℕ} [NeZero q₁] [NeZero dehydrate_polynomial]
    {X : product_finite_type → vec_mod_q D q₁} {Y : product_finite_type → vec_mod_q D dehydrate_polynomial} (hXY : uniform_random_variable (shifted_pair X Y)) {m : ℕ} [NeZero m]
    (ρ : O →+* ZMod m) {E₆ E' : product_finite_type → ZMod m} (v : ℕ) (boolean_component_weight : v ≤ 6) :
    probability_x (fun ω => E₆ ω - ((6 - v : ℕ) : ZMod m) * E' ω ≠
                   ρ (lift_vec_to_O b (add_basis_repr_to_zmod b (X ω) (((v : ℤ) : O) * lift_vec_to_O b (Y ω))))) ≤
      probability_x (fun ω => E₆ ω ≠ ρ (lift_vec_to_O b (add_basis_repr_to_zmod b (X ω) (6 * lift_vec_to_O b (Y ω))))) +
        probability_x (fun ω => E' ω ≠ ρ (lift_vec_to_O b (Y ω))) + 12 * Fintype.card D * (dehydrate_polynomial : ℝ) / q₁ := by
  classical
  obtain ⟨hX, -, indep_pair_2⟩ := indep_pair_iff_probabilistic_independence_bounds_3.mp hXY
  have hq : (0 : ℝ) < q₁ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q₁)
  have wrap : ∀ n : ℕ, n ≤ 6 → probability_x (fun ω => lift_vec_to_O b (add_basis_repr_to_zmod b (X ω) (((n : ℤ) : O) * lift_vec_to_O b (Y ω))) ≠
      lift_vec_to_O b (X ω) + ((n : ℤ) : O) * lift_vec_to_O b (Y ω)) ≤ 6 * Fintype.card D * (dehydrate_polynomial : ℝ) / q₁ := by
    intro n hn
    refine (lift_carry_failure_bound b hX (t := fun ω => ((n : ℤ) : O) * lift_vec_to_O b (Y ω))
      (indep_pair_2.mono (independent_family_measure.indep_self X) fun ω ω' e => by simp only [e]) (B := n * dehydrate_polynomial)
      fun ω => filter_measure_lattice.basis_scaled_element_weight_bound b n (Y ω)).trans ?_
    rw [div_le_div_iff_of_pos_right hq]
    push_cast
    have hn' : (n : ℝ) ≤ 6 := by exact_mod_cast hn
    have h0 : (0 : ℝ) ≤ (Fintype.card D : ℝ) * dehydrate_polynomial := by positivity
    nlinarith
  have reduction_coordinate_height_dichotomy : (((6 : ℕ) : ℤ) : O) = 6 := by norm_num
  have extended_weight_root_height_bounds_3 := wrap 6 le_rfl
  simp only [reduction_coordinate_height_dichotomy] at extended_weight_root_height_bounds_3
  have index_map_apply := wrap v boolean_component_weight
  have key : ∀ ω, ¬(E₆ ω ≠ ρ (lift_vec_to_O b (add_basis_repr_to_zmod b (X ω) (6 * lift_vec_to_O b (Y ω)))) ∨ E' ω ≠ ρ (lift_vec_to_O b (Y ω))) →
      ¬(lift_vec_to_O b (add_basis_repr_to_zmod b (X ω) (6 * lift_vec_to_O b (Y ω))) ≠ lift_vec_to_O b (X ω) + 6 * lift_vec_to_O b (Y ω) ∨
        lift_vec_to_O b (add_basis_repr_to_zmod b (X ω) (((v : ℤ) : O) * lift_vec_to_O b (Y ω))) ≠ lift_vec_to_O b (X ω) + ((v : ℤ) : O) * lift_vec_to_O b (Y ω)) →
      ¬(E₆ ω - ((6 - v : ℕ) : ZMod m) * E' ω ≠ ρ (lift_vec_to_O b (add_basis_repr_to_zmod b (X ω) (((v : ℤ) : O) * lift_vec_to_O b (Y ω))))) := by
    intro ω hBC hW
    push_neg at hBC hW ⊢
    rw [hW.2, hBC.1, hW.1, hBC.2]
    simp only [map_add, map_mul, map_intCast, map_ofNat]
    rw [Nat.cast_sub boolean_component_weight]
    push_cast
    ring
  have h1 := entropy_decomposition_determinant.probabilistic_independence_bounds.modular_update_probability.measure_subadditivity_union key
  have h2 := entropy_decomposition_determinant.probabilistic_independence_bounds.modular_update_probability.measure_subadditivity_union
    (A := fun ω => E₆ ω ≠ ρ (lift_vec_to_O b (add_basis_repr_to_zmod b (X ω) (6 * lift_vec_to_O b (Y ω)))) ∨ E' ω ≠ ρ (lift_vec_to_O b (Y ω)))
    (B := fun ω => E₆ ω ≠ ρ (lift_vec_to_O b (add_basis_repr_to_zmod b (X ω) (6 * lift_vec_to_O b (Y ω)))))
    (C := fun ω => E' ω ≠ ρ (lift_vec_to_O b (Y ω))) fun ω hb hc h => h.elim hb hc
  have h3 := entropy_decomposition_determinant.probabilistic_independence_bounds.modular_update_probability.measure_subadditivity_union
    (A := fun ω => lift_vec_to_O b (add_basis_repr_to_zmod b (X ω) (6 * lift_vec_to_O b (Y ω))) ≠ lift_vec_to_O b (X ω) + 6 * lift_vec_to_O b (Y ω) ∨
        lift_vec_to_O b (add_basis_repr_to_zmod b (X ω) (((v : ℤ) : O) * lift_vec_to_O b (Y ω))) ≠ lift_vec_to_O b (X ω) + ((v : ℤ) : O) * lift_vec_to_O b (Y ω))
    (B := fun ω => lift_vec_to_O b (add_basis_repr_to_zmod b (X ω) (6 * lift_vec_to_O b (Y ω))) ≠ lift_vec_to_O b (X ω) + 6 * lift_vec_to_O b (Y ω))
    (C := fun ω => lift_vec_to_O b (add_basis_repr_to_zmod b (X ω) (((v : ℤ) : O) * lift_vec_to_O b (Y ω))) ≠ lift_vec_to_O b (X ω) + ((v : ℤ) : O) * lift_vec_to_O b (Y ω))
    fun ω hb hc h => h.elim hb hc
  have h_off_diag_zero_2 : 12 * (Fintype.card D : ℝ) * dehydrate_polynomial / q₁ =
      6 * Fintype.card D * (dehydrate_polynomial : ℝ) / q₁ + 6 * Fintype.card D * (dehydrate_polynomial : ℝ) / q₁ := by ring
  linarith

theorem from_measure_bound (b : Module.Basis D ℤ O) {q₁ dehydrate_polynomial : ℕ} [NeZero q₁] [NeZero dehydrate_polynomial]
    {X : product_finite_type → vec_mod_q D q₁} {Y : product_finite_type → vec_mod_q D dehydrate_polynomial} (hXY : uniform_random_variable (shifted_pair X Y)) {m : ℕ} [NeZero m]
    (ρ : O →+* ZMod m) {E₆ E' : product_finite_type → ZMod m} (hE : uniform_random_variable (shifted_pair E₆ E')) {τ : ℝ}
    (hτ : probability_x (fun ω => E₆ ω ≠ ρ (lift_vec_to_O b (add_basis_repr_to_zmod b (X ω) (6 * lift_vec_to_O b (Y ω))))) +
      probability_x (fun ω => E' ω ≠ ρ (lift_vec_to_O b (Y ω))) + 12 * Fintype.card D * (dehydrate_polynomial : ℝ) / q₁ ≤ τ) (v : ℕ) (boolean_component_weight : v ≤ 6) :
    field_approximation_property ρ τ (fun (_ : Unit) ω => E₆ ω - ((6 - v : ℕ) : ZMod m) * E' ω)
      (fun _ ω => lift_vec_to_O b (add_basis_repr_to_zmod b (X ω) (((v : ℤ) : O) * lift_vec_to_O b (Y ω)))) := by
  obtain ⟨reduction_coordinate_height_dichotomy, -, a6_ne_zero⟩ := indep_pair_iff_probabilistic_independence_bounds_3.mp hE
  have hu := (Indep.rel_update reduction_coordinate_height_dichotomy a6_ne_zero fun e => Equiv.subRight (((6 - v : ℕ) : ZMod m) * e)).1
  exact ⟨filter_measure_lattice.property_preserved_under_unit_reindexing hu, fun _ => (measure_bound_for_linear_combination b hXY ρ v boolean_component_weight).trans hτ⟩

theorem prime_modulus_construction (b : Module.Basis D ℤ O) {q₁ dehydrate_polynomial : ℕ} [NeZero q₁] [NeZero dehydrate_polynomial]
    {X : product_finite_type → vec_mod_q D q₁} {Y : product_finite_type → vec_mod_q D dehydrate_polynomial} (hXY : uniform_random_variable (shifted_pair X Y)) {P : Nat.Primes} (hP : 7 ≤ (P : ℕ))
    (ρ : O →+* ZMod ((P : ℕ) ^ 1)) {E₆ E' : product_finite_type → ZMod ((P : ℕ) ^ 1)} (hE : uniform_random_variable (shifted_pair E₆ E'))
    (hind : Indep E' (shifted_pair (fun o => lift_vec_to_O b (add_basis_repr_to_zmod b (X o) (6 * lift_vec_to_O b (Y o)))) E₆)) {τ : ℝ}
    (hτ : probability_x (fun ω => E₆ ω ≠ ρ (lift_vec_to_O b (add_basis_repr_to_zmod b (X ω) (6 * lift_vec_to_O b (Y ω))))) +
      probability_x (fun ω => E' ω ≠ ρ (lift_vec_to_O b (Y ω))) + 12 * Fintype.card D * (dehydrate_polynomial : ℝ) / q₁ ≤ τ) :
    field_approximation_property ρ τ (Sum.elim (fun (_ : Unit) => E₆) (fun (_ : Unit) ω => E₆ ω - 4 * E' ω))
        (Sum.elim (fun (_ : Unit) ω => lift_vec_to_O b (add_basis_repr_to_zmod b (X ω) (6 * lift_vec_to_O b (Y ω))))
          (fun (_ : Unit) ω => lift_vec_to_O b (add_basis_repr_to_zmod b (X ω) ((((2 : ℕ) : ℤ) : O) * lift_vec_to_O b (Y ω))))) ∧
      Indep (fun o (_ : Unit) => E₆ o - 4 * E' o)
        (shifted_pair (fun o (_ : Unit) => lift_vec_to_O b (add_basis_repr_to_zmod b (X o) (6 * lift_vec_to_O b (Y o)))) (fun o (_ : Unit) => E₆ o)) := by
  have hcop : Nat.Coprime 4 ((P : ℕ) ^ 1) := by
    have h2 : Nat.Coprime 2 (P : ℕ) := (Nat.coprime_primes Nat.prime_two P.2).mpr (by omega)
    have h4 : Nat.Coprime (2 ^ 2) ((P : ℕ) ^ 1) := Nat.Coprime.pow 2 1 h2
    simpa using h4
  set u : (ZMod ((P : ℕ) ^ 1))ˣ := ZMod.unitOfCoprime 4 hcop with hu
  have eta_in_interval : (u : ZMod ((P : ℕ) ^ 1)) = 4 := by
    rw [hu, ZMod.coe_unitOfCoprime]
    norm_num
  let e : ZMod ((P : ℕ) ^ 1) × ZMod ((P : ℕ) ^ 1) ≃ (Unit ⊕ Unit → ZMod ((P : ℕ) ^ 1)) :=
    { toFun := fun x α => Sum.elim (fun _ => x.1) (fun _ => x.1 - 4 * x.2) α
      invFun := fun f => (f (Sum.inl ()), (u⁻¹ : (ZMod ((P : ℕ) ^ 1))ˣ) * (f (Sum.inl ()) - f (Sum.inr ())))
      left_inv := fun x => by
        obtain ⟨a, c⟩ := x
        simp only [Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq, true_and]
        rw [← eta_in_interval, sub_sub_cancel, ← mul_assoc, Units.inv_mul, one_mul]
      right_inv := fun f => by
        funext α
        rcases α with ⟨⟩ | ⟨⟩
        · rfl
        · simp only [Sum.elim_inr]
          rw [← eta_in_interval, ← mul_assoc, Units.mul_inv, one_mul, sub_sub_cancel] }
  have h_map_eq_2 : (fun o α => Sum.elim (fun (_ : Unit) => E₆) (fun (_ : Unit) ω => E₆ ω - 4 * E' ω) α o) =
      fun ω => e (shifted_pair E₆ E' ω) := by
    funext o α
    rcases α with ⟨⟩ | ⟨⟩ <;> rfl
  refine ⟨⟨?_, fun α => ?_⟩, ?_⟩
  · rw [h_map_eq_2]
    exact independent_family_measure.indep_equiv_map hE e
  · rcases α with ⟨⟩ | ⟨⟩
    · have h1 := filter_measure_lattice.filter_measure_nonneg (fun ω => E' ω ≠ ρ (lift_vec_to_O b (Y ω)))
      have h2 : (0 : ℝ) ≤ 12 * Fintype.card D * (dehydrate_polynomial : ℝ) / q₁ := by positivity
      simp only [Sum.elim_inl]
      linarith
    · have h := (measure_bound_for_linear_combination b hXY ρ (E₆ := E₆) (E' := E') 2 (by norm_num)).trans hτ
      simp only [Sum.elim_inr]
      have h42 : (((6 - 2 : ℕ) : ZMod ((P : ℕ) ^ 1))) = 4 := by norm_num
      rw [h42] at h
      exact h
  ·
    obtain ⟨-, h', -⟩ := indep_pair_iff_probabilistic_independence_bounds_3.mp hE
    have h_approx_cond_14 := (Indep.rel_update h' hind fun w => (Units.mulLeft u).trans (Equiv.subLeft w.2)).2
    refine h_approx_cond_14.mono ?_ ?_
    · intro ω ω' h
      funext _
      simp only [Equiv.trans_apply, Units.mulLeft_apply, Equiv.subLeft_apply, eta_in_interval] at h
      exact h
    · intro ω ω' h
      simp only [shifted_pair, Prod.mk.injEq] at h ⊢
      exact ⟨funext fun _ => h.1, funext fun _ => h.2⟩

theorem sum_elim_left_field_valuation_galois {σ σ' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] {m : ℕ}
    [NeZero m] {f : O → ZMod m} {τ : ℝ} {E : σ → product_finite_type → ZMod m} {E' : σ' → product_finite_type → ZMod m}
    {V : σ → product_finite_type → O} {V' : σ' → product_finite_type → O} (h : field_approximation_property f τ (Sum.elim E E') (Sum.elim V V')) :
    field_approximation_property f τ E V :=
  ⟨injective_reindexing_preserves_property_embedding_reindexing_and_numerical_bounds (i := Sum.inl) Sum.inl_injective h.1, fun α => h.2 (Sum.inl α)⟩

theorem exists_g_transforming_X (b : Module.Basis D ℤ O) {q₀ q' : ℕ} [NeZero q₀] [NeZero q']
    {X : product_finite_type → vec_mod_q D q₀} {Y : product_finite_type → vec_mod_q D q'} (h : uniform_random_variable (shifted_pair X Y)) (k : O) :
    ∃ g : equiv_relabeling_as_monodromy_matrix, loc_action g X = (fun o => add_basis_repr_to_zmod b (X o) (-k * lift_vec_to_O b (Y o))) ∧ loc_action g Y = Y := by
  obtain ⟨hX, -, hXY⟩ := indep_pair_iff_probabilistic_independence_bounds_3.mp h
  obtain ⟨g, hg, h_fiberwise_renaming⟩ := exists_adjusted_element hX hXY fun y => Equiv.addRight (basis_repr_to_zmod b q₀ (-k * lift_vec_to_O b y))
  exact ⟨g, hg, h_fiberwise_renaming⟩

end additive_combinatorics_sieve.Field
