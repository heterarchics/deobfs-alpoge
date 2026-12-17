module
public import Proofs.punctured_function_reconstruction
public import Proofs.measure_lift_carry_bounds
public import Proofs.uniform_random_preservation
public import Proofs.renaming_dependent_functions

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
noncomputable section
open scoped BigOperators
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant probabilistic_independence_bounds independent_family_measure

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]

namespace filter_measure_lattice

theorem equidistributed_constant_extension {Γ : Type} [Fintype Γ] {Z : saturation_set → Γ} (h : proper_analytic_action_data Z) : proper_analytic_action_data fun o (_ : Unit) => Z o := by
  let e : Γ ≃ (Unit → Γ) :=
    { toFun := fun x _ => x, invFun := fun f => f (), left_inv := fun _ => rfl,
      right_inv := fun f => funext fun u => by cases u; rfl }
  exact independent_family_measure.equiv_preserves_valid_config h e

theorem outer_measure_monotone_zmod_encode_decode {A B : saturation_set → Prop} (h : ∀ o, A o → B o) : probability_x A ≤ probability_x B :=
  measureReal_mono fun o ho => h o ho

theorem filter_measure_nonneg (A : saturation_set → Prop) : 0 ≤ probability_x A := by
  unfold probability_x
  exact measureReal_nonneg

theorem repr_component_eq_val (b : Module.Basis D ℤ O) {q : ℕ} (x : uniform_ball D q) (j : D) :
    b.repr (inv_apply_2 b x) j = ((x j).val : ℤ) := by
  rw [inv_apply_2, map_sum, Finsupp.finsetSum_apply]
  simp only [map_zsmul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem basis_scaled_element_weight_bound (b : Module.Basis D ℤ O) {q : ℕ} [NeZero q] (n : ℕ) (y : uniform_ball D q) :
    basis_repr_max_nat_abs b (((n : ℤ) : O) * inv_apply_2 b y) ≤ n * q := by
  unfold basis_repr_max_nat_abs
  refine Finset.sup_le fun j _ => ?_
  rw [← zsmul_eq_mul, map_zsmul, Finsupp.smul_apply, repr_component_eq_val, smul_eq_mul, Int.natAbs_mul]
  simp only [Int.natAbs_natCast]
  exact Nat.mul_le_mul_left _ (ZMod.val_lt _).le

end filter_measure_lattice

theorem exists_good_pair (q₁ dehydrate_polynomial : ℕ) [NeZero q₁] [NeZero dehydrate_polynomial] :
    ∃ (X : saturation_set → uniform_ball D q₁) (Y : saturation_set → uniform_ball D dehydrate_polynomial), proper_analytic_action_data (pair_height_add X Y) ∧ Loc (pair_height_add X Y) := by
  obtain ⟨E, J, -, hE, -⟩ := setup_instance_with_nezero_nat (uniform_ball D q₁ × uniform_ball D dehydrate_polynomial) ∅
  exact ⟨fun ω => (E ω).1, fun ω => (E ω).2, hE, hE.1⟩

theorem scaling_preserves_good_pair (b : Module.Basis D ℤ O) {q₁ dehydrate_polynomial : ℕ} [NeZero q₁] [NeZero dehydrate_polynomial] {X : saturation_set → uniform_ball D q₁}
    {Y : saturation_set → uniform_ball D dehydrate_polynomial} (h : proper_analytic_action_data (pair_height_add X Y)) (k : O) :
    proper_analytic_action_data (fun o => add_basis_repr_to_zmod b (X o) (k * inv_apply_2 b (Y o))) := by
  obtain ⟨hX, -, hXY⟩ := indep_pair_iff_probabilistic_independence_bounds_3.mp h
  exact (Indep.apply_equiv_x hX hXY fun y => Equiv.addRight (basis_repr_to_zmod b q₁ (k * inv_apply_2 b y))).1

theorem scaling_preserves_loc (b : Module.Basis D ℤ O) {q₁ dehydrate_polynomial : ℕ} {X : saturation_set → uniform_ball D q₁} {Y : saturation_set → uniform_ball D dehydrate_polynomial}
    (h : Loc (pair_height_add X Y)) (k : O) :
    Loc (fun o => inv_apply_2 b (add_basis_repr_to_zmod b (X o) (k * inv_apply_2 b (Y o)))) := by
  obtain ⟨I, hI⟩ := h
  refine ⟨I, fun x y hxy => ?_⟩
  have he := hI hxy
  simp only [pair_height_add, Prod.mk.injEq] at he
  simp only [he.1, he.2]

theorem exists_modular_approximation_field_valuation_galois (b : Module.Basis D ℤ O) {q₁ dehydrate_polynomial : ℕ} [NeZero q₁] [NeZero dehydrate_polynomial]
    {X : saturation_set → uniform_ball D q₁} {Y : saturation_set → uniform_ball D dehydrate_polynomial} (hXY : proper_analytic_action_data (pair_height_add X Y)) {m : ℕ} [NeZero m]
    (ρ : O →+* ZMod m) (hρ : ∃ j, IsUnit (ρ (b j))) (hm₁ : m ≤ q₁) (map_witt_vector_eq : m ≤ dehydrate_polynomial) :
    ∃ E₆ E' : saturation_set → ZMod m, proper_analytic_action_data (pair_height_add E₆ E') ∧
      Indep E' (pair_height_add (fun o => inv_apply_2 b (add_basis_repr_to_zmod b (X o) (6 * inv_apply_2 b (Y o)))) E₆) ∧
      probability_x (fun ω => E₆ ω ≠ ρ (inv_apply_2 b (add_basis_repr_to_zmod b (X ω) (6 * inv_apply_2 b (Y ω))))) ≤ (m : ℝ) / q₁ ∧
      probability_x (fun ω => E' ω ≠ ρ (inv_apply_2 b (Y ω))) ≤ (m : ℝ) / dehydrate_polynomial := by
  classical
  obtain ⟨hX, hY, indep_pair⟩ := indep_pair_iff_probabilistic_independence_bounds_3.mp hXY
  set Z : saturation_set → uniform_ball D q₁ := fun o => add_basis_repr_to_zmod b (X o) (6 * inv_apply_2 b (Y o)) with z_def_3
  have one_point_weighted_sum_probabilistic_independence_bounds : proper_analytic_action_data Z ∧ Indep Z Y := Indep.apply_equiv_x hX indep_pair fun y => Equiv.addRight (basis_repr_to_zmod b q₁ (6 * inv_apply_2 b y))
  obtain ⟨Θ, _, _, _, E, Q, dec, -, h_frobenius_defect_eq, h_adjoin_le_q, hind, h_sum_bound_4⟩ :=
    main_construction_field_valuation_galois (σ := Unit) b ρ hρ (q := fun _ => q₁) (X := fun _ => Z)
      (filter_measure_lattice.equidistributed_constant_extension one_point_weighted_sum_probabilistic_independence_bounds.1) hY.1 (one_point_weighted_sum_probabilistic_independence_bounds.2.mono (fun ω ω' e => funext fun _ => e) (independent_family_measure.Z_independent_of_itself Y))
      (fun _ => hm₁)
  have h_e6_ne_zero : proper_analytic_action_data (E ()) := by
    have h1 := independent_family_measure.equiv_preserves_valid_config h_adjoin_le_q (Equiv.funUnique Unit (ZMod m × Θ ()))
    exact (indep_pair_iff_probabilistic_independence_bounds_3.mp h1).1
  have hYW : Indep Y (pair_height_add Z (E ())) := by
    refine hind.symm.mono (independent_family_measure.Z_independent_of_itself Y) ?_
    intro ω ω' e
    simp only [Prod.mk.injEq] at e
    exact Prod.ext (congrFun e.1 ()) (congrFun e.2.1 ())
  obtain ⟨tiling_type, _, _, _, E', Q', eigenvalue_2_decomposition_partial, -, residue_map_decomp, eigenvalue_bound, aeval_injective, h_sum_bound_14⟩ :=
    main_construction_field_valuation_galois (σ := Unit) b ρ hρ (q := fun _ => dehydrate_polynomial) (X := fun _ => Y)
      (filter_measure_lattice.equidistributed_constant_extension hY) (one_point_weighted_sum_probabilistic_independence_bounds.1.1.pair_height_add h_e6_ne_zero.1)
      (hYW.mono (fun ω ω' e => funext fun _ => e) (independent_family_measure.Z_independent_of_itself _)) (fun _ => map_witt_vector_eq)
  have h_k_exists_3 : proper_analytic_action_data (E' ()) := by
    have h1 := independent_family_measure.equiv_preserves_valid_config eigenvalue_bound (Equiv.funUnique Unit (ZMod m × tiling_type ()))
    exact (indep_pair_iff_probabilistic_independence_bounds_3.mp h1).1
  have h_finitely_generated_2 : measurable_wrt (E' ()) (fun o => ((fun _ : Unit => Y o), (fun α => E' α o), (fun α => Q' α o))) := by
    intro ω ω' e
    simp only [Prod.mk.injEq] at e
    exact congrFun e.2.1 ()
  have indep_shifted_pair_11 : Indep (E' ()) (pair_height_add (fun o => inv_apply_2 b (Z o)) (E ())) := by
    refine aeval_injective.mono h_finitely_generated_2 ?_
    intro ω ω' e
    simp only [pair_height_add, Prod.mk.injEq] at e ⊢
    exact ⟨by rw [e.1], e.2⟩
  have a6_ne_zero : Indep (E ()) (E' ()) :=
    (aeval_injective.mono h_finitely_generated_2 (independent_family_measure.Z_satisfies_property_with_shift Z (E ()))).symm
  refine ⟨E (), E' (), indep_pair_iff_probabilistic_independence_bounds_3.mpr ⟨h_e6_ne_zero, h_k_exists_3, a6_ne_zero⟩, indep_shifted_pair_11, ?_, ?_⟩
  · refine le_trans (filter_measure_lattice.outer_measure_monotone_zmod_encode_decode (B := fun o => Z o ≠ dec () (E () o, Q () o)) fun ω h he => h ?_) (h_sum_bound_4 ())
    show E () ω = ρ (inv_apply_2 b (Z ω))
    rw [he, h_frobenius_defect_eq]
  · refine le_trans (filter_measure_lattice.outer_measure_monotone_zmod_encode_decode (B := fun o => Y o ≠ eigenvalue_2_decomposition_partial () (E' () o, Q' () o)) fun ω h he => h ?_) (h_sum_bound_14 ())
    rw [he, residue_map_decomp]

theorem measure_bound_for_linear_combination (b : Module.Basis D ℤ O) {q₁ dehydrate_polynomial : ℕ} [NeZero q₁] [NeZero dehydrate_polynomial]
    {X : saturation_set → uniform_ball D q₁} {Y : saturation_set → uniform_ball D dehydrate_polynomial} (hXY : proper_analytic_action_data (pair_height_add X Y)) {m : ℕ} [NeZero m]
    (ρ : O →+* ZMod m) {E₆ E' : saturation_set → ZMod m} (v : ℕ) (boolean_component_weight : v ≤ 6) :
    probability_x (fun ω => E₆ ω - ((6 - v : ℕ) : ZMod m) * E' ω ≠
                   ρ (inv_apply_2 b (add_basis_repr_to_zmod b (X ω) (((v : ℤ) : O) * inv_apply_2 b (Y ω))))) ≤
      probability_x (fun ω => E₆ ω ≠ ρ (inv_apply_2 b (add_basis_repr_to_zmod b (X ω) (6 * inv_apply_2 b (Y ω))))) +
        probability_x (fun ω => E' ω ≠ ρ (inv_apply_2 b (Y ω))) + 12 * Fintype.card D * (dehydrate_polynomial : ℝ) / q₁ := by
  classical
  obtain ⟨hX, -, indep_pair⟩ := indep_pair_iff_probabilistic_independence_bounds_3.mp hXY
  have hq : (0 : ℝ) < q₁ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q₁)
  have wrap : ∀ n : ℕ, n ≤ 6 → probability_x (fun ω => inv_apply_2 b (add_basis_repr_to_zmod b (X ω) (((n : ℤ) : O) * inv_apply_2 b (Y ω))) ≠
      inv_apply_2 b (X ω) + ((n : ℤ) : O) * inv_apply_2 b (Y ω)) ≤ 6 * Fintype.card D * (dehydrate_polynomial : ℝ) / q₁ := by
    intro n hn
    refine (lift_carry_failure_bound b hX (t := fun ω => ((n : ℤ) : O) * inv_apply_2 b (Y ω))
      (indep_pair.mono (independent_family_measure.Z_independent_of_itself X) fun ω ω' e => by simp only [e]) (B := n * dehydrate_polynomial)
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
  have key : ∀ ω, ¬(E₆ ω ≠ ρ (inv_apply_2 b (add_basis_repr_to_zmod b (X ω) (6 * inv_apply_2 b (Y ω)))) ∨ E' ω ≠ ρ (inv_apply_2 b (Y ω))) →
      ¬(inv_apply_2 b (add_basis_repr_to_zmod b (X ω) (6 * inv_apply_2 b (Y ω))) ≠ inv_apply_2 b (X ω) + 6 * inv_apply_2 b (Y ω) ∨
        inv_apply_2 b (add_basis_repr_to_zmod b (X ω) (((v : ℤ) : O) * inv_apply_2 b (Y ω))) ≠ inv_apply_2 b (X ω) + ((v : ℤ) : O) * inv_apply_2 b (Y ω)) →
      ¬(E₆ ω - ((6 - v : ℕ) : ZMod m) * E' ω ≠ ρ (inv_apply_2 b (add_basis_repr_to_zmod b (X ω) (((v : ℤ) : O) * inv_apply_2 b (Y ω))))) := by
    intro ω hBC hW
    push_neg at hBC hW ⊢
    rw [hW.2, hBC.1, hW.1, hBC.2]
    simp only [map_add, map_mul, map_intCast, map_ofNat]
    rw [Nat.cast_sub boolean_component_weight]
    push_cast
    ring
  have h1 := entropy_decomposition_determinant.probabilistic_independence_bounds.modular_update_probability.measure_subadditivity_union key
  have h2 := entropy_decomposition_determinant.probabilistic_independence_bounds.modular_update_probability.measure_subadditivity_union
    (A := fun ω => E₆ ω ≠ ρ (inv_apply_2 b (add_basis_repr_to_zmod b (X ω) (6 * inv_apply_2 b (Y ω)))) ∨ E' ω ≠ ρ (inv_apply_2 b (Y ω)))
    (B := fun ω => E₆ ω ≠ ρ (inv_apply_2 b (add_basis_repr_to_zmod b (X ω) (6 * inv_apply_2 b (Y ω)))))
    (C := fun ω => E' ω ≠ ρ (inv_apply_2 b (Y ω))) fun ω hb hc h => h.elim hb hc
  have h3 := entropy_decomposition_determinant.probabilistic_independence_bounds.modular_update_probability.measure_subadditivity_union
    (A := fun ω => inv_apply_2 b (add_basis_repr_to_zmod b (X ω) (6 * inv_apply_2 b (Y ω))) ≠ inv_apply_2 b (X ω) + 6 * inv_apply_2 b (Y ω) ∨
        inv_apply_2 b (add_basis_repr_to_zmod b (X ω) (((v : ℤ) : O) * inv_apply_2 b (Y ω))) ≠ inv_apply_2 b (X ω) + ((v : ℤ) : O) * inv_apply_2 b (Y ω))
    (B := fun ω => inv_apply_2 b (add_basis_repr_to_zmod b (X ω) (6 * inv_apply_2 b (Y ω))) ≠ inv_apply_2 b (X ω) + 6 * inv_apply_2 b (Y ω))
    (C := fun ω => inv_apply_2 b (add_basis_repr_to_zmod b (X ω) (((v : ℤ) : O) * inv_apply_2 b (Y ω))) ≠ inv_apply_2 b (X ω) + ((v : ℤ) : O) * inv_apply_2 b (Y ω))
    fun ω hb hc h => h.elim hb hc
  have h_off_diag_zero : 12 * (Fintype.card D : ℝ) * dehydrate_polynomial / q₁ =
      6 * Fintype.card D * (dehydrate_polynomial : ℝ) / q₁ + 6 * Fintype.card D * (dehydrate_polynomial : ℝ) / q₁ := by ring
  linarith

theorem from_measure_bound (b : Module.Basis D ℤ O) {q₁ dehydrate_polynomial : ℕ} [NeZero q₁] [NeZero dehydrate_polynomial]
    {X : saturation_set → uniform_ball D q₁} {Y : saturation_set → uniform_ball D dehydrate_polynomial} (hXY : proper_analytic_action_data (pair_height_add X Y)) {m : ℕ} [NeZero m]
    (ρ : O →+* ZMod m) {E₆ E' : saturation_set → ZMod m} (hE : proper_analytic_action_data (pair_height_add E₆ E')) {τ : ℝ}
    (hτ : probability_x (fun ω => E₆ ω ≠ ρ (inv_apply_2 b (add_basis_repr_to_zmod b (X ω) (6 * inv_apply_2 b (Y ω))))) +
      probability_x (fun ω => E' ω ≠ ρ (inv_apply_2 b (Y ω))) + 12 * Fintype.card D * (dehydrate_polynomial : ℝ) / q₁ ≤ τ) (v : ℕ) (boolean_component_weight : v ≤ 6) :
    field_approximation_property ρ τ (fun (_ : Unit) ω => E₆ ω - ((6 - v : ℕ) : ZMod m) * E' ω)
      (fun _ ω => inv_apply_2 b (add_basis_repr_to_zmod b (X ω) (((v : ℤ) : O) * inv_apply_2 b (Y ω)))) := by
  obtain ⟨reduction_coordinate_height_dichotomy, -, a6_ne_zero⟩ := indep_pair_iff_probabilistic_independence_bounds_3.mp hE
  have hu := (Indep.apply_equiv_x reduction_coordinate_height_dichotomy a6_ne_zero fun e => Equiv.subRight (((6 - v : ℕ) : ZMod m) * e)).1
  exact ⟨filter_measure_lattice.equidistributed_constant_extension hu, fun _ => (measure_bound_for_linear_combination b hXY ρ v boolean_component_weight).trans hτ⟩

theorem prime_modulus_construction (b : Module.Basis D ℤ O) {q₁ dehydrate_polynomial : ℕ} [NeZero q₁] [NeZero dehydrate_polynomial]
    {X : saturation_set → uniform_ball D q₁} {Y : saturation_set → uniform_ball D dehydrate_polynomial} (hXY : proper_analytic_action_data (pair_height_add X Y)) {P : Nat.Primes} (hP : 7 ≤ (P : ℕ))
    (ρ : O →+* ZMod ((P : ℕ) ^ 1)) {E₆ E' : saturation_set → ZMod ((P : ℕ) ^ 1)} (hE : proper_analytic_action_data (pair_height_add E₆ E'))
    (hind : Indep E' (pair_height_add (fun o => inv_apply_2 b (add_basis_repr_to_zmod b (X o) (6 * inv_apply_2 b (Y o)))) E₆)) {τ : ℝ}
    (hτ : probability_x (fun ω => E₆ ω ≠ ρ (inv_apply_2 b (add_basis_repr_to_zmod b (X ω) (6 * inv_apply_2 b (Y ω))))) +
      probability_x (fun ω => E' ω ≠ ρ (inv_apply_2 b (Y ω))) + 12 * Fintype.card D * (dehydrate_polynomial : ℝ) / q₁ ≤ τ) :
    field_approximation_property ρ τ (Sum.elim (fun (_ : Unit) => E₆) (fun (_ : Unit) ω => E₆ ω - 4 * E' ω))
        (Sum.elim (fun (_ : Unit) ω => inv_apply_2 b (add_basis_repr_to_zmod b (X ω) (6 * inv_apply_2 b (Y ω))))
          (fun (_ : Unit) ω => inv_apply_2 b (add_basis_repr_to_zmod b (X ω) ((((2 : ℕ) : ℤ) : O) * inv_apply_2 b (Y ω))))) ∧
      Indep (fun o (_ : Unit) => E₆ o - 4 * E' o)
        (pair_height_add (fun o (_ : Unit) => inv_apply_2 b (add_basis_repr_to_zmod b (X o) (6 * inv_apply_2 b (Y o)))) (fun o (_ : Unit) => E₆ o)) := by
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
      fun ω => e (pair_height_add E₆ E' ω) := by
    funext o α
    rcases α with ⟨⟩ | ⟨⟩ <;> rfl
  refine ⟨⟨?_, fun α => ?_⟩, ?_⟩
  · rw [h_map_eq_2]
    exact independent_family_measure.equiv_preserves_valid_config hE e
  · rcases α with ⟨⟩ | ⟨⟩
    · have h1 := filter_measure_lattice.filter_measure_nonneg (fun ω => E' ω ≠ ρ (inv_apply_2 b (Y ω)))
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
    have h_approx_cond_3 := (Indep.apply_equiv_x h' hind fun w => (Units.mulLeft u).trans (Equiv.subLeft w.2)).2
    refine h_approx_cond_3.mono ?_ ?_
    · intro ω ω' h
      funext _
      simp only [Equiv.trans_apply, Units.mulLeft_apply, Equiv.subLeft_apply, eta_in_interval] at h
      exact h
    · intro ω ω' h
      simp only [pair_height_add, Prod.mk.injEq] at h ⊢
      exact ⟨funext fun _ => h.1, funext fun _ => h.2⟩

theorem sum_elim_left_field_valuation_galois {σ σ' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] {m : ℕ}
    [NeZero m] {f : O → ZMod m} {τ : ℝ} {E : σ → saturation_set → ZMod m} {E' : σ' → saturation_set → ZMod m}
    {V : σ → saturation_set → O} {V' : σ' → saturation_set → O} (h : field_approximation_property f τ (Sum.elim E E') (Sum.elim V V')) :
    field_approximation_property f τ E V :=
  ⟨independent_family_composition (i := Sum.inl) Sum.inl_injective h.1, fun α => h.2 (Sum.inl α)⟩

theorem exists_g_transforming_X (b : Module.Basis D ℤ O) {q₀ q' : ℕ} [NeZero q₀] [NeZero q']
    {X : saturation_set → uniform_ball D q₀} {Y : saturation_set → uniform_ball D q'} (h : proper_analytic_action_data (pair_height_add X Y)) (k : O) :
    ∃ g : equiv_relabeling_as_monodromy_matrix, loc_action g X = (fun o => add_basis_repr_to_zmod b (X o) (-k * inv_apply_2 b (Y o))) ∧ loc_action g Y = Y := by
  obtain ⟨hX, -, hXY⟩ := indep_pair_iff_probabilistic_independence_bounds_3.mp h
  obtain ⟨g, hg, h_fiberwise_renaming⟩ := exists_adjusted_element hX hXY fun y => Equiv.addRight (basis_repr_to_zmod b q₀ (-k * inv_apply_2 b y))
  exact ⟨g, hg, h_fiberwise_renaming⟩

end additive_combinatorics_sieve.Field
