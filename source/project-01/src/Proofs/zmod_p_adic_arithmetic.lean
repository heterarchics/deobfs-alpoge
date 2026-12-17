module

public import Proofs.empty_module_30
import Proofs.mv_polynomial_shift_eval
import Proofs.coeff_map_end_extension
import Proofs.row_operation_closure

@[expose] public section

open Filter
open scoped BigOperators
set_option linter.unusedSectionVars false
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds

section Digits
variable (p : ℕ)
def subgroup_map (j : ℕ) {q : ℕ} (x : ZMod q) : ZMod (p ^ j) := (x.val : ZMod (p ^ j))
def zmod_digit_extraction (i : ℕ) {q : ℕ} (x : ZMod q) : ZMod p := ((x.val / p ^ i : ℕ) : ZMod p)
def zmod_divide_by_p (j : ℕ) (x : ZMod (p ^ (j + 1))) : ZMod (p ^ j) := ((x.val / p : ℕ) : ZMod (p ^ j))
def up (j : ℕ) (x : ZMod (p ^ j)) : ZMod (p ^ (j + 1)) := ((p * x.val : ℕ) : ZMod (p ^ (j + 1)))
variable {p} [Fact p.Prime]
private theorem zmod_lift_equals_cast {j n : ℕ} (h : j ≤ n) (x : ZMod (p ^ n)) :
    subgroup_map p j x = ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ j)) x := by
  rw [subgroup_map, ZMod.natCast_val, ZMod.castHom_apply]
private theorem to_nat_primrec : 0 < p := (Fact.out : p.Prime).pos
private theorem zmod_lift_of_nat_is_identity {j n : ℕ} (h : j ≤ n) (v : ℕ) : subgroup_map p j (v : ZMod (p ^ n)) = v := by
  rw [zmod_lift_equals_cast h, map_natCast]
private theorem zmod_lift_val_is_mod (j : ℕ) {q : ℕ} (x : ZMod q) : (subgroup_map p j x).val = x.val % p ^ j := ZMod.val_natCast _ _
private theorem digit_extraction_val (i : ℕ) {q : ℕ} (x : ZMod q) : (zmod_digit_extraction p i x).val = x.val / p ^ i % p := ZMod.val_natCast _ _
private theorem truncation_val (j : ℕ) (x : ZMod (p ^ (j + 1))) : (zmod_divide_by_p p j x).val = x.val / p :=
  ZMod.val_cast_of_lt (Nat.div_lt_of_lt_mul (by rw [← pow_succ']; exact x.val_lt))
private theorem coe_nat_zmod_lift {i n : ℕ} (h : i < n) (v : ℕ) : zmod_digit_extraction p i (v : ZMod (p ^ n)) = (v / p ^ i : ℕ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
  rw [zmod_digit_extraction, ZMod.val_natCast, add_assoc, pow_add, Nat.mod_mul_right_div_self, ZMod.natCast_eq_natCast_iff',
    Nat.mod_mod_of_dvd _ (dvd_pow_self p k.succ_ne_zero)]
private theorem truncation_of_nat_coe (j v : ℕ) : zmod_divide_by_p p j (v : ZMod (p ^ (j + 1))) = (v / p : ℕ) := by
  rw [zmod_divide_by_p, ZMod.val_natCast, pow_succ', Nat.mod_mul_right_div_self, ZMod.natCast_mod]
private def cast_ring_hom_zmod (p n : ℕ) : ZMod (p ^ (n + 1)) →+* ZMod p := ZMod.castHom (dvd_pow_self p n.succ_ne_zero) (ZMod p)
private theorem zmod_cast_hom_zero_exp {n : ℕ} (x : ZMod (p ^ (n + 1))) : zmod_digit_extraction p 0 x = cast_ring_hom_zmod p n x := by
  rw [zmod_digit_extraction, pow_zero, Nat.div_one, ZMod.natCast_val, cast_ring_hom_zmod, ZMod.castHom_apply]
private theorem bijective_comp_surjective {Γ Δ Θ : Type} [Fintype Γ] [Fintype Δ] [Fintype Θ] {e : Γ → Δ} {f : Δ → Θ}
    (he : Function.Bijective e) (hf : padic_max_norm_attainment f) : padic_max_norm_attainment fun a => f (e a) := fun c => by
  rw [Fintype.card_of_bijective he, ← hf c]
  exact congrArg (· * _) (Nat.card_congr ((Equiv.ofBijective e he).subtypeEquiv fun _ => Iff.rfl))
private theorem digit_pair_injective (j : ℕ) :
    Function.Injective fun x : ZMod (p ^ (j + 1)) => (zmod_digit_extraction p 0 x, zmod_divide_by_p p j x) := fun x y h => by
  have low := congrArg (fun z => z.1.val) h
  have high := congrArg (fun z => z.2.val) h
  simp only [digit_extraction_val, truncation_val, pow_zero, Nat.div_one] at low high
  exact ZMod.val_injective _ (by rw [← Nat.div_add_mod x.val p, low, high, Nat.div_add_mod])
theorem cast_zmod_add {j n : ℕ} (h : j ≤ n) (x y : ZMod (p ^ n)) : subgroup_map p j (x + y) = subgroup_map p j x + subgroup_map p j y := by
  rw [zmod_lift_equals_cast h, zmod_lift_equals_cast h, zmod_lift_equals_cast h, map_add]
theorem cast_zmod_mul {j n : ℕ} (h : j ≤ n) (x y : ZMod (p ^ n)) : subgroup_map p j (x * y) = subgroup_map p j x * subgroup_map p j y := by
  rw [zmod_lift_equals_cast h, zmod_lift_equals_cast h, zmod_lift_equals_cast h, map_mul]
theorem cast_zmod_eq_cast_hom {j n : ℕ} (h : j ≤ n) (x : ZMod (p ^ n)) :
    subgroup_map p j x = ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ j)) x := zmod_lift_equals_cast h x
theorem cast_zmod_refl {n : ℕ} (x : ZMod (p ^ n)) : subgroup_map p n x = x := ZMod.natCast_zmod_val x
set_option linter.unusedVariables false in
theorem cast_zmod_transitive {i j n : ℕ} (h : i ≤ j) (h' : j ≤ n) (x : ZMod (p ^ n)) : subgroup_map p i (subgroup_map p j x) = subgroup_map p i x :=
  zmod_lift_of_nat_is_identity h _
theorem cast_zmod_eq_iff_dvd {j n : ℕ} (h : j ≤ n) (x y : ZMod (p ^ n)) :
    subgroup_map p j x = subgroup_map p j y ↔ (p : ZMod (p ^ n)) ^ j ∣ x - y := by
  rw [zmod_lift_equals_cast h, zmod_lift_equals_cast h, ← sub_eq_zero, ← map_sub]
  refine ⟨fun zero => ?_, fun ⟨c, hc⟩ => ?_⟩
  · rw [← zmod_lift_equals_cast h, subgroup_map, ZMod.natCast_eq_zero_iff] at zero
    simpa using Nat.cast_dvd_cast (α := ZMod (p ^ n)) zero
  · rw [hc, map_mul, ← Nat.cast_pow, map_natCast, ZMod.natCast_self, zero_mul]
theorem unit_preserved_under_cast {j n : ℕ} (h : j ≤ n) {x : ZMod (p ^ n)} (hx : IsUnit x) : IsUnit (subgroup_map p j x) := by
  rw [zmod_lift_equals_cast h]
  exact hx.map _
theorem is_unit_iff_digit_zero_ne_zero {n : ℕ} (x : ZMod (p ^ (n + 1))) : IsUnit x ↔ zmod_digit_extraction p 0 x ≠ 0 := by
  rw [zmod_digit_extraction, pow_zero, Nat.div_one, Ne, ZMod.natCast_eq_zero_iff, ← (Fact.out : p.Prime).coprime_iff_not_dvd,
    Nat.coprime_comm, ← Nat.coprime_pow_right_iff n.succ_pos, ← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
set_option linter.unusedVariables false in
theorem digit_invariant_under_lift {i j n : ℕ} (h : i < j) (h' : j ≤ n) (x : ZMod (p ^ n)) : zmod_digit_extraction p i (subgroup_map p j x) = zmod_digit_extraction p i x :=
  coe_nat_zmod_lift h _
theorem digit_shift_by_carry (i j : ℕ) (x : ZMod (p ^ (j + 1))) : zmod_digit_extraction p i (zmod_divide_by_p p j x) = zmod_digit_extraction p (i + 1) x := by
  rw [zmod_digit_extraction, truncation_val, Nat.div_div_eq_div_mul, ← pow_succ', zmod_digit_extraction]
theorem digit_zero_additive_probabilistic_independence_bounds_2 {n : ℕ} (x y : ZMod (p ^ (n + 1))) : zmod_digit_extraction p 0 (x + y) = zmod_digit_extraction p 0 x + zmod_digit_extraction p 0 y := by
  simp only [zmod_cast_hom_zero_exp, map_add]
theorem digit_zero_multiplicative_probabilistic_independence_bounds_2 {n : ℕ} (x y : ZMod (p ^ (n + 1))) : zmod_digit_extraction p 0 (x * y) = zmod_digit_extraction p 0 x * zmod_digit_extraction p 0 y := by
  simp only [zmod_cast_hom_zero_exp, map_mul]
theorem lift_map_is_injective {j n : ℕ} (h : j ≤ n) : padic_max_norm_attainment (subgroup_map p j : ZMod (p ^ n) → _) := by
  rw [funext (zmod_lift_equals_cast h)]
  exact surj_hom_preserves_independence (ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ j))).toAddMonoidHom
    (ZMod.castHom_surjective (pow_dvd_pow p h))
private theorem digit_decomposition_injective (n : ℕ) :
    Function.Injective fun (x : ZMod (p ^ n)) (i : Fin n) => zmod_digit_extraction p i x := by
  induction n with
  | zero => exact fun x y _ => Subsingleton.elim (α := ZMod 1) x y
  | succ n ih =>
    refine fun x y h => digit_pair_injective n (Prod.ext (congrFun h 0) (ih (funext fun i => ?_)))
    simpa only [digit_shift_by_carry, Fin.val_succ] using congrFun h i.succ
private theorem digit_decomposition_bijective_private (n : ℕ) : Function.Bijective fun (x : ZMod (p ^ n)) (i : Fin n) => zmod_digit_extraction p i x :=
  (Fintype.bijective_iff_injective_and_card _).2 ⟨digit_decomposition_injective n, by simp⟩
private theorem digit_carry_pair_bijective_private (j : ℕ) :
    Function.Bijective fun x : ZMod (p ^ (j + 1)) => (zmod_digit_extraction p 0 x, zmod_divide_by_p p j x) :=
  (Fintype.bijective_iff_injective_and_card _).2 ⟨digit_pair_injective j, by simp [pow_succ']⟩
theorem digit_map_injective {i n : ℕ} (h : i < n) : padic_max_norm_attainment (zmod_digit_extraction p i : ZMod (p ^ n) → _) :=
  (bijective_comp_surjective (digit_decomposition_bijective_private n)
    (surj_hom_preserves_independence (Pi.evalAddMonoidHom (fun _ : Fin n => ZMod p) ⟨i, h⟩) (Function.surjective_eval _)) :)
theorem carry_map_injective (j : ℕ) : padic_max_norm_attainment (zmod_divide_by_p p j) :=
  (bijective_comp_surjective (digit_carry_pair_bijective_private j)
    (surj_hom_preserves_independence (AddMonoidHom.snd (ZMod p) (ZMod (p ^ j))) Prod.snd_surjective) :)
theorem digit_decomposition_bijective (n : ℕ) : Function.Bijective fun (x : ZMod (p ^ n)) (i : Fin n) => zmod_digit_extraction p i x :=
  digit_decomposition_bijective_private n
theorem digit_carry_pair_bijective (j : ℕ) : Function.Bijective fun x : ZMod (p ^ (j + 1)) => (zmod_digit_extraction p 0 x, zmod_divide_by_p p j x) :=
  digit_carry_pair_bijective_private j
theorem carry_addition_cocycle (j : ℕ) : ∃ κ : ZMod p → ZMod p → ZMod (p ^ j), ∀ x y : ZMod (p ^ (j + 1)),
    zmod_divide_by_p p j (x + y) = zmod_divide_by_p p j x + zmod_divide_by_p p j y + κ (zmod_digit_extraction p 0 x) (zmod_digit_extraction p 0 y) := by
  refine ⟨fun a b => ((a.val + b.val) / p : ℕ), fun x y => ?_⟩
  have split : x.val + y.val = p * (x.val / p + y.val / p) + (x.val % p + y.val % p) := by
    rw [mul_add, add_add_add_comm, Nat.div_add_mod, Nat.div_add_mod]
  have cast : x + y = (x.val + y.val : ℕ) := by simp
  rw [cast, truncation_of_nat_coe, split, Nat.mul_add_div to_nat_primrec]
  simp [zmod_divide_by_p, digit_extraction_val]
theorem carry_multiplication_cocycle (j : ℕ) (β : ZMod (p ^ (j + 1))) : ∃ κ : ZMod p → ZMod (p ^ j), ∀ x,
    zmod_divide_by_p p j (β * x) = subgroup_map p j β * zmod_divide_by_p p j x + κ (zmod_digit_extraction p 0 x) := by
  refine ⟨fun a => (β.val * a.val / p : ℕ), fun x => ?_⟩
  have split : β.val * x.val = p * (β.val * (x.val / p)) + β.val * (x.val % p) := by
    rw [mul_left_comm, ← mul_add, Nat.div_add_mod]
  have cast : β * x = (β.val * x.val : ℕ) := by simp
  rw [cast, truncation_of_nat_coe, split, Nat.mul_add_div to_nat_primrec, Nat.cast_add, Nat.cast_mul]
  simp only [subgroup_map, zmod_divide_by_p, digit_extraction_val, pow_zero, Nat.div_one]
theorem carry_and_digit_on_lifted_element (j : ℕ) (x : ZMod (p ^ (j + 1))) (y : ZMod (p ^ j)) :
    zmod_divide_by_p p j (x + up p j y) = zmod_divide_by_p p j x + y ∧ zmod_digit_extraction p 0 (x + up p j y) = zmod_digit_extraction p 0 x := by
  have cast : x + up p j y = (x.val + p * y.val : ℕ) := by rw [up, Nat.cast_add, ZMod.natCast_zmod_val]
  constructor
  · rw [cast, truncation_of_nat_coe, Nat.add_mul_div_left _ _ to_nat_primrec, Nat.cast_add, ZMod.natCast_zmod_val, zmod_divide_by_p]
  · rw [cast, coe_nat_zmod_lift j.succ_pos]
    simp [zmod_digit_extraction]
theorem up_compose_carry_eq_mul_p (j : ℕ) (x : ZMod (p ^ (j + 1))) : up p j (subgroup_map p j x) = p * x := by
  rw [up, zmod_lift_val_is_mod, ← Nat.mul_mod_mul_left, ← pow_succ', ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_zmod_val]
theorem polynomial_mod_p_lift {σ : Type} [Fintype σ] {n i : ℕ} (hi : i < n + 1) (a : σ → ZMod (p ^ (n + 1))) :
    ∃ κ : (σ → ZMod (p ^ i)) → ZMod p, ∀ x : σ → ZMod (p ^ (n + 1)),
      zmod_digit_extraction p i (∑ α, a α * x α) = ∑ α, zmod_digit_extraction p 0 (a α) * zmod_digit_extraction p i (x α) + κ fun α => subgroup_map p i (x α) := by
  refine ⟨fun r => ((∑ α, (a α).val * (r α).val) / p ^ i : ℕ), fun x => ?_⟩
  have split : ∑ α, (a α).val * (x α).val =
      p ^ i * ∑ α, (a α).val * ((x α).val / p ^ i) + ∑ α, (a α).val * ((x α).val % p ^ i) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun α _ => by rw [mul_left_comm, ← mul_add, Nat.div_add_mod]
  have cast : ∑ α, a α * x α = (∑ α, (a α).val * (x α).val : ℕ) := by simp
  rw [cast, coe_nat_zmod_lift hi, split, Nat.mul_add_div (pow_pos to_nat_primrec i), Nat.cast_add, Nat.cast_sum]
  simp only [zmod_lift_val_is_mod, zmod_digit_extraction, Nat.cast_mul, pow_zero, Nat.div_one]
end Digits

section subalgebra_extension_existence
def eventually_stabilizing_equiv (R : Type) [CommRing R] : Subgroup ((ℕ →₀ R) ≃ₗ[R] (ℕ →₀ R)) where
  carrier := {g | ∀ᶠ n in atTop, g (Finsupp.single n 1) = Finsupp.single n 1}
  mul_mem' {g h} hg hh := (hg.and hh).mono fun n hn => by
    rw [LinearEquiv.mul_apply, hn.2, hn.1]
  one_mem' := Eventually.of_forall fun _ => rfl
  inv_mem' {g} hg := hg.mono fun n hn => by
    conv_lhs => rw [← hn]
    exact g.symm_apply_apply _
def eventually_stabilizing_equiv.closure_under_ops_analytic_closure_operations {R : Type} [CommRing R] (g : eventually_stabilizing_equiv R) (n : ℕ) : Prop :=
  (∀ l, n ≤ l → g.1 (Finsupp.single l 1) = Finsupp.single l 1) ∧
    ∀ l < n, (g.1 (Finsupp.single l 1)).support ⊆ Finset.range n
theorem eventually_stabilizing_equiv.stabilized_up_to_eventually {R : Type} [CommRing R] (g : eventually_stabilizing_equiv R) : ∀ᶠ n in atTop, eventually_stabilizing_equiv.closure_under_ops_analytic_closure_operations g n := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 g.2
  let T := (Finset.range N).biUnion fun l => (g.1 (Finsupp.single l 1)).support
  filter_upwards [eventually_ge_atTop N, eventually_gt_atTop (T.sup id)] with n tail_span sigma_tendsto_at_top
  refine ⟨fun l hl => hN l (tail_span.trans hl), fun l hl k hk => Finset.mem_range.2 ?_⟩
  rcases lt_or_ge l N with of_target | fixed
  · exact (Finset.le_sup (f := id) (Finset.mem_biUnion.2 ⟨l, Finset.mem_range.2 of_target, hk⟩)).trans_lt sigma_tendsto_at_top
  · rw [hN l fixed] at hk
    exact Finset.mem_singleton.1 (Finsupp.support_single_subset hk) ▸ hl
variable (q : ℕ) (ι : ℕ ↪ ℕ)
def eval_2 (a : ℕ →₀ ZMod q) : product_finite_type → ZMod q := fun ω => a.sum fun l c => c * coeff_in_W_of_sum_mem q (ι l) ω
def variable_set_upto_n (n : ℕ) : Finset pair_index_type_entropy_decomposition_determinant := (Finset.range n).image fun l => valuation_subring_not_mem_iff q (ι l)
private theorem renaming_of_stabilized_element (hq : 2 ≤ q) {g : eventually_stabilizing_equiv (ZMod q)} {n : ℕ} (h : eventually_stabilizing_equiv.closure_under_ops_analytic_closure_operations g n) :
    Renaming (matrix_row_operations_rref.H_det_one ι hq g.1) (variable_set_upto_n q ι n) :=
  matrix_row_operations_rref.renaming_from_linear_equiv ι hq (matrix_row_operations_rref.inverse_linear_equiv_evaluation ι hq g.1) (fun ω _ => matrix_row_operations_rref.inverse_perm_agrees_outside_range ι hq g.1 ω)
    (fun l hl => h.1 l (by simpa using hl)) fun l hl => h.2 l (Finset.mem_range.1 hl)
theorem exists_renaming_homomorphism : ∃ ρ : eventually_stabilizing_equiv (ZMod q) →* equiv_relabeling_as_monodromy_matrix, 2 ≤ q → ∀ g, (∀ a, loc_rename (ρ g) (eval_2 q ι a) = eval_2 q ι (g.1 a)) ∧
    ∀ n, eventually_stabilizing_equiv.closure_under_ops_analytic_closure_operations g n → Renaming (ρ g).1 (variable_set_upto_n q ι n) := by
  by_cases hq : 2 ≤ q
  · refine ⟨((matrix_row_operations_rref.H_det_one ι hq).comp (eventually_stabilizing_equiv (ZMod q)).subtype).codRestrict (exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) fun g => ?_,
      fun _ g => ⟨fun a => funext fun ω => matrix_row_operations_rref.inverse_linear_equiv_evaluation ι hq g.1 ω a, fun n => renaming_of_stabilized_element q ι hq⟩⟩
    obtain ⟨n, hn⟩ := (eventually_stabilizing_equiv.stabilized_up_to_eventually g).exists
    exact ⟨_, renaming_of_stabilized_element q ι hq hn⟩
  · exact ⟨1, fun h => (hq h).elim⟩
def sq_2 : eventually_stabilizing_equiv (ZMod q) →* equiv_relabeling_as_monodromy_matrix := (exists_renaming_homomorphism q ι).choose
variable {q}
theorem renaming_hom_commutes_with_eval (hq : 2 ≤ q) (g : eventually_stabilizing_equiv (ZMod q)) (a) : loc_rename (sq_2 q ι g) (eval_2 q ι a) = eval_2 q ι (g.1 a) :=
  ((exists_renaming_homomorphism q ι).choose_spec hq g).1 a
theorem renaming_hom_respects_renaming (hq : 2 ≤ q) {g : eventually_stabilizing_equiv (ZMod q)} {n} (h : eventually_stabilizing_equiv.closure_under_ops_analytic_closure_operations g n) : Renaming (sq_2 q ι g).1 (variable_set_upto_n q ι n) :=
  ((exists_renaming_homomorphism q ι).choose_spec hq g).2 n h
theorem eval_single_basis (l : ℕ) : eval_2 q ι (Finsupp.single l 1) = coeff_in_W_of_sum_mem q (ι l) :=
  funext fun ω => matrix_row_operations_rref.ev_single_eq ι ω l
theorem form_translation_formula (a b) : eval_2 q ι (a + b) = fun ω => eval_2 q ι a ω + eval_2 q ι b ω :=
  funext fun ω => (matrix_row_operations_rref.ev q ι ω).map_add a b
theorem vandermonde_smul_C (c : ZMod q) (a) : eval_2 q ι (c • a) = fun ω => c * eval_2 q ι a ω :=
  funext fun ω => (matrix_row_operations_rref.ev q ι ω).map_smul c a
theorem eval_depends_on_finite_vars {a : ℕ →₀ ZMod q} {n : ℕ} (h : a.support ⊆ Finset.range n) :
    DependsOn (eval_2 q ι a) (variable_set_upto_n q ι n : Set pair_index_type_entropy_decomposition_determinant) :=
  fun _ _ agree => matrix_row_operations_rref.eval_congr_on_vars ι fun _ hl => agree _ (Finset.mem_image_of_mem _ (h hl))
theorem variables_are_independent (hq : 2 ≤ q) (n : ℕ) : (partition_block.identity_basis (variable_set_upto_n q ι n)).Is fun ω (l : Fin n) => coeff_in_W_of_sum_mem q (ι l) ω := by
  refine Setoid.ext fun ω ω' => ⟨fun h => funext fun ⟨m, hm⟩ => ?_, fun h => funext fun l => ?_⟩
  · obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hm
    exact (matrix_row_operations_rref.eq_iff_eval_eq hq).1 (congrFun h ⟨l, Finset.mem_range.1 hl⟩)
  · exact (matrix_row_operations_rref.eq_iff_eval_eq hq).2 (congrFun h ⟨_, Finset.mem_image_of_mem _ (Finset.mem_range.2 l.2)⟩)
theorem renaming_preservation_under_finsupp_fixed_points (hq : 2 ≤ q) {g : eventually_stabilizing_equiv (ZMod q)} {s : Finset ℕ}
    (h : ∀ l ∉ s, g.1 (Finsupp.single l 1) = Finsupp.single l 1) :
    Renaming (sq_2 q ι g).1 (s.image (fun l => valuation_subring_not_mem_iff q (ι l)) ∪
      (s.biUnion fun l => (g.1 (Finsupp.single l 1)).support).image fun l => valuation_subring_not_mem_iff q (ι l)) := by
  obtain ⟨n, hn⟩ := (eventually_stabilizing_equiv.stabilized_up_to_eventually g).exists
  rw [← Finset.image_union]
  refine matrix_row_operations_rref.renaming_from_linear_equiv ι hq (fun ω a => congrFun (renaming_hom_commutes_with_eval ι hq g a) ω) (fun ω m hm => ?_)
    (fun l hl => h l fun hs => hl (Finset.mem_union_left _ hs)) fun l hl => ?_
  · refine congrFun ((renaming_hom_respects_renaming ι hq hn).inv_2.1 ω) ⟨m, fun mem => ?_⟩
    obtain ⟨l, -, e⟩ := Finset.mem_image.1 mem
    exact hm l e
  · by_cases hs : l ∈ s
    · exact fun k hk => Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨l, hs, hk⟩)
    · rw [h l hs]
      exact Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.2 hl)
variable {p : ℕ} [Fact p.Prime] {n : ℕ}
def reduce_mod_p_probabilistic_independence_bounds_2 (a : ℕ →₀ ZMod (p ^ (n + 1))) : ℕ →₀ ZMod p := a.mapRange (zmod_digit_extraction p 0) (by simp [zmod_digit_extraction])
private theorem reduce_mod_p_eq_coeff_map (a : ℕ →₀ ZMod (p ^ (n + 1))) : reduce_mod_p_probabilistic_independence_bounds_2 a = matrix_row_operations_rref.d_minus (cast_ring_hom_zmod p n) a :=
  Finsupp.ext fun l => zmod_cast_hom_zero_exp (a l)
private theorem zero_mod_p_implies_divisible_by_p {x : ZMod (p ^ (n + 1))} (h : zmod_digit_extraction p 0 x = 0) : (p : ZMod (p ^ (n + 1))) ∣ x := by
  rw [zmod_digit_extraction, pow_zero, Nat.div_one, ZMod.natCast_eq_zero_iff] at h
  simpa using Nat.cast_dvd_cast (α := ZMod (p ^ (n + 1))) h
private def perturbed_point (p n : ℕ) [Fact p.Prime] : matrix_row_operations_rref.section_data (cast_ring_hom_zmod p n) where
  sec c := c.val
  sec_zero_eq_zero := by simp
  one_in_unit_filtered_set := by rw [ZMod.val_one, Nat.cast_one]
  phi_sec_eq_id c := by rw [map_natCast, ZMod.natCast_zmod_val]
  π := p
  nil := ⟨n + 1, by rw [← Nat.cast_pow, ZMod.natCast_self]⟩
  dvd x h := zero_mod_p_implies_divisible_by_p ((zmod_cast_hom_zero_exp x).trans h)
theorem surjective_ring_hom_lift : ∃ b : eventually_stabilizing_equiv (ZMod (p ^ (n + 1))) →* eventually_stabilizing_equiv (ZMod p), Function.Surjective b ∧
    (∀ g a, (b g).1 (reduce_mod_p_probabilistic_independence_bounds_2 a) = reduce_mod_p_probabilistic_independence_bounds_2 (g.1 a)) ∧ ∀ h m, eventually_stabilizing_equiv.closure_under_ops_analytic_closure_operations h m → ∃ g, b g = h ∧ eventually_stabilizing_equiv.closure_under_ops_analytic_closure_operations g m := by
  let b : eventually_stabilizing_equiv (ZMod (p ^ (n + 1))) →* eventually_stabilizing_equiv (ZMod p) :=
    { toFun g := ⟨matrix_row_operations_rref.b_evaluation (cast_ring_hom_zmod p n) g.1, g.2.mono fun l hl => by
        rw [matrix_row_operations_rref.equiv_extension_coe, matrix_row_operations_rref.end_extension_on_basis, LinearEquiv.coe_coe, hl, matrix_row_operations_rref.coeff_map_single_matrix_row_operations_rref, map_one]⟩
      map_one' := Subtype.ext (LinearEquiv.toLinearMap_injective (matrix_row_operations_rref.end_extension_preserves_id _))
      map_mul' g h := Subtype.ext (LinearEquiv.toLinearMap_injective (matrix_row_operations_rref.end_extension_mul _ g.1.toLinearMap h.1.toLinearMap)) }
  have lift : ∀ h, ∃ g, b g = h ∧ ∀ m, eventually_stabilizing_equiv.closure_under_ops_analytic_closure_operations h m → eventually_stabilizing_equiv.closure_under_ops_analytic_closure_operations g m := fun h => by
    obtain ⟨g, hg, col⟩ := (perturbed_point p n).lift_equiv_from_images h.1 _ fun l => (perturbed_point p n).lift_then_map_is_id (h.1 (Finsupp.single l 1))
    have fixed : ∀ l, h.1 (Finsupp.single l 1) = Finsupp.single l 1 → g (Finsupp.single l 1) = Finsupp.single l 1 :=
      fun l hl => by rw [col, hl, matrix_row_operations_rref.section_data.lift_single_is_single]
    refine ⟨⟨g, h.2.mono fixed⟩, Subtype.ext hg, fun m hm => ⟨fun l hl => fixed l (hm.1 l hl), fun l hl => ?_⟩⟩
    exact (col l).symm ▸ ((perturbed_point p n).lift_support_subset_matrix_row_operations_rref_2 _).trans (hm.2 l hl)
  refine ⟨b, fun h => (lift h).imp fun _ => And.left, fun g a => ?_, fun h m hm => (lift h).imp fun _ hg =>
    ⟨hg.1, hg.2 m hm⟩⟩
  rw [reduce_mod_p_eq_coeff_map, reduce_mod_p_eq_coeff_map]
  exact matrix_row_operations_rref.end_extension_commutes _ g.1.toLinearMap a
private theorem extend_linear_independent_finsupp_to_automorphism {σ : Type} [Finite σ] (a : σ → ℕ →₀ ZMod (p ^ (n + 1)))
    (h : LinearIndependent (ZMod p) fun i => reduce_mod_p_probabilistic_independence_bounds_2 (a i)) (i : σ ↪ ℕ) :
    ∃ g : eventually_stabilizing_equiv (ZMod (p ^ (n + 1))), ∀ l, g.1 (Finsupp.single (i l) 1) = a l := by
  obtain ⟨g₀, tail_span, of_target⟩ := matrix_row_operations_rref.equiv_agreeing_at_top_on_embedding _ h i
  let v : ℕ → ℕ →₀ ZMod (p ^ (n + 1)) := Function.extend i a fun l => (perturbed_point p n).lift (g₀ (Finsupp.single l 1))
  have off : ∀ l, (¬∃ k, i k = l) → v l = (perturbed_point p n).lift (g₀ (Finsupp.single l 1)) :=
    fun l hl => Function.extend_apply' _ _ l hl
  have ratio_le_sum_cross : ∀ l, matrix_row_operations_rref.d_minus (cast_ring_hom_zmod p n) (v l) = g₀ (Finsupp.single l 1) := fun l => by
    by_cases hl : ∃ k, i k = l
    · obtain ⟨k, rfl⟩ := hl
      rw [of_target, reduce_mod_p_eq_coeff_map, show v (i k) = a k from i.injective.extend_apply _ _ k]
    · rw [off l hl, matrix_row_operations_rref.section_data.lift_then_map_is_id]
  obtain ⟨g, -, col⟩ := (perturbed_point p n).lift_equiv_from_images g₀ v ratio_le_sum_cross
  refine ⟨⟨g, ?_⟩, fun l => (col _).trans (i.injective.extend_apply _ _ l)⟩
  filter_upwards [tail_span, (Set.finite_range i).eventually_cofinite_notMem.filter_mono Nat.cofinite_eq_atTop.ge]
    with l fixed hl
  rw [col, off l hl, fixed, matrix_row_operations_rref.section_data.lift_single_is_single]
private theorem coordinate_eval_is_measurable [NeZero q] (hq : 2 ≤ q) {σ : Type} [Fintype σ] [DecidableEq σ] {i : σ ↪ ℕ}
    {g : eventually_stabilizing_equiv (ZMod q)} {a : σ → ℕ →₀ ZMod q} (h : ∀ l, g.1 (Finsupp.single (i l) 1) = a l) :
    proper_analytic_action_data fun ω α => eval_2 q ι (a α) ω := by
  convert (well_behaved_via_embedding hq (i.trans ι)).loc_rename (sq_2 q ι g) using 1
  funext ω α
  rw [← h, ← renaming_hom_commutes_with_eval ι hq, eval_single_basis]
  rfl
theorem chain_factorization {m : ℕ} (a : Fin m → ℕ →₀ ZMod (p ^ (n + 1)))
    (h : LinearIndependent (ZMod p) fun i => reduce_mod_p_probabilistic_independence_bounds_2 (a i)) (i : Fin m ↪ ℕ) :
    ∃ g : eventually_stabilizing_equiv (ZMod (p ^ (n + 1))), ∀ l, g.1 (Finsupp.single (i l) 1) = a l :=
  extend_linear_independent_finsupp_to_automorphism a h i
theorem linear_independent_implies_vandermonde_nonvanishing {σ : Type} [Fintype σ] [DecidableEq σ] (a : σ → ℕ →₀ ZMod (p ^ (n + 1)))
    (h : LinearIndependent (ZMod p) fun i => reduce_mod_p_probabilistic_independence_bounds_2 (a i)) : proper_analytic_action_data fun ω α => eval_2 _ ι (a α) ω := by
  obtain ⟨g, hg⟩ := extend_linear_independent_finsupp_to_automorphism a h ((Fintype.equivFin σ).toEmbedding.trans Fin.valEmbedding)
  exact coordinate_eval_is_measurable ι ((Fact.out : p.Prime).two_le.trans (Nat.le_self_pow n.succ_ne_zero p)) hg
theorem linear_independent_over_ZMod_p_implies_evaluation {σ : Type} [Fintype σ] [DecidableEq σ] (a : σ → ℕ →₀ ZMod p)
    (h : LinearIndependent (ZMod p) a) : proper_analytic_action_data fun ω α => eval_2 p ι (a α) ω := by
  obtain ⟨g, tail_span, hg⟩ := matrix_row_operations_rref.equiv_agreeing_at_top_on_embedding a h ((Fintype.equivFin σ).toEmbedding.trans Fin.valEmbedding)
  exact coordinate_eval_is_measurable ι (Fact.out : p.Prime).two_le (g := ⟨g, tail_span⟩) hg
private theorem row_operation_scalar_multiple_iteration {σ R : Type} [DecidableEq σ] [CommRing R] {P : Matrix σ σ R → Prop} {l l' : σ}
    (ne : l ≠ l') {c : R} (step : ∀ g, P g → P (g.updateRow l (g l + c • g l'))) (k : ℕ) (g : Matrix σ σ R)
    (h : P g) : P (g.updateRow l (g l + (c * k) • g l')) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    have := step _ ih
    rwa [Matrix.updateRow_self, Matrix.updateRow_ne ne.symm, Matrix.updateRow_idem, add_assoc, ← add_smul,
      ← mul_add_one, ← Nat.cast_add_one] at this
theorem unit_matrix_property_propagation {σ : Type} [Fintype σ] [DecidableEq σ] (s : Finset σ)
    (P : Matrix σ σ (ZMod (p ^ (n + 1))) → Prop) (h1 : P 1)
    (hu : ∀ g (l : σ) (β : (ZMod (p ^ (n + 1)))ˣ), P g → P (g.updateRow l ((β : ZMod (p ^ (n + 1))) • g l)))
    (ha : ∀ g (l l' : σ), l ≠ l' → (l' ∈ s ∨ l ∉ s ∧ l' ∉ s) → P g → P (g.updateRow l (g l + g l')))
    (hp : ∀ g (l l' : σ), l ≠ l' → P g → P (g.updateRow l (g l + (p : ZMod (p ^ (n + 1))) • g l')))
    (g : Matrix σ σ (ZMod (p ^ (n + 1)))) (hg : IsUnit g) (hs : ∀ l ∈ s, ∀ l' ∉ s, zmod_digit_extraction p 0 (g l l') = 0) : P g := by
  have not_unit_iff : ∀ x : ZMod (p ^ (n + 1)), ¬IsUnit x ↔ zmod_digit_extraction p 0 x = 0 := fun x => by rw [is_unit_iff_digit_zero_ne_zero, not_not]
  have : IsLocalHom (cast_ring_hom_zmod p n) := ⟨fun x hx => (is_unit_iff_digit_zero_ne_zero x).2 ((zmod_cast_hom_zero_exp x).trans_ne hx.ne_zero)⟩
  have := (cast_ring_hom_zmod p n).domain_isLocalRing
  refine matrix_row_operations_rref.row_op_closed_property.induction (s := s) ⟨hu, fun g l l' c hc h => ?_⟩ h1 hg
    fun l hl l' hl' => (not_unit_iff _).2 (hs l hl l' hl')
  by_cases block : l ∈ s ∧ l' ∉ s
  · obtain ⟨k, rfl⟩ := zero_mod_p_implies_divisible_by_p ((not_unit_iff c).1 (hc.2 block.1 block.2))
    simpa only [ZMod.natCast_zmod_val] using row_operation_scalar_multiple_iteration hc.1 (fun g => hp g l l' hc.1) k.val g h
  · have := row_operation_scalar_multiple_iteration (c := 1) hc.1 (fun g hg => by simpa using ha g l l' hc.1 (by tauto) hg) c.val g h
    rwa [one_mul, ZMod.natCast_zmod_val] at this
end subalgebra_extension_existence

def one_point_linear_combination {p : ℕ} {R Ω : Type} [CommRing R] (E₁ E₂ : Ω → R) : OnePoint (ZMod p) → Ω → R
  | OnePoint.infty => E₂
  | (s : ZMod p) => fun ω => E₁ ω + (s.val : R) * E₂ ω
def one_point_swap_projection {p : ℕ} {R Ω : Type} (E₁ E₂ : Ω → R) : OnePoint (ZMod p) → Ω → R
  | OnePoint.infty => E₁
  | (_ : ZMod p) => E₂
theorem single_row_update_preserves_independence {p q : ℕ} [NeZero q] {E₁ E₂ : product_finite_type → ZMod q} (h : proper_analytic_action_data (computable_pair_computable_function_closure_5_2 E₁ E₂)) (s : OnePoint (ZMod p)) :
    proper_analytic_action_data (computable_pair_computable_function_closure_5_2 (one_point_linear_combination E₁ E₂ s) (one_point_swap_projection E₁ E₂ s)) ∧ measurable_wrt (computable_pair_computable_function_closure_5_2 (one_point_linear_combination E₁ E₂ s) (one_point_swap_projection E₁ E₂ s)) (computable_pair_computable_function_closure_5_2 E₁ E₂) ∧
      measurable_wrt (computable_pair_computable_function_closure_5_2 E₁ E₂) (computable_pair_computable_function_closure_5_2 (one_point_linear_combination E₁ E₂ s) (one_point_swap_projection E₁ E₂ s)) := by
  obtain ⟨e, he⟩ : ∃ e : ZMod q × ZMod q ≃ ZMod q × ZMod q,
      computable_pair_computable_function_closure_5_2 (one_point_linear_combination E₁ E₂ s) (one_point_swap_projection E₁ E₂ s) = e ∘ computable_pair_computable_function_closure_5_2 E₁ E₂ := by
    cases s with
    | infty => exact ⟨Equiv.prodComm _ _, rfl⟩
    | coe s => exact ⟨Equiv.prodCongrLeft fun y => Equiv.addRight (s.val * y), rfl⟩
  rw [he]
  exact ⟨h.comp (equiv_preserves_independence_probabilistic_independence_bounds e), fun _ _ => congrArg e, fun _ _ eq => e.injective eq⟩

end entropy_decomposition_determinant.probabilistic_independence_bounds
