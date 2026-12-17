module

public import Proofs.empty_module_18

import Proofs.eval_index_independence

import Proofs.finsupp_ring_hom_extension

import Proofs.matrix_row_operations

@[expose] public section

open Filter

open scoped BigOperators

set_option linter.unusedSectionVars false

noncomputable section

namespace entropy_decomposition_determinant.probabilistic_independence_bounds

section Digits

variable (p : ℕ)

def truncated_composition_in_kernel (j : ℕ) {q : ℕ} (x : ZMod q) : ZMod (p ^ j) := (x.val : ZMod (p ^ j))

def distribution_concentration_property (i : ℕ) {q : ℕ} (x : ZMod q) : ZMod p := ((x.val / p ^ i : ℕ) : ZMod p)

def divide_to_zmod_p_pow_j (j : ℕ) (x : ZMod (p ^ (j + 1))) : ZMod (p ^ j) := ((x.val / p : ℕ) : ZMod (p ^ j))

def up (j : ℕ) (x : ZMod (p ^ j)) : ZMod (p ^ (j + 1)) := ((p * x.val : ℕ) : ZMod (p ^ (j + 1)))

variable {p} [Fact p.Prime]

private def zmod_cast_ring_hom (p n : ℕ) : ZMod (p ^ (n + 1)) →+* ZMod p :=
  ZMod.castHom (dvd_pow_self p n.succ_ne_zero) (ZMod p)

private theorem teichmuller_char_zero {n : ℕ} (x : ZMod (p ^ (n + 1))) : distribution_concentration_property p 0 x = zmod_cast_ring_hom p n x := by
  rw [distribution_concentration_property, zmod_cast_ring_hom, ZMod.castHom_apply, ZMod.cast_eq_val, pow_zero, Nat.div_one]

theorem equals_cast_hom {j n : ℕ} (h : j ≤ n) (x : ZMod (p ^ n)) :
    truncated_composition_in_kernel p j x = ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ j)) x := by
  rw [truncated_composition_in_kernel, ZMod.natCast_val, ZMod.castHom_apply]

theorem reduction_additive {j n : ℕ} (h : j ≤ n) (x y : ZMod (p ^ n)) :
    truncated_composition_in_kernel p j (x + y) = truncated_composition_in_kernel p j x + truncated_composition_in_kernel p j y := by simp only [equals_cast_hom h, map_add]

theorem residue_map_multiplicative_valuation_subring_residue_4 {j n : ℕ} (h : j ≤ n) (x y : ZMod (p ^ n)) :
    truncated_composition_in_kernel p j (x * y) = truncated_composition_in_kernel p j x * truncated_composition_in_kernel p j y := by simp only [equals_cast_hom h, map_mul]

theorem reduction_at_n_is_identity {n : ℕ} (x : ZMod (p ^ n)) : truncated_composition_in_kernel p n x = x := ZMod.natCast_zmod_val x

set_option linter.unusedVariables false in
theorem reduction_transitive_probabilistic_independence_bounds {i j n : ℕ} (h : i ≤ j) (h' : j ≤ n) (x : ZMod (p ^ n)) :
    truncated_composition_in_kernel p i (truncated_composition_in_kernel p j x) = truncated_composition_in_kernel p i x := by
  simp only [equals_cast_hom, h, h', h.trans h', ← RingHom.comp_apply, ZMod.castHom_comp]

theorem reduction_eq_iff_dvd {j n : ℕ} (h : j ≤ n) (x y : ZMod (p ^ n)) :
    truncated_composition_in_kernel p j x = truncated_composition_in_kernel p j y ↔ (p : ZMod (p ^ n)) ^ j ∣ x - y := by
  rw [equals_cast_hom h, equals_cast_hom h, ← sub_eq_zero, ← map_sub]
  refine ⟨fun hz => ?_, fun ⟨c, hc⟩ => by
    rw [hc, map_mul, map_pow, map_natCast, ← Nat.cast_pow, ZMod.natCast_self, zero_mul]⟩
  rw [← ZMod.natCast_zmod_val (x - y), map_natCast, ZMod.natCast_eq_zero_iff] at hz
  exact hz.elim fun k hk => ⟨k, by rw [← ZMod.natCast_zmod_val (x - y), hk]; push_cast; rfl⟩

theorem reduction_preserves_units {j n : ℕ} (h : j ≤ n) {x : ZMod (p ^ n)} (hx : IsUnit x) :
    IsUnit (truncated_composition_in_kernel p j x) := by rw [equals_cast_hom h]; exact hx.map _

theorem isUnit_iff_coeff_zero_ne {n : ℕ} (x : ZMod (p ^ (n + 1))) : IsUnit x ↔ distribution_concentration_property p 0 x ≠ 0 := by
  rw [← ZMod.natCast_zmod_val x, ZMod.isUnit_iff_coprime, Nat.coprime_pow_right_iff n.succ_pos,
    Nat.coprime_comm, (Fact.out : p.Prime).coprime_iff_not_dvd, distribution_concentration_property, ZMod.natCast_zmod_val x,
    pow_zero, Nat.div_one, Ne, ZMod.natCast_eq_zero_iff]

set_option linter.unusedVariables false in
theorem digit_of_reduction {i j n : ℕ} (h : i < j) (h' : j ≤ n) (x : ZMod (p ^ n)) :
    distribution_concentration_property p i (truncated_composition_in_kernel p j x) = distribution_concentration_property p i x := by
  simp only [distribution_concentration_property, truncated_composition_in_kernel, ZMod.val_natCast]
  rw [show p ^ j = p ^ i * p ^ (j - i) by rw [← pow_add]; congr 1; omega,
    Nat.mod_mul_right_div_self, ZMod.natCast_eq_natCast_iff',
    Nat.mod_mod_of_dvd _ (dvd_pow_self p (by omega))]

theorem digit_shift (i j : ℕ) (x : ZMod (p ^ (j + 1))) : distribution_concentration_property p i (divide_to_zmod_p_pow_j p j x) = distribution_concentration_property p (i + 1) x := by
  rw [distribution_concentration_property, distribution_concentration_property, divide_to_zmod_p_pow_j, ZMod.val_natCast, Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul
    (Nat.Prime.pos Fact.out)).2 (pow_succ p j ▸ ZMod.val_lt x)), Nat.div_div_eq_div_mul,
    ← pow_succ']

theorem digit_zero_additive_probabilistic_independence_bounds_3 {n : ℕ} (x y : ZMod (p ^ (n + 1))) :
    distribution_concentration_property p 0 (x + y) = distribution_concentration_property p 0 x + distribution_concentration_property p 0 y := by simp [distribution_concentration_property]

theorem digit_zero_multiplicative_probabilistic_independence_bounds_3 {n : ℕ} (x y : ZMod (p ^ (n + 1))) :
    distribution_concentration_property p 0 (x * y) = distribution_concentration_property p 0 x * distribution_concentration_property p 0 y := by simp [distribution_concentration_property]

private theorem injective_comp_equiv {Γ Γ' Δ : Type} [Fintype Γ] [Fintype Γ'] [Fintype Δ]
    (e : Γ ≃ Γ') {f : Γ' → Δ} (hf : uniform_fiber_cardinality f) : uniform_fiber_cardinality (f ∘ e) := fun c => by
  rw [Fintype.card_congr e, ← hf c]
  congr 1
  exact Nat.card_congr (e.subtypeEquiv fun _ => Iff.rfl)

theorem reduction_injective_probabilistic_independence_bounds {j n : ℕ} (h : j ≤ n) : uniform_fiber_cardinality (truncated_composition_in_kernel p j : ZMod (p ^ n) → _) := by
  rw [show (truncated_composition_in_kernel p j : ZMod (p ^ n) → _) =
    ⇑(ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ j))).toAddMonoidHom from funext (equals_cast_hom h)]
  exact surjective_add_hom_is_measurable _ (ZMod.ringHom_surjective _)

theorem digit_bijective (n : ℕ) :
    Function.Bijective fun (x : ZMod (p ^ n)) (i : Fin n) => distribution_concentration_property p i x := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun x y hxy => ?_, by simp [ZMod.card]⟩
  have key (k : ℕ) (hk : k ≤ n) : x.val % p ^ k = y.val % p ^ k := by
    induction k with | zero => simp [Nat.mod_one] | succ k ih =>
      rw [Nat.mod_pow_succ, Nat.mod_pow_succ, ih (by omega), congrArg (p ^ k * ·) ?_]
      simpa [distribution_concentration_property, ZMod.natCast_eq_natCast_iff'] using congrFun hxy ⟨k, hk⟩
  exact ZMod.val_injective _ (by simpa [Nat.mod_eq_of_lt (ZMod.val_lt _)] using key n le_rfl)

theorem digit_injective {i n : ℕ} (h : i < n) : uniform_fiber_cardinality (distribution_concentration_property p i : ZMod (p ^ n) → _) :=
  injective_comp_equiv (Equiv.ofBijective _ (digit_bijective (p := p) n))
    (surjective_add_hom_is_measurable (Pi.evalAddMonoidHom (fun _ : Fin n => ZMod p) ⟨i, h⟩) fun c => ⟨fun _ => c, rfl⟩)

theorem lift_of_lift_eq_self (j : ℕ) : uniform_fiber_cardinality (divide_to_zmod_p_pow_j p j) := by
  have hb : Function.Bijective fun x : ZMod (p ^ (j + 1)) => (distribution_concentration_property p 0 x, divide_to_zmod_p_pow_j p j x) := by
    refine (Fintype.bijective_iff_injective_and_card _).2
      ⟨fun x y hxy => ?_, by simp [ZMod.card, pow_succ']⟩
    obtain ⟨h0, h1⟩ := Prod.mk.inj hxy
    refine (digit_bijective (j + 1)).1 (funext fun i => Fin.cases h0 (fun i => ?_) i)
    simpa only [Fin.val_succ, ← digit_shift] using congrArg (distribution_concentration_property p i) h1
  exact injective_comp_equiv (Equiv.ofBijective _ hb)
    (surjective_add_hom_is_measurable (AddMonoidHom.snd _ _) Prod.snd_surjective)

section

private theorem prime_is_nonzero_instance : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩

attribute [local instance] prime_is_nonzero_instance

private theorem teichmuller_nat_cast {n i : ℕ} (hi : i < n + 1) (N : ℕ) :
    distribution_concentration_property p i (N : ZMod (p ^ (n + 1))) = ((N / p ^ i : ℕ) : ZMod p) := by
  have hsplit : p ^ (n + 1) = p ^ i * p ^ (n + 1 - i) := by
    rw [← pow_add, Nat.add_sub_cancel' hi.le]
  rw [distribution_concentration_property, ZMod.val_natCast, hsplit, Nat.mod_mul_right_div_self, ZMod.natCast_eq_natCast_iff']
  exact Nat.mod_mod_of_dvd _ (dvd_pow_self p (by omega))

private theorem trunc_add_mul_p (j r h : ℕ) :
    divide_to_zmod_p_pow_j p j ((r + p * h : ℕ) : ZMod (p ^ (j + 1))) = ((r / p : ℕ) : ZMod (p ^ j)) + h := by
  rw [divide_to_zmod_p_pow_j, ZMod.val_natCast, pow_succ', Nat.mod_mul_right_div_self, ZMod.natCast_mod,
    Nat.add_mul_div_left _ _ (Fact.out : p.Prime).pos, Nat.cast_add]

end

theorem digit_trunc_bijective (j : ℕ) :
    Function.Bijective fun x : ZMod (p ^ (j + 1)) => (distribution_concentration_property p 0 x, divide_to_zmod_p_pow_j p j x) := by
  refine (Fintype.bijective_iff_surjective_and_card _).2
    ⟨fun ad_orthogonality ↦ ⟨((ad_orthogonality.1.val + p * ad_orthogonality.2.val : ℕ) : ZMod (p ^ (j + 1))), ?_⟩, by simp [pow_succ']⟩
  dsimp only
  rw [trunc_add_mul_p, teichmuller_nat_cast (Nat.succ_pos j), Nat.div_eq_of_lt (ZMod.val_lt ad_orthogonality.1)]
  simp

theorem trunc_additive_cocycle (j : ℕ) : ∃ κ : ZMod p → ZMod p → ZMod (p ^ j), ∀ x y : ZMod (p ^ (j + 1)),
    divide_to_zmod_p_pow_j p j (x + y) = divide_to_zmod_p_pow_j p j x + divide_to_zmod_p_pow_j p j y + κ (distribution_concentration_property p 0 x) (distribution_concentration_property p 0 y) := by
  refine ⟨fun a b ↦ ((a.val + b.val) / p : ℕ), fun x y ↦ ?_⟩
  have hsum : x + y = ((x.val % p + y.val % p + p * (x.val / p + y.val / p) : ℕ) :
      ZMod (p ^ (j + 1))) := by
    rw [show x.val % p + y.val % p + p * (x.val / p + y.val / p) = x.val + y.val by
      have := Nat.mod_add_div x.val p; have := Nat.mod_add_div y.val p; rw [mul_add]; omega]
    simp
  rw [hsum, trunc_add_mul_p]
  simp only [distribution_concentration_property, divide_to_zmod_p_pow_j, ZMod.val_natCast, pow_zero, Nat.div_one]
  push_cast
  ring

theorem trunc_mul_cocycle (j : ℕ) (β : ZMod (p ^ (j + 1))) : ∃ κ : ZMod p → ZMod (p ^ j), ∀ x,
    divide_to_zmod_p_pow_j p j (β * x) = truncated_composition_in_kernel p j β * divide_to_zmod_p_pow_j p j x + κ (distribution_concentration_property p 0 x) := by
  refine ⟨fun a ↦ (β.val * a.val / p : ℕ), fun x ↦ ?_⟩
  have H_product_rule : β * x = ((β.val * (x.val % p) + p * (β.val * (x.val / p)) : ℕ) :
      ZMod (p ^ (j + 1))) := by
    rw [mul_left_comm, ← mul_add, Nat.mod_add_div]
    simp
  rw [H_product_rule, trunc_add_mul_p]
  simp only [distribution_concentration_property, divide_to_zmod_p_pow_j, truncated_composition_in_kernel, ZMod.val_natCast, pow_zero, Nat.div_one]
  push_cast
  ring

theorem trunc_up_complement (j : ℕ) (x : ZMod (p ^ (j + 1))) (y : ZMod (p ^ j)) :
    divide_to_zmod_p_pow_j p j (x + up p j y) = divide_to_zmod_p_pow_j p j x + y ∧ distribution_concentration_property p 0 (x + up p j y) = distribution_concentration_property p 0 x := by
  have hx : x + up p j y = ((x.val + p * y.val : ℕ) : ZMod (p ^ (j + 1))) := by
    rw [Nat.cast_add, ZMod.natCast_zmod_val]; rfl
  rw [hx, trunc_add_mul_p, teichmuller_nat_cast (Nat.succ_pos j)]
  simp [divide_to_zmod_p_pow_j, distribution_concentration_property]

theorem up_eq_mul_p (j : ℕ) (x : ZMod (p ^ (j + 1))) : up p j (truncated_composition_in_kernel p j x) = p * x := by
  rw [up, truncated_composition_in_kernel, ZMod.val_natCast, ← Nat.mul_mod_mul_left, ← pow_succ', ZMod.natCast_mod,
    Nat.cast_mul, ZMod.natCast_zmod_val]

theorem digit_sum_cocycle {σ : Type} [Fintype σ] {n i : ℕ} (hi : i < n + 1) (a : σ → ZMod (p ^ (n + 1))) :
    ∃ κ : (σ → ZMod (p ^ i)) → ZMod p, ∀ x : σ → ZMod (p ^ (n + 1)),
      distribution_concentration_property p i (∑ α, a α * x α) = ∑ α, distribution_concentration_property p 0 (a α) * distribution_concentration_property p i (x α) + κ fun α => truncated_composition_in_kernel p i (x α) := by
  refine ⟨fun z ↦ ((∑ α, (a α).val * (z α).val) / p ^ i : ℕ), fun x ↦ ?_⟩
  have hsum : ∑ α, a α * x α = ((∑ α, (a α).val * ((x α).val % p ^ i) +
      p ^ i * ∑ α, (a α).val * ((x α).val / p ^ i) : ℕ) : ZMod (p ^ (n + 1))) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, mul_left_comm (p ^ i), ← mul_add,
      Nat.mod_add_div]
    simp
  rw [hsum, teichmuller_nat_cast hi, Nat.add_mul_div_left _ _ (pow_pos (Fact.out : p.Prime).pos i)]
  simp only [truncated_composition_in_kernel, distribution_concentration_property, ZMod.val_natCast, pow_zero, Nat.div_one]
  push_cast
  ring

end Digits

section subalgebra_extension_existence

def eventually_identity_linear_equiv_subgroup (R : Type) [CommRing R] : Subgroup ((ℕ →₀ R) ≃ₗ[R] (ℕ →₀ R)) where
  carrier := {g | ∀ᶠ n in atTop, g (Finsupp.single n 1) = Finsupp.single n 1}
  mul_mem' {g h} hg hh := (hg.and hh).mono fun n hn => by
    rw [LinearEquiv.mul_apply, hn.2, hn.1]
  one_mem' := Eventually.of_forall fun _ => rfl
  inv_mem' {g} hg := hg.mono fun n hn => by
    conv_lhs => rw [← hn]
    exact g.symm_apply_apply _

def eventually_identity_linear_equiv_subgroup.monotone_predicate_le {R : Type} [CommRing R] (g : eventually_identity_linear_equiv_subgroup R) (n : ℕ) : Prop :=
  (∀ l, n ≤ l → g.1 (Finsupp.single l 1) = Finsupp.single l 1) ∧
    ∀ l < n, (g.1 (Finsupp.single l 1)).support ⊆ Finset.range n

theorem eventually_identity_linear_equiv_subgroup.eventually_identity_stabilized_eventually {R : Type} [CommRing R] (g : eventually_identity_linear_equiv_subgroup R) : ∀ᶠ n in atTop, eventually_identity_linear_equiv_subgroup.monotone_predicate_le g n := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 g.2
  let top : ℕ → ℕ := fun l => (g.1 (Finsupp.single l 1)).support.sup id + 1
  refine eventually_atTop.2 ⟨max N ((Finset.range N).sup top), fun n hn => ⟨fun l hl =>
    hN l ((le_max_left _ _).trans (hn.trans hl)), fun l hl k hk => Finset.mem_range.2 ?_⟩⟩
  rcases lt_or_ge l N with h_mem_cast | h_mem_cast
  · exact ((Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)).trans_le (Finset.le_sup (f := top)
      (Finset.mem_range.2 h_mem_cast))).trans_le ((le_max_right _ _).trans hn)
  · rw [hN l h_mem_cast] at hk
    exact (Finset.mem_singleton.1 (Finsupp.support_single_subset hk)).trans_lt hl

variable (q : ℕ) (ι : ℕ ↪ ℕ)

def four_point_cayley_matrix (a : ℕ →₀ ZMod q) : saturation_set → ZMod q := fun ω => a.sum fun l c => c * submodule_finite_support_basis q (ι l) ω

def character_set_range (n : ℕ) : Finset pair_index_type_entropy_decomposition_determinant := (Finset.range n).image fun l => trace_JAJA q (ι l)

private theorem eval_finsupp_eq_ev (a : ℕ →₀ ZMod q) (ω : saturation_set) : four_point_cayley_matrix q ι a ω = matrix_row_operations_rref.ev q ι ω a := by
  simp [four_point_cayley_matrix, matrix_row_operations_rref.ev, Finsupp.linearCombination_apply, smul_eq_mul]

private theorem renaming_of_renaming_element (hq : 2 ≤ q) {g : eventually_identity_linear_equiv_subgroup (ZMod q)} {n : ℕ} (h : eventually_identity_linear_equiv_subgroup.monotone_predicate_le g n) :
    Renaming (matrix_row_operations_rref.multiplicative_action_instance ι hq g.1) (character_set_range q ι n) :=
  matrix_row_operations_rref.renaming_preservation_under_restricted_map ι hq (matrix_row_operations_rref.ev_symm_linear_equiv_to_perm ι hq g.1)
    (fun ω _ hn => matrix_row_operations_rref.symm_linear_equiv_to_perm_off_indices ι hq g.1 ω hn)
    (fun l hl => h.1 l (by simpa using hl)) (fun l hl => h.2 l (by simpa using hl))

theorem multiplicative_relabeling_preserves_structure : ∃ ρ : eventually_identity_linear_equiv_subgroup (ZMod q) →* equiv_relabeling_as_monodromy_matrix, 2 ≤ q → ∀ g,
    (∀ a, loc_action (ρ g) (four_point_cayley_matrix q ι a) = four_point_cayley_matrix q ι (g.1 a)) ∧
    ∀ n, eventually_identity_linear_equiv_subgroup.monotone_predicate_le g n → Renaming (ρ g).1 (character_set_range q ι n) := by
  by_cases hq : 2 ≤ q
  · refine ⟨⟨⟨fun g => ⟨matrix_row_operations_rref.multiplicative_action_instance ι hq g.1, (eventually_identity_linear_equiv_subgroup.eventually_identity_stabilized_eventually g).exists.elim fun _ hn =>
      ⟨_, renaming_of_renaming_element q ι hq hn⟩⟩, Subtype.ext (map_one _)⟩,
      fun _ _ => Subtype.ext (map_mul _ _ _)⟩,
      fun _ g => ⟨fun a => funext fun ω => ?_, fun _ hn => renaming_of_renaming_element q ι hq hn⟩⟩
    change four_point_cayley_matrix q ι a ((matrix_row_operations_rref.multiplicative_action_instance ι hq g.1).symm ω) = _
    rw [eval_finsupp_eq_ev, eval_finsupp_eq_ev]
    exact matrix_row_operations_rref.ev_symm_linear_equiv_to_perm ι hq g.1 ω a
  · exact ⟨1, fun h => absurd h hq⟩

def t_pow_r_eq : eventually_identity_linear_equiv_subgroup (ZMod q) →* equiv_relabeling_as_monodromy_matrix := (multiplicative_relabeling_preserves_structure q ι).choose

variable {q}

theorem renaming_hom_eval (hq : 2 ≤ q) (g : eventually_identity_linear_equiv_subgroup (ZMod q)) (a) :
    loc_action (t_pow_r_eq q ι g) (four_point_cayley_matrix q ι a) = four_point_cayley_matrix q ι (g.1 a) :=
  (Classical.choose_spec (multiplicative_relabeling_preserves_structure q ι) hq g).1 a

theorem renaming_hom_preserves_renaming (hq : 2 ≤ q) {g : eventually_identity_linear_equiv_subgroup (ZMod q)} {n} (h : eventually_identity_linear_equiv_subgroup.monotone_predicate_le g n) :
    Renaming (t_pow_r_eq q ι g).1 (character_set_range q ι n) :=
  (Classical.choose_spec (multiplicative_relabeling_preserves_structure q ι) hq g).2 n h

theorem eval_single_probabilistic_independence_bounds (l : ℕ) : four_point_cayley_matrix q ι (Finsupp.single l 1) = submodule_finite_support_basis q (ι l) :=
  funext fun _ => by simp [four_point_cayley_matrix]

theorem binary_form_additive (a b) : four_point_cayley_matrix q ι (a + b) = fun ω => four_point_cayley_matrix q ι a ω + four_point_cayley_matrix q ι b ω :=
  funext fun _ => Finsupp.sum_add_index' (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _

theorem eval_smul_probabilistic_independence_bounds_3 (c : ZMod q) (a) : four_point_cayley_matrix q ι (c • a) = fun ω => c * four_point_cayley_matrix q ι a ω :=
  funext fun _ => by simp [four_point_cayley_matrix, Finsupp.sum_smul_index', Finsupp.mul_sum, mul_assoc]

theorem eval_depends_on_finite_support {a : ℕ →₀ ZMod q} {n : ℕ} (h : a.support ⊆ Finset.range n) :
    DependsOn (four_point_cayley_matrix q ι a) (character_set_range q ι n : Set pair_index_type_entropy_decomposition_determinant) := fun ω ω' hω =>
  Finset.sum_congr rfl fun l hl => by simp only [submodule_finite_support_basis, hω _ (Finset.mem_image_of_mem _ (h hl))]

theorem generators_are_independent (hq : 2 ≤ q) (n : ℕ) :
    (partition_block.image_finset_under_embedding_dense_module_evaluation (character_set_range q ι n)).Is fun ω (l : Fin n) => submodule_finite_support_basis q (ι l) ω := by
  refine Setoid.ext fun ω ω' => ?_
  rw [Setoid.ker_def, partition_block.projection_2, tree_node_tree_pullback_submodule.move, Setoid.comap_rel, entropy_decomposition_determinant.submodule_family_from_aux, Setoid.ker_def]
  simp only [partition_block.image_finset_under_embedding_dense_module_evaluation, OneMemClass.coe_one, funext_iff, Subtype.forall]
  refine ⟨fun h m hm => ?_, fun h l =>
    (matrix_row_operations_rref.eval_eq_iff_pointwise_eq hq).2 (h _ (Finset.mem_image_of_mem _ (Finset.mem_range.2 l.isLt)))⟩
  obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hm
  exact (matrix_row_operations_rref.eval_eq_iff_pointwise_eq hq).1 (h ⟨l, Finset.mem_range.1 hl⟩)

theorem renaming_finite_support_renaming (hq : 2 ≤ q) {g : eventually_identity_linear_equiv_subgroup (ZMod q)} {s : Finset ℕ}
    (h : ∀ l ∉ s, g.1 (Finsupp.single l 1) = Finsupp.single l 1) :
    Renaming (t_pow_r_eq q ι g).1 (s.image (fun l => trace_JAJA q (ι l)) ∪
      (s.biUnion fun l => (g.1 (Finsupp.single l 1)).support).image fun l => trace_JAJA q (ι l)) := by
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ ω a, matrix_row_operations_rref.ev q ι ((t_pow_r_eq q ι g).val.symm ω) a =
      matrix_row_operations_rref.ev q ι ω (g.val a) := fun ω a => by
    simpa [matrix_row_operations_rref.ev, four_point_cayley_matrix, Finsupp.linearCombination_apply, smul_eq_mul] using
      congrFun (renaming_hom_eval ι hq g a) ω
  have h_prod_bound : ∀ ω (n : pair_index_type_entropy_decomposition_determinant), (∀ l, trace_JAJA q (ι l) ≠ n) → (t_pow_r_eq q ι g).val.symm ω n = ω n := by
    intro ω n hn
    obtain ⟨N, hN⟩ := (eventually_identity_linear_equiv_subgroup.eventually_identity_stabilized_eventually g).exists
    simpa using (congrFun (Setoid.ker_def.1 ((renaming_hom_preserves_renaming ι hq hN).1 ((t_pow_r_eq q ι g).val.symm ω)))
      ⟨n, fun h => by obtain ⟨l, -, hl⟩ := Finset.mem_image.1 h; exact hn l hl⟩).symm
  rw [← Finset.image_union]
  refine matrix_row_operations_rref.renaming_preservation_under_restricted_map ι hq homogeneous_form_eval_diophantine_approximation_main_2 h_prod_bound
    (fun l hl => h l fun h' => hl (Finset.mem_union_left _ h')) fun l hl => ?_
  by_cases hls : l ∈ s
  · exact (Finset.subset_biUnion_of_mem (fun l => (g.val (Finsupp.single l 1)).support) hls).trans
      Finset.subset_union_right
  · rw [h l hls]; exact Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.2 hl)

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

def reduce_mod_p_probabilistic_independence_bounds_3 (a : ℕ →₀ ZMod (p ^ (n + 1))) : ℕ →₀ ZMod p := a.mapRange (distribution_concentration_property p 0) (by simp [distribution_concentration_property])

private theorem reduction_kernel_is_divisible_by_p {x : ZMod (p ^ (n + 1))} (h : distribution_concentration_property p 0 x = 0) :
    (p : ZMod (p ^ (n + 1))) ∣ x := by
  simp only [distribution_concentration_property, pow_zero, Nat.div_one, ZMod.natCast_eq_zero_iff] at h
  obtain ⟨k, hk⟩ := h
  exact ⟨k, by rw [← ZMod.natCast_zmod_val x, hk, Nat.cast_mul]⟩

private def perturbed_point (p n : ℕ) [Fact p.Prime] : matrix_row_operations_rref.section_data (zmod_cast_ring_hom p n) where
  sec c := c.val
  sec_zero_eq_zero := by simp
  one_in_unit_filtered_set := by rw [ZMod.val_one, Nat.cast_one]
  phi_sec_eq_id c := by rw [map_natCast, ZMod.natCast_zmod_val]
  π := p
  nil := ⟨n + 1, by rw [← Nat.cast_pow, ZMod.natCast_self]⟩
  dvd x h := reduction_kernel_is_divisible_by_p ((teichmuller_char_zero x).trans h)

private theorem reduce_mod_p_eq_valuation_map (a : ℕ →₀ ZMod (p ^ (n + 1))) : reduce_mod_p_probabilistic_independence_bounds_3 a = matrix_row_operations_rref.conjugate_tau (zmod_cast_ring_hom p n) a :=
  Finsupp.ext fun k => by
    simp only [reduce_mod_p_probabilistic_independence_bounds_3, matrix_row_operations_rref.conjugate_tau, Finsupp.mapRange_apply]; exact teichmuller_char_zero _

theorem exists_surjective_renaming_reduction : ∃ b : eventually_identity_linear_equiv_subgroup (ZMod (p ^ (n + 1))) →* eventually_identity_linear_equiv_subgroup (ZMod p), Function.Surjective b ∧
    (∀ g a, (b g).1 (reduce_mod_p_probabilistic_independence_bounds_3 a) = reduce_mod_p_probabilistic_independence_bounds_3 (g.1 a)) ∧ ∀ h m, eventually_identity_linear_equiv_subgroup.monotone_predicate_le h m → ∃ g, b g = h ∧ eventually_identity_linear_equiv_subgroup.monotone_predicate_le g m := by
  have hb (g : (ℕ →₀ ZMod (p ^ (n + 1))) ≃ₗ[ZMod (p ^ (n + 1))] (ℕ →₀ ZMod (p ^ (n + 1)))) a :
      matrix_row_operations_rref.base_change_linear_equiv (zmod_cast_ring_hom p n) g (matrix_row_operations_rref.conjugate_tau (zmod_cast_ring_hom p n) a) =
        matrix_row_operations_rref.conjugate_tau (zmod_cast_ring_hom p n) (g a) := matrix_row_operations_rref.commute_end_finsupp _ _ a
  have ring_hom_ext_via_adic_hausdorff {e e' : (ℕ →₀ ZMod p) ≃ₗ[ZMod p] (ℕ →₀ ZMod p)}
      (h : ∀ a, e (matrix_row_operations_rref.conjugate_tau (zmod_cast_ring_hom p n) a) = e' (matrix_row_operations_rref.conjugate_tau (zmod_cast_ring_hom p n) a)) : e = e' :=
    LinearEquiv.ext fun z => by rw [← (perturbed_point p n).lift_is_left_inverse z]; exact h _
  let b : eventually_identity_linear_equiv_subgroup (ZMod (p ^ (n + 1))) →* eventually_identity_linear_equiv_subgroup (ZMod p) :=
    { toFun := fun g => ⟨matrix_row_operations_rref.base_change_linear_equiv (zmod_cast_ring_hom p n) g.1, g.2.mono fun k hk => by
        have := hb g.1 (Finsupp.single k 1)
        rwa [hk, matrix_row_operations_rref.map_finsupp_single, map_one] at this⟩
      map_one' := Subtype.ext (ring_hom_ext_via_adic_hausdorff fun a => hb _ a)
      map_mul' := fun g g' => Subtype.ext (ring_hom_ext_via_adic_hausdorff fun a => by
        show matrix_row_operations_rref.base_change_linear_equiv _ (g.1 * g'.1) _ = matrix_row_operations_rref.base_change_linear_equiv _ g.1 (matrix_row_operations_rref.base_change_linear_equiv _ g'.1 _)
        rw [hb, hb, hb]; rfl) }
  have lift : ∀ h m, eventually_identity_linear_equiv_subgroup.monotone_predicate_le h m → ∃ g, b g = h ∧ eventually_identity_linear_equiv_subgroup.monotone_predicate_le g m := by
    intro h m hm
    obtain ⟨g, hg, boolean_component_weight⟩ := (perturbed_point p n).lift_linear_equiv_existence h.1 (fun k => if k < m then
      (perturbed_point p n).lift (h.1 (Finsupp.single k 1)) else Finsupp.single k 1) fun k => by
        split_ifs with hk
        · exact (perturbed_point p n).lift_is_left_inverse _
        · rw [matrix_row_operations_rref.map_finsupp_single, map_one, hm.1 k (not_lt.1 hk)]
    have fix : ∀ k, m ≤ k → g (Finsupp.single k 1) = Finsupp.single k 1 := fun k hk => by
      simp [boolean_component_weight, not_lt.2 hk]
    exact ⟨⟨g, eventually_atTop.2 ⟨m, fix⟩⟩, Subtype.ext hg, fix, fun l hl => by
      rw [boolean_component_weight]; simp only [hl, ↓reduceIte]; exact ((perturbed_point p n).lift_support_subset_matrix_row_operations_rref_3 _).trans (hm.2 l hl)⟩
  refine ⟨b, fun h => ?_, fun g a => by rw [reduce_mod_p_eq_valuation_map, reduce_mod_p_eq_valuation_map]; exact hb g.1 a, lift⟩
  obtain ⟨m, hm⟩ := (eventually_identity_linear_equiv_subgroup.eventually_identity_stabilized_eventually h).exists
  exact (lift h m hm).imp fun _ => And.left

theorem exists_extension_mod_p_pow {m : ℕ} (a : Fin m → ℕ →₀ ZMod (p ^ (n + 1)))
    (h : LinearIndependent (ZMod p) fun i => reduce_mod_p_probabilistic_independence_bounds_3 (a i)) (i : Fin m ↪ ℕ) :
    ∃ g : eventually_identity_linear_equiv_subgroup (ZMod (p ^ (n + 1))), ∀ l, g.1 (Finsupp.single (i l) 1) = a l := by
  obtain ⟨h', homogeneous_form_eval_diophantine_approximation_main_2, hh⟩ := matrix_row_operations_rref.eventually_identity_linear_equiv (fun l => reduce_mod_p_probabilistic_independence_bounds_3 (a l)) h i
  let v : ℕ → ℕ →₀ ZMod (p ^ (n + 1)) :=
    Function.extend i a fun k => (perturbed_point p n).lift (h' (Finsupp.single k 1))
  have boolean_component_weight : ∀ k, matrix_row_operations_rref.conjugate_tau (zmod_cast_ring_hom p n) (v k) = h' (Finsupp.single k 1) := fun k => by
    by_cases hk : ∃ l, i l = k
    · obtain ⟨l, rfl⟩ := hk
      rw [show v (i l) = a l from i.injective.extend_apply _ _ _, ← reduce_mod_p_eq_valuation_map, hh]
    · rw [show v k = _ from Function.extend_apply' _ _ _ hk, matrix_row_operations_rref.section_data.lift_is_left_inverse]
  obtain ⟨g, -, hg⟩ := matrix_row_operations_rref.section_data.lift_linear_equiv_existence (perturbed_point p n) h' v boolean_component_weight
  have h_integrable_10 : ∀ᶠ k in atTop, ∀ l, i l ≠ k := eventually_atTop.2
    ⟨Finset.univ.sup (fun l => i l) + 1, fun k hk l hl => by
      have := Finset.le_sup (f := fun l => i l) (Finset.mem_univ l)
      omega⟩
  refine ⟨⟨g, (homogeneous_form_eval_diophantine_approximation_main_2.and h_integrable_10).mono fun k hk => ?_⟩, fun l => ?_⟩
  · rw [hg, show v k = _ from Function.extend_apply' _ _ _ (by rintro ⟨l, hl⟩; exact hk.2 l hl),
      hk.1, matrix_row_operations_rref.section_data.lift_single_eq_single]
  · exact (hg _).trans (i.injective.extend_apply _ _ _)

private theorem independent_implies_convolution_surjective_mod_q (ι : ℕ ↪ ℕ) {q : ℕ} [NeZero q] (hq : 2 ≤ q) {σ : Type}
    [Fintype σ] [DecidableEq σ] (a : σ → ℕ →₀ ZMod q)
    (ha : ∀ i : Fin (Fintype.card σ) ↪ ℕ, ∃ g : eventually_identity_linear_equiv_subgroup (ZMod q),
      ∀ l, g.1 (Finsupp.single (i l) 1) = a ((Fintype.equivFin σ).symm l)) :
    proper_analytic_action_data fun ω α => four_point_cayley_matrix q ι (a α) ω := by
  obtain ⟨g, hg⟩ := ha Fin.valEmbedding
  convert proper_analytic_action_data.loc_action (slice_preserves_validity (σ := σ) hq
    (((Fintype.equivFin σ).toEmbedding.trans Fin.valEmbedding).trans ι)) (t_pow_r_eq q ι g) using 1
  funext ω α
  rw [← Equiv.symm_apply_apply (Fintype.equivFin σ) α, ← hg, ← renaming_hom_eval ι hq, eval_single_probabilistic_independence_bounds]
  simp

theorem independent_implies_convolution_surjective_mod_p_pow {σ : Type} [Fintype σ] [DecidableEq σ] (a : σ → ℕ →₀ ZMod (p ^ (n + 1)))
    (h : LinearIndependent (ZMod p) fun i => reduce_mod_p_probabilistic_independence_bounds_3 (a i)) : proper_analytic_action_data fun ω α => four_point_cayley_matrix _ ι (a α) ω :=
  independent_implies_convolution_surjective_mod_q ι ((Fact.out : p.Prime).two_le.trans (Nat.le_self_pow n.succ_ne_zero p)) a
    (exists_extension_mod_p_pow _ (h.comp _ (Fintype.equivFin σ).symm.injective))

theorem independent_implies_convolution_surjective_mod_p {σ : Type} [Fintype σ] [DecidableEq σ] (a : σ → ℕ →₀ ZMod p)
    (h : LinearIndependent (ZMod p) a) : proper_analytic_action_data fun ω α => four_point_cayley_matrix p ι (a α) ω := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  refine independent_implies_convolution_surjective_mod_q ι (Fact.out : p.Prime).two_le a fun i => ?_
  obtain ⟨g, homogeneous_form_eval_diophantine_approximation_main_2, hh⟩ := matrix_row_operations_rref.eventually_identity_linear_equiv (a ∘ (Fintype.equivFin σ).symm)
    (h.comp _ (Fintype.equivFin σ).symm.injective) i
  exact ⟨⟨g, homogeneous_form_eval_diophantine_approximation_main_2⟩, hh⟩

theorem unit_matrix_row_operation_closure {σ : Type} [Fintype σ] [DecidableEq σ] (s : Finset σ)
    (P : Matrix σ σ (ZMod (p ^ (n + 1))) → Prop) (h1 : P 1)
    (hu : ∀ g (l : σ) (β : (ZMod (p ^ (n + 1)))ˣ), P g →
      P (g.updateRow l ((β : ZMod (p ^ (n + 1))) • g l)))
    (ha : ∀ g (l l' : σ), l ≠ l' → (l' ∈ s ∨ l ∉ s ∧ l' ∉ s) → P g →
      P (g.updateRow l (g l + g l')))
    (hp : ∀ g (l l' : σ), l ≠ l' → P g →
      P (g.updateRow l (g l + (p : ZMod (p ^ (n + 1))) • g l')))
    (g : Matrix σ σ (ZMod (p ^ (n + 1)))) (hg : IsUnit g)
    (hs : ∀ l ∈ s, ∀ l' ∉ s, distribution_concentration_property p 0 (g l l') = 0) : P g := by
  have norm_sq_eq_4 (x : ZMod (p ^ (n + 1))) : ¬IsUnit x ↔ distribution_concentration_property p 0 x = 0 := by rw [isUnit_iff_coeff_zero_ne, not_not]
  have : Nontrivial (ZMod (p ^ (n + 1))) :=
    ZMod.nontrivial_iff.2 (Nat.one_lt_pow n.succ_ne_zero (Fact.out : p.Prime).one_lt).ne'
  have : IsLocalRing (ZMod (p ^ (n + 1))) := IsLocalRing.of_nonunits_add fun a b ha hb => by
    simp only [mem_nonunits_iff, norm_sq_eq_4] at ha hb ⊢
    rw [digit_zero_additive_probabilistic_independence_bounds_3, ha, hb, add_zero]
  refine matrix_row_operations_rref.row_op_closed_property.induction (s := s) ⟨hu, fun g l l' c hc hg' => ?_⟩ h1 hg
    fun l hl l' hl' => (norm_sq_eq_4 _).2 (hs l hl l' hl')
  have iter : ∀ w : ZMod (p ^ (n + 1)), (∀ g, P g → P (g.updateRow l (g l + w • g l'))) →
      ∀ (k : ℕ) g, P g → P (g.updateRow l (g l + ((k : ZMod (p ^ (n + 1))) * w) • g l')) := by
    intro w hw k
    induction k with
    | zero => intro g hg; simpa using hg
    | succ k ih =>
      intro g hg
      convert hw _ (ih g hg) using 1
      ext i j
      by_cases hi : i = l
      · subst hi; simp [Matrix.updateRow_apply, Ne.symm hc.1]; ring
      · simp [Matrix.updateRow_apply, hi]
  by_cases group_action_jet_smoothness : l ∈ s ∧ l' ∉ s
  · obtain ⟨k', hk'⟩ := reduction_kernel_is_divisible_by_p ((norm_sq_eq_4 c).1 (hc.2 group_action_jet_smoothness.1 group_action_jet_smoothness.2))
    have := iter p (fun g hg => hp g l l' hc.1 hg) k'.val g hg'
    rwa [ZMod.natCast_zmod_val, mul_comm k' (p : ZMod (p ^ (n + 1))), ← hk'] at this
  · have := iter 1 (fun g hg => by simpa using ha g l l' hc.1 (by tauto) hg) c.val g hg'
    rwa [mul_one, ZMod.natCast_zmod_val] at this

end subalgebra_extension_existence

def one_point_linear_combo {p : ℕ} {R Ω : Type} [CommRing R] (E₁ E₂ : Ω → R) : OnePoint (ZMod p) → Ω → R
  | OnePoint.infty => E₂
  | (s : ZMod p) => fun ω => E₁ ω + (s.val : R) * E₂ ω

def one_point_swap_combo {p : ℕ} {R Ω : Type} (E₁ E₂ : Ω → R) : OnePoint (ZMod p) → Ω → R
  | OnePoint.infty => E₁
  | (_ : ZMod p) => E₂

private def one_point_shear_equiv {p : ℕ} {R : Type} [CommRing R] : OnePoint (ZMod p) → R × R ≃ R × R
  | OnePoint.infty => Equiv.prodComm R R
  | (s : ZMod p) => ⟨fun v => (v.1 + s.val * v.2, v.2), fun v => (v.1 - s.val * v.2, v.2),
      fun _ => by simp, fun _ => by simp⟩

theorem single_update_comb_eq {p q : ℕ} [NeZero q] {E₁ E₂ : saturation_set → ZMod q} (h : proper_analytic_action_data (pair_height_add E₁ E₂))
    (s : OnePoint (ZMod p)) :
    proper_analytic_action_data (pair_height_add (one_point_linear_combo E₁ E₂ s) (one_point_swap_combo E₁ E₂ s)) ∧
      measurable_wrt (pair_height_add (one_point_linear_combo E₁ E₂ s) (one_point_swap_combo E₁ E₂ s)) (pair_height_add E₁ E₂) ∧
      measurable_wrt (pair_height_add E₁ E₂) (pair_height_add (one_point_linear_combo E₁ E₂ s) (one_point_swap_combo E₁ E₂ s)) := by
  rw [show pair_height_add (one_point_linear_combo E₁ E₂ s) (one_point_swap_combo E₁ E₂ s) = fun ω => one_point_shear_equiv s (pair_height_add E₁ E₂ ω) by
    induction s using OnePoint.rec <;> rfl]
  exact ⟨independent_family_measure.equiv_preserves_valid_config h _, fun _ _ => congrArg _,
    fun _ _ hω => (one_point_shear_equiv s).injective hω⟩

end entropy_decomposition_determinant.probabilistic_independence_bounds
