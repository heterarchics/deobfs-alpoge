module
public import Proofs.submodule_index_structure

@[expose] public section
open scoped BigOperators
set_option linter.unusedSectionVars false
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.box_submodule_divisibility
open probabilistic_independence_bounds
variable {p m : ℕ} [Fact p.Prime]

private theorem hasDerivAt_product_scaled : p.Prime := Fact.out

theorem prime_pow_exceeds_modulus_is_zero {e : ℕ} (h : m + 1 ≤ e) : (p : ZMod (p ^ (m + 1))) ^ e = 0 := by
  rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
  exact pow_dvd_pow p h

theorem p_pow_divides_iff_zero {c : ZMod (p ^ (m + 1))} :
    (p : ZMod (p ^ (m + 1))) ^ (m + 1) ∣ c ↔ c = 0 := by
  refine ⟨fun ⟨k, hk⟩ => ?_, fun hc => hc ▸ dvd_zero _⟩
  rw [hk, prime_pow_exceeds_modulus_is_zero le_rfl, zero_mul]

theorem p_pow_divides_nat_iff {a : ℕ} (h : a ≤ m + 1) (v : ℕ) :
    (p : ZMod (p ^ (m + 1))) ^ a ∣ (v : ZMod (p ^ (m + 1))) ↔ p ^ a ∣ v := by
  refine ⟨fun ⟨k, hk⟩ => ?_,
    fun boolean_component_weight => by simpa using Nat.cast_dvd_cast (α := ZMod (p ^ (m + 1))) boolean_component_weight⟩
  have e : ((v : ℕ) : ZMod (p ^ (m + 1))) = ((p ^ a * k.val : ℕ) : ZMod (p ^ (m + 1))) := by
    rw [hk, Nat.cast_mul, Nat.cast_pow, ZMod.natCast_zmod_val]
  rw [ZMod.natCast_eq_natCast_iff] at e
  exact Nat.modEq_zero_iff_dvd.1
    ((e.of_dvd (pow_dvd_pow p h)).trans (Nat.modEq_zero_iff_dvd.2 (dvd_mul_right _ _)))

theorem pow_dvd_mul_iff_pow_sub_dvd {a : ℕ} (h : a ≤ m + 1) (b : ℕ) (c : ZMod (p ^ (m + 1))) :
    (p : ZMod (p ^ (m + 1))) ^ a ∣ (p : ZMod (p ^ (m + 1))) ^ b * c ↔
      (p : ZMod (p ^ (m + 1))) ^ (a - b) ∣ c := by
  rcases le_or_gt a b with hab | hab
  · rw [Nat.sub_eq_zero_of_le hab, pow_zero]
    exact ⟨fun _ => one_dvd _, fun _ => (pow_dvd_pow _ hab).mul_right c⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hab
  rw [← ZMod.natCast_zmod_val c, ← Nat.cast_pow p b, ← Nat.cast_mul, p_pow_divides_nat_iff h,
    p_pow_divides_nat_iff (by omega), show b + k + 1 - b = k + 1 by omega,
    add_assoc, pow_add, Nat.mul_dvd_mul_iff_left (pow_pos hasDerivAt_product_scaled.pos b)]

theorem pow_ne_zero_in_zmod {e : ℕ} (h : e ≤ m) : (p : ZMod (p ^ (m + 1))) ^ e ≠ 0 := by
  rw [← Nat.cast_pow, Ne, ZMod.natCast_eq_zero_iff, Nat.pow_dvd_pow_iff_le_right hasDerivAt_product_scaled.one_lt]
  omega

theorem one_ne_zero' : (1 : ZMod (p ^ (m + 1))) ≠ 0 := by
  simpa using pow_ne_zero_in_zmod (p := p) (Nat.zero_le m)

theorem valuation_zero_iff_dvd {c : ZMod (p ^ (m + 1))} :
    distribution_concentration_property p 0 c = 0 ↔ (p : ZMod (p ^ (m + 1))) ∣ c := by
  rw [distribution_concentration_property, pow_zero, Nat.div_one, ZMod.natCast_eq_zero_iff]
  conv_rhs => rw [← ZMod.natCast_zmod_val c]
  simpa using (p_pow_divides_nat_iff (p := p) (m := m) (a := 1) (by omega) c.val).symm

theorem addOrderOf_pow_zmod {i : ℕ} (hi : i ≤ m + 1) :
    addOrderOf ((p : ZMod (p ^ (m + 1))) ^ (m + 1 - i)) = p ^ i := by
  rw [← Nat.cast_pow, ZMod.addOrderOf_coe _ (pow_ne_zero _ hasDerivAt_product_scaled.ne_zero),
    Nat.gcd_eq_right (pow_dvd_pow p (Nat.sub_le _ _)), Nat.pow_div (Nat.sub_le _ _) hasDerivAt_product_scaled.pos,
    Nat.sub_sub_self hi]

def box (g : transfer_structure_congruence p m) (e : ℕ → ℕ) : theta_function_properties_trace_identities_and_valuation_bounds p m where
  carrier := {a | ∀ l, (p : ZMod (p ^ (m + 1))) ^ e l ∣ g.1.symm a l}
  add_mem' ha hb l := by
    rw [map_add, Finsupp.add_apply]
    exact dvd_add (ha l) (hb l)
  zero_mem' l := by simp
  smul_mem' c a ha l := by
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
    exact (ha l).mul_left c

variable {g : transfer_structure_congruence p m} {e e' : ℕ → ℕ} {N : theta_function_properties_trace_identities_and_valuation_bounds p m}

theorem mem_box_iff_abs_le_exp {a : localization_at_prime_derivation_existence_localization p m} :
    a ∈ box g e ↔ ∀ l, (p : ZMod (p ^ (m + 1))) ^ e l ∣ g.1.symm a l :=
  Iff.rfl

theorem smul_basis_mem_box {c : ZMod (p ^ (m + 1))} {l : ℕ} (h : (p : ZMod (p ^ (m + 1))) ^ e l ∣ c) :
    c • probabilistic_independence_bounds.apply_group_element_at_index g l ∈ box g e := fun k => by
  rw [map_smul, LinearEquiv.symm_apply_apply, Finsupp.smul_apply, smul_eq_mul]
  by_cases hk : k = l
  · subst hk
    simpa using h
  · simp [Ne.symm hk]

theorem basis_decomposition_box_submodule_divisibility (g : transfer_structure_congruence p m) (a : localization_at_prime_derivation_existence_localization p m) :
    a = ∑ l ∈ (g.1.symm a).support, g.1.symm a l • probabilistic_independence_bounds.apply_group_element_at_index g l := by
  conv_lhs => rw [← g.1.apply_symm_apply a, ← (g.1.symm a).sum_single]
  rw [Finsupp.sum, map_sum]
  exact Finset.sum_congr rfl fun l _ => by rw [← Finsupp.smul_single_one, map_smul]

theorem box_monotonicity (h : ∀ l, e l ≤ m → (p : ZMod (p ^ (m + 1))) ^ e l • probabilistic_independence_bounds.apply_group_element_at_index g l ∈ N) :
    box g e ≤ N := fun a ha => by
  rw [basis_decomposition_box_submodule_divisibility g a]
  refine N.sum_mem fun l _ => ?_
  obtain ⟨k, hk⟩ := mem_box_iff_abs_le_exp.1 ha l
  rw [hk]
  by_cases hl : e l ≤ m
  · rw [mul_comm, mul_smul]
    exact N.smul_mem k (h l hl)
  · rw [prime_pow_exceeds_modulus_is_zero (by omega), zero_mul, zero_smul]
    exact N.zero_mem

theorem box_antitone (h : ∀ l, e' l ≤ e l) : box g e ≤ box g e' := fun _ ha =>
  mem_box_iff_abs_le_exp.2 fun l => (pow_dvd_pow _ (h l)).trans (mem_box_iff_abs_le_exp.1 ha l)

theorem box_sup_eq_box_min_box_submodule_divisibility_3 : box g e ⊔ box g e' = box g fun l => min (e l) (e' l) := by
  refine le_antisymm
    (sup_le (box_antitone fun l => min_le_left _ _) (box_antitone fun l => min_le_right _ _))
    (box_monotonicity fun l _ => ?_)
  rcases le_total (e l) (e' l) with hl | hl
  · rw [min_eq_left hl]
    exact Submodule.mem_sup_left (smul_basis_mem_box dvd_rfl)
  · rw [min_eq_right hl]
    exact Submodule.mem_sup_right (smul_basis_mem_box dvd_rfl)

theorem box_inf_eq_box_max_box_submodule_divisibility_3 : box g e ⊓ box g e' = box g fun l => max (e l) (e' l) := by
  refine le_antisymm (fun a ha l => ?_)
    (le_inf (box_antitone fun l => le_max_left _ _) (box_antitone fun l => le_max_right _ _))
  dsimp only
  rcases le_total (e l) (e' l) with hl | hl
  · rw [max_eq_right hl]
    exact mem_box_iff_abs_le_exp.1 (Submodule.mem_inf.1 ha).2 l
  · rw [max_eq_left hl]
    exact mem_box_iff_abs_le_exp.1 (Submodule.mem_inf.1 ha).1 l

theorem op_zero_right (g : transfer_structure_congruence p m) : box g (fun _ => 0) = ⊤ :=
  eq_top_iff.2 fun _ _ => mem_box_iff_abs_le_exp.2 fun _ => by simp

theorem box_max_eq_bot (g : transfer_structure_congruence p m) : box g (fun _ => m + 1) = ⊥ := by
  refine eq_bot_iff.2 fun a ha => (Submodule.mem_bot _).2 ?_
  have h0 : g.1.symm a = 0 := Finsupp.ext fun l => p_pow_divides_iff_zero.1 (mem_box_iff_abs_le_exp.1 ha l)
  simpa using congrArg g.1 h0

open Classical in
theorem span_basis_eq_box_indicator (g : transfer_structure_congruence p m) (S : Set ℕ) :
    (.span _ (probabilistic_independence_bounds.apply_group_element_at_index g '' S) : theta_function_properties_trace_identities_and_valuation_bounds p m) = box g fun l => if l ∈ S then 0 else m + 1 := by
  refine le_antisymm (Submodule.span_le.2 (Set.image_subset_iff.2 fun l hl => ?_))
    (box_monotonicity fun l hl => ?_)
  · have := smul_basis_mem_box (g := g) (e := fun l => if l ∈ S then 0 else m + 1) (c := 1) (l := l)
      (by simp [hl])
    rwa [one_smul] at this
  · by_cases hS : l ∈ S
    · simp only [hS, ite_true, pow_zero, one_smul]
      exact Submodule.subset_span (Set.mem_image_of_mem _ hS)
    · simp [hS] at hl

theorem span_basis_compl_isCompl (g : transfer_structure_congruence p m) (S : Set ℕ) :
    IsCompl (.span _ (probabilistic_independence_bounds.apply_group_element_at_index g '' S) : theta_function_properties_trace_identities_and_valuation_bounds p m) (.span _ (probabilistic_independence_bounds.apply_group_element_at_index g '' Sᶜ)) := by
  rw [span_basis_eq_box_indicator, span_basis_eq_box_indicator, isCompl_iff, disjoint_iff, codisjoint_iff, box_inf_eq_box_max_box_submodule_divisibility_3, box_sup_eq_box_min_box_submodule_divisibility_3,
    ← box_max_eq_bot g, ← op_zero_right g]
  constructor <;> congr 1 <;> funext l <;> by_cases h : l ∈ S <;> simp [h]

theorem trunc_eq_box (g : transfer_structure_congruence p m) (d : ℕ) : tail_span g d = box g fun l => if l < d then m + 1 else 0 := by
  rw [tail_span, span_basis_eq_box_indicator]
  congr 1
  funext l
  simp only [Set.mem_Ici]
  split_ifs <;> omega

theorem eq_box_with_truncated_j (g : transfer_structure_congruence p m) {d : ℕ} (j : Fin d → ℕ) :
    sup_of_scaled_elements g j = box g fun l => if h : l < d then m + 1 - j ⟨l, h⟩ else m + 1 := by
  rw [sup_of_scaled_elements]
  refine le_antisymm (iSup_le fun l => (Submodule.span_singleton_le_iff_mem _ _).2
    (smul_basis_mem_box (by simp [l.2]))) (box_monotonicity fun l hl => ?_)
  by_cases h : l < d
  · simp only [h, dite_true]
    exact Submodule.mem_iSup_of_mem ⟨l, h⟩ (Submodule.mem_span_singleton_self _)
  · simp [h] at hl

theorem constant_eq_span_image (g : transfer_structure_congruence p m) (d : ℕ) :
    (sup_of_scaled_elements g fun _ : Fin d => m + 1) = .span _ (probabilistic_independence_bounds.apply_group_element_at_index g '' Set.Iio d) := by
  rw [eq_box_with_truncated_j, span_basis_eq_box_indicator]
  congr 1
  funext l
  by_cases h : l < d <;> simp [h]

theorem exists_gamma_property (s : ZMod (p ^ (m + 1))) :
    ∃ t : transfer_structure_congruence p m, probabilistic_independence_bounds.apply_group_element_at_index t 0 = single_finsupp_probabilistic_independence_bounds 0 + s • single_finsupp_probabilistic_independence_bounds 1 ∧ ∀ l, l ≠ 0 → probabilistic_independence_bounds.apply_group_element_at_index t l = single_finsupp_probabilistic_independence_bounds l := by
  let u : localization_at_prime_derivation_existence_localization p m →ₗ[ZMod (p ^ (m + 1))] localization_at_prime_derivation_existence_localization p m := (Finsupp.lapply 0).smulRight (s • single_finsupp_probabilistic_independence_bounds 1)
  let f := LinearMap.id + u
  let f' := LinearMap.id - u
  have h1 : f ∘ₗ f' = LinearMap.id := LinearMap.ext fun x => by simp [f, f', u]
  have h2 : f' ∘ₗ f = LinearMap.id := LinearMap.ext fun x => by simp [f, f', u]
  let E : localization_at_prime_derivation_existence_localization p m ≃ₗ[ZMod (p ^ (m + 1))] localization_at_prime_derivation_existence_localization p m :=
    { f with invFun := f', left_inv := LinearMap.congr_fun h2, right_inv := LinearMap.congr_fun h1 }
  have hE : ∀ l, E (single_finsupp_probabilistic_independence_bounds l) = single_finsupp_probabilistic_independence_bounds l + if l = 0 then s • single_finsupp_probabilistic_independence_bounds 1 else 0 := fun l => by
    by_cases h : l = 0 <;> simp [E, f, u, h]
  refine ⟨⟨E, Filter.eventually_atTop.2 ⟨1, fun n hn => ?_⟩⟩, by simpa using hE 0,
    fun l hl => by simpa [hl] using hE l⟩
  simpa [show n ≠ 0 by omega] using hE n

end entropy_decomposition_determinant.module_map_teichmuller.box_submodule_divisibility
