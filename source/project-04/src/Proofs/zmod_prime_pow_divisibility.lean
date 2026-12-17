module
public import Proofs.submodule_index_structure

@[expose] public section
open scoped BigOperators
set_option linter.unusedSectionVars false
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.box_submodule_divisibility
open probabilistic_independence_bounds
variable {p m : ℕ} [Fact p.Prime]

theorem prime_pow_exceeds_modulus_is_zero {e : ℕ} (h : m + 1 ≤ e) : (p : ZMod (p ^ (m + 1))) ^ e = 0 := by
  rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
  exact pow_dvd_pow p h

theorem prime_pow_modulus_divides_iff_zero {c : ZMod (p ^ (m + 1))} : (p : ZMod (p ^ (m + 1))) ^ (m + 1) ∣ c ↔ c = 0 := by
  rw [prime_pow_exceeds_modulus_is_zero le_rfl, zero_dvd_iff]

theorem dvd_prime_pow_in_zmod_iff_nat_dvd {a : ℕ} (h : a ≤ m + 1) (v : ℕ) :
    (p : ZMod (p ^ (m + 1))) ^ a ∣ (v : ZMod (p ^ (m + 1))) ↔ p ^ a ∣ v := by
  have := cast_zmod_eq_iff_dvd h (v : ZMod (p ^ (m + 1))) 0
  rw [sub_zero, cast_zmod_eq_cast_hom h, cast_zmod_eq_cast_hom h, map_natCast, map_zero, ZMod.natCast_eq_zero_iff] at this
  exact this.symm

theorem dvd_prime_pow_mul_cancel {a : ℕ} (h : a ≤ m + 1) (b : ℕ) (c : ZMod (p ^ (m + 1))) :
    (p : ZMod (p ^ (m + 1))) ^ a ∣ (p : ZMod (p ^ (m + 1))) ^ b * c ↔ (p : ZMod (p ^ (m + 1))) ^ (a - b) ∣ c := by
  obtain ⟨v, rfl⟩ := ZMod.natCast_zmod_surjective c
  rw [← Nat.cast_pow p b, ← Nat.cast_mul, dvd_prime_pow_in_zmod_iff_nat_dvd h, dvd_prime_pow_in_zmod_iff_nat_dvd ((Nat.sub_le a b).trans h)]
  rcases le_total a b with le | le
  · rw [Nat.sub_eq_zero_of_le le, pow_zero]
    exact iff_of_true ((pow_dvd_pow p le).mul_right v) (one_dvd v)
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le le
    rw [Nat.add_sub_cancel_left, pow_add, Nat.mul_dvd_mul_iff_left (pow_pos (Fact.out : p.Prime).pos b)]

theorem prime_pow_below_modulus_nonzero {e : ℕ} (h : e ≤ m) : (p : ZMod (p ^ (m + 1))) ^ e ≠ 0 := by
  rw [← Nat.cast_pow, Ne, ZMod.natCast_eq_zero_iff, Nat.pow_dvd_pow_iff_le_right (Fact.out : p.Prime).one_lt]
  omega

theorem one_ne_zero' : (1 : ZMod (p ^ (m + 1))) ≠ 0 := by
  simpa using prime_pow_below_modulus_nonzero (p := p) (Nat.zero_le m)

theorem padicValNat_zero_iff_dvd {c : ZMod (p ^ (m + 1))} : zmod_digit_extraction p 0 c = 0 ↔ (p : ZMod (p ^ (m + 1))) ∣ c := by
  have := dvd_prime_pow_in_zmod_iff_nat_dvd (p := p) (a := 1) (Nat.le_add_left 1 m) c.val
  rw [pow_one, pow_one, ZMod.natCast_zmod_val] at this
  rw [zmod_digit_extraction, pow_zero, Nat.div_one, ZMod.natCast_eq_zero_iff, this]

theorem addOrderOf_prime_pow {i : ℕ} (hi : i ≤ m + 1) : addOrderOf ((p : ZMod (p ^ (m + 1))) ^ (m + 1 - i)) = p ^ i := by
  have pos : 0 < p := (Fact.out : p.Prime).pos
  rw [← Nat.cast_pow, ZMod.addOrderOf_coe _ (pow_pos pos _).ne',
    Nat.gcd_eq_right (pow_dvd_pow p (Nat.sub_le _ _)), Nat.pow_div (Nat.sub_le _ _) pos, Nat.sub_sub_self hi]

def box (g : transfer_structure_congruence p m) (e : ℕ → ℕ) : cost_structure p m where
  carrier := {a | ∀ l, (p : ZMod (p ^ (m + 1))) ^ e l ∣ g.1.symm a l}
  add_mem' ha hb l := by
    rw [map_add, Finsupp.add_apply]
    exact dvd_add (ha l) (hb l)
  zero_mem' l := by simp
  smul_mem' c a ha l := by
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
    exact (ha l).mul_left c

variable {g : transfer_structure_congruence p m} {e e' : ℕ → ℕ} {N : cost_structure p m}

theorem box_mem_iff {a : localization_at_prime_derivation_existence_localization p m} : a ∈ box g e ↔ ∀ l, (p : ZMod (p ^ (m + 1))) ^ e l ∣ g.1.symm a l := Iff.rfl

theorem smul_basis_in_box {c : ZMod (p ^ (m + 1))} {l : ℕ} (h : (p : ZMod (p ^ (m + 1))) ^ e l ∣ c) :
    c • probabilistic_independence_bounds.derivation_wronskian_property_transfer g l ∈ box g e := fun k => by
  rw [map_smul, LinearEquiv.symm_apply_apply, Finsupp.smul_single, smul_eq_mul, mul_one]
  rcases eq_or_ne k l with rfl | ne
  · rwa [Finsupp.single_eq_same]
  · rw [Finsupp.single_eq_of_ne ne]
    exact dvd_zero _

theorem expand_in_basis_box_submodule_divisibility (g : transfer_structure_congruence p m) (a : localization_at_prime_derivation_existence_localization p m) : a = ∑ l ∈ (g.1.symm a).support, g.1.symm a l • probabilistic_independence_bounds.derivation_wronskian_property_transfer g l := by
  conv_lhs => rw [← g.1.apply_symm_apply a, ← (g.1.symm a).sum_single, Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]

theorem box_monotone_extension (h : ∀ l, e l ≤ m → (p : ZMod (p ^ (m + 1))) ^ e l • probabilistic_independence_bounds.derivation_wronskian_property_transfer g l ∈ N) : box g e ≤ N := fun a ha => by
  rw [expand_in_basis_box_submodule_divisibility g a]
  refine N.sum_mem fun l _ => ?_
  obtain ⟨c, hc⟩ := ha l
  rw [hc, mul_comm, mul_smul]
  rcases le_or_gt (e l) m with le | lt
  · exact N.smul_mem c (h l le)
  · rw [prime_pow_exceeds_modulus_is_zero lt, zero_smul, smul_zero]
    exact N.zero_mem

theorem box_antitone_in_exponent (h : ∀ l, e' l ≤ e l) : box g e ≤ box g e' := fun _ ha l => (pow_dvd_pow _ (h l)).trans (ha l)

theorem box_sup_eq_box_min_box_submodule_divisibility_2 : box g e ⊔ box g e' = box g fun l => min (e l) (e' l) := by
  refine le_antisymm (sup_le (box_antitone_in_exponent fun _ => min_le_left _ _) (box_antitone_in_exponent fun _ => min_le_right _ _))
    (box_monotone_extension fun l _ => ?_)
  rcases le_total (e l) (e' l) with le | le
  · exact Submodule.mem_sup_left (smul_basis_in_box (by rw [min_eq_left le]))
  · exact Submodule.mem_sup_right (smul_basis_in_box (by rw [min_eq_right le]))

theorem box_inf_eq_box_max_box_submodule_divisibility_2 : box g e ⊓ box g e' = box g fun l => max (e l) (e' l) := by
  refine le_antisymm (fun a ha l => ?_)
    (le_inf (box_antitone_in_exponent fun _ => le_max_left _ _) (box_antitone_in_exponent fun _ => le_max_right _ _))
  rcases le_total (e l) (e' l) with le | le
  · simpa only [max_eq_right le] using ha.2 l
  · simpa only [max_eq_left le] using ha.1 l

theorem infop_zero_right (g : transfer_structure_congruence p m) : box g (fun _ => 0) = ⊤ := top_unique fun _ _ _ => by simp

theorem box_succ_eq_bot (g : transfer_structure_congruence p m) : box g (fun _ => m + 1) = ⊥ := bot_unique (box_monotone_extension fun _ h => by omega)

open Classical in
theorem span_image_eq_box_indicator (g : transfer_structure_congruence p m) (S : Set ℕ) :
    (.span _ (probabilistic_independence_bounds.derivation_wronskian_property_transfer g '' S) : cost_structure p m) = box g fun l => if l ∈ S then 0 else m + 1 := by
  refine le_antisymm (Submodule.span_le.2 ?_) (box_monotone_extension fun l hl => ?_)
  · rintro _ ⟨l, hl, rfl⟩
    have : (1 : ZMod (p ^ (m + 1))) • probabilistic_independence_bounds.derivation_wronskian_property_transfer g l ∈ box g fun l => if l ∈ S then 0 else m + 1 :=
      smul_basis_in_box (by rw [ite_eq_left hl, pow_zero])
    rwa [one_smul] at this
  · have mem : l ∈ S := by
      by_contra not
      rw [ite_eq_right not] at hl
      omega
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, mem, rfl⟩)

theorem span_image_compl_isCompl (g : transfer_structure_congruence p m) (S : Set ℕ) :
    IsCompl (.span _ (probabilistic_independence_bounds.derivation_wronskian_property_transfer g '' S) : cost_structure p m) (.span _ (probabilistic_independence_bounds.derivation_wronskian_property_transfer g '' Sᶜ)) := by
  rw [span_image_eq_box_indicator, span_image_eq_box_indicator, isCompl_iff, disjoint_iff, codisjoint_iff, box_inf_eq_box_max_box_submodule_divisibility_2, box_sup_eq_box_min_box_submodule_divisibility_2, ← box_succ_eq_bot g,
    ← infop_zero_right g]
  constructor <;> refine congrArg _ (funext fun l => ?_) <;> by_cases hl : l ∈ S <;> simp [hl]

theorem witt_pol_eq_box_threshold (g : transfer_structure_congruence p m) (d : ℕ) : tail_span g d = box g fun l => if l < d then m + 1 else 0 := by
  rw [tail_span, span_image_eq_box_indicator]
  refine congrArg _ (funext fun l => ?_)
  by_cases hl : l < d <;> simp [hl]

theorem witt_vector_eq_box_finite (g : transfer_structure_congruence p m) {d : ℕ} (j : Fin d → ℕ) :
    const_map_witt_vector_valuation_filtration_2 g j = box g fun l => if h : l < d then m + 1 - j ⟨l, h⟩ else m + 1 := by
  refine le_antisymm (iSup_le fun l => (Submodule.span_singleton_le_iff_mem _ _).2 ?_) (box_monotone_extension fun l hl => ?_)
  · exact smul_basis_in_box (by rw [dite_eq_left l.2])
  · have lt : l < d := by
      by_contra not
      rw [dite_eq_right not] at hl
      omega
    rw [dite_eq_left lt]
    exact Submodule.mem_iSup_of_mem (⟨l, lt⟩ : Fin d) (Submodule.mem_span_singleton_self _)

theorem constant_map_eq_span_Iio (g : transfer_structure_congruence p m) (d : ℕ) :
    (const_map_witt_vector_valuation_filtration_2 g fun _ : Fin d => m + 1) = .span _ (probabilistic_independence_bounds.derivation_wronskian_property_transfer g '' Set.Iio d) := by
  rw [witt_vector_eq_box_finite, span_image_eq_box_indicator]
  refine congrArg _ (funext fun l => ?_)
  by_cases hl : l < d <;> simp [hl]

theorem weighted_commutes_with_renaming (s : ZMod (p ^ (m + 1))) :
    ∃ t : transfer_structure_congruence p m, probabilistic_independence_bounds.derivation_wronskian_property_transfer t 0 = single_finsupp_probabilistic_independence_bounds 0 + s • single_finsupp_probabilistic_independence_bounds 1 ∧ ∀ l, l ≠ 0 → probabilistic_independence_bounds.derivation_wronskian_property_transfer t l = single_finsupp_probabilistic_independence_bounds l := by
  let u : ZMod (p ^ (m + 1)) → localization_at_prime_derivation_existence_localization p m →ₗ[ZMod (p ^ (m + 1))] localization_at_prime_derivation_existence_localization p m := fun c =>
    LinearMap.id + (Finsupp.lapply 0).smulRight (c • single_finsupp_probabilistic_independence_bounds 1)
  have u_eq_add_smul : ∀ c a, u c a = a + a 0 • c • single_finsupp_probabilistic_independence_bounds 1 := fun _ _ => rfl
  have inv : ∀ c, (u c).comp (u (-c)) = LinearMap.id := fun c => LinearMap.ext fun a => by
    rw [LinearMap.comp_apply, u_eq_add_smul, u_eq_add_smul]
    simp
  have inv' : (u (-s)).comp (u s) = LinearMap.id := by simpa using inv (-s)
  have off : ∀ l, l ≠ 0 → u s (single_finsupp_probabilistic_independence_bounds l) = single_finsupp_probabilistic_independence_bounds l := fun l hl => by
    rw [u_eq_add_smul, Finsupp.single_eq_of_ne hl.symm, zero_smul, add_zero]
  refine ⟨⟨LinearEquiv.ofLinearMap (u s) (u (-s)) (inv s) inv', ?_⟩, ?_, off⟩
  · exact (Filter.eventually_ne_atTop 0).mono off
  · change u s (single_finsupp_probabilistic_independence_bounds 0) = _
    rw [u_eq_add_smul, Finsupp.single_eq_same, one_smul]

end entropy_decomposition_determinant.module_map_teichmuller.box_submodule_divisibility
