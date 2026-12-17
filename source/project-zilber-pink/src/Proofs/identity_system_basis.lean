module
public import Proofs.submodule_index_structure
public import Proofs.finsupp_degree_decomposition

@[expose] public section
open Filter
open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.covering_interval_codimension_generators
open probabilistic_independence_bounds
variable {p m d : ℕ}

theorem refl_trans_gen_covers_interval {L : Type} [PartialOrder L] {a b : L} (fin : (Set.Icc a b).Finite)
    (le : a ≤ b) : Relation.ReflTransGen (· ⋖ ·) a b := by
  classical
  have := fin.fintype
  let := Fintype.toLocallyFiniteOrder (α := Set.Icc a b)
  refine ((le_iff_reflTransGen_covBy (x := (⟨a, le_rfl, le⟩ : Set.Icc a b))
    (y := ⟨b, le, le_rfl⟩)).1 le).lift Subtype.val fun x y h => ⟨h.1, fun c hx hy => ?_⟩
  exact h.2 (c := ⟨c, x.2.1.trans hx.le, hy.le.trans y.2.2⟩) hx hy
def gen (g : transfer_structure_congruence p m) (j : Fin d → ℕ) (l : Fin d) : localization_at_prime_derivation_existence_localization p m :=
  (p : ZMod (p ^ (m + 1))) ^ (m + 1 - j l) • apply_group_element_at_index g l
theorem generator_in_K (g : transfer_structure_congruence p m) (j : Fin d → ℕ) (l : Fin d) : gen g j l ∈ sup_of_scaled_elements g j :=
  le_iSup (fun l : Fin d => height_inv_real_le_two (apply_group_element_at_index g l) (j l)) l (Submodule.mem_span_singleton_self _)
theorem le_iff_gen_mem {g : transfer_structure_congruence p m} {j : Fin d → ℕ} {N : theta_function_properties_trace_identities_and_valuation_bounds p m} : sup_of_scaled_elements g j ≤ N ↔ ∀ l, gen g j l ∈ N := by
  simp only [sup_of_scaled_elements, height_inv_real_le_two, iSup_le_iff, Submodule.span_singleton_le_iff_mem]; rfl
theorem p_pow_m1_eq_zero : (p : ZMod (p ^ (m + 1))) ^ (m + 1) = 0 := by
  rw [← Nat.cast_pow, ZMod.natCast_self]
theorem exists_adjusted_element (l₀ : Fin d) (c : Fin d → ZMod (p ^ (m + 1))) (h₀ : c l₀ = 0) :
    ∃ h : transfer_structure_congruence p m, eventually_identity_linear_equiv_subgroup.monotone_predicate_le h d ∧ ∀ l : Fin d, apply_group_element_at_index h l = single_finsupp_probabilistic_independence_bounds l - c l • single_finsupp_probabilistic_independence_bounds l₀ := by
  classical
  let ψ : Module.Dual _ (localization_at_prime_derivation_existence_localization p m) := -∑ k : Fin d, c k • Finsupp.lapply (k : ℕ)
  have tail_span : ∀ l : ℕ, d ≤ l → ψ (single_finsupp_probabilistic_independence_bounds l) = 0 := fun l hl => by
    simp only [ψ, LinearMap.neg_apply, neg_eq_zero, LinearMap.sum_apply]
    exact Finset.sum_eq_zero fun (k : Fin d) _ => by simp [(k.2.trans_le hl).ne']
  have Z_satisfies_relation : ∀ l : Fin d, ψ (single_finsupp_probabilistic_independence_bounds l) = -c l := fun l => by
    simp [ψ, Finsupp.single_apply, Fin.val_inj]
  refine ⟨conditional_lift_independence.dilatransvection_to_triangular ψ (single_finsupp_probabilistic_independence_bounds l₀) (by rw [Z_satisfies_relation, h₀, neg_zero, add_zero]; exact isUnit_one)
    (eventually_atTop.2 ⟨d, tail_span⟩), conditional_lift_independence.shear_preserves_degree _ _ tail_span
    (conditional_lift_independence.single_mem_finitely_supported_submodule (Finset.mem_range.2 l₀.2)), fun l => ?_⟩
  rw [apply_group_element_at_index, conditional_lift_independence.shear_map_formula, Z_satisfies_relation, neg_smul, ← sub_eq_add_neg]
theorem gen_adjustment (g : transfer_structure_congruence p m) {j : Fin d → ℕ} (hj : ∀ l, j l ≤ m + 1) (l₀ : Fin d)
    (χ : Fin d → ZMod (p ^ (m + 1))) (h₀ : χ l₀ = 0) (hχ : ∀ l, χ l = 0 ∨ j l₀ ≤ j l) :
    ∃ h : transfer_structure_congruence p m, eventually_identity_linear_equiv_subgroup.monotone_predicate_le h d ∧ ∀ l, gen (g * h) j l = gen g j l - χ l • gen g j l₀ := by
  classical
  obtain ⟨h, opaque_X_property_from_group_data, hh⟩ := exists_adjusted_element l₀
    (fun l => if j l₀ ≤ j l then χ l * (p : ZMod (p ^ (m + 1))) ^ (j l - j l₀) else 0)
    (by simp [h₀])
  refine ⟨h, opaque_X_property_from_group_data, fun l => ?_⟩
  change _ • g.1 (apply_group_element_at_index h l) = _
  rw [hh, map_sub, map_smul, smul_sub, smul_smul, gen, gen, smul_smul]
  split_ifs with hl
  · rw [mul_left_comm, ← pow_add, tsub_add_tsub_cancel (hj l) hl]
  · simp [(hχ l).resolve_right hl]

variable [Fact p.Prime]

theorem unit_or_divisible_by_p (c : ZMod (p ^ (m + 1))) : IsUnit c ∨ (p : ZMod (p ^ (m + 1))) ∣ c := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ (m + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [← ZMod.natCast_zmod_val c]
  by_cases h : p ∣ c.val
  · exact Or.inr (Nat.cast_dvd_cast h)
  · exact Or.inl ((ZMod.isUnit_iff_coprime _ _).2
      (Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd hp).2 h).symm))

section Cover
variable {N₁ N : theta_function_properties_trace_identities_and_valuation_bounds p m} {v : localization_at_prime_derivation_existence_localization p m}
omit [Fact p.Prime]

theorem codim_one_decomposition (block_to_move_alt : N₁ ⋖ N) (boolean_component_weight : v ∈ N) (hv₁ : v ∉ N₁) {x : localization_at_prime_derivation_existence_localization p m} (hx : x ∈ N) :
    ∃ c : ZMod (p ^ (m + 1)), x - c • v ∈ N₁ := by
  have top : N₁ ⊔ Submodule.span _ {v} = N :=
    (block_to_move_alt.wcovBy.eq_or_eq le_sup_left
      (sup_le block_to_move_alt.le ((Submodule.span_singleton_le_iff_mem _ _).2 boolean_component_weight))).resolve_left
      fun e => hv₁ (e.le (Submodule.mem_sup_right (Submodule.mem_span_singleton_self v)))
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 (top.ge hx)
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
  exact ⟨c, by rwa [add_sub_cancel_right]⟩
theorem p_smul_in_codim_one (block_to_move_alt : N₁ ⋖ N) (boolean_component_weight : v ∈ N) : (p : ZMod (p ^ (m + 1))) • v ∈ N₁ := by
  by_contra h
  obtain ⟨c, hc⟩ := codim_one_decomposition block_to_move_alt (N.smul_mem _ boolean_component_weight) h boolean_component_weight
  have hu : IsUnit (1 - c * p) :=
    IsNilpotent.isUnit_one_sub ⟨m + 1, by rw [mul_pow, p_pow_m1_eq_zero, mul_zero]⟩
  rw [smul_smul, ← one_smul (ZMod (p ^ (m + 1))) v, smul_smul, mul_one, ← sub_smul] at hc
  exact h (N₁.smul_mem _ ((N₁.smul_mem_iff' hu.unit).1 hc))

end Cover
theorem codim_one_generator_structure {g : transfer_structure_congruence p m} {j : Fin d → ℕ} (hj : ∀ l, j l ≤ m + 1) {N₁ : theta_function_properties_trace_identities_and_valuation_bounds p m}
    (block_to_move_alt : N₁ ⋖ sup_of_scaled_elements g j) {l₀ : Fin d} (h₀ : gen g j l₀ ∉ N₁) (h : ∀ l, l ≠ l₀ → gen g j l ∈ N₁) :
    0 < j l₀ ∧ N₁ = sup_of_scaled_elements g (Function.update j l₀ (j l₀ - 1)) := by
  classical
  have pos : 0 < j l₀ := Nat.pos_of_ne_zero fun e => h₀ (by
    rw [gen, e, Nat.sub_zero, p_pow_m1_eq_zero, zero_smul]; exact N₁.zero_mem)
  have hg : ∀ l, gen g (Function.update j l₀ (j l₀ - 1)) l =
      if l = l₀ then (p : ZMod (p ^ (m + 1))) • gen g j l₀ else gen g j l := fun l => by
    split_ifs with hl
    · subst hl
      rw [gen, gen, Function.update_self, smul_smul, ← pow_succ',
        show m + 1 - (j l - 1) = m + 1 - j l + 1 by have := hj l; omega]
    · rw [gen, gen, Function.update_of_ne hl]
  have low : sup_of_scaled_elements g (Function.update j l₀ (j l₀ - 1)) ≤ N₁ := le_iff_gen_mem.2 fun l => by
    rw [hg]
    split_ifs with hl
    exacts [p_smul_in_codim_one block_to_move_alt (generator_in_K g j l₀), h l hl]
  refine ⟨pos, le_antisymm (fun x hx => ?_) low⟩
  have up : sup_of_scaled_elements g j ≤ sup_of_scaled_elements g (Function.update j l₀ (j l₀ - 1)) ⊔ Submodule.span _ {gen g j l₀} :=
    le_iff_gen_mem.2 fun l => by
      by_cases hl : l = l₀
      · exact hl ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
      · exact Submodule.mem_sup_left
          (by simpa [hg, hl] using generator_in_K g (Function.update j l₀ (j l₀ - 1)) l)
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 (up (block_to_move_alt.le hx))
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
  refine add_mem hy ?_
  rcases unit_or_divisible_by_p c with hc | ⟨k, rfl⟩
  · exact (h₀ ((N₁.smul_mem_iff' hc.unit).1 (by simpa using N₁.sub_mem hx (low hy)))).elim
  · rw [mul_comm, ← smul_smul]
    exact Submodule.smul_mem _ k
      (by simpa [hg] using generator_in_K g (Function.update j l₀ (j l₀ - 1)) l₀)
theorem codim_one_factorization {g : transfer_structure_congruence p m} {j : Fin d → ℕ} (hj : ∀ l, j l ≤ m + 1) {N₁ : theta_function_properties_trace_identities_and_valuation_bounds p m}
    (block_to_move_alt : N₁ ⋖ sup_of_scaled_elements g j) :
    ∃ (h : transfer_structure_congruence p m) (l₀ : Fin d), eventually_identity_linear_equiv_subgroup.monotone_predicate_le h d ∧ 0 < j l₀ ∧ sup_of_scaled_elements g j = sup_of_scaled_elements (g * h) j ∧
      N₁ = sup_of_scaled_elements (g * h) (Function.update j l₀ (j l₀ - 1)) := by
  classical
  have hS : ∃ l, gen g j l ∉ N₁ := by
    by_contra hc
    exact lt_irrefl _ (block_to_move_alt.lt.trans_le (le_iff_gen_mem.2 fun l => not_not.1 fun h => hc ⟨l, h⟩))
  obtain ⟨l₀, hl₀, exists_orthogonal_nilpotent_element⟩ := (Finset.univ.filter fun l => gen g j l ∉ N₁).exists_min_image j
    (let ⟨l, hl⟩ := hS; ⟨l, by simpa using hl⟩)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl₀ exists_orthogonal_nilpotent_element
  choose c hc using fun l => codim_one_decomposition block_to_move_alt (generator_in_K g j l₀) hl₀ (generator_in_K g j l)
  obtain ⟨h, opaque_X_property_from_group_data, hh⟩ := gen_adjustment g hj l₀
    (fun l => if l = l₀ ∨ gen g j l ∈ N₁ then 0 else c l) (by simp) fun l => by
      split_ifs with hl
      exacts [Or.inl rfl, Or.inr (exists_orthogonal_nilpotent_element l (not_or.1 hl).2)]
  have e0 : gen (g * h) j l₀ = gen g j l₀ := by simp [hh]
  have heq : sup_of_scaled_elements g j = sup_of_scaled_elements (g * h) j := by
    refine le_antisymm (le_iff_gen_mem.2 fun l => ?_) (le_iff_gen_mem.2 fun l => ?_)
    · rw [← sub_add_cancel (gen g j l) ((if l = l₀ ∨ gen g j l ∈ N₁ then 0 else c l) • gen g j l₀),
        ← hh, ← e0]
      exact add_mem (generator_in_K _ _ _) (Submodule.smul_mem _ _ (generator_in_K _ _ _))
    · rw [hh]
      exact sub_mem (generator_in_K _ _ _) (Submodule.smul_mem _ _ (generator_in_K _ _ _))
  obtain ⟨pos, hN⟩ := codim_one_generator_structure hj (heq ▸ block_to_move_alt) (by rwa [e0]) fun l hl => by
    rw [hh]
    split_ifs with h'
    exacts [by simpa using h'.resolve_left hl, hc l]
  exact ⟨h, l₀, opaque_X_property_from_group_data, pos, heq, hN⟩

end entropy_decomposition_determinant.module_map_teichmuller.covering_interval_codimension_generators
