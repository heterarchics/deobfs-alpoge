module
public import Proofs.submodule_index_structure
public import Proofs.finitely_supported_decomp

@[expose] public section
open Filter
open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.covering_interval_codimension_generators
open probabilistic_independence_bounds
variable {p m d : ℕ}

theorem finite_interval_implies_covers {L : Type} [PartialOrder L] {a b : L} (fin : (Set.Icc a b).Finite) (le : a ≤ b) :
    Relation.ReflTransGen (· ⋖ ·) a b := by
  classical
  have := fin.fintype
  have := Fintype.toLocallyFiniteOrder (α := Set.Icc a b)
  have chain := le_iff_reflTransGen_covBy.1 (show (⟨a, le_rfl, le⟩ : Set.Icc a b) ≤ ⟨b, le, le_rfl⟩ from le)
  exact chain.lift Subtype.val fun _ _ h =>
    h.image (OrderEmbedding.subtype _) (Subtype.range_coe.symm ▸ Set.ordConnected_Icc)

def gen (g : transfer_structure_congruence p m) (j : Fin d → ℕ) (l : Fin d) : localization_at_prime_derivation_existence_localization p m := (p : ZMod (p ^ (m + 1))) ^ (m + 1 - j l) • derivation_wronskian_property_transfer g l

theorem gen_mem_span (g : transfer_structure_congruence p m) (j : Fin d → ℕ) (l : Fin d) : gen g j l ∈ const_map_witt_vector_valuation_filtration_2 g j :=
  Submodule.mem_iSup_of_mem l (Submodule.mem_span_singleton_self _)

theorem span_le_iff_generators_in_covering_interval_codimension_generators {g : transfer_structure_congruence p m} {j : Fin d → ℕ} {N : cost_structure p m} : const_map_witt_vector_valuation_filtration_2 g j ≤ N ↔ ∀ l, gen g j l ∈ N :=
  iSup_le_iff.trans (forall_congr' fun _ => Submodule.span_singleton_le_iff_mem _ _)

theorem p_pow_m1_eq_zero_in_zmod : (p : ZMod (p ^ (m + 1))) ^ (m + 1) = 0 := by
  rw [← Nat.cast_pow, ZMod.natCast_self]

theorem fiberwise_renaming (l₀ : Fin d) (c : Fin d → ZMod (p ^ (m + 1))) (h₀ : c l₀ = 0) :
    ∃ h : transfer_structure_congruence p m, eventually_stabilizing_equiv.stabilized_up_to_n h d ∧ ∀ l : Fin d, derivation_wronskian_property_transfer h l = single_finsupp_probabilistic_independence_bounds l - c l • single_finsupp_probabilistic_independence_bounds l₀ := by
  let ψ : Module.Dual (ZMod (p ^ (m + 1))) (localization_at_prime_derivation_existence_localization p m) := -∑ l : Fin d, c l • Finsupp.lapply (l : ℕ)
  have of_target : ∀ l : Fin d, ψ (single_finsupp_probabilistic_independence_bounds l) = -c l := fun l => by
    simp [ψ, Finsupp.single_apply, Fin.val_inj]
  have tail_span : ∀ l, d ≤ l → ψ (single_finsupp_probabilistic_independence_bounds l) = 0 := fun l hl => by
    have ne : ∀ k : Fin d, l ≠ k := fun k => (k.2.trans_le hl).ne'
    simp [ψ, ne]
  have unit : IsUnit (1 + ψ (single_finsupp_probabilistic_independence_bounds l₀)) := by simp [of_target, h₀]
  refine ⟨conditional_lift_independence.dilatransvection_to_triangular ψ (single_finsupp_probabilistic_independence_bounds l₀) unit (eventually_atTop.2 ⟨d, tail_span⟩),
    conditional_lift_independence.dual_vanishing_on_span_implies_zero _ _ tail_span (conditional_lift_independence.single_mem_finitely_supported_submodule (Finset.mem_range.2 l₀.2)), fun l => ?_⟩
  rw [derivation_wronskian_property_transfer, conditional_lift_independence.dilatransvection_to_triangular_apply, of_target, neg_smul, sub_eq_add_neg]

theorem exists_h_adjusting_generators (g : transfer_structure_congruence p m) {j : Fin d → ℕ} (hj : ∀ l, j l ≤ m + 1) (l₀ : Fin d)
    (χ : Fin d → ZMod (p ^ (m + 1))) (h₀ : χ l₀ = 0) (hχ : ∀ l, χ l = 0 ∨ j l₀ ≤ j l) :
    ∃ h : transfer_structure_congruence p m, eventually_stabilizing_equiv.stabilized_up_to_n h d ∧ ∀ l, gen (g * h) j l = gen g j l - χ l • gen g j l₀ := by
  obtain ⟨h, opaque_X_property_from_group_data, hfr⟩ := fiberwise_renaming l₀ (fun l => χ l * (p : ZMod (p ^ (m + 1))) ^ (j l - j l₀)) (by simp [h₀])
  have indicator_weighted_sum_circuit_complexity_encoding : ∀ l : Fin d, derivation_wronskian_property_transfer (g * h) l = derivation_wronskian_property_transfer g l - (χ l * (p : ZMod (p ^ (m + 1))) ^ (j l - j l₀)) • derivation_wronskian_property_transfer g l₀ :=
    fun l => by rw [show derivation_wronskian_property_transfer (g * h) l = g.1 (derivation_wronskian_property_transfer h l) from rfl, hfr, map_sub, map_smul]
  refine ⟨h, opaque_X_property_from_group_data, fun l => ?_⟩
  rw [gen, indicator_weighted_sum_circuit_complexity_encoding, smul_sub, gen, gen, smul_smul, smul_smul]
  rcases hχ l with zero | le
  · simp [zero]
  · have := hj l
    rw [mul_left_comm, ← pow_add, show m + 1 - j l + (j l - j l₀) = m + 1 - j l₀ by omega]

variable [Fact p.Prime]

theorem unit_or_divisible_by_p_in_zmod_pow (c : ZMod (p ^ (m + 1))) : IsUnit c ∨ (p : ZMod (p ^ (m + 1))) ∣ c := by
  have : NeZero (p ^ (m + 1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective c
  by_cases h : p ∣ n
  · exact .inr (Nat.cast_dvd_cast h)
  · exact .inl ((ZMod.isUnit_iff_coprime _ _).2
      (((Fact.out : p.Prime).coprime_iff_not_dvd.2 h).symm.pow_right _))

section Cover
variable {N₁ N : cost_structure p m} {v : localization_at_prime_derivation_existence_localization p m}
omit [Fact p.Prime]

theorem scalar_shift_into_submodule (block_to_move_alt : N₁ ⋖ N) (fatou_component : v ∈ N) (hv₁ : v ∉ N₁) {x : localization_at_prime_derivation_existence_localization p m} (hx : x ∈ N) :
    ∃ c : ZMod (p ^ (m + 1)), x - c • v ∈ N₁ := by
  have lt : N₁ < N₁ ⊔ .span _ {v} := left_lt_sup.2 fun h => hv₁ (h (Submodule.mem_span_singleton_self v))
  have eq := (block_to_move_alt.eq_or_eq lt.le (sup_le block_to_move_alt.le ((Submodule.span_singleton_le_iff_mem _ _).2 fatou_component))).resolve_left lt.ne'
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 (eq.ge hx)
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
  exact ⟨c, by simpa using hy⟩

theorem p_smul_mem_submodule (block_to_move_alt : N₁ ⋖ N) (fatou_component : v ∈ N) : (p : ZMod (p ^ (m + 1))) • v ∈ N₁ := by
  by_contra hp
  obtain ⟨c, hc⟩ := scalar_shift_into_submodule block_to_move_alt (N.smul_mem _ fatou_component) hp fatou_component
  have nil : IsNilpotent (c * (p : ZMod (p ^ (m + 1)))) :=
    ⟨m + 1, by rw [mul_pow, p_pow_m1_eq_zero_in_zmod, mul_zero]⟩
  rw [smul_smul, ← one_smul (ZMod (p ^ (m + 1))) v, smul_smul, mul_one, ← sub_smul,
    N₁.smul_mem_iff_of_isUnit nil.isUnit_one_sub] at hc
  exact hp (N₁.smul_mem _ hc)
end Cover

theorem covering_pair_index_decrement {g : transfer_structure_congruence p m} {j : Fin d → ℕ} (hj : ∀ l, j l ≤ m + 1) {N₁ : cost_structure p m} (block_to_move_alt : N₁ ⋖ const_map_witt_vector_valuation_filtration_2 g j)
    {l₀ : Fin d} (h₀ : gen g j l₀ ∉ N₁) (h : ∀ l, l ≠ l₀ → gen g j l ∈ N₁) :
    0 < j l₀ ∧ N₁ = const_map_witt_vector_valuation_filtration_2 g (Function.update j l₀ (j l₀ - 1)) := by
  have pos : 0 < j l₀ := Nat.pos_of_ne_zero fun e => h₀ (by simp [gen, e, p_pow_m1_eq_zero_in_zmod])
  set j' := Function.update j l₀ (j l₀ - 1)
  have T_r_determine_point : ∀ l, l ≠ l₀ → gen g j' l = gen g j l := fun l hl => by simp [gen, j', hl]
  have lower : gen g j' l₀ = (p : ZMod (p ^ (m + 1))) • gen g j l₀ := by
    have := hj l₀
    rw [gen, gen, smul_smul, ← pow_succ', show j' l₀ = j l₀ - 1 by simp [j'],
      show m + 1 - (j l₀ - 1) = m + 1 - j l₀ + 1 by omega]
  have le : const_map_witt_vector_valuation_filtration_2 g j' ≤ N₁ := span_le_iff_generators_in_covering_interval_codimension_generators.2 fun l => by
    rcases eq_or_ne l l₀ with rfl | hl
    · exact lower ▸ p_smul_mem_submodule block_to_move_alt (gen_mem_span g j l)
    · exact (T_r_determine_point l hl).symm ▸ h l hl
  have span : const_map_witt_vector_valuation_filtration_2 g j ≤ const_map_witt_vector_valuation_filtration_2 g j' ⊔ .span _ {gen g j l₀} := span_le_iff_generators_in_covering_interval_codimension_generators.2 fun l => by
    rcases eq_or_ne l l₀ with rfl | hl
    · exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
    · exact Submodule.mem_sup_left (T_r_determine_point l hl ▸ gen_mem_span g j' l)
  refine ⟨pos, le_antisymm (fun x hx => ?_) le⟩
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 (span (block_to_move_alt.le hx))
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
  rcases unit_or_divisible_by_p_in_zmod_pow c with unit | ⟨c, rfl⟩
  · exact absurd ((N₁.smul_mem_iff_of_isUnit unit).1 ((N₁.add_mem_iff_right (le hy)).1 hx)) h₀
  · rw [mul_comm, mul_smul, ← lower]
    exact add_mem hy (Submodule.smul_mem _ _ (gen_mem_span g j' l₀))

theorem covering_pair_factorization {g : transfer_structure_congruence p m} {j : Fin d → ℕ} (hj : ∀ l, j l ≤ m + 1) {N₁ : cost_structure p m} (block_to_move_alt : N₁ ⋖ const_map_witt_vector_valuation_filtration_2 g j) :
    ∃ (h : transfer_structure_congruence p m) (l₀ : Fin d), eventually_stabilizing_equiv.stabilized_up_to_n h d ∧ 0 < j l₀ ∧ const_map_witt_vector_valuation_filtration_2 g j = const_map_witt_vector_valuation_filtration_2 (g * h) j ∧
      N₁ = const_map_witt_vector_valuation_filtration_2 (g * h) (Function.update j l₀ (j l₀ - 1)) := by
  classical
  have some : (Finset.univ.filter fun l => gen g j l ∉ N₁).Nonempty := by
    obtain ⟨l, hl⟩ := not_forall.1 (mt span_le_iff_generators_in_covering_interval_codimension_generators.2 block_to_move_alt.lt.not_ge)
    exact ⟨l, by simpa using hl⟩
  obtain ⟨l₀, h₀, least⟩ := Finset.exists_min_image _ j some
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₀ least
  have choice : ∀ l, ∃ c : ZMod (p ^ (m + 1)), (l = l₀ → c = 0) ∧ (c = 0 ∨ j l₀ ≤ j l) ∧
      (l ≠ l₀ → gen g j l - c • gen g j l₀ ∈ N₁) := fun l => by
    by_cases hl : l = l₀ ∨ gen g j l ∈ N₁
    · exact ⟨0, fun _ => rfl, .inl rfl, fun ne => by simpa using hl.resolve_left ne⟩
    · obtain ⟨c, hc⟩ := scalar_shift_into_submodule block_to_move_alt (gen_mem_span g j l₀) h₀ (gen_mem_span g j l)
      exact ⟨c, fun e => (hl (.inl e)).elim, .inr (least l fun e => hl (.inr e)), fun _ => hc⟩
  choose χ χ₀ h_choice_6 chi_zero_choice using choice
  obtain ⟨h, opaque_X_property_from_group_data, hgen⟩ := exists_h_adjusting_generators g hj l₀ χ (χ₀ l₀ rfl) h_choice_6
  have fixed : gen (g * h) j l₀ = gen g j l₀ := by simp [hgen, χ₀ l₀ rfl]
  have T_r_determine_point : const_map_witt_vector_valuation_filtration_2 g j = const_map_witt_vector_valuation_filtration_2 (g * h) j := le_antisymm
    (span_le_iff_generators_in_covering_interval_codimension_generators.2 fun l => by
      rw [← sub_add_cancel (gen g j l) (χ l • gen g j l₀), ← hgen, ← fixed]
      exact add_mem (gen_mem_span _ j l) (Submodule.smul_mem _ _ (gen_mem_span _ j l₀)))
    (span_le_iff_generators_in_covering_interval_codimension_generators.2 fun l => hgen l ▸ sub_mem (gen_mem_span g j l) (Submodule.smul_mem _ _ (gen_mem_span g j l₀)))
  obtain ⟨pos, eq⟩ := covering_pair_index_decrement hj (T_r_determine_point ▸ block_to_move_alt) (fixed ▸ h₀) fun l hl => hgen l ▸ chi_zero_choice l hl
  exact ⟨h, l₀, opaque_X_property_from_group_data, pos, T_r_determine_point, eq⟩

end entropy_decomposition_determinant.module_map_teichmuller.covering_interval_codimension_generators
